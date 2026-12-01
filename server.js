'use strict';
/* =====================================================================
   NEON STRIKE 4D — السيرفر
   - حسابات (إيميل + كلمة سر، أو ضيف) مع كلمات سر مشفّرة (scrypt)
   - حفظ سحابي للتقدم مع تحقق من منطقية الأرقام (عملات/تصنيف/إحصائيات)
   - لوحة متصدرين حقيقية
   - حظر وبلاغات ولوحة مالك + بث رسائل
   - مرحّل اتصالات WebSocket (يحلّ محلّ PeerJS للغرف والمباراة السريعة والعشائر)
   - يقدّم ملف اللعبة نفسه من مجلد public/ (اختياري)
   بدون أي مكتبة سوى ws. Node 18+
   ===================================================================== */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

/* ---------- الإعدادات (متغيرات البيئة) ---------- */
const PORT = process.env.PORT !== undefined && process.env.PORT !== '' ? +process.env.PORT : 3000;
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const OWNERS = (process.env.OWNER_EMAILS || '').split(',').map(s => s.trim().toLowerCase()).filter(Boolean);
const ALLOWED_ORIGIN = process.env.ALLOWED_ORIGIN || '*';
const TRUST_PROXY = process.env.TRUST_PROXY !== '0';          // خلف Render/Railway/Nginx: نقرأ x-forwarded-for
const AUTOBAN_STRIKES = +process.env.AUTOBAN_STRIKES || 0;    // 0 = لا حظر تلقائي (يظهر فقط في لوحة المالك)
const PUBLIC_DIR = path.join(__dirname, 'public');
const VERSION = 1;

/* ---------- قاعدة البيانات (ملف JSON بكتابة آمنة) ---------- */
fs.mkdirSync(DATA_DIR, { recursive: true });
const DB_FILE = path.join(DATA_DIR, 'db.json');
let db = { users: {}, tokens: {}, bans: [], reports: [], ann: null, nextId: 1 };
try {
  if (fs.existsSync(DB_FILE)) db = Object.assign(db, JSON.parse(fs.readFileSync(DB_FILE, 'utf8')));
} catch (e) {
  console.error('تعذّر قراءة قاعدة البيانات:', e.message);
  try { fs.copyFileSync(DB_FILE, DB_FILE + '.corrupt-' + Date.now()); } catch (_) {}
}
let dirty = false, saveTimer = null, lastBak = 0;
function saveNow() {
  if (!dirty) return;
  dirty = false;
  try {
    const tmp = DB_FILE + '.tmp';
    fs.writeFileSync(tmp, JSON.stringify(db));
    fs.renameSync(tmp, DB_FILE);
    if (Date.now() - lastBak > 3600e3) { lastBak = Date.now(); try { fs.copyFileSync(DB_FILE, DB_FILE + '.bak'); } catch (_) {} }
  } catch (e) { console.error('فشل الحفظ:', e.message); dirty = true; }
}
function touch() { dirty = true; if (!saveTimer) saveTimer = setTimeout(() => { saveTimer = null; saveNow(); }, 1500); }
process.on('SIGTERM', () => { saveNow(); process.exit(0); });
process.on('SIGINT', () => { saveNow(); process.exit(0); });

/* ---------- أدوات ---------- */
const now = () => Date.now();
const normName = n => String(n == null ? '' : n).trim().replace(/\s+/g, ' ');
const nameOK = n => /^[؀-ۿA-Za-z0-9_ ]{3,14}$/.test(n);
const nameKey = n => normName(n).toLowerCase();
const presId = n => 'nsu-' + Array.from(nameKey(n)).map(c => c.codePointAt(0).toString(36)).join('_');
const rid = n => crypto.randomBytes(n || 8).toString('hex');
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const EMAIL_RE = /^[^\s@]{1,64}@[^\s@]{1,255}\.[^\s@]{2,}$/;
const clampN = (v, lo, hi) => { v = +v; return isFinite(v) ? Math.max(lo, Math.min(hi, Math.floor(v))) : lo; };

function hashPass(pw, salt) {
  salt = salt || crypto.randomBytes(16).toString('hex');
  return { s: salt, h: crypto.scryptSync(pw, salt, 32).toString('hex') };
}
function checkPass(pw, rec) {
  try {
    const h = crypto.scryptSync(pw, rec.s, 32);
    return crypto.timingSafeEqual(h, Buffer.from(rec.h, 'hex'));
  } catch (_) { return false; }
}
function userByNameKey(k) { for (const id in db.users) if (db.users[id].nameKey === k) return db.users[id]; return null; }
function userByEmailKey(k) { for (const id in db.users) if (db.users[id].emailKey === k) return db.users[id]; return null; }
const roleOf = u => (u.emailKey && OWNERS.indexOf(u.emailKey) >= 0) ? 'owner' : 'player';

/* حدّ المعدّل (بالذاكرة) */
const buckets = new Map();
function limited(key, max, windowMs) {
  const t = now();
  let b = buckets.get(key);
  if (!b || t - b.t > windowMs) { b = { t, n: 0 }; buckets.set(key, b); }
  b.n++;
  return b.n > max;
}
/* عدّاد إخفاقات فقط: لا يُحتسب الدخول الناجح، ومفتاحه IP+إيميل حتى لا يقفل أحدٌ حساب غيره من جهاز آخر */
function failCount(key, windowMs) { const b = buckets.get(key); return (b && now() - b.t <= windowMs) ? b.n : 0; }
function addFail(key, windowMs) { limited(key, 1e9, windowMs); }
setInterval(() => { const t = now(); buckets.forEach((b, k) => { if (t - b.t > 3600e3) buckets.delete(k); }); }, 600e3).unref();

function ipOf(req) {
  if (TRUST_PROXY) {
    const f = req.headers['x-forwarded-for'];
    if (f) return String(f).split(',')[0].trim();
  }
  return req.socket.remoteAddress || '';
}

/* ---------- الحظر ---------- */
function isBanned(u, did) {
  for (const b of db.bans) {
    if (u && b.uid && b.uid === u.id) return b;
    if (did && b.did && b.did === did) return b;
  }
  return null;
}
function banNameHit(name) {
  const k = nameKey(name);
  return db.bans.find(b => b.nameKey === k) || null;
}

/* ---------- الجلسات ---------- */
function newToken(u, did) {
  const tok = crypto.randomBytes(32).toString('hex');
  db.tokens[sha(tok)] = { u: u.id, ts: now(), did: String(did || '').slice(0, 20) };
  // أقصى 6 جلسات للحساب الواحد
  const mine = Object.keys(db.tokens).filter(k => db.tokens[k].u === u.id).sort((a, b) => db.tokens[a].ts - db.tokens[b].ts);
  while (mine.length > 6) delete db.tokens[mine.shift()];
  touch();
  return tok;
}
function userFromToken(tok) {
  if (!tok) return null;
  const rec = db.tokens[sha(String(tok))];
  if (!rec) return null;
  if (now() - rec.ts > 90 * 86400e3) { delete db.tokens[sha(String(tok))]; return null; }
  return db.users[rec.u] || null;
}

/* ---------- تحقق الحفظ السحابي ---------- */
const SAVE_SKIP = ['owner', 'lbCache', 'clanMsgs', 'clanChat', 'reports', 'repQ', 'banMsg', 'banList', 'banTs', 'repLast', 'diffBak', 'repOk', 'acct', 'email', 'guest'];
const MAX_SAVE_BYTES = 220 * 1024;
function arrCap(o, k, n) { if (Array.isArray(o[k]) && o[k].length > n) o[k].length = n; }

/* يعيد {save, fixed:[...]} — الأرقام غير المنطقية تُعاد لأقرب قيمة مقبولة */
function validateSave(u, inc) {
  const fixed = [];
  const prev = u.save || null;
  const dt = Math.min(Math.max((now() - (u.lastSaveAt || now())) / 1000, 0), 3600);
  const out = {};
  Object.keys(inc).forEach(k => { if (SAVE_SKIP.indexOf(k) < 0) out[k] = inc[k]; });
  out.name = u.name;
  const ps = (prev && prev.stats) || {};
  out.stats = (out.stats && typeof out.stats === 'object') ? out.stats : {};
  const st = out.stats;
  ['goals', 'shots', 'matches', 'wins', 'streak', 'best'].forEach(k => { st[k] = clampN(st[k], 0, 1e6); });
  const fix = (name, was, now_) => { if (was !== now_) fixed.push(name); };

  const first = !prev;
  const mInc = first ? 0 : Math.max(0, st.matches - (ps.matches | 0));
  const mAllow = first ? 1e6 : Math.ceil(dt / 25) + 3;
  if (!first && mInc > mAllow) { const v = st.matches; st.matches = (ps.matches | 0) + mAllow; fix('stats.matches', v, st.matches); }
  const mInc2 = first ? 0 : Math.max(0, st.matches - (ps.matches | 0));

  if (first) {
    // ترحيل تقدّم قديم: سقوف معقولة
    const gv = st.goals; st.goals = Math.min(st.goals, st.matches * 40 + 60); fix('stats.goals', gv, st.goals);
    const wv = st.wins; st.wins = Math.min(st.wins, st.matches); fix('stats.wins', wv, st.wins);
    st.shots = Math.min(Math.max(st.shots, st.goals), 1e6);
  } else {
    const gAllow = mInc2 * 40 + Math.ceil(dt / 4) + 10;
    const gInc = st.goals - (ps.goals | 0);
    if (gInc > gAllow) { const v = st.goals; st.goals = (ps.goals | 0) + gAllow; fix('stats.goals', v, st.goals); }
    const wInc = st.wins - (ps.wins | 0);
    if (wInc > mInc2) { const v = st.wins; st.wins = (ps.wins | 0) + mInc2; fix('stats.wins', v, st.wins); }
    const sInc = st.shots - (ps.shots | 0);
    if (sInc > gAllow * 10) { st.shots = (ps.shots | 0) + gAllow * 10; }
    if (st.goals < (ps.goals | 0)) st.goals = ps.goals | 0;          // الإحصائيات لا تنقص
    if (st.wins < (ps.wins | 0)) st.wins = ps.wins | 0;
    if (st.matches < (ps.matches | 0)) st.matches = ps.matches | 0;
  }
  if (st.wins > st.matches) st.wins = st.matches;

  // التصنيف
  let rt = clampN(out.rating, 0, 4500);
  if (!first) {
    const wInc = Math.max(0, st.wins - (ps.wins | 0));
    const rAllow = wInc * 25 + 5;
    const pr = prev.rating | 0;
    if (rt > pr + rAllow) { fix('rating', rt, pr + rAllow); rt = pr + rAllow; }
  } else if (rt > 4500) rt = 4500;
  out.rating = rt;

  // العملات
  let coins = clampN(out.coins, 0, 1e9);
  if (first) {
    if (coins > 60000) { fix('coins', coins, 60000); coins = 60000; }
  } else {
    const gInc = Math.max(0, st.goals - (ps.goals | 0));
    const allow = 4000 + mInc2 * 100 + gInc * 25 + Math.ceil(dt * 8);
    const pc = prev.coins | 0;
    if (coins > pc + allow) { fix('coins', coins, pc + allow); coins = pc + allow; }
  }
  out.coins = coins;

  // الخبرة
  ['xp', 'lxp'].forEach(k => {
    if (!(k in out)) return;
    let v = clampN(out[k], 0, 1e8);
    if (!first && prev && typeof prev[k] === 'number') {
      const gInc = Math.max(0, st.goals - (ps.goals | 0));
      const allow = 400 + mInc2 * 120 + gInc * 12 + Math.ceil(dt);
      if (v > prev[k] + allow) { fix(k, v, prev[k] + allow); v = prev[k] + allow; }
    }
    out[k] = v;
  });

  ['owned', 'cars', 'gcOwn', 'tSeen', 'ach', 'passClaimed', 'premClaimed', 'trades'].forEach(k => arrCap(out, k, 400));
  if (typeof out.title !== 'string') out.title = '';
  out.title = out.title.slice(0, 40);
  if (typeof out.pic === 'string' && out.pic.length > 24000) out.pic = '';
  return { save: out, fixed };
}

function recOf(u, online) {
  const s = u.save || {}, st = s.stats || {};
  return { n: u.name, av: s.av | 0, g: st.goals | 0, w: st.wins | 0, m: st.matches | 0, rt: s.rating | 0, bs: st.best | 0, ti: String(s.title || '').slice(0, 40), ts: online ? now() : (u.lastSeen || 0) };
}
let lbCache = { t: 0, v: null };
function leaderboard() {
  if (lbCache.v && now() - lbCache.t < 8000) return lbCache.v;
  const rows = [];
  for (const id in db.users) {
    const u = db.users[id];
    if (!u.save || isBanned(u)) continue;
    rows.push(recOf(u, onlineUids.has(u.id)));
  }
  const pick = {};
  ['rt', 'g', 'w'].forEach(k => rows.slice().sort((a, b) => (b[k] - a[k]) || (b.g - a.g)).slice(0, 100).forEach(r => { pick[nameKey(r.n)] = r; }));
  lbCache = { t: now(), v: pick };
  return pick;
}

/* ---------- HTTP ---------- */
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'application/javascript', '.css': 'text/css', '.png': 'image/png', '.jpg': 'image/jpeg', '.svg': 'image/svg+xml', '.json': 'application/json', '.ico': 'image/x-icon', '.txt': 'text/plain; charset=utf-8' };
function cors(res) {
  res.setHeader('Access-Control-Allow-Origin', ALLOWED_ORIGIN);
  res.setHeader('Access-Control-Allow-Headers', 'Content-Type, Authorization');
  res.setHeader('Access-Control-Allow-Methods', 'GET, POST, PUT, OPTIONS');
  res.setHeader('Access-Control-Max-Age', '86400');
}
function send(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(body);
}
function readBody(req, limit) {
  return new Promise((resolve, reject) => {
    let n = 0; const chunks = [];
    req.on('data', c => { n += c.length; if (n > limit) { reject(new Error('big')); req.destroy(); } else chunks.push(c); });
    req.on('end', () => { try { const s = Buffer.concat(chunks).toString('utf8'); resolve(s ? JSON.parse(s) : {}); } catch (e) { reject(new Error('json')); } });
    req.on('error', reject);
  });
}
function bearer(req) { const h = req.headers.authorization || ''; return h.startsWith('Bearer ') ? h.slice(7) : ''; }
function publicUser(u) { return { id: u.id, name: u.name, role: roleOf(u), guest: !!u.guest }; }

const routes = {};
const routeAuth = {};
const R = (m, p, fn, auth) => { routes[m + ' ' + p] = fn; if (auth) routeAuth[m + ' ' + p] = true; };

R('GET', '/api/ping', async () => ({ code: 200, body: { ok: 1, v: VERSION, online: onlineUids.size } }));
R('GET', '/healthz', async () => ({ code: 200, body: { ok: 1 } }));

R('POST', '/api/register', async (req, body, ip) => {
  if (limited('reg:' + ip, 12, 3600e3)) return { code: 429, body: { err: 'محاولات كثيرة، حاول لاحقًا' } };
  const email = String(body.email || '').trim().toLowerCase().slice(0, 120);
  const pw = String(body.password || '');
  const name = normName(body.name);
  const did = String(body.did || '').replace(/[^A-Za-z0-9]/g, '').slice(0, 20);
  if (!EMAIL_RE.test(email)) return { code: 400, body: { err: 'إيميل غير صحيح' } };
  if (pw.length < 6 || pw.length > 200) return { code: 400, body: { err: 'كلمة السر من 6 أحرف فأكثر' } };
  if (!nameOK(name)) return { code: 400, body: { err: 'الاسم من 3 إلى 14 حرفًا (عربي/إنجليزي/أرقام)' } };
  if (userByEmailKey(email)) return { code: 409, body: { err: 'هذا الإيميل مسجَّل — سجّل الدخول' } };
  if (userByNameKey(nameKey(name))) return { code: 409, body: { err: 'هذا الاسم مستخدم' } };
  if (banNameHit(name) || isBanned(null, did)) return { code: 403, body: { err: 'محظور', banned: 1 } };
  const u = { id: 'u' + (db.nextId++), email, emailKey: email, pass: hashPass(pw), name, nameKey: nameKey(name), guest: false, created: now(), lastSeen: now(), strikes: 0, flags: [], save: null, rev: 0, did };
  db.users[u.id] = u; touch();
  return { code: 200, body: { token: newToken(u, did), user: publicUser(u), save: null, rev: 0 } };
});

R('POST', '/api/guest', async (req, body, ip) => {
  if (limited('guest:' + ip, 15, 3600e3)) return { code: 429, body: { err: 'محاولات كثيرة، حاول لاحقًا' } };
  let name = normName(body.name);
  const did = String(body.did || '').replace(/[^A-Za-z0-9]/g, '').slice(0, 20);
  if (!nameOK(name)) name = 'ضيف' + (1000 + Math.floor(Math.random() * 9000));
  let tries = 0;
  while ((userByNameKey(nameKey(name)) || banNameHit(name)) && tries++ < 6) name = name.slice(0, 10) + (1000 + Math.floor(Math.random() * 9000));
  if (userByNameKey(nameKey(name))) return { code: 409, body: { err: 'تعذّر تكوين اسم، حاول مجددًا' } };
  if (isBanned(null, did)) return { code: 403, body: { err: 'محظور', banned: 1 } };
  const u = { id: 'u' + (db.nextId++), email: '', emailKey: '', pass: null, name, nameKey: nameKey(name), guest: true, created: now(), lastSeen: now(), strikes: 0, flags: [], save: null, rev: 0, did };
  db.users[u.id] = u; touch();
  return { code: 200, body: { token: newToken(u, did), user: publicUser(u), save: null, rev: 0 } };
});

R('POST', '/api/login', async (req, body, ip) => {
  const email = String(body.email || '').trim().toLowerCase().slice(0, 120);
  const pw = String(body.password || '').slice(0, 200);
  const did = String(body.did || '').replace(/[^A-Za-z0-9]/g, '').slice(0, 20);
  const kIp = 'lf:' + ip, kPair = 'lfp:' + ip + ':' + email;
  if (failCount(kIp, 600e3) >= 40 || failCount(kPair, 600e3) >= 8) return { code: 429, body: { err: 'محاولات كثيرة، انتظر 10 دقائق' } };
  const u = userByEmailKey(email);
  if (!u || !u.pass || !checkPass(pw, u.pass)) { addFail(kIp, 600e3); addFail(kPair, 600e3); return { code: 401, body: { err: 'الإيميل أو كلمة السر غير صحيحة' } }; }
  const b = isBanned(u, did);
  if (b) return { code: 403, body: { err: 'حسابك محظور' + (b.reason ? ': ' + b.reason : ''), banned: 1 } };
  u.lastSeen = now(); touch();
  return { code: 200, body: { token: newToken(u, did), user: publicUser(u), save: u.save, rev: u.rev } };
});

R('POST', '/api/logout', async (req) => {
  const tok = bearer(req); if (tok) { delete db.tokens[sha(tok)]; touch(); }
  return { code: 200, body: { ok: 1 } };
});

R('GET', '/api/me', async (req, body, ip, u) => {
  return { code: 200, body: { user: publicUser(u), save: u.save, rev: u.rev } };
}, true);

R('POST', '/api/save', async (req, body, ip, u) => {
  if (limited('save:' + u.id, 30, 60e3)) return { code: 429, body: { err: 'بطيء قليلًا' } };
  const inc = body.save;
  if (!inc || typeof inc !== 'object' || Array.isArray(inc)) return { code: 400, body: { err: 'بيانات غير صالحة' } };
  if (JSON.stringify(inc).length > MAX_SAVE_BYTES) return { code: 413, body: { err: 'حجم الحفظ كبير' } };
  if (u.save && (+body.rev | 0) < u.rev) return { code: 409, body: { err: 'stale', save: u.save, rev: u.rev } };
  const r = validateSave(u, inc);
  if (r.fixed.length) {
    u.strikes++;
    u.flags.unshift({ ts: now(), f: r.fixed.slice(0, 8) }); if (u.flags.length > 20) u.flags.length = 20;
    if (AUTOBAN_STRIKES && u.strikes >= AUTOBAN_STRIKES) addBan(u, 'تلاعب بالأرقام (تلقائي)');
  }
  u.save = r.save; u.rev = (u.rev | 0) + 1; u.lastSaveAt = now(); u.lastSeen = now(); touch();
  if (body.did) u.did = String(body.did).replace(/[^A-Za-z0-9]/g, '').slice(0, 20);
  return { code: 200, body: { rev: u.rev, fixed: r.fixed, save: r.fixed.length ? u.save : undefined } };
}, true);

R('POST', '/api/rename', async (req, body, ip, u) => {
  const name = normName(body.name);
  if (!nameOK(name)) return { code: 400, body: { err: 'الاسم من 3 إلى 14 حرفًا' } };
  const k = nameKey(name);
  const ex = userByNameKey(k);
  if (ex && ex.id !== u.id) return { code: 409, body: { err: 'هذا الاسم مستخدم' } };
  if (banNameHit(name)) return { code: 403, body: { err: 'هذا الاسم غير متاح' } };
  u.name = name; u.nameKey = k; if (u.save) u.save.name = name; touch();
  return { code: 200, body: { user: publicUser(u) } };
}, true);

R('POST', '/api/password', async (req, body, ip, u) => {
  if (!u.pass) return { code: 400, body: { err: 'حساب الضيف ما له كلمة سر' } };
  if (!checkPass(String(body.old || ''), u.pass)) return { code: 401, body: { err: 'كلمة السر الحالية خاطئة' } };
  const n = String(body.new || '');
  if (n.length < 6 || n.length > 200) return { code: 400, body: { err: 'كلمة السر من 6 أحرف فأكثر' } };
  u.pass = hashPass(n);
  Object.keys(db.tokens).forEach(k => { if (db.tokens[k].u === u.id && k !== sha(bearer(req))) delete db.tokens[k]; });
  touch();
  return { code: 200, body: { ok: 1 } };
}, true);

/* ترقية حساب ضيف إلى إيميل */
R('POST', '/api/upgrade', async (req, body, ip, u) => {
  if (!u.guest) return { code: 400, body: { err: 'الحساب ليس ضيفًا' } };
  const email = String(body.email || '').trim().toLowerCase().slice(0, 120);
  const pw = String(body.password || '');
  if (!EMAIL_RE.test(email)) return { code: 400, body: { err: 'إيميل غير صحيح' } };
  if (pw.length < 6 || pw.length > 200) return { code: 400, body: { err: 'كلمة السر من 6 أحرف فأكثر' } };
  if (userByEmailKey(email)) return { code: 409, body: { err: 'هذا الإيميل مسجَّل' } };
  u.email = email; u.emailKey = email; u.pass = hashPass(pw); u.guest = false; touch();
  return { code: 200, body: { user: publicUser(u) } };
}, true);

R('GET', '/players.json', async () => ({ code: 200, body: leaderboard() }));

R('POST', '/api/report', async (req, body, ip, u) => {
  if (limited('rep:' + u.id, 6, 3600e3)) return { code: 429, body: { err: 'بلاغات كثيرة، حاول لاحقًا' } };
  const who = normName(body.who);
  if (!nameOK(who)) return { code: 400, body: { err: 'اسم غير صالح' } };
  const txt = String(body.txt || '').replace(/[\u0000-\u001f]/g, ' ').slice(0, 200);
  if (txt.trim().length < 5) return { code: 400, body: { err: 'اكتب وصفًا' } };
  const target = userByNameKey(nameKey(who));
  const r = {
    id: rid(5), ts: now(), from: u.name, fromId: u.id, who: target ? target.name : who, whoId: target ? target.id : '',
    cat: String(body.cat || '').slice(0, 50), txt,
    ctx: Array.isArray(body.ctx) ? body.ctx.slice(0, 5).map(x => String(x).slice(0, 80)) : [],
    wd: String(body.wd || '').replace(/[^A-Za-z0-9]/g, '').slice(0, 20)
  };
  db.reports.unshift(r); if (db.reports.length > 3000) db.reports.length = 3000; touch();
  notifyOwners({ k: 'sys', t: 'rep', who: r.who, from: r.from });
  return { code: 200, body: { ok: 1, id: r.id } };
}, true);

/* ---------- المالك ---------- */
function addBan(u, reason, byName) {
  if (!u) return;
  if (db.bans.some(b => b.uid === u.id)) return;
  db.bans.push({ id: rid(4), uid: u.id, name: u.name, nameKey: u.nameKey, did: u.did || '', reason: String(reason || '').slice(0, 100), ts: now() });
  touch();
  kickUser(u.id, 'تم حظرك من قِبل المالك');
}
function ownerOnly(u) { return u && roleOf(u) === 'owner'; }

R('GET', '/api/owner/state', async (req, body, ip, u) => {
  if (!ownerOnly(u)) return { code: 403, body: { err: 'للمالك فقط' } };
  const reports = db.reports.slice(0, 300).map(r => {
    const t = r.whoId ? db.users[r.whoId] : userByNameKey(nameKey(r.who));
    return Object.assign({}, r, { banned: !!(t && isBanned(t)) || !!banNameHit(r.who), count: db.reports.filter(x => x.who === r.who).length });
  });
  const flagged = Object.values(db.users).filter(x => x.strikes > 0).sort((a, b) => b.strikes - a.strikes).slice(0, 50).map(x => ({ name: x.name, strikes: x.strikes, last: (x.flags[0] || {}).f || [], ts: (x.flags[0] || {}).ts || 0 }));
  return { code: 200, body: { reports, bans: db.bans.map(b => ({ name: b.name, reason: b.reason, ts: b.ts })), flagged, users: Object.keys(db.users).length, online: onlineUids.size } };
}, true);

R('POST', '/api/owner/ban', async (req, body, ip, u) => {
  if (!ownerOnly(u)) return { code: 403, body: { err: 'للمالك فقط' } };
  const name = normName(body.name);
  const t = userByNameKey(nameKey(name));
  if (!t) return { code: 404, body: { err: 'لا يوجد لاعب بهذا الاسم' } };
  if (t.id === u.id) return { code: 400, body: { err: 'لا يمكنك حظر نفسك' } };
  if (roleOf(t) === 'owner') return { code: 400, body: { err: 'لا يمكن حظر مالك' } };
  addBan(t, body.reason);
  return { code: 200, body: { ok: 1 } };
}, true);

R('POST', '/api/owner/unban', async (req, body, ip, u) => {
  if (!ownerOnly(u)) return { code: 403, body: { err: 'للمالك فقط' } };
  const k = nameKey(body.name);
  const hit = db.bans.filter(b => b.nameKey === k);
  if (!hit.length) return { code: 404, body: { err: 'لا يوجد محظور بهذا الاسم' } };
  const uids = new Set(hit.map(b => b.uid)), dids = new Set(hit.map(b => b.did).filter(Boolean));
  db.bans = db.bans.filter(b => !uids.has(b.uid) && !(b.did && dids.has(b.did)));
  Object.values(db.users).forEach(x => { if (uids.has(x.id)) { x.strikes = 0; x.flags = []; } });
  touch();
  return { code: 200, body: { ok: 1 } };
}, true);

R('POST', '/api/owner/delreport', async (req, body, ip, u) => {
  if (!ownerOnly(u)) return { code: 403, body: { err: 'للمالك فقط' } };
  const n = db.reports.length; db.reports = db.reports.filter(r => r.id !== String(body.id)); if (db.reports.length !== n) touch();
  return { code: 200, body: { ok: 1 } };
}, true);

R('POST', '/api/owner/broadcast', async (req, body, ip, u) => {
  if (!ownerOnly(u)) return { code: 403, body: { err: 'للمالك فقط' } };
  const text = String(body.text || '').replace(/[\u0000-\u001f]/g, ' ').trim().slice(0, 200);
  if (!text) return { code: 400, body: { err: 'اكتب نصًا' } };
  db.ann = { id: rid(5), text, ts: now() }; touch();
  sysAll({ k: 'sys', t: 'msg', id: db.ann.id, text, ts: db.ann.ts });
  return { code: 200, body: { ok: 1, sent: sockets.size } };
}, true);

R('POST', '/api/owner/resetpw', async (req, body, ip, u) => {
  if (!ownerOnly(u)) return { code: 403, body: { err: 'للمالك فقط' } };
  const t = userByNameKey(nameKey(body.name));
  if (!t || !t.pass) return { code: 404, body: { err: 'لا يوجد حساب بإيميل بهذا الاسم' } };
  const n = String(body.password || '');
  if (n.length < 6 || n.length > 200) return { code: 400, body: { err: 'كلمة السر من 6 أحرف فأكثر' } };
  t.pass = hashPass(n);
  Object.keys(db.tokens).forEach(k => { if (db.tokens[k].u === t.id) delete db.tokens[k]; });
  touch();
  return { code: 200, body: { ok: 1 } };
}, true);

const server = http.createServer(async (req, res) => {
  cors(res);
  if (req.method === 'OPTIONS') { res.writeHead(204); return res.end(); }
  const url = new URL(req.url, 'http://x');
  const key = req.method + ' ' + url.pathname;
  const h = routes[key];
  if (h) {
    try {
      const ip = ipOf(req);
      let u = null;
      if (routeAuth[key]) {
        u = userFromToken(bearer(req));
        if (!u) return send(res, 401, { err: 'سجّل الدخول' });
        const b = isBanned(u, '');
        if (b) return send(res, 403, { err: 'حسابك محظور', banned: 1 });
      }
      const body = req.method === 'POST' ? await readBody(req, 300 * 1024) : {};
      const out = await h(req, body, ip, u);
      return send(res, out.code, out.body);
    } catch (e) {
      if (e.message === 'big') return send(res, 413, { err: 'حجم كبير' });
      if (e.message === 'json') return send(res, 400, { err: 'JSON غير صالح' });
      console.error('خطأ:', e);
      return send(res, 500, { err: 'خطأ في السيرفر' });
    }
  }
  // ملفات اللعبة
  if (req.method === 'GET') {
    let p = decodeURIComponent(url.pathname);
    if (p === '/') p = '/index.html';
    let f = path.normalize(path.join(PUBLIC_DIR, p));
    // احتياط: لو اللعبة مرفوعة كملف index.html بجانب server.js (بدون مجلد public)
    if (p === '/index.html' && !fs.existsSync(f)) f = path.join(__dirname, 'index.html');
    if ((f.startsWith(PUBLIC_DIR) || f === path.join(__dirname, 'index.html')) && fs.existsSync(f) && fs.statSync(f).isFile()) {
      res.writeHead(200, { 'Content-Type': MIME[path.extname(f)] || 'application/octet-stream', 'Cache-Control': 'no-cache' });
      return fs.createReadStream(f).pipe(res);
    }
  }
  send(res, 404, { err: 'غير موجود' });
});

/* ---------- WebSocket: مرحّل الاتصالات ---------- */
const sockets = new Set();                 // كل المقابس المصادَق عليها
const onlineUids = new Set();
const peers = new Map();                   // peerId -> sock
const links = new Map();                   // cid -> { a:{sock,peer}, b:{sock,peer} }
const OWNER_ONLY_IDS = new Set(String(process.env.OWNER_ONLY_PEERS || 'nstrike-hub-9f3k2x7q').split(',').filter(Boolean));
const PEER_ID_RE = /^[A-Za-z0-9_\-]{3,120}$/;

function wsend(s, o) { try { if (s.readyState === 1) s.send(JSON.stringify(o)); } catch (_) {} }
function sysAll(o) { sockets.forEach(s => wsend(s, o)); }
function notifyOwners(o) { sockets.forEach(s => { if (s.u && roleOf(s.u) === 'owner') wsend(s, o); }); }
function kickUser(uid, msg) {
  sockets.forEach(s => { if (s.u && s.u.id === uid) { wsend(s, { k: 'sys', t: 'ban', text: msg }); try { s.close(4003, 'banned'); } catch (_) {} } });
}
function dropSock(s) {
  sockets.delete(s);
  if (s.u) {
    let still = false; sockets.forEach(o => { if (o.u && o.u.id === s.u.id) still = true; });
    if (!still) { onlineUids.delete(s.u.id); s.u.lastSeen = now(); touch(); }
  }
  s.peerIds.forEach(id => { if (peers.get(id) === s) peers.delete(id); });
  links.forEach((l, cid) => {
    const mine = l.a.sock === s ? l.a : (l.b && l.b.sock === s ? l.b : null);
    if (!mine) return;
    const other = mine === l.a ? l.b : l.a;
    if (other) wsend(other.sock, { k: 'cl', cid });
    links.delete(cid);
  });
}

const wss = new WebSocketServer({ noServer: true, maxPayload: 128 * 1024 });
server.on('upgrade', (req, socket, head) => {
  const url = new URL(req.url, 'http://x');
  if (url.pathname !== '/ws') { socket.destroy(); return; }
  const u = userFromToken(url.searchParams.get('token'));
  const did = String(url.searchParams.get('did') || '').replace(/[^A-Za-z0-9]/g, '').slice(0, 20);
  if (!u) { socket.write('HTTP/1.1 401 Unauthorized\r\n\r\n'); socket.destroy(); return; }
  if (isBanned(u, did)) { socket.write('HTTP/1.1 403 Forbidden\r\n\r\n'); socket.destroy(); return; }
  wss.handleUpgrade(req, socket, head, ws => { ws.u = u; wss.emit('connection', ws, req); });
});

wss.on('connection', ws => {
  ws.peerIds = new Set();
  ws.alive = true;
  ws.tok = { t: now(), n: 0 };
  const u = ws.u;
  // جلسة واحدة نشطة لكل حساب: القديمة تُغلق
  sockets.forEach(o => { if (o.u && o.u.id === u.id) { wsend(o, { k: 'sys', t: 'dup' }); try { o.close(4001, 'dup'); } catch (_) {} } });
  sockets.add(ws); onlineUids.add(u.id);
  u.lastSeen = now();
  wsend(ws, { k: 'hi', user: publicUser(u) });
  if (db.ann && now() - db.ann.ts < 30 * 60e3) wsend(ws, { k: 'sys', t: 'msg', id: db.ann.id, text: db.ann.text, ts: db.ann.ts });

  ws.on('pong', () => { ws.alive = true; });
  ws.on('message', raw => {
    // حدّ المعدّل: 1500 رسالة/ثانية كحد أقصى
    const t = now();
    if (t - ws.tok.t > 1000) { ws.tok.t = t; ws.tok.n = 0; }
    if (++ws.tok.n > 1500) { try { ws.close(4008, 'rate'); } catch (_) {} return; }
    let m; try { m = JSON.parse(raw.toString('utf8')); } catch (_) { return; }
    if (!m || typeof m !== 'object') return;
    switch (m.k) {
      case 'reg': {
        const id = String(m.id || '');
        if (!PEER_ID_RE.test(id)) return wsend(ws, { k: 'err', id, type: 'invalid-id' });
        if (id.startsWith('nsu-') && id !== presId(u.name)) return wsend(ws, { k: 'err', id, type: 'unavailable-id' });
        if (OWNER_ONLY_IDS.has(id) && roleOf(u) !== 'owner') return wsend(ws, { k: 'err', id, type: 'unavailable-id' });
        if (ws.peerIds.size >= 24) return wsend(ws, { k: 'err', id, type: 'unavailable-id' });
        const cur = peers.get(id);
        if (cur && cur !== ws && cur.readyState === 1) return wsend(ws, { k: 'err', id, type: 'unavailable-id' });
        peers.set(id, ws); ws.peerIds.add(id);
        return wsend(ws, { k: 'open', id });
      }
      case 'unreg': {
        const id = String(m.id || '');
        if (peers.get(id) === ws) peers.delete(id);
        ws.peerIds.delete(id);
        // أغلق الوصلات التي تخص هذا المعرّف
        links.forEach((l, cid) => {
          const mine = (l.a.sock === ws && l.a.peer === id) ? l.a : ((l.b && l.b.sock === ws && l.b.peer === id) ? l.b : null);
          if (!mine) return;
          const other = mine === l.a ? l.b : l.a;
          if (other) wsend(other.sock, { k: 'cl', cid });
          links.delete(cid);
        });
        return;
      }
      case 'conn': {
        const from = String(m.from || ''), to = String(m.to || ''), cid = String(m.cid || '');
        if (!ws.peerIds.has(from) || !/^[A-Za-z0-9_\-]{6,40}$/.test(cid) || links.has(cid)) return;
        const tgt = peers.get(to);
        if (!tgt || tgt.readyState !== 1 || tgt === ws) return wsend(ws, { k: 'cerr', cid, type: 'peer-unavailable' });
        let mine = 0; links.forEach(l => { if (l.a.sock === ws || (l.b && l.b.sock === ws)) mine++; });
        if (mine >= 80) return wsend(ws, { k: 'cerr', cid, type: 'peer-unavailable' });
        links.set(cid, { a: { sock: ws, peer: from }, b: { sock: tgt, peer: to } });
        wsend(tgt, { k: 'inc', cid, from, to });
        wsend(ws, { k: 'copen', cid });
        return;
      }
      case 'd': {
        const l = links.get(String(m.cid || ''));
        if (!l) return;
        const other = l.a.sock === ws ? l.b : (l.b.sock === ws ? l.a : null);
        if (!other) return;
        wsend(other.sock, { k: 'd', cid: m.cid, d: m.d });
        return;
      }
      case 'cl': {
        const cid = String(m.cid || ''), l = links.get(cid);
        if (!l) return;
        const other = l.a.sock === ws ? l.b : (l.b.sock === ws ? l.a : null);
        if (l.a.sock !== ws && l.b.sock !== ws) return;
        links.delete(cid);
        if (other) wsend(other.sock, { k: 'cl', cid });
        return;
      }
      case 'ping': return wsend(ws, { k: 'pong', t: m.t });
    }
  });
  ws.on('close', () => dropSock(ws));
  ws.on('error', () => {});
});
setInterval(() => {
  wss.clients.forEach(ws => { if (!ws.alive) { try { ws.terminate(); } catch (_) {} return; } ws.alive = false; try { ws.ping(); } catch (_) {} });
}, 25000).unref();

server.listen(PORT, () => {
  console.log('Neon Strike server on :' + PORT + '  (data: ' + DATA_DIR + ')  owners: ' + (OWNERS.length || 'none'));
});
module.exports = { server, db, flush: saveNow, _stop: () => { saveNow(); wss.close(); server.close(); } };
