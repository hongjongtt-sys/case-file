/* 사건 파일 — 앱스 스크립트 (자동 생성) */
/* 사건 파일 — 동기화 서버 로직. 앱스 스크립트와 시험용 가짜 서버가 똑같이 쓴다.
   DB: { getCls, putCls, getTeam, putTeam, getTeams(code, ns), getSet, putSet, getAns, putAns, log(rows), lock(fn) }
   SECRET: { pin, sha(str) } */
var SERVER = (function () {
  var MAXT = 8, HAND = 3;
  var CARD = { lock: { ms: 20000, name: '수갑' }, fog: { ms: 15000, name: '가짜 단서' } };
  var PROTECT = 30000;

  function canon(s) {
    s = String(s == null ? '' : s);
    if (s.normalize) s = s.normalize('NFKC');
    s = s.replace(/[①-⑳]/g, function (ch) { return String(ch.charCodeAt(0) - 0x2460 + 1); });
    s = s.replace(/[−–—]/g, '-').replace(/(\d),(?=\d{3}(\D|$))/g, '$1');
    s = s.toLowerCase().replace(/\s+/g, '').replace(/["'`]/g, '').replace(/\.+$/, '');
    return s;
  }
  function elapsed(c, now) { return c.elapsed + (c.state === 'run' ? now - c.runSince : 0); }
  function remain(c, now) { return c.dur - elapsed(c, now); }
  function clsView(c, now) {
    var r = remain(c, now);
    return { code: c.code, state: c.state, timeUp: c.state !== 'lobby' && r <= 0, remain: r, el: elapsed(c, now), dur: c.dur,
      feed: c.feed.slice(-8), teams: c.teams, order: c.order, ver: c.ver, nq: c.nq, title: c.title };
  }
  function pub(t) {
    return { team: t.team, name: t.name, room: t.room, qi: t.qi, done: t.done, lockUntil: t.lockUntil, fogUntil: t.fogUntil,
      protectUntil: t.protectUntil, lastProg: t.lastProg, solved: t.solved.length, wrong: t.wrong, hints: t.hints, nCards: t.cards.length };
  }
  function prog(t, c) { var p = 0; for (var i = 0; i < t.room && i < c.nq.length; i++) p += c.nq[i]; return p + t.qi; }
  function total(c) { return c.nq.reduce(function (a, b) { return a + b; }, 0); }
  function curId(t, c) { return t.room < c.nq.length ? (t.room + 1) + '-' + (t.qi + 1) : ''; }

  function ranking(c, teams) {
    return teams.slice().sort(function (a, b) {
      if (a.done && b.done) return a.done - b.done;
      if (a.done || b.done) return a.done ? -1 : 1;
      var d = prog(b, c) - prog(a, c); if (d) return d;
      return (a.lastProg || 0) - (b.lastProg || 0);
    }).map(function (t) { return t.team; });
  }

  function newTeam(n, name, now) {
    return { team: n, name: name, room: 0, qi: 0, solved: [], wrong: 0, hints: 0, cards: [], lockUntil: 0, fogUntil: 0, protectUntil: 0,
      hit: null, done: 0, lastProg: 0, ack: {}, joined: now };
  }

  function feed(c, item) { c.feed.push(item); if (c.feed.length > 20) c.feed = c.feed.slice(-20); }

  function handle(db, q, now, secret) {
    /* ----- 사건 서랍(선생님 문제 세트 보관): 비밀번호가 맞아야 함 ----- */
    if (q.a === 'dlist' || q.a === 'dget' || q.a === 'dput' || q.a === 'ddel') {
      if (String(q.pin || '') !== String(secret.pin)) return { err: 'pin' };
      if (!db.dIndex) return { err: 'old' };
      var did = String(q.id || '').replace(/[^A-Za-z0-9_-]/g, '').slice(0, 40);
      if (q.a === 'dlist') return { now: now, list: db.dIndex() };
      if (!did) return { err: 'id' };
      if (q.a === 'dget') { var got = db.dGet(did); return got ? { now: now, set: got } : { err: 'none' }; }
      return db.lock(function () {
        var cur = null; db.dIndex().forEach(function (x) { if (x.id === did) cur = x; });
        if (q.a === 'ddel') { db.dPut(did, { name: cur ? cur.name : '', updated: Number(q.at) || now, del: 1 }, null); return { ok: 1, now: now }; }
        var set = q.set;
        if (!set || !set.rooms) return { err: 'set' };
        set.id = did;
        var up = Number(set.updated) || now;
        if (cur && !cur.del && cur.updated > up) return { err: 'newer', now: now, updated: cur.updated };
        db.dPut(did, { name: String(set.caseName || '').slice(0, 60), updated: up, del: 0 }, set);
        return { ok: 1, now: now, updated: up };
      });
    }

    var code = String(q.c || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
    if (!code) return { err: 'code' };
    var c = db.getCls(code);

    /* ----- 교사 ----- */
    if (q.a === 'open' || q.a === 'tsync' || q.a === 'tcmd') {
      if (String(q.pin || '') !== String(secret.pin)) return { err: 'pin' };
      if (q.a === 'open') {
        return db.lock(function () {
          c = db.getCls(code);
          var set = q.set;
          if (!set || !set.rooms || !set.rooms.length) return { err: 'set' };
          if (c && c.state !== 'lobby') return { err: 'started', cls: clsView(c, now) };
          var ans = {};
          set.rooms.forEach(function (r) { r.qs.forEach(function (x) { ans[x.id] = x.h; }); });
          var nq = set.rooms.map(function (r) { return r.qs.length; });
          c = c || { code: code, state: 'lobby', elapsed: 0, runSince: 0, pausedAt: 0, feed: [], teams: [], order: [], created: now };
          c.dur = (Number(set.dur) || 30) * 60000; c.nq = nq; c.title = String(set.caseName || set.title || '').slice(0, 40);
          c.cards = set.cards || { lock: 1, fog: 1 }; c.ver = now;
          db.putSet(code, set); db.putAns(code, { salt: set.salt, ans: ans });
          db.putCls(c);
          db.log([[new Date(now), code, '', '', 'open', c.title + ' / 단서 ' + nq.join(',')]]);
          return { ok: 1, cls: clsView(c, now) };
        });
      }
      if (!c) return { err: 'nocls' };
      if (q.a === 'tcmd') {
        return db.lock(function () {
          c = db.getCls(code);
          var cmd = q.cmd || {}, k = cmd.k;
          if (k === 'start' && c.state === 'lobby') { c.state = 'run'; c.runSince = now; c.elapsed = 0; }
          else if (k === 'pause' && c.state === 'run') { c.elapsed += now - c.runSince; c.state = 'pause'; c.pausedAt = now; }
          else if (k === 'resume' && (c.state === 'pause' || c.state === 'end')) {
            var shift = c.state === 'pause' ? now - c.pausedAt : 0;
            c.state = 'run'; c.runSince = now;
            if (shift) c.teams.forEach(function (n) {
              var t = db.getTeam(code, n); if (!t) return;
              ['lockUntil', 'fogUntil', 'protectUntil'].forEach(function (f) { if (t[f] > c.pausedAt) t[f] += shift; });
              db.putTeam(code, t);
            });
          }
          else if (k === 'time') { c.dur += (Number(cmd.min) || 5) * 60000; }
          else if (k === 'end') { if (c.state === 'run') c.elapsed += now - c.runSince; c.state = 'end'; }
          else if (cmd.team) {
            var t = db.getTeam(code, Number(cmd.team));
            if (t) {
              if (k === 'unlock') { t.lockUntil = 0; t.fogUntil = 0; }
              else if (k === 'skip') { advance(db, c, t, now, 'skip'); }
              else if (k === 'rename') { t.name = String(cmd.name || '').slice(0, 12) || t.name; }
              else if (k === 'kick') { c.teams = c.teams.filter(function (x) { return x !== t.team; }); c.order = c.order.filter(function (x) { return x !== t.team; }); }
              db.putTeam(code, t);
            }
          }
          db.putCls(c);
          db.log([[new Date(now), code, cmd.team || '', '', 'teacher', JSON.stringify(cmd)]]);
          return { ok: 1, cls: clsView(c, now) };
        });
      }
      var teams = db.getTeams(code, c.teams).filter(Boolean);
      return { now: now, cls: clsView(c, now), teams: teams.map(pub), rank: ranking(c, teams) };
    }

    /* ----- 학생 ----- */
    if (!c) return { err: 'nocls' };
    if (q.a === 'set') return { now: now, set: db.getSet(code), ver: c.ver };
    if (q.a === 'info') {
      var ts = db.getTeams(code, c.teams).filter(Boolean);
      return { now: now, cls: clsView(c, now), teams: ts.map(function (t) { return { team: t.team, name: t.name }; }) };
    }
    var n = Number(q.t);
    if (!(n >= 1 && n <= MAXT)) return { err: 'team' };
    if (q.a === 'join') {
      return db.lock(function () {
        c = db.getCls(code);
        var t = db.getTeam(code, n);
        if (c.teams.indexOf(n) < 0) {
          if (c.state === 'end') return { err: 'ended', cls: clsView(c, now) };
          t = newTeam(n, String(q.name || '').trim().slice(0, 12) || (n + '모둠'), now);
          c.teams.push(n); c.teams.sort(function (a, b) { return a - b; });
          db.putTeam(code, t); db.putCls(c);
          db.log([[new Date(now), code, n, t.name, 'team', '']]);
        }
        return { now: now, cls: clsView(c, now), team: t };
      });
    }
    if (q.a === 'sync') {
      if (c.teams.indexOf(n) < 0) return { err: 'noteam', cls: clsView(c, now) };
      var ev = q.ev || [], res = [];
      var t0 = db.getTeam(code, n);
      var out = function (t) {
        var r = { now: now, cls: clsView(c, now), team: t, res: res };
        if (q.o) { var all = db.getTeams(code, c.teams).filter(Boolean); r.others = all.map(pub); r.rank = ranking(c, all); }
        return r;
      };
      if (!ev.length) return out(t0);
      return db.lock(function () {
        c = db.getCls(code);
        var t = db.getTeam(code, n), ack = t.ack[q.dev] || 0, rows = [], a = db.getAns(code);
        var running = c.state === 'run' && remain(c, now) > 0;
        ev.forEach(function (e) {
          if (!(e.s > ack)) return; ack = e.s;
          if (e.k === 'solve') {
            var ok = running && !t.done && e.id === curId(t, c) && t.lockUntil <= now &&
              (a.ans[e.id] || []).indexOf(secret.sha('CF1|' + a.salt + '|' + e.id + '|' + canon(e.a))) >= 0;
            res.push({ s: e.s, ok: ok ? 1 : 0 });
            if (ok) { t.solved.push(e.id); rows.push([new Date(now), code, n, t.name, 'solve', e.id]); advance(db, c, t, now, 'solve'); }
          } else if (e.k === 'wrong') { t.wrong++; rows.push([new Date(now), code, n, t.name, 'wrong', e.id]); }
          else if (e.k === 'hint') { t.hints++; rows.push([new Date(now), code, n, t.name, 'hint', e.id]); }
          else if (e.k === 'card') { var r = useCard(db, c, t, e, now, running); res.push({ s: e.s, ok: r ? 1 : 0, why: r ? '' : 'card' }); if (r) rows.push([new Date(now), code, n, t.name, 'card', e.type + '→' + e.to]); }
        });
        t.ack[q.dev] = ack;
        db.putTeam(code, t); db.putCls(c);
        if (rows.length) db.log(rows);
        return out(t);
      });
    }
    return { err: 'bad' };
  }

  function advance(db, c, t, now, why) {
    if (t.done || t.room >= c.nq.length) return;
    t.qi++; t.lastProg = elapsed(c, now);
    if (t.qi >= c.nq[t.room]) {
      t.room++; t.qi = 0;
      var types = Object.keys(CARD).filter(function (k) { return c.cards && c.cards[k]; });
      var got = '';
      if (t.room < c.nq.length && types.length && t.cards.length < HAND) { got = types[Math.floor(Math.random() * types.length)]; t.cards.push(got); }
      if (t.room >= c.nq.length) {
        t.done = Math.max(1, elapsed(c, now));
        if (c.order.indexOf(t.team) < 0) c.order.push(t.team);
        feed(c, { t: now, k: 'done', from: t.team, fromName: t.name, place: c.order.length });
      } else feed(c, { t: now, k: 'clear', from: t.team, fromName: t.name, room: t.room, card: got });
    }
  }

  function useCard(db, c, t, e, now, running) {
    if (!running || t.done) return false;
    var i = t.cards.indexOf(e.type);
    if (i < 0 || !CARD[e.type]) return false;
    var to = db.getTeam(c.code, Number(e.to));
    if (!to || to.team === t.team || to.done || c.teams.indexOf(to.team) < 0) return false;
    if (to.protectUntil > now) return false;
    if (isLast(db, c, to)) return false;
    t.cards.splice(i, 1);
    var until = now + CARD[e.type].ms;
    if (e.type === 'lock') to.lockUntil = until; else to.fogUntil = until;
    to.protectUntil = now + PROTECT;
    to.hit = { from: t.team, fromName: t.name, type: e.type, t: now, until: until };
    db.putTeam(c.code, to);
    feed(c, { t: now, k: 'card', from: t.team, fromName: t.name, to: to.team, toName: to.name, type: e.type });
    return true;
  }
  // 가장 뒤처진 모둠(혼자 꼴찌일 때만)은 노릴 수 없다
  function isLast(db, c, to) {
    var all = db.getTeams(c.code, c.teams).filter(function (x) { return x && !x.done; });
    if (all.length < 2) return false;
    var p = prog(to, c), lower = 0, same = 0;
    all.forEach(function (x) { var q = prog(x, c); if (q < p) lower++; else if (q === p) same++; });
    return lower === 0 && same < all.length;
  }

  return { handle: handle, canon: canon, CARD: CARD, PROTECT: PROTECT, HAND: HAND };
})();


/* ===== 앱스 스크립트 연결부 =====
   ▼▼ 선생님 비밀번호: 수업을 열고 진행할 때 씁니다. 꼭 바꾸세요. ▼▼ */
var TEACHER_PIN = '0000';
/* 배포: 배포 > 새 배포 > 유형 '웹 앱' / 실행: 나 / 액세스: 모든 사용자 → 나온 /exec 주소를 앱 설정에 넣기.
   시트 탭 log(기록)·sets(수업에 쓴 문제 세트)·drawer(사건 서랍)는 자동으로 만들어집니다. */
var LOG_HEAD = ['시각', '수업코드', '모둠', '모둠이름', '일', '내용'];

function cache_() { return CacheService.getScriptCache(); }
function props_() { return PropertiesService.getScriptProperties(); }
function get_(k) {
  var v = cache_().get(k);
  if (v == null) { v = props_().getProperty(k); if (v != null) cache_().put(k, v, 21600); }
  return v ? JSON.parse(v) : null;
}
function put_(k, o) { var v = JSON.stringify(o); cache_().put(k, v, 21600); props_().setProperty(k, v); }
function sheet_(name, head) {
  var ss = SpreadsheetApp.getActive(), sh = ss.getSheetByName(name);
  if (!sh) { sh = ss.insertSheet(name); sh.appendRow(head); sh.setFrozenRows(1); }
  return sh;
}
function sha_(s) {
  var b = Utilities.computeDigest(Utilities.DigestAlgorithm.SHA_256, s, Utilities.Charset.UTF_8);
  return b.map(function (x) { var h = (x & 255).toString(16); return h.length < 2 ? '0' + h : h; }).join('');
}
var CHUNK = 45000;
// 시트 칸에 넣은 조각은 앞에 ~ 를 붙여 수식·숫자로 바뀌지 않게 한다
function unTilde_(v) { v = String(v); return v.charAt(0) === '~' ? v.slice(1) : v; }
var DRAWER_HEAD = ['사건 id', '고친 시각(ms)', '사건 이름', '지움', '조각 수', '내용…'];

var DB = {
  getCls: function (code) { return get_('c:' + code); },
  putCls: function (c) { put_('c:' + c.code, c); },
  getTeam: function (code, n) { return get_('t:' + code + ':' + n); },
  putTeam: function (code, t) { put_('t:' + code + ':' + t.team, t); },
  getTeams: function (code, ns) {
    var keys = ns.map(function (n) { return 't:' + code + ':' + n; }), got = cache_().getAll(keys);
    return keys.map(function (k) { return got[k] ? JSON.parse(got[k]) : get_(k); });
  },
  getAns: function (code) { return get_('a:' + code); },
  putAns: function (code, a) { put_('a:' + code, a); },
  // 문제 세트는 크기가 커서(사진) 시트 sets 탭에 나눠 저장하고, 캐시에도 나눠 둔다
  putSet: function (code, set) {
    var s = JSON.stringify(set), parts = [];
    for (var i = 0; i < s.length; i += CHUNK) parts.push(s.slice(i, i + CHUNK));
    var sh = sheet_('sets', ['수업코드', '시각', '사건 이름', '조각 수', '내용…']);
    sh.appendRow([code, new Date(), set.caseName || set.title || '', parts.length].concat(parts.map(function (p) { return '~' + p; })));
    var c = {}; parts.forEach(function (p, j) { c['s:' + code + ':' + j] = p; }); c['s:' + code] = String(parts.length);
    try { cache_().putAll(c, 21600); } catch (e) { }
  },
  getSet: function (code) {
    var n = Number(cache_().get('s:' + code) || 0), parts = [];
    if (n) {
      var keys = []; for (var i = 0; i < n; i++) keys.push('s:' + code + ':' + i);
      var got = cache_().getAll(keys);
      parts = keys.map(function (k) { return got[k]; });
      if (parts.every(function (p) { return p != null; })) return JSON.parse(parts.join(''));
    }
    var sh = sheet_('sets', ['수업코드', '시각', '사건 이름', '조각 수', '내용…']), vals = sh.getDataRange().getValues();
    for (var r = vals.length - 1; r >= 1; r--) {
      if (String(vals[r][0]) === code) {
        var cnt = Number(vals[r][3]); parts = vals[r].slice(4, 4 + cnt).map(unTilde_);
        var c = {}; parts.forEach(function (p, j) { c['s:' + code + ':' + j] = p; }); c['s:' + code] = String(cnt);
        try { cache_().putAll(c, 21600); } catch (e) { }
        return JSON.parse(parts.join(''));
      }
    }
    return null;
  },
  // 사건 서랍: 시트 drawer 탭에 사건마다 한 줄(같은 id는 그 줄을 고쳐 씀)
  dIndex: function () {
    var sh = sheet_('drawer', DRAWER_HEAD), n = sh.getLastRow();
    if (n < 2) return [];
    return sh.getRange(2, 1, n - 1, 4).getValues().filter(function (r) { return r[0]; })
      .map(function (r) { return { id: String(r[0]), updated: Number(r[1]) || 0, name: String(r[2]), del: r[3] ? 1 : 0 }; });
  },
  dGet: function (id) {
    var sh = sheet_('drawer', DRAWER_HEAD), n = sh.getLastRow();
    if (n < 2) return null;
    var ids = sh.getRange(2, 1, n - 1, 1).getValues();
    for (var i = 0; i < ids.length; i++) if (String(ids[i][0]) === id) {
      var row = i + 2, head = sh.getRange(row, 1, 1, 5).getValues()[0], cnt = Number(head[4]);
      if (head[3] || !cnt) return null;
      var parts = sh.getRange(row, 6, 1, cnt).getValues()[0].map(unTilde_);
      return JSON.parse(parts.join(''));
    }
    return null;
  },
  dPut: function (id, meta, set) {
    var sh = sheet_('drawer', DRAWER_HEAD), parts = [];
    if (set) { var s = JSON.stringify(set); for (var i = 0; i < s.length; i += CHUNK) parts.push('~' + s.slice(i, i + CHUNK)); }
    var vals = [id, meta.updated, meta.name, meta.del ? 1 : '', parts.length].concat(parts);
    var n = sh.getLastRow(), row = 0;
    if (n >= 2) { var ids = sh.getRange(2, 1, n - 1, 1).getValues(); for (var j = 0; j < ids.length; j++) if (String(ids[j][0]) === id) { row = j + 2; break; } }
    if (!row) row = n + 1;
    else { var w = sh.getLastColumn(); if (w > 0) sh.getRange(row, 1, 1, w).clearContent(); }
    if (sh.getMaxColumns() < vals.length) sh.insertColumnsAfter(sh.getMaxColumns(), vals.length - sh.getMaxColumns());
    if (sh.getMaxRows() < row) sh.insertRowsAfter(sh.getMaxRows(), row - sh.getMaxRows());
    var rg = sh.getRange(row, 1, 1, vals.length);
    rg.setNumberFormat('@'); rg.setValues([vals]);
  },
  log: function (rows) {
    var sh = sheet_('log', LOG_HEAD);
    sh.getRange(sh.getLastRow() + 1, 1, rows.length, LOG_HEAD.length).setValues(rows.map(function (r) { while (r.length < LOG_HEAD.length) r.push(''); return r.slice(0, LOG_HEAD.length); }));
  },
  lock: function (fn) { var l = LockService.getScriptLock(); l.waitLock(15000); try { return fn(); } finally { l.releaseLock(); } }
};

// 30일 지난 수업 기록(속성)은 새 수업을 열 때 지운다. 시트 기록은 그대로 남는다.
function cleanup_(now) {
  var all = props_().getProperties(), old = [];
  Object.keys(all).forEach(function (k) {
    if (k.indexOf('c:') !== 0) return;
    try { if (now - JSON.parse(all[k]).created > 30 * 86400000) old.push(k.slice(2)); } catch (e) { }
  });
  old.forEach(function (code) {
    Object.keys(all).forEach(function (k) { if (k === 'c:' + code || k === 'a:' + code || k.indexOf('t:' + code + ':') === 0) props_().deleteProperty(k); });
  });
}

function doPost(e) {
  var q = {};
  try { q = JSON.parse(e.postData.contents); } catch (err) { }
  var now = Date.now(), res;
  if (q.a === 'open' && String(q.pin) === TEACHER_PIN) { try { cleanup_(now); } catch (err) { } }
  try { res = SERVER.handle(DB, q, now, { pin: TEACHER_PIN, sha: sha_ }); } catch (err) { res = { err: 'server', msg: String(err) }; }
  return ContentService.createTextOutput(JSON.stringify(res)).setMimeType(ContentService.MimeType.JSON);
}
function doGet() { return ContentService.createTextOutput('사건 파일 서버 작동 중'); }
