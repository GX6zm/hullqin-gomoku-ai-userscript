// ==UserScript==
// @name         HullQin 五子棋 AI 自动下棋助手（v4.1 宗师棋力+精准识盘版）
// @namespace    https://game.hullqin.cn/
// @homepageURL  https://github.com/GX6zm/hullqin-gomoku-ai-userscript
// @supportURL   https://github.com/GX6zm/hullqin-gomoku-ai-userscript/issues
// @updateURL    https://raw.githubusercontent.com/GX6zm/hullqin-gomoku-ai-userscript/main/%E4%BA%94%E5%AD%90%E6%A3%8BAI_v4.1_%E8%A1%A5%E5%85%A8%E7%89%88.user.js
// @downloadURL  https://raw.githubusercontent.com/GX6zm/hullqin-gomoku-ai-userscript/main/%E4%BA%94%E5%AD%90%E6%A3%8BAI_v4.1_%E8%A1%A5%E5%85%A8%E7%89%88.user.js
// @version      4.2.0
// @description  宗师棋力引擎 + 真实SVG渐变色亮度识盘 + CTM坐标变换 + 黑白子数异常熔断防盲棋。
// @author       Gemini
// @match        https://game.hullqin.cn/wzq*
// @grant        none
// @run-at       document-idle
// ==/UserScript==

(function () {
  'use strict';

  const SIZE = 15;
  const EMPTY = 0;
  const BLACK = 1;
  const WHITE = 2;
  const COLS = 'ABCDEFGHIJKLMNO';

  // =========================================================
  // 1. 风格档位配置（保守 / 自动 / 激进）
  // =========================================================
  const MODES = {
    conservative: {
      id: 'conservative',
      label: '保守',
      desc: '铁壁控盘：高防守系数，严防对手VCF/四三架，偏好八卦厚势',
      attackWeight: 0.9,
      defenseWeight: 1.44,
      maxDepth: 14,
      vcfDepth: 20,
      vctDepth: 8,
      vctBudget: 140,
      oppVcfDepth: 16,
      knightBonus: 240,
      diagonalBonus: 70,
      doubleThreeAggro: 1.0,
    },
    auto: {
      id: 'auto',
      label: '自动',
      desc: '动态平衡：实时感知全盘72线势能，顺风强杀、逆风铁壁',
      attackWeight: 1.08,
      defenseWeight: 1.12,
      maxDepth: 14,
      vcfDepth: 22,
      vctDepth: 10,
      vctBudget: 190,
      oppVcfDepth: 14,
      knightBonus: 130,
      diagonalBonus: 140,
      doubleThreeAggro: 1.12,
    },
    aggressive: {
      id: 'aggressive',
      label: '激进',
      desc: '极限抢攻：24层VCF + 深度完备VCT算杀，花月/浦月斜三猛攻',
      attackWeight: 1.4,
      defenseWeight: 0.88,
      maxDepth: 14,
      vcfDepth: 24,
      vctDepth: 12,
      vctBudget: 240,
      oppVcfDepth: 12,
      knightBonus: 55,
      diagonalBonus: 250,
      doubleThreeAggro: 1.28,
    },
  };

  // =========================================================
  // 2. 脚本状态与持久化设置
  // =========================================================
  const STORAGE_KEY = 'hullqin_wzq_ai_v4_settings';
  const defaultSettings = {
    mode: 'auto',
    autoPlay: false,
    showHint: true,
    ponder: true,
    renjuForbidden: false,
    thinkMs: 1200,
    delayMs: 250,
    myColor: 0,
    minimized: false,
  };

  let settings = loadSettings();
  let isThinking = false;
  let isPondering = false;
  let lastMoveSignature = '';
  let lastPonderSig = '';
  let lastResult = null;
  let statusText = '等待进入对局…';
  let tacticText = '—';
  let statsText = 'v4.1 引擎就绪（Web Worker）';
  let boardCountText = '黑0 / 白0';
  let lastDiagLogTime = 0;
  let uiRefs = {};
  let boardObserver = null;
  let observedSvg = null;
  let workerReqId = 0;
  let uiReady = false;
  let settingsRevision = 0;

  function loadSettings() {
    try {
      const raw = localStorage.getItem(STORAGE_KEY);
      if (raw) return { ...defaultSettings, ...JSON.parse(raw) };
    } catch (_) {}
    return { ...defaultSettings };
  }

  function saveSettings() {
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify(settings));
    } catch (_) {}
  }

  function coordToText(r, c) {
    return `${COLS[c]}${SIZE - r}`;
  }

  // =========================================================
  // 3. v4 宗师棋力引擎核心（完全自包含，运行于内联 Web Worker）
  // =========================================================
  function createEngineCore() {
    const N = 15;
    const CELLS = 225;
    const EMPTY_C = 0;
    const BLACK_C = 1;
    const WHITE_C = 2;
    const DIRS = [
      [0, 1],
      [1, 0],
      [1, 1],
      [1, -1],
    ];

    const PT_NONE = 0;
    const PT_LIVE_ONE = 1;
    const PT_SLEEP_TWO = 2;
    const PT_LIVE_TWO = 3;
    const PT_SLEEP_THREE = 4;
    const PT_LIVE_THREE = 5;
    const PT_RUSH_FOUR = 6;
    const PT_LIVE_FOUR = 7;
    const PT_FIVE = 8;
    const PT_OVERLINE = 9;

    const PT_SCORE = new Int32Array([0, 15, 130, 860, 1150, 8800, 13500, 130000, 450000, 450000]);

    const COMBO_DOUBLE_FOUR = 125000;
    const COMBO_FOUR_THREE = 105000;
    const COMBO_DOUBLE_THREE = 42000;
    const COMBO_FOUR_THREE_SETUP = 6200;
    const COMBO_DOUBLE_TWO = 2100;
    const WIN_SCORE = 100000000;
    const MATE_BOUND = WIN_SCORE - 500000;
    const INF_SCORE = 200000000;

    // 3.1 精确推演双 6561 查表
    const LINE_TYPE_FREE = new Uint8Array(6561);
    const LINE_TYPE_RENJU = new Uint8Array(6561);

    (function buildExactPatternTables() {
      const arr = new Uint8Array(9);

      function runThrough(pos) {
        let len = 1;
        for (let i = pos - 1; i >= 0 && arr[i] === 1; i--) len++;
        for (let i = pos + 1; i < 9 && arr[i] === 1; i++) len++;
        return len;
      }

      function countWinSpots(isRenjuBlack) {
        let wins = 0;
        for (let j = 0; j < 9; j++) {
          if (arr[j] !== 0) continue;
          arr[j] = 1;
          const r = runThrough(j);
          arr[j] = 0;
          if (isRenjuBlack ? r === 5 : r >= 5) wins++;
        }
        return wins;
      }

      function classify(isRenjuBlack) {
        const r4 = runThrough(4);
        if (r4 > 5) return isRenjuBlack ? PT_OVERLINE : PT_FIVE;
        if (r4 === 5) return PT_FIVE;

        const w0 = countWinSpots(isRenjuBlack);
        if (w0 >= 2) return PT_LIVE_FOUR;
        if (w0 === 1) return PT_RUSH_FOUR;

        let lfMakers = 0;
        let rfMakers = 0;
        for (let j = 0; j < 9; j++) {
          if (arr[j] !== 0) continue;
          arr[j] = 1;
          const rj = runThrough(j);
          if (!(isRenjuBlack && rj > 5)) {
            const w1 = countWinSpots(isRenjuBlack);
            if (w1 >= 2) lfMakers++;
            else if (w1 === 1) rfMakers++;
          }
          arr[j] = 0;
        }
        if (lfMakers >= 1) return PT_LIVE_THREE;
        if (rfMakers >= 1) return PT_SLEEP_THREE;

        let ltMakers = 0;
        let stMakers = 0;
        for (let j = 0; j < 9; j++) {
          if (arr[j] !== 0) continue;
          arr[j] = 1;
          let makesLT = false;
          let makesST = false;
          for (let k = 0; k < 9; k++) {
            if (arr[k] !== 0) continue;
            arr[k] = 1;
            const rk = runThrough(k);
            if (!(isRenjuBlack && rk > 5)) {
              const w2 = countWinSpots(isRenjuBlack);
              if (w2 >= 2) {
                makesLT = true;
                arr[k] = 0;
                break;
              } else if (w2 === 1) {
                makesST = true;
              }
            }
            arr[k] = 0;
          }
          arr[j] = 0;
          if (makesLT) ltMakers++;
          else if (makesST) stMakers++;
        }
        if (ltMakers >= 1) return PT_LIVE_TWO;
        if (stMakers >= 1) return PT_SLEEP_TWO;

        let span = 1;
        for (let i = 3; i >= 0 && arr[i] !== 2; i--) span++;
        for (let i = 5; i < 9 && arr[i] !== 2; i++) span++;
        if (span >= 5 && arr[3] === 0 && arr[5] === 0) return PT_LIVE_ONE;
        return PT_NONE;
      }

      for (let code = 0; code < 6561; code++) {
        let tmp = code;
        for (let i = 8; i >= 0; i--) {
          if (i === 4) {
            arr[4] = 1;
            continue;
          }
          arr[i] = tmp % 3;
          tmp = (tmp - arr[i]) / 3;
        }
        LINE_TYPE_FREE[code] = classify(false);
        LINE_TYPE_RENJU[code] = classify(true);
      }
    })();

    // 3.2 72 整线
    const LINES = [];
    const LINE_IS_DIAG = [];
    const CELL_LINES = Array.from({ length: CELLS }, () => []);

    (function build72Lines() {
      const addLine = (cells, isDiag) => {
        if (cells.length < 5) return;
        const id = LINES.length;
        LINES.push(new Uint8Array(cells));
        LINE_IS_DIAG.push(isDiag ? 1 : 0);
        for (const idx of cells) CELL_LINES[idx].push(id);
      };
      for (let r = 0; r < N; r++) {
        const arr = [];
        for (let c = 0; c < N; c++) arr.push(r * N + c);
        addLine(arr, false);
      }
      for (let c = 0; c < N; c++) {
        const arr = [];
        for (let r = 0; r < N; r++) arr.push(r * N + c);
        addLine(arr, false);
      }
      for (let k = -10; k <= 10; k++) {
        const arr = [];
        for (let r = 0; r < N; r++) {
          const c = r - k;
          if (c >= 0 && c < N) arr.push(r * N + c);
        }
        addLine(arr, true);
      }
      for (let s = 4; s <= 24; s++) {
        const arr = [];
        for (let r = 0; r < N; r++) {
          const c = s - r;
          if (c >= 0 && c < N) arr.push(r * N + c);
        }
        addLine(arr, true);
      }
    })();

    const NUM_LINES = LINES.length;
    const CELL_LINES_TYPED = CELL_LINES.map((arr) => new Uint8Array(arr));

    // 3.3 Zobrist + TT
    const zobHi = new Uint32Array(CELLS * 3);
    const zobLo = new Uint32Array(CELLS * 3);
    const zobSideHi = new Uint32Array(3);
    const zobSideLo = new Uint32Array(3);
    const zobProfileHi = new Uint32Array(16);
    const zobProfileLo = new Uint32Array(16);

    (function initZobrist() {
      let seed = 0x9e3779b9;
      const nextU32 = () => {
        seed ^= seed << 13;
        seed ^= seed >>> 17;
        seed ^= seed << 5;
        return seed >>> 0;
      };
      for (let i = 0; i < CELLS * 3; i++) {
        zobHi[i] = nextU32();
        zobLo[i] = nextU32();
      }
      for (let i = 0; i < 3; i++) {
        zobSideHi[i] = nextU32();
        zobSideLo[i] = nextU32();
      }
      for (let i = 0; i < 16; i++) {
        zobProfileHi[i] = nextU32();
        zobProfileLo[i] = nextU32();
      }
    })();

    const TT_SIZE = 1 << 19;
    const TT_MASK = TT_SIZE - 1;
    const TT_EXACT = 1;
    const TT_LOWER = 2;
    const TT_UPPER = 3;

    const ttKeyHi = new Uint32Array(TT_SIZE);
    const ttKeyLo = new Uint32Array(TT_SIZE);
    const ttDepth = new Int8Array(TT_SIZE);
    const ttFlag = new Uint8Array(TT_SIZE);
    const ttVal = new Int32Array(TT_SIZE);
    const ttMove = new Int16Array(TT_SIZE);
    const ttGen = new Uint16Array(TT_SIZE);
    let currentGen = 1;

    const VCF_TT_SIZE = 1 << 16;
    const VCF_TT_MASK = VCF_TT_SIZE - 1;
    const vcfKeyHi = new Uint32Array(VCF_TT_SIZE);
    const vcfKeyLo = new Uint32Array(VCF_TT_SIZE);
    const vcfDepthArr = new Int8Array(VCF_TT_SIZE);
    const vcfResArr = new Int16Array(VCF_TT_SIZE);
    const vcfGenArr = new Uint16Array(VCF_TT_SIZE);
    let vcfGen = 1;

    const VCT_TT_SIZE = 1 << 16;
    const VCT_TT_MASK = VCT_TT_SIZE - 1;
    const vctKeyHi = new Uint32Array(VCT_TT_SIZE);
    const vctKeyLo = new Uint32Array(VCT_TT_SIZE);
    const vctDepthArr = new Int8Array(VCT_TT_SIZE);
    const vctResArr = new Int16Array(VCT_TT_SIZE);
    const vctGenArr = new Uint16Array(VCT_TT_SIZE);
    let vctGen = 1;

    const POS_WEIGHT = new Int16Array(CELLS);
    const NEIGHBORS2 = new Array(CELLS);
    const KNIGHT_LINKS = new Array(CELLS);
    const KNIGHT_OFFSETS = [
      [-2, -1],
      [-2, 1],
      [-1, -2],
      [-1, 2],
      [1, -2],
      [1, 2],
      [2, -1],
      [2, 1],
    ];
    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        const idx = r * N + c;
        const d = Math.abs(r - 7) + Math.abs(c - 7);
        POS_WEIGHT[idx] = Math.max(0, 14 - d) * 18;
        const nb = [];
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) {
            if (dr === 0 && dc === 0) continue;
            const nr = r + dr;
            const nc = c + dc;
            if (nr >= 0 && nr < N && nc >= 0 && nc < N) nb.push(nr * N + nc);
          }
        }
        NEIGHBORS2[idx] = new Uint8Array(nb);
        const kn = [];
        for (const [dr, dc] of KNIGHT_OFFSETS) {
          const nr = r + dr;
          const nc = c + dc;
          if (nr >= 0 && nr < N && nc >= 0 && nc < N) kn.push(nr * N + nc);
        }
        KNIGHT_LINKS[idx] = new Uint8Array(kn);
      }
    }

    // 3.4 增量状态
    const board = new Uint8Array(CELLS);
    const nearCount = new Uint8Array(CELLS);
    const dirTypeB = new Uint8Array(CELLS * 4);
    const dirTypeW = new Uint8Array(CELLS * 4);
    const knightCountB = new Uint8Array(CELLS);
    const knightCountW = new Uint8Array(CELLS);
    const scoreB = new Int32Array(CELLS);
    const scoreW = new Int32Array(CELLS);
    const metaB = new Uint16Array(CELLS);
    const metaW = new Uint16Array(CELLS);

    const lineScoreB = new Int32Array(NUM_LINES);
    const lineScoreW = new Int32Array(NUM_LINES);
    const lineLF_B = new Uint8Array(NUM_LINES);
    const lineRF_B = new Uint8Array(NUM_LINES);
    const lineLT_B = new Uint8Array(NUM_LINES);
    const lineST_B = new Uint8Array(NUM_LINES);
    const lineLF_W = new Uint8Array(NUM_LINES);
    const lineRF_W = new Uint8Array(NUM_LINES);
    const lineLT_W = new Uint8Array(NUM_LINES);
    const lineST_W = new Uint8Array(NUM_LINES);

    let lineTotalB = 0,
      lineTotalW = 0;
    let totLFB = 0,
      totRFB = 0,
      totLTB = 0,
      totSTB = 0;
    let totLFW = 0,
      totRFW = 0,
      totLTW = 0,
      totSTW = 0;
    let shapeBonusB = 0,
      shapeBonusW = 0;
    let hashHi = 0,
      hashLo = 0;
    let profileHashHi = 0,
      profileHashLo = 0;
    let renjuForbidden = false;
    let activeCfg = null;

    function calcDirType(r, c, d, color) {
      const dr = DIRS[d][0];
      const dc = DIRS[d][1];
      let code = 0;
      for (let k = -4; k <= 4; k++) {
        if (k === 0) continue;
        const nr = r + dr * k;
        const nc = c + dc * k;
        let cellCode = 2;
        if (nr >= 0 && nr < N && nc >= 0 && nc < N) {
          const v = board[nr * N + nc];
          cellCode = v === EMPTY_C ? 0 : v === color ? 1 : 2;
        }
        code = code * 3 + cellCode;
      }
      return renjuForbidden && color === BLACK_C ? LINE_TYPE_RENJU[code] : LINE_TYPE_FREE[code];
    }

    function isExactForbiddenBlack(idx, depth) {
      if (!renjuForbidden || board[idx] !== EMPTY_C) return false;
      const r = (idx / N) | 0;
      const c = idx - r * N;
      let five = 0,
        overline = 0,
        fours = 0,
        ltCount = 0,
        ltDirs = 0;

      for (let d = 0; d < 4; d++) {
        const t = calcDirType(r, c, d, BLACK_C);
        if (t === PT_FIVE) five++;
        else if (t === PT_OVERLINE) overline++;
        else if (t === PT_LIVE_FOUR || t === PT_RUSH_FOUR) fours++;
        else if (t === PT_LIVE_THREE) {
          ltCount++;
          ltDirs |= 1 << d;
        }
      }
      if (five > 0) return false;
      if (overline > 0 || fours >= 2) return true;
      if (ltCount < 2) return false;
      if (depth >= 2) return true;

      board[idx] = BLACK_C;
      let realLiveThrees = 0;
      for (let d = 0; d < 4; d++) {
        if (!(ltDirs & (1 << d))) continue;
        const dr = DIRS[d][0];
        const dc = DIRS[d][1];
        let canFormLiveFour = false;
        for (let k = -3; k <= 3; k++) {
          if (k === 0) continue;
          const nr = r + dr * k;
          const nc = c + dc * k;
          if (nr < 0 || nr >= N || nc < 0 || nc >= N) continue;
          const nIdx = nr * N + nc;
          if (board[nIdx] !== EMPTY_C) continue;
          if (calcDirType(nr, nc, d, BLACK_C) === PT_LIVE_FOUR && !isExactForbiddenBlack(nIdx, depth + 1)) {
            canFormLiveFour = true;
            break;
          }
        }
        if (canFormLiveFour) realLiveThrees++;
      }
      board[idx] = EMPTY_C;
      return realLiveThrees >= 2;
    }

    function rebuildCellMeta(idx, color) {
      const base = idx << 2;
      const dt = color === BLACK_C ? dirTypeB : dirTypeW;
      let sc = POS_WEIGHT[idx];
      let five = 0,
        overline = 0,
        liveFour = 0,
        rushFour = 0,
        liveThree = 0,
        sleepThree = 0,
        liveTwo = 0;
      const diagB = activeCfg.diagonalBonus;

      for (let d = 0; d < 4; d++) {
        const t = dt[base + d];
        sc += PT_SCORE[t];
        if (d >= 2 && (t === PT_LIVE_TWO || t === PT_LIVE_THREE || t === PT_SLEEP_THREE)) sc += diagB;
        if (t === PT_FIVE) five++;
        else if (t === PT_OVERLINE) overline++;
        else if (t === PT_LIVE_FOUR) liveFour++;
        else if (t === PT_RUSH_FOUR) rushFour++;
        else if (t === PT_LIVE_THREE) liveThree++;
        else if (t === PT_SLEEP_THREE) sleepThree++;
        else if (t === PT_LIVE_TWO) liveTwo++;
      }

      let forbidden = 0;
      if (renjuForbidden && color === BLACK_C) {
        if (five === 0 && (overline > 0 || liveFour + rushFour >= 2)) forbidden = 1;
        else if (five === 0 && liveThree >= 2) forbidden = isExactForbiddenBlack(idx, 0) ? 1 : 0;
      }

      const realFive = five > 0 || (overline > 0 && !forbidden) ? 1 : 0;
      let killerCombo = 0;

      if (forbidden) {
        sc = 0;
      } else {
        if (realFive) sc += 450000;
        else if (liveFour > 0) {
          sc += 130000;
          killerCombo = 1;
        } else if (rushFour >= 2) {
          sc += COMBO_DOUBLE_FOUR;
          killerCombo = 1;
        } else if (rushFour >= 1 && liveThree >= 1) {
          sc += COMBO_FOUR_THREE;
          killerCombo = 1;
        } else if (liveThree >= 2) sc += (COMBO_DOUBLE_THREE * activeCfg.doubleThreeAggro) | 0;
        else if (sleepThree >= 1 && liveTwo >= 1) sc += COMBO_FOUR_THREE_SETUP;
        else if (liveTwo >= 2) sc += COMBO_DOUBLE_TWO;

        const knHits = color === BLACK_C ? knightCountB[idx] : knightCountW[idx];
        if (knHits > 0) sc += knHits * activeCfg.knightBonus;
      }

      const rfCap = rushFour > 3 ? 3 : rushFour;
      const ltCap = liveThree > 3 ? 3 : liveThree;
      const meta =
        (realFive ? 1 : 0) |
        (liveFour > 0 ? 2 : 0) |
        (rfCap << 2) |
        (ltCap << 4) |
        (sleepThree > 0 ? 64 : 0) |
        (liveTwo > 0 ? 128 : 0) |
        (forbidden ? 256 : 0) |
        (killerCombo ? 512 : 0);

      if (color === BLACK_C) {
        scoreB[idx] = sc;
        metaB[idx] = meta;
      } else {
        scoreW[idx] = sc;
        metaW[idx] = meta;
      }
    }

    function evalWholeLine(lid, color) {
      const cells = LINES[lid];
      const len = cells.length;
      const isDiag = LINE_IS_DIAG[lid];
      const diagB = activeCfg.diagonalBonus;
      let total = 0,
        lf = 0,
        rf = 0,
        lt = 0,
        st = 0,
        i = 0;

      while (i < len) {
        if (board[cells[i]] !== color) {
          i++;
          continue;
        }
        const start = i;
        while (i < len && board[cells[i]] === color) i++;
        const end = i - 1;
        const count = end - start + 1;

        if (count >= 5) {
          total += 550000;
          lf++;
          continue;
        }

        let leftEmpty = 0,
          p = start - 1;
        while (p >= 0 && board[cells[p]] === EMPTY_C) {
          leftEmpty++;
          p--;
        }
        let rightEmpty = 0;
        p = end + 1;
        while (p < len && board[cells[p]] === EMPTY_C) {
          rightEmpty++;
          p++;
        }

        if (rightEmpty === 1 && end + 2 < len && board[cells[end + 2]] === color) {
          let q = end + 2;
          while (q < len && board[cells[q]] === color) q++;
          const jumpRight = q - (end + 2);
          let afterJumpEmpty = 0;
          while (q < len && board[cells[q]] === EMPTY_C) {
            afterJumpEmpty++;
            q++;
          }
          const combined = count + jumpRight;
          if (combined >= 4) {
            total += 16500;
            rf++;
            i = end + 2 + jumpRight;
            continue;
          } else if (combined === 3) {
            if (leftEmpty >= 1 && afterJumpEmpty >= 1) {
              total += 8600 + (isDiag ? diagB : 0);
              lt++;
            } else if (leftEmpty + afterJumpEmpty >= 1) {
              total += 1250;
              st++;
            }
            i = end + 2 + jumpRight;
            continue;
          } else if (combined === 2) {
            if (afterJumpEmpty === 1 && end + 4 < len && board[cells[end + 4]] === color) {
              total += 1850;
              st++;
              i = end + 5;
              continue;
            }
            if (leftEmpty >= 1 && afterJumpEmpty >= 1 && leftEmpty + afterJumpEmpty >= 3) {
              total += 760 + (isDiag ? diagB >> 1 : 0);
              i = end + 2 + jumpRight;
              continue;
            }
          }
        }

        if (
          count === 1 &&
          leftEmpty >= 1 &&
          rightEmpty === 2 &&
          end + 4 < len &&
          board[cells[end + 3]] === color &&
          board[cells[end + 4]] === EMPTY_C
        ) {
          total += 520 + (isDiag ? diagB >> 2 : 0);
          i = end + 4;
          continue;
        }

        if (count + leftEmpty + rightEmpty < 5) continue;

        const openEnds = (leftEmpty > 0 ? 1 : 0) + (rightEmpty > 0 ? 1 : 0);
        if (count === 4) {
          if (openEnds === 2) {
            total += 160000;
            lf++;
          } else if (openEnds === 1) {
            total += 17000;
            rf++;
          }
        } else if (count === 3) {
          if (openEnds === 2 && leftEmpty + rightEmpty >= 3) {
            total += 9800 + (isDiag ? diagB : 0);
            lt++;
          } else {
            total += 1450;
            st++;
          }
        } else if (count === 2) {
          if (openEnds === 2 && leftEmpty + rightEmpty >= 4) total += 1000 + (isDiag ? diagB >> 1 : 0);
          else if (openEnds >= 1) total += 150;
        } else if (count === 1 && openEnds === 2) {
          total += 22;
        }
      }

      if (color === BLACK_C) {
        lineScoreB[lid] = total;
        lineLF_B[lid] = lf;
        lineRF_B[lid] = rf;
        lineLT_B[lid] = lt;
        lineST_B[lid] = st;
      } else {
        lineScoreW[lid] = total;
        lineLF_W[lid] = lf;
        lineRF_W[lid] = rf;
        lineLT_W[lid] = lt;
        lineST_W[lid] = st;
      }
    }

    function updateAffected(idx) {
      const cl = CELL_LINES_TYPED[idx];
      for (let i = 0; i < cl.length; i++) {
        const lid = cl[i];
        lineTotalB -= lineScoreB[lid];
        totLFB -= lineLF_B[lid];
        totRFB -= lineRF_B[lid];
        totLTB -= lineLT_B[lid];
        totSTB -= lineST_B[lid];
        lineTotalW -= lineScoreW[lid];
        totLFW -= lineLF_W[lid];
        totRFW -= lineRF_W[lid];
        totLTW -= lineLT_W[lid];
        totSTW -= lineST_W[lid];
        evalWholeLine(lid, BLACK_C);
        evalWholeLine(lid, WHITE_C);
        lineTotalB += lineScoreB[lid];
        totLFB += lineLF_B[lid];
        totRFB += lineRF_B[lid];
        totLTB += lineLT_B[lid];
        totSTB += lineST_B[lid];
        lineTotalW += lineScoreW[lid];
        totLFW += lineLF_W[lid];
        totRFW += lineRF_W[lid];
        totLTW += lineLT_W[lid];
        totSTW += lineST_W[lid];
      }

      const r = (idx / N) | 0;
      const c = idx - r * N;
      for (let d = 0; d < 4; d++) {
        const dr = DIRS[d][0];
        const dc = DIRS[d][1];
        for (let k = -4; k <= 4; k++) {
          if (k === 0) continue;
          const nr = r + dr * k;
          const nc = c + dc * k;
          if (nr < 0 || nr >= N || nc < 0 || nc >= N) continue;
          const nIdx = nr * N + nc;
          if (board[nIdx] !== EMPTY_C) continue;
          const slot = (nIdx << 2) + d;
          dirTypeB[slot] = calcDirType(nr, nc, d, BLACK_C);
          dirTypeW[slot] = calcDirType(nr, nc, d, WHITE_C);
          rebuildCellMeta(nIdx, BLACK_C);
          rebuildCellMeta(nIdx, WHITE_C);
        }
      }
    }

    function makeMove(idx, color) {
      board[idx] = color;
      scoreB[idx] = 0;
      scoreW[idx] = 0;
      metaB[idx] = 0;
      metaW[idx] = 0;
      hashHi = (hashHi ^ zobHi[idx * 3 + color]) >>> 0;
      hashLo = (hashLo ^ zobLo[idx * 3 + color]) >>> 0;

      const kn = KNIGHT_LINKS[idx];
      const knArr = color === BLACK_C ? knightCountB : knightCountW;
      let knHits = 0;
      for (let i = 0; i < kn.length; i++) {
        const kIdx = kn[i];
        knArr[kIdx]++;
        if (board[kIdx] === color) knHits++;
        else if (board[kIdx] === EMPTY_C) rebuildCellMeta(kIdx, color);
      }
      const bonus = POS_WEIGHT[idx] + knHits * activeCfg.knightBonus;
      if (color === BLACK_C) shapeBonusB += bonus;
      else shapeBonusW += bonus;

      const nb = NEIGHBORS2[idx];
      for (let i = 0; i < nb.length; i++) nearCount[nb[i]]++;
      updateAffected(idx);
    }

    function unmakeMove(idx, color) {
      const kn = KNIGHT_LINKS[idx];
      const knArr = color === BLACK_C ? knightCountB : knightCountW;
      let knHits = 0;
      for (let i = 0; i < kn.length; i++) {
        const kIdx = kn[i];
        knArr[kIdx]--;
        if (board[kIdx] === color) knHits++;
        else if (board[kIdx] === EMPTY_C) rebuildCellMeta(kIdx, color);
      }
      const bonus = POS_WEIGHT[idx] + knHits * activeCfg.knightBonus;
      if (color === BLACK_C) shapeBonusB -= bonus;
      else shapeBonusW -= bonus;

      board[idx] = EMPTY_C;
      hashHi = (hashHi ^ zobHi[idx * 3 + color]) >>> 0;
      hashLo = (hashLo ^ zobLo[idx * 3 + color]) >>> 0;

      const nb = NEIGHBORS2[idx];
      for (let i = 0; i < nb.length; i++) nearCount[nb[i]]--;

      const r = (idx / N) | 0;
      const c = idx - r * N;
      const base = idx << 2;
      for (let d = 0; d < 4; d++) {
        dirTypeB[base + d] = calcDirType(r, c, d, BLACK_C);
        dirTypeW[base + d] = calcDirType(r, c, d, WHITE_C);
      }
      rebuildCellMeta(idx, BLACK_C);
      rebuildCellMeta(idx, WHITE_C);
      updateAffected(idx);
    }

    function loadBoard(rawBoard, forbiddenFlag, cfg, profileId) {
      renjuForbidden = !!forbiddenFlag;
      activeCfg = cfg;
      profileHashHi = zobProfileHi[profileId & 15];
      profileHashLo = zobProfileLo[profileId & 15];

      board.fill(EMPTY_C);
      nearCount.fill(0);
      knightCountB.fill(0);
      knightCountW.fill(0);
      dirTypeB.fill(0);
      dirTypeW.fill(0);
      scoreB.fill(0);
      scoreW.fill(0);
      metaB.fill(0);
      metaW.fill(0);
      lineTotalB = lineTotalW = 0;
      totLFB = totRFB = totLTB = totSTB = 0;
      totLFW = totRFW = totLTW = totSTW = 0;
      shapeBonusB = shapeBonusW = 0;
      hashHi = hashLo = 0;

      for (let r = 0; r < N; r++) {
        for (let c = 0; c < N; c++) {
          const v = rawBoard[r][c];
          if (v !== EMPTY_C) {
            const idx = r * N + c;
            board[idx] = v;
            hashHi = (hashHi ^ zobHi[idx * 3 + v]) >>> 0;
            hashLo = (hashLo ^ zobLo[idx * 3 + v]) >>> 0;
            if (v === BLACK_C) shapeBonusB += POS_WEIGHT[idx];
            else shapeBonusW += POS_WEIGHT[idx];
            const nb = NEIGHBORS2[idx];
            for (let i = 0; i < nb.length; i++) nearCount[nb[i]]++;
          }
        }
      }

      for (let idx = 0; idx < CELLS; idx++) {
        const v = board[idx];
        if (v === EMPTY_C) continue;
        const kn = KNIGHT_LINKS[idx];
        const knArr = v === BLACK_C ? knightCountB : knightCountW;
        for (let i = 0; i < kn.length; i++) {
          const kIdx = kn[i];
          knArr[kIdx]++;
          if (kIdx < idx && board[kIdx] === v) {
            if (v === BLACK_C) shapeBonusB += activeCfg.knightBonus;
            else shapeBonusW += activeCfg.knightBonus;
          }
        }
      }

      for (let lid = 0; lid < NUM_LINES; lid++) {
        evalWholeLine(lid, BLACK_C);
        evalWholeLine(lid, WHITE_C);
        lineTotalB += lineScoreB[lid];
        totLFB += lineLF_B[lid];
        totRFB += lineRF_B[lid];
        totLTB += lineLT_B[lid];
        totSTB += lineST_B[lid];
        lineTotalW += lineScoreW[lid];
        totLFW += lineLF_W[lid];
        totRFW += lineRF_W[lid];
        totLTW += lineLT_W[lid];
        totSTW += lineST_W[lid];
      }

      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C) continue;
        const r = (idx / N) | 0;
        const c = idx - r * N;
        const base = idx << 2;
        for (let d = 0; d < 4; d++) {
          dirTypeB[base + d] = calcDirType(r, c, d, BLACK_C);
          dirTypeW[base + d] = calcDirType(r, c, d, WHITE_C);
        }
        rebuildCellMeta(idx, BLACK_C);
        rebuildCellMeta(idx, WHITE_C);
      }
    }

    function evaluateLeaf(color, rootColor, ply) {
      const opp = color === BLACK_C ? WHITE_C : BLACK_C;
      const myM = color === BLACK_C ? metaB : metaW;
      const opM = opp === BLACK_C ? metaB : metaW;

      let myLiveFour = false,
        myFourThree = false,
        myAnyFour = false,
        opAnyFour = false,
        opLiveFourThreats = 0;

      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        const mm = myM[idx];
        const om = opM[idx];
        if (!(mm & 256)) {
          if (mm & 2 || ((mm >> 2) & 3) >= 2) myLiveFour = true;
          else if (mm & 512) myFourThree = true;
          if (mm & 2 || ((mm >> 2) & 3) >= 1) myAnyFour = true;
        }
        if (!(om & 256)) {
          if (om & 2 || ((om >> 2) & 3) >= 1) opAnyFour = true;
          if (om & 2 || om & 512) opLiveFourThreats++;
        }
      }

      if (myLiveFour) return WIN_SCORE - (ply + 2) * 1000;
      if (myFourThree && !opAnyFour) return WIN_SCORE - (ply + 4) * 1000;

      const bVal = lineTotalB + shapeBonusB;
      const wVal = lineTotalW + shapeBonusW;
      const rootVal =
        rootColor === BLACK_C
          ? (bVal * activeCfg.attackWeight - wVal * activeCfg.defenseWeight) | 0
          : (wVal * activeCfg.attackWeight - bVal * activeCfg.defenseWeight) | 0;

      let sc = color === rootColor ? rootVal : -rootVal;
      const myLT = color === BLACK_C ? totLTB : totLTW;
      const myRF = color === BLACK_C ? totRFB : totRFW;
      const opLT = opp === BLACK_C ? totLTB : totLTW;
      const opRF = opp === BLACK_C ? totRFB : totRFW;
      const opLF = opp === BLACK_C ? totLFB : totLFW;

      sc += 700;
      if (myRF > 0) sc += 4000 * (myRF > 2 ? 2 : myRF);
      if (myLT > 0 && opRF === 0 && opLF === 0) sc += 6200 * (myLT > 2 ? 2 : myLT);
      if (myLT >= 2 && !opAnyFour) sc += 18000;
      if (opLiveFourThreats >= 2 && !myAnyFour) sc -= 65000;
      else if (opLT >= 2 && !myAnyFour) sc -= 22000;

      return sc;
    }

    // 3.5 8 对称 26 开局定式库
    function applySym(r, c, sym) {
      let dr = r - 7,
        dc = c - 7;
      if (sym & 1) dr = -dr;
      if (sym & 2) dc = -dc;
      if (sym & 4) {
        const t = dr;
        dr = dc;
        dc = t;
      }
      return [7 + dr, 7 + dc];
    }

    function invSym(r, c, sym) {
      let dr = r - 7,
        dc = c - 7;
      if (sym & 4) {
        const t = dr;
        dr = dc;
        dc = t;
      }
      if (sym & 2) dc = -dc;
      if (sym & 1) dr = -dr;
      return [7 + dr, 7 + dc];
    }

    const OPENING_4TH_RULES = [
      { w: [6, 7], b: [5, 7], ans: [6, 8], name: '寒星定式·白4最强侧防' },
      { w: [6, 7], b: [5, 8], ans: [6, 8], name: '溪月定式·白4核心挡点' },
      { w: [6, 7], b: [5, 9], ans: [6, 8], name: '疏星定式·白4反压点' },
      { w: [6, 7], b: [6, 8], ans: [7, 8], name: '花月定式·白4最强抵抗' },
      { w: [6, 7], b: [6, 9], ans: [7, 8], name: '残月定式·白4截断防点' },
      { w: [6, 7], b: [7, 8], ans: [6, 8], name: '雨月定式·白4要害反制' },
      { w: [6, 7], b: [7, 9], ans: [6, 8], name: '金星定式·白4先手压制' },
      { w: [6, 7], b: [8, 7], ans: [8, 8], name: '松月定式·白4稳健抗衡' },
      { w: [6, 7], b: [8, 8], ans: [7, 8], name: '丘月定式·白4紧逼挡点' },
      { w: [6, 7], b: [8, 9], ans: [7, 8], name: '新月定式·白4牵制点' },
      { w: [6, 7], b: [9, 7], ans: [8, 8], name: '瑞星定式·白4斜翼防守' },
      { w: [6, 7], b: [9, 8], ans: [8, 8], name: '山月定式·白4强阻点' },
      { w: [6, 7], b: [9, 9], ans: [8, 8], name: '游星定式·白4中腹制衡' },
      { w: [6, 8], b: [5, 9], ans: [7, 8], name: '长星定式·白4要冲截杀' },
      { w: [6, 8], b: [6, 9], ans: [7, 8], name: '峡月定式·白4核心防点' },
      { w: [6, 8], b: [7, 9], ans: [7, 8], name: '恒星定式·白4阻断推进' },
      { w: [6, 8], b: [8, 9], ans: [7, 8], name: '水月定式·白4卡点牵制' },
      { w: [6, 8], b: [9, 9], ans: [8, 8], name: '流星定式·白4反制要点' },
      { w: [6, 8], b: [7, 8], ans: [8, 7], name: '云月定式·白4最强防点' },
      { w: [6, 8], b: [8, 8], ans: [7, 8], name: '浦月定式·白4最强抵抗' },
      { w: [6, 8], b: [9, 8], ans: [8, 8], name: '岚月定式·白4反抢先手' },
      { w: [6, 8], b: [8, 7], ans: [7, 6], name: '银月定式·白4外翼反击' },
      { w: [6, 8], b: [9, 7], ans: [8, 8], name: '明星定式·白4紧迫阻挡' },
      { w: [6, 8], b: [8, 6], ans: [7, 6], name: '斜月定式·白4稳健抗衡' },
      { w: [6, 8], b: [9, 6], ans: [8, 7], name: '名月定式·白4最强防守' },
      { w: [6, 8], b: [9, 5], ans: [8, 6], name: '彗星定式·白4反攻切入' },
    ];

    function tryOpeningBook(myColor, modeId) {
      const stones = [];
      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C) stones.push({ r: (idx / N) | 0, c: idx % N, color: board[idx] });
      }
      if (stones.length === 0 && myColor === BLACK_C) {
        return { idx: 7 * N + 7, reason: '天元开局（中腹制高点）', score: 9999 };
      }
      if (stones.length === 1 && myColor === WHITE_C) {
        const b1 = stones[0];
        const offsets =
          modeId === 'conservative'
            ? [
                [-1, 0],
                [1, 0],
                [0, -1],
                [0, 1],
              ]
            : [
                [-1, 1],
                [-1, -1],
                [1, 1],
                [1, -1],
              ];
        for (const [dr, dc] of offsets) {
          const nr = b1.r + dr,
            nc = b1.c + dc;
          if (nr >= 0 && nr < N && nc >= 0 && nc < N && board[nr * N + nc] === EMPTY_C) {
            return {
              idx: nr * N + nc,
              reason: modeId === 'conservative' ? '直指贴防（稳健开局）' : '斜指牵制（浦月/瑞星变化）',
              score: 8500,
            };
          }
        }
      }
      if (stones.length === 2 && myColor === BLACK_C && board[7 * N + 7] === BLACK_C) {
        const w = stones.find((s) => s.color === WHITE_C);
        if (w) {
          for (let sym = 0; sym < 8; sym++) {
            const [wr, wc] = applySym(w.r, w.c, sym);
            if (wr === 6 && wc === 7) {
              const [tr, tc] = modeId === 'conservative' ? [8, 8] : [6, 8];
              const [rr, rc] = invSym(tr, tc, sym);
              if (board[rr * N + rc] === EMPTY_C) {
                return {
                  idx: rr * N + rc,
                  reason: modeId === 'conservative' ? '丘月定式（厚实控盘）' : '花月开局定式（黑棋最强先手）',
                  score: 9600,
                };
              }
            }
            if (wr === 6 && wc === 8) {
              const [tr, tc] = modeId === 'conservative' ? [8, 9] : [8, 8];
              const [rr, rc] = invSym(tr, tc, sym);
              if (board[rr * N + rc] === EMPTY_C) {
                return {
                  idx: rr * N + rc,
                  reason:
                    modeId === 'conservative' ? '水月马步起手（防反两用）' : '浦月开局定式（双线活二强攻）',
                  score: 9500,
                };
              }
            }
          }
        }
      }
      if (stones.length === 3 && myColor === WHITE_C && board[7 * N + 7] === BLACK_C) {
        const w1 = stones.find((s) => s.color === WHITE_C);
        const b2 = stones.find((s) => s.color === BLACK_C && !(s.r === 7 && s.c === 7));
        if (w1 && b2) {
          for (let sym = 0; sym < 8; sym++) {
            const [wr, wc] = applySym(w1.r, w1.c, sym);
            const [br, bc] = applySym(b2.r, b2.c, sym);
            for (let i = 0; i < OPENING_4TH_RULES.length; i++) {
              const rule = OPENING_4TH_RULES[i];
              if (wr === rule.w[0] && wc === rule.w[1] && br === rule.b[0] && bc === rule.b[1]) {
                const [rr, rc] = invSym(rule.ans[0], rule.ans[1], sym);
                if (board[rr * N + rc] === EMPTY_C) return { idx: rr * N + rc, reason: rule.name, score: 9200 };
              }
            }
          }
        }
      }
      if (stones.length === 4 && myColor === BLACK_C && board[7 * N + 7] === BLACK_C) {
        const whites = stones.filter((s) => s.color === WHITE_C);
        const b2 = stones.find((s) => s.color === BLACK_C && !(s.r === 7 && s.c === 7));
        if (whites.length === 2 && b2) {
          for (let sym = 0; sym < 8; sym++) {
            const [br, bc] = applySym(b2.r, b2.c, sym);
            const wPts = whites.map((w) => applySym(w.r, w.c, sym));
            const hasW = (r, c) => wPts.some((p) => p[0] === r && p[1] === c);
            if (br === 6 && bc === 8 && hasW(6, 7) && hasW(7, 8)) {
              const [rr, rc] = invSym(8, 8, sym);
              if (board[rr * N + rc] === EMPTY_C)
                return { idx: rr * N + rc, reason: '花月黑5必胜打点（双线连攻）', score: 9700 };
            }
            if (br === 8 && bc === 8 && hasW(6, 8) && hasW(7, 8)) {
              const [rr, rc] = invSym(6, 7, sym);
              if (board[rr * N + rc] === EMPTY_C)
                return { idx: rr * N + rc, reason: '浦月黑5强攻打点（斜直联动）', score: 9650 };
            }
          }
        }
      }
      return null;
    }

    // 3.6 立即成五检测
    function findWinMove(color) {
      const meta = color === BLACK_C ? metaB : metaW;
      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] === EMPTY_C && meta[idx] & 1) return idx;
      }
      return -1;
    }

    function countWinMoves(color) {
      const meta = color === BLACK_C ? metaB : metaW;
      let count = 0,
        first = -1;
      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] === EMPTY_C && meta[idx] & 1) {
          if (first === -1) first = idx;
          count++;
          if (count >= 2) return (count << 9) | first;
        }
      }
      return (count << 9) | (first === -1 ? 511 : first);
    }

    // 3.7 VCF 算杀
    let vcfNodes = 0;
    let vcfAborted = false;

    function searchVCF(attacker, depth, deadline) {
      vcfNodes++;
      if (depth <= 0) return -1;
      if ((vcfNodes & 63) === 0 && performance.now() > deadline) {
        vcfAborted = true;
        return -1;
      }

      const defender = attacker === BLACK_C ? WHITE_C : BLACK_C;
      const win = findWinMove(attacker);
      if (win !== -1) return win;
      if (findWinMove(defender) !== -1) return -1;

      const kHi = (hashHi ^ zobSideHi[attacker]) >>> 0;
      const kLo = (hashLo ^ zobSideLo[attacker]) >>> 0;
      const slot = (kHi ^ kLo) & VCF_TT_MASK;
      if (
        vcfGenArr[slot] === vcfGen &&
        vcfKeyHi[slot] === kHi &&
        vcfKeyLo[slot] === kLo &&
        vcfDepthArr[slot] >= depth
      ) {
        return vcfResArr[slot];
      }

      const attMeta = attacker === BLACK_C ? metaB : metaW;
      const attScore = attacker === BLACK_C ? scoreB : scoreW;
      const fours = [];

      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        const m = attMeta[idx];
        if (m & 256) continue;
        if (m & 2 || ((m >> 2) & 3) >= 2) {
          vcfGenArr[slot] = vcfGen;
          vcfKeyHi[slot] = kHi;
          vcfKeyLo[slot] = kLo;
          vcfDepthArr[slot] = depth;
          vcfResArr[slot] = idx;
          return idx;
        }
        if (((m >> 2) & 3) === 1) fours.push(idx);
      }

      fours.sort((a, b) => attScore[b] - attScore[a]);
      const maxTry = fours.length < 10 ? fours.length : 10;

      for (let i = 0; i < maxTry; i++) {
        const mIdx = fours[i];
        makeMove(mIdx, attacker);
        const wPack = countWinMoves(attacker);
        const wCnt = wPack >> 9;
        const blockIdx = wPack & 511;

        if (wCnt >= 2) {
          unmakeMove(mIdx, attacker);
          vcfGenArr[slot] = vcfGen;
          vcfKeyHi[slot] = kHi;
          vcfKeyLo[slot] = kLo;
          vcfDepthArr[slot] = depth;
          vcfResArr[slot] = mIdx;
          return mIdx;
        }
        if (wCnt === 0 || blockIdx >= CELLS) {
          unmakeMove(mIdx, attacker);
          continue;
        }

        const defMeta = defender === BLACK_C ? metaB : metaW;
        if (renjuForbidden && defender === BLACK_C && defMeta[blockIdx] & 256) {
          unmakeMove(mIdx, attacker);
          vcfGenArr[slot] = vcfGen;
          vcfKeyHi[slot] = kHi;
          vcfKeyLo[slot] = kLo;
          vcfDepthArr[slot] = depth;
          vcfResArr[slot] = mIdx;
          return mIdx;
        }
        if (defMeta[blockIdx] & 1) {
          unmakeMove(mIdx, attacker);
          continue;
        }

        makeMove(blockIdx, defender);
        const res = searchVCF(attacker, depth - 2, deadline);
        unmakeMove(blockIdx, defender);
        unmakeMove(mIdx, attacker);

        if (vcfAborted) return -1;
        if (res !== -1) {
          vcfGenArr[slot] = vcfGen;
          vcfKeyHi[slot] = kHi;
          vcfKeyLo[slot] = kLo;
          vcfDepthArr[slot] = depth;
          vcfResArr[slot] = mIdx;
          return mIdx;
        }
      }

      if (!vcfAborted) {
        vcfGenArr[slot] = vcfGen;
        vcfKeyHi[slot] = kHi;
        vcfKeyLo[slot] = kLo;
        vcfDepthArr[slot] = depth;
        vcfResArr[slot] = -1;
      }
      return -1;
    }

    // 3.8 完备 VCT 算杀
    let vctNodes = 0;
    let vctAborted = false;
    const vctSeen = new Uint32Array(CELLS);
    let vctSeenStamp = 0;

    function vctAttacker(attacker, depth, deadline) {
      vctNodes++;
      if ((vctNodes & 31) === 0 && performance.now() > deadline) {
        vctAborted = true;
        return -1;
      }

      const defender = attacker === BLACK_C ? WHITE_C : BLACK_C;
      const win = findWinMove(attacker);
      if (win !== -1) return win;
      if (findWinMove(defender) !== -1) return -1;

      vcfAborted = false;
      const vcfTry = searchVCF(attacker, 14, deadline);
      if (vcfAborted) {
        vctAborted = true;
        return -1;
      }
      if (vcfTry !== -1) return vcfTry;
      if (depth <= 0) return -1;

      const kHi = (hashHi ^ zobSideHi[attacker]) >>> 0;
      const kLo = (hashLo ^ zobSideLo[attacker]) >>> 0;
      const slot = (kHi ^ kLo) & VCT_TT_MASK;
      if (
        vctGenArr[slot] === vctGen &&
        vctKeyHi[slot] === kHi &&
        vctKeyLo[slot] === kLo &&
        vctDepthArr[slot] >= depth
      ) {
        return vctResArr[slot];
      }

      const attMeta = attacker === BLACK_C ? metaB : metaW;
      const attScore = attacker === BLACK_C ? scoreB : scoreW;
      const attDT = attacker === BLACK_C ? dirTypeB : dirTypeW;
      const threats = [];

      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        const m = attMeta[idx];
        if (m & 256) continue;
        if (m & 2 || ((m >> 2) & 3) >= 2) {
          vctGenArr[slot] = vctGen;
          vctKeyHi[slot] = kHi;
          vctKeyLo[slot] = kLo;
          vctDepthArr[slot] = depth;
          vctResArr[slot] = idx;
          return idx;
        }
        if (m & 512 || ((m >> 2) & 3) >= 1 || ((m >> 4) & 3) >= 1) threats.push(idx);
      }

      threats.sort((a, b) => attScore[b] - attScore[a]);
      const maxTry = threats.length < 8 ? threats.length : 8;

      for (let i = 0; i < maxTry; i++) {
        const mIdx = threats[i];
        const base = mIdx << 2;
        let ltMask = 0;
        for (let d = 0; d < 4; d++) if (attDT[base + d] === PT_LIVE_THREE) ltMask |= 1 << d;

        makeMove(mIdx, attacker);
        const proved = vctDefender(attacker, mIdx, ltMask, depth - 1, deadline);
        unmakeMove(mIdx, attacker);

        if (vctAborted) return -1;
        if (proved) {
          vctGenArr[slot] = vctGen;
          vctKeyHi[slot] = kHi;
          vctKeyLo[slot] = kLo;
          vctDepthArr[slot] = depth;
          vctResArr[slot] = mIdx;
          return mIdx;
        }
      }

      if (!vctAborted) {
        vctGenArr[slot] = vctGen;
        vctKeyHi[slot] = kHi;
        vctKeyLo[slot] = kLo;
        vctDepthArr[slot] = depth;
        vctResArr[slot] = -1;
      }
      return -1;
    }

    function vctDefender(attacker, lastAttMove, ltMask, depth, deadline) {
      vctNodes++;
      if ((vctNodes & 31) === 0 && performance.now() > deadline) {
        vctAborted = true;
        return false;
      }

      const defender = attacker === BLACK_C ? WHITE_C : BLACK_C;
      if (findWinMove(defender) !== -1) return false;

      const wPack = countWinMoves(attacker);
      const wCnt = wPack >> 9;
      const wFirst = wPack & 511;

      if (wCnt >= 2) return true;
      if (wCnt === 1) {
        const defMeta = defender === BLACK_C ? metaB : metaW;
        if (renjuForbidden && defender === BLACK_C && defMeta[wFirst] & 256) return true;
        makeMove(wFirst, defender);
        const attWins = vctAttacker(attacker, depth - 1, deadline) !== -1;
        unmakeMove(wFirst, defender);
        return !vctAborted && attWins;
      }

      if (ltMask === 0) return false;

      const defMeta = defender === BLACK_C ? metaB : metaW;
      const defScore = defender === BLACK_C ? scoreB : scoreW;
      const attScore = attacker === BLACK_C ? scoreB : scoreW;
      if (++vctSeenStamp === 0xffffffff) {
        vctSeen.fill(0);
        vctSeenStamp = 1;
      }
      const stamp = vctSeenStamp;
      const defenses = [];
      const r = (lastAttMove / N) | 0;
      const c = lastAttMove - r * N;

      for (let d = 0; d < 4; d++) {
        if (!(ltMask & (1 << d))) continue;
        const dr = DIRS[d][0],
          dc = DIRS[d][1];
        for (const sign of [-1, 1]) {
          for (let step = 1; step <= 4; step++) {
            const nr = r + dr * sign * step,
              nc = c + dc * sign * step;
            if (nr < 0 || nr >= N || nc < 0 || nc >= N) break;
            const nIdx = nr * N + nc;
            if (board[nIdx] === defender) break;
            if (board[nIdx] === EMPTY_C && vctSeen[nIdx] !== stamp) {
              vctSeen[nIdx] = stamp;
              defenses.push(nIdx);
            }
          }
        }
      }

      for (let idx = 0; idx < CELLS; idx++) {
        if (vctSeen[idx] === stamp || board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        const dm = defMeta[idx];
        if (dm & 256) continue;
        if (dm & 2 || ((dm >> 2) & 3) >= 1) {
          vctSeen[idx] = stamp;
          defenses.push(idx);
        }
      }

      if (defenses.length === 0) return true;
      if (defenses.length > 10) return false;

      defenses.sort((a, b) => defScore[b] + attScore[b] - (defScore[a] + attScore[a]));
      for (let i = 0; i < defenses.length; i++) {
        const dIdx = defenses[i];
        if (renjuForbidden && defender === BLACK_C && defMeta[dIdx] & 256) continue;
        makeMove(dIdx, defender);
        const attWins = vctAttacker(attacker, depth - 1, deadline) !== -1;
        unmakeMove(dIdx, defender);
        if (vctAborted || !attWins) return false;
      }
      return true;
    }

    function searchVCT_Sound(attacker, maxVctDepth, budgetMs) {
      const capDepth = renjuForbidden && attacker === BLACK_C ? Math.min(6, maxVctDepth) : maxVctDepth;
      vctNodes = 0;
      vctAborted = false;
      const deadline = performance.now() + budgetMs;
      for (let d = 2; d <= capDepth; d += 2) {
        vctGen = (vctGen + 1) & 0xffff || 1;
        const move = vctAttacker(attacker, d, deadline);
        if (vctAborted) break;
        if (move !== -1) return { idx: move, depth: d };
        if (performance.now() > deadline - 15) break;
      }
      return null;
    }

    // 3.9 破对手 VCF 安全着法筛查
    function filterVcfSafeMoves(myColor, oppColor, oppVcfDepth, budgetMs) {
      const deadline = performance.now() + budgetMs;
      const myM = myColor === BLACK_C ? metaB : metaW;
      const myS = myColor === BLACK_C ? scoreB : scoreW;
      const opS = oppColor === BLACK_C ? scoreB : scoreW;

      const cands = [];
      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        if (myM[idx] & 256) continue;
        cands.push({ idx, prio: opS[idx] * 1.45 + myS[idx] });
      }
      cands.sort((a, b) => b.prio - a.prio);

      const safe = [];
      const maxCheck = Math.min(cands.length, 32);
      for (let i = 0; i < maxCheck; i++) {
        if (performance.now() > deadline) break;
        const mIdx = cands[i].idx;
        makeMove(mIdx, myColor);

        const myWPack = countWinMoves(myColor);
        const myWCnt = myWPack >> 9;
        const oppBlock = myWPack & 511;

        let isSafe = false;
        if (myWCnt >= 2) {
          isSafe = true;
        } else if (myWCnt === 1 && oppBlock < CELLS) {
          const opM = oppColor === BLACK_C ? metaB : metaW;
          if (renjuForbidden && oppColor === BLACK_C && opM[oppBlock] & 256) {
            isSafe = true;
          } else if (!(opM[oppBlock] & 1)) {
            makeMove(oppBlock, oppColor);
            if (countWinMoves(oppColor) >> 9 === 0) {
              vcfAborted = false;
              const oppVcf = searchVCF(oppColor, oppVcfDepth, Math.min(deadline, performance.now() + 24));
              isSafe = !vcfAborted && oppVcf === -1;
            }
            unmakeMove(oppBlock, oppColor);
          }
        } else {
          vcfAborted = false;
          const oppVcf = searchVCF(oppColor, oppVcfDepth, Math.min(deadline, performance.now() + 24));
          isSafe = !vcfAborted && oppVcf === -1;
        }

        unmakeMove(mIdx, myColor);
        if (isSafe) safe.push(mIdx);
      }
      return safe;
    }

    // 3.10 PVS + LMR + 单应延伸 + CounterMove
    const MAX_PLY = 48;
    const killer1 = new Int16Array(MAX_PLY);
    const killer2 = new Int16Array(MAX_PLY);
    const counterMove = new Int16Array(CELLS + 1);
    const historyScore = [null, new Int32Array(CELLS), new Int32Array(CELLS)];
    const moveIdxBuf = Array.from({ length: MAX_PLY }, () => new Int16Array(CELLS));
    const movePrioBuf = Array.from({ length: MAX_PLY }, () => new Float64Array(CELLS));
    let searchNodes = 0;
    let searchAborted = false;

    function scoreToTT(val, ply) {
      if (val > MATE_BOUND) return val + ply * 1000;
      if (val < -MATE_BOUND) return val - ply * 1000;
      return val;
    }

    function scoreFromTT(val, ply) {
      if (val > MATE_BOUND) return val - ply * 1000;
      if (val < -MATE_BOUND) return val + ply * 1000;
      return val;
    }

    function generateOrderedMoves(color, ply, ttBest, lastMove, limit, outIdx) {
      const opp = color === BLACK_C ? WHITE_C : BLACK_C;
      const myS = color === BLACK_C ? scoreB : scoreW;
      const opS = opp === BLACK_C ? scoreB : scoreW;
      const myM = color === BLACK_C ? metaB : metaW;
      const opM = opp === BLACK_C ? metaB : metaW;
      const hist = historyScore[color];
      const safePly = ply < MAX_PLY ? ply : MAX_PLY - 1;
      const idxArr = outIdx || moveIdxBuf[safePly];
      const prioArr = movePrioBuf[safePly];

      let oppUrgent = false;
      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        const om = opM[idx];
        if (!(om & 256) && (om & 2 || om & 512)) {
          oppUrgent = true;
          break;
        }
      }

      let n = 0;
      const k1 = killer1[safePly];
      const k2 = killer2[safePly];
      const cm = lastMove >= 0 ? counterMove[lastMove] : -1;
      const atkW = activeCfg.attackWeight;
      const defW = activeCfg.defenseWeight;

      for (let idx = 0; idx < CELLS; idx++) {
        if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
        const mm = myM[idx];
        if (mm & 256) continue;
        const om = opM[idx];

        if (oppUrgent) {
          const canCounter = mm & 2 || mm & 512 || ((mm >> 2) & 3) >= 1;
          const canDefend = om & 2 || om & 512 || ((om >> 4) & 3) >= 1 || ((om >> 2) & 3) >= 1 || om & 64;
          if (!canCounter && !canDefend) continue;
        }

        let prio = myS[idx] * atkW + opS[idx] * defW + (hist[idx] >> 2);
        if (idx === ttBest) prio += 60000000;
        else if (mm & 512) prio += 14000000;
        else if (om & 512) prio += 12000000;
        else if (idx === k1) prio += 24000;
        else if (idx === cm) prio += 18000;
        else if (idx === k2) prio += 14000;
        idxArr[n] = idx;
        prioArr[n] = prio;
        n++;
      }

      if (n === 0 && oppUrgent) {
        for (let idx = 0; idx < CELLS; idx++) {
          if (board[idx] !== EMPTY_C || nearCount[idx] === 0 || myM[idx] & 256) continue;
          idxArr[n] = idx;
          prioArr[n] = myS[idx] + opS[idx];
          n++;
        }
      }

      const len = n < limit ? n : limit;
      for (let i = 0; i < len; i++) {
        let bestPos = i;
        let bestP = prioArr[i];
        for (let j = i + 1; j < n; j++) {
          if (prioArr[j] > bestP) {
            bestP = prioArr[j];
            bestPos = j;
          }
        }
        if (bestPos !== i) {
          const ti = idxArr[i];
          idxArr[i] = idxArr[bestPos];
          idxArr[bestPos] = ti;
          prioArr[bestPos] = prioArr[i];
          prioArr[i] = bestP;
        }
      }
      return len;
    }

    function pvs(depth, ply, alpha, beta, color, rootColor, extLeft, lastMove, deadline) {
      searchNodes++;
      if ((searchNodes & 255) === 0 && performance.now() > deadline) {
        searchAborted = true;
        return 0;
      }

      const opp = color === BLACK_C ? WHITE_C : BLACK_C;
      if (findWinMove(color) !== -1) return WIN_SCORE - ply * 1000;

      const opWPack = countWinMoves(opp);
      const opWCnt = opWPack >> 9;
      const forcedBlock = opWPack & 511;

      if (opWCnt >= 2) return -(WIN_SCORE - (ply + 1) * 1000);
      if (opWCnt === 1) {
        const myM = color === BLACK_C ? metaB : metaW;
        if (renjuForbidden && color === BLACK_C && myM[forcedBlock] & 256)
          return -(WIN_SCORE - (ply + 1) * 1000);
      }

      const kHi = (hashHi ^ zobSideHi[color] ^ profileHashHi) >>> 0;
      const kLo = (hashLo ^ zobSideLo[color] ^ profileHashLo) >>> 0;
      const ttIdx = (kHi ^ kLo) & TT_MASK;
      let ttBest = -1;
      if (ttFlag[ttIdx] !== 0 && ttKeyHi[ttIdx] === kHi && ttKeyLo[ttIdx] === kLo) {
        ttBest = ttMove[ttIdx];
        if (ttDepth[ttIdx] >= depth && ply > 0) {
          const fl = ttFlag[ttIdx];
          const tv = scoreFromTT(ttVal[ttIdx], ply);
          if (fl === TT_EXACT) return tv;
          if (fl === TT_LOWER && tv >= beta) return tv;
          if (fl === TT_UPPER && tv <= alpha) return tv;
        }
      }

      if (depth <= 0) {
        if (opWCnt === 1 && extLeft > 0) {
          depth = 1;
          extLeft--;
        } else return evaluateLeaf(color, rootColor, ply);
      }

      if (opWCnt === 1) {
        const nextDepth = extLeft > 0 ? depth : depth - 1;
        const nextExt = extLeft > 0 ? extLeft - 1 : 0;
        makeMove(forcedBlock, color);
        const val = -pvs(nextDepth, ply + 1, -beta, -alpha, opp, rootColor, nextExt, forcedBlock, deadline);
        unmakeMove(forcedBlock, color);
        return val;
      }

      const myM = color === BLACK_C ? metaB : metaW;
      const opM = opp === BLACK_C ? metaB : metaW;
      if (ply > 0) {
        for (let idx = 0; idx < CELLS; idx++) {
          if (board[idx] !== EMPTY_C || nearCount[idx] === 0) continue;
          const mm = myM[idx];
          if (!(mm & 256) && (mm & 2 || ((mm >> 2) & 3) >= 2)) return WIN_SCORE - (ply + 2) * 1000;
        }
      }

      const limit = depth >= 6 ? 15 : depth >= 4 ? 12 : depth >= 2 ? 10 : 8;
      const safePly = ply < MAX_PLY ? ply : MAX_PLY - 1;
      const moves = ply < MAX_PLY ? moveIdxBuf[ply] : new Int16Array(CELLS);
      const moveLen = generateOrderedMoves(color, ply, ttBest, lastMove, limit, moves);
      if (moveLen === 0) return evaluateLeaf(color, rootColor, ply);

      const canFutility = depth <= 2 && alpha > -MATE_BOUND && beta < MATE_BOUND;
      const staticEval = canFutility ? evaluateLeaf(color, rootColor, ply) : 0;
      const futilityMargin = depth === 1 ? 7500 : 16000;

      const origAlpha = alpha;
      let bestMove = moves[0];
      let bestVal = -INF_SCORE;

      for (let i = 0; i < moveLen; i++) {
        const mIdx = moves[i];
        const mm = myM[mIdx];
        const om = opM[mIdx];

        const isTactical =
          mm & 512 ||
          om & 512 ||
          ((mm >> 2) & 3) >= 1 ||
          ((mm >> 4) & 3) >= 1 ||
          ((om >> 2) & 3) >= 1 ||
          ((om >> 4) & 3) >= 1;

        if (canFutility && i >= 4 && !isTactical && staticEval + futilityMargin <= alpha) continue;

        makeMove(mIdx, color);
        let val;
        if (i === 0) {
          val = -pvs(depth - 1, ply + 1, -beta, -alpha, opp, rootColor, extLeft, mIdx, deadline);
        } else {
          let reduction = 0;
          if (depth >= 3 && i >= 3 && !isTactical) reduction = i >= 7 && depth >= 5 ? 2 : 1;
          val = -pvs(
            depth - 1 - reduction,
            ply + 1,
            -alpha - 1,
            -alpha,
            opp,
            rootColor,
            extLeft,
            mIdx,
            deadline
          );
          if (!searchAborted && val > alpha && reduction > 0) {
            val = -pvs(depth - 1, ply + 1, -alpha - 1, -alpha, opp, rootColor, extLeft, mIdx, deadline);
          }
          if (!searchAborted && val > alpha && val < beta) {
            val = -pvs(depth - 1, ply + 1, -beta, -alpha, opp, rootColor, extLeft, mIdx, deadline);
          }
        }
        unmakeMove(mIdx, color);

        if (searchAborted) return 0;
        if (val > bestVal) {
          bestVal = val;
          bestMove = mIdx;
        }
        if (val > alpha) alpha = val;
        if (alpha >= beta) {
          if (killer1[safePly] !== mIdx) {
            killer2[safePly] = killer1[safePly];
            killer1[safePly] = mIdx;
          }
          if (lastMove >= 0) counterMove[lastMove] = mIdx;
          historyScore[color][mIdx] += depth * depth * 16;
          break;
        }
      }

      if (
        ttFlag[ttIdx] === 0 ||
        ttGen[ttIdx] !== currentGen ||
        depth >= ttDepth[ttIdx] ||
        (ttKeyHi[ttIdx] === kHi && ttKeyLo[ttIdx] === kLo)
      ) {
        ttKeyHi[ttIdx] = kHi;
        ttKeyLo[ttIdx] = kLo;
        ttDepth[ttIdx] = depth;
        ttVal[ttIdx] = scoreToTT(bestVal, ply);
        ttMove[ttIdx] = bestMove;
        ttGen[ttIdx] = currentGen;
        ttFlag[ttIdx] = bestVal <= origAlpha ? TT_UPPER : bestVal >= beta ? TT_LOWER : TT_EXACT;
      }
      return bestVal;
    }

    function resolveProfileAndCfg(rawBoard, myColor, modeCfg, modeId, forbiddenFlag) {
      const cfg = { ...modeCfg };
      let subMode = modeId === 'conservative' ? 0 : modeId === 'aggressive' ? 2 : 1;
      loadBoard(rawBoard, forbiddenFlag, cfg, 0);

      if (modeId === 'auto') {
        const myLine = myColor === BLACK_C ? lineTotalB : lineTotalW;
        const opLine = myColor === BLACK_C ? lineTotalW : lineTotalB;
        if (opLine > myLine * 1.25 + 2000) {
          cfg.attackWeight = 0.92;
          cfg.defenseWeight = 1.4;
          cfg.dynamicLabel = '自动·转守';
          subMode = 0;
        } else if (myLine > opLine * 1.15 + 1500) {
          cfg.attackWeight = 1.34;
          cfg.defenseWeight = 0.92;
          cfg.dynamicLabel = '自动·抢攻';
          subMode = 2;
        } else {
          cfg.dynamicLabel = '自动·均衡';
          subMode = 1;
        }
        activeCfg = cfg;
      }

      const profileId = (subMode & 3) | ((myColor === BLACK_C ? 0 : 1) << 2) | ((forbiddenFlag ? 1 : 0) << 3);
      profileHashHi = zobProfileHi[profileId & 15];
      profileHashLo = zobProfileLo[profileId & 15];
      return { cfg, profileId };
    }

    function solve(payload) {
      const { rawBoard, myColor, modeCfg, modeId, forbiddenFlag, thinkMs } = payload;
      const startTime = performance.now();
      currentGen = (currentGen + 1) & 0xffff || 1;
      vcfGen = (vcfGen + 1) & 0xffff || 1;

      const { cfg } = resolveProfileAndCfg(rawBoard, myColor, modeCfg, modeId, forbiddenFlag);
      const modeTag = cfg.dynamicLabel || cfg.label;
      const oppColor = myColor === BLACK_C ? WHITE_C : BLACK_C;

      const open = tryOpeningBook(myColor, modeId);
      if (open) {
        return {
          r: (open.idx / N) | 0,
          c: open.idx % N,
          score: open.score,
          reason: open.reason,
          modeTag,
          depth: 0,
          nodes: 1,
          ms: Math.round(performance.now() - startTime),
          top3: [{ r: (open.idx / N) | 0, c: open.idx % N, score: open.score }],
        };
      }

      const myWin = findWinMove(myColor);
      if (myWin !== -1) {
        return {
          r: (myWin / N) | 0,
          c: myWin % N,
          score: WIN_SCORE,
          reason: '连五绝杀！',
          modeTag,
          depth: 1,
          nodes: 1,
          ms: Math.round(performance.now() - startTime),
          top3: [{ r: (myWin / N) | 0, c: myWin % N, score: WIN_SCORE }],
        };
      }
      const oppWin = findWinMove(oppColor);
      if (oppWin !== -1) {
        const myMetaArr = myColor === BLACK_C ? metaB : metaW;
        if (!(renjuForbidden && myColor === BLACK_C && (myMetaArr[oppWin] & 256))) {
          return {
            r: (oppWin / N) | 0,
            c: oppWin % N,
            score: WIN_SCORE - 1,
            reason: '必防对手冲四/活四',
            modeTag,
            depth: 1,
            nodes: 1,
            ms: Math.round(performance.now() - startTime),
            top3: [{ r: (oppWin / N) | 0, c: oppWin % N, score: WIN_SCORE - 1 }],
          };
        }
      }

      vcfNodes = 0;
      vcfAborted = false;
      const vcfIdx = searchVCF(myColor, cfg.vcfDepth, startTime + Math.min(260, thinkMs * 0.2));
      if (vcfIdx !== -1) {
        return {
          r: (vcfIdx / N) | 0,
          c: vcfIdx % N,
          score: WIN_SCORE - 5000,
          reason: `VCF 连续冲四必杀（深${cfg.vcfDepth}）`,
          modeTag,
          depth: cfg.vcfDepth,
          nodes: vcfNodes,
          ms: Math.round(performance.now() - startTime),
          top3: [{ r: (vcfIdx / N) | 0, c: vcfIdx % N, score: WIN_SCORE - 5000 }],
        };
      }
      const vctRes = searchVCT_Sound(myColor, cfg.vctDepth, Math.min(cfg.vctBudget, thinkMs * 0.2));
      if (vctRes) {
        return {
          r: (vctRes.idx / N) | 0,
          c: vctRes.idx % N,
          score: WIN_SCORE - 10000,
          reason: `完备 VCT 必胜杀招（深${vctRes.depth}·${vctNodes}节点）`,
          modeTag,
          depth: vctRes.depth,
          nodes: vcfNodes + vctNodes,
          ms: Math.round(performance.now() - startTime),
          top3: [{ r: (vctRes.idx / N) | 0, c: vctRes.idx % N, score: WIN_SCORE - 10000 }],
        };
      }
      let oppHasVcfNow = false;
      let vcfSafeList = null;
      if (cfg.oppVcfDepth > 0) {
        vcfAborted = false;
        const oppVcfIdx = searchVCF(oppColor, cfg.oppVcfDepth, performance.now() + 65);
        if (oppVcfIdx !== -1) {
          oppHasVcfNow = true;
          const safe = filterVcfSafeMoves(myColor, oppColor, cfg.oppVcfDepth, Math.min(180, thinkMs * 0.16));
          if (safe.length > 0) vcfSafeList = safe;
        }
      }
      killer1.fill(-1);
      killer2.fill(-1);
      counterMove.fill(-1);
      for (let i = 0; i < CELLS; i++) {
        historyScore[1][i] >>= 2;
        historyScore[2][i] >>= 2;
      }
      searchNodes = 0;
      let rootMoves;
      if (vcfSafeList) {
        rootMoves = Int16Array.from(vcfSafeList);
      } else {
        const rootLen = generateOrderedMoves(myColor, 0, -1, -1, 18, moveIdxBuf[0]);
        rootMoves = moveIdxBuf[0].slice(0, rootLen);
      }
      if (rootMoves.length === 0) {
        return { r: 7, c: 7, score: 0, reason: '默认天元', modeTag, depth: 0, nodes: 0, ms: 0, top3: [] };
      }
      if (vcfSafeList && vcfSafeList.length === 1) {
        const onlyIdx = vcfSafeList[0];
        return {
          r: (onlyIdx / N) | 0,
          c: onlyIdx % N,
          score: 0,
          reason: '唯一破对手 VCF 防点',
          modeTag,
          depth: cfg.oppVcfDepth,
          nodes: vcfNodes + vctNodes,
          ms: Math.round(performance.now() - startTime),
          top3: [{ r: (onlyIdx / N) | 0, c: onlyIdx % N, score: 0 }],
        };
      }
      const searchDeadline = startTime + thinkMs;
      let bestMoveIdx = rootMoves[0];
      let bestScore = 0;
      let completedDepth = 1;
      let lastRootScores = Array.from(rootMoves).map((idx) => ({ idx, val: 0 }));
      for (let d = 2; d <= cfg.maxDepth; d++) {
        searchAborted = false;
        lastRootScores.sort((a, b) => b.val - a.val);
        let windowDelta = d >= 4 ? 5000 : INF_SCORE;
        let alpha = d >= 4 ? Math.max(-INF_SCORE, bestScore - windowDelta) : -INF_SCORE;
        let beta = d >= 4 ? Math.min(INF_SCORE, bestScore + windowDelta) : INF_SCORE;
        let curBestIdx = lastRootScores[0].idx;
        let curBestVal = -INF_SCORE;
        let curScores = [];
        while (true) {
          curBestVal = -INF_SCORE;
          curScores = [];
          let a = alpha;
          for (let i = 0; i < lastRootScores.length; i++) {
            const mIdx = lastRootScores[i].idx;
            makeMove(mIdx, myColor);
            let val;
            if (i === 0) {
              val = -pvs(d - 1, 1, -beta, -a, oppColor, myColor, 6, mIdx, searchDeadline);
            } else {
              val = -pvs(d - 1, 1, -a - 1, -a, oppColor, myColor, 6, mIdx, searchDeadline);
              if (!searchAborted && val > a && val < beta) {
                val = -pvs(d - 1, 1, -beta, -a, oppColor, myColor, 6, mIdx, searchDeadline);
              }
            }
            unmakeMove(mIdx, myColor);
            if (searchAborted) break;
            curScores.push({ idx: mIdx, val });
            if (val > curBestVal) {
              curBestVal = val;
              curBestIdx = mIdx;
            }
            if (val > a) a = val;
            if (a >= beta) break;
          }
          if (searchAborted) break;
          if (curBestVal <= alpha && alpha > -INF_SCORE) {
            alpha = -INF_SCORE;
            continue;
          }
          if (curBestVal >= beta && beta < INF_SCORE) {
            beta = INF_SCORE;
            continue;
          }
          break;
        }
        if (!searchAborted && curScores.length > 0) {
          bestMoveIdx = curBestIdx;
          bestScore = curBestVal;
          completedDepth = d;
          const scoreMap = new Map(curScores.map((x) => [x.idx, x.val]));
          lastRootScores = lastRootScores.map((x) => ({
            idx: x.idx,
            val: scoreMap.has(x.idx) ? scoreMap.get(x.idx) : x.val - 12000,
          }));
          if (bestScore >= MATE_BOUND) break;
        } else {
          break;
        }
        if (performance.now() > searchDeadline - 25) break;
      }
      lastRootScores.sort((a, b) => b.val - a.val);
      const top3 = lastRootScores.slice(0, 3).map((x) => ({ r: (x.idx / N) | 0, c: x.idx % N, score: x.val }));
      const myM = myColor === BLACK_C ? metaB[bestMoveIdx] : metaW[bestMoveIdx];
      const opM = oppColor === BLACK_C ? metaB[bestMoveIdx] : metaW[bestMoveIdx];
      let reason = '';
      if (oppHasVcfNow && vcfSafeList) reason = `精准破杀对手 VCF（安全解 ${vcfSafeList.length} 处）`;
      else if (bestScore >= MATE_BOUND) reason = '主搜深算发现必胜杀棋';
      else if (myM & 512) reason = '四三 / 双四绝杀';
      else if (opM & 512) reason = '化解对手四三绝杀';
      else if (((myM >> 4) & 3) >= 2) reason = '双活三绝杀';
      else if (((opM >> 4) & 3) >= 1) reason = '方向性封锁对手活三';
      else if (((myM >> 4) & 3) >= 1) reason = '先手活三压制';
      else if (((myM >> 2) & 3) >= 1) reason = '先手冲四抢拍';
      else if (myM & 64 && myM & 128) reason = '构筑四三架伏笔';
      else if (opM & 64 && opM & 128) reason = '提前破坏对手四三架';
      else
        reason =
          modeId === 'conservative'
            ? '八卦阵稳健控盘'
            : modeId === 'aggressive'
              ? '斜三阵深算抢先'
              : '72线深算最优';

      return {
        r: (bestMoveIdx / N) | 0,
        c: bestMoveIdx % N,
        score: bestScore,
        reason,
        modeTag,
        depth: completedDepth,
        nodes: searchNodes + vcfNodes + vctNodes,
        ms: Math.round(performance.now() - startTime),
        top3,
      };
    }

    function ponder(payload) {
      const { rawBoard, myColor, oppColor, modeCfg, modeId, forbiddenFlag, ponderMs } = payload;
      const startTime = performance.now();
      resolveProfileAndCfg(rawBoard, myColor, modeCfg, modeId, forbiddenFlag);
      searchNodes = 0;
      searchAborted = false;
      const deadline = startTime + (ponderMs || 240);
      let reached = 0;
      for (let d = 2; d <= 6; d++) {
        pvs(d, 0, -INF_SCORE, INF_SCORE, oppColor, myColor, 4, -1, deadline);
        if (searchAborted) break;
        reached = d;
        if (performance.now() > deadline - 15) break;
      }
      return { depth: reached, nodes: searchNodes };
    }

    return { solve, ponder };
  }

  let aiWorker = null;
  let fallbackEngine = null;
  const pendingCallbacks = new Map();

  function initWorker() {
    try {
      const workerCode = `
        const engine = (${createEngineCore.toString()})();
        self.onmessage = function(e) {
          const { reqId, cmd, payload } = e.data;
          try {
            const result = cmd === 'ponder' ? engine.ponder(payload) : engine.solve(payload);
            self.postMessage({ reqId, ok: true, result });
          } catch (err) {
            self.postMessage({ reqId, ok: false, error: String(err) });
          }
        };
      `;
      const blob = new Blob([workerCode], { type: 'application/javascript' });
      const blobUrl = URL.createObjectURL(blob);
      const worker = new Worker(blobUrl);
      aiWorker = worker;
      URL.revokeObjectURL(blobUrl);
      worker.onmessage = (e) => {
        const { reqId, ok, result, error } = e.data || {};
        const cb = pendingCallbacks.get(reqId);
        if (cb) {
          pendingCallbacks.delete(reqId);
          if (ok) cb.resolve(result);
          else cb.reject(new Error(error || '未知引擎错误'));
        }
      };
      worker.onerror = (event) => {
        if (event && event.preventDefault) event.preventDefault();
        if (aiWorker === worker) {
          aiWorker = null;
          try {
            worker.terminate();
          } catch (_) {}
          if (!fallbackEngine) fallbackEngine = createEngineCore();
          statsText = '主线程模式运行';
          const error = new Error('Worker 不可用，已切换主线程');
          for (const cb of pendingCallbacks.values()) cb.reject(error);
          pendingCallbacks.clear();
          refreshUI();
        }
      };
    } catch (_) {
      aiWorker = null;
      if (!fallbackEngine) fallbackEngine = createEngineCore();
      statsText = '主线程模式运行';
    }
  }

  function callEngine(cmd, payload) {
    if (aiWorker) {
      try {
        return new Promise((resolve, reject) => {
          const reqId = ++workerReqId;
          pendingCallbacks.set(reqId, { resolve, reject });
          aiWorker.postMessage({ reqId, cmd, payload });
        });
      } catch (_) {
        try {
          aiWorker.terminate();
        } catch (__) {}
        aiWorker = null;
        if (!fallbackEngine) fallbackEngine = createEngineCore();
        statsText = '主线程模式运行';
        const error = new Error('Worker 发送失败，已切换主线程');
        for (const cb of pendingCallbacks.values()) cb.reject(error);
        pendingCallbacks.clear();
      }
    }
    if (!fallbackEngine) fallbackEngine = createEngineCore();
    if (cmd === 'ponder') {
      return Promise.resolve(fallbackEngine.ponder(payload));
    }
    // 让出一次事件循环，使“深算中”状态先在界面绘制出来。
    return new Promise((resolve, reject) => {
      setTimeout(() => {
        try {
          resolve(fallbackEngine.solve(payload));
        } catch (err) {
          reject(err);
        }
      }, 20);
    });
  }

  // =========================================================
  // 4. HullQin 五子棋精准 SVG 识盘与落子适配器（v4.1 重写）
  // =========================================================
  function findBoardSVG() {
    const svgs = Array.from(document.querySelectorAll('svg'));
    let best = null;
    let bestArea = 0;
    for (const svg of svgs) {
      const rect = svg.getBoundingClientRect();
      if (rect.width < 180 || rect.height < 180) continue;
      const ratio = rect.width / rect.height;
      if (ratio < 0.75 || ratio > 1.35) continue;
      const area = rect.width * rect.height;
      if (area > bestArea) {
        bestArea = area;
        best = svg;
      }
    }
    return best;
  }

  function getSvgViewBox(svg) {
    if (svg.viewBox && svg.viewBox.baseVal && svg.viewBox.baseVal.width > 0) {
      return svg.viewBox.baseVal;
    }
    const rect = svg.getBoundingClientRect();
    return { x: 0, y: 0, width: rect.width, height: rect.height };
  }

  const svgGeomCache = new WeakMap();

  function extractGridGeometry(svg) {
    const vb = getSvgViewBox(svg);
    const lines = svg.querySelectorAll('line');
    const paths = lines.length < SIZE * 2 ? svg.querySelectorAll('path') : null;
    const cacheKey = `${vb.x}|${vb.y}|${vb.width}|${vb.height}|${lines.length}|${paths ? paths.length : -1}`;
    const cached = svgGeomCache.get(svg);
    if (cached && cached.key === cacheKey) return cached.geom;

    const minLineLen = Math.min(vb.width, vb.height) * 0.4;
    const eps = Math.max(0.05, Math.min(vb.width, vb.height) * 0.002);
    const xsSet = [];
    const ysSet = [];

    // 1. 解析 <line> 网格线（采用相对比例阈值，兼容任意 viewBox 尺寸）
    for (const ln of lines) {
      const x1 = parseFloat(ln.getAttribute('x1'));
      const y1 = parseFloat(ln.getAttribute('y1'));
      const x2 = parseFloat(ln.getAttribute('x2'));
      const y2 = parseFloat(ln.getAttribute('y2'));
      if ([x1, y1, x2, y2].some(Number.isNaN)) continue;

      if (Math.abs(x1 - x2) <= eps && Math.abs(y1 - y2) >= minLineLen) xsSet.push(x1);
      else if (Math.abs(y1 - y2) <= eps && Math.abs(x1 - x2) >= minLineLen) ysSet.push(y1);
    }

    // 2. 兼容使用 <path> 绘制网格线的棋盘
    if (xsSet.length < SIZE || ysSet.length < SIZE) {
      for (const path of paths || svg.querySelectorAll('path')) {
        const d = path.getAttribute('d') || '';
        const segs = d.match(
          /[Mm]\s*[-+]?[\d.]+\s*[,\s]\s*[-+]?[\d.]+\s*[LlHhVv]\s*[-+]?[\d.]+(?:\s*[,\s]\s*[-+]?[\d.]+)?/g
        );
        if (!segs) continue;
        for (const seg of segs) {
          const m = seg.match(
            /[Mm]\s*([-+]?[\d.]+)\s*[,\s]\s*([-+]?[\d.]+)\s*([LlHhVv])\s*([-+]?[\d.]+)(?:\s*[,\s]\s*([-+]?[\d.]+))?/
          );
          if (!m) continue;
          const x1 = parseFloat(m[1]),
            y1 = parseFloat(m[2]),
            cmd = m[3];
          let x2 = x1,
            y2 = y1;
          if (cmd === 'L') {
            x2 = parseFloat(m[4]);
            y2 = parseFloat(m[5]);
          } else if (cmd === 'l') {
            x2 = x1 + parseFloat(m[4]);
            y2 = y1 + parseFloat(m[5]);
          } else if (cmd === 'H') x2 = parseFloat(m[4]);
          else if (cmd === 'h') x2 = x1 + parseFloat(m[4]);
          else if (cmd === 'V') y2 = parseFloat(m[4]);
          else if (cmd === 'v') y2 = y1 + parseFloat(m[4]);

          if (Math.abs(x1 - x2) <= eps && Math.abs(y1 - y2) >= minLineLen) xsSet.push(x1);
          else if (Math.abs(y1 - y2) <= eps && Math.abs(x1 - x2) >= minLineLen) ysSet.push(y1);
        }
      }
    }

    const dedupe = (arr) => {
      arr.sort((a, b) => a - b);
      const out = [];
      const mergeTol = Math.min(vb.width, vb.height) * 0.012;
      for (const v of arr) {
        if (out.length === 0 || Math.abs(v - out[out.length - 1]) > mergeTol) out.push(v);
      }
      return out;
    };

    let xs = dedupe(xsSet);
    let ys = dedupe(ysSet);

    // 若外框线导致出现 17 条线（含左右外框），去掉首尾外框
    if (xs.length === SIZE + 2) xs = xs.slice(1, SIZE + 1);
    if (ys.length === SIZE + 2) ys = ys.slice(1, SIZE + 1);

    let geom;
    if (xs.length === SIZE && ys.length === SIZE) {
      const stepX = (xs[SIZE - 1] - xs[0]) / (SIZE - 1);
      const stepY = (ys[SIZE - 1] - ys[0]) / (SIZE - 1);
      geom = { xs, ys, step: (stepX + stepY) / 2, exact: true };
    } else {
      const stepX = vb.width / (SIZE + 1);
      const stepY = vb.height / (SIZE + 1);
      xs = Array.from({ length: SIZE }, (_, i) => vb.x + stepX * (i + 1));
      ys = Array.from({ length: SIZE }, (_, i) => vb.y + stepY * (i + 1));
      geom = { xs, ys, step: (stepX + stepY) / 2, exact: false };
    }
    svgGeomCache.set(svg, { key: cacheKey, geom });
    return geom;
  }

  function parseCssColorLuma(colorStr) {
    if (!colorStr) return -1;
    const s = colorStr.toLowerCase().trim();
    if (!s || s === 'none' || s === 'transparent') return -1;
    if (s === 'black') return 0;
    if (s === 'white') return 255;

    const rgbMatch = s.match(/rgba?\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)(?:\s*,\s*([\d.]+))?/);
    if (rgbMatch) {
      if (rgbMatch[4] !== undefined && parseFloat(rgbMatch[4]) < 0.2) return -1;
      const r = Number(rgbMatch[1]),
        g = Number(rgbMatch[2]),
        b = Number(rgbMatch[3]);
      if (Math.max(r, g, b) - Math.min(r, g, b) > 55) return -1; // 排除彩色标记
      return 0.299 * r + 0.587 * g + 0.114 * b;
    }

    if (s.startsWith('#')) {
      let hex = s.slice(1);
      if (hex.length === 3)
        hex = hex
          .split('')
          .map((ch) => ch + ch)
          .join('');
      if (hex.length >= 6) {
        const r = parseInt(hex.slice(0, 2), 16);
        const g = parseInt(hex.slice(2, 4), 16);
        const b = parseInt(hex.slice(4, 6), 16);
        if (Math.max(r, g, b) - Math.min(r, g, b) > 55) return -1;
        return 0.299 * r + 0.587 * g + 0.114 * b;
      }
    }
    return -1;
  }

  const svgGradCache = new WeakMap();

  // 真实解析 SVG 渐变（radialGradient / linearGradient）<stop> 亮度
  function parseStoneColor(svg, el) {
    const rawFillOrig = (
      el.getAttribute('fill') ||
      el.style.fill ||
      window.getComputedStyle(el).fill ||
      ''
    ).trim();
    if (!rawFillOrig) return EMPTY;
    const rawFillLower = rawFillOrig.toLowerCase();
    if (rawFillLower === 'none' || rawFillLower === 'transparent') return EMPTY;

    // 1. 优先解析 url(#gradientId) 的真实渐变 stop 颜色（按 SVG 缓存）
    const urlMatch = rawFillOrig.match(/url\(\s*['"]?[^#'"]*#([^'")\s]+)['"]?\s*\)/i);
    if (urlMatch) {
      const gradId = urlMatch[1];
      let cache = svgGradCache.get(svg);
      if (!cache) {
        cache = new Map();
        svgGradCache.set(svg, cache);
      }
      if (cache.has(gradId)) return cache.get(gradId);

      let result = EMPTY;
      let gradEl = document.getElementById(gradId);
      if (!gradEl) {
        const safeId =
          typeof CSS !== 'undefined' && CSS.escape ? CSS.escape(gradId) : gradId.replace(/"/g, '\\"');
        gradEl = svg.querySelector(`[id="${safeId}"]`) || document.querySelector(`[id="${safeId}"]`);
      }
      if (gradEl) {
        const stops = Array.from(gradEl.querySelectorAll('stop'));
        let sum = 0;
        let cnt = 0;
        for (const st of stops) {
          const cStr =
            st.getAttribute('stop-color') || st.style.stopColor || window.getComputedStyle(st).stopColor || '';
          const luma = parseCssColorLuma(cStr);
          if (luma >= 0) {
            sum += luma;
            cnt++;
          }
        }
        if (cnt > 0) {
          const avg = sum / cnt;
          if (avg < 125) result = BLACK;
          else if (avg > 150) result = WHITE;
        }
      }
      // 仅在无法查到渐变节点时才用完整单词匹配
      if (result === EMPTY) {
        if (/(black|dark)/i.test(gradId)) result = BLACK;
        else if (/(white|light)/i.test(gradId)) result = WHITE;
      }
      cache.set(gradId, result);
      return result;
    }

    // 2. 纯色 fill（rgb / hex / color name）
    const luma = parseCssColorLuma(rawFillLower);
    if (luma >= 0) {
      if (luma < 120) return BLACK;
      if (luma > 155) return WHITE;
    }
    return EMPTY;
  }

  // 兼容嵌套 <g transform="translate(...)"> 的圆棋子坐标换算
  function getCircleSvgCenter(svg, circle) {
    const cx = parseFloat(circle.getAttribute('cx') || '0');
    const cy = parseFloat(circle.getAttribute('cy') || '0');
    if (Number.isNaN(cx) || Number.isNaN(cy)) return null;
    try {
      const ctm = circle.getCTM();
      const rootCtm = svg.getCTM();
      if (ctm && rootCtm) {
        const rel = rootCtm.inverse().multiply(ctm);
        const pt = svg.createSVGPoint();
        pt.x = cx;
        pt.y = cy;
        const out = pt.matrixTransform(rel);
        return { cx: out.x, cy: out.y, scale: Math.hypot(rel.a, rel.b) || 1 };
      }
    } catch (_) {}
    return { cx, cy, scale: 1 };
  }

  // HullQin 当前版本把已落子渲染为 <use xlink:href="#piece" fill="url(#black|white)" x y>，
  // defs 里的模板圆并不是棋子。以下辅助函数专门读取这类真正落下的 <use>。
  function getUseHref(use) {
    return (
      use.getAttribute('xlink:href') ||
      use.getAttribute('href') ||
      use.getAttributeNS('http://www.w3.org/1999/xlink', 'href') ||
      ''
    ).trim();
  }

  function readSvgUseBoardState(svg, geom) {
    const board = Array.from({ length: SIZE }, () => Array(SIZE).fill(EMPTY));
    const debugSamples = [];
    const uses = Array.from(svg.querySelectorAll('use'));
    for (const use of uses) {
      if (use.dataset && use.dataset.wzqAiHint === '1') continue;
      if (use.closest && use.closest('[data-wzq-ai-hint="1"]')) continue;
      const href = getUseHref(use);
      const frag = (href.split('#').pop() || '').toLowerCase();
      // #hover 是当前玩家的落点提示，#proposal 是交换/打点预览，#mark 是星位，均不是已落棋子。
      const looksLikeStone = ['piece', 'stone', 'black', 'white'].includes(frag);
      if (!looksLikeStone) continue;
      const x = parseFloat(use.getAttribute('x'));
      const y = parseFloat(use.getAttribute('y'));
      if (!Number.isFinite(x) || !Number.isFinite(y)) continue;
      let color = parseStoneColor(svg, use);
      if (color === EMPTY) {
        if (frag === 'white') color = WHITE;
        else if (frag === 'black') color = BLACK;
      }
      if (debugSamples.length < 12) {
        debugSamples.push({
          href,
          x,
          y,
          fill: use.getAttribute('fill') || '',
          parsed: color,
        });
      }
      if (color === EMPTY) continue;

      let bestCol = -1;
      let bestRow = -1;
      let minDx = Infinity;
      let minDy = Infinity;
      for (let i = 0; i < SIZE; i++) {
        const dx = Math.abs(x - geom.xs[i]);
        const dy = Math.abs(y - geom.ys[i]);
        if (dx < minDx) {
          minDx = dx;
          bestCol = i;
        }
        if (dy < minDy) {
          minDy = dy;
          bestRow = i;
        }
      }
      if (minDx < geom.step * 0.45 && minDy < geom.step * 0.45) {
        board[bestRow][bestCol] = color;
      }
    }
    let blackCount = 0;
    let whiteCount = 0;
    for (let r = 0; r < SIZE; r++) {
      for (let c = 0; c < SIZE; c++) {
        if (board[r][c] === BLACK) blackCount++;
        else if (board[r][c] === WHITE) whiteCount++;
      }
    }
    return {
      svg,
      geom,
      board,
      blackCount,
      whiteCount,
      total: blackCount + whiteCount,
      debugSamples,
      reader: 'svg-use',
    };
  }

  // 兼容其他把棋子画成独立 <circle> 的 SVG 棋盘。
  function readCircleBoardState(svg, geom) {
    const board = Array.from({ length: SIZE }, () => Array(SIZE).fill(EMPTY));
    const debugSamples = [];
    const circles = Array.from(svg.querySelectorAll('circle'));
    for (const circle of circles) {
      if (circle.dataset && circle.dataset.wzqAiHint === '1') continue;
      if (circle.closest && (circle.closest('defs') || circle.closest('[data-wzq-ai-hint="1"]'))) continue;
      const pos = getCircleSvgCenter(svg, circle);
      if (!pos) continue;
      const rAttr = parseFloat(circle.getAttribute('r'));
      const effectiveR = Number.isNaN(rAttr) ? geom.step * 0.4 : rAttr * pos.scale;
      // 过滤棋盘天元/星位小黑点（通常半径 < 0.2 * step）
      if (effectiveR < geom.step * 0.22) continue;
      const color = parseStoneColor(svg, circle);
      if (debugSamples.length < 12) {
        debugSamples.push({
          fill: circle.getAttribute('fill') || window.getComputedStyle(circle).fill,
          r: Number(effectiveR.toFixed(2)),
          cx: Number(pos.cx.toFixed(1)),
          cy: Number(pos.cy.toFixed(1)),
          parsed: color,
        });
      }
      if (color === EMPTY) continue;
      let bestCol = -1;
      let bestRow = -1;
      let minDx = Infinity;
      let minDy = Infinity;
      for (let i = 0; i < SIZE; i++) {
        const dx = Math.abs(pos.cx - geom.xs[i]);
        const dy = Math.abs(pos.cy - geom.ys[i]);
        if (dx < minDx) {
          minDx = dx;
          bestCol = i;
        }
        if (dy < minDy) {
          minDy = dy;
          bestRow = i;
        }
      }
      if (minDx < geom.step * 0.45 && minDy < geom.step * 0.45) {
        board[bestRow][bestCol] = color;
      }
    }
    let blackCount = 0;
    let whiteCount = 0;
    for (let r = 0; r < SIZE; r++) {
      for (let c = 0; c < SIZE; c++) {
        if (board[r][c] === BLACK) blackCount++;
        else if (board[r][c] === WHITE) whiteCount++;
      }
    }
    return {
      svg,
      geom,
      board,
      blackCount,
      whiteCount,
      total: blackCount + whiteCount,
      debugSamples,
      reader: 'svg-circle',
    };
  }

  function readBoardState() {
    const svg = findBoardSVG();
    if (!svg) return null;
    const geom = extractGridGeometry(svg);
    // 官网当前模板同时含 g#piece 的渐变圆；此时必须按真实落子 <use> 读取，绝不能数 defs 模板。
    const isHullQinUseBoard =
      Boolean(svg.querySelector('g#piece, g#hover')) || Boolean(svg.querySelector('use'));
    return isHullQinUseBoard ? readSvgUseBoardState(svg, geom) : readCircleBoardState(svg, geom);
  }

  function getGamePageText() {
    const body = document.body;
    if (!body) return '';
    const chunks = [];
    for (const node of body.childNodes) {
      if (node.nodeType === 1) {
        if (node.id === 'wzq-ai-panel') continue;
        const tag = node.tagName;
        if (tag === 'SCRIPT' || tag === 'STYLE' || tag === 'NOSCRIPT') continue;
        const txt = typeof node.innerText === 'string' ? node.innerText : node.textContent;
        if (txt) chunks.push(txt);
      } else if (node.nodeType === 3 && node.nodeValue) {
        chunks.push(node.nodeValue);
      }
    }
    return chunks.join('\n');
  }

  function detectGameStatus(state) {
    const bodyText = getGamePageText();
    const compactText = bodyText.replace(/\s+/g, '');
    const isGameOver =
      /和棋|平局|黑棋胜|白棋胜|黑方胜|白方胜|黑棋获胜|白棋获胜|获胜|胜利|已结束|再来一局|重开,?我执黑/.test(
        compactText
      );
    const isWaitingRoom =
      compactText.includes('请等待房主开始游戏') ||
      compactText.includes('开始游戏') ||
      compactText.includes('等待开局');
    if (isGameOver) return { active: false, myTurn: false, reason: '本局已结束' };
    if (isWaitingRoom && state.total === 0) return { active: false, myTurn: false, reason: '等待开局' };

    // 盲棋自检熔断：正常五子棋中，黑子数只能等于白子数，或比白子多 1 颗
    const diff = state.blackCount - state.whiteCount;
    if (diff < 0 || diff > 1) {
      return {
        active: true,
        myTurn: false,
        corrupted: true,
        reason: `⚠️ 识盘异常（黑${state.blackCount}/白${state.whiteCount}），已暂停防送分`,
      };
    }

    const turnByText =
      bodyText.includes('等你下棋') || bodyText.includes('轮到你') || bodyText.includes('你的回合');
    const parityTurnColor = state.blackCount <= state.whiteCount ? BLACK : WHITE;
    let myColor = settings.myColor;
    if (myColor === 0) {
      if (turnByText) {
        myColor = parityTurnColor;
      } else {
        // 官网等待对手时显示“等黑方下棋 / 等白方下棋”，据此可稳定反推我方颜色。
        const waitMatch = bodyText.match(/等\s*([黑白])\s*方\s*下棋/);
        if (waitMatch) {
          const waitingColor = waitMatch[1] === '黑' ? BLACK : WHITE;
          myColor = waitingColor === BLACK ? WHITE : BLACK;
        } else if (
          bodyText.includes('对手下棋') ||
          bodyText.includes('对方下棋') ||
          bodyText.includes('对方思考')
        ) {
          myColor = parityTurnColor === BLACK ? WHITE : BLACK;
        } else {
          // 文案切换的极短间隙：下一手是对方时，反推更可靠；若实际上轮到我方，下一次轮询会由“等你下棋”纠正。
          myColor = parityTurnColor === BLACK ? WHITE : BLACK;
        }
      }
    }
    const explicitWait = bodyText.match(/等\s*([黑白])\s*方\s*下棋/);
    const myTurn =
      turnByText || (settings.myColor !== 0 && parityTurnColor === settings.myColor && !explicitWait);
    return {
      active: true,
      myTurn,
      myColor,
      corrupted: false,
      reason: myTurn
        ? `轮到我方（${myColor === BLACK ? '黑棋' : '白棋'}）`
        : `等待对手落子（${myColor === BLACK ? '白棋' : '黑棋'}）…`,
    };
  }

  function clickIntersection(svg, geom, r, c) {
    const svgX = geom.xs[c];
    const svgY = geom.ys[r];
    let clientX = 0;
    let clientY = 0;

    try {
      const pt = svg.createSVGPoint();
      pt.x = svgX;
      pt.y = svgY;
      const ctm = svg.getScreenCTM();
      if (ctm) {
        const screenPt = pt.matrixTransform(ctm);
        clientX = screenPt.x;
        clientY = screenPt.y;
      }
    } catch (_) {}

    if (!clientX && !clientY) {
      const rect = svg.getBoundingClientRect();
      const vb = getSvgViewBox(svg);
      clientX = rect.left + ((svgX - vb.x) / vb.width) * rect.width;
      clientY = rect.top + ((svgY - vb.y) / vb.height) * rect.height;
    }

    // 官网的可落子命中区是 <use href="#hover" class="wzq-undropped-piece">。
    // 直接定位这个真实节点，避免提示圈、浮层或渐变模板挡住 elementFromPoint。
    let directTarget = null;
    for (const use of Array.from(svg.querySelectorAll('use'))) {
      const frag = (getUseHref(use).split('#').pop() || '').toLowerCase();
      if (frag !== 'hover') continue;
      const ux = parseFloat(use.getAttribute('x'));
      const uy = parseFloat(use.getAttribute('y'));
      if (Math.abs(ux - svgX) < 0.01 && Math.abs(uy - svgY) < 0.01) {
        directTarget = use;
        break;
      }
    }

    const isUseBoard = Boolean(svg.querySelector('g#piece, g#hover'));
    let target = directTarget || document.elementFromPoint(clientX, clientY) || svg;
    if (isUseBoard && !directTarget) {
      // 不在可落点列表中的位置可能是“禁手点/已有子/非我方回合”，宁可不点。
      const hitFrag = target instanceof Element ? getUseHref(target).split('#').pop() : '';
      if ((hitFrag || '').toLowerCase() !== 'hover') return false;
    }
    if (!target) return false;

    const evtOpts = {
      bubbles: true,
      cancelable: true,
      composed: true,
      view: window,
      clientX,
      clientY,
      button: 0,
      buttons: 1,
    };
    try {
      target.dispatchEvent(new PointerEvent('pointerdown', evtOpts));
    } catch (_) {}
    target.dispatchEvent(new MouseEvent('mousedown', evtOpts));
    try {
      target.dispatchEvent(new PointerEvent('pointerup', { ...evtOpts, buttons: 0 }));
    } catch (_) {}
    target.dispatchEvent(new MouseEvent('mouseup', { ...evtOpts, buttons: 0 }));
    target.dispatchEvent(new MouseEvent('click', { ...evtOpts, buttons: 0 }));

    setTimeout(() => {
      const btns = Array.from(document.querySelectorAll('button'));
      const confirmBtn = btns.find((b) => {
        const t = (b.innerText || '').trim();
        return (t === '落子' || t === '确认落子' || t === '确定') && b.offsetParent !== null;
      });
      if (confirmBtn) confirmBtn.click();
    }, 100);
    return true;
  }

  function renderHints(svg, geom, top3) {
    svg.querySelectorAll('[data-wzq-ai-hint="1"]').forEach((el) => el.remove());
    if (!settings.showHint || !top3 || top3.length === 0) return;

    const ns = 'http://www.w3.org/2000/svg';
    const styles = [
      { fill: 'rgba(20, 20, 22, 0.72)', stroke: '#34d399', text: '#6ee7b7', label: '1' },
      { fill: 'rgba(20, 20, 22, 0.56)', stroke: '#60a5fa', text: '#93c5fd', label: '2' },
      { fill: 'rgba(20, 20, 22, 0.44)', stroke: '#a1a1aa', text: '#e4e4e7', label: '3' },
    ];

    top3.forEach((m, i) => {
      const st = styles[i] || styles[2];
      const ring = document.createElementNS(ns, 'circle');
      ring.setAttribute('cx', geom.xs[m.c]);
      ring.setAttribute('cy', geom.ys[m.r]);
      ring.setAttribute('r', (geom.step * (i === 0 ? 0.41 : 0.34)).toFixed(2));
      ring.setAttribute('fill', st.fill);
      ring.setAttribute('stroke', st.stroke);
      ring.setAttribute('stroke-width', Math.max(1.5, geom.step * (i === 0 ? 0.08 : 0.065)).toFixed(2));
      ring.setAttribute('pointer-events', 'none');
      ring.dataset.wzqAiHint = '1';
      svg.appendChild(ring);

      const txt = document.createElementNS(ns, 'text');
      txt.setAttribute('x', geom.xs[m.c]);
      txt.setAttribute('y', geom.ys[m.r] + geom.step * 0.13);
      txt.setAttribute('text-anchor', 'middle');
      txt.setAttribute('font-family', 'Inter, ui-monospace, SFMono-Regular, Menlo, sans-serif');
      txt.setAttribute('font-size', (geom.step * (i === 0 ? 0.4 : 0.34)).toFixed(1));
      txt.setAttribute('font-weight', '700');
      txt.setAttribute('fill', st.text);
      txt.setAttribute('pointer-events', 'none');
      txt.textContent = st.label;
      txt.dataset.wzqAiHint = '1';
      svg.appendChild(txt);
    });
  }

  // =========================================================
  // 5. MutationObserver 调度 + 异常熔断 + 后台预算
  // =========================================================
  let boardObserverTimer = 0;

  function attachBoardObserver(svg) {
    if (!svg || svg === observedSvg) return;
    if (boardObserver) boardObserver.disconnect();
    if (boardObserverTimer) {
      clearTimeout(boardObserverTimer);
      boardObserverTimer = 0;
    }
    observedSvg = svg;
    boardObserver = new MutationObserver((mutations) => {
      const meaningful = mutations.some(
        (m) =>
          Array.from(m.addedNodes).some((n) => !(n.dataset && n.dataset.wzqAiHint === '1')) ||
          Array.from(m.removedNodes).some((n) => !(n.dataset && n.dataset.wzqAiHint === '1'))
      );
      if (meaningful) {
        if (boardObserverTimer) clearTimeout(boardObserverTimer);
        boardObserverTimer = setTimeout(() => {
          boardObserverTimer = 0;
          if (!document.hidden) runStep(false);
        }, 60);
      }
    });
    boardObserver.observe(svg, { childList: true, subtree: true });
  }

  async function runPonder(state, game) {
    if (!settings.ponder || !aiWorker || isThinking || isPondering || game.corrupted || document.hidden) return;
    const pSig = `${state.total}_${state.blackCount}_${state.whiteCount}_${settings.mode}`;
    if (pSig === lastPonderSig || state.total < 2) return;
    lastPonderSig = pSig;
    isPondering = true;
    try {
      const oppColor = game.myColor === BLACK ? WHITE : BLACK;
      const res = await callEngine('ponder', {
        rawBoard: state.board,
        myColor: game.myColor,
        oppColor,
        modeCfg: MODES[settings.mode],
        modeId: settings.mode,
        forbiddenFlag: settings.renjuForbidden,
        ponderMs: 120,
      });
      if (!isThinking && res && res.nodes > 0) {
        statsText = `后台预热完成（深${res.depth} ·${res.nodes.toLocaleString()}节点）`;
        refreshUI();
      }
    } catch (_) {
    } finally {
      isPondering = false;
    }
  }

  async function runStep(forceMove = false) {
    if (isThinking) return;
    const state = readBoardState();
    if (!state) {
      statusText = '未检测到五子棋棋盘（请进入对局）';
      boardCountText = '—';
      refreshUI();
      return;
    }

    attachBoardObserver(state.svg);
    boardCountText = `黑${state.blackCount} / 白${state.whiteCount}`;
    const game = detectGameStatus(state);
    statusText = game.reason;
    if (!game.active) {
      lastMoveSignature = '';
      lastPonderSig = '';
      if (!lastResult) tacticText = '—';
      renderHints(state.svg, state.geom, null);
      refreshUI();
      return;
    }
    if (game.corrupted && !forceMove) {
      if (Date.now() - lastDiagLogTime > 5000) {
        lastDiagLogTime = Date.now();
        console.warn('[WZQ-AI 识盘诊断] 黑白子数异常，已暂停自动落子。棋子样本：', state.debugSamples);
      }
      refreshUI();
      return;
    }
    if (!game.myTurn && !forceMove) {
      // 对手回合或我方已落子后，上一轮建议圈已过时：及时清除，避免盖在刚下的棋子上。
      renderHints(state.svg, state.geom, null);
      tacticText = '—';
      lastResult = null;
      lastMoveSignature = '';
      refreshUI();
      runPonder(state, game);
      return;
    }

    const sig = `${state.total}_${state.blackCount}_${state.whiteCount}_${game.myColor}_${settings.mode}_${settings.renjuForbidden}_${settings.thinkMs}`;
    if (!forceMove && sig === lastMoveSignature && !settings.autoPlay) {
      // React 重渲染可能移除我们附加在 SVG 上的提示节点；缓存命中时补画一次。
      if (
        settings.showHint &&
        lastResult &&
        lastResult.top3 &&
        state.svg.querySelectorAll('[data-wzq-ai-hint="1"]').length < lastResult.top3.length
      ) {
        renderHints(state.svg, state.geom, lastResult.top3);
      }
      refreshUI();
      return;
    }

    const requestRevision = settingsRevision;
    const myColor = game.myColor || (state.blackCount <= state.whiteCount ? BLACK : WHITE);
    isThinking = true;
    statusText = `v4.1 深算中（上限 ${settings.thinkMs}ms）…`;
    refreshUI();

    try {
      const result = await callEngine('solve', {
        rawBoard: state.board,
        myColor,
        modeCfg: MODES[settings.mode],
        modeId: settings.mode,
        forbiddenFlag: settings.renjuForbidden,
        thinkMs: settings.thinkMs,
      });
      if (requestRevision !== settingsRevision) {
        isThinking = false;
        statusText = '设置已更新，正在按新设置重新评估…';
        refreshUI();
        return;
      }

      const latest = readBoardState();
      if (!latest) {
        isThinking = false;
        statusText = '棋盘已离开页面，已停止本次计算';
        refreshUI();
        return;
      }
      if (latest.total !== state.total || latest.board[result.r][result.c] !== EMPTY) {
        isThinking = false;
        lastMoveSignature = '';
        statusText = '棋盘已变化，正在重新评估…';
        refreshUI();
        return;
      }

      lastResult = result;
      lastMoveSignature = sig;
      tacticText = `${coordToText(result.r, result.c)} · ${result.reason}`;
      statsText = `${result.modeTag} | 深${result.depth} · ${result.nodes.toLocaleString()}节点 · ${result.ms}ms`;
      renderHints(latest.svg, latest.geom, result.top3);

      if (forceMove || settings.autoPlay) {
        statusText = `准备落子 ${coordToText(result.r, result.c)}`;
        refreshUI();
        const waitMs = forceMove ? 40 : Math.max(0, settings.delayMs);
        await new Promise((resolve) => setTimeout(resolve, waitMs));

        if (requestRevision !== settingsRevision || (!forceMove && !settings.autoPlay)) {
          isThinking = false;
          statusText =
            requestRevision !== settingsRevision ? '设置已更新，已取消上次落子' : '自动下棋已关闭，仅保留建议';
          refreshUI();
          return;
        }

        const check = readBoardState();
        if (!check) {
          isThinking = false;
          statusText = '未检测到棋盘，已取消落子';
          refreshUI();
          return;
        }
        const latestGame = detectGameStatus(check);
        const boardDrifted = check.total !== latest.total || check.board[result.r][result.c] !== EMPTY;
        const turnLost =
          !forceMove &&
          (!latestGame.active ||
            latestGame.corrupted ||
            !latestGame.myTurn ||
            latestGame.myColor !== game.myColor);
        if (boardDrifted || turnLost) {
          isThinking = false;
          lastMoveSignature = '';
          statusText = '棋盘或回合已变化，已取消本次落子，等待重新计算…';
          refreshUI();
          return;
        }

        const sent = clickIntersection(check.svg, check.geom, result.r, result.c);
        if (sent) {
          renderHints(check.svg, check.geom, null);
          tacticText = '—';
          lastResult = null;
          lastMoveSignature = '';
          statusText = `已发送落子 ${coordToText(result.r, result.c)} · 等待棋盘确认`;
        } else {
          lastMoveSignature = '';
          statusText = `暂未找到可落点 ${coordToText(result.r, result.c)}，稍后重试`;
        }
        isThinking = false;
        refreshUI();
        return;
      }
      statusText = `建议落子 ${coordToText(result.r, result.c)}`;
    } catch (err) {
      statusText = `计算异常: ${err && err.message ? err.message : String(err)}`;
      console.warn('[五子棋 AI 助手 v4.1]', err);
    }

    isThinking = false;
    refreshUI();
  }
  // =========================================================
  // 6. 悬浮控制面板 UI
  // =========================================================
  // =========================================================
  // 6. 悬浮控制面板 UI
  // =========================================================
  function createUI() {
    if (document.getElementById('wzq-ai-panel')) return;
    const style = document.createElement('style');
    style.textContent = `
      #wzq-ai-panel {
        position: fixed;
        top: 16px;
        right: 16px;
        width: 312px;
        max-width: calc(100vw - 24px);
        max-height: calc(100vh - 24px);
        z-index: 2147483646;
        overflow: hidden auto;
        color: #f4f4f5;
        background: rgba(20, 20, 22, 0.94);
        -webkit-backdrop-filter: blur(22px) saturate(160%);
        backdrop-filter: blur(22px) saturate(160%);
        border: 1px solid rgba(255, 255, 255, 0.08);
        border-radius: 16px;
        box-shadow: 0 24px 64px -12px rgba(0, 0, 0, 0.72), inset 0 1px 0 rgba(255, 255, 255, 0.08);
        font-family: Inter, -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "PingFang SC", "Microsoft YaHei", sans-serif;
        font-size: 12px;
        line-height: 1.5;
        text-align: left;
        letter-spacing: 0;
        user-select: none;
        box-sizing: border-box;
        scrollbar-width: thin;
        scrollbar-color: rgba(255, 255, 255, 0.16) transparent;
      }
      #wzq-ai-panel *,
      #wzq-ai-panel *::before,
      #wzq-ai-panel *::after {
        box-sizing: border-box;
      }
      #wzq-ai-panel.wzq-collapsed {
        width: 248px;
      }
      #wzq-ai-panel.wzq-collapsed .wzq-ai-body {
        display: none;
      }
      #wzq-ai-panel .wzq-ai-head {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        padding: 11px 12px 10px 13px;
        border-bottom: 1px solid rgba(255, 255, 255, 0.06);
      }
      #wzq-ai-panel .wzq-ai-brand {
        display: flex;
        align-items: center;
        gap: 8px;
        min-width: 0;
        white-space: nowrap;
      }
      #wzq-ai-panel .wzq-ai-badge {
        display: inline-flex;
        align-items: center;
        justify-content: center;
        width: 24px;
        height: 24px;
        flex: 0 0 24px;
        border-radius: 7px;
        color: #f4f4f5;
        background: rgba(255, 255, 255, 0.07);
        border: 1px solid rgba(255, 255, 255, 0.1);
      }
      #wzq-ai-panel .wzq-ai-name {
        color: #f4f4f5;
        font-size: 13px;
        font-weight: 600;
        letter-spacing: -0.01em;
      }
      #wzq-ai-panel .wzq-ai-version {
        padding: 1px 6px;
        border-radius: 999px;
        color: #a1a1aa;
        background: rgba(255, 255, 255, 0.06);
        border: 1px solid rgba(255, 255, 255, 0.08);
        font-family: "JetBrains Mono", "SF Mono", ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
        font-size: 10px;
        font-weight: 500;
      }
      #wzq-ai-panel button {
        font: inherit;
      }
      #wzq-ai-panel .wzq-ai-minimize {
        flex: 0 0 auto;
        padding: 3px 10px;
        border: 1px solid rgba(255, 255, 255, 0.08);
        border-radius: 8px;
        color: #a1a1aa;
        background: rgba(255, 255, 255, 0.045);
        font-size: 11px;
        font-weight: 500;
        cursor: pointer;
        line-height: 1.5;
        transition: background 140ms ease, color 140ms ease, border-color 140ms ease;
      }
      #wzq-ai-panel .wzq-ai-minimize:hover {
        color: #f4f4f5;
        background: rgba(255, 255, 255, 0.1);
        border-color: rgba(255, 255, 255, 0.16);
      }
      #wzq-ai-panel .wzq-ai-summary {
        display: flex;
        align-items: center;
        gap: 8px;
        padding: 9px 13px;
        color: #d4d4d8;
        font-size: 12px;
        line-height: 1.45;
        word-break: break-word;
      }
      #wzq-ai-panel .wzq-ai-dot {
        width: 7px;
        height: 7px;
        flex: 0 0 7px;
        border-radius: 50%;
        background: #71717a;
        box-shadow: 0 0 0 3px rgba(113, 113, 122, 0.16);
        transition: background 160ms ease, box-shadow 160ms ease;
      }
      #wzq-ai-panel[data-tone="active"] .wzq-ai-dot {
        background: #60a5fa;
        box-shadow: 0 0 0 3px rgba(96, 165, 250, 0.18);
        animation: wzq-ai-pulse 1.3s ease-in-out infinite;
      }
      #wzq-ai-panel[data-tone="success"] .wzq-ai-dot {
        background: #34d399;
        box-shadow: 0 0 0 3px rgba(52, 211, 153, 0.16);
      }
      #wzq-ai-panel[data-tone="error"] .wzq-ai-dot {
        background: #f87171;
        box-shadow: 0 0 0 3px rgba(248, 113, 113, 0.16);
      }
      @keyframes wzq-ai-pulse {
        0%, 100% { opacity: 1; }
        50% { opacity: 0.4; }
      }
      @media (prefers-reduced-motion: reduce) {
        #wzq-ai-panel .wzq-ai-dot { animation: none !important; }
      }
      #wzq-ai-panel .wzq-ai-body {
        padding: 0 12px 13px;
      }
      #wzq-ai-panel .wzq-ai-result {
        padding: 11px 12px 10px;
        border: 1px solid rgba(255, 255, 255, 0.065);
        border-radius: 12px;
        background: rgba(255, 255, 255, 0.03);
      }
      #wzq-ai-panel .wzq-ai-caption,
      #wzq-ai-panel .wzq-ai-field > span {
        color: #71717a;
        font-size: 10.5px;
        font-weight: 500;
        letter-spacing: 0.03em;
      }
      #wzq-ai-panel .wzq-ai-tactic {
        margin-top: 3px;
        color: #f4f4f5;
        font-size: 14px;
        font-weight: 600;
        line-height: 1.5;
        letter-spacing: -0.01em;
        word-break: break-word;
      }
      #wzq-ai-panel .wzq-ai-stats {
        margin-top: 4px;
        color: #a1a1aa;
        font-family: "JetBrains Mono", "SF Mono", ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
        font-size: 10.5px;
        font-variant-numeric: tabular-nums;
        line-height: 1.5;
        word-break: break-word;
      }
      #wzq-ai-panel .wzq-ai-grid {
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 9px 8px;
        margin-top: 11px;
      }
      #wzq-ai-panel .wzq-ai-field {
        display: flex;
        flex-direction: column;
        gap: 4px;
        min-width: 0;
        margin: 0;
      }
      #wzq-ai-panel select {
        width: 100%;
        height: 31px;
        margin: 0;
        padding: 0 24px 0 9px;
        border: 1px solid rgba(255, 255, 255, 0.09);
        border-radius: 9px;
        color: #f4f4f5;
        background-color: rgba(0, 0, 0, 0.32);
        background-image: url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='12' height='12' viewBox='0 0 24 24' fill='none' stroke='%23a1a1aa' stroke-width='2' stroke-linecap='round' stroke-linejoin='round'%3E%3Cpath d='m6 9 6 6 6-6'/%3E%3C/svg%3E");
        background-repeat: no-repeat;
        background-position: right 8px center;
        -webkit-appearance: none;
        appearance: none;
        font: inherit;
        font-size: 11.5px;
        line-height: 29px;
        outline: none;
        cursor: pointer;
        transition: border-color 140ms ease, background-color 140ms ease;
      }
      #wzq-ai-panel select:hover {
        border-color: rgba(255, 255, 255, 0.18);
        background-color: rgba(255, 255, 255, 0.05);
      }
      #wzq-ai-panel select:focus-visible,
      #wzq-ai-panel button:focus-visible,
      #wzq-ai-panel input:focus-visible {
        outline: 2px solid #60a5fa;
        outline-offset: 1px;
      }
      #wzq-ai-panel select option {
        color: #f4f4f5;
        background: #18181b;
      }
      #wzq-ai-panel .wzq-ai-desc {
        margin-top: 8px;
        color: #71717a;
        font-size: 10.5px;
        line-height: 1.5;
      }
      #wzq-ai-panel .wzq-ai-switches {
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 8px 10px;
        margin-top: 10px;
        padding: 10px 11px;
        border: 1px solid rgba(255, 255, 255, 0.06);
        border-radius: 12px;
        background: rgba(255, 255, 255, 0.025);
      }
      #wzq-ai-panel .wzq-ai-check {
        display: inline-flex;
        align-items: center;
        gap: 7px;
        min-width: 0;
        margin: 0;
        color: #d4d4d8;
        font-size: 11.5px;
        line-height: 1.4;
        white-space: nowrap;
        cursor: pointer;
      }
      #wzq-ai-panel .wzq-ai-check input {
        position: relative;
        -webkit-appearance: none;
        appearance: none;
        width: 28px;
        height: 16px;
        margin: 0;
        flex: 0 0 28px;
        border-radius: 999px;
        background: rgba(255, 255, 255, 0.13);
        border: 1px solid rgba(255, 255, 255, 0.08);
        cursor: pointer;
        transition: background 160ms ease, border-color 160ms ease;
      }
      #wzq-ai-panel .wzq-ai-check input::after {
        content: "";
        position: absolute;
        top: 2px;
        left: 2px;
        width: 10px;
        height: 10px;
        border-radius: 50%;
        background: #d4d4d8;
        transition: transform 160ms cubic-bezier(.22, 1, .36, 1), background 160ms ease;
      }
      #wzq-ai-panel .wzq-ai-check input:checked {
        background: #3b82f6;
        border-color: #3b82f6;
      }
      #wzq-ai-panel .wzq-ai-check input:checked::after {
        transform: translateX(12px);
        background: #ffffff;
      }
      #wzq-ai-panel .wzq-ai-auto {
        color: #f4f4f5;
        font-weight: 600;
      }
      #wzq-ai-panel .wzq-ai-auto input:checked {
        background: #10b981;
        border-color: #10b981;
      }
      #wzq-ai-panel .wzq-ai-footer {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        margin-top: 11px;
        padding-top: 10px;
        border-top: 1px solid rgba(255, 255, 255, 0.06);
      }
      #wzq-ai-panel .wzq-ai-count {
        color: #71717a;
        font-size: 11px;
        font-family: "JetBrains Mono", "SF Mono", ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
        font-variant-numeric: tabular-nums;
        white-space: nowrap;
      }
      #wzq-ai-panel .wzq-ai-count b {
        color: #e4e4e7;
        font-weight: 600;
      }
      #wzq-ai-panel .wzq-ai-recalc {
        padding: 5px 12px;
        border: 1px solid transparent;
        border-radius: 9px;
        color: #09090b;
        background: #f4f4f5;
        font-size: 11.5px;
        font-weight: 600;
        cursor: pointer;
        white-space: nowrap;
        transition: background 140ms ease, opacity 140ms ease, transform 100ms ease;
      }
      #wzq-ai-panel .wzq-ai-recalc:hover:not(:disabled) {
        background: #ffffff;
      }
      #wzq-ai-panel .wzq-ai-recalc:active:not(:disabled) {
        transform: scale(0.97);
      }
      #wzq-ai-panel .wzq-ai-recalc:disabled {
        opacity: 0.48;
        cursor: default;
      }
      #wzq-ai-panel .wzq-ai-note {
        margin-top: 8px;
        color: #52525b;
        font-size: 10.5px;
        line-height: 1.55;
      }
      @media (max-width: 480px) {
        #wzq-ai-panel {
          top: 8px;
          right: 8px;
          width: 292px;
          max-width: calc(100vw - 16px);
          max-height: calc(100vh - 16px);
        }
      }
      `;
    style.id = 'wzq-ai-style';
    (document.head || document.documentElement).appendChild(style);

    const panel = document.createElement('div');
    panel.id = 'wzq-ai-panel';
    panel.innerHTML = `
      <div class="wzq-ai-head">
        <div class="wzq-ai-brand">
          <span class="wzq-ai-badge" aria-hidden="true">
            <svg width="14" height="14" viewBox="0 0 24 24" fill="none">
              <circle cx="8" cy="8" r="3.2" fill="#f4f4f5"/>
              <circle cx="16" cy="16" r="3.2" stroke="#60a5fa" stroke-width="1.8"/>
              <line x1="4" y1="16" x2="10" y2="16" stroke="rgba(255,255,255,.32)" stroke-width="1.5" stroke-linecap="round"/>
              <line x1="14" y1="8" x2="20" y2="8" stroke="rgba(255,255,255,.32)" stroke-width="1.5" stroke-linecap="round"/>
            </svg>
          </span>
          <span class="wzq-ai-name">五子棋 AI 助手</span>
          <span class="wzq-ai-version">v4.1</span>
        </div>
        <button type="button" id="wzq-ai-minimize" class="wzq-ai-minimize" aria-expanded="true">收起</button>
      </div>
      <div class="wzq-ai-summary">
        <span class="wzq-ai-dot"></span>
        <span id="wzq-ai-status">等待进入对局…</span>
      </div>
      <div id="wzq-ai-body" class="wzq-ai-body">
        <div class="wzq-ai-result">
          <div class="wzq-ai-caption">推荐落点</div>
          <div id="wzq-ai-tactic" class="wzq-ai-tactic">—</div>
          <div id="wzq-ai-stats" class="wzq-ai-stats">v4.1 引擎就绪</div>
        </div>
        <div class="wzq-ai-grid">
          <label class="wzq-ai-field">
            <span>棋力风格</span>
            <select id="wzq-ai-mode">
              <option value="conservative">保守 · 铁壁控盘</option>
              <option value="auto">自动 · 攻守平衡</option>
              <option value="aggressive">激进 · 极限抢攻</option>
            </select>
          </label>
          <label class="wzq-ai-field">
            <span>我方执子</span>
            <select id="wzq-ai-color">
              <option value="0">自动识别</option>
              <option value="1">我执黑棋</option>
              <option value="2">我执白棋</option>
            </select>
          </label>
          <label class="wzq-ai-field">
            <span>单步思考</span>
            <select id="wzq-ai-think">
              <option value="500">快速 · 0.5 秒</option>
              <option value="800">轻算 · 0.8 秒</option>
              <option value="1200">标准 · 1.2 秒</option>
              <option value="1800">深入 · 1.8 秒</option>
              <option value="2500">深算 · 2.5 秒</option>
            </select>
          </label>
          <label class="wzq-ai-field">
            <span>落子延迟</span>
            <select id="wzq-ai-delay">
              <option value="0">不延迟</option>
              <option value="100">0.1 秒</option>
              <option value="250">0.25 秒</option>
              <option value="500">0.5 秒</option>
              <option value="800">0.8 秒</option>
            </select>
          </label>
        </div>
        <div id="wzq-ai-mode-desc" class="wzq-ai-desc"></div>
        <div class="wzq-ai-switches">
          <label class="wzq-ai-check wzq-ai-auto">
            <input type="checkbox" id="wzq-ai-auto" />
            <span>自动下棋</span>
          </label>
          <label class="wzq-ai-check">
            <input type="checkbox" id="wzq-ai-hint" />
            <span>显示推荐圈</span>
          </label>
          <label class="wzq-ai-check">
            <input type="checkbox" id="wzq-ai-ponder" />
            <span>后台预热</span>
          </label>
          <label class="wzq-ai-check">
            <input type="checkbox" id="wzq-ai-forbid" />
            <span>黑棋有禁手</span>
          </label>
        </div>
        <div class="wzq-ai-footer">
          <span class="wzq-ai-count">盘面 <b id="wzq-ai-count">黑 0 / 白 0</b></span>
          <button type="button" id="wzq-ai-recalc" class="wzq-ai-recalc">重新计算</button>
        </div>
        <div class="wzq-ai-note">默认仅显示建议；开启「自动下棋」后自动落子，可随时关闭。</div>
      </div>
    `;
    document.body.appendChild(panel);

    uiRefs = {
      panel,
      minimize: panel.querySelector('#wzq-ai-minimize'),
      status: panel.querySelector('#wzq-ai-status'),
      tactic: panel.querySelector('#wzq-ai-tactic'),
      stats: panel.querySelector('#wzq-ai-stats'),
      mode: panel.querySelector('#wzq-ai-mode'),
      color: panel.querySelector('#wzq-ai-color'),
      think: panel.querySelector('#wzq-ai-think'),
      delay: panel.querySelector('#wzq-ai-delay'),
      modeDesc: panel.querySelector('#wzq-ai-mode-desc'),
      auto: panel.querySelector('#wzq-ai-auto'),
      hint: panel.querySelector('#wzq-ai-hint'),
      ponder: panel.querySelector('#wzq-ai-ponder'),
      forbid: panel.querySelector('#wzq-ai-forbid'),
      count: panel.querySelector('#wzq-ai-count'),
      recalc: panel.querySelector('#wzq-ai-recalc'),
    };
    uiReady = true;

    // 面板在 React 根节点之外；阻止指针事件向页面冒泡，避免点击面板时误触棋盘。
    ['pointerdown', 'mousedown', 'mouseup', 'click'].forEach((type) => {
      panel.addEventListener(type, (event) => event.stopPropagation());
    });
    uiRefs.minimize.addEventListener('click', () => {
      settings.minimized = !settings.minimized;
      saveSettings();
      refreshUI();
    });
    uiRefs.auto.addEventListener('change', () => {
      settings.autoPlay = uiRefs.auto.checked;
      markSettingsChanged(settings.autoPlay ? '自动下棋已开启，正在计算…' : '自动下棋已关闭（仅显示建议）');
    });
    uiRefs.mode.addEventListener('change', () => {
      if (!MODES[uiRefs.mode.value]) return;
      settings.mode = uiRefs.mode.value;
      markSettingsChanged(`已切换棋力风格：${MODES[settings.mode].label}`);
    });
    uiRefs.color.addEventListener('change', () => {
      settings.myColor = Number(uiRefs.color.value) || 0;
      markSettingsChanged('已切换执子设置，等待重新识别…');
    });
    uiRefs.think.addEventListener('change', () => {
      settings.thinkMs = Number(uiRefs.think.value) || defaultSettings.thinkMs;
      markSettingsChanged('已更新单步思考时间');
    });
    uiRefs.delay.addEventListener('change', () => {
      settings.delayMs = Number(uiRefs.delay.value);
      if (!Number.isFinite(settings.delayMs)) settings.delayMs = defaultSettings.delayMs;
      saveSettings();
      refreshUI();
    });
    uiRefs.forbid.addEventListener('change', () => {
      settings.renjuForbidden = uiRefs.forbid.checked;
      markSettingsChanged(settings.renjuForbidden ? '已启用黑棋禁手规则' : '已关闭禁手规则');
    });
    uiRefs.hint.addEventListener('change', () => {
      settings.showHint = uiRefs.hint.checked;
      saveSettings();
      if (!settings.showHint) clearHints();
      else if (lastResult && lastResult.top3 && lastResult.top3.length) {
        const state = readBoardState();
        if (state) renderHints(state.svg, state.geom, lastResult.top3);
      }
      refreshUI();
    });
    uiRefs.ponder.addEventListener('change', () => {
      settings.ponder = uiRefs.ponder.checked;
      if (!settings.ponder) lastPonderSig = '';
      saveSettings();
      refreshUI();
    });
    uiRefs.recalc.addEventListener('click', () => {
      if (isThinking) return;
      lastMoveSignature = '';
      lastPonderSig = '';
      tacticText = '正在重新评估…';
      refreshUI();
      runStep(false);
    });
  }

  function clearHints() {
    document.querySelectorAll('[data-wzq-ai-hint="1"]').forEach((el) => el.remove());
  }

  function markSettingsChanged(message) {
    settingsRevision++;
    lastMoveSignature = '';
    lastPonderSig = '';
    lastResult = null;
    clearHints();
    tacticText = '—';
    statusText = message;
    saveSettings();
    refreshUI();
    if (!isThinking && uiReady) runStep(false);
  }

  function normalizeSettings() {
    if (!MODES[settings.mode]) settings.mode = defaultSettings.mode;
    const allowedThink = [500, 800, 1200, 1800, 2500];
    const allowedDelay = [0, 100, 250, 500, 800];
    settings.thinkMs = Number(settings.thinkMs);
    if (!allowedThink.includes(settings.thinkMs)) settings.thinkMs = defaultSettings.thinkMs;
    settings.delayMs = Number(settings.delayMs);
    if (!allowedDelay.includes(settings.delayMs)) settings.delayMs = defaultSettings.delayMs;
    settings.myColor = [0, 1, 2].includes(Number(settings.myColor)) ? Number(settings.myColor) : 0;
    settings.autoPlay = Boolean(settings.autoPlay);
    settings.showHint = settings.showHint !== false;
    settings.ponder = settings.ponder !== false;
    settings.renjuForbidden = Boolean(settings.renjuForbidden);
    settings.minimized = Boolean(settings.minimized);
  }

  function refreshUI() {
    if (!uiReady || !uiRefs.panel) return;
    uiRefs.panel.classList.toggle('wzq-collapsed', Boolean(settings.minimized));
    uiRefs.minimize.textContent = settings.minimized ? '展开' : '收起';
    uiRefs.minimize.setAttribute('aria-expanded', settings.minimized ? 'false' : 'true');
    uiRefs.status.textContent = statusText;
    const tone = /异常|不可用|未检测/.test(statusText)
      ? 'error'
      : /准备好|已落子|已发送落子|建议落子|已开启/.test(statusText)
        ? 'success'
        : /深算|计算|准备|轮到我方|重新/.test(statusText)
          ? 'active'
          : 'idle';
    uiRefs.panel.dataset.tone = tone;
    uiRefs.tactic.textContent = tacticText;
    uiRefs.stats.textContent = statsText;
    uiRefs.count.textContent = boardCountText;
    uiRefs.mode.value = settings.mode;
    uiRefs.color.value = String(settings.myColor);
    uiRefs.think.value = String(settings.thinkMs);
    uiRefs.delay.value = String(settings.delayMs);
    uiRefs.auto.checked = Boolean(settings.autoPlay);
    uiRefs.hint.checked = Boolean(settings.showHint);
    uiRefs.ponder.checked = Boolean(settings.ponder);
    uiRefs.forbid.checked = Boolean(settings.renjuForbidden);
    uiRefs.modeDesc.textContent = MODES[settings.mode] ? MODES[settings.mode].desc : '';
    uiRefs.recalc.disabled = isThinking;
    uiRefs.recalc.textContent = isThinking ? '计算中…' : '重新计算';
  }

  function boot() {
    if (!document.body) {
      setTimeout(boot, 100);
      return;
    }
    if (window.__hullqinWzqAiV41Loaded) return;
    window.__hullqinWzqAiV41Loaded = true;
    normalizeSettings();
    createUI();
    initWorker();
    refreshUI();
    runStep(false);
    setInterval(() => {
      if (!document.hidden) runStep(false);
    }, 500);
    document.addEventListener('visibilitychange', () => {
      if (!document.hidden) runStep(false);
    });
    console.info('[五子棋 AI 助手 v4.2] 已加载：默认仅提示，可在右侧面板开启自动下棋。');
  }

  boot();
})();
