"use strict";

const boardEl = document.querySelector("#board");
const movesEl = document.querySelector("#moves");
const emptyMovesEl = document.querySelector("#empty-moves");
const turnText = document.querySelector("#turn-text");
const moveCount = document.querySelector("#move-count");
const evaluationEl = document.querySelector("#evaluation");
const meterFill = document.querySelector("#meter-fill");
const overlay = document.querySelector("#game-overlay");
const resultKicker = document.querySelector("#result-kicker");
const resultTitle = document.querySelector("#result-title");
const resultCopy = document.querySelector("#result-copy");
const toast = document.querySelector("#toast");
const difficulty = document.querySelector("#difficulty");
const difficultyValue = document.querySelector("#difficulty-value");

const files = "abcdefgh";
const glyph = {
  w: { k: "♔", q: "♕", r: "♖", b: "♗", n: "♘", p: "♙" },
  b: { k: "♚", q: "♛", r: "♜", b: "♝", n: "♞", p: "♟" },
};
const values = { p: 100, n: 320, b: 330, r: 500, q: 900, k: 20000 };
const labels = { p: "", n: "N", b: "B", r: "R", q: "Q", k: "K" };

let mode = "computer";
let selected = null;
let legalFromSelected = [];
let thinking = false;
let dragOrigin = null;
let game = freshGame();
let undoStack = [];

function piece(type, color) { return { type, color }; }
function emptyBoard() { return Array.from({ length: 8 }, () => Array(8).fill(null)); }

function freshGame() {
  const b = emptyBoard();
  const order = ["r", "n", "b", "q", "k", "b", "n", "r"];
  order.forEach((type, c) => { b[0][c] = piece(type, "b"); b[7][c] = piece(type, "w"); });
  for (let c = 0; c < 8; c++) { b[1][c] = piece("p", "b"); b[6][c] = piece("p", "w"); }
  return { board: b, turn: "w", castling: { wK: true, wQ: true, bK: true, bQ: true }, ep: null, history: [], last: null, outcome: null };
}

function cloneGame(source) {
  return {
    board: source.board.map(row => row.map(p => p ? { ...p } : null)),
    turn: source.turn,
    castling: { ...source.castling },
    ep: source.ep ? { ...source.ep } : null,
    history: source.history.map(m => ({ ...m })),
    last: source.last ? { ...source.last } : null,
    outcome: source.outcome ? { ...source.outcome } : null,
  };
}

function inside(r, c) { return r >= 0 && r < 8 && c >= 0 && c < 8; }
function enemy(color) { return color === "w" ? "b" : "w"; }
function squareName(r, c) { return `${files[c]}${8 - r}`; }
function sameSquare(a, b) { return a && b && a.r === b.r && a.c === b.c; }
function moveKey(m) { return `${m.fr}${m.fc}${m.tr}${m.tc}${m.promotion || ""}`; }

function rayMoves(state, r, c, color, dirs) {
  const moves = [];
  for (const [dr, dc] of dirs) {
    let nr = r + dr, nc = c + dc;
    while (inside(nr, nc)) {
      const target = state.board[nr][nc];
      if (!target) moves.push({ fr: r, fc: c, tr: nr, tc: nc });
      else { if (target.color !== color) moves.push({ fr: r, fc: c, tr: nr, tc: nc }); break; }
      nr += dr; nc += dc;
    }
  }
  return moves;
}

function pseudoMoves(state, r, c, castleChecks = true) {
  const p = state.board[r][c];
  if (!p) return [];
  const moves = [];
  const add = (tr, tc, extra = {}) => moves.push({ fr: r, fc: c, tr, tc, ...extra });
  if (p.type === "p") {
    const dir = p.color === "w" ? -1 : 1;
    const start = p.color === "w" ? 6 : 1;
    const promotionRow = p.color === "w" ? 0 : 7;
    if (inside(r + dir, c) && !state.board[r + dir][c]) {
      add(r + dir, c, r + dir === promotionRow ? { promotion: "q" } : {});
      if (r === start && !state.board[r + 2 * dir][c]) add(r + 2 * dir, c, { doublePawn: true });
    }
    for (const dc of [-1, 1]) {
      const tr = r + dir, tc = c + dc;
      if (!inside(tr, tc)) continue;
      const target = state.board[tr][tc];
      if (target && target.color !== p.color) add(tr, tc, tr === promotionRow ? { promotion: "q" } : {});
      if (state.ep && state.ep.r === tr && state.ep.c === tc) add(tr, tc, { enPassant: true });
    }
  } else if (p.type === "n") {
    for (const [dr, dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]) {
      const tr = r + dr, tc = c + dc;
      if (inside(tr, tc) && (!state.board[tr][tc] || state.board[tr][tc].color !== p.color)) add(tr, tc);
    }
  } else if (p.type === "b") return rayMoves(state, r, c, p.color, [[-1,-1],[-1,1],[1,-1],[1,1]]);
  else if (p.type === "r") return rayMoves(state, r, c, p.color, [[-1,0],[1,0],[0,-1],[0,1]]);
  else if (p.type === "q") return rayMoves(state, r, c, p.color, [[-1,-1],[-1,1],[1,-1],[1,1],[-1,0],[1,0],[0,-1],[0,1]]);
  else if (p.type === "k") {
    for (const dr of [-1, 0, 1]) for (const dc of [-1, 0, 1]) {
      if (!dr && !dc) continue;
      const tr = r + dr, tc = c + dc;
      if (inside(tr, tc) && (!state.board[tr][tc] || state.board[tr][tc].color !== p.color)) add(tr, tc);
    }
    if (castleChecks && !isInCheck(state, p.color)) {
      const row = p.color === "w" ? 7 : 0;
      const foe = enemy(p.color);
      const kingSide = p.color === "w" ? state.castling.wK : state.castling.bK;
      const queenSide = p.color === "w" ? state.castling.wQ : state.castling.bQ;
      if (r === row && c === 4 && kingSide && !state.board[row][5] && !state.board[row][6] && state.board[row][7]?.type === "r" &&
        !isSquareAttacked(state, row, 5, foe) && !isSquareAttacked(state, row, 6, foe)) add(row, 6, { castle: "K" });
      if (r === row && c === 4 && queenSide && !state.board[row][1] && !state.board[row][2] && !state.board[row][3] && state.board[row][0]?.type === "r" &&
        !isSquareAttacked(state, row, 3, foe) && !isSquareAttacked(state, row, 2, foe)) add(row, 2, { castle: "Q" });
    }
  }
  return moves;
}

function isSquareAttacked(state, targetR, targetC, byColor) {
  const board = state.board;
  const pawnDir = byColor === "w" ? -1 : 1;
  for (const dc of [-1, 1]) {
    const pr = targetR - pawnDir, pc = targetC - dc;
    if (inside(pr, pc) && board[pr][pc]?.color === byColor && board[pr][pc].type === "p") return true;
  }
  for (const [dr, dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]) {
    const r = targetR + dr, c = targetC + dc;
    if (inside(r,c) && board[r][c]?.color === byColor && board[r][c].type === "n") return true;
  }
  for (const [dr, dc, kinds] of [[-1,0,"rq"],[1,0,"rq"],[0,-1,"rq"],[0,1,"rq"],[-1,-1,"bq"],[-1,1,"bq"],[1,-1,"bq"],[1,1,"bq"]]) {
    let r = targetR + dr, c = targetC + dc;
    while (inside(r,c)) {
      const q = board[r][c];
      if (q) { if (q.color === byColor && kinds.includes(q.type)) return true; break; }
      r += dr; c += dc;
    }
  }
  for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
    if (!dr && !dc) continue;
    const r = targetR + dr, c = targetC + dc;
    if (inside(r,c) && board[r][c]?.color === byColor && board[r][c].type === "k") return true;
  }
  return false;
}

function isInCheck(state, color) {
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    if (state.board[r][c]?.type === "k" && state.board[r][c].color === color) return isSquareAttacked(state, r, c, enemy(color));
  }
  return true;
}

function applyMove(state, move) {
  const b = state.board;
  const moving = b[move.fr][move.fc];
  const captured = b[move.tr][move.tc];
  b[move.tr][move.tc] = moving;
  b[move.fr][move.fc] = null;
  if (move.enPassant) b[move.tr + (moving.color === "w" ? 1 : -1)][move.tc] = null;
  if (move.castle === "K") { b[move.tr][5] = b[move.tr][7]; b[move.tr][7] = null; }
  if (move.castle === "Q") { b[move.tr][3] = b[move.tr][0]; b[move.tr][0] = null; }
  if (move.promotion) b[move.tr][move.tc] = piece(move.promotion, moving.color);
  if (moving.type === "k") {
    if (moving.color === "w") { state.castling.wK = false; state.castling.wQ = false; }
    else { state.castling.bK = false; state.castling.bQ = false; }
  }
  if (moving.type === "r") {
    if (move.fr === 7 && move.fc === 0) state.castling.wQ = false;
    if (move.fr === 7 && move.fc === 7) state.castling.wK = false;
    if (move.fr === 0 && move.fc === 0) state.castling.bQ = false;
    if (move.fr === 0 && move.fc === 7) state.castling.bK = false;
  }
  if (captured?.type === "r") {
    if (move.tr === 7 && move.tc === 0) state.castling.wQ = false;
    if (move.tr === 7 && move.tc === 7) state.castling.wK = false;
    if (move.tr === 0 && move.tc === 0) state.castling.bQ = false;
    if (move.tr === 0 && move.tc === 7) state.castling.bK = false;
  }
  state.ep = move.doublePawn ? { r: (move.fr + move.tr) / 2, c: move.fc } : null;
  state.last = { fr: move.fr, fc: move.fc, tr: move.tr, tc: move.tc };
  state.turn = enemy(state.turn);
}

function legalMoves(state, color = state.turn) {
  const moves = [];
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    if (state.board[r][c]?.color !== color) continue;
    for (const move of pseudoMoves(state, r, c)) {
      const test = cloneGame(state);
      applyMove(test, move);
      if (!isInCheck(test, color)) moves.push(move);
    }
  }
  return moves;
}

function moveNotation(before, move) {
  const mover = before.board[move.fr][move.fc];
  if (move.castle === "K") return "O-O";
  if (move.castle === "Q") return "O-O-O";
  const capture = !!before.board[move.tr][move.tc] || move.enPassant;
  const base = mover.type === "p" ? (capture ? files[move.fc] : "") : labels[mover.type];
  return `${base}${capture ? "×" : ""}${squareName(move.tr, move.tc)}${move.promotion ? "=Q" : ""}`;
}

function makeMove(move, computer = false) {
  if (game.outcome) return;
  const before = cloneGame(game);
  const notation = moveNotation(before, move);
  undoStack.push(before);
  applyMove(game, move);
  const opponentInCheck = isInCheck(game, game.turn);
  const replies = legalMoves(game);
  let finalNotation = notation;
  if (replies.length === 0) {
    game.outcome = opponentInCheck ? { type: "checkmate", winner: enemy(game.turn) } : { type: "stalemate" };
    finalNotation += opponentInCheck ? "#" : "=";
  } else if (opponentInCheck) finalNotation += "+";
  game.history.push({ notation: finalNotation, color: before.turn });
  selected = null; legalFromSelected = [];
  render();
  if (game.outcome) showOutcome();
  else if (mode === "computer" && game.turn === "b" && !computer) queueComputerMove();
}

function evaluate(state) {
  let score = 0;
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    const p = state.board[r][c]; if (!p) continue;
    let positional = 0;
    if (p.type === "p") positional = (p.color === "w" ? 6 - r : r - 1) * 8 + (3.5 - Math.abs(c - 3.5)) * 2;
    if (p.type === "n" || p.type === "b") positional = (3.5 - Math.abs(r - 3.5)) * 5 + (3.5 - Math.abs(c - 3.5)) * 5;
    score += (values[p.type] + positional) * (p.color === "w" ? 1 : -1);
  }
  return score;
}

function minimax(state, depth, alpha, beta) {
  const moves = legalMoves(state);
  if (!moves.length) return isInCheck(state, state.turn) ? (state.turn === "w" ? -999999 - depth : 999999 + depth) : 0;
  if (depth === 0) return evaluate(state);
  if (state.turn === "w") {
    let best = -Infinity;
    for (const move of moves) { const next = cloneGame(state); applyMove(next, move); best = Math.max(best, minimax(next, depth - 1, alpha, beta)); alpha = Math.max(alpha, best); if (beta <= alpha) break; }
    return best;
  }
  let best = Infinity;
  for (const move of moves) { const next = cloneGame(state); applyMove(next, move); best = Math.min(best, minimax(next, depth - 1, alpha, beta)); beta = Math.min(beta, best); if (beta <= alpha) break; }
  return best;
}

function bestComputerMove() {
  const moves = legalMoves(game);
  const depth = Number(difficulty.value);
  let best = Infinity, choices = [];
  for (const move of moves) {
    const next = cloneGame(game); applyMove(next, move);
    const score = minimax(next, depth - 1, -Infinity, Infinity);
    if (score < best - 4) { best = score; choices = [move]; }
    else if (Math.abs(score - best) <= 4) choices.push(move);
  }
  return choices[Math.floor(Math.random() * choices.length)];
}

function queueComputerMove() {
  thinking = true; render();
  window.setTimeout(() => { const move = bestComputerMove(); thinking = false; if (move && !game.outcome) makeMove(move, true); }, 420);
}

function onSquare(r, c) {
  if (thinking || game.outcome) return;
  if (mode === "computer" && game.turn === "b") { flash("ORACLE PLAYS BLACK — PLEASE WAIT"); return; }
  const target = game.board[r][c];
  const matchingMove = legalFromSelected.find(m => m.tr === r && m.tc === c);
  if (matchingMove) { makeMove(matchingMove); return; }
  if (target?.color === game.turn) {
    selected = { r, c };
    legalFromSelected = legalMoves(game).filter(m => m.fr === r && m.fc === c);
  } else {
    selected = null; legalFromSelected = [];
    flash("SELECT ONE OF YOUR PIECES FIRST");
  }
  render();
}

function beginDrag(event, r, c) {
  const p = game.board[r][c];
  if (thinking || game.outcome || !p || p.color !== game.turn || (mode === "computer" && game.turn === "b")) { event.preventDefault(); return; }
  dragOrigin = { r, c };
  selected = { r, c };
  legalFromSelected = legalMoves(game).filter(m => m.fr === r && m.fc === c);
  event.dataTransfer.effectAllowed = "move";
  event.dataTransfer.setData("text/plain", `${r},${c}`);
  render();
}

function finishDrag(event, r, c) {
  event.preventDefault();
  const matchingMove = dragOrigin && legalFromSelected.find(m => m.tr === r && m.tc === c);
  dragOrigin = null;
  if (matchingMove) makeMove(matchingMove);
  else { selected = null; legalFromSelected = []; render(); }
}

function render() {
  boardEl.innerHTML = "";
  const checked = isInCheck(game, game.turn);
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    const p = game.board[r][c];
    const button = document.createElement("button");
    button.className = `square ${(r + c) % 2 ? "dark" : "light"}`;
    button.setAttribute("role", "gridcell");
    button.setAttribute("aria-label", `${squareName(r,c)}${p ? `, ${p.color === "w" ? "white" : "black"} ${p.type}` : ", empty"}`);
    button.draggable = Boolean(p && p.color === game.turn && !thinking && !game.outcome && !(mode === "computer" && game.turn === "b"));
    if (selected?.r === r && selected?.c === c) button.classList.add("selected");
    if (game.last && ((game.last.fr === r && game.last.fc === c) || (game.last.tr === r && game.last.tc === c))) button.classList.add("last");
    const legal = legalFromSelected.find(m => m.tr === r && m.tc === c);
    if (legal) { button.classList.add("legal"); if (p || legal.enPassant) button.classList.add("capture"); }
    if (p?.type === "k" && p.color === game.turn && checked) button.classList.add("in-check");
    if (p) { const span = document.createElement("span"); span.className = `piece ${p.color === "w" ? "white" : "black"}`; span.textContent = glyph[p.color][p.type]; button.append(span); }
    button.addEventListener("click", () => onSquare(r, c));
    button.addEventListener("dragstart", event => beginDrag(event, r, c));
    button.addEventListener("dragover", event => event.preventDefault());
    button.addEventListener("drop", event => finishDrag(event, r, c));
    button.addEventListener("dragend", () => { dragOrigin = null; });
    boardEl.append(button);
  }
  const isWhite = game.turn === "w";
  const name = mode === "computer" && !isWhite ? "ORACLE" : (isWhite ? "WHITE" : "BLACK");
  turnText.textContent = thinking ? "ORACLE IS THINKING" : game.outcome ? "MATCH COMPLETE" : `${name} TO MOVE${checked ? " — CHECK" : ""}`;
  moveCount.textContent = `MOVE ${Math.floor(game.history.length / 2) + 1}`;
  document.querySelector("#white-card").classList.toggle("active", game.turn === "w" && !game.outcome);
  document.querySelector("#black-card").classList.toggle("active", game.turn === "b" && !game.outcome);
  document.querySelector("#black-name").textContent = mode === "computer" ? "THE ORACLE" : "PLAYER TWO";
  renderHistory(); renderEvaluation();
}

function renderHistory() {
  movesEl.innerHTML = "";
  emptyMovesEl.hidden = game.history.length > 0;
  for (let i = 0; i < game.history.length; i += 2) {
    const li = document.createElement("li");
    li.textContent = `${game.history[i].notation}${game.history[i + 1] ? `   ${game.history[i + 1].notation}` : ""}`;
    movesEl.append(li);
  }
  movesEl.scrollTop = movesEl.scrollHeight;
}

function renderEvaluation() {
  const score = Math.max(-999, Math.min(999, evaluate(game) / 100));
  evaluationEl.textContent = `${score >= 0 ? "+" : ""}${score.toFixed(1)}`;
  meterFill.style.width = `${Math.max(3, Math.min(97, 50 + score * 5))}%`;
}

function showOutcome() {
  overlay.hidden = false;
  if (game.outcome.type === "stalemate") {
    resultKicker.textContent = "NO LEGAL SIGNAL"; resultTitle.textContent = "STALEMATE"; resultCopy.textContent = "A perfect lock. No king can move.";
  } else {
    const youWon = mode === "computer" ? game.outcome.winner === "w" : false;
    resultKicker.textContent = youWon ? "THE ORACLE IS SILENT" : "KING TERMINATED";
    resultTitle.textContent = "CHECKMATE";
    resultCopy.textContent = mode === "local" ? `${game.outcome.winner === "w" ? "WHITE" : "BLACK"} controls the board.` : youWon ? "You broke the machine." : "The Oracle closes the game.";
  }
}

function resetGame() { game = freshGame(); undoStack = []; selected = null; legalFromSelected = []; thinking = false; overlay.hidden = true; render(); }
function undoMove() {
  if (thinking || !undoStack.length) return;
  const amount = mode === "computer" && game.history.length > 1 ? 2 : 1;
  for (let i = 0; i < amount && undoStack.length; i++) game = undoStack.pop();
  selected = null; legalFromSelected = []; overlay.hidden = true; render();
}
function flash(message) { toast.textContent = message; toast.classList.add("show"); window.setTimeout(() => toast.classList.remove("show"), 1700); }

document.querySelectorAll(".mode").forEach(button => button.addEventListener("click", () => {
  mode = button.dataset.mode;
  document.querySelectorAll(".mode").forEach(b => b.classList.toggle("active", b === button));
  document.querySelector("#difficulty-wrap").style.display = mode === "computer" ? "block" : "none";
  resetGame(); flash(mode === "computer" ? "ORACLE LINKED" : "LOCAL DUEL READY");
}));
difficulty.addEventListener("input", () => { difficultyValue.textContent = `0${difficulty.value}`; });
document.querySelector("#new-game").addEventListener("click", resetGame);
document.querySelector("#overlay-reset").addEventListener("click", resetGame);
document.querySelector("#undo").addEventListener("click", undoMove);
document.querySelector("#copy-pgn").addEventListener("click", async () => {
  const text = game.history.map((m, i) => `${i % 2 === 0 ? `${Math.floor(i / 2) + 1}. ` : ""}${m.notation}`).join(" ");
  try { await navigator.clipboard.writeText(text || "No moves yet."); flash("MOVES COPIED"); } catch { flash("COPY UNAVAILABLE"); }
});

function makeStarfield() {
  const canvas = document.querySelector("#starfield"), ctx = canvas.getContext("2d");
  let stars = [];
  function resize() { canvas.width = innerWidth * devicePixelRatio; canvas.height = innerHeight * devicePixelRatio; ctx.setTransform(devicePixelRatio,0,0,devicePixelRatio,0,0); stars = Array.from({ length: Math.min(140, Math.floor(innerWidth / 9)) }, () => ({ x:Math.random()*innerWidth, y:Math.random()*innerHeight, r:Math.random()*1.3+.2, a:Math.random()*.6+.15, s:Math.random()*.004+.001 })); }
  function draw(t) { ctx.clearRect(0,0,innerWidth,innerHeight); stars.forEach(s => { ctx.globalAlpha = s.a + Math.sin(t*s.s + s.x)*.18; ctx.fillStyle = "#aeeeff"; ctx.beginPath(); ctx.arc(s.x,s.y,s.r,0,Math.PI*2); ctx.fill(); }); requestAnimationFrame(draw); }
  addEventListener("resize", resize); resize(); requestAnimationFrame(draw);
}
makeStarfield();
render();
window.setTimeout(() => flash("YOUR MOVE — SELECT OR DRAG A WHITE PIECE"), 350);

