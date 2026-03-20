import { useRef, useState, useCallback } from "react"

const BOARD_SIZE = 9
const BOX_SIZE = 3
const STEP_DELAY_MS = 18          // lebih cepat dari sebelumnya (35ms)
const ALL_CANDIDATES_MASK = 0b1111111110  // bit 1–9

// ── lookup tables ────────────────────────────────────────────────────────────
const DIGIT_MASKS = Array.from({ length: 10 }, (_, d) => 1 << d)

const BIT_TO_DIGIT = new Uint8Array(1 << 10)
for (let d = 1; d <= 9; d++) BIT_TO_DIGIT[DIGIT_MASKS[d]] = d

const BIT_COUNT = new Uint8Array(1 << 10)
for (let mask = 0; mask < 1 << 10; mask++) {
  let v = mask, c = 0
  while (v) { v &= v - 1; c++ }
  BIT_COUNT[mask] = c
}

// Untuk setiap cell (0..80), daftar index cell lain yang satu unit dengannya
const PEERS = Array.from({ length: 81 }, (_, i) => {
  const r = Math.floor(i / 9), c = i % 9
  const br = Math.floor(r / 3) * 3, bc = Math.floor(c / 3) * 3
  const set = new Set()
  for (let x = 0; x < 9; x++) {
    set.add(r * 9 + x)           // same row
    set.add(x * 9 + c)           // same col
  }
  for (let dr = 0; dr < 3; dr++)
    for (let dc = 0; dc < 3; dc++)
      set.add((br + dr) * 9 + (bc + dc))   // same box
  set.delete(i)
  return [...set]
})

// ── helpers ──────────────────────────────────────────────────────────────────
const createEmptyBoard  = () => Array.from({ length: BOARD_SIZE }, () => Array(BOARD_SIZE).fill(0))
const createEmptyStatus = () => Array.from({ length: BOARD_SIZE }, () => Array(BOARD_SIZE).fill("idle"))
const sleep = (ms) => new Promise(r => setTimeout(r, ms))

const isPlacementValid = (board, row, col, value) => {
  for (let i = 0; i < BOARD_SIZE; i++) {
    if (i !== col && board[row][i] === value) return false
    if (i !== row && board[i][col] === value) return false
  }
  const sr = Math.floor(row / 3) * 3, sc = Math.floor(col / 3) * 3
  for (let r = sr; r < sr + 3; r++)
    for (let c = sc; c < sc + 3; c++)
      if ((r !== row || c !== col) && board[r][c] === value) return false
  return true
}

const computeConflicts = (board) => {
  const conflicts = Array.from({ length: 9 }, () => Array(9).fill(false))
  const check = (cells) => {
    const seen = new Map()
    for (const [r, c] of cells) {
      const v = board[r][c]
      if (!v) continue
      if (seen.has(v)) { conflicts[r][c] = true; const [pr, pc] = seen.get(v); conflicts[pr][pc] = true }
      else seen.set(v, [r, c])
    }
  }
  for (let i = 0; i < 9; i++) {
    check(Array.from({ length: 9 }, (_, j) => [i, j]))
    check(Array.from({ length: 9 }, (_, j) => [j, i]))
  }
  for (let br = 0; br < 3; br++)
    for (let bc = 0; bc < 3; bc++)
      check([0,1,2].flatMap(dr => [0,1,2].map(dc => [br*3+dr, bc*3+dc])))
  return conflicts
}

// ── Solver State (flat arrays for speed) ────────────────────────────────────
// candidates[i] = bitmask of valid digits for cell i (0 = filled / dead-end)
// rowM/colM/boxM = used-digit bitmasks

const getBox = (r, c) => Math.floor(r / 3) * 3 + Math.floor(c / 3)

const buildSolverState = (board) => {
  const values   = new Uint8Array(81)
  const rowM     = new Uint16Array(9)
  const colM     = new Uint16Array(9)
  const boxM     = new Uint16Array(9)

  for (let r = 0; r < 9; r++) {
    for (let c = 0; c < 9; c++) {
      const v = board[r][c]
      if (!v) continue
      const bit = DIGIT_MASKS[v], box = getBox(r, c)
      if ((rowM[r] | colM[c] | boxM[box]) & bit) return null   // conflict
      rowM[r] |= bit; colM[c] |= bit; boxM[box] |= bit
      values[r * 9 + c] = v
    }
  }
  return { values, rowM, colM, boxM }
}

const getCandidates = (state, i) => {
  const r = Math.floor(i / 9), c = i % 9
  return ALL_CANDIDATES_MASK & ~(state.rowM[r] | state.colM[c] | state.boxM[getBox(r, c)])
}

// ── Constraint Propagation (Naked Singles) ──────────────────────────────────
/**
 * Mengisi semua naked singles secara iteratif.
 * Mengembalikan array sel yang diisi (untuk undo), atau null jika kontradiksi.
 */
const propagateNakedSingles = (state, queue) => {
  const filled = []
  // queue = array of cell indices yang baru diisi / perlu diperiksa peers-nya
  const pending = [...queue]

  while (pending.length) {
    const changed = pending.pop()
    const filledVal = state.values[changed]
    if (!filledVal) continue
    // propagate ke peers
    for (const peer of PEERS[changed]) {
      if (state.values[peer]) continue
      const cands = getCandidates(state, peer)
      if (!cands) return null   // dead-end: tidak ada kandidat
      if (BIT_COUNT[cands] === 1) {
        // naked single — langsung isi
        const digit = BIT_TO_DIGIT[cands]
        const pr = Math.floor(peer / 9), pc = peer % 9
        const bit = DIGIT_MASKS[digit], box = getBox(pr, pc)
        state.values[peer] = digit
        state.rowM[pr] |= bit; state.colM[pc] |= bit; state.boxM[box] |= bit
        filled.push({ idx: peer, digit })
        pending.push(peer)
      }
    }
  }
  return filled
}

const undoPropagation = (state, filled) => {
  for (const { idx, digit } of filled) {
    const r = Math.floor(idx / 9), c = idx % 9
    const bit = DIGIT_MASKS[digit], box = getBox(r, c)
    state.values[idx] = 0
    state.rowM[r] &= ~bit; state.colM[c] &= ~bit; state.boxM[box] &= ~bit
  }
}

// ── Fast Solver (non-visual) ─────────────────────────────────────────────────
const solveFast = (state) => {
  // Cari cell kosong dengan kandidat terkecil (MRV)
  let bestIdx = -1, bestCount = 10, bestMask = 0
  for (let i = 0; i < 81; i++) {
    if (state.values[i]) continue
    const cands = getCandidates(state, i)
    if (!cands) return false          // dead-end
    const cnt = BIT_COUNT[cands]
    if (cnt < bestCount) {
      bestCount = cnt; bestMask = cands; bestIdx = i
      if (cnt === 1) break
    }
  }
  if (bestIdx === -1) return true     // semua terisi → solved

  const r = Math.floor(bestIdx / 9), c = bestIdx % 9
  const box = getBox(r, c)

  let mask = bestMask
  while (mask) {
    const bit = mask & -mask
    const digit = BIT_TO_DIGIT[bit]

    // place
    state.values[bestIdx] = digit
    state.rowM[r] |= bit; state.colM[c] |= bit; state.boxM[box] |= bit

    // propagate naked singles
    const propagated = propagateNakedSingles(state, [bestIdx])
    if (propagated !== null && solveFast(state)) return true
    if (propagated !== null) undoPropagation(state, propagated)

    // remove
    state.values[bestIdx] = 0
    state.rowM[r] &= ~bit; state.colM[c] &= ~bit; state.boxM[box] &= ~bit

    mask -= bit
  }
  return false
}

// ── Visual Solver ────────────────────────────────────────────────────────────
const solveVisual = async (state, setBoard, setStatus, cancelRef) => {
  // Batch update helper: update papan & status sekaligus dalam 1 setState
  const flushUpdates = (boardFlat, statusMap) => {
    setBoard(prev => {
      const next = prev.map(r => r.slice())
      for (const [idx, val] of boardFlat) {
        next[Math.floor(idx / 9)][idx % 9] = val
      }
      return next
    })
    setStatus(prev => {
      const next = prev.map(r => r.slice())
      for (const [idx, cls] of statusMap) {
        next[Math.floor(idx / 9)][idx % 9] = cls
      }
      return next
    })
  }

  const recurse = async (depth) => {
    if (cancelRef.current) return false

    // MRV
    let bestIdx = -1, bestCount = 10, bestMask = 0
    for (let i = 0; i < 81; i++) {
      if (state.values[i]) continue
      const cands = getCandidates(state, i)
      if (!cands) return false
      const cnt = BIT_COUNT[cands]
      if (cnt < bestCount) {
        bestCount = cnt; bestMask = cands; bestIdx = i
        if (cnt === 1) break
      }
    }
    if (bestIdx === -1) return true

    const r = Math.floor(bestIdx / 9), c = bestIdx % 9
    const box = getBox(r, c)

    // Highlight cell aktif
    flushUpdates([], [[bestIdx, "active"]])
    await sleep(STEP_DELAY_MS)

    let mask = bestMask
    while (mask) {
      if (cancelRef.current) return false

      const bit = mask & -mask
      const digit = BIT_TO_DIGIT[bit]

      // place + propagate
      state.values[bestIdx] = digit
      state.rowM[r] |= bit; state.colM[c] |= bit; state.boxM[box] |= bit

      const propagated = propagateNakedSingles(state, [bestIdx]) ?? []

      // Batch visual: semua sel yang baru diisi
      const boardUpdates = [[bestIdx, digit], ...propagated.map(p => [p.idx, p.digit])]
      const statusUpdates = [[bestIdx, "trying"], ...propagated.map(p => [p.idx, "trying"])]
      flushUpdates(boardUpdates, statusUpdates)
      await sleep(STEP_DELAY_MS)

      const solved = await recurse(depth + 1)
      if (solved) {
        flushUpdates([], [[bestIdx, "solved"]])
        return true
      }

      // undo propagation
      undoPropagation(state, propagated)
      state.values[bestIdx] = 0
      state.rowM[r] &= ~bit; state.colM[c] &= ~bit; state.boxM[box] &= ~bit

      const undoBoard  = [[bestIdx, 0], ...propagated.map(p => [p.idx, 0])]
      const undoStatus = [[bestIdx, "backtrack"], ...propagated.map(p => [p.idx, "idle"])]
      flushUpdates(undoBoard, undoStatus)
      await sleep(STEP_DELAY_MS)

      mask -= bit
    }

    flushUpdates([], [[bestIdx, "idle"]])
    return false
  }

  return recurse(0)
}

// ── Component ────────────────────────────────────────────────────────────────
export default function MainContent() {
  const [board,      setBoard]      = useState(createEmptyBoard)
  const [status,     setStatus]     = useState(createEmptyStatus)
  const [fixedCells, setFixedCells] = useState(createEmptyStatus)
  const [message,    setMessage]    = useState("")
  const [isSolving,  setIsSolving]  = useState(false)

  const boardRef  = useRef(board)
  const cancelRef = useRef(false)

  const syncBoard = (next) => { boardRef.current = next; setBoard(next) }

  const updateCellValue = (row, col, value) => {
    setBoard(prev => {
      const next = prev.map(r => r.slice())
      next[row][col] = value
      boardRef.current = next
      return next
    })
  }

  const updateCellStatus = (row, col, cls) => {
    setStatus(prev => {
      const next = prev.map(r => r.slice())
      next[row][col] = cls
      return next
    })
  }

  const updateFixedCell = (row, col, cls) => {
    setFixedCells(prev => {
      const next = prev.map(r => r.slice())
      next[row][col] = cls
      return next
    })
  }

  const flashError = async (row, col) => {
    updateCellStatus(row, col, "error")
    await sleep(220)
    updateCellStatus(row, col, "idle")
  }

  const handleChange = async (row, col, raw) => {
    if (isSolving) return
    setMessage("")
    if (fixedCells[row][col] === "fixed") updateFixedCell(row, col, "idle")

    const value = raw.trim()
    if (value === "") { updateCellValue(row, col, 0); updateCellStatus(row, col, "idle"); return }
    if (!/^[1-9]$/.test(value)) {
      setMessage("Input hanya boleh angka 1-9 atau kosong.")
      await flashError(row, col); return
    }
    const num = Number(value)
    if (!isPlacementValid(boardRef.current, row, col, num)) {
      setMessage("Angka bertabrakan di baris, kolom, atau kotak 3x3.")
      await flashError(row, col); return
    }
    updateCellValue(row, col, num)
    updateCellStatus(row, col, "idle")
  }

  const resetBoard = () => {
    cancelRef.current = true
    setIsSolving(false); setMessage("")
    syncBoard(createEmptyBoard())
    setStatus(createEmptyStatus())
    setFixedCells(createEmptyStatus())
  }

  const stopSolving = () => {
    cancelRef.current = true
    setIsSolving(false)
    setMessage("Proses dihentikan.")
  }

  const markSolvedCells = useCallback((solvedValues, fixed) => {
    setStatus(createEmptyStatus().map((row, r) =>
      row.map((_, c) => {
        const idx = r * 9 + c
        return fixed[r][c] !== "fixed" && solvedValues[idx] !== 0 ? "solved" : "idle"
      })
    ))
  }, [])

  const handleSolve = async (useVisualization) => {
    if (isSolving) return
    setMessage("")

    const conflicts = computeConflicts(boardRef.current)
    if (conflicts.some(row => row.some(Boolean))) {
      setMessage("Input awal tidak valid. Perbaiki konflik terlebih dahulu.")
      setStatus(() => {
        const next = createEmptyStatus()
        for (let r = 0; r < 9; r++) for (let c = 0; c < 9; c++) if (conflicts[r][c]) next[r][c] = "error"
        return next
      })
      return
    }

    const solverState = buildSolverState(boardRef.current)
    if (!solverState) { setMessage("Input awal tidak valid."); return }

    cancelRef.current = false
    setIsSolving(true)

    const fixed = boardRef.current.map(row => row.map(cell => cell !== 0 ? "fixed" : "idle"))
    setFixedCells(fixed)
    setStatus(createEmptyStatus())

    let solved
    if (useVisualization) {
      solved = await solveVisual(solverState, setBoard, setStatus, cancelRef)
    } else {
      solved = solveFast(solverState)
    }

    if (cancelRef.current) return

    // Sync final board from flat array
    const finalBoard = Array.from({ length: 9 }, (_, r) =>
      Array.from({ length: 9 }, (_, c) => solverState.values[r * 9 + c])
    )
    syncBoard(finalBoard)
    markSolvedCells(solverState.values, fixed)
    setIsSolving(false)
    setMessage(solved ? "Solusi ditemukan." : "Tidak ada solusi untuk kombinasi ini.")
  }

  return (
    <div className="main-content-container">
      <h1>Masukan Kombinasi Disini</h1>
      <p className="subtitle">
        Mode visual tersedia untuk melihat langkah penyelesaian.
      </p>

      <div className="sudoku-grid">
        {board.map((row, rowIndex) =>
          row.map((cell, colIndex) => {
            const statusClass = status[rowIndex][colIndex]
            const fixedClass  = fixedCells[rowIndex][colIndex] === "fixed" ? "cell-fixed" : ""
            const borders = [
              rowIndex === 2 || rowIndex === 5 ? "bottom-border" : "",
              colIndex === 2 || colIndex === 5 ? "right-border"  : "",
            ].filter(Boolean).join(" ")

            return (
              <input
                key={`${rowIndex}-${colIndex}`}
                value={cell === 0 ? "" : cell}
                onChange={e => handleChange(rowIndex, colIndex, e.target.value)}
                className={`input-number ${borders} ${statusClass} ${fixedClass}`}
                disabled={isSolving}
                inputMode="numeric"
                aria-label={`Baris ${rowIndex + 1} Kolom ${colIndex + 1}`}
              />
            )
          })
        )}
      </div>

      <div className="controls">
        <button className="btn"       onClick={() => handleSolve(false)} disabled={isSolving}>Cari Solusi Cepat</button>
        <button className="btn"       onClick={() => handleSolve(true)}  disabled={isSolving}>Visualisasi</button>
        <button className="btn ghost" onClick={stopSolving}              disabled={!isSolving}>Hentikan</button>
        <button className="btn ghost" onClick={resetBoard}>Kosongkan</button>
      </div>

      {message && <div className="message">{message}</div>}
    </div>
  )
}