module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingDecode
import Mathlib.Tactic.Linarith

/-!
# `π`-Cursor Validation Primitives (`measurePiLen`, `checkBlockConst`, `advancePiByIdx`)

This module defines and verifies the `K`-valued tape primitives used by `validatePi` on top of the
`PostPhase0` work-tape layout:

* `stepPiMark`: advances `.piMark` one cell right inside `π`, restoring `rSave` and optionally
  checking equality against `rOp` (for arity-0 literal block constancy).
* `loadOpAtPiMark`: copies `rSave` into `rOp` via the `.piMark` cell without mutating the tape.
* `measurePiLen`: measures `P = pi.length` into `[hdrEnd + 1 .. hdrEnd + P + 2]` as
  `.idxSep, uOne^P, .idxEnd` while leaving `π` untouched.
* `initPiMark`: places `.piMark` at `pi[0]` (loading `rSave := pi[0]`) when `P > 0`.
* `checkBlockConst`: checks that `m` consecutive cells starting at `.piMark` equal `pi[pos]` and
  advances `.piMark` by `m` cells (or removes `.piMark` onto `.wSep` at the end of `π`).
* `advancePiByIdx`: advances `.piMark` by `c` cells (`c ≥ 1`, `pos + c ≤ P`) using a unary tally
  `idxStart, uOne^c, qEnd` without mutating the tally or `π`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section PiVal

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Advance `.piMark` one cell right inside `π`, restoring `rSave` at the current cell.
If the next cell is a `K` value: optionally compare against `rOp` (when `checkEq = true`, writing
`.flagErr` on mismatch), load it into `rSave`, and write `.piMark`. If the next cell is not a `K`
value (`.wSep`), leave `.wSep` untouched when `checkEq = false` or write `.flagErr` when
`checkEq = true`. -/
def stepPiMark (checkEq : Bool) : MCProg K bo :=
  (mcRestore .rSave .left).seq <|
  mcIteCell isK
    (if checkEq then
      mcIteK .eq bo.allowsOp_eq .rOp
        ((mcLoadReg .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay))
        (mcWriteSym (.sym .flagErr) .stay)
     else
      (mcLoadReg .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay))
    (if checkEq then mcWriteSym (.sym .flagErr) .stay else FlowProg.nop)

/-- Copy `rSave` into `rOp` via the `.piMark` cell (restores `rSave`, loads `rOp`, rewrites
`.piMark`), leaving the tape unchanged. -/
def loadOpAtPiMark : MCProg K bo :=
  (mcRestore .rSave .stay).seq <|
  (mcLoadReg .rOp .stay).seq <|
  mcWriteSym (.sym .piMark) .stay

theorem runs_loadOpAtPiMark (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (p : ℤ)
    (hp : T p = .inl (.sym .piMark)) :
    (loadOpAtPiMark (K := K) (bo := bo)).Runs regs T p
      (Function.update regs .rOp (regs .rSave)) T p p p 4 := by
  set T1 := Function.update T p (.inr (regs .rSave))
  have hT2 : Function.update T1 p (.inl (.sym .piMark)) = T := by
    funext i; by_cases hi : i = p
    · subst hi; simp [T1, hp]
    · simp [T1, hi]
  have h1 := FlowProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := MCAlpha)
    (blank := MCAlpha.blank) .rZero .rSave .stay regs T p
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h1
  have h2 := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    .rOp .stay regs T1 p (Function.update_self p _ T)
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h2
  have h3 := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (.sym .piMark) .stay (Function.update regs .rOp (regs .rSave)) T1 p
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hT2] at h3
  exact h1.seq (h2.seq h3)

private theorem runs_restoreSave_left (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (p : ℤ) :
    (mcRestore (K := K) (bo := bo) .rSave .left).Runs regs T p
      regs (Function.update T p (.inr (regs .rSave))) (p + 1) p (p + 1) 2 := by
  have h1 := FlowProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := MCAlpha)
    (blank := MCAlpha.blank) .rZero .rSave .left regs T p
  simp only [KTMShift.delta_left] at h1
  exact h1.mono_band (by simp) (by simp)

private theorem runs_loadSave_markPi (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (q : ℤ) (v : K)
    (hq : T q = .inr v) :
    ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay)).Runs
      regs T q (Function.update regs .rSave v) (Function.update T q (.inl (.sym .piMark)))
      q q q 2 := by
  have h2 := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    .rSave .stay regs T q hq
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h2
  have h3 := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (.sym .piMark) .stay (Function.update regs .rSave v) T q
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h3
  exact h2.seq h3

theorem runs_stepPiMark_false_K (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (p : ℤ) (v : K)
    (hnext : T (p + 1) = .inr v) :
    let T' := Function.update (Function.update T p (.inr (regs .rSave))) (p + 1)
      (.inl (.sym .piMark))
    (stepPiMark (K := K) (bo := bo) false).Runs regs T p
      (Function.update regs .rSave v) T' (p + 1) p (p + 1) 5 := by
  dsimp only
  set T1 := Function.update T p (.inr (regs .rSave))
  have hT1next : T1 (p + 1) = .inr v := by
    dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hnext
  have hI := FlowProg.runs_iteCell_true .rZero isK
    ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay))
    FlowProg.nop (by rw [hT1next]; rfl) (runs_loadSave_markPi regs T1 (p + 1) v hT1next)
  exact (runs_restoreSave_left regs T p).seq (hI.mono_band (by omega) (by omega))

theorem runs_stepPiMark_false_sym (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (p : ℤ) (g : MCAlpha)
    (hnext : T (p + 1) = .inl g) :
    (stepPiMark (K := K) (bo := bo) false).Runs regs T p
      regs (Function.update T p (.inr (regs .rSave))) (p + 1) p (p + 1) 3 := by
  set T1 := Function.update T p (.inr (regs .rSave))
  have hT1next : T1 (p + 1) = .inl g := by
    dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hnext
  have hn := FlowProg.runs_nop (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    regs T1 (p + 1)
  have hI := FlowProg.runs_iteCell_false .rZero isK
    ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay))
    FlowProg.nop (by rw [hT1next]; rfl) hn
  exact (runs_restoreSave_left regs T p).seq (hI.mono_band (by omega) (by omega))

theorem runs_stepPiMark_true_eq (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (p : ℤ) (v : K)
    (hnext : T (p + 1) = .inr v) (heq : v = regs .rOp) :
    let T1 := Function.update T p (.inr (regs .rSave))
    (stepPiMark (K := K) (bo := bo) true).Runs regs T p
      (Function.update regs .rSave v) (Function.update T1 (p + 1) (.inl (.sym .piMark)))
      (p + 1) p (p + 1) 6 := by
  dsimp only
  set T1 := Function.update T p (.inr (regs .rSave))
  have hT1next : T1 (p + 1) = .inr v := by
    dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hnext
  have hIK := FlowProg.runs_iteK_true .eq bo.allowsOp_eq .rOp
    ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay))
    (mcWriteSym (.sym .flagErr) .stay) hT1next (by simp [heq])
    (runs_loadSave_markPi regs T1 (p + 1) v hT1next)
  have hI := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
    (by rw [hT1next]; rfl) hIK
  exact (runs_restoreSave_left regs T p).seq (hI.mono_band (by omega) (by omega))

theorem runs_stepPiMark_true_ne (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (p : ℤ) (v : K)
    (hnext : T (p + 1) = .inr v) (hne : v ≠ regs .rOp) :
    let T1 := Function.update T p (.inr (regs .rSave))
    (stepPiMark (K := K) (bo := bo) true).Runs regs T p
      regs (Function.update T1 (p + 1) (.inl (.sym .flagErr))) (p + 1) p (p + 1) 5 := by
  dsimp only
  set T1 := Function.update T p (.inr (regs .rSave))
  have hT1next : T1 (p + 1) = .inr v := by
    dsimp only [T1]; rw [Function.update_of_ne (by omega)]; exact hnext
  have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (.sym .flagErr) .stay regs T1 (p + 1)
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
  have hIK := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rOp
    ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq (mcWriteSym (.sym .piMark) .stay))
    (mcWriteSym (.sym .flagErr) .stay) hT1next (by simp [hne]) hw
  have hI := FlowProg.runs_iteCell_true .rZero isK _ (mcWriteSym (.sym .flagErr) .stay)
    (by rw [hT1next]; rfl) hIK
  exact (runs_restoreSave_left regs T p).seq (hI.mono_band (by omega) (by omega))

/-- Measure `pi.length` from a `PostPhase0` tape (starting and ending at `wSepPos`), writing
`.idxSep, uOne^P, .idxEnd` at `[hdrEndPos + 1 .. hdrEndPos + P + 2]` while restoring `pi` 100%. -/
def measurePiLen : MCProg K bo :=
  (mcScanR (isSym (.sym .hdrEnd))).seq <|
  (mcMove .left).seq <|
  (mcWriteSym (.sym .idxSep) .left).seq <|
  (mcWriteSym (.sym .idxEnd) .right).seq <|
  (mcScanL (isSym (.sym .piStart))).seq <|
  (mcMove .left).seq <|
  mcIteCell isK
    ((mcLoadReg .rSave .stay).seq <|
     (mcWriteSym (.sym .piMark) .stay).seq <|
     mcWhile (isSym (.sym .piMark))
       ((mcScanR (isSym (.sym .idxEnd))).seq <|
        (mcWriteSym (.tok .uOne false) .left).seq <|
        (mcWriteSym (.sym .idxEnd) .right).seq <|
        (mcScanL (isSym (.sym .piMark))).seq <|
        stepPiMark false))
    FlowProg.nop

/-- Place `.piMark` on `pi[0]` (loading `rSave := pi[0]`) when `pi.length > 0`, starting and ending
at `wSepPos`. When `pi.length = 0`, leaves the tape unchanged. -/
def initPiMark : MCProg K bo :=
  (mcScanL (isSym (.sym .piStart))).seq <|
  (mcMove .left).seq <|
  mcIteCell isK
    ((mcLoadReg .rSave .stay).seq <|
     (mcWriteSym (.sym .piMark) .left).seq <|
     mcScanR (isSym (.sym .wSep)))
    FlowProg.nop

/-- Check that the `m` cells of `π` starting at `.piMark` are all equal to `pi[pos]`, and advance
`.piMark` by `m` cells (or remove `.piMark` onto `.wSep` if `pos + m = pi.length`), using the
unary tally `domStart, uOne^m, vocabStart` at `wSepPos + 1`. Starts at `wSepPos`; ends at `wSepPos`
on success or on `.flagErr` (inside `π`) on mismatch. -/
def checkBlockConst : MCProg K bo :=
  (mcScanL (isSym (.sym .piMark))).seq <|
  loadOpAtPiMark.seq <|
  (mcScanR (isSym (.tok .domStart false))).seq <|
  (mcMove .left).seq <|
  (mcWriteSym (.sym .uMark) .left).seq <|
  (mcWhile (isSym (.tok .uOne false))
    ((mcWriteSym (.sym .uMark) .right).seq <|
     (mcScanL (isSym (.sym .piMark))).seq <|
     (stepPiMark true).seq <|
     mcIteCell (isSym (.sym .flagErr))
       FlowProg.nop
       ((mcScanR (isSym (.tok .domStart false))).seq <|
        (mcMove .left).seq <|
        mcScanR (fun x => !isSym (.sym .uMark) x)))).seq <|
  mcIteCell (isSym (.sym .flagErr))
    FlowProg.nop
    ((mcScanL (isSym (.tok .domStart false))).seq <|
     (mcMove .left).seq <|
     (mcWhile (isSym (.sym .uMark)) (mcWriteSym (.tok .uOne false) .left)).seq <|
     (mcScanL (isSym (.sym .piMark))).seq <|
     (stepPiMark false).seq <|
     mcScanR (isSym (.sym .wSep)))

/-- Advance `.piMark` by `c` cells (`c ≥ 1`, `pos + c ≤ pi.length`) using a unary tally
`idxStart, uOne^c, qEnd` starting at `idxStart`, leaving the tally intact and landing at `qEnd`. -/
@[expose]
def advancePiByIdx : MCProg K bo :=
  (mcMove .left).seq <|
  mcWhile (isSym (.tok .uOne false))
    ((mcWriteSym (.sym .uMark) .right).seq <|
     (mcScanL (isSym (.sym .piMark))).seq <|
     (stepPiMark false).seq <|
     (mcScanR (isSym (.sym .uMark))).seq <|
     mcWriteSym (.tok .uOne false) .left)

omit [Semiring K] bo in
/-- Helper: cells in `[piStartPos .. hdrEndPos]` on a `PostPhase0` tape never hold `.piMark`,
`.idxEnd`, `.idxSep`, `.uMark`, or `.flagErr`. -/
theorem PostPhase0.no_valMarks {T : ℤ → MCAlpha ⊕ K} {toks : List HdrTok} {pi : List K}
    {piStartPos : ℤ} (h : PostPhase0 T toks pi piStartPos) (i : ℤ)
    (h1 : piStartPos ≤ i) (h2 : i ≤ piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1) :
    T i ≠ .inl (.sym .piMark) ∧ T i ≠ .inl (.sym .idxEnd) ∧ T i ≠ .inl (.sym .uMark) ∧
    (i ≠ piStartPos → T i ≠ .inl (.sym .piStart)) ∧
    (i ≠ piStartPos + (pi.length : ℤ) + 1 → T i ≠ .inl (.sym .wSep)) ∧
    (i ≠ piStartPos + (pi.length : ℤ) + 1 + (toks.length : ℤ) + 1 → T i ≠ .inl (.sym .hdrEnd)) := by
  set wSepPos := piStartPos + (pi.length : ℤ) + 1
  set hdrEndPos := wSepPos + (toks.length : ℤ) + 1
  by_cases heq1 : i = piStartPos
  · subst heq1; rw [h.hpiStart]; refine ⟨by simp, by simp, by simp, fun c => absurd rfl c,
      fun _ => by simp, fun _ => by simp⟩
  · by_cases hltW : i < wSepPos
    · set k := (i - (piStartPos + 1)).toNat
      have hk : i = piStartPos + 1 + (k : ℤ) := by omega
      rw [hk, h.hpi k (by omega)]
      refine ⟨by simp, by simp, by simp, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
    · by_cases heqW : i = wSepPos
      · subst heqW; rw [h.hwSep]
        refine ⟨by simp, by simp, by simp, fun _ => by simp,
          fun c => absurd rfl c, fun _ => by simp⟩
      · by_cases hltH : i < hdrEndPos
        · set k := (i - (wSepPos + 1)).toNat
          have hk : i = wSepPos + 1 + (k : ℤ) := by omega
          rw [hk, h.htoks k (by omega)]
          refine ⟨by simp, by simp, by simp, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
        · have heqH : i = hdrEndPos := by omega
          subst heqH; rw [h.hhdrEnd]
          refine ⟨by simp, by simp, by simp, fun _ => by simp, fun _ => by simp,
            fun c => absurd rfl c⟩

theorem runs_measurePiLen (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {toks : List HdrTok} {pi : List K} {piStartPos : ℤ} (hP : PostPhase0 T toks pi piStartPos) :
    let wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
    let hdrEndPos : ℤ := wSepPos + (toks.length : ℤ) + 1
    let TFin := tapePatch T (hdrEndPos + 1)
      (([MCAlpha.sym .idxSep] ++ List.replicate pi.length (MCAlpha.tok .uOne false) ++
        [MCAlpha.sym .idxEnd]).map Sum.inl)
    ∃ (regsFin : MCReg → K) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ (pi.length + 1) * (2 * (pi.length + toks.length + pi.length + 4) + 12) +
          2 * (pi.length + toks.length + 4) + 20 ∧
      (measurePiLen (K := K) (bo := bo)).Runs regs T wSepPos regsFin TFin wSepPos
        piStartPos (hdrEndPos + (pi.length : ℤ) + 2) t := by
  dsimp only
  set wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
  set hdrEndPos : ℤ := wSepPos + (toks.length : ℤ) + 1
  set hi : ℤ := hdrEndPos + (pi.length : ℤ) + 2
  set T1 := Function.update T (hdrEndPos + 1) (.inl (.sym .idxSep))
  set T2 := Function.update T1 (hdrEndPos + 2) (.inl (.sym .idxEnd))
  have hA1 : (mcScanR (K := K) (bo := bo) (isSym (.sym .hdrEnd))).Runs regs T wSepPos regs T
      hdrEndPos piStartPos hi (toks.length + 2) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .hdrEnd)) regs T wSepPos (toks.length + 1)
      (fun k hk => by
        have hne := (hP.no_valMarks (wSepPos + (k : ℤ)) (by omega) (by omega)).2.2.2.2.2 (by omega)
        rcases hc : T (wSepPos + (k : ℤ)) with g | a
        · rw [hc] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
          intro he; exact hne (congrArg Sum.inl he)
        · rfl)
      (by have heq : wSepPos + ((toks.length + 1 : ℕ) : ℤ) = hdrEndPos := by omega
          rw [heq, hP.hhdrEnd]; simp)
    have heq : wSepPos + ((toks.length + 1 : ℕ) : ℤ) = hdrEndPos := by omega
    rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hA2 : (mcMove (K := K) (bo := bo) .left).Runs regs T hdrEndPos regs T (hdrEndPos + 1)
      piStartPos hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T hdrEndPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hA3 : (mcWriteSym (K := K) (bo := bo) (.sym .idxSep) .left).Runs regs T (hdrEndPos + 1)
      regs T1 (hdrEndPos + 2) piStartPos hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .idxSep) .left regs T (hdrEndPos + 1)
    have heq : hdrEndPos + 1 + KTMShift.left.delta = hdrEndPos + 2 := by simp; omega
    rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
  have hA4 : (mcWriteSym (K := K) (bo := bo) (.sym .idxEnd) .right).Runs regs T1 (hdrEndPos + 2)
      regs T2 (hdrEndPos + 1) piStartPos hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .idxEnd) .right regs T1 (hdrEndPos + 2)
    have heq : hdrEndPos + 2 + KTMShift.right.delta = hdrEndPos + 1 := by simp; omega
    rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
  set dL := (hdrEndPos + 1 - piStartPos).toNat
  have hdL : hdrEndPos + 1 - (dL : ℤ) = piStartPos := by omega
  have hA5 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piStart))).Runs regs T2 (hdrEndPos + 1)
      regs T2 piStartPos piStartPos hi (dL + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .piStart)) regs T2 (hdrEndPos + 1) dL
      (fun k hk => by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, sub_zero, T2, T1]
          rw [Function.update_of_ne (by omega), Function.update_self]; simp
        | succ k' =>
          dsimp only [T2, T1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hne := (hP.no_valMarks (hdrEndPos + 1 - ((k' + 1 : ℕ) : ℤ))
            (by omega) (by omega)).2.2.2.1 (by omega)
          rcases hc : T (hdrEndPos + 1 - ((k' + 1 : ℕ) : ℤ)) with g | a
          · rw [hc] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
            intro he; exact hne (congrArg Sum.inl he)
          · rfl)
      (by rw [hdL]; dsimp only [T2, T1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hP.hpiStart]
          simp)
    rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hA6 : (mcMove (K := K) (bo := bo) .left).Runs regs T2 piStartPos regs T2 (piStartPos + 1)
      piStartPos hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T2 piStartPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  cases hpiLen : pi.length with
  | zero =>
    have hwSepEq : piStartPos + 1 = wSepPos := by omega
    have hcell : T2 (piStartPos + 1) = .inl (.sym .wSep) := by
      dsimp only [T2, T1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hwSepEq, hP.hwSep]
    have hnop := FlowProg.runs_nop (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      regs T2 (piStartPos + 1)
    have hIte := FlowProg.runs_iteCell_false .rZero isK
      ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq <|
       (mcWriteSym (.sym .piMark) .stay).seq <|
       mcWhile (isSym (.sym .piMark))
         ((mcScanR (isSym (.sym .idxEnd))).seq <|
          (mcWriteSym (.tok .uOne false) .left).seq <|
          (mcWriteSym (.sym .idxEnd) .right).seq <|
          (mcScanL (isSym (.sym .piMark))).seq <|
          stepPiMark false))
      FlowProg.nop (by rw [hcell]; rfl) hnop
    have hTFin : tapePatch T (hdrEndPos + 1)
        (([MCAlpha.sym .idxSep] ++ List.replicate 0 (MCAlpha.tok .uOne false) ++
          [MCAlpha.sym .idxEnd]).map Sum.inl) = T2 := by
      simp [T2, T1, tapePatch_cons, tapePatch_nil]; congr 1; omega
    rw [hTFin]
    have hfull := hA1.seq (hA2.seq (hA3.seq (hA4.seq (hA5.seq
      (hA6.seq (hIte.mono_band (by omega) (by omega)))))))
    rw [hwSepEq] at hfull
    refine ⟨regs, _, rfl, rfl, ?_, hfull⟩
    have hdL_le : dL ≤ pi.length + toks.length + 4 := by omega
    omega
  | succ P' =>
    have hPpos : 0 < pi.length := by omega
    have hcell0 : T2 (piStartPos + 1) = .inr (pi[0]'hPpos) := by
      dsimp only [T2, T1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simpa using hP.hpi 0 hPpos
    set regs0 := Function.update regs .rSave (pi[0]'hPpos)
    have hL0 : (mcLoadReg (K := K) (bo := bo) .rSave .stay).Runs regs T2 (piStartPos + 1)
        regs0 T2 (piStartPos + 1) piStartPos hi 1 := by
      have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rSave .stay regs T2 (piStartPos + 1) hcell0
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hl
      exact hl.mono_band (by omega) (by omega)
    set TM0 := Function.update T2 (piStartPos + 1) (.inl (.sym .piMark))
    have hW0 : (mcWriteSym (K := K) (bo := bo) (.sym .piMark) .stay).Runs regs0 T2 (piStartPos + 1)
        regs0 TM0 (piStartPos + 1) piStartPos hi 1 := by
      have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (.sym .piMark) .stay regs0 T2 (piStartPos + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
      exact hw.mono_band (by omega) (by omega)
    let mkTape (j : ℕ) : ℤ → MCAlpha ⊕ K :=
      tapePatch T (hdrEndPos + 1)
        (([MCAlpha.sym .idxSep] ++ List.replicate j (MCAlpha.tok .uOne false) ++
          [MCAlpha.sym .idxEnd]).map Sum.inl)
    have hmk_get (j : ℕ) (i : ℤ) (hi' : i ≤ hdrEndPos) : mkTape j i = T i :=
      tapePatch_apply_of_lt _ _ _ (by omega)
    have hmk_end (j : ℕ) : mkTape j (hdrEndPos + 2 + (j : ℤ)) = .inl (.sym .idxEnd) := by
      have hpos : hdrEndPos + 2 + (j : ℤ) = (hdrEndPos + 1) + ((j + 1 : ℕ) : ℤ) := by omega
      rw [hpos]; dsimp only [mkTape]
      rw [tapePatch_apply_of_mem _ _ _ (by simp)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]
      rw [List.getElem_append_right (by simp)]
      simp
    have hmk_u (j k : ℕ) (hk : k < j) :
        mkTape j (hdrEndPos + 2 + (k : ℤ)) = .inl (.tok .uOne false) := by
      have hpos : hdrEndPos + 2 + (k : ℤ) = (hdrEndPos + 1) + ((k + 1 : ℕ) : ℤ) := by omega
      rw [hpos]; dsimp only [mkTape]
      rw [tapePatch_apply_of_mem _ _ _ (by simp; omega)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp
    have hmk_sep (j : ℕ) : mkTape j (hdrEndPos + 1) = .inl (.sym .idxSep) := by
      have hpos : hdrEndPos + 1 = (hdrEndPos + 1) + ((0 : ℕ) : ℤ) := by omega
      rw [hpos]; dsimp only [mkTape]
      rw [tapePatch_apply_of_mem _ _ _ (by simp)]; rfl
    have hmk_step (j : ℕ) :
        Function.update (Function.update (mkTape j) (hdrEndPos + 2 + (j : ℤ))
          (.inl (.tok .uOne false))) (hdrEndPos + 2 + (j : ℤ) + 1) (.inl (.sym .idxEnd)) =
          mkTape (j + 1) := by
      funext i
      by_cases hi1 : i = hdrEndPos + 2 + (j : ℤ) + 1
      · subst hi1; rw [Function.update_self]
        have heq : hdrEndPos + 2 + (j : ℤ) + 1 = hdrEndPos + 2 + ((j + 1 : ℕ) : ℤ) := by omega
        rw [heq, hmk_end (j + 1)]
      · rw [Function.update_of_ne hi1]
        by_cases hi2 : i = hdrEndPos + 2 + (j : ℤ)
        · subst hi2; rw [Function.update_self, hmk_u (j + 1) j (by omega)]
        · rw [Function.update_of_ne hi2]
          by_cases hlt : i < hdrEndPos + 1
          · rw [hmk_get j i (by omega), hmk_get (j + 1) i (by omega)]
          · by_cases heqS : i = hdrEndPos + 1
            · subst heqS; rw [hmk_sep j, hmk_sep (j + 1)]
            · by_cases hltE : i < hdrEndPos + 2 + (j : ℤ)
              · set k := (i - (hdrEndPos + 2)).toNat
                have hk : i = hdrEndPos + 2 + (k : ℤ) := by omega
                rw [hk, hmk_u j k (by omega), hmk_u (j + 1) k (by omega)]
              · dsimp only [mkTape]
                rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                    tapePatch_apply_of_ge _ _ _ (by simp; omega)]
    have hLoop : ∀ (rem : ℕ) (h1 : 1 ≤ rem) (hle : rem ≤ pi.length),
        ∃ (regsF : MCReg → K) (tL : ℕ),
          regsF .rZero = regs .rZero ∧ regsF .rOne = regs .rOne ∧
          tL ≤ rem * (2 * (pi.length + toks.length + pi.length + 4) + 12) + 1 ∧
          (mcWhile (K := K) (bo := bo) (isSym (.sym .piMark))
            ((mcScanR (isSym (.sym .idxEnd))).seq <|
             (mcWriteSym (.tok .uOne false) .left).seq <|
             (mcWriteSym (.sym .idxEnd) .right).seq <|
             (mcScanL (isSym (.sym .piMark))).seq <|
             stepPiMark false)).Runs
            (Function.update regs .rSave (pi[pi.length - rem]'(by omega)))
            (Function.update (mkTape (pi.length - rem))
              (piStartPos + 1 + ((pi.length - rem : ℕ) : ℤ)) (.inl (.sym .piMark)))
            (piStartPos + 1 + ((pi.length - rem : ℕ) : ℤ))
            regsF (mkTape pi.length) wSepPos piStartPos hi tL := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hle
        set j := pi.length - (r + 1)
        have hj_lt : j < pi.length := by omega
        set rcur := Function.update regs .rSave (pi[j]'hj_lt)
        set pM : ℤ := piStartPos + 1 + (j : ℤ)
        set Tcur := Function.update (mkTape j) pM (.inl (.sym .piMark))
        set pE : ℤ := hdrEndPos + 2 + (j : ℤ)
        set dR := (pE - pM).toNat
        have hdR : pM + (dR : ℤ) = pE := by omega
        have hs1 : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxEnd))).Runs rcur Tcur pM rcur Tcur
            pE piStartPos hi (dR + 1) := by
          have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.sym .idxEnd)) rcur Tcur pM dR
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.cast_zero, add_zero, Tcur, Function.update_self]; simp
              | succ k' =>
                dsimp only [Tcur]; rw [Function.update_of_ne (by omega)]
                set i := pM + ((k' + 1 : ℕ) : ℤ)
                by_cases hleH : i ≤ hdrEndPos
                · rw [hmk_get j i hleH]
                  have hne := (hP.no_valMarks i (by omega) hleH).2.1
                  rcases hc : T i with g | a
                  · rw [hc] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
                    intro he; exact hne (congrArg Sum.inl he)
                  · rfl
                · by_cases heqS : i = hdrEndPos + 1
                  · rw [heqS, hmk_sep j]; simp
                  · set u := (i - (hdrEndPos + 2)).toNat
                    have hu : i = hdrEndPos + 2 + (u : ℤ) := by omega
                    rw [hu, hmk_u j u (by omega)]; simp)
            (by rw [hdR]; dsimp only [Tcur]; rw [Function.update_of_ne (by omega), hmk_end j]
                simp)
          rw [hdR] at hsc; exact hsc.mono_band (by omega) (by omega)
        set Ta := Function.update Tcur pE (.inl (.tok .uOne false))
        set Tb := Function.update Ta (pE + 1) (.inl (.sym .idxEnd))
        have hTb_eq : Tb = Function.update (mkTape (j + 1)) pM (.inl (.sym .piMark)) := by
          rw [← hmk_step j]
          funext i
          dsimp only [Tb, Ta, Tcur]
          by_cases h1 : i = pM
          · subst h1
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h1]
            by_cases h2 : i = pE + 1
            · subst h2; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne h2, Function.update_of_ne h2]
              by_cases h3 : i = pE
              · subst h3; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne h3, Function.update_of_ne h3, Function.update_of_ne h1]
        have hs2 : (mcWriteSym (K := K) (bo := bo) (.tok .uOne false) .left).Runs rcur Tcur pE
            rcur Ta (pE + 1) piStartPos hi 1 := by
          have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (.tok .uOne false) .left rcur Tcur pE
          simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
        have hs3 : (mcWriteSym (K := K) (bo := bo) (.sym .idxEnd) .right).Runs rcur Ta (pE + 1)
            rcur Tb pE piStartPos hi 1 := by
          have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (.sym .idxEnd) .right rcur Ta (pE + 1)
          have heq : pE + 1 + KTMShift.right.delta = pE := by simp
          rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
        have hs4 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs rcur Tb pE rcur Tb pM
            piStartPos hi (dR + 1) := by
          have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.sym .piMark)) rcur Tb pE dR
            (fun k hk => by
              rw [hTb_eq, Function.update_of_ne (by omega)]
              set i := pE - (k : ℤ)
              by_cases hleH : i ≤ hdrEndPos
              · rw [hmk_get (j + 1) i hleH]
                have hne := (hP.no_valMarks i (by omega) hleH).1
                rcases hc : T i with g | a
                · rw [hc] at hne; simp only [isSym_inl_decide, decide_eq_false_iff_not]
                  intro he; exact hne (congrArg Sum.inl he)
                · rfl
              · by_cases heqS : i = hdrEndPos + 1
                · rw [heqS, hmk_sep (j + 1)]; simp
                · set u := (i - (hdrEndPos + 2)).toNat
                  have hu : i = hdrEndPos + 2 + (u : ℤ) := by omega
                  rw [hu, hmk_u (j + 1) u (by omega)]; simp)
            (by have heq : pE - (dR : ℤ) = pM := by omega
                rw [heq, hTb_eq, Function.update_self]; simp)
          have heq : pE - (dR : ℤ) = pM := by omega
          rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hRestPi : Function.update Tb pM (.inr (rcur .rSave)) = mkTape (j + 1) := by
          rw [hTb_eq]
          funext i; by_cases hi' : i = pM
          · subst hi'
            rw [Function.update_self, hmk_get (j + 1) pM (by omega)]
            simp [rcur, pM, hP.hpi j hj_lt]
          · rw [Function.update_of_ne hi', Function.update_of_ne hi']
        cases r with
        | zero =>
          have hjLast : j + 1 = pi.length := by omega
          have hpM1 : pM + 1 = wSepPos := by omega
          have hnextW : Tb (pM + 1) = .inl (.sym .wSep) := by
            rw [hTb_eq, Function.update_of_ne (by omega), hpM1, hmk_get (j + 1) wSepPos (by omega),
              hP.hwSep]
          have hs5 := runs_stepPiMark_false_sym (K := K) (bo := bo) rcur Tb pM (.sym .wSep) hnextW
          rw [hRestPi, hjLast, hpM1] at hs5
          have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.mono_band (by omega) (by omega)))))
          have hstop := FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.sym .piMark))
            ((mcScanR (isSym (.sym .idxEnd))).seq <|
             (mcWriteSym (.tok .uOne false) .left).seq <|
             (mcWriteSym (.sym .idxEnd) .right).seq <|
             (mcScanL (isSym (.sym .piMark))).seq <|
             stepPiMark false)
            rcur (mkTape pi.length) wSepPos
            (by rw [hmk_get pi.length wSepPos (by omega), hP.hwSep]; simp)
          have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
            (T := Tcur) (h := pM) .rZero (isSym (.sym .piMark)) _
            (by dsimp only [Tcur]; rw [Function.update_self]; simp)
            hbody (hstop.mono_band (lo' := piStartPos) (hi' := hi) (by omega) (by omega))
          refine ⟨rcur, (dR + 1 + (1 + (1 + (dR + 1 + 3)))) + 1 + 1,
            by simp [rcur], by simp [rcur], ?_, hcomb.mono_band (by omega) (by omega)⟩
          have hdR_le : dR ≤ pi.length + toks.length + pi.length + 4 := by omega
          omega
        | succ r' =>
          have hj1_lt : j + 1 < pi.length := by omega
          have hj1_eq : pi.length - (r' + 1) = j + 1 := by omega
          have hnextK : Tb (pM + 1) = .inr (pi[j + 1]'hj1_lt) := by
            rw [hTb_eq, Function.update_of_ne (by omega), hmk_get (j + 1) (pM + 1) (by omega)]
            have heq : pM + 1 = piStartPos + 1 + ((j + 1 : ℕ) : ℤ) := by omega
            rw [heq]; exact hP.hpi (j + 1) hj1_lt
          have hs5 := runs_stepPiMark_false_K (K := K) (bo := bo) rcur Tb pM
            (pi[j + 1]'hj1_lt) hnextK
          rw [hRestPi] at hs5
          have hru : Function.update rcur .rSave (pi[j + 1]'hj1_lt) =
              Function.update regs .rSave (pi[j + 1]'hj1_lt) := by simp [rcur]
          rw [hru] at hs5
          have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.mono_band (by omega) (by omega)))))
          obtain ⟨regsF, tR, hr0F, hr1F, htR, hRest⟩ := ih (by omega) (by omega)
          have hpM1 : pM + 1 = piStartPos + 1 + ((pi.length - (r' + 1) : ℕ) : ℤ) := by omega
          rw [← hpM1] at hRest
          have hRest' := hRest
          simp only [hj1_eq] at hRest'
          have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
            (T := Tcur) (h := pM) .rZero (isSym (.sym .piMark)) _
            (by dsimp only [Tcur]; rw [Function.update_self]; simp) hbody hRest'
          refine ⟨regsF, (dR + 1 + (1 + (1 + (dR + 1 + 5)))) + tR + 1, hr0F, hr1F, ?_,
            hcomb.mono_band (by omega) (by omega)⟩
          have hdR_le : dR ≤ pi.length + toks.length + pi.length + 4 := by omega
          have hmul : (r' + 1 + 1) * (2 * (pi.length + toks.length + pi.length + 4) + 12) + 1 =
              (2 * (pi.length + toks.length + pi.length + 4) + 12) +
                ((r' + 1) * (2 * (pi.length + toks.length + pi.length + 4) + 12) + 1) := by ring
          omega
    obtain ⟨regsF, tL, hr0F, hr1F, htL, hL⟩ := hLoop pi.length (by omega) (le_refl _)
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
    have hT2mk : mkTape 0 = T2 := by
      dsimp only [mkTape, T2, T1]
      simp only [List.replicate_zero, List.append_nil, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, tapePatch_cons, tapePatch_nil]
      have heq : hdrEndPos + 1 + 1 = hdrEndPos + 2 := by omega
      rw [heq]
    rw [hT2mk] at hL
    have hIte := FlowProg.runs_iteCell_true .rZero isK _ FlowProg.nop (by rw [hcell0]; rfl)
      (hL0.seq (hW0.seq hL))
    dsimp only [mkTape] at hIte
    rw [hpiLen] at hIte
    refine ⟨regsF, _, hr0F, hr1F, ?_,
      hA1.seq (hA2.seq (hA3.seq (hA4.seq (hA5.seq
        (hA6.seq (hIte.mono_band (lo' := piStartPos) (hi' := hi) (by omega) (by omega)))))))⟩
    have hdL_le : dL ≤ pi.length + toks.length + 4 := by omega
    rw [hpiLen] at htL hdL_le
    have hmul : (P' + 1 + 1) * (2 * (P' + 1 + toks.length + (P' + 1) + 4) + 12) =
        (P' + 1) * (2 * (P' + 1 + toks.length + (P' + 1) + 4) + 12) +
          (2 * (P' + 1 + toks.length + (P' + 1) + 4) + 12) := by ring
    omega

theorem runs_initPiMark (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {pi : List K} {piStartPos hi : ℤ}
    (hhi : piStartPos + (pi.length : ℤ) + 1 ≤ hi)
    (hpiS : T piStartPos = .inl (.sym .piStart))
    (hpi : ∀ k : ℕ, (hk : k < pi.length) → T (piStartPos + 1 + (k : ℤ)) = .inr (pi[k]'hk))
    (hwSep : T (piStartPos + (pi.length : ℤ) + 1) = .inl (.sym .wSep)) :
    let wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
    if hpos : 0 < pi.length then
      (initPiMark (K := K) (bo := bo)).Runs regs T wSepPos
        (Function.update regs .rSave (pi[0]'hpos))
        (Function.update T (piStartPos + 1) (.inl (.sym .piMark))) wSepPos
        piStartPos hi (2 * pi.length + 6)
    else
      (initPiMark (K := K) (bo := bo)).Runs regs T wSepPos regs T wSepPos
        piStartPos hi 4 := by
  set wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
  have h1 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piStart))).Runs regs T wSepPos regs T
      piStartPos piStartPos hi (pi.length + 2) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .piStart)) regs T wSepPos (pi.length + 1)
      (fun k hk => by
        cases k with
        | zero => simp [hwSep]
        | succ k' =>
          have heq : wSepPos - ((k' + 1 : ℕ) : ℤ) =
              piStartPos + 1 + ((pi.length - 1 - k' : ℕ) : ℤ) := by omega
          rw [heq, hpi (pi.length - 1 - k') (by omega)]; rfl)
      (by have heq : wSepPos - ((pi.length + 1 : ℕ) : ℤ) = piStartPos := by omega
          rw [heq, hpiS]; simp)
    have heq : wSepPos - ((pi.length + 1 : ℕ) : ℤ) = piStartPos := by omega
    rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
  have h2 : (mcMove (K := K) (bo := bo) .left).Runs regs T piStartPos regs T (piStartPos + 1)
      piStartPos hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T piStartPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  split_ifs with hpos
  · have hcell : T (piStartPos + 1) = .inr (pi[0]'hpos) := by simpa using hpi 0 hpos
    set regs1 := Function.update regs .rSave (pi[0]'hpos)
    set T1 := Function.update T (piStartPos + 1) (.inl (.sym .piMark))
    have h3 : (mcLoadReg (K := K) (bo := bo) .rSave .stay).Runs regs T (piStartPos + 1) regs1 T
        (piStartPos + 1) piStartPos hi 1 := by
      have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rSave .stay regs T (piStartPos + 1) hcell
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hl
      exact hl.mono_band (by omega) (by omega)
    have h4 : (mcWriteSym (K := K) (bo := bo) (.sym .piMark) .left).Runs regs1 T (piStartPos + 1)
        regs1 T1 (piStartPos + 2) piStartPos hi 1 := by
      have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (.sym .piMark) .left regs1 T (piStartPos + 1)
      have heq : piStartPos + 1 + KTMShift.left.delta = piStartPos + 2 := by simp; omega
      rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
    have h5 : (mcScanR (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regs1 T1 (piStartPos + 2)
        regs1 T1 wSepPos piStartPos hi pi.length := by
      have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .wSep)) regs1 T1 (piStartPos + 2) (pi.length - 1)
        (fun k hk => by
          dsimp only [T1]; rw [Function.update_of_ne (by omega)]
          have heq : piStartPos + 2 + (k : ℤ) = piStartPos + 1 + ((k + 1 : ℕ) : ℤ) := by omega
          rw [heq, hpi (k + 1) (by omega)]; rfl)
        (by have heq : piStartPos + 2 + ((pi.length - 1 : ℕ) : ℤ) = wSepPos := by omega
            rw [heq]; dsimp only [T1]; rw [Function.update_of_ne (by omega), hwSep]; simp)
      have heq : piStartPos + 2 + ((pi.length - 1 : ℕ) : ℤ) = wSepPos := by omega
      have ht : pi.length - 1 + 1 = pi.length := by omega
      rw [heq, ht] at hsc; exact hsc.mono_band (by omega) (by omega)
    have hI := FlowProg.runs_iteCell_true .rZero isK _ FlowProg.nop (by rw [hcell]; rfl)
      (h3.seq (h4.seq h5))
    have htot := h1.seq (h2.seq (hI.mono_band (by omega) (by omega)))
    have ht : pi.length + 2 + (1 + (1 + (1 + pi.length) + 1)) = 2 * pi.length + 6 := by omega
    rwa [ht] at htot
  · have hpi0 : pi.length = 0 := by omega
    have hwSepEq : piStartPos + 1 = wSepPos := by omega
    have hcell : T (piStartPos + 1) = .inl (.sym .wSep) := by rw [hwSepEq, hwSep]
    have hnop := FlowProg.runs_nop (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      regs T (piStartPos + 1)
    have hI := FlowProg.runs_iteCell_false .rZero isK
      ((mcLoadReg (K := K) (bo := bo) .rSave .stay).seq <|
       (mcWriteSym (.sym .piMark) .left).seq <|
       mcScanR (isSym (.sym .wSep)))
      FlowProg.nop (by rw [hcell]; rfl) hnop
    have htot := h1.seq (h2.seq (hI.mono_band (by omega) (by omega)))
    rw [hwSepEq, hpi0] at htot
    exact htot

/-- Verification of `checkBlockConst`: checks whether `pi[pos + j] = pi[pos]` for all `j < m`
(`1 ≤ m`, `pos + m ≤ pi.length`).
* If all `m` entries are equal, restores `domStart`'s `uOne^m`, advances `.piMark` to `pos + m`
  (or removes `.piMark` onto `.wSep` when `pos + m = pi.length`), and lands at `wSepPos`.
* If some entry differs, halts on `.flagErr` inside `π` without touching `0` or writing `.kSep`. -/
theorem runs_checkBlockConst (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {pi : List K} {piStartPos hi : ℤ} {pos m : ℕ}
    (hm : 1 ≤ m) (hpos : pos + m ≤ pi.length)
    (hhi : piStartPos + (pi.length : ℤ) + 1 + (m : ℤ) + 2 ≤ hi)
    (hSave : regs .rSave = pi[pos]'(by omega))
    (hPi : ∀ k : ℕ, (hk : k < pi.length) →
      T (piStartPos + 1 + (k : ℤ)) =
        if k = pos then .inl (.sym .piMark) else .inr (pi[k]'hk))
    (hwSep : T (piStartPos + (pi.length : ℤ) + 1) = .inl (.sym .wSep))
    (hDom : T (piStartPos + (pi.length : ℤ) + 2) = .inl (.tok .domStart false))
    (hU : ∀ k : ℕ, k < m →
      T (piStartPos + (pi.length : ℤ) + 3 + (k : ℤ)) = .inl (.tok .uOne false))
    (hAfterDom : T (piStartPos + (pi.length : ℤ) + 3 + (m : ℤ)) = .inl (.tok .vocabStart false)) :
    let wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
    let pBase : ℤ := piStartPos + 1
    let TBase := Function.update T (pBase + (pos : ℤ)) (.inr (pi[pos]'(by omega)))
    ∃ (regsFin : MCReg → K) (TFin : ℤ → MCAlpha ⊕ K) (hFin : ℤ) (t : ℕ),
      regsFin .rZero = regs .rZero ∧ regsFin .rOne = regs .rOne ∧
      t ≤ m * (2 * (pi.length + m + 4) + 15) + 4 * (pi.length + m + 4) + 25 ∧
      (checkBlockConst (K := K) (bo := bo)).Runs regs T wSepPos regsFin TFin hFin
        pBase hi t ∧
      (∀ i : ℤ, i < pBase ∨ wSepPos + (m : ℤ) + 2 < i → TFin i = T i) ∧
      ((∀ j : ℕ, (hj : j < m) → pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
       hFin = wSepPos ∧
       (if hlt : pos + m < pi.length then
          regsFin .rSave = pi[pos + m]'hlt ∧
          TFin = Function.update TBase (pBase + ((pos + m : ℕ) : ℤ)) (.inl (.sym .piMark))
        else
          TFin = TBase) ∨
       (¬ (∀ j : ℕ, (hj : j < m) → pi[pos + j]'(by omega) = pi[pos]'(by omega)) ∧
        pBase ≤ hFin ∧ hFin < wSepPos ∧ TFin hFin = .inl (.sym .flagErr) ∧
        ∀ i : ℤ, pBase ≤ i → i ≤ hFin → TFin i ≠ .inl (.sym .kSep))) := by
  classical
  dsimp only
  set wSepPos : ℤ := piStartPos + (pi.length : ℤ) + 1
  set domPos : ℤ := wSepPos + 1
  set pBase : ℤ := piStartPos + 1
  set TBase := Function.update T (pBase + (pos : ℤ)) (.inr (pi[pos]'(by omega)))
  have hTBase_pi (k : ℕ) (hk : k < pi.length) : TBase (pBase + (k : ℤ)) = .inr (pi[k]'hk) := by
    dsimp only [TBase]
    by_cases hke : k = pos
    · subst hke; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), hPi k hk]; simp [hke]
  have hT_eq : T = Function.update TBase (pBase + (pos : ℤ)) (.inl (.sym .piMark)) := by
    funext i; by_cases hi' : i = pBase + (pos : ℤ)
    · subst hi'; rw [Function.update_self, hPi pos (by omega)]; simp
    · dsimp only [TBase]; rw [Function.update_of_ne hi', Function.update_of_ne hi']
  set d0 := (wSepPos - (pBase + (pos : ℤ))).toNat
  have hd0 : wSepPos - (d0 : ℤ) = pBase + (pos : ℤ) := by omega
  have h1 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs regs T wSepPos regs T
      (pBase + (pos : ℤ)) pBase hi (d0 + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .piMark)) regs T wSepPos d0
      (fun k hk => by
        cases k with
        | zero => simp only [Nat.cast_zero, sub_zero]; rw [hwSep]; simp
        | succ k' =>
          have heq : wSepPos - ((k' + 1 : ℕ) : ℤ) =
              pBase + ((pi.length - 1 - k' : ℕ) : ℤ) := by omega
          rw [heq, hPi (pi.length - 1 - k') (by omega)]
          have hne : pi.length - 1 - k' ≠ pos := by omega
          simp [hne])
      (by rw [hd0, hPi pos (by omega)]; simp)
    rw [hd0] at hsc; exact hsc.mono_band (by omega) (by omega)
  set regsOp := Function.update regs .rOp (pi[pos]'(by omega))
  have h2 : (loadOpAtPiMark (K := K) (bo := bo)).Runs regs T (pBase + (pos : ℤ)) regsOp T
      (pBase + (pos : ℤ)) pBase hi 4 := by
    have hl := runs_loadOpAtPiMark (K := K) (bo := bo) regs T (pBase + (pos : ℤ))
      (by rw [hPi pos (by omega)]; simp)
    rw [hSave] at hl; exact hl.mono_band (by omega) (by omega)
  set dDom := (domPos - (pBase + (pos : ℤ))).toNat
  have hdDom : pBase + (pos : ℤ) + (dDom : ℤ) = domPos := by omega
  have hD : T domPos = .inl (.tok .domStart false) := by
    simpa [domPos, wSepPos, add_assoc] using hDom
  have h3 : (mcScanR (K := K) (bo := bo) (isSym (.tok .domStart false))).Runs regsOp T
      (pBase + (pos : ℤ)) regsOp T domPos pBase hi (dDom + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.tok .domStart false)) regsOp T (pBase + (pos : ℤ)) dDom
      (fun k hk => by
        by_cases hlt : pos + k < pi.length
        · have heq : pBase + (pos : ℤ) + (k : ℤ) = pBase + ((pos + k : ℕ) : ℤ) := by omega
          rw [heq, hPi (pos + k) hlt]; split_ifs <;> simp
        · have heq : pBase + (pos : ℤ) + (k : ℤ) = wSepPos := by omega
          rw [heq, hwSep]; simp)
      (by rw [hdDom, hD]; simp)
    rw [hdDom] at hsc; exact hsc.mono_band (by omega) (by omega)
  have h4 : (mcMove (K := K) (bo := bo) .left).Runs regsOp T domPos regsOp T (domPos + 1)
      pBase hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regsOp T domPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  let mkT (j : ℕ) : ℤ → MCAlpha ⊕ K :=
    Function.update
      (tapePatch TBase (domPos + 1) (List.replicate j (.inl (.sym .uMark))))
      (pBase + ((pos + j - 1 : ℕ) : ℤ)) (.inl (.sym .piMark))
  have hT5_eq : Function.update T (domPos + 1) (.inl (.sym .uMark)) = mkT 1 := by
    rw [hT_eq]
    funext i; dsimp only [mkT]
    simp only [List.replicate_one, tapePatch_cons, tapePatch_nil, Nat.add_sub_cancel]
    by_cases h1 : i = pBase + (pos : ℤ)
    · subst h1; rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases h2 : i = domPos + 1
      · subst h2; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
  have h5 : (mcWriteSym (K := K) (bo := bo) (.sym .uMark) .left).Runs regsOp T (domPos + 1)
      regsOp (mkT 1) (domPos + 2) pBase hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .uMark) .left regsOp T (domPos + 1)
    have heq : domPos + 1 + KTMShift.left.delta = domPos + 2 := by simp; omega
    rw [heq, hT5_eq] at hw; exact hw.mono_band (by omega) (by omega)
  have hLoop : ∀ (rem : ℕ) (hrem : rem ≤ m - 1),
      (∀ (k : ℕ) (hk : k < m - rem), pi[pos + k]'(by omega) = pi[pos]'(by omega)) →
      ∃ (TLoop : ℤ → MCAlpha ⊕ K) (hLoop : ℤ) (tL : ℕ),
        tL ≤ rem * (2 * (pi.length + m + 4) + 15) + 1 ∧
        (mcWhile (K := K) (bo := bo) (isSym (.tok .uOne false))
          ((mcWriteSym (.sym .uMark) .right).seq <|
           (mcScanL (isSym (.sym .piMark))).seq <|
           (stepPiMark true).seq <|
           mcIteCell (isSym (.sym .flagErr))
             FlowProg.nop
             ((mcScanR (isSym (.tok .domStart false))).seq <|
              (mcMove .left).seq <|
              mcScanR (fun x => !isSym (.sym .uMark) x)))).Runs
          regsOp (mkT (m - rem)) (domPos + 1 + ((m - rem : ℕ) : ℤ))
          regsOp TLoop hLoop pBase hi tL ∧
        ((∀ (k : ℕ) (hk : k < m), pi[pos + k]'(by omega) = pi[pos]'(by omega)) ∧
          TLoop = mkT m ∧ hLoop = domPos + 1 + (m : ℤ) ∨
         (¬ (∀ (k : ℕ) (hk : k < m), pi[pos + k]'(by omega) = pi[pos]'(by omega)) ∧
          pBase ≤ hLoop ∧ hLoop < wSepPos ∧ TLoop hLoop = .inl (.sym .flagErr) ∧
          (∀ i : ℤ, i < pBase ∨ wSepPos + (m : ℤ) + 2 < i → TLoop i = T i) ∧
          (∀ i : ℤ, pBase ≤ i → i ≤ hLoop → TLoop i ≠ .inl (.sym .kSep)))) := by
    intro rem
    induction rem with
    | zero =>
      intro _ hall
      simp only [Nat.sub_zero] at hall ⊢
      have hcell : mkT m (domPos + 1 + (m : ℤ)) = .inl (.tok .vocabStart false) := by
        dsimp only [mkT]
        rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp)]
        dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
        simpa [domPos, wSepPos, add_assoc] using hAfterDom
      refine ⟨mkT m, domPos + 1 + (m : ℤ), 1, by omega, ?_, Or.inl ⟨hall, rfl, rfl⟩⟩
      exact (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .uOne false)) _ regsOp (mkT m) (domPos + 1 + (m : ℤ))
        (by rw [hcell]; simp)).mono_band (by omega) (by omega)
    | succ rem ih =>
      intro hrem hall
      set j := m - (rem + 1)
      have hj1 : 1 ≤ j := by omega
      have hj_lt : j < m := by omega
      have hjNext : m - rem = j + 1 := by omega
      have hmk_out (i : ℤ) (hi' : i < pBase ∨ wSepPos + (m : ℤ) + 2 < i) : mkT j i = T i := by
        dsimp only [mkT]
        rw [Function.update_of_ne (by omega)]
        rcases hi' with hlt | hgt
        · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
        · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
          dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
      have hcellU : mkT j (domPos + 1 + (j : ℤ)) = .inl (.tok .uOne false) := by
        dsimp only [mkT]
        rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp)]
        dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
        have heq : domPos + 1 + (j : ℤ) = piStartPos + (pi.length : ℤ) + 3 + (j : ℤ) := by omega
        rw [heq]; exact hU j hj_lt
      set pU : ℤ := domPos + 1 + (j : ℤ)
      set pM : ℤ := pBase + ((pos + j - 1 : ℕ) : ℤ)
      set Ta := Function.update (mkT j) pU (.inl (.sym .uMark))
      have hTa_eq : Ta = Function.update
          (tapePatch TBase (domPos + 1) (List.replicate (j + 1) (.inl (.sym .uMark))))
          pM (.inl (.sym .piMark)) := by
        funext i; dsimp only [Ta, mkT]
        by_cases h1 : i = pM
        · subst h1
          rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = pU
          · subst h2; rw [Function.update_self]
            have hpos' : pU = domPos + 1 + (j : ℤ) := rfl
            rw [hpos', tapePatch_apply_of_mem _ _ _ (by simp)]; simp
          · rw [Function.update_of_ne h2, Function.update_of_ne h1]
            by_cases hlt : i < domPos + 1
            · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            · by_cases hltU : i < pU
              · set k := (i - (domPos + 1)).toNat
                have hk : i = domPos + 1 + (k : ℤ) := by omega
                rw [hk, tapePatch_apply_of_mem _ _ _ (by simp; omega),
                    tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp
              · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                    tapePatch_apply_of_ge _ _ _ (by simp; omega)]
      have hs1 : (mcWriteSym (K := K) (bo := bo) (.sym .uMark) .right).Runs regsOp (mkT j) pU
          regsOp Ta (pU - 1) pBase hi 1 := by
        have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.sym .uMark) .right regsOp (mkT j) pU
        have heq : pU + KTMShift.right.delta = pU - 1 := by simp; omega
        rw [heq] at hw; exact hw.mono_band (by omega) (by omega)
      set dL := (pU - 1 - pM).toNat
      have hdL : pU - 1 - (dL : ℤ) = pM := by omega
      have hs2 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs regsOp Ta (pU - 1)
          regsOp Ta pM pBase hi (dL + 1) := by
        have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .piMark)) regsOp Ta (pU - 1) dL
          (fun k hk => by
            rw [hTa_eq, Function.update_of_ne (by omega)]
            set i := pU - 1 - (k : ℤ)
            by_cases hltW : i < wSepPos
            · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
              set q := (i - pBase).toNat
              have hq : i = pBase + (q : ℤ) := by omega
              rw [hq, hTBase_pi q (by omega)]; rfl
            · by_cases heqW : i = wSepPos
              · rw [heqW, tapePatch_apply_of_lt _ _ _ (by omega)]
                dsimp only [TBase]; rw [Function.update_of_ne (by omega), hwSep]; simp
              · by_cases heqD : i = domPos
                · rw [heqD, tapePatch_apply_of_lt _ _ _ (by omega)]
                  dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
                  have hD : T domPos = .inl (.tok .domStart false) := by
                    simpa [domPos, wSepPos, add_assoc] using hDom
                  rw [hD]; simp
                · set q := (i - (domPos + 1)).toNat
                  have hq : i = domPos + 1 + (q : ℤ) := by omega
                  rw [hq, tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp)
          (by rw [hdL, hTa_eq, Function.update_self]; simp)
        rw [hdL] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hNextPi : Ta (pM + 1) = .inr (pi[pos + j]'(by omega)) := by
        rw [hTa_eq, Function.update_of_ne (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
        have heq : pM + 1 = pBase + ((pos + j : ℕ) : ℤ) := by omega
        rw [heq]; exact hTBase_pi (pos + j) (by omega)
      have hrSaveEq : regsOp .rSave = pi[pos]'(by omega) := by simp [regsOp, hSave]
      have hrOpEq : regsOp .rOp = pi[pos]'(by omega) := by simp [regsOp]
      have hRestTa : Function.update Ta pM (.inr (regsOp .rSave)) =
          tapePatch TBase (domPos + 1) (List.replicate (j + 1) (.inl (.sym .uMark))) := by
        rw [hTa_eq]
        funext i; by_cases hi' : i = pM
        · subst hi'
          rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega)]
          have hval : pi[pos + j - 1]'(by omega) = pi[pos]'(by omega) := by
            have h1 := hall (j - 1) (by omega)
            have heq : pos + j - 1 = pos + (j - 1) := by omega
            exact Eq.trans (by congr 1) h1
          rw [hTBase_pi (pos + j - 1) (by omega), hrSaveEq, hval]
        · rw [Function.update_of_ne hi', Function.update_of_ne hi']
      by_cases hvalEq : pi[pos + j]'(by omega) = pi[pos]'(by omega)
      · have hs3 := runs_stepPiMark_true_eq (K := K) (bo := bo) regsOp Ta pM
          (pi[pos + j]'(by omega)) hNextPi (by rw [hrOpEq, hvalEq])
        dsimp only at hs3
        have hru : Function.update regsOp .rSave (pi[pos + j]'(by omega)) = regsOp := by
          funext r; cases r <;> simp [regsOp, hSave, hvalEq]
        rw [hru, hRestTa] at hs3
        have hTa2 : Function.update
            (tapePatch TBase (domPos + 1) (List.replicate (j + 1) (.inl (.sym .uMark))))
            (pM + 1) (.inl (.sym .piMark)) = mkT (j + 1) := by
          dsimp only [mkT]
          have heq : pM + 1 = pBase + ((pos + (j + 1) - 1 : ℕ) : ℤ) := by omega
          rw [heq]
        rw [hTa2] at hs3
        set dDom' := (domPos - (pM + 1)).toNat
        have hdDom' : pM + 1 + (dDom' : ℤ) = domPos := by omega
        have hs4a : (mcScanR (K := K) (bo := bo) (isSym (.tok .domStart false))).Runs regsOp
            (mkT (j + 1)) (pM + 1) regsOp (mkT (j + 1)) domPos pBase hi (dDom' + 1) := by
          have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.tok .domStart false)) regsOp (mkT (j + 1)) (pM + 1) dDom'
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.cast_zero, add_zero, mkT]
                have heq : pM + 1 = pBase + ((pos + (j + 1) - 1 : ℕ) : ℤ) := by omega
                rw [heq, Function.update_self]; simp
              | succ k' =>
                dsimp only [mkT]; rw [Function.update_of_ne (by omega),
                  tapePatch_apply_of_lt _ _ _ (by omega)]
                set i := pM + 1 + ((k' + 1 : ℕ) : ℤ)
                by_cases hltW : i < wSepPos
                · set q := (i - pBase).toNat
                  have hq : i = pBase + (q : ℤ) := by omega
                  rw [hq, hTBase_pi q (by omega)]; rfl
                · have heqW : i = wSepPos := by omega
                  rw [heqW]; dsimp only [TBase]; rw [Function.update_of_ne (by omega), hwSep]
                  simp)
            (by rw [hdDom']; dsimp only [mkT]
                rw [Function.update_of_ne (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
                dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
                have hD : T domPos = .inl (.tok .domStart false) := by
                  simpa [domPos, wSepPos, add_assoc] using hDom
                rw [hD]; simp)
          rw [hdDom'] at hsc; exact hsc.mono_band (by omega) (by omega)
        have hs4b : (mcMove (K := K) (bo := bo) .left).Runs regsOp (mkT (j + 1)) domPos regsOp
            (mkT (j + 1)) (domPos + 1) pBase hi 1 := by
          have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
            .rZero .left regsOp (mkT (j + 1)) domPos
          simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
        have hs4c : (mcScanR (K := K) (bo := bo) (fun x => !isSym (.sym .uMark) x)).Runs regsOp
            (mkT (j + 1)) (domPos + 1) regsOp (mkT (j + 1)) (domPos + 1 + ((j + 1 : ℕ) : ℤ))
            pBase hi (j + 2) := by
          have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (fun x => !isSym (.sym .uMark) x) regsOp (mkT (j + 1)) (domPos + 1) (j + 1)
            (fun k hk => by
              dsimp only [mkT]; rw [Function.update_of_ne (by omega),
                tapePatch_apply_of_mem _ _ _ (by simp; omega)]
              simp)
            (by
              dsimp only [mkT]; rw [Function.update_of_ne (by omega),
                tapePatch_apply_of_ge _ _ _ (by simp)]
              dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
              by_cases hlt : j + 1 < m
              · have heq : domPos + 1 + ((j + 1 : ℕ) : ℤ) =
                    piStartPos + (pi.length : ℤ) + 3 + ((j + 1 : ℕ) : ℤ) := by omega
                rw [heq, hU (j + 1) hlt]; simp
              · have heq : domPos + 1 + ((j + 1 : ℕ) : ℤ) =
                    piStartPos + (pi.length : ℤ) + 3 + (m : ℤ) := by omega
                rw [heq, hAfterDom]; simp)
          exact hsc.mono_band (by omega) (by omega)
        have hs4 := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
          (by dsimp only [mkT]
              have heq : pM + 1 = pBase + ((pos + (j + 1) - 1 : ℕ) : ℤ) := by omega
              rw [heq, Function.update_self]; simp)
          (hs4a.seq (hs4b.seq hs4c))
        have hbody := hs1.seq (hs2.seq ((hs3.mono_band (by omega) (by omega)).seq
          (hs4.mono_band (by omega) (by omega))))
        have hall' : ∀ k : ℕ, (hk : k < j + 1) → pi[pos + k]'(by omega) = pi[pos]'(by omega) := by
          intro k hk
          by_cases hke : k = j
          · subst hke; exact hvalEq
          · exact hall k (by omega)
        obtain ⟨TLoop, hLoop, tR, htR, hRest, hres⟩ :=
          ih (by omega) (fun k hk => hall' k (by omega))
        rw [hjNext] at hRest
        have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
          (T := mkT j) (h := pU) .rZero (isSym (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody hRest
        refine ⟨TLoop, hLoop, (1 + (dL + 1 + (6 + (dDom' + 1 + (1 + (j + 2)) + 1)))) + tR + 1,
          ?_, hcomb.mono_band (by omega) (by omega), hres⟩
        have hdL_le : dL ≤ pi.length + m + 4 := by omega
        have hdD_le : dDom' + j ≤ pi.length + m + 4 := by omega
        have hmul : (rem + 1) * (2 * (pi.length + m + 4) + 15) + 1 =
            (2 * (pi.length + m + 4) + 15) + (rem * (2 * (pi.length + m + 4) + 15) + 1) := by ring
        omega
      · -- Mismatch! Writes `.flagErr` at `pM + 1` and breaks immediately!
        have hs3 := runs_stepPiMark_true_ne (K := K) (bo := bo) regsOp Ta pM
          (pi[pos + j]'(by omega)) hNextPi (by rw [hrOpEq]; exact hvalEq)
        rw [hRestTa] at hs3
        set TErr := Function.update
          (tapePatch TBase (domPos + 1) (List.replicate (j + 1) (.inl (.sym .uMark))))
          (pM + 1) (.inl (.sym .flagErr))
        have hnop := FlowProg.runs_nop (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
          regsOp TErr (pM + 1)
        have hs4 := FlowProg.runs_iteCell_true .rZero (isSym (.sym .flagErr)) FlowProg.nop
          ((mcScanR (isSym (.tok .domStart false))).seq <|
           (mcMove .left).seq <|
           mcScanR (fun x => !isSym (.sym .uMark) x))
          (by dsimp only [TErr]; rw [Function.update_self]; simp) hnop
        have hbody := hs1.seq (hs2.seq ((hs3.mono_band (by omega) (by omega)).seq
          (hs4.mono_band (by omega) (by omega))))
        have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
          (T := mkT j) (h := pU) .rZero (isSym (.tok .uOne false)) _
          (by rw [hcellU]; simp) hbody
          ((FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
            .rZero (isSym (.tok .uOne false)) _ regsOp TErr (pM + 1)
            (by dsimp only [TErr]; rw [Function.update_self]; simp)).mono_band
              (lo' := pBase) (hi' := hi) (by omega) (by omega))
        refine ⟨TErr, pM + 1, (1 + (dL + 1 + (5 + 1))) + 1 + 1, ?_,
          hcomb.mono_band (by omega) (by omega), Or.inr ⟨fun h => hvalEq (h j hj_lt),
            by omega, by omega, Function.update_self _ _ _, fun i hi' => ?_, fun i hi1 hi2 => ?_⟩⟩
        · have hdL_le : dL ≤ pi.length + m + 4 := by omega
          have h1' : 1 ≤ rem + 1 := by omega
          have hmul : 2 * (pi.length + m + 4) + 15 ≤
              (rem + 1) * (2 * (pi.length + m + 4) + 15) := Nat.le_mul_of_pos_left _ h1'
          omega
        · dsimp only [TErr]; rw [Function.update_of_ne (by omega)]
          rcases hi' with hlt | hgt
          · rw [tapePatch_apply_of_lt _ _ _ (by omega)]
            dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
          · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
            dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
        · dsimp only [TErr]
          by_cases he : i = pM + 1
          · subst he; rw [Function.update_self]; simp
          · rw [Function.update_of_ne he, tapePatch_apply_of_lt _ _ _ (by omega)]
            set q := (i - pBase).toNat
            have hq : i = pBase + (q : ℤ) := by omega
            rw [hq, hTBase_pi q (by omega)]; simp
  obtain ⟨TLoop, hLoop, tL, htL, hL, hLres⟩ := hLoop (m - 1) (le_refl _) (fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simp)
  have hm1 : m - (m - 1) = 1 := by omega
  have h12 : domPos + 1 + ((m - (m - 1) : ℕ) : ℤ) = domPos + 2 := by omega
  rw [h12, hm1] at hL
  have hL' := hL
  rcases hLres with ⟨hall, rfl, rfl⟩ | ⟨hnot, hloE, hhiE, herr, houtE, hnoKE⟩
  · have hcellEnd : mkT m (domPos + 1 + (m : ℤ)) = .inl (.tok .vocabStart false) := by
      dsimp only [mkT]
      rw [Function.update_of_ne (by omega), tapePatch_apply_of_ge _ _ _ (by simp)]
      dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
      simpa [domPos, wSepPos, add_assoc] using hAfterDom
    have hR1 : (mcScanL (K := K) (bo := bo) (isSym (.tok .domStart false))).Runs regsOp (mkT m)
        (domPos + 1 + (m : ℤ)) regsOp (mkT m) domPos pBase hi (m + 2) := by
      have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .domStart false)) regsOp (mkT m) (domPos + 1 + (m : ℤ)) (m + 1)
        (fun k hk => by
          cases k with
          | zero => simp only [Nat.cast_zero, sub_zero]; rw [hcellEnd]; simp
          | succ k' =>
            dsimp only [mkT]; rw [Function.update_of_ne (by omega)]
            have heq : domPos + 1 + (m : ℤ) - ((k' + 1 : ℕ) : ℤ) =
                domPos + 1 + ((m - 1 - k' : ℕ) : ℤ) := by omega
            rw [heq, tapePatch_apply_of_mem _ _ _ (by simp; omega)]; simp)
        (by
          have heq : domPos + 1 + (m : ℤ) - ((m + 1 : ℕ) : ℤ) = domPos := by omega
          rw [heq]; dsimp only [mkT]; rw [Function.update_of_ne (by omega),
            tapePatch_apply_of_lt _ _ _ (by omega)]
          dsimp only [TBase]; rw [Function.update_of_ne (by omega), hD]; simp)
      have heq : domPos + 1 + (m : ℤ) - ((m + 1 : ℕ) : ℤ) = domPos := by omega
      rw [heq] at hsc; exact hsc.mono_band (by omega) (by omega)
    have hR2 : (mcMove (K := K) (bo := bo) .left).Runs regsOp (mkT m) domPos regsOp (mkT m)
        (domPos + 1) pBase hi 1 := by
      have hm' := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
        .rZero .left regsOp (mkT m) domPos
      simp only [KTMShift.delta_left] at hm'; exact hm'.mono_band (by omega) (by omega)
    set TMFin := Function.update TBase (pBase + ((pos + m - 1 : ℕ) : ℤ)) (.inl (.sym .piMark))
    have hUnmark : ∀ (rem : ℕ), rem ≤ m →
        let done := m - rem
        let Tcur := Function.update
          (tapePatch TBase (domPos + 1 + (done : ℤ)) (List.replicate rem (.inl (.sym .uMark))))
          (pBase + ((pos + m - 1 : ℕ) : ℤ)) (.inl (.sym .piMark))
        (mcWhile (K := K) (bo := bo) (isSym (.sym .uMark))
          (mcWriteSym (.tok .uOne false) .left)).Runs regsOp Tcur (domPos + 1 + (done : ℤ))
          regsOp TMFin (domPos + 1 + (m : ℤ)) pBase hi (2 * rem + 1) := by
      intro rem
      induction rem with
      | zero =>
        intro _
        simp only [Nat.sub_zero, List.replicate_zero, tapePatch_nil, mul_zero, zero_add]
        have hcellV : TMFin (domPos + 1 + (m : ℤ)) = .inl (.tok .vocabStart false) := by
          dsimp only [TMFin, TBase]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          simpa [domPos, wSepPos, add_assoc] using hAfterDom
        exact (FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .uMark)) _ regsOp TMFin (domPos + 1 + (m : ℤ))
          (by rw [hcellV]; simp)).mono_band (by omega) (by omega)
      | succ r ih =>
        intro hle
        set done := m - (r + 1)
        have hdone1 : m - r = done + 1 := by omega
        set Tcur := Function.update
          (tapePatch TBase (domPos + 1 + (done : ℤ)) (List.replicate (r + 1) (.inl (.sym .uMark))))
          (pBase + ((pos + m - 1 : ℕ) : ℤ)) (.inl (.sym .piMark))
        set Tnext := Function.update
          (tapePatch TBase (domPos + 1 + ((done + 1 : ℕ) : ℤ))
            (List.replicate r (.inl (.sym .uMark))))
          (pBase + ((pos + m - 1 : ℕ) : ℤ)) (.inl (.sym .piMark))
        have hUpd : Function.update Tcur (domPos + 1 + (done : ℤ)) (.inl (.tok .uOne false)) =
            Tnext := by
          funext i; dsimp only [Tcur, Tnext]
          by_cases h1 : i = pBase + ((pos + m - 1 : ℕ) : ℤ)
          · subst h1; rw [Function.update_of_ne (by omega), Function.update_self,
              Function.update_self]
          · rw [Function.update_of_ne h1]
            by_cases h2 : i = domPos + 1 + (done : ℤ)
            · subst h2; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega)]
              dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
              have heq : domPos + 1 + (done : ℤ) =
                  piStartPos + (pi.length : ℤ) + 3 + (done : ℤ) := by omega
              rw [heq, hU done (by omega)]
            · rw [Function.update_of_ne h2, Function.update_of_ne h1, List.replicate_succ,
                tapePatch_cons]
              have heq : domPos + 1 + (done : ℤ) + 1 = domPos + 1 + ((done + 1 : ℕ) : ℤ) := by omega
              rw [heq]
              by_cases hlt : i < domPos + 1 + ((done + 1 : ℕ) : ℤ)
              · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt,
                  Function.update_of_ne h2]
              · by_cases hltR : i < domPos + 1 + ((done + 1 : ℕ) : ℤ) + (r : ℤ)
                · set k := (i - (domPos + 1 + ((done + 1 : ℕ) : ℤ))).toNat
                  have hk : i = domPos + 1 + ((done + 1 : ℕ) : ℤ) + (k : ℤ) := by omega
                  rw [hk, tapePatch_apply_of_mem _ _ _ (by simp; omega),
                      tapePatch_apply_of_mem _ _ _ (by simp; omega)]
                · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                      tapePatch_apply_of_ge _ _ _ (by simp; omega), Function.update_of_ne h2]
        have hW := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (.tok .uOne false) .left regsOp Tcur (domPos + 1 + (done : ℤ))
        have heq1 : domPos + 1 + (done : ℤ) + KTMShift.left.delta =
            domPos + 1 + ((done + 1 : ℕ) : ℤ) := by simp; omega
        rw [heq1, hUpd] at hW
        have hRest := ih (by omega)
        rw [hdone1] at hRest
        have hcellM : Tcur (domPos + 1 + (done : ℤ)) = .inl (.sym .uMark) := by
          dsimp only [Tcur]; rw [Function.update_of_ne (by omega)]
          have h0 := tapePatch_apply_of_mem TBase (domPos + 1 + (done : ℤ))
            (List.replicate (r + 1) (.inl (.sym .uMark))) (k := 0) (by simp)
          simpa using h0
        have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
          (T := Tcur) (h := domPos + 1 + (done : ℤ)) .rZero (isSym (.sym .uMark)) _
          (by rw [hcellM]; simp)
          (hW.mono_band (lo' := pBase) (hi' := hi) (by omega) (by omega)) hRest
        have ht : 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 := by omega
        rw [ht] at hcomb; exact hcomb.mono_band (by omega) (by omega)
    have hR3 := hUnmark m (le_refl m)
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hR3
    set pLast : ℤ := pBase + ((pos + m - 1 : ℕ) : ℤ)
    set dBack := (domPos + 1 + (m : ℤ) - pLast).toNat
    have hdBack : domPos + 1 + (m : ℤ) - (dBack : ℤ) = pLast := by omega
    have hR4 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs regsOp TMFin
        (domPos + 1 + (m : ℤ)) regsOp TMFin pLast pBase hi (dBack + 1) := by
      have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.sym .piMark)) regsOp TMFin (domPos + 1 + (m : ℤ)) dBack
        (fun k hk => by
          dsimp only [TMFin]; rw [Function.update_of_ne (by omega)]
          set i := domPos + 1 + (m : ℤ) - (k : ℤ)
          by_cases hltW : i < wSepPos
          · set q := (i - pBase).toNat
            have hq : i = pBase + (q : ℤ) := by omega
            rw [hq, hTBase_pi q (by omega)]; rfl
          · dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
            by_cases heqW : i = wSepPos
            · rw [heqW, hwSep]; simp
            · by_cases heqD : i = domPos
              · rw [heqD, hD]; simp
              · by_cases hltV : i < domPos + 1 + (m : ℤ)
                · set q := (i - (domPos + 1)).toNat
                  have hq : i = piStartPos + (pi.length : ℤ) + 3 + (q : ℤ) := by omega
                  rw [hq, hU q (by omega)]; simp
                · have heqV : i = piStartPos + (pi.length : ℤ) + 3 + (m : ℤ) := by omega
                  rw [heqV, hAfterDom]; simp)
        (by rw [hdBack]; dsimp only [TMFin]; rw [Function.update_self]; simp)
      rw [hdBack] at hsc; exact hsc.mono_band (by omega) (by omega)
    have hRestFinal : Function.update TMFin pLast (.inr (regsOp .rSave)) = TBase := by
      funext i; by_cases hi' : i = pLast
      · subst hi'
        rw [Function.update_self, hTBase_pi (pos + m - 1) (by omega)]
        have hval : pi[pos + m - 1]'(by omega) = pi[pos]'(by omega) :=
          Eq.trans (by congr 1; omega) (hall (m - 1) (by omega))
        simp [regsOp, hSave, hval]
      · dsimp only [TMFin]; rw [Function.update_of_ne hi', Function.update_of_ne hi']
    by_cases hltPi : pos + m < pi.length
    · have hnextK : TMFin (pLast + 1) = .inr (pi[pos + m]'hltPi) := by
        dsimp only [TMFin]; rw [Function.update_of_ne (by omega)]
        have heq : pLast + 1 = pBase + ((pos + m : ℕ) : ℤ) := by omega
        rw [heq]; exact hTBase_pi (pos + m) hltPi
      have hR5 := runs_stepPiMark_false_K (K := K) (bo := bo) regsOp TMFin pLast
        (pi[pos + m]'hltPi) hnextK
      rw [hRestFinal] at hR5
      set regsFin := Function.update regsOp .rSave (pi[pos + m]'hltPi)
      set TFin := Function.update TBase (pBase + ((pos + m : ℕ) : ℤ)) (.inl (.sym .piMark))
      have hpL1 : pLast + 1 = pBase + ((pos + m : ℕ) : ℤ) := by omega
      rw [hpL1] at hR5
      set dW := (wSepPos - (pBase + ((pos + m : ℕ) : ℤ))).toNat
      have hdW : pBase + ((pos + m : ℕ) : ℤ) + (dW : ℤ) = wSepPos := by omega
      have hR6 : (mcScanR (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regsFin TFin
          (pBase + ((pos + m : ℕ) : ℤ)) regsFin TFin wSepPos pBase hi (dW + 1) := by
        have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .wSep)) regsFin TFin (pBase + ((pos + m : ℕ) : ℤ)) dW
          (fun k hk => by
            cases k with
            | zero => simp [TFin]
            | succ k' =>
              dsimp only [TFin]; rw [Function.update_of_ne (by omega)]
              have heq : pBase + ((pos + m : ℕ) : ℤ) + ((k' + 1 : ℕ) : ℤ) =
                  pBase + ((pos + m + k' + 1 : ℕ) : ℤ) := by omega
              rw [heq, hTBase_pi (pos + m + k' + 1) (by omega)]; rfl)
          (by rw [hdW]; dsimp only [TFin, TBase]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hwSep]
              simp)
        rw [hdW] at hsc; exact hsc.mono_band (by omega) (by omega)
      have hIte := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
        (by rw [hcellEnd]; simp)
        (hR1.seq (hR2.seq (hR3.seq (hR4.seq ((hR5.mono_band (by omega) (by omega)).seq hR6)))))
      refine ⟨regsFin, TFin, wSepPos, _, by simp [regsFin, regsOp], by simp [regsFin, regsOp],
        ?_, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
          (hL'.seq (hIte.mono_band (by omega) (by omega))))))),
        fun i hi' => ?_, Or.inl ⟨hall, rfl, by simp [hltPi, regsFin, TFin]⟩⟩
      · have hd0_le : d0 ≤ pi.length + m + 4 := by omega
        have hdDom_le : dDom ≤ pi.length + m + 4 := by omega
        have hdB_le : dBack ≤ pi.length + m + 4 := by omega
        have hdW_le : dW ≤ pi.length + m + 4 := by omega
        have hmul : (m - 1) * (2 * (pi.length + m + 4) + 15) + 1 +
            (2 * (pi.length + m + 4) + 15) =
            m * (2 * (pi.length + m + 4) + 15) + 1 := by
          cases m with | zero => omega | succ m' => simp; ring
        omega
      · dsimp only [TFin, TBase]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · have hpL1 : pLast + 1 = wSepPos := by omega
      have hnextW : TMFin (pLast + 1) = .inl (.sym .wSep) := by
        dsimp only [TMFin, TBase]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpL1, hwSep]
      have hR5 := runs_stepPiMark_false_sym (K := K) (bo := bo) regsOp TMFin pLast
        (.sym .wSep) hnextW
      rw [hRestFinal, hpL1] at hR5
      have hR6 : (mcScanR (K := K) (bo := bo) (isSym (.sym .wSep))).Runs regsOp TBase wSepPos
          regsOp TBase wSepPos pBase hi 1 := by
        have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
          .rZero (isSym (.sym .wSep)) regsOp TBase wSepPos 0 (fun _ h => by omega)
          (by simp only [Nat.cast_zero, add_zero, TBase]
              rw [Function.update_of_ne (by omega), hwSep]; simp)
        simpa using hsc.mono_band (by omega) (by omega)
      have hIte := FlowProg.runs_iteCell_false .rZero (isSym (.sym .flagErr)) FlowProg.nop _
        (by rw [hcellEnd]; simp)
        (hR1.seq (hR2.seq (hR3.seq (hR4.seq ((hR5.mono_band (by omega) (by omega)).seq hR6)))))
      refine ⟨regsOp, TBase, wSepPos, _, by simp [regsOp], by simp [regsOp],
        ?_, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
          (hL'.seq (hIte.mono_band (by omega) (by omega))))))),
        fun i hi' => ?_, Or.inl ⟨hall, rfl, by simp [hltPi]⟩⟩
      · have hd0_le : d0 ≤ pi.length + m + 4 := by omega
        have hdDom_le : dDom ≤ pi.length + m + 4 := by omega
        have hdB_le : dBack ≤ pi.length + m + 4 := by omega
        have hmul : (m - 1) * (2 * (pi.length + m + 4) + 15) + 1 +
            (2 * (pi.length + m + 4) + 15) =
            m * (2 * (pi.length + m + 4) + 15) + 1 := by
          cases m with | zero => omega | succ m' => simp; ring
        omega
      · dsimp only [TBase]; rw [Function.update_of_ne (by omega)]
  · have hnop := FlowProg.runs_nop (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      regsOp TLoop hLoop
    have hIte := FlowProg.runs_iteCell_true .rZero (isSym (.sym .flagErr)) FlowProg.nop
      ((mcScanL (isSym (.tok .domStart false))).seq <|
       (mcMove .left).seq <|
       (mcWhile (isSym (.sym .uMark)) (mcWriteSym (.tok .uOne false) .left)).seq <|
       (mcScanL (isSym (.sym .piMark))).seq <|
       (stepPiMark false).seq <|
       mcScanR (isSym (.sym .wSep)))
      (by rw [herr]; simp) hnop
    refine ⟨regsOp, TLoop, hLoop, _, by simp [regsOp], by simp [regsOp],
      ?_, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
        (hL'.seq (hIte.mono_band (by omega) (by omega))))))),
      houtE, Or.inr ⟨hnot, hloE, hhiE, herr, hnoKE⟩⟩
    have hd0_le : d0 ≤ pi.length + m + 4 := by omega
    have hdDom_le : dDom ≤ pi.length + m + 4 := by omega
    have hmul : (m - 1) * (2 * (pi.length + m + 4) + 15) ≤
        m * (2 * (pi.length + m + 4) + 15) := Nat.mul_le_mul_right _ (by omega)
    omega

end PiVal

end Papers.arxiv_2502_12939
