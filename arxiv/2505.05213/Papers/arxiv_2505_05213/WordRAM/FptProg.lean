module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.ReduceBridge
public import Papers.arxiv_2505_05213.WordRAM.FptSearchValid
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Word-RAM FPT Algorithm Program and Memory Safety (`arXiv:2505.05213`, Theorem 2)

This module defines the end-to-end Word-RAM FPT decision program `fptProg` for BEVS
(`oneSided = 0`) and BEOVS (`oneSided = 1`), together with its `Basis.exact` realization
certificate (`fptProg_realizes`) and memory-safety proof (`validHistory_fptProg`):

* `buildCisTableStep`: scans the CIS partition from `reduceProg` to populate `cisMap`, `cisSide`,
  and `cisWeight` for the `remCls ≤ 6k` surviving CISs.
* `buildQAdjNbrStep`, `buildQAdjClassStep`: populates the `remCls × remCls` quotient adjacency
  matrix `qAdj` in `O(n + m)` time by scanning one representative vertex per surviving CIS.
* `fptCore`, `fptProg`: executes early edge-count check (`twoM / 2 ≤ k`), Stage-1 reduction
  (`reduceProg`), Stage-2 quotient table construction, and Stage-2 bounded search
  (`outerSearchProg`).
-/

public section

namespace Papers.arxiv_2505_05213

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Stage-2 Quotient Table Construction Routines -/

/-- Scan CIS class `c`: if `keepCls[c] = 1`, assign compact quotient index `qCur` in `newIdBase`,
record side `cisSide[qCur] ∈ {0, 1}`, and record truncated weight `min(en - st, k + 1)` in
`cisWeight[qCur]`. -/
@[expose] def buildCisTableStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((n₁, n₂), (tm, k)), q), (c, qCur)) => do
    let n := n₁ + n₂
    let fb := cisTop n tm
    let kc ← Memory.read (keepClsBase n tm + c)
    if kc = 1 ∧ c < n ∧ qCur < q then
      Memory.write (newIdBase n tm + c) qCur
      let st ← Memory.read (startBase n tm + c)
      let en ← Memory.read (endBase n tm + c)
      if st < en ∧ en ≤ n then
        let rep ← Memory.read (permBase n tm + st)
        let sd := if rep < n₁ then 1 else 0
        let wt := if k + 1 < en - st then k + 1 else en - st
        Memory.write (cisSideBase fb + qCur) sd
        Memory.write (cisWeightBase fb q + qCur) wt
        pure (c + 1, qCur + 1)
      else
        pure (c + 1, qCur)
    else
      pure (c + 1, qCur)

/-- Inner neighbor scan for quotient adjacency: given representative edge entry `edge[baseE + j]`,
if its CIS class survives Reduction rule 1, set `qAdj[qi, qp] = 1`. -/
@[expose] def buildQAdjNbrStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | ((((n, tm), (q, k)), (qi, baseE)), j) => do
    let fb := cisTop n tm
    let u ← Memory.read (edgeBase n + baseE + j)
    if u < n then
      let cu ← Memory.read (clsBase n tm + u)
      if cu < n then
        let ku ← Memory.read (keepClsBase n tm + cu)
        if ku = 1 then
          let qp ← Memory.read (newIdBase n tm + cu)
          if qi < q ∧ qp < q then
            Memory.write (qAdjBase fb q k + (qi * q + qp)) 1
            pure (j + 1)
          else
            pure (j + 1)
        else
          pure (j + 1)
      else
        pure (j + 1)
    else
      pure (j + 1)

/-- Outer class scan for quotient adjacency: for each surviving CIS `c`, scan the CSR adjacency
list of its single representative `perm[start[c]]`. -/
@[expose] def buildQAdjClassStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (((n, tm), (q, k)), c) => do
    let kc ← Memory.read (keepClsBase n tm + c)
    if kc = 1 ∧ c < n then
      let qi ← Memory.read (newIdBase n tm + c)
      let st ← Memory.read (startBase n tm + c)
      if qi < q ∧ st < n then
        let rep ← Memory.read (permBase n tm + st)
        if rep < n then
          let off0 ← Memory.read (offBase + rep)
          let off1 ← Memory.read (offBase + (rep + 1))
          if off0 ≤ off1 ∧ off1 ≤ tm then
            let _ ← iterate buildQAdjNbrStep (((n, tm), (q, k)), (qi, off0)) (off1 - off0) 0
            pure (c + 1)
          else
            pure (c + 1)
        else
          pure (c + 1)
      else
        pure (c + 1)
    else
      pure (c + 1)

/-- Post-header body of `fptProg`, parameterized by `(((n₁, n₂), (k, tm)), (kCap, oneSided))`. -/
@[expose] def fptCore : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog ℕ
  | (((n₁, n₂), (k, tm)), (kCap, oneSided)) => do
    let n := n₁ + n₂
    let _ ← Memory.alloc (fptStage1Scratch n)
    let (numCls, remCls) ← reduceProg ((n, tm), kCap)
    if remCls = 0 then
      pure 1
    else if 6 * kCap < remCls then
      pure 0
    else if numCls ≤ n ∧ remCls ≤ 6 * k ∧ 1 ≤ k ∧ 2 * k < tm then
      let fb := cisTop n tm
      let _ ← Memory.alloc (fptStage2Scratch remCls k)
      let _ ← iterate buildCisTableStep (((n₁, n₂), (tm, k)), remCls) numCls (0, 0)
      fillRange ((qAdjBase fb remCls k, 0), remCls * remCls)
      let _ ← iterate buildQAdjClassStep ((n, tm), (remCls, k)) numCls 0
      outerSearchProg (((fb, remCls), k), oneSided)
    else
      pure 0

/-- Top-level Word-RAM FPT decision program (`arXiv:2505.05213`, Theorem 2).
Pass `oneSided = 0` for BEVS and `oneSided = 1` for BEOVS; returns `1` on yes-instances and `0` on
no-instances. -/
@[expose] def fptProg (oneSided : ℕ) (_ : Unit) : Memory.Prog ℕ := do
  let n₁ ← Memory.read 1
  let n₂ ← Memory.read 2
  let k ← Memory.read 3
  let tm ← Memory.read 4
  if tm / 2 ≤ k then
    pure 1
  else if k < n₁ + n₂ then
    fptCore (((n₁, n₂), (k, tm)), (k, oneSided))
  else
    fptCore (((n₁, n₂), (k, tm)), (n₁ + n₂, oneSided))

/-! ### Arithmetic Helper and Realization Certificates -/

/-- Whenever `2 * k < tm`, the clamped cost bound `3 * (k + 1) * (k + 1)` fits below
`fptWorkspace n tm`. -/
theorem three_mul_sq_le_fptWorkspace {n tm k : ℕ} (hk : 2 * k < tm) :
    3 * (k + 1) * (k + 1) ≤ fptWorkspace n tm := by
  rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]
  by_cases hk0 : k = 0
  · subst hk0; omega
  · have hle : k + 1 ≤ tm := by omega
    have hsq : (k + 1) * (k + 1) ≤ tm ^ 2 := by nlinarith
    nlinarith

/-- Whenever `1 ≤ q ≤ 6 * k`, `1 ≤ k`, and `2 * k < tm`, `SearchFit w (cisTop n tm) q k` follows
directly from `Fits w (fptWorkspace n tm)`. -/
theorem searchFit_of_fptWorkspace {w n tm q k : ℕ} (hfit : Fits w (fptWorkspace n tm))
    (hq1 : 1 ≤ q) (hq : q ≤ 6 * k) (hk1 : 1 ≤ k) (hktm : 2 * k < tm) :
    SearchFit w (cisTop n tm) q k :=
  ⟨hfit.of_le (cisTop_add_fptStage2_le hq hktm),
   hfit.of_le (three_mul_sq_le_fptWorkspace hktm),
   by rw [cisTop_offset, initFrontier_offset]; omega, hq1, hk1⟩

private theorem buildCisTableStep_realizes :
    Realizes .exact buildCisTableStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((n₁, n₂), (tm, k)), q), (c, qCur)) := d
        Fits w (fptWorkspace (n₁ + n₂) tm) ∧ c < n₁ + n₂ ∧
          1 ≤ q ∧ q ≤ 6 * k ∧ 1 ≤ k ∧ 2 * k < tm ∧ qCur ≤ q)
      (fun _ _ => 0) := by
  unfold buildCisTableStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n₁, n₂⟩, ⟨tm, k⟩⟩, q⟩, ⟨c, qCur⟩⟩
    obtain ⟨hfit, hc, hq1, hq, hk1, hktm, hqc⟩ := h
    have htop := cisTop_add_fptStage2_le (n := n₁ + n₂) hq hktm
    try rw [cisSideBase_offset] at *
    simp only [fptWorkspace_eq_cisTop_add] at *
    simp only [keepClsBase_offset, newIdBase_offset, startBase_offset, endBase_offset,
      cisWeightBase_offset, cisTop_offset] at *
    first | omega | (apply hfit.of_le; omega)

private theorem clientResult_buildCisTableStep_bounds
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let ((((_, _), (_, _)), q), (c, qCur)) := d
    let r := (Memory.spec 0).clientResult s (buildCisTableStep d)
    r.1 = c + 1 ∧ (qCur ≤ q → r.2 ≤ q) := by
  rcases d with ⟨⟨⟨⟨n₁, n₂⟩, ⟨tm, k⟩⟩, q⟩, ⟨c, qCur⟩⟩
  unfold buildCisTableStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_bind_read, clientResult_bind_read]
    split_ifs <;>
      (simp only [clientResult_bind_read, clientResult_bind_write, clientResult_pure, true_and];
        exact fun _ => by omega)
  · rw [clientResult_pure]; exact ⟨rfl, fun h => h⟩

private theorem buildQAdjNbrStep_realizes :
    Realizes .exact buildQAdjNbrStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let ((((n, tm), (q, k)), (_qi, baseE)), j) := d
        Fits w (fptWorkspace n tm) ∧ baseE + j < tm ∧
          1 ≤ q ∧ q ≤ 6 * k ∧ 1 ≤ k ∧ 2 * k < tm)
      (fun _ _ => 0) := by
  unfold buildQAdjNbrStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n, tm⟩, ⟨q, k⟩⟩, ⟨qi, baseE⟩⟩, j⟩
    obtain ⟨hfit, hbj, hq1, hq, hk1, hktm⟩ := h
    have htop := cisTop_add_fptStage2_le (n := n) hq hktm
    simp only [clsBase_offset, keepClsBase_offset, newIdBase_offset, qAdjBase_offset,
      cisTop_offset, fptStage2Scratch_offset] at *
    simp only [edgeBase_offset, initFrontier_offset] at *
    first | omega | (apply hfit.of_le; nlinarith)

private theorem clientResult_buildQAdjNbrStep
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (buildQAdjNbrStep d) = d.2 + 1 := by
  rcases d with ⟨⟨⟨⟨n, tm⟩, ⟨q, k⟩⟩, ⟨qi, baseE⟩⟩, j⟩
  unfold buildQAdjNbrStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read]
        split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
      · rw [clientResult_pure]
    · rw [clientResult_pure]
  · rw [clientResult_pure]

private theorem buildQAdjClassStep_realizes :
    Realizes .exact buildQAdjClassStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, tm), (q, k)), c) := d
        Fits w (fptWorkspace n tm) ∧ c < n ∧
          1 ≤ q ∧ q ≤ 6 * k ∧ 1 ≤ k ∧ 2 * k < tm)
      (fun _ _ => 0) := by
  unfold buildQAdjClassStep
  realize [buildQAdjNbrStep_realizes]
  all_goals
    try
      rcases d with ⟨⟨⟨n, tm⟩, ⟨q, k⟩⟩, c⟩
      obtain ⟨hfit, hc, hq1, hq, hk1, hktm⟩ := h
      have htop := cisTop_add_fptStage2_le (n := n) hq hktm
      simp only [fptWorkspace_eq_cisTop_add] at *
      simp only [keepClsBase_offset, newIdBase_offset, startBase_offset,
        cisTop_offset, fptStage2Scratch_offset] at *
      try rw [permBase_offset] at *
      simp only [offBase_offset, initFrontier_offset] at *
      first | omega | (apply hfit.of_le; omega)
  rcases d with ⟨⟨⟨n, tm⟩, ⟨q, k⟩⟩, c⟩
  obtain ⟨hfit, hc, hq1, hq, hk1, hktm⟩ := h
  dsimp only at *
  refine iterationSafe_of_stepInv _ _ _ _
    (fun rem (j : ℕ) _ =>
      j + rem = s.mem (offBase + (s.mem (permBase n tm + s.mem (startBase n tm + c)) + 1)) -
        s.mem (offBase + s.mem (permBase n tm + s.mem (startBase n tm + c)))) ?_ ?_
  · intro rem j t hsum
    dsimp only at *
    refine ⟨⟨hfit, by omega, hq1, hq, hk1, hktm⟩, ?_⟩
    rw [clientResult_buildQAdjNbrStep]; dsimp only; omega
  · exact Nat.zero_add _

/-- `buildQAdjClassStep` always advances its class index by `1`. -/
theorem clientResult_buildQAdjClassStep
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (buildQAdjClassStep d) = d.2 + 1 := by
  rcases d with ⟨⟨⟨n, tm⟩, ⟨q, k⟩⟩, c⟩
  unfold buildQAdjClassStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind, clientResult_pure]
        · rw [clientResult_pure]
      · rw [clientResult_pure]
    · rw [clientResult_pure]
  · rw [clientResult_pure]

private theorem fptCore_realizes :
    Realizes .exact fptCore
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (((n₁, n₂), (k, tm)), (kCap, _)) := d
        s.frontier = initFrontier (n₁ + n₂) tm ∧
        Fits w (fptWorkspace (n₁ + n₂) tm) ∧
        kCap ≤ n₁ + n₂ ∧
        2 * k < tm)
      (fun _ _ => 0) := by
  unfold fptCore
  realize [reduceProg_realizes, buildCisTableStep_realizes, fillRange_realizes,
    buildQAdjClassStep_realizes, outerSearchProg_realizes]
  all_goals
    try
      rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, ⟨kCap, oneSided⟩⟩
      obtain ⟨hfr, hfit, hkCap, hktm⟩ := h
      dsimp only at *
      first
      | (refine searchFit_of_fptWorkspace hfit ?_ ?_ ?_ hktm <;> omega)
      | (set redRes := (Memory.spec 0).clientResult
           { mem := clear s.mem s.frontier (fptStage1Scratch (n₁ + n₂)),
             frontier := s.frontier + fptStage1Scratch (n₁ + n₂) }
           (reduceProg ((n₁ + n₂, tm), kCap))
         have htop := cisTop_add_fptStage2_le (n := n₁ + n₂) (q := redRes.2) (by omega) hktm
         exact hfit.of_le (le_trans (by
           simp only [qAdjBase_offset, fptStage2Scratch_offset] at htop ⊢; omega) htop))
      | (simp only [fptWorkspace_eq_cisTop_add] at *
         simp only [cisTop_offset, qAdjBase_offset, fptStage2Scratch_offset] at *
         simp only [initFrontier_offset, fptStage1Scratch_offset] at *
         first | omega | (apply hfit.of_le; omega))
  · rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, ⟨kCap, oneSided⟩⟩
    obtain ⟨hfr, hfit, hkCap, hktm⟩ := h
    dsimp only at *
    refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (p : ℕ × ℕ) _ =>
        p.1 + rem = ((Memory.spec 0).clientResult
          { mem := clear s.mem s.frontier (fptStage1Scratch (n₁ + n₂)),
            frontier := s.frontier + fptStage1Scratch (n₁ + n₂) }
          (reduceProg ((n₁ + n₂, tm), kCap))).1 ∧
        p.2 ≤ ((Memory.spec 0).clientResult
          { mem := clear s.mem s.frontier (fptStage1Scratch (n₁ + n₂)),
            frontier := s.frontier + fptStage1Scratch (n₁ + n₂) }
          (reduceProg ((n₁ + n₂, tm), kCap))).2) ?_ ?_
    · intro rem ⟨c, qCur⟩ t ⟨hsum, hqc⟩
      dsimp only at *
      refine ⟨⟨hfit, by omega, by omega, by omega, by omega, hktm, hqc⟩, ?_, ?_⟩
      · rw [(clientResult_buildCisTableStep_bounds _ t).1]; dsimp only; omega
      · exact (clientResult_buildCisTableStep_bounds _ t).2 hqc
    · exact ⟨Nat.zero_add _, Nat.zero_le _⟩
  · rcases d with ⟨⟨⟨n₁, n₂⟩, ⟨k, tm⟩⟩, ⟨kCap, oneSided⟩⟩
    obtain ⟨hfr, hfit, hkCap, hktm⟩ := h
    dsimp only at *
    refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (c : ℕ) _ =>
        c + rem = ((Memory.spec 0).clientResult
          { mem := clear s.mem s.frontier (fptStage1Scratch (n₁ + n₂)),
            frontier := s.frontier + fptStage1Scratch (n₁ + n₂) }
          (reduceProg ((n₁ + n₂, tm), kCap))).1) ?_ ?_
    · intro rem c t hsum
      dsimp only at *
      refine ⟨⟨hfit.of_le (by
        rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega),
        hfit, by omega, by omega, by omega, by omega, hktm⟩, ?_⟩
      rw [clientResult_buildQAdjClassStep]; dsimp only; omega
    · exact Nat.zero_add _

/-- Exact-basis realization certificate for `fptProg oneSided`. -/
theorem fptProg_realizes (oneSided : ℕ) (ho : oneSided ≤ 1) :
    Realizes .exact (fptProg oneSided)
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        s.frontier = initFrontier (s.mem 1 + s.mem 2) (s.mem 4) ∧
        Fits w (fptWorkspace (s.mem 1 + s.mem 2) (s.mem 4)))
      (fun _ _ => 0) := by
  unfold fptProg
  realize [fptCore_realizes]
  all_goals
    first
    | exact h.1
    | exact h.2
    | omega
    | (apply h.2.of_le; rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega)

/-! ### `ValidHistory` Certificates for `fptProg` -/

private theorem validHistory_buildCisTableStep {w fr n₁ n₂ tm k q c qCur : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : cisTop (n₁ + n₂) tm + fptStage2Scratch q k ≤ fr)
    (hfit : Fits w (fptWorkspace (n₁ + n₂) tm)) (hc : c < n₁ + n₂) (hq : q ≤ 6 * k)
    (hktm : 2 * k < tm) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildCisTableStep ((((n₁, n₂), (tm, k)), q), (c, qCur)))) := by
  unfold buildCisTableStep; dsimp only
  have ha1 : keepClsBase (n₁ + n₂) tm + c < s.frontier := by
    have := hs.2; simp only [keepClsBase_offset, cisTop_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  split_ifs with h1
  · have ha2 : newIdBase (n₁ + n₂) tm + c < s.frontier := by
      have := hs.2; simp only [newIdBase_offset, cisTop_offset] at *; omega
    have hfq : Fits w qCur := hfit.of_le (by
      rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega)
    refine validHistory_write_bind_ready hs ha2 hfq fun hs1 => ?_
    set s1 : Memory.State :=
      { mem := Function.update s.mem (newIdBase (n₁ + n₂) tm + c) qCur, frontier := s.frontier }
    have ha3 : startBase (n₁ + n₂) tm + c < s1.frontier := by
      have := hs1.2; simp only [startBase_offset, cisTop_offset] at *; omega
    have ha4 : endBase (n₁ + n₂) tm + c < s1.frontier := by
      have := hs1.2; simp only [endBase_offset, cisTop_offset] at *; omega
    refine validHistory_read_bind ha3 (validHistory_read_bind ha4 ?_)
    split_ifs with h2 h3
    · have ha5 : permBase (n₁ + n₂) tm + s1.mem (startBase (n₁ + n₂) tm + c) < s1.frontier := by
        have := hs1.2; rw [permBase_offset]; rw [cisTop_offset] at hfr; omega
      refine validHistory_read_bind ha5 ?_
      have ha6 : cisSideBase (cisTop (n₁ + n₂) tm) + qCur < s1.frontier := by
        have := hs1.2; rw [cisSideBase_offset]; simp only [fptStage2Scratch_offset] at hfr; omega
      have hfsd : Fits w (if s1.mem (permBase (n₁ + n₂) tm +
          s1.mem (startBase (n₁ + n₂) tm + c)) < n₁ then 1 else 0) :=
        hfit.of_le (by
          rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; split_ifs <;> omega)
      refine validHistory_write_bind_ready hs1 ha6 hfsd fun hs2 => ?_
      have ha7 : cisWeightBase (cisTop (n₁ + n₂) tm) q + qCur < s1.frontier := by
        have := hs2.2; simp only [cisWeightBase_offset] at *; omega
      exact validHistory_write_bind ha7 (hfit.of_le (by
        rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega))
        (validHistory_pure _ _ _)
    · have ha5 : permBase (n₁ + n₂) tm + s1.mem (startBase (n₁ + n₂) tm + c) < s1.frontier := by
        have := hs1.2; rw [permBase_offset]; rw [cisTop_offset] at hfr; omega
      refine validHistory_read_bind ha5 ?_
      have ha6 : cisSideBase (cisTop (n₁ + n₂) tm) + qCur < s1.frontier := by
        have := hs1.2; rw [cisSideBase_offset]; simp only [fptStage2Scratch_offset] at hfr; omega
      have hfsd : Fits w (if s1.mem (permBase (n₁ + n₂) tm +
          s1.mem (startBase (n₁ + n₂) tm + c)) < n₁ then 1 else 0) :=
        hfit.of_le (by
          rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; split_ifs <;> omega)
      refine validHistory_write_bind_ready hs1 ha6 hfsd fun hs2 => ?_
      have ha7 : cisWeightBase (cisTop (n₁ + n₂) tm) q + qCur < s1.frontier := by
        have := hs2.2; simp only [cisWeightBase_offset] at *; omega
      exact validHistory_write_bind ha7 (hfit.of_le (by
        rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega))
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_buildQAdjNbrStep {w fr n tm q k qi baseE j : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : cisTop n tm + fptStage2Scratch q k ≤ fr)
    (hfit : Fits w (fptWorkspace n tm)) (hbj : baseE + j < tm) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildQAdjNbrStep ((((n, tm), (q, k)), (qi, baseE)), j))) := by
  unfold buildQAdjNbrStep; dsimp only
  have ha1 : edgeBase n + baseE + j < s.frontier := by
    have := hs.2; rw [edgeBase_offset]; rw [cisTop_offset, initFrontier_offset] at hfr; omega
  refine validHistory_read_bind ha1 ?_
  split_ifs with h1
  · have ha2 : clsBase n tm + s.mem (edgeBase n + baseE + j) < s.frontier := by
      have := hs.2; simp only [clsBase_offset, cisTop_offset] at *; omega
    refine validHistory_read_bind ha2 ?_
    split_ifs with h2
    · have ha3 : keepClsBase n tm + s.mem (clsBase n tm + s.mem (edgeBase n + baseE + j)) <
          s.frontier := by
        have := hs.2; simp only [keepClsBase_offset, cisTop_offset] at *; omega
      refine validHistory_read_bind ha3 ?_
      split_ifs with h3
      · have ha4 : newIdBase n tm + s.mem (clsBase n tm + s.mem (edgeBase n + baseE + j)) <
            s.frontier := by
          have := hs.2; simp only [newIdBase_offset, cisTop_offset] at *; omega
        refine validHistory_read_bind ha4 ?_
        split_ifs with h4
        · have ha5 : qAdjBase (cisTop n tm) q k +
              (qi * q + s.mem (newIdBase n tm +
                s.mem (clsBase n tm + s.mem (edgeBase n + baseE + j)))) < s.frontier := by
            have := hs.2; simp only [qAdjBase_offset, fptStage2Scratch_offset] at *; nlinarith
          exact validHistory_write_bind ha5 (hfit.of_le (by
            rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega))
            (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_buildQAdjClassStep {w fr n tm q k c : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfr : cisTop n tm + fptStage2Scratch q k ≤ fr)
    (hfit : Fits w (fptWorkspace n tm)) (hc : c < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildQAdjClassStep (((n, tm), (q, k)), c))) := by
  unfold buildQAdjClassStep; dsimp only
  have ha1 : keepClsBase n tm + c < s.frontier := by
    have := hs.2; simp only [keepClsBase_offset, cisTop_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  split_ifs with h1
  · have ha2 : newIdBase n tm + c < s.frontier := by
      have := hs.2; simp only [newIdBase_offset, cisTop_offset] at *; omega
    have ha3 : startBase n tm + c < s.frontier := by
      have := hs.2; simp only [startBase_offset, cisTop_offset] at *; omega
    refine validHistory_read_bind ha2 (validHistory_read_bind ha3 ?_)
    split_ifs with h2
    · have ha4 : permBase n tm + s.mem (startBase n tm + c) < s.frontier := by
        have := hs.2; rw [permBase_offset]; rw [cisTop_offset] at hfr; omega
      refine validHistory_read_bind ha4 ?_
      split_ifs with h3
      · set rep := s.mem (permBase n tm + s.mem (startBase n tm + c))
        have ha5 : offBase + rep < s.frontier := by
          have := hs.2; rw [offBase_offset]; rw [cisTop_offset, initFrontier_offset] at hfr; omega
        have ha6 : offBase + (rep + 1) < s.frontier := by
          have := hs.2; rw [offBase_offset]; rw [cisTop_offset, initFrontier_offset] at hfr; omega
        refine validHistory_read_bind ha5 (validHistory_read_bind ha6 ?_)
        split_ifs with h4
        · refine validHistory_bind_step
            (validHistory_iterate_nat (Inv := MemReady w fr) (body := buildQAdjNbrStep)
              (d := (((n, tm), (q, k)), (s.mem (newIdBase n tm + c), s.mem (offBase + rep))))
              (s.mem (offBase + (rep + 1)) - s.mem (offBase + rep)) 0
              (fun j hj t ht => ⟨validHistory_buildQAdjNbrStep ht hfr hfit (by omega),
                clientResult_buildQAdjNbrStep _ t⟩) hs)
            (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

/-- `reduceProg` performs no allocations and therefore preserves `s.frontier`. -/
theorem clientState_frontier_reduceProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (reduceProg d)).frontier = s.frontier :=
  frontier_reduceProg d s

private theorem validHistory_fptCore {w n₁ n₂ k tm kCap oneSided : ℕ} {s : Memory.State}
    (hs : Memory.WellFormed w s) (hfr : s.frontier = initFrontier (n₁ + n₂) tm)
    (hfit : Fits w (fptWorkspace (n₁ + n₂) tm)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fptCore (((n₁, n₂), (k, tm)), (kCap, oneSided)))) := by
  unfold fptCore; dsimp only
  have halloc1_fr : s.frontier + fptStage1Scratch (n₁ + n₂) = cisTop (n₁ + n₂) tm := by
    rw [hfr, initFrontier_add_fptStage1]
  have hcis_le : cisTop (n₁ + n₂) tm ≤ fptWorkspace (n₁ + n₂) tm :=
    cisTop_le_fptWorkspace (n₁ + n₂) tm
  have hv_al1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.alloc (fptStage1Scratch (n₁ + n₂)))) :=
    validHistory_alloc (by rw [halloc1_fr]; exact hfit.of_le hcis_le)
  refine validHistory_bind_step hv_al1 ?_
  set sAl1 := (Memory.spec 0).clientState s (Memory.alloc (fptStage1Scratch (n₁ + n₂)))
  have hsAl1_fr : sAl1.frontier = cisTop (n₁ + n₂) tm := by
    change s.frontier + fptStage1Scratch (n₁ + n₂) = cisTop (n₁ + n₂) tm
    exact halloc1_fr
  have hsAl1 : MemReady w (cisTop (n₁ + n₂) tm) sAl1 :=
    ⟨wellFormed_clientState hs hv_al1, hsAl1_fr.ge⟩
  have hred := validHistory_reduceProg (w := w) (n := n₁ + n₂) (twoM := tm) (kCap := kCap) hsAl1
  refine validHistory_bind_step hred ?_
  set sRed := (Memory.spec 0).clientState sAl1 (reduceProg ((n₁ + n₂, tm), kCap))
  set redRes := (Memory.spec 0).clientResult sAl1 (reduceProg ((n₁ + n₂, tm), kCap))
  have hsRed_wf : Memory.WellFormed w sRed := (MonotoneMemInv.pres hsAl1 hred).1
  have hsRed_fr : sRed.frontier = cisTop (n₁ + n₂) tm :=
    (clientState_frontier_reduceProg _ sAl1).trans hsAl1_fr
  split_ifs with h0 hgt hok
  · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _
  · have htop_le : cisTop (n₁ + n₂) tm + fptStage2Scratch redRes.2 k ≤
        fptWorkspace (n₁ + n₂) tm := cisTop_add_fptStage2_le hok.2.1 hok.2.2.2
    have halloc2_fr : sRed.frontier + fptStage2Scratch redRes.2 k =
        cisTop (n₁ + n₂) tm + fptStage2Scratch redRes.2 k := by rw [hsRed_fr]
    have hv_al2 : (Memory.spec w).ValidHistory sRed
        ((Memory.spec w).clientHistory sRed (Memory.alloc (fptStage2Scratch redRes.2 k))) :=
      validHistory_alloc (by rw [halloc2_fr]; exact hfit.of_le htop_le)
    refine validHistory_bind_step hv_al2 ?_
    set sAl2 := (Memory.spec 0).clientState sRed (Memory.alloc (fptStage2Scratch redRes.2 k))
    have hsAl2_fr : sAl2.frontier = cisTop (n₁ + n₂) tm + fptStage2Scratch redRes.2 k := by
      change sRed.frontier + fptStage2Scratch redRes.2 k = _; exact halloc2_fr
    have hsAl2 : MemReady w (cisTop (n₁ + n₂) tm + fptStage2Scratch redRes.2 k) sAl2 :=
      ⟨wellFormed_clientState hsRed_wf hv_al2, hsAl2_fr.ge⟩
    have hv_tab := validHistory_iterate_fst
      (Inv := MemReady w (cisTop (n₁ + n₂) tm + fptStage2Scratch redRes.2 k))
      (body := buildCisTableStep) (d := (((n₁, n₂), (tm, k)), redRes.2)) redRes.1 0 0
      (fun c hc qCur t ht =>
        ⟨validHistory_buildCisTableStep ht le_rfl hfit (by omega) hok.2.1 hok.2.2.2,
         (clientResult_buildCisTableStep_bounds _ t).1⟩) hsAl2
    refine validHistory_bind_step hv_tab ?_
    have hsTab := MonotoneMemInv.pres hsAl2 hv_tab
    have hv_fill := validHistory_fillRange hsTab
      (d := ((qAdjBase (cisTop (n₁ + n₂) tm) redRes.2 k, 0), redRes.2 * redRes.2))
      (by simp only [qAdjBase_offset, fptStage2Scratch_offset]; nlinarith) (fits_zero w)
    refine validHistory_bind_step hv_fill ?_
    have hsFill := MonotoneMemInv.pres hsTab hv_fill
    have hv_qadj := validHistory_iterate_nat
      (Inv := MemReady w (cisTop (n₁ + n₂) tm + fptStage2Scratch redRes.2 k))
      (body := buildQAdjClassStep) (d := ((n₁ + n₂, tm), (redRes.2, k))) redRes.1 0
      (fun c hc t ht =>
        ⟨validHistory_buildQAdjClassStep ht le_rfl hfit (by omega),
         clientResult_buildQAdjClassStep _ t⟩) hsFill
    refine validHistory_bind_step hv_qadj ?_
    have hsQAdj := MonotoneMemInv.pres hsFill hv_qadj
    have hsf : SearchFit w (cisTop (n₁ + n₂) tm) redRes.2 k :=
      searchFit_of_fptWorkspace hfit (by omega) hok.2.1 hok.2.2.1 hok.2.2.2
    exact validHistory_outerSearchProg hsQAdj hsf le_rfl
  · exact validHistory_pure _ _ _

/-- `ValidHistory` certificate for `fptProg oneSided` on `Memory.State.init (encodeInput G k)`. -/
theorem validHistory_fptProg {n₁ n₂ k w oneSided : ℕ}
    {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj]
    (hfit : Fits w (fptWorkspace (n₁ + n₂) (twoM G))) (hk : Fits w k) :
    let s₀ := Memory.State.init (encodeInput G k)
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fptProg oneSided ())) := by
  intro s₀
  have hin : InputFits w (encodeInput G k) :=
    inputFits_encodeInput G (hfit.of_le (by
      rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega)) hk
  have hfr : s₀.frontier = initFrontier (n₁ + n₂) (twoM G) := by
    simp only [s₀, Memory.State.init, length_encodeInput, initFrontier_offset]; omega
  have hlen_fit : Fits w ((encodeInput G k).length + 1) := by
    rw [length_encodeInput]
    exact hfit.of_le (by
      rw [fptWorkspace_eq_cisTop_add, cisTop_offset, initFrontier_offset]; omega)
  have hwf : Memory.WellFormed w s₀ := Memory.wellFormed_init hin hlen_fit
  have hcsr := csrLoaded_init G k
  unfold fptProg
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  refine validHistory_read_bind (by rw [hfr]; simp only [initFrontier_offset]; omega) ?_
  rw [hcsr.1, hcsr.2.1, hcsr.2.2.1, hcsr.2.2.2.1]
  split_ifs
  · exact validHistory_pure _ _ _
  · exact validHistory_fptCore hwf hfr hfit
  · exact validHistory_fptCore hwf hfr hfit

/-! ### Semantic Evaluation and Cost API for Stage-2 Table Construction and `fptProg` -/

/-- Every `buildCisTableStep` executes at most `7` memory operations. -/
theorem memoryCost_buildCisTableStep_le (n₁ n₂ tm k q : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (buildCisTableStep ((((n₁, n₂), (tm, k)), q), p)) s ≤ 7 := by
  rcases p with ⟨c, qCur⟩
  unfold buildCisTableStep; dsimp only
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]
    · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Evaluation of `buildCisTableStep` when class `c` is kept and in bounds. -/
theorem buildCisTableStep_eval_keep {n₁ n₂ tm k q c qCur st en rep : ℕ} {s : Memory.State}
    (hkc : s.mem (keepClsBase (n₁ + n₂) tm + c) = 1) (hc : c < n₁ + n₂) (hq : qCur < q)
    (hst : (Function.update s.mem (newIdBase (n₁ + n₂) tm + c) qCur)
      (startBase (n₁ + n₂) tm + c) = st)
    (hen : (Function.update s.mem (newIdBase (n₁ + n₂) tm + c) qCur)
      (endBase (n₁ + n₂) tm + c) = en)
    (hbd : st < en ∧ en ≤ n₁ + n₂)
    (hrep : (Function.update s.mem (newIdBase (n₁ + n₂) tm + c) qCur)
      (permBase (n₁ + n₂) tm + st) = rep) :
    (Memory.spec 0).clientResult s
      (buildCisTableStep ((((n₁, n₂), (tm, k)), q), (c, qCur))) = (c + 1, qCur + 1) ∧
    ((Memory.spec 0).clientState s
      (buildCisTableStep ((((n₁, n₂), (tm, k)), q), (c, qCur)))).mem =
      Function.update
        (Function.update
          (Function.update s.mem (newIdBase (n₁ + n₂) tm + c) qCur)
          (cisSideBase (cisTop (n₁ + n₂) tm) + qCur) (if rep < n₁ then 1 else 0))
        (cisWeightBase (cisTop (n₁ + n₂) tm) q + qCur)
        (if k + 1 < en - st then k + 1 else en - st) := by
  unfold buildCisTableStep; dsimp only
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind_read, hkc, ite_eq_left ⟨rfl, hc, hq⟩,
      clientResult_bind_write, clientResult_bind_read]
    dsimp only; simp only [hst]; rw [clientResult_bind_read]
    dsimp only; simp only [hen]; rw [ite_eq_left hbd, clientResult_bind_read]
    dsimp only; simp only [hrep]; rw [clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
  · rw [clientState_bind_read, hkc, ite_eq_left ⟨rfl, hc, hq⟩,
      clientState_bind_write, clientState_bind_read]
    dsimp only; simp only [hst]; rw [clientState_bind_read]
    dsimp only; simp only [hen]; rw [ite_eq_left hbd, clientState_bind_read]
    dsimp only; simp only [hrep]; rw [clientState_bind_write, clientState_bind_write,
      clientState_pure]

/-- Evaluation of `buildCisTableStep` when class `c` is dropped (`keepCls ≠ 1`). -/
theorem buildCisTableStep_eval_skip {n₁ n₂ tm k q c qCur : ℕ} {s : Memory.State}
    (hkc : s.mem (keepClsBase (n₁ + n₂) tm + c) ≠ 1) :
    (Memory.spec 0).clientResult s
      (buildCisTableStep ((((n₁, n₂), (tm, k)), q), (c, qCur))) = (c + 1, qCur) ∧
    (Memory.spec 0).clientState s
      (buildCisTableStep ((((n₁, n₂), (tm, k)), q), (c, qCur))) = s := by
  unfold buildCisTableStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right (fun h => hkc h.1),
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Every `buildQAdjNbrStep` executes at most `5` memory operations. -/
theorem memoryCost_buildQAdjNbrStep_le (n tm q k qi baseE j : ℕ) (s : Memory.State) :
    memoryCost (buildQAdjNbrStep ((((n, tm), (q, k)), (qi, baseE)), j)) s ≤ 5 := by
  unfold buildQAdjNbrStep; dsimp only
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Evaluation of `buildQAdjNbrStep` when the neighbor belongs to a kept class. -/
theorem buildQAdjNbrStep_eval_keep {n tm q k qi baseE j u cu qp : ℕ} {s : Memory.State}
    (hu : s.mem (edgeBase n + baseE + j) = u) (hu_lt : u < n)
    (hcu : s.mem (clsBase n tm + u) = cu) (hcu_lt : cu < n)
    (hku : s.mem (keepClsBase n tm + cu) = 1)
    (hqp : s.mem (newIdBase n tm + cu) = qp) (hqi_lt : qi < q) (hqp_lt : qp < q) :
    (Memory.spec 0).clientResult s
      (buildQAdjNbrStep ((((n, tm), (q, k)), (qi, baseE)), j)) = j + 1 ∧
    (Memory.spec 0).clientState s
      (buildQAdjNbrStep ((((n, tm), (q, k)), (qi, baseE)), j)) =
      ⟨Function.update s.mem (qAdjBase (cisTop n tm) q k + (qi * q + qp)) 1, s.frontier⟩ := by
  unfold buildQAdjNbrStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hu, ite_eq_left hu_lt,
    clientResult_bind_read, clientState_bind_read, hcu, ite_eq_left hcu_lt,
    clientResult_bind_read, clientState_bind_read, hku, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read, hqp, ite_eq_left ⟨hqi_lt, hqp_lt⟩,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `buildQAdjNbrStep` when the neighbor's class is dropped (`keepCls ≠ 1`). -/
theorem buildQAdjNbrStep_eval_skip {n tm q k qi baseE j u cu : ℕ} {s : Memory.State}
    (hu : s.mem (edgeBase n + baseE + j) = u) (hu_lt : u < n)
    (hcu : s.mem (clsBase n tm + u) = cu) (hcu_lt : cu < n)
    (hku : s.mem (keepClsBase n tm + cu) ≠ 1) :
    (Memory.spec 0).clientResult s
      (buildQAdjNbrStep ((((n, tm), (q, k)), (qi, baseE)), j)) = j + 1 ∧
    (Memory.spec 0).clientState s
      (buildQAdjNbrStep ((((n, tm), (q, k)), (qi, baseE)), j)) = s := by
  unfold buildQAdjNbrStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hu, ite_eq_left hu_lt,
    clientResult_bind_read, clientState_bind_read, hcu, ite_eq_left hcu_lt,
    clientResult_bind_read, clientState_bind_read, ite_eq_right hku,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation and memory cost of `buildQAdjClassStep` when class `c` is kept and valid. -/
theorem buildQAdjClassStep_eval_keep {n tm q k c qi st rep off0 off1 : ℕ} {s : Memory.State}
    (hkc : s.mem (keepClsBase n tm + c) = 1) (hc : c < n)
    (hqi : s.mem (newIdBase n tm + c) = qi) (hst : s.mem (startBase n tm + c) = st)
    (hqi_lt : qi < q) (hst_lt : st < n)
    (hrep : s.mem (permBase n tm + st) = rep) (hrep_lt : rep < n)
    (hoff0 : s.mem (offBase + rep) = off0) (hoff1 : s.mem (offBase + (rep + 1)) = off1)
    (hoff_ok : off0 ≤ off1 ∧ off1 ≤ tm) :
    (Memory.spec 0).clientState s (buildQAdjClassStep (((n, tm), (q, k)), c)) =
      (Memory.spec 0).clientState s
        (iterate buildQAdjNbrStep (((n, tm), (q, k)), (qi, off0)) (off1 - off0) 0) ∧
    memoryCost (buildQAdjClassStep (((n, tm), (q, k)), c)) s =
      6 + memoryCost
        (iterate buildQAdjNbrStep (((n, tm), (q, k)), (qi, off0)) (off1 - off0) 0) s := by
  unfold buildQAdjClassStep; dsimp only
  refine ⟨?_, ?_⟩
  · rw [clientState_bind_read, hkc, ite_eq_left ⟨rfl, hc⟩,
      clientState_bind_read, hqi, clientState_bind_read, hst, ite_eq_left ⟨hqi_lt, hst_lt⟩,
      clientState_bind_read, hrep, ite_eq_left hrep_lt,
      clientState_bind_read, hoff0, clientState_bind_read, hoff1, ite_eq_left hoff_ok,
      clientState_bind, clientState_pure]
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hkc,
      ite_eq_left ⟨rfl, hc⟩,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hqi,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hst,
      ite_eq_left ⟨hqi_lt, hst_lt⟩,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hrep,
      ite_eq_left hrep_lt,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoff0,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoff1,
      ite_eq_left hoff_ok, memoryCost_bind', memoryCost_pure]
    omega

/-- Evaluation and memory cost of `buildQAdjClassStep` when class `c` is dropped. -/
theorem buildQAdjClassStep_eval_skip {n tm q k c : ℕ} {s : Memory.State}
    (hkc : s.mem (keepClsBase n tm + c) ≠ 1) :
    (Memory.spec 0).clientState s (buildQAdjClassStep (((n, tm), (q, k)), c)) = s ∧
    memoryCost (buildQAdjClassStep (((n, tm), (q, k)), c)) s = 1 := by
  unfold buildQAdjClassStep; dsimp only
  refine ⟨?_, ?_⟩
  · rw [clientState_bind_read, ite_eq_right (fun h => hkc h.1), clientState_pure]
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_right (fun h => hkc h.1), memoryCost_pure]

/-- Evaluation and memory cost of `fptProg oneSided ()` in the trivial-budget branch
(`tm / 2 ≤ k`). -/
theorem fptProg_eval_triv {n₁ n₂ k tm oneSided : ℕ} {s : Memory.State}
    (h1 : s.mem 1 = n₁) (h2 : s.mem 2 = n₂) (h3 : s.mem 3 = k) (h4 : s.mem 4 = tm)
    (htriv : tm / 2 ≤ k) :
    (Memory.spec 0).clientResult s (fptProg oneSided ()) = 1 ∧
    memoryCost (fptProg oneSided ()) s = 4 := by
  unfold fptProg
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind_read, h1, clientResult_bind_read, h2,
      clientResult_bind_read, h3, clientResult_bind_read, h4, ite_eq_left htriv, clientResult_pure]
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h2,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h3,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h4,
      ite_eq_left htriv, memoryCost_pure]

/-- Evaluation and memory cost of `fptProg oneSided ()` in the nontrivial branch
(`¬(tm / 2 ≤ k)`). -/
theorem fptProg_eval_core {n₁ n₂ k tm oneSided : ℕ} {s : Memory.State}
    (h1 : s.mem 1 = n₁) (h2 : s.mem 2 = n₂) (h3 : s.mem 3 = k) (h4 : s.mem 4 = tm)
    (htriv : ¬(tm / 2 ≤ k)) :
    (Memory.spec 0).clientResult s (fptProg oneSided ()) =
      (Memory.spec 0).clientResult s
        (fptCore (((n₁, n₂), (k, tm)), (min k (n₁ + n₂), oneSided))) ∧
    memoryCost (fptProg oneSided ()) s =
      4 + memoryCost (fptCore (((n₁, n₂), (k, tm)), (min k (n₁ + n₂), oneSided))) s := by
  unfold fptProg
  rw [clientResult_bind_read, h1, clientResult_bind_read, h2,
    clientResult_bind_read, h3, clientResult_bind_read, h4, ite_eq_right htriv,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h1,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h2,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h3,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, h4,
    ite_eq_right htriv]
  by_cases hkn : k < n₁ + n₂
  · rw [ite_eq_left hkn, show min k (n₁ + n₂) = k by omega]; exact ⟨rfl, by omega⟩
  · rw [ite_eq_right hkn, show min k (n₁ + n₂) = n₁ + n₂ by omega]; exact ⟨rfl, by omega⟩

/-- Evaluation and cost decomposition of `fptCore` into Stage 1 (`alloc` + `reduceProg`) followed
by the Stage-2 branch. -/
theorem fptCore_eval_stage1 {n₁ n₂ k tm kCap oneSided : ℕ} {s : Memory.State} :
    let n := n₁ + n₂
    let sAl1 := (Memory.spec 0).clientState s (Memory.alloc (fptStage1Scratch n))
    let redRes := (Memory.spec 0).clientResult sAl1 (reduceProg ((n, tm), kCap))
    let sRed := (Memory.spec 0).clientState sAl1 (reduceProg ((n, tm), kCap))
    let fb := cisTop n tm
    let tail : Memory.Prog ℕ :=
      if redRes.2 = 0 then pure 1
      else if 6 * kCap < redRes.2 then pure 0
      else if redRes.1 ≤ n ∧ redRes.2 ≤ 6 * k ∧ 1 ≤ k ∧ 2 * k < tm then do
        let _ ← Memory.alloc (fptStage2Scratch redRes.2 k)
        let _ ← iterate buildCisTableStep (((n₁, n₂), (tm, k)), redRes.2) redRes.1 (0, 0)
        fillRange ((qAdjBase fb redRes.2 k, 0), redRes.2 * redRes.2)
        let _ ← iterate buildQAdjClassStep ((n, tm), (redRes.2, k)) redRes.1 0
        outerSearchProg (((fb, redRes.2), k), oneSided)
      else pure 0
    (Memory.spec 0).clientResult s (fptCore (((n₁, n₂), (k, tm)), (kCap, oneSided))) =
      (Memory.spec 0).clientResult sRed tail ∧
    memoryCost (fptCore (((n₁, n₂), (k, tm)), (kCap, oneSided))) s =
      1 + fptStage1Scratch n + memoryCost (reduceProg ((n, tm), kCap)) sAl1 +
        memoryCost tail sRed := by
  intro n sAl1 redRes sRed fb tail
  unfold fptCore; dsimp only [n, sAl1, redRes, sRed, fb, tail]
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind, clientResult_bind]
  · rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind']; omega

end Papers.arxiv_2505_05213
