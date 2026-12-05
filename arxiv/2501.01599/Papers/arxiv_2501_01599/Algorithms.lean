module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MainTheorem
public import Papers.arxiv_2501_01599.AlgorithmsTM2Part3
public import Papers.arxiv_2501_01599.AlgorithmsRecon
public import Papers.arxiv_2501_01599.AlgorithmsReconTM2Proofs

/-!
# Section 4: Algorithmic Complexity of Reconfiguration (`Fact 4.1`, `Lemma 4.2`, `Proposition 4.3`)

This module exports the Section 4 algorithmic complexity theorems for `"Reflexive Digraph
Reconfiguration by Orientation Strings"` (`arXiv:2501.01599`) strictly inside
`namespace Papers.arxiv_2501_01599`:

- `fact_4_1_primitive_root_complexity` (from `AlgorithmsGreedy.lean`): computing the primitive
  root `√D` and `r = n / s` via `O(n^{3/2})` comparisons (`periodSearchCandidates`).
- `lemma_4_2_streaming_complexity`, `lemma_4_2_part1_tm2`, `lemma_4_2_part2_tm2`, and
  `lemma_4_2_part3_tm2`: explicit `Turing.FinTM2` streaming machines for Parts (1)-(3) of
  `Lemma 4.2` (`\label{lem:Complexity}`, `main.tex:682-707`), running in `O(m)` steps and
  `O(log m)` auxiliary stack space.
- `proposition_4_3_recon_complexity`: exact `Recon(D)` decision equivalence across all `3 ≤ m`,
  strongly non-contractible `D`, and all winds `w ∈ ℤ` (covering the paper's `m > w * n` case,
  the exceptional symmetric-target directed-instance case, and the `m = w * n` boundary where
  `φ` reaches `ψ` iff `φ = ψ`), together with the explicit `Turing.FinTM2` machine `reconTM2 n y`
  running in `O(m)` time and `O(log m)` auxiliary space (`Proposition 4.3`, `main.tex:710-719`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Relation Turing

/-! ### Explicit `Turing.FinTM2` Bounds for `Lemma 4.2` Parts (1)-(3) -/

/-- **Lemma 4.2 Part (1) (`Turing.FinTM2`)**: `part1TM2 u` computes the maximal repeat `R` with
`u^R ≤* C` (in canonical LSB-first binary) in `O(m)` steps and `O(log m)` auxiliary stack
space. -/
theorem lemma_4_2_part1_tm2 {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym) :
    ∃ Ct Dt C_S : ℕ, ∀ (m : ℕ) (x : ZMod m → OrientationSym),
      TM2OutputsInTimeAndAuxSpace (part1TM2 u) (cycleStringList x)
        (some (encodeBinaryNat (greedyRepeatCount u (cycleStringList x) / s)))
        (Ct * m + Dt) (C_S * (Nat.log2 m + 1) + C_S) := by
  have hMulPos : ∀ instr ∈ (part1Spec u).prog, ∀ r c hc, instr = .mulConst r c hc → 0 < c := by
    intro instr hin r c hc h
    simp only [part1Spec_prog_def, List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl <;> cases h
  obtain ⟨Ct, Dt, Cs, Ds, h⟩ := streamSpec_outputsInTimeAndAuxSpace (part1Spec u) hMulPos
  refine ⟨Ct, Dt, max Cs Ds, fun m x ↦ ?_⟩
  have hm := h (cycleStringList x)
  rw [evalSpec_part1Spec, length_cycleStringList] at hm
  exact tm2OutputsInTimeAndAuxSpace_mono hm le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _))

/-- **Lemma 4.2 Part (2) (`Turing.FinTM2`)**: `part2TM2 y` computes `maxRepeatR x y` (in
canonical LSB-first binary) in `O(m)` steps and `O(log m)` auxiliary stack space. -/
theorem lemma_4_2_part2_tm2 {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    ∃ Ct Dt C_S : ℕ, ∀ (m : ℕ) [NeZero m] (x : ZMod m → OrientationSym),
      TM2OutputsInTimeAndAuxSpace (part2TM2 y) (cycleStringList x)
        (some (encodeBinaryNat (maxRepeatR x y)))
        (Ct * m + Dt) (C_S * (Nat.log2 m + 1) + C_S) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  have hMulPos : ∀ instr ∈ (part2Spec y).prog, ∀ r c hc, instr = .mulConst r c hc → 0 < c := by
    rw [part2Spec_def]
    dsimp only
    intro instr hin r c hc h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at hin
    rcases hin with (hin | ⟨i, hi⟩) | (rfl | rfl)
    · rw [hin] at h; cases h; decide
    · rw [part2MaxStep_def] at hi
      dsimp only at hi
      simp only [copyReg_def, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases h
    · cases h
    · cases h
  obtain ⟨Ct, Dt, Cs, Ds, h⟩ := streamSpec_outputsInTimeAndAuxSpace (part2Spec y) hMulPos
  refine ⟨Ct, Dt, max Cs Ds, fun m _ x ↦ ?_⟩
  have hm := h (cycleStringList x)
  have hmax := (lemma_4_2_streaming_complexity x y rootY rfl 0 0 0).2.1
  rw [evalSpec_part2Spec, ← hmax, length_cycleStringList] at hm
  exact tm2OutputsInTimeAndAuxSpace_mono hm le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _))

/-- **Lemma 4.2 Part (3) (`Turing.FinTM2`)**: `part3TM2 y (w * r)` outputs the binary encoding
`encodeShiftSet` of `{i : ZMod s | i ∈ shiftExtendSetWith x y w r}` in `O(m)` steps and
`O(log m)` auxiliary stack space. -/
theorem lemma_4_2_part3_tm2 {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (w r : ℕ) :
    let s := primitivePeriod y
    have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
    ∃ Ct Dt C_S : ℕ, ∀ (m : ℕ) [NeZero m] (x : ZMod m → OrientationSym),
      TM2OutputsInTimeAndAuxSpace (part3TM2 y (w * r)) (cycleStringList x)
        (some (encodeShiftSet (s := s) fun i ↦ decide (i ∈ shiftExtendSetWith x y w r)))
        (Ct * m + Dt) (C_S * (Nat.log2 m + 1) + C_S) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  have hMulPos : ∀ instr ∈ (part3Spec y (w * r)).prog, ∀ r' c hc,
      instr = .mulConst r' c hc → 0 < c := by
    intro instr hin r' c hc h
    rw [part3Spec_prog_def] at hin
    dsimp only at hin
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at hin
    rcases hin with (rfl | ⟨i, _, rfl⟩) | rfl <;> cases h
  obtain ⟨Ct, Dt, Cs, Ds, h⟩ := streamSpec_outputsInTimeAndAuxSpace (part3Spec y (w * r)) hMulPos
  refine ⟨Ct, Dt, max Cs Ds, fun m _ x ↦ ?_⟩
  have hm := h (cycleStringList x)
  rw [evalSpec_part3Spec, length_cycleStringList] at hm
  have heq : (fun i : ZMod s ↦ decide (w * r * s + 1 ≤
        greedyRepeatCount (shiftStr i rootY) (cycleStringList x))) =
      fun i : ZMod s ↦ decide (i ∈ shiftExtendSetWith x y w r) := by
    ext i
    exact (decide_eq_decide.mpr ((lemma_4_2_streaming_complexity x y rootY rfl 0 w r).2.2 i)).symm
  rw [heq] at hm
  exact tm2OutputsInTimeAndAuxSpace_mono hm le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _))

/-! ### `Proposition 4.3`: Linear-Time, Log-Space `Turing.FinTM2` Decider for `Recon(D)` -/

/-- **Proposition 4.3 (`\label{Complexity}`, `main.tex:710-719`)**:
For any fixed strongly non-contractible target cycle `D = reflexiveCycle n y` (`3 ≤ n`):
1. `decideRecon x y φ ψ = true` if and only if `φ` and `ψ` lie in the same connected component of
   `homGraph (reflexiveCycle m x) (reflexiveCycle n y)` across all `3 ≤ m`, all `x`, and all
   homomorphisms `φ, ψ` (covering wind `w = 0`, positive/negative winds `w ≠ 0` with `|w| * n < m`,
   the exceptional symmetric-target directed-instance case, and the boundary `m = |w| * n`).
2. The explicit `Turing.FinTM2` machine `reconTM2 n y` decides `decideRecon x y φ ψ` on input
   `reconInputList x φ ψ` (length `m`) in `O(m)` steps (`TM2OutputsInTime`) and `O(log m)`
   auxiliary stack length (`∑ k ≠ (reconTM2 n y).k₀, (c.stk k).length ≤ C_S * (Nat.log2 m + 1)`
   `+ C_S` at every step `t`). -/
theorem proposition_4_3_recon_complexity {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd)))) :
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ (x : ZMod m → OrientationSym)
      (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)),
        decideRecon x y φ ψ = true ↔
          (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable
            φ ψ) ∧
    (∃ Ct Dt C_S : ℕ, ∀ (m : ℕ) [NeZero m], 3 ≤ m →
      ∀ (x : ZMod m → OrientationSym)
        (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)),
        Nonempty (TM2OutputsInTime (reconTM2 n y) (reconInputList x φ ψ)
          (some [decideRecon x y φ ψ]) (Ct * m + Dt)) ∧
        ∀ t : ℕ, ∀ c : (reconTM2 n y).Cfg,
          (flip bind (reconTM2 n y).step)^[t]
            (some (initList (reconTM2 n y) (reconInputList x φ ψ))) = some c →
          let _ := (reconTM2 n y).kFin
          (Finset.univ.filter (· ≠ (reconTM2 n y).k₀)).sum (fun k ↦ (c.stk k).length) ≤
            C_S * (Nat.log2 m + 1) + C_S) := by
  refine ⟨fun m _ hm x φ ψ ↦ decideRecon_iff_reachable hm hn x y hnc φ ψ, ?_⟩
  have hMulPos : ∀ instr ∈ (reconSpec n y).prog, ∀ r c hc, instr = .mulConst r c hc → 0 < c := by
    rw [reconSpec_def]
    dsimp only
    intro instr hin r c hc h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at hin
    rcases hin with (((hin | ⟨i, hi⟩) | ⟨i, hi⟩) | rfl)
    · rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals cases h
      · decide
      · decide
    · rw [reconShiftCheckInstr_def] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> cases h
    · rw [reconShiftCheckInstr_def] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> cases h
    · cases h
  obtain ⟨Ct, Dt, Cs, Ds, h⟩ := streamSpec_outputsInTimeAndAuxSpace (reconSpec n y) hMulPos
  refine ⟨Ct, Dt, max Cs Ds, fun m _ hm x φ ψ ↦ ?_⟩
  have hbound := h (reconInputList x φ ψ)
  rw [evalSpec_reconSpec (by omega) hn x y φ ψ, length_reconInputList] at hbound
  have hmono := tm2OutputsInTimeAndAuxSpace_mono hbound le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left Cs Ds)) (le_max_right Cs Ds))
  exact ⟨hmono.1, fun t c hc ↦ hmono.2 t c hc⟩

end Papers.arxiv_2501_01599
