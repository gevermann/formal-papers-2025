module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Carlos Hoppen, João
   Lazzarin, Lucas Siviero Sibemberg, Fernando Colman Tura, "The minimum number of distinct
   eigenvalues of a threshold graph is at most $4$", arXiv:2505.13024,
   https://arxiv.org/abs/2505.13024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13024.SpectralReduction

/-!
# Iterated Threshold Reduction Sequence and Explicit Edge-Weight Formulas

This module formalizes Section 5 and the explicit edge-weight formulas of Section 6 of Allem,
Hoppen, Lazzarin, Sibemberg, and Tura, *The minimum number of distinct eigenvalues of a threshold
graph is at most 4* (`arXiv:2505.13024`): iterated vertex and inter-bag edge weights on global
`Fin r` coordinates (`SimpleGraph.reductionSeqVertexWeight`,
`SimpleGraph.reductionSeqInterWeight`), step matrices (`SimpleGraph.reductionSeqUnitMatrix`,
`SimpleGraph.reductionSeqBagMatrix`), peeled eigenvalues (`SimpleGraph.reductionStepEigenvalue`),
singleton (`r = 1`) spectra, the 4-point erratum disproof at `lam = 0`, the repaired `lam ≠ 0`
reduction-sequence existence (`SimpleGraph.exists_reductionSeq_of_one_lt`,
`SimpleGraph.exists_full_reductionSeq`, `SimpleGraph.fullReductionInterWeight`), terminal singleton
weights, backward-recurrence and closed-form edge weights, and a `6`-bag non-vacuity benchmark.

## Main declarations

* `SimpleGraph.reductionSeqInterWeight`, `SimpleGraph.reductionSeqVertexWeight`,
  `SimpleGraph.reductionSeqUnitMatrix`, `SimpleGraph.reductionSeqBagMatrix`,
  `SimpleGraph.reductionStepEigenvalue`, `SimpleGraph.charpoly_reductionSeqUnitMatrix_step`,
  `SimpleGraph.roots_charpoly_reductionSeqUnitMatrix_step`,
  `SimpleGraph.spectrum_reductionSeqUnitMatrix_step`,
  `SimpleGraph.reductionSeqUnitMatrix_succ_mem_symmPattern`
* `SimpleGraph.fourEigenUnitWeight_fin_one_zero`,
  `SimpleGraph.roots_charpoly_unitThresholdMatrix_fourEigenUnitWeight_fin_one`,
  `SimpleGraph.spectrum_unitThresholdMatrix_fourEigenUnitWeight_fin_one`,
  `SimpleGraph.roots_charpoly_uniformThresholdMatrix_fourEigenUnitWeight_fin_one`,
  `SimpleGraph.spectrum_uniformThresholdMatrix_fourEigenUnitWeight_fin_one`
* `SimpleGraph.not_exists_reductionSeq_at_lam_zero`, `SimpleGraph.erratum_reductionSeq_at_lam_zero`
* `SimpleGraph.completedUnitInterWeight`, `SimpleGraph.exists_reductionSeq_of_one_lt`,
  `SimpleGraph.exists_full_reductionSeq`, `SimpleGraph.fullReductionInterWeight`
* `SimpleGraph.reductionSeqVertexWeight_terminal_of_consec`,
  `SimpleGraph.reductionSeqVertexWeight_fullReduction_terminal`,
  `SimpleGraph.roots_charpoly_reductionSeqUnitMatrix_fullReduction_terminal`,
  `SimpleGraph.spectrum_reductionSeqUnitMatrix_fullReduction_terminal`,
  `SimpleGraph.roots_charpoly_unitThresholdMatrix_fullReduction`,
  `SimpleGraph.spectrum_unitThresholdMatrix_fullReduction_subset`
* `SimpleGraph.reductionSeqInterWeight_sub_eq_of_step`,
  `SimpleGraph.interWeight_eq_div_sqrt_two_pow_of_step`,
  `SimpleGraph.reductionSeqInterWeight_fullReduction_sub_eq`,
  `SimpleGraph.fullReductionInterWeight_eq_div_sqrt_two_pow`,
  `SimpleGraph.fullReductionInterWeight_zero_one`,
  `SimpleGraph.fullReductionInterWeight_zero_eq_one`,
  `SimpleGraph.exists_reductionSeq_sixBag_benchmark`

## Source correspondence

`main.tex`:
* Section 5 (`\label{sec:cons}`, `\label{sequence_of_graphs}`, `\label{itemi}`):
  `fourEigenUnitWeight_fin_one_zero`,
  `roots_charpoly_unitThresholdMatrix_fourEigenUnitWeight_fin_one`,
  `spectrum_unitThresholdMatrix_fourEigenUnitWeight_fin_one`,
  `roots_charpoly_uniformThresholdMatrix_fourEigenUnitWeight_fin_one`,
  `spectrum_uniformThresholdMatrix_fourEigenUnitWeight_fin_one`.
* Section 5 (`\label{sequence_of_graphs}`, `\label{itemii}`, `\label{itemiib}`, `\label{itemiic}`,
  `\label{itemiid}`, Footnote 2): `reductionSeqInterWeight`, `reductionSeqVertexWeight`,
  `reductionSeqUnitMatrix`, `reductionSeqBagMatrix`, `reductionStepEigenvalue`,
  `not_exists_reductionSeq_at_lam_zero`, `erratum_reductionSeq_at_lam_zero`,
  `completedUnitInterWeight`, `exists_reductionSeq_of_one_lt`, `exists_full_reductionSeq`,
  `fullReductionInterWeight`.
* Section 5 terminal weight remark (line 1190): `reductionSeqVertexWeight_terminal_of_consec`,
  `roots_charpoly_reductionSeqUnitMatrix_terminal_of_consec`,
  `spectrum_reductionSeqUnitMatrix_terminal_of_consec`,
  `reductionSeqVertexWeight_fullReduction_terminal`,
  `roots_charpoly_reductionSeqUnitMatrix_fullReduction_terminal`,
  `spectrum_reductionSeqUnitMatrix_fullReduction_terminal`.
* Section 6 (`\label{sec:alg}`, `\label{rec}`, `\label{edges0}`, `\label{edges1}`):
  `reductionSeqInterWeight_sub_eq_of_step`, `interWeight_eq_div_sqrt_two_pow_of_step`,
  `interWeight_zero_one_eq_of_step`, `interWeight_zero_eq_one_of_step`,
  `reductionSeqInterWeight_fullReduction_sub_eq`,
  `fullReductionInterWeight_eq_div_sqrt_two_pow`, `fullReductionInterWeight_zero_one`,
  `fullReductionInterWeight_zero_eq_one`.
* Benchmark (`6`-bag `(010101)` specialization): `exists_reductionSeq_sixBag_benchmark`.
-/

@[expose] public section

open Polynomial SimpleGraph

namespace Papers.arxiv_2505_13024

/-! ### 1. Iterated Unit-Bag Reduction Sequence Carriers and Single-Step Bridge -/

section IteratedReductionCarriers
variable {r : ℕ}

/-- Global `Fin r → Fin r → ℝ` inter-bag edge weights along the iterated unit-bag reduction
sequence: step `0` is `ε₁`, and step `k + 1` scales row `z` by `√2` when `z.val = k + 1`. -/
noncomputable def reductionSeqInterWeight (ε₁ : Fin r → Fin r → ℝ) : ℕ → Fin r → Fin r → ℝ
  | 0 => ε₁
  | k + 1 => fun z j ↦
    if z.val = k + 1 then Real.sqrt 2 * reductionSeqInterWeight ε₁ k z j
    else reductionSeqInterWeight ε₁ k z j

@[simp, grind =] theorem reductionSeqInterWeight_zero (ε₁ : Fin r → Fin r → ℝ) :
    reductionSeqInterWeight ε₁ 0 = ε₁ := rfl

theorem reductionSeqInterWeight_succ_def (ε₁ : Fin r → Fin r → ℝ) (k : ℕ) (z j : Fin r) :
    reductionSeqInterWeight ε₁ (k + 1) z j =
      if z.val = k + 1 then Real.sqrt 2 * reductionSeqInterWeight ε₁ k z j
      else reductionSeqInterWeight ε₁ k z j := rfl

@[simp, grind =] theorem reductionSeqInterWeight_succ_self (ε₁ : Fin r → Fin r → ℝ)
    {k : ℕ} (hk : k + 1 < r) (j : Fin r) :
    reductionSeqInterWeight ε₁ (k + 1) ⟨k + 1, hk⟩ j =
      Real.sqrt 2 * reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j := by
  simp [reductionSeqInterWeight_succ_def]

/-- Step `k + 1` leaves `reductionSeqInterWeight` unchanged on every row `z` with `z.val ≠ k + 1`.
-/
@[grind =] theorem reductionSeqInterWeight_succ_of_ne (ε₁ : Fin r → Fin r → ℝ) (k : ℕ)
    {z : Fin r} (hz : z.val ≠ k + 1) (j : Fin r) :
    reductionSeqInterWeight ε₁ (k + 1) z j = reductionSeqInterWeight ε₁ k z j := by
  simp [reductionSeqInterWeight_succ_def, hz]

/-- When `¬ (k + 1 < r)`, step `k + 1` leaves `reductionSeqInterWeight` unchanged. -/
theorem reductionSeqInterWeight_succ_of_not_lt (ε₁ : Fin r → Fin r → ℝ) {k : ℕ}
    (hk : ¬ (k + 1 < r)) :
    reductionSeqInterWeight ε₁ (k + 1) = reductionSeqInterWeight ε₁ k := by
  ext z j; exact reductionSeqInterWeight_succ_of_ne ε₁ k (by have := z.isLt; omega) j

/-- Closed-form evaluation of `reductionSeqInterWeight` at arbitrary `step`: each row `z` with
`1 ≤ z.val ≤ step` has been scaled once by `√2`, while all other rows equal `ε₁`. -/
theorem reductionSeqInterWeight_eq (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (z j : Fin r) :
    reductionSeqInterWeight ε₁ step z j =
      if 1 ≤ z.val ∧ z.val ≤ step then Real.sqrt 2 * ε₁ z j else ε₁ z j := by
  induction step with
  | zero => rw [reductionSeqInterWeight_zero]; symm; rw [ite_eq_right_iff]; rintro ⟨_, _⟩; omega
  | succ k ih =>
    rw [reductionSeqInterWeight_succ_def, ih]
    by_cases hz : z.val = k + 1
    · simp [hz]
    · have hiff : (1 ≤ z.val ∧ z.val ≤ k + 1) ↔ (1 ≤ z.val ∧ z.val ≤ k) := by omega
      simp [hz, hiff]

/-- For `step < z.val`, `reductionSeqInterWeight ε₁ step z j` has not yet scaled row `z`. -/
theorem reductionSeqInterWeight_eq_of_lt (ε₁ : Fin r → Fin r → ℝ) {step : ℕ} {z : Fin r}
    (h : step < z.val) (j : Fin r) :
    reductionSeqInterWeight ε₁ step z j = ε₁ z j := by
  rw [reductionSeqInterWeight_eq]; simp [show ¬ (z.val ≤ step) by omega]

/-- At row `z.val = 0`, `reductionSeqInterWeight ε₁ step z j` equals `ε₁ z j` at all steps. -/
theorem reductionSeqInterWeight_eq_of_val_zero (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) {z : Fin r}
    (hz : z.val = 0) (j : Fin r) :
    reductionSeqInterWeight ε₁ step z j = ε₁ z j := by
  rw [reductionSeqInterWeight_eq]; simp [hz]

/-- For `1 ≤ z.val ≤ step`, `reductionSeqInterWeight ε₁ step z j = √2 * ε₁ z j`. -/
theorem reductionSeqInterWeight_eq_of_le (ε₁ : Fin r → Fin r → ℝ) {step : ℕ} {z : Fin r}
    (hz1 : 1 ≤ z.val) (hzs : z.val ≤ step) (j : Fin r) :
    reductionSeqInterWeight ε₁ step z j = Real.sqrt 2 * ε₁ z j := by
  rw [reductionSeqInterWeight_eq]; simp [hz1, hzs]

/-- Global `Fin r → ℝ` vertex weights along the iterated unit-bag reduction sequence: step `0` is
`p₁`, and step `k + 1` updates vertex `k + 1` (when `k + 1 < r`) to `p_k k + ε_k k (k + 1)` on a
`⊗`-bag and `p_k k` otherwise, leaving all other vertices unchanged. -/
noncomputable def reductionSeqVertexWeight (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) : ℕ → Fin r → ℝ
  | 0 => p₁
  | k + 1 => fun z ↦
    if hz : z.val = k + 1 then
      let kFin : Fin r := ⟨k, by omega⟩
      reductionSeqVertexWeight startJoin p₁ ε₁ k kFin +
        if thresholdBagType startJoin (k + 1) then reductionSeqInterWeight ε₁ k kFin z else 0
    else reductionSeqVertexWeight startJoin p₁ ε₁ k z

@[simp, grind =] theorem reductionSeqVertexWeight_zero (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) : reductionSeqVertexWeight startJoin p₁ ε₁ 0 = p₁ := rfl

theorem reductionSeqVertexWeight_succ_def (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (k : ℕ) (z : Fin r) :
    reductionSeqVertexWeight startJoin p₁ ε₁ (k + 1) z =
      if hz : z.val = k + 1 then
        let kFin : Fin r := ⟨k, by omega⟩
        reductionSeqVertexWeight startJoin p₁ ε₁ k kFin +
          if thresholdBagType startJoin (k + 1) then reductionSeqInterWeight ε₁ k kFin z else 0
      else reductionSeqVertexWeight startJoin p₁ ε₁ k z := rfl

@[simp, grind =] theorem reductionSeqVertexWeight_succ_self (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) :
    reductionSeqVertexWeight startJoin p₁ ε₁ (k + 1) ⟨k + 1, hk⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ +
        if thresholdBagType startJoin (k + 1) then
          reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ else 0 := by
  simp [reductionSeqVertexWeight_succ_def]

/-- Step `k + 1` leaves `reductionSeqVertexWeight` unchanged at every vertex `z` with
`z.val ≠ k + 1`. -/
@[grind =] theorem reductionSeqVertexWeight_succ_of_ne (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (k : ℕ) {z : Fin r} (hz : z.val ≠ k + 1) :
    reductionSeqVertexWeight startJoin p₁ ε₁ (k + 1) z =
      reductionSeqVertexWeight startJoin p₁ ε₁ k z := by
  simp [reductionSeqVertexWeight_succ_def, hz]

/-- When `¬ (k + 1 < r)`, step `k + 1` leaves `reductionSeqVertexWeight` unchanged. -/
theorem reductionSeqVertexWeight_succ_of_not_lt (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : ¬ (k + 1 < r)) :
    reductionSeqVertexWeight startJoin p₁ ε₁ (k + 1) =
      reductionSeqVertexWeight startJoin p₁ ε₁ k := by
  ext z; exact reductionSeqVertexWeight_succ_of_ne startJoin p₁ ε₁ k (by have := z.isLt; omega)

/-- Every vertex `z` with `step < z.val` still carries its initial weight `p₁ z` at `step`. -/
theorem reductionSeqVertexWeight_eq_of_lt (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {step : ℕ} {z : Fin r} (h : step < z.val) :
    reductionSeqVertexWeight startJoin p₁ ε₁ step z = p₁ z := by
  induction step with
  | zero => rfl
  | succ k ih =>
    rw [reductionSeqVertexWeight_succ_of_ne startJoin p₁ ε₁ k (by omega)]
    exact ih (Nat.lt_of_succ_lt h)

/-- Unit-bag `(r - step) × (r - step)` threshold matrix `T_{step + 1}` on bags `{step, ..., r - 1}`.
-/
noncomputable def reductionSeqUnitMatrix (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    Matrix (Fin (r - step)) (Fin (r - step)) ℝ :=
  unitThresholdMatrix (thresholdBagType startJoin step)
    (fun t ↦ reductionSeqVertexWeight startJoin p₁ ε₁ step ⟨step + t.val, by omega⟩)
    (fun s t ↦ reductionSeqInterWeight ε₁ step ⟨step + s.val, by omega⟩ ⟨step + t.val, by omega⟩)

theorem reductionSeqUnitMatrix_def (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep =
      unitThresholdMatrix (thresholdBagType startJoin step)
        (fun t ↦ reductionSeqVertexWeight startJoin p₁ ε₁ step ⟨step + t.val, by omega⟩)
        (fun s t ↦
          reductionSeqInterWeight ε₁ step ⟨step + s.val, by omega⟩ ⟨step + t.val, by omega⟩) := rfl

@[simp, grind =] theorem reductionSeqUnitMatrix_zero (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (h0 : 0 ≤ r) :
    reductionSeqUnitMatrix startJoin p₁ ε₁ 0 h0 = unitThresholdMatrix startJoin p₁ ε₁ := by
  rw [reductionSeqUnitMatrix_def]; congr <;> (ext; simp)

@[simp, grind =] theorem reductionSeqUnitMatrix_apply_self (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) (t : Fin (r - step)) :
    reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep t t =
      reductionSeqVertexWeight startJoin p₁ ε₁ step ⟨step + t.val, by omega⟩ := by
  simp [reductionSeqUnitMatrix_def]

@[grind =] theorem reductionSeqUnitMatrix_apply_of_lt (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) {s t : Fin (r - step)} (hst : s < t) :
    reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep s t =
      if thresholdBagType (thresholdBagType startJoin step) t.val then
        reductionSeqInterWeight ε₁ step ⟨step + s.val, by omega⟩ ⟨step + t.val, by omega⟩
      else 0 := by
  rw [reductionSeqUnitMatrix_def, unitThresholdMatrix_apply_of_lt _ _ _ hst]

/-- Bag-representation matrix of `T_{step + 1}` on
`thresholdBagGraph (thresholdBagType startJoin step) (fun _ : Fin (r - step) ↦ 1)`. -/
noncomputable def reductionSeqBagMatrix (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    Matrix (Σ _ : Fin (r - step), Fin 1) (Σ _ : Fin (r - step), Fin 1) ℝ :=
  uniformThresholdMatrix (thresholdBagType startJoin step) (fun _ : Fin (r - step) ↦ 1)
    (fun t ↦ reductionSeqVertexWeight startJoin p₁ ε₁ step ⟨step + t.val, by omega⟩) 0
    (fun s t ↦ reductionSeqInterWeight ε₁ step ⟨step + s.val, by omega⟩ ⟨step + t.val, by omega⟩)

theorem reductionSeqBagMatrix_def (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    reductionSeqBagMatrix startJoin p₁ ε₁ step hstep =
      uniformThresholdMatrix (thresholdBagType startJoin step) (fun _ : Fin (r - step) ↦ 1)
        (fun t ↦ reductionSeqVertexWeight startJoin p₁ ε₁ step ⟨step + t.val, by omega⟩) 0
        (fun s t ↦
          reductionSeqInterWeight ε₁ step ⟨step + s.val, by omega⟩ ⟨step + t.val, by omega⟩) := rfl

@[simp, grind =] theorem reductionSeqBagMatrix_zero (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (h0 : 0 ≤ r) :
    reductionSeqBagMatrix startJoin p₁ ε₁ 0 h0 =
      uniformThresholdMatrix startJoin (fun _ : Fin r ↦ 1) p₁ 0 ε₁ := by
  rw [reductionSeqBagMatrix_def]; congr <;> (ext; simp)

@[simp] theorem charpoly_reductionSeqBagMatrix (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    (reductionSeqBagMatrix startJoin p₁ ε₁ step hstep).charpoly =
      (reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep).charpoly := by
  rw [reductionSeqBagMatrix_def, reductionSeqUnitMatrix_def, charpoly_uniformThresholdMatrix_one]

/-- Root-multiset equality between `reductionSeqBagMatrix` and `reductionSeqUnitMatrix`. -/
theorem roots_charpoly_reductionSeqBagMatrix (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    (reductionSeqBagMatrix startJoin p₁ ε₁ step hstep).charpoly.roots =
      (reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep).charpoly.roots := by
  rw [charpoly_reductionSeqBagMatrix]

@[simp] theorem spectrum_reductionSeqBagMatrix (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) (step : ℕ) (hstep : step ≤ r) :
    spectrum ℝ (reductionSeqBagMatrix startJoin p₁ ε₁ step hstep).mulVecLin =
      spectrum ℝ (reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep).mulVecLin := by
  rw [reductionSeqBagMatrix_def, reductionSeqUnitMatrix_def, spectrum_uniformThresholdMatrix_one]

/-- Pattern-membership equivalence between `reductionSeqBagMatrix` and `reductionSeqUnitMatrix`. -/
@[grind =] theorem reductionSeqBagMatrix_mem_symmPattern_iff {startJoin : Bool} {p₁ : Fin r → ℝ}
    {ε₁ : Fin r → Fin r → ℝ} {step : ℕ} {hstep : step ≤ r} :
    reductionSeqBagMatrix startJoin p₁ ε₁ step hstep ∈
        (thresholdBagGraph (thresholdBagType startJoin step)
          (fun _ : Fin (r - step) ↦ 1)).symmPattern ℝ ↔
      reductionSeqUnitMatrix startJoin p₁ ε₁ step hstep ∈
        (thresholdSeqGraph (fun t : Fin (r - step) ↦
          thresholdBagType (thresholdBagType startJoin step) t.val)).symmPattern ℝ := by
  rw [reductionSeqBagMatrix_def, reductionSeqUnitMatrix_def,
    uniformThresholdMatrix_one_mem_symmPattern_iff]

/-- Eigenvalue `x_{k+1}` peeled off at `0`-indexed reduction step `k`: `0` when
`(k + 1) % 4 = 0`, `-lam` when `(k + 1) % 4 = 1`, `lam` when `(k + 1) % 4 = 2`, and `2 * lam`
when `(k + 1) % 4 = 3`. -/
def reductionStepEigenvalue (lam : ℝ) (k : ℕ) : ℝ :=
  if (k + 1) % 4 = 0 then 0
  else if (k + 1) % 4 = 1 then -lam
  else if (k + 1) % 4 = 2 then lam else 2 * lam

theorem reductionStepEigenvalue_def (lam : ℝ) (k : ℕ) :
    reductionStepEigenvalue lam k =
      if (k + 1) % 4 = 0 then 0 else if (k + 1) % 4 = 1 then -lam
      else if (k + 1) % 4 = 2 then lam else 2 * lam := rfl

@[simp, grind =] theorem reductionStepEigenvalue_apply (lam : ℝ) (k : ℕ) :
    reductionStepEigenvalue lam k =
      if (k + 1) % 4 = 0 then 0 else if (k + 1) % 4 = 1 then -lam
      else if (k + 1) % 4 = 2 then lam else 2 * lam := rfl

private lemma thresholdBagType_iterated (startJoin : Bool) (step n : ℕ) :
    thresholdBagType (thresholdBagType startJoin step) n = thresholdBagType startJoin (step + n) :=
  by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [thresholdBagType_succ, ih, show step + (n + 1) = (step + n) + 1 by omega,
      thresholdBagType_succ]

private def reductionSeqGraphFinCongr {n₁ n₂ : ℕ} (h : n₁ = n₂) (b : ℕ → Bool) :
    thresholdSeqGraph (fun i : Fin n₁ ↦ b i.val) ≃g
      thresholdSeqGraph (fun i : Fin n₂ ↦ b i.val) where
  toEquiv := finCongr h
  map_rel_iff' {u v} := by subst h; rfl

private lemma reindex_reductionSeqUnitMatrix_curr (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} :
    (reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀).reindex
        (finCongr (show r - k = (r - (k + 2)) + 2 by omega))
        (finCongr (show r - k = (r - (k + 2)) + 2 by omega)) =
      unitThresholdMatrix (thresholdBagType startJoin k)
        (fun x : Fin ((r - (k + 2)) + 2) ↦
          reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + x.val, by omega⟩)
        (fun x y : Fin ((r - (k + 2)) + 2) ↦
          reductionSeqInterWeight ε₁ k ⟨k + x.val, by omega⟩ ⟨k + y.val, by omega⟩) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    reductionSeqUnitMatrix_def, unitThresholdMatrix_def, Matrix.of_apply, Fin.ext_iff,
    Fin.lt_def, Fin.val_cast]

private lemma reindex_reductionSeqUnitMatrix_next (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₁ : k + 1 ≤ r} :
    (reductionSeqUnitMatrix startJoin p₁ ε₁ (k + 1) hk₁).reindex
        (finCongr (show r - (k + 1) = (r - (k + 2)) + 1 by omega))
        (finCongr (show r - (k + 1) = (r - (k + 2)) + 1 by omega)) =
      unitThresholdMatrix (!thresholdBagType startJoin k)
        (stepUnitVertexWeight (thresholdBagType startJoin k)
          (fun x : Fin ((r - (k + 2)) + 2) ↦
            reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + x.val, by omega⟩)
          (fun x y : Fin ((r - (k + 2)) + 2) ↦
            reductionSeqInterWeight ε₁ k ⟨k + x.val, by omega⟩ ⟨k + y.val, by omega⟩))
        (stepUnitInterWeight (fun x y : Fin ((r - (k + 2)) + 2) ↦
          reductionSeqInterWeight ε₁ k ⟨k + x.val, by omega⟩ ⟨k + y.val, by omega⟩)) := by
  let d := r - (k + 2)
  let pSub : Fin (d + 2) → ℝ :=
    fun x ↦ reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + x.val, by omega⟩
  let εSub : Fin (d + 2) → Fin (d + 2) → ℝ :=
    fun x y ↦ reductionSeqInterWeight ε₁ k ⟨k + x.val, by omega⟩ ⟨k + y.val, by omega⟩
  have hflag : thresholdBagType startJoin (k + 1) = !thresholdBagType startJoin k :=
    thresholdBagType_succ startJoin k
  have hp_eq : (fun u : Fin (d + 1) ↦
        reductionSeqVertexWeight startJoin p₁ ε₁ (k + 1) ⟨(k + 1) + u.val, by omega⟩) =
      stepUnitVertexWeight (thresholdBagType startJoin k) pSub εSub := by
    ext u; refine Fin.cases ?_ (fun s ↦ ?_) u
    · simp only [Fin.val_zero, add_zero, stepUnitVertexWeight_zero, effectiveFirstEdgeWeight_def,
        thresholdBagType_iterated, reductionSeqVertexWeight_succ_self startJoin p₁ ε₁ hk]
      rfl
    · simp only [Fin.val_succ, stepUnitVertexWeight_succ, pSub]
      rw [reductionSeqVertexWeight_succ_of_ne startJoin p₁ ε₁ k (by dsimp; omega)]
      exact congrArg _ (Fin.ext (by dsimp; omega))
  have hε_lt : ∀ {u v : Fin (d + 1)}, u < v →
      reductionSeqInterWeight ε₁ (k + 1) ⟨(k + 1) + u.val, by omega⟩ ⟨(k + 1) + v.val, by omega⟩ =
        stepUnitInterWeight εSub u v := by
    intro u v huv; revert huv
    refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero u)) (fun t huv ↦ ?_) v
    revert huv; refine Fin.cases (fun _ ↦ ?_) (fun s _ ↦ ?_) u
    · simp only [Fin.val_zero, add_zero, Fin.val_succ, stepUnitInterWeight_zero_succ, εSub]
      rw [reductionSeqInterWeight_succ_self ε₁ hk]
      exact congrArg (Real.sqrt 2 * ·) (congrArg _ (Fin.ext (by dsimp; omega)))
    · simp only [Fin.val_succ, stepUnitInterWeight_succ_succ, εSub]
      rw [reductionSeqInterWeight_succ_of_ne ε₁ k (by dsimp; omega)]
      exact congrArg₂ _ (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    reductionSeqUnitMatrix_def, hflag]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have huv' : (Fin.cast (by omega) u : Fin (r - (k + 1))) < Fin.cast (by omega) v := huv
    rw [unitThresholdMatrix_apply_of_lt _ _ _ huv', unitThresholdMatrix_apply_of_lt _ _ _ huv]
    simp only [Fin.val_cast]
    exact congrArg (if thresholdBagType (!thresholdBagType startJoin k) v.val then · else 0)
      (hε_lt huv)
  · simp only [unitThresholdMatrix_apply_self]; exact congrFun hp_eq u
  · have hvu' : (Fin.cast (by omega) v : Fin (r - (k + 1))) < Fin.cast (by omega) u := hvu
    rw [unitThresholdMatrix_apply_of_gt _ _ _ hvu', unitThresholdMatrix_apply_of_gt _ _ _ hvu]
    simp only [Fin.val_cast]
    exact congrArg (if thresholdBagType (!thresholdBagType startJoin k) u.val then · else 0)
      (hε_lt hvu)

/-- **Single-step characteristic polynomial reduction along `reductionSeqUnitMatrix`**. -/
theorem charpoly_reductionSeqUnitMatrix_step (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hp : reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 1, hk⟩)
    (hε : ∀ j : Fin r, k + 1 < j.val → thresholdBagType startJoin j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j) :
    (reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀).charpoly =
      (reductionSeqUnitMatrix startJoin p₁ ε₁ (k + 1) hk₁).charpoly *
        (Polynomial.X - Polynomial.C
          (reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ -
            if thresholdBagType startJoin (k + 1) then
              reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ else 0)) := by
  have h1 : r - k = (r - (k + 2)) + 2 := by omega
  have h2 : r - (k + 1) = (r - (k + 2)) + 1 := by omega
  rw [← Matrix.charpoly_reindex (finCongr h1) (reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀),
    ← Matrix.charpoly_reindex (finCongr h2) (reductionSeqUnitMatrix startJoin p₁ ε₁ (k + 1) hk₁),
    reindex_reductionSeqUnitMatrix_curr startJoin p₁ ε₁ hk,
    reindex_reductionSeqUnitMatrix_next startJoin p₁ ε₁ hk]
  have hv0 : (0 : Fin ((r - (k + 2)) + 2)).val = 0 := rfl
  have hv1 : (1 : Fin ((r - (k + 2)) + 2)).val = 1 := rfl
  have hp' : reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 0, by omega⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 1, by omega⟩ := by simpa using hp
  have hε' : ∀ y : Fin ((r - (k + 2)) + 2), 1 < y.val →
      thresholdBagType (thresholdBagType startJoin k) y.val = true →
      reductionSeqInterWeight ε₁ k ⟨k + 0, by omega⟩ ⟨k + y.val, by omega⟩ =
        reductionSeqInterWeight ε₁ k ⟨k + 1, by omega⟩ ⟨k + y.val, by omega⟩ := by
    intro y hy hbag; rw [thresholdBagType_iterated] at hbag
    have hy' : k + 1 < (⟨k + y.val, by omega⟩ : Fin r).val := by dsimp; omega
    simpa using hε ⟨k + y.val, by omega⟩ hy' hbag
  rw [charpoly_unitThresholdMatrix_step (thresholdBagType startJoin k) hp' hε']
  simp only [effectiveFirstEdgeWeight_def, thresholdBagType_iterated, hv0, hv1, add_zero]

/-- **Single-step root-multiset reduction along `reductionSeqUnitMatrix`**. -/
theorem roots_charpoly_reductionSeqUnitMatrix_step (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hp : reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 1, hk⟩)
    (hε : ∀ j : Fin r, k + 1 < j.val → thresholdBagType startJoin j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j) :
    (reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀).charpoly.roots =
      (reductionSeqUnitMatrix startJoin p₁ ε₁ (k + 1) hk₁).charpoly.roots +
        {reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ -
          if thresholdBagType startJoin (k + 1) then
            reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ else 0} := by
  rw [charpoly_reductionSeqUnitMatrix_step startJoin p₁ ε₁ hk hp hε,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Polynomial.monic_X_sub_C _).ne_zero),
    Polynomial.roots_X_sub_C]

/-- **Single-step operator-spectrum reduction along `reductionSeqUnitMatrix`**. -/
theorem spectrum_reductionSeqUnitMatrix_step (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hp : reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 1, hk⟩)
    (hε : ∀ j : Fin r, k + 1 < j.val → thresholdBagType startJoin j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j) :
    spectrum ℝ (reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀).mulVecLin =
      insert (reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ -
          if thresholdBagType startJoin (k + 1) then
            reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ else 0)
        (spectrum ℝ (reductionSeqUnitMatrix startJoin p₁ ε₁ (k + 1) hk₁).mulVecLin) := by
  ext μ
  rw [Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_reductionSeqUnitMatrix_step startJoin p₁ ε₁ hk (hk₁ := hk₁) hp hε]
  simp [Matrix.mem_spectrum_real_mulVecLin_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    sub_eq_zero, or_comm]

/-- Pattern preservation from step `k` to step `k + 1` on `reductionSeqUnitMatrix`. -/
theorem reductionSeqUnitMatrix_succ_mem_symmPattern {startJoin : Bool} {p₁ : Fin r → ℝ}
    {ε₁ : Fin r → Fin r → ℝ} {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hM : reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀ ∈
      (thresholdSeqGraph (fun t : Fin (r - k) ↦
        thresholdBagType (thresholdBagType startJoin k) t.val)).symmPattern ℝ) :
    reductionSeqUnitMatrix startJoin p₁ ε₁ (k + 1) hk₁ ∈
      (thresholdSeqGraph (fun t : Fin (r - (k + 1)) ↦
        thresholdBagType (thresholdBagType startJoin (k + 1)) t.val)).symmPattern ℝ := by
  have h1 : r - k = (r - (k + 2)) + 2 := by omega
  have h2 : r - (k + 1) = (r - (k + 2)) + 1 := by omega
  let e₁ := reductionSeqGraphFinCongr h1 (thresholdBagType (thresholdBagType startJoin k))
  let e₂ := reductionSeqGraphFinCongr h2 (thresholdBagType (thresholdBagType startJoin (k + 1)))
  have hM' : (reductionSeqUnitMatrix startJoin p₁ ε₁ k hk₀).reindex e₁.toEquiv e₁.toEquiv ∈
      (thresholdSeqGraph (fun t : Fin ((r - (k + 2)) + 2) ↦
        thresholdBagType (thresholdBagType startJoin k) t.val)).symmPattern ℝ :=
    (reindex_mem_symmPattern_iff ℝ e₁).mpr hM
  rw [show e₁.toEquiv = finCongr h1 from rfl,
    reindex_reductionSeqUnitMatrix_curr startJoin p₁ ε₁ hk] at hM'
  have hstep := stepUnitThresholdMatrix_mem_symmPattern hM'
  rw [← reindex_reductionSeqUnitMatrix_next startJoin p₁ ε₁ hk (hk₁ := hk₁),
    show (!thresholdBagType startJoin k) = thresholdBagType startJoin (k + 1) from
      (thresholdBagType_succ startJoin k).symm] at hstep
  exact (reindex_mem_symmPattern_iff ℝ e₂).mp hstep

/-- Bag-representation root-multiset step reduction along `reductionSeqBagMatrix`. -/
theorem roots_charpoly_reductionSeqBagMatrix_step (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hp : reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 1, hk⟩)
    (hε : ∀ j : Fin r, k + 1 < j.val → thresholdBagType startJoin j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j) :
    (reductionSeqBagMatrix startJoin p₁ ε₁ k hk₀).charpoly.roots =
      (reductionSeqBagMatrix startJoin p₁ ε₁ (k + 1) hk₁).charpoly.roots +
        {reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ -
          if thresholdBagType startJoin (k + 1) then
            reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ else 0} := by
  rw [roots_charpoly_reductionSeqBagMatrix, roots_charpoly_reductionSeqBagMatrix]
  exact roots_charpoly_reductionSeqUnitMatrix_step startJoin p₁ ε₁ hk hp hε

/-- Bag-representation operator-spectrum step reduction along `reductionSeqBagMatrix`. -/
theorem spectrum_reductionSeqBagMatrix_step (startJoin : Bool) (p₁ : Fin r → ℝ)
    (ε₁ : Fin r → Fin r → ℝ) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hp : reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ =
      reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k + 1, hk⟩)
    (hε : ∀ j : Fin r, k + 1 < j.val → thresholdBagType startJoin j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j) :
    spectrum ℝ (reductionSeqBagMatrix startJoin p₁ ε₁ k hk₀).mulVecLin =
      insert (reductionSeqVertexWeight startJoin p₁ ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ -
          if thresholdBagType startJoin (k + 1) then
            reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ else 0)
        (spectrum ℝ (reductionSeqBagMatrix startJoin p₁ ε₁ (k + 1) hk₁).mulVecLin) := by
  rw [spectrum_reductionSeqBagMatrix, spectrum_reductionSeqBagMatrix]
  exact spectrum_reductionSeqUnitMatrix_step startJoin p₁ ε₁ hk hp hε

/-- Pattern preservation from step `k` to step `k + 1` on `reductionSeqBagMatrix`. -/
theorem reductionSeqBagMatrix_succ_mem_symmPattern {startJoin : Bool} {p₁ : Fin r → ℝ}
    {ε₁ : Fin r → Fin r → ℝ} {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r}
    (hM : reductionSeqBagMatrix startJoin p₁ ε₁ k hk₀ ∈
      (thresholdBagGraph (thresholdBagType startJoin k)
        (fun _ : Fin (r - k) ↦ 1)).symmPattern ℝ) :
    reductionSeqBagMatrix startJoin p₁ ε₁ (k + 1) hk₁ ∈
      (thresholdBagGraph (thresholdBagType startJoin (k + 1))
        (fun _ : Fin (r - (k + 1)) ↦ 1)).symmPattern ℝ := by
  rw [reductionSeqBagMatrix_mem_symmPattern_iff] at hM ⊢
  exact reductionSeqUnitMatrix_succ_mem_symmPattern hk hM

end IteratedReductionCarriers

/-! ### 2. Singleton Unit-Bag Spectrum (`r = 1`) -/

section SingletonReduction

/-- On `Fin 1`, the initial mod-`4` singleton weight `fourEigenUnitWeight lam 0` equals `0`. -/
theorem fourEigenUnitWeight_fin_one_zero (lam : ℝ) :
    fourEigenUnitWeight (r := 1) lam 0 = 0 := by simp

/-- For `r = 1`, `unitThresholdMatrix false (fourEigenUnitWeight lam) ε₁` has root multiset `{0}`.
-/
theorem roots_charpoly_unitThresholdMatrix_fourEigenUnitWeight_fin_one (lam : ℝ)
    (ε₁ : Fin 1 → Fin 1 → ℝ) :
    (unitThresholdMatrix false (fourEigenUnitWeight (r := 1) lam) ε₁).charpoly.roots = {0} := by
  have hdiag : unitThresholdMatrix false (fourEigenUnitWeight (r := 1) lam) ε₁ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag, Matrix.charpoly_diagonal]; simp

/-- For `r = 1`, `unitThresholdMatrix false (fourEigenUnitWeight lam) ε₁` has real spectrum `{0}`.
-/
theorem spectrum_unitThresholdMatrix_fourEigenUnitWeight_fin_one (lam : ℝ)
    (ε₁ : Fin 1 → Fin 1 → ℝ) :
    spectrum ℝ (unitThresholdMatrix false (fourEigenUnitWeight (r := 1) lam) ε₁).mulVecLin =
      {0} := by
  ext μ; rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_unitThresholdMatrix_fourEigenUnitWeight_fin_one]; simp

/-- Bag-representation root-multiset counterpart on `Fin 1`. -/
theorem roots_charpoly_uniformThresholdMatrix_fourEigenUnitWeight_fin_one (lam : ℝ)
    (ε₁ : Fin 1 → Fin 1 → ℝ) :
    (uniformThresholdMatrix false (fun _ : Fin 1 ↦ 1)
      (fourEigenUnitWeight lam) 0 ε₁).charpoly.roots = {0} := by
  rw [roots_charpoly_uniformThresholdMatrix_one]
  exact roots_charpoly_unitThresholdMatrix_fourEigenUnitWeight_fin_one lam ε₁

/-- Bag-representation operator-spectrum counterpart on `Fin 1`. -/
theorem spectrum_uniformThresholdMatrix_fourEigenUnitWeight_fin_one (lam : ℝ)
    (ε₁ : Fin 1 → Fin 1 → ℝ) :
    spectrum ℝ (uniformThresholdMatrix false (fun _ : Fin 1 ↦ 1)
      (fourEigenUnitWeight lam) 0 ε₁).mulVecLin = {0} := by
  rw [spectrum_uniformThresholdMatrix_one]
  exact spectrum_unitThresholdMatrix_fourEigenUnitWeight_fin_one lam ε₁

end SingletonReduction

/-! ### 3. Erratum Disproof at `lam = 0` (`r = 2`, `m = 1`) -/

section ZeroEigenvalueErratum

/-- **Erratum disproof (`lam = 0`, `r = 2`, `m = 1`)**: no `ε₁ : Fin 2 → Fin 2 → ℝ` simultaneously
places `T₁` in the symmetric pattern of `(01)` (`ε₁ 0 1 ≠ 0`) and satisfies `ε^{(1)}_{1, 2} = 0`. -/
theorem not_exists_reductionSeq_at_lam_zero :
    ¬ ∃ ε₁ : Fin 2 → Fin 2 → ℝ,
      unitThresholdMatrix false (fourEigenUnitWeight 0) ε₁ ∈
        (thresholdSeqGraph (fun t : Fin 2 ↦ thresholdBagType false t.val)).symmPattern ℝ ∧
      (∀ q ∈ ({0, 2} : Set ℕ), (0 + 2) % 4 = q →
        reductionSeqInterWeight ε₁ 0 0 1 = ((q : ℝ) - 1) * 0) := by
  rintro ⟨ε₁, hpat, hconsec⟩
  exact unitThresholdMatrix_mem_symmPattern_iff.mp hpat 0 1 (by decide) (by decide)
    (by simpa using hconsec 2 (by simp) rfl)

/-- **Complete 4-point erratum certificate at `r = 2`, `m = 1`, `lam = 0`**: all non-`lam ≠ 0`
hypotheses hold while the full sequence conclusion on `reductionSeqBagMatrix` fails. -/
theorem erratum_reductionSeq_at_lam_zero :
    (1 < (2 : ℕ)) ∧ (1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 2) ∧
      (∀ l j : Fin 2, 1 ≤ l.val → l < j → thresholdBagType false j.val = true → (1 : ℝ) ≠ 0) ∧
      ¬ ∃ ε₁ : Fin 2 → Fin 2 → ℝ,
        (∀ s (hs : s ≤ 1),
          reductionSeqBagMatrix false (fourEigenUnitWeight 0) ε₁ s (by omega) ∈
            (thresholdBagGraph (thresholdBagType false s)
              (fun _ : Fin (2 - s) ↦ 1)).symmPattern ℝ) ∧
        (∀ k (hk : k < 1), ∀ q ∈ ({0, 2} : Set ℕ), (k + 2) % 4 = q →
          reductionSeqInterWeight ε₁ k ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = ((q : ℝ) - 1) * 0) := by
  refine ⟨by decide, ⟨by decide, by decide⟩, fun l j hl hlj _ ↦ by omega, ?_⟩
  rintro ⟨ε₁, hbag, hconsec⟩
  refine not_exists_reductionSeq_at_lam_zero ⟨ε₁, ?_, fun q hq hmod ↦ ?_⟩
  · have h0 := hbag 0 (Nat.zero_le 1)
    rw [reductionSeqBagMatrix_mem_symmPattern_iff, reductionSeqUnitMatrix_zero] at h0
    simpa using h0
  · exact hconsec 0 Nat.zero_lt_one q hq hmod

end ZeroEigenvalueErratum

/-! ### 4. Repaired Reduction Sequence Existence (`lam ≠ 0`) and Full Specialization -/

section ReductionSequenceExistence
variable {r : ℕ}

/-- Explicit closed-form completion of unprocessed `⊗`-edge weights `εFuture` (`m ≤ l.val`) to all
pairs `(l, j)` on `Fin r`, solving the `m`-step backward constraints in closed form. -/
noncomputable def completedUnitInterWeight (lam : ℝ) (m : ℕ) (hm_lt : m < r)
    (εFuture : Fin r → Fin r → ℝ) (l j : Fin r) : ℝ :=
  if l < j ∧ thresholdBagType false j.val = true then
    if m ≤ l.val then εFuture l j
    else if j.val ≤ m then
      (if j.val % 4 = 1 then lam else -lam) / Real.sqrt 2 ^ (j.val - max l.val 1)
    else εFuture ⟨m, hm_lt⟩ j / Real.sqrt 2 ^ (m - max l.val 1)
  else 0

theorem completedUnitInterWeight_def (lam : ℝ) (m : ℕ) (hm_lt : m < r)
    (εFuture : Fin r → Fin r → ℝ) (l j : Fin r) :
    completedUnitInterWeight lam m hm_lt εFuture l j =
      if l < j ∧ thresholdBagType false j.val = true then
        if m ≤ l.val then εFuture l j
        else if j.val ≤ m then
          (if j.val % 4 = 1 then lam else -lam) / Real.sqrt 2 ^ (j.val - max l.val 1)
        else εFuture ⟨m, hm_lt⟩ j / Real.sqrt 2 ^ (m - max l.val 1)
      else 0 := rfl

/-- `completedUnitInterWeight` vanishes whenever the target bag `j` has `∪` type. -/
@[grind =] theorem completedUnitInterWeight_eq_zero_of_bagType_false (lam : ℝ) (m : ℕ)
    (hm_lt : m < r) (εFuture : Fin r → Fin r → ℝ) (l : Fin r) {j : Fin r}
    (hbag : thresholdBagType false j.val = false) :
    completedUnitInterWeight lam m hm_lt εFuture l j = 0 := by
  simp [completedUnitInterWeight_def, hbag]

/-- On unprocessed `⊗`-edges (`m ≤ l.val`, `l < j`), `completedUnitInterWeight` agrees with
`εFuture`. -/
@[grind =] theorem completedUnitInterWeight_of_ge (lam : ℝ) (m : ℕ) (hm_lt : m < r)
    (εFuture : Fin r → Fin r → ℝ) {l j : Fin r} (hl : m ≤ l.val) (hlj : l < j)
    (hbag : thresholdBagType false j.val = true) :
    completedUnitInterWeight lam m hm_lt εFuture l j = εFuture l j := by
  simp [completedUnitInterWeight_def, hlj, hbag, hl]

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma mul_div_sqrt_two_pow_succ (x : ℝ) (n : ℕ) :
    Real.sqrt 2 * (x / Real.sqrt 2 ^ (n + 1)) = x / Real.sqrt 2 ^ n := by
  rw [pow_succ, ← div_div, mul_comm, div_mul_cancel₀ _ sqrt_two_ne_zero]

private lemma completedUnitInterWeight_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {m : ℕ}
    (hm_lt : m < r) {εFuture : Fin r → Fin r → ℝ}
    (hFuture : ∀ l j : Fin r, m ≤ l.val → l < j → thresholdBagType false j.val = true →
      εFuture l j ≠ 0)
    {l j : Fin r} (hlj : l < j) (hbag : thresholdBagType false j.val = true) :
    completedUnitInterWeight lam m hm_lt εFuture l j ≠ 0 := by
  simp only [completedUnitInterWeight_def, hlj, hbag, and_self, ↓reduceIte]
  split_ifs with hl hjm hmod
  · exact hFuture l j hl hlj hbag
  · exact div_ne_zero hlam (pow_ne_zero _ sqrt_two_ne_zero)
  · exact div_ne_zero (neg_ne_zero.mpr hlam) (pow_ne_zero _ sqrt_two_ne_zero)
  · exact div_ne_zero (hFuture ⟨m, hm_lt⟩ j le_rfl (Fin.mk_lt_of_lt_val (by omega)) hbag)
      (pow_ne_zero _ sqrt_two_ne_zero)

private lemma completedUnitInterWeight_mem_symmPattern {lam : ℝ} (hlam : lam ≠ 0) {m : ℕ}
    (hm_lt : m < r) {εFuture : Fin r → Fin r → ℝ}
    (hFuture : ∀ l j : Fin r, m ≤ l.val → l < j → thresholdBagType false j.val = true →
      εFuture l j ≠ 0)
    (p₁ : Fin r → ℝ) (s : ℕ) (hs : s ≤ r) :
    reductionSeqUnitMatrix false p₁ (completedUnitInterWeight lam m hm_lt εFuture) s hs ∈
      (thresholdSeqGraph (fun t : Fin (r - s) ↦
        thresholdBagType (thresholdBagType false s) t.val)).symmPattern ℝ := by
  rw [reductionSeqUnitMatrix_def, unitThresholdMatrix_mem_symmPattern_iff]
  intro u v huv hbag; rw [thresholdBagType_iterated] at hbag
  let l : Fin r := ⟨s + u.val, by omega⟩
  let j : Fin r := ⟨s + v.val, by omega⟩
  have hnz := completedUnitInterWeight_ne_zero hlam hm_lt hFuture
    (show l < j from Fin.mk_lt_mk.mpr (Nat.add_lt_add_left huv s)) hbag
  rw [reductionSeqInterWeight_eq]; split_ifs
  · exact mul_ne_zero sqrt_two_ne_zero hnz
  · exact hnz

private lemma completedUnitInterWeight_step_eq (lam : ℝ) {m : ℕ} (hm_lt : m < r)
    (εFuture : Fin r → Fin r → ℝ) {k : ℕ} (hk : k < m) {j : Fin r} (hj : k + 1 < j.val)
    (hbag : thresholdBagType false j.val = true) :
    reductionSeqInterWeight (completedUnitInterWeight lam m hm_lt εFuture) k
        ⟨k, Nat.lt_trans hk hm_lt⟩ j =
      reductionSeqInterWeight (completedUnitInterWeight lam m hm_lt εFuture) k
        ⟨k + 1, Nat.lt_of_le_of_lt hk hm_lt⟩ j := by
  let ε₁ := completedUnitInterWeight lam m hm_lt εFuture
  have hk_lt_j : (⟨k, Nat.lt_trans hk hm_lt⟩ : Fin r) < j := Fin.mk_lt_of_lt_val (by omega)
  have hk1_lt_j : (⟨k + 1, Nat.lt_of_le_of_lt hk hm_lt⟩ : Fin r) < j := Fin.mk_lt_of_lt_val hj
  rw [reductionSeqInterWeight_eq_of_lt ε₁ (by simp : k < (⟨k + 1, _⟩ : Fin r).val) j]
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [reductionSeqInterWeight_eq_of_val_zero ε₁ 0 rfl j]
    rcases eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm_gt1
    · simp [ε₁, completedUnitInterWeight_def, hk_lt_j, hk1_lt_j, hbag,
        show ¬ (1 ≤ (0 : ℕ)) by omega, show ¬ (j.val ≤ 1) by omega]
    · simp [ε₁, completedUnitInterWeight_def, hk_lt_j, hk1_lt_j, hbag,
        show ¬ (m ≤ 0) by omega, show ¬ (m ≤ 1) by omega]
  · rw [reductionSeqInterWeight_eq_of_le ε₁ (by dsimp; omega) (by simp) j]
    have hnot_k : ¬ (m ≤ k) := by omega
    have hmax_k : max k 1 = k := max_eq_left hk_pos
    have hmax_k1 : max (k + 1) 1 = k + 1 := max_eq_left (by omega)
    by_cases hjm : j.val ≤ m
    · simp only [ε₁, completedUnitInterWeight_def, hk_lt_j, hk1_lt_j, hbag, and_self, ↓reduceIte,
        hnot_k, show ¬ (m ≤ k + 1) by omega, hjm, hmax_k, hmax_k1,
        show j.val - k = (j.val - (k + 1)) + 1 by omega]
      exact mul_div_sqrt_two_pow_succ _ _
    · rcases eq_or_lt_of_le (by omega : k + 1 ≤ m) with hkm | hkm
      · subst hkm
        simp only [ε₁, completedUnitInterWeight_def, hk_lt_j, hk1_lt_j, hbag, and_self, ↓reduceIte,
          hnot_k, hjm, le_rfl, hmax_k, show k + 1 - k = 0 + 1 by omega]
        simpa using mul_div_sqrt_two_pow_succ (εFuture ⟨k + 1, hm_lt⟩ j) 0
      · simp only [ε₁, completedUnitInterWeight_def, hk_lt_j, hk1_lt_j, hbag, and_self, ↓reduceIte,
          hnot_k, show ¬ (m ≤ k + 1) by omega, hjm, hmax_k, hmax_k1,
          show m - k = (m - (k + 1)) + 1 by omega]
        exact mul_div_sqrt_two_pow_succ _ _

private lemma completedUnitInterWeight_consec_eq (lam : ℝ) {m : ℕ} (hm_lt : m < r)
    (εFuture : Fin r → Fin r → ℝ) {k : ℕ} (hk : k < m) {q : ℕ} (hq : q ∈ ({0, 2} : Set ℕ))
    (hmod : (k + 2) % 4 = q) :
    reductionSeqInterWeight (completedUnitInterWeight lam m hm_lt εFuture) k
        ⟨k, Nat.lt_trans hk hm_lt⟩ ⟨k + 1, Nat.lt_of_le_of_lt hk hm_lt⟩ =
      ((q : ℝ) - 1) * lam := by
  let ε₁ := completedUnitInterWeight lam m hm_lt εFuture
  have hq_cases : q = 0 ∨ q = 2 := by simpa using hq
  have hbag : thresholdBagType false (k + 1) = true :=
    thresholdBagType_false_eq_true_iff.mpr (by omega)
  have hlt : (⟨k, Nat.lt_trans hk hm_lt⟩ : Fin r) < ⟨k + 1, Nat.lt_of_le_of_lt hk hm_lt⟩ :=
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  have hnot_m : ¬ (m ≤ k) := by omega
  have hk1_le : k + 1 ≤ m := hk
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · obtain rfl : q = 2 := hmod.symm
    rw [reductionSeqInterWeight_eq_of_val_zero ε₁ 0 rfl]
    simp only [ε₁, completedUnitInterWeight_def, hlt, hbag, and_self, ↓reduceIte, hnot_m, hk1_le]
    norm_num
  · have hnum : (if (k + 1) % 4 = 1 then lam else -lam) = ((q : ℝ) - 1) * lam := by
      rcases hq_cases with rfl | rfl
      · simp [show (k + 1) % 4 ≠ 1 by omega]
      · simp [show (k + 1) % 4 = 1 by omega]; ring
    rw [reductionSeqInterWeight_eq_of_le ε₁ (by dsimp; omega) (by simp)]
    have hmax : max k 1 = k := max_eq_left (Nat.succ_le_of_lt hk_pos)
    have hsub : k + 1 - k = 0 + 1 := by omega
    simp only [ε₁, completedUnitInterWeight_def, hlt, hbag, and_self, ↓reduceIte, hnot_m, hk1_le,
      hmax, hsub, hnum]
    simpa using mul_div_sqrt_two_pow_succ (((q : ℝ) - 1) * lam) 0

private lemma thresholdBagType_false_succ_of_odd {k : ℕ} (hodd : k % 2 = 1) :
    thresholdBagType false (k + 1) = false := by
  cases hb : thresholdBagType false (k + 1)
  · rfl
  · have := thresholdBagType_false_eq_true_iff.mp hb; omega

private lemma completedUnitInterWeight_consec_eq_zero_of_odd (lam : ℝ) {m : ℕ} (hm_lt : m < r)
    (εFuture : Fin r → Fin r → ℝ) {k : ℕ} (hk : k < m) (hodd : k % 2 = 1) :
    reductionSeqInterWeight (completedUnitInterWeight lam m hm_lt εFuture) k
        ⟨k, Nat.lt_trans hk hm_lt⟩ ⟨k + 1, Nat.lt_of_le_of_lt hk hm_lt⟩ = 0 := by
  rw [reductionSeqInterWeight_eq, completedUnitInterWeight_eq_zero_of_bagType_false lam m hm_lt
    εFuture _ (thresholdBagType_false_succ_of_odd hodd)]
  simp

/-- General diagonal-weight evolution along `reductionSeqVertexWeight`: under item (iii) up to step
`m`, vertex `s` at step `s ≤ m` has weight `0` if `(s + 1) % 4 ∈ {0, 1}` and `lam` otherwise. -/
theorem reductionSeqVertexWeight_diag_of_consec {lam : ℝ} {m : ℕ} {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k, k < m → ∀ (hk_lt : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ =
        ((q : ℝ) - 1) * lam)
    {s : ℕ} (hs_le : s ≤ m) (hs_lt : s < r) :
    reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ s ⟨s, hs_lt⟩ =
      if (s + 1) % 4 = 0 ∨ (s + 1) % 4 = 1 then 0 else lam := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hk_m : k < m := Nat.lt_of_succ_le hs_le
    rw [reductionSeqVertexWeight_succ_self false (fourEigenUnitWeight lam) ε₁ hs_lt,
      ih hk_m.le (Nat.lt_of_succ_lt hs_lt)]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h0 | h1 | h2 | h3
    · have hbag : thresholdBagType false (k + 1) = true :=
        thresholdBagType_false_eq_true_iff.mpr (by omega)
      have hε := hiii k hk_m hs_lt 2 (by simp) (by omega)
      simp only [show (k + 1) % 4 = 1 by omega, or_true, ↓reduceIte, hbag, hε,
        show k + 1 + 1 = k + 2 by omega, show ¬ ((k + 2) % 4 = 0 ∨ (k + 2) % 4 = 1) by omega]; ring
    · simp [thresholdBagType_false_succ_of_odd (by omega : k % 2 = 1),
        show ¬ ((k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1) by omega, show k + 1 + 1 = k + 2 by omega,
        show ¬ ((k + 2) % 4 = 0 ∨ (k + 2) % 4 = 1) by omega]
    · have hbag : thresholdBagType false (k + 1) = true :=
        thresholdBagType_false_eq_true_iff.mpr (by omega)
      have hε := hiii k hk_m hs_lt 0 (by simp) (by omega)
      simp only [show ¬ ((k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1) by omega, ↓reduceIte, hbag, hε,
        show k + 1 + 1 = k + 2 by omega, show (k + 2) % 4 = 0 by omega, true_or]; ring
    · simp [thresholdBagType_false_succ_of_odd (by omega : k % 2 = 1),
        show (k + 1) % 4 = 0 by omega, show k + 1 + 1 = k + 2 by omega,
        show (k + 2) % 4 = 1 by omega]

private lemma reductionSeqVertexWeight_eq_next_of_consec {lam : ℝ} {m : ℕ} {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k, k < m → ∀ (hk_lt : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ =
        ((q : ℝ) - 1) * lam)
    {k : ℕ} (hk : k < m) (hk_lt : k + 1 < r) :
    reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ =
      reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k ⟨k + 1, hk_lt⟩ := by
  rw [reductionSeqVertexWeight_diag_of_consec hiii hk.le (Nat.lt_of_succ_lt hk_lt),
    reductionSeqVertexWeight_eq_of_lt false (fourEigenUnitWeight lam) ε₁
      (by simp : k < (⟨k + 1, hk_lt⟩ : Fin r).val),
    fourEigenUnitWeight_apply]

private lemma reductionStepEigenvalue_eq_of_consec {lam : ℝ} {m : ℕ} {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k, k < m → ∀ (hk_lt : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ =
        ((q : ℝ) - 1) * lam)
    {k : ℕ} (hk : k < m) (hk_lt : k + 1 < r) :
    reductionStepEigenvalue lam k =
      if k % 2 = 0 then
        reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k
            ⟨k, Nat.lt_of_succ_lt hk_lt⟩ -
          reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩
      else
        reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k
          ⟨k, Nat.lt_of_succ_lt hk_lt⟩ := by
  rw [reductionSeqVertexWeight_diag_of_consec hiii hk.le (Nat.lt_of_succ_lt hk_lt),
    reductionStepEigenvalue_def]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h0 | h1 | h2 | h3
  · have hε := hiii k hk hk_lt 2 (by simp) (by omega)
    simp only [show (k + 1) % 4 = 1 by omega, Nat.one_ne_zero, ↓reduceIte, or_true,
      show k % 2 = 0 by omega, hε]; ring
  · simp [show (k + 1) % 4 = 2 by omega, show k % 2 ≠ 0 by omega]
  · have hε := hiii k hk hk_lt 0 (by simp) (by omega)
    simp only [show (k + 1) % 4 ≠ 0 by omega, show (k + 1) % 4 ≠ 1 by omega,
      show (k + 1) % 4 ≠ 2 by omega, or_self, ↓reduceIte, show k % 2 = 0 by omega, hε]; ring
  · simp [show (k + 1) % 4 = 0 by omega, show k % 2 ≠ 0 by omega]

private lemma peeled_eigenvalue_eq_reductionStepEigenvalue {lam : ℝ} {m : ℕ}
    {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k, k < m → ∀ (hk_lt : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ =
        ((q : ℝ) - 1) * lam)
    {k : ℕ} (hk : k < m) (hk_lt : k + 1 < r) :
    (reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ -
        if thresholdBagType false (k + 1) then
          reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ else 0) =
      reductionStepEigenvalue lam k := by
  rw [reductionStepEigenvalue_eq_of_consec hiii hk hk_lt]
  by_cases hev : k % 2 = 0
  · simp [hev, thresholdBagType_false_eq_true_iff.mpr (by omega : (k + 1) % 2 = 1)]
  · simp [hev, thresholdBagType_false_succ_of_odd (by omega : k % 2 = 1)]

/-- **Repaired existence of the `m`-step unit-bag reduction sequence (`lam ≠ 0`)**: for `1 < r`,
`lam ≠ 0`, `1 ≤ m < r`, and any nonzero unprocessed `⊗`-edge weights `εFuture` on `m ≤ l.val`,
there exists `ε₁ : Fin r → Fin r → ℝ` extending `εFuture` whose iterated reduction sequence
`T₁, ..., T_{m + 1}` satisfies pattern membership and all properties (i)--(v). -/
theorem exists_reductionSeq_of_one_lt (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_lt : m < r) {εFuture : Fin r → Fin r → ℝ}
    (hFuture : ∀ l j : Fin r, m ≤ l.val → l < j → thresholdBagType false j.val = true →
      εFuture l j ≠ 0) :
    ∃ ε₁ : Fin r → Fin r → ℝ,
      (∀ l j : Fin r, m ≤ l.val → l < j → thresholdBagType false j.val = true →
        ε₁ l j = εFuture l j) ∧
      (∀ l j : Fin r, l < j → thresholdBagType false j.val = true → ε₁ l j ≠ 0) ∧
      (∀ l j : Fin r, thresholdBagType false j.val = false → ε₁ l j = 0) ∧
      (∀ s (hs : s ≤ m),
        reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ s (hs.trans hm_lt.le) ∈
          (thresholdSeqGraph (fun t : Fin (r - s) ↦
            thresholdBagType (thresholdBagType false s) t.val)).symmPattern ℝ ∧
        reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ s (hs.trans hm_lt.le) ∈
          (thresholdBagGraph (thresholdBagType false s)
            (fun _ : Fin (r - s) ↦ 1)).symmPattern ℝ) ∧
      (∀ k (hk : k < m),
        let kFin : Fin r := ⟨k, Nat.lt_trans hk hm_lt⟩
        let kSucc : Fin r := ⟨k + 1, Nat.lt_of_le_of_lt hk hm_lt⟩
        (∀ j : Fin r, k + 1 < j.val → thresholdBagType false j.val = true →
          reductionSeqInterWeight ε₁ k kFin j = reductionSeqInterWeight ε₁ k kSucc j) ∧
        (∀ q ∈ ({0, 2} : Set ℕ), (k + 2) % 4 = q →
          reductionSeqInterWeight ε₁ k kFin kSucc = ((q : ℝ) - 1) * lam) ∧
        (k % 2 = 1 → reductionSeqInterWeight ε₁ k kFin kSucc = 0) ∧
        (reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ (k + 1) kSucc =
            reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k kFin +
              reductionSeqInterWeight ε₁ k kFin kSucc ∧
          ∀ j : Fin r, k + 1 < j.val → thresholdBagType false j.val = true →
            reductionSeqInterWeight ε₁ (k + 1) kSucc j =
              Real.sqrt 2 * reductionSeqInterWeight ε₁ k kSucc j) ∧
        ((∀ z : Fin r, k + 1 < z.val →
            reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ (k + 1) z =
              reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k z ∧
            reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k z =
              fourEigenUnitWeight lam z) ∧
          (∀ z j : Fin r, k + 1 < z.val → z < j → thresholdBagType false j.val = true →
            reductionSeqInterWeight ε₁ (k + 1) z j = reductionSeqInterWeight ε₁ k z j ∧
            reductionSeqInterWeight ε₁ k z j = ε₁ z j)) ∧
        (reductionStepEigenvalue lam k =
            (if k % 2 = 0 then
              reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k kFin -
                reductionSeqInterWeight ε₁ k kFin kSucc
            else reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k kFin) ∧
          (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_trans hk hm_lt))).charpoly.roots =
            (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hk hm_lt))).charpoly.roots +
              {reductionStepEigenvalue lam k} ∧
          spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_trans hk hm_lt))).mulVecLin =
            insert (reductionStepEigenvalue lam k)
              (spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hk hm_lt))).mulVecLin) ∧
          (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_trans hk hm_lt))).charpoly.roots =
            (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hk hm_lt))).charpoly.roots +
              {reductionStepEigenvalue lam k} ∧
          spectrum ℝ (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_trans hk hm_lt))).mulVecLin =
            insert (reductionStepEigenvalue lam k)
              (spectrum ℝ (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hk hm_lt))).mulVecLin))) := by
  let ε₁ := completedUnitInterWeight lam m hm_lt εFuture
  have hiii : ∀ k, k < m → ∀ (hk_lt : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ =
        ((q : ℝ) - 1) * lam :=
    fun _ hk _ _ hq hmod ↦ completedUnitInterWeight_consec_eq lam hm_lt εFuture hk hq hmod
  refine ⟨ε₁,
    fun l j hl hlj hbag ↦ completedUnitInterWeight_of_ge lam m hm_lt εFuture hl hlj hbag,
    fun l j hlj hbag ↦ completedUnitInterWeight_ne_zero hlam hm_lt hFuture hlj hbag,
    fun l j hbag ↦ completedUnitInterWeight_eq_zero_of_bagType_false lam m hm_lt εFuture l hbag,
    fun s hs ↦ ?_, fun k hk ↦ ?_⟩
  · have hunit := completedUnitInterWeight_mem_symmPattern hlam hm_lt hFuture
      (fourEigenUnitWeight lam) s (hs.trans hm_lt.le)
    exact ⟨hunit, reductionSeqBagMatrix_mem_symmPattern_iff.mpr hunit⟩
  · have hk_lt : k + 1 < r := by
      rcases eq_or_lt_of_le hm_pos with rfl | hm_gt
      · exact (Nat.lt_one_iff.mp hk).symm ▸ hr
      · exact Nat.lt_of_le_of_lt hk hm_lt
    have hp := reductionSeqVertexWeight_eq_next_of_consec hiii hk hk_lt
    have hε := fun (j : Fin r) hj hbag ↦
      completedUnitInterWeight_step_eq lam hm_lt εFuture hk (j := j) hj hbag
    have hodd_zero := fun hodd ↦ completedUnitInterWeight_consec_eq_zero_of_odd lam hm_lt εFuture
      hk hodd
    have hpeel := peeled_eigenvalue_eq_reductionStepEigenvalue hiii hk hk_lt
    refine ⟨hε, fun q hq hmod ↦ hiii k hk hk_lt q hq hmod, hodd_zero, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      reductionStepEigenvalue_eq_of_consec hiii hk hk_lt, ?_, ?_, ?_, ?_⟩
    · rw [reductionSeqVertexWeight_succ_self false (fourEigenUnitWeight lam) ε₁ hk_lt]
      cases hbag : thresholdBagType false (k + 1)
      · have hnot : ¬ thresholdBagType false (k + 1) = true := by simp [hbag]
        rw [thresholdBagType_false_eq_true_iff] at hnot
        have hz0 : reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk_lt⟩ ⟨k + 1, hk_lt⟩ = 0 :=
          hodd_zero (by omega)
        simp [hz0]
      · rfl
    · intro j _ _; exact reductionSeqInterWeight_succ_self ε₁ hk_lt j
    · intro z hz
      exact ⟨reductionSeqVertexWeight_succ_of_ne false _ ε₁ k (by omega),
        reductionSeqVertexWeight_eq_of_lt false _ ε₁ (by omega)⟩
    · intro z j hz _ _
      exact ⟨reductionSeqInterWeight_succ_of_ne ε₁ k (by omega) j,
        reductionSeqInterWeight_eq_of_lt ε₁ (by omega) j⟩
    · rw [roots_charpoly_reductionSeqUnitMatrix_step false _ ε₁ hk_lt hp hε, hpeel]
    · rw [spectrum_reductionSeqUnitMatrix_step false _ ε₁ hk_lt hp hε, hpeel]
    · rw [roots_charpoly_reductionSeqBagMatrix_step false _ ε₁ hk_lt hp hε, hpeel]
    · rw [spectrum_reductionSeqBagMatrix_step false _ ε₁ hk_lt hp hε, hpeel]

/-- **Full `(r - 1)`-step reduction sequence (`m = r - 1`, zero `εFuture` binder)**: for any
`1 < r` and `lam ≠ 0`, there exist nonzero `⊗`-edge weights `ε₁ : Fin r → Fin r → ℝ` executing all
`r - 1` reduction steps down to a singleton bag `T_r`. -/
theorem exists_full_reductionSeq (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ ε₁ : Fin r → Fin r → ℝ,
      (∀ l j : Fin r, l < j → thresholdBagType false j.val = true → ε₁ l j ≠ 0) ∧
      (∀ l j : Fin r, thresholdBagType false j.val = false → ε₁ l j = 0) ∧
      (∀ s (hs : s ≤ r - 1),
        reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ s (hs.trans (Nat.sub_le r 1)) ∈
          (thresholdSeqGraph (fun t : Fin (r - s) ↦
            thresholdBagType (thresholdBagType false s) t.val)).symmPattern ℝ ∧
        reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ s (hs.trans (Nat.sub_le r 1)) ∈
          (thresholdBagGraph (thresholdBagType false s)
            (fun _ : Fin (r - s) ↦ 1)).symmPattern ℝ) ∧
      (∀ k (hk : k + 1 < r),
        let kFin : Fin r := ⟨k, Nat.lt_of_succ_lt hk⟩
        let kSucc : Fin r := ⟨k + 1, hk⟩
        (∀ j : Fin r, k + 1 < j.val → thresholdBagType false j.val = true →
          reductionSeqInterWeight ε₁ k kFin j = reductionSeqInterWeight ε₁ k kSucc j) ∧
        (∀ q ∈ ({0, 2} : Set ℕ), (k + 2) % 4 = q →
          reductionSeqInterWeight ε₁ k kFin kSucc = ((q : ℝ) - 1) * lam) ∧
        (k % 2 = 1 → reductionSeqInterWeight ε₁ k kFin kSucc = 0) ∧
        (reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ (k + 1) kSucc =
            reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k kFin +
              reductionSeqInterWeight ε₁ k kFin kSucc ∧
          ∀ j : Fin r, k + 1 < j.val → thresholdBagType false j.val = true →
            reductionSeqInterWeight ε₁ (k + 1) kSucc j =
              Real.sqrt 2 * reductionSeqInterWeight ε₁ k kSucc j) ∧
        ((∀ z : Fin r, k + 1 < z.val →
            reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ (k + 1) z =
              reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k z ∧
            reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k z =
              fourEigenUnitWeight lam z) ∧
          (∀ z j : Fin r, k + 1 < z.val → z < j → thresholdBagType false j.val = true →
            reductionSeqInterWeight ε₁ (k + 1) z j = reductionSeqInterWeight ε₁ k z j ∧
            reductionSeqInterWeight ε₁ k z j = ε₁ z j)) ∧
        (reductionStepEigenvalue lam k =
            (if k % 2 = 0 then
              reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k kFin -
                reductionSeqInterWeight ε₁ k kFin kSucc
            else reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ k kFin) ∧
          (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_of_succ_lt hk))).charpoly.roots =
            (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                hk.le).charpoly.roots + {reductionStepEigenvalue lam k} ∧
          spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_of_succ_lt hk))).mulVecLin =
            insert (reductionStepEigenvalue lam k)
              (spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                hk.le).mulVecLin) ∧
          (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_of_succ_lt hk))).charpoly.roots =
            (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                hk.le).charpoly.roots + {reductionStepEigenvalue lam k} ∧
          spectrum ℝ (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ k
              (Nat.le_of_lt (Nat.lt_of_succ_lt hk))).mulVecLin =
            insert (reductionStepEigenvalue lam k)
              (spectrum ℝ (reductionSeqBagMatrix false (fourEigenUnitWeight lam) ε₁ (k + 1)
                hk.le).mulVecLin))) := by
  obtain ⟨ε₁, -, hnz, hzero, hpat, hstep⟩ :=
    exists_reductionSeq_of_one_lt hr hlam (m := r - 1) (by omega) (by omega)
      (εFuture := fun _ _ ↦ 1) (fun l j hl hlj _ ↦ by have := j.isLt; omega)
  exact ⟨ε₁, hnz, hzero, fun s hs ↦ hpat s hs, fun k hk ↦ hstep k (by omega)⟩

/-- Canonical inter-bag weight witness `ε^{(1)} : Fin r → Fin r → ℝ` executing the full
`(r - 1)`-step unit-bag reduction sequence for `1 < r` and `lam ≠ 0`. -/
noncomputable def fullReductionInterWeight (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0) :
    Fin r → Fin r → ℝ := (exists_full_reductionSeq hr hlam).choose

theorem fullReductionInterWeight_def (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0) :
    fullReductionInterWeight hr hlam = (exists_full_reductionSeq hr hlam).choose := rfl

/-- `fullReductionInterWeight hr hlam` is nonzero on every `⊗`-edge `(l, j)` (`l < j`). -/
theorem fullReductionInterWeight_ne_zero (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {l j : Fin r} (hlj : l < j) (hbag : thresholdBagType false j.val = true) :
    fullReductionInterWeight hr hlam l j ≠ 0 :=
  (exists_full_reductionSeq hr hlam).choose_spec.1 l j hlj hbag

/-- `fullReductionInterWeight hr hlam` vanishes whenever target bag `j` is a `∪`-bag. -/
theorem fullReductionInterWeight_eq_zero_of_bagType_false (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    (l : Fin r) {j : Fin r} (hbag : thresholdBagType false j.val = false) :
    fullReductionInterWeight hr hlam l j = 0 :=
  (exists_full_reductionSeq hr hlam).choose_spec.2.1 l j hbag

/-- Pattern membership of `reductionSeqUnitMatrix` under `fullReductionInterWeight` for `s ≤ r - 1`.
-/
theorem reductionSeqUnitMatrix_fullReduction_mem_symmPattern (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {s : ℕ} (hs : s ≤ r - 1) {hs' : s ≤ r} :
    reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam) s hs' ∈
      (thresholdSeqGraph (fun t : Fin (r - s) ↦
        thresholdBagType (thresholdBagType false s) t.val)).symmPattern ℝ :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.1 s hs).1

/-- Pattern membership of `reductionSeqBagMatrix` under `fullReductionInterWeight` for `s ≤ r - 1`.
-/
theorem reductionSeqBagMatrix_fullReduction_mem_symmPattern (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {s : ℕ} (hs : s ≤ r - 1) {hs' : s ≤ r} :
    reductionSeqBagMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam) s hs' ∈
      (thresholdBagGraph (thresholdBagType false s)
        (fun _ : Fin (r - s) ↦ 1)).symmPattern ℝ :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.1 s hs).2

/-- Step-`(ii)` inter-bag agreement under `fullReductionInterWeight` for `k + 1 < r`. -/
theorem reductionSeqInterWeight_fullReduction_step_eq (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {k : ℕ} (hk : k + 1 < r) {j : Fin r} (hj : k + 1 < j.val)
    (hbag : thresholdBagType false j.val = true) :
    reductionSeqInterWeight (fullReductionInterWeight hr hlam) k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
      reductionSeqInterWeight (fullReductionInterWeight hr hlam) k ⟨k + 1, hk⟩ j :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.2 k hk).1 j hj hbag

/-- Step-`(iii)` consecutive-bag weight formula under `fullReductionInterWeight` for `k + 1 < r`.
-/
theorem reductionSeqInterWeight_fullReduction_consec_eq (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {k : ℕ} (hk : k + 1 < r) {q : ℕ} (hq : q ∈ ({0, 2} : Set ℕ)) (hmod : (k + 2) % 4 = q) :
    reductionSeqInterWeight (fullReductionInterWeight hr hlam) k
        ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.2 k hk).2.1 q hq hmod

/-- Footnote 2 (`k % 2 = 1`) vanishing of the consecutive weight under `fullReductionInterWeight`.
-/
theorem reductionSeqInterWeight_fullReduction_consec_eq_zero (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {k : ℕ} (hk : k + 1 < r) (hodd : k % 2 = 1) :
    reductionSeqInterWeight (fullReductionInterWeight hr hlam) k
        ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = 0 :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.2 k hk).2.2.1 hodd

/-- Step-`(v)` root-multiset recursion under `fullReductionInterWeight` for `k + 1 < r`. -/
theorem roots_charpoly_reductionSeqUnitMatrix_fullReduction_step (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r} :
    (reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam) k hk₀).charpoly.roots =
      (reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
          (fullReductionInterWeight hr hlam) (k + 1) hk₁).charpoly.roots +
        {reductionStepEigenvalue lam k} :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.2 k hk).2.2.2.2.2.2.1

/-- Step-`(v)` operator-spectrum recursion under `fullReductionInterWeight` for `k + 1 < r`. -/
theorem spectrum_reductionSeqUnitMatrix_fullReduction_step (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {k : ℕ} (hk : k + 1 < r) {hk₀ : k ≤ r} {hk₁ : k + 1 ≤ r} :
    spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam) k hk₀).mulVecLin =
      insert (reductionStepEigenvalue lam k)
        (spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
          (fullReductionInterWeight hr hlam) (k + 1) hk₁).mulVecLin) :=
  ((exists_full_reductionSeq hr hlam).choose_spec.2.2.2 k hk).2.2.2.2.2.2.2.1

end ReductionSequenceExistence

/-! ### 5. Terminal Singleton Weight at Step `r - 1` and Full `T₁` Spectrum -/

section TerminalWeightAndSpectrum
variable {r : ℕ}

/-- **Terminal singleton weight (general consecutive-weight form)**: for `1 < r` and any `ε₁`
satisfying item (iii) across `k + 1 < r`, vertex `r - 1` at step `r - 1` has weight `0` if
`r % 4 ∈ {0, 1}` and `lam` otherwise. -/
theorem reductionSeqVertexWeight_terminal_of_consec (hr : 1 < r) {lam : ℝ}
    {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k (hk : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam) :
    reductionSeqVertexWeight false (fourEigenUnitWeight lam) ε₁ (r - 1) ⟨r - 1, by omega⟩ =
      if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam := by
  have h := reductionSeqVertexWeight_diag_of_consec (m := r - 1)
    (fun k _ hk_lt q hq hmod ↦ hiii k hk_lt q hq hmod) le_rfl (by omega)
  rwa [show r - 1 + 1 = r by omega] at h

/-- **Terminal root multiset (general consecutive-weight form)** at step `r - 1`. -/
theorem roots_charpoly_reductionSeqUnitMatrix_terminal_of_consec (hr : 1 < r) {lam : ℝ}
    {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k (hk : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam)
    {hstep : r - 1 ≤ r} :
    (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (r - 1) hstep).charpoly.roots =
      {if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam} := by
  let w : ℝ := if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam
  have h1 : r - (r - 1) = 1 := by omega
  have hreindex :
      (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (r - 1) hstep).reindex
          (finCongr h1) (finCongr h1) = Matrix.diagonal (fun _ : Fin 1 ↦ w) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Matrix.diagonal_apply_eq, reductionSeqUnitMatrix_apply_self, Fin.val_cast, add_zero]
    exact reductionSeqVertexWeight_terminal_of_consec hr hiii
  rw [← Matrix.charpoly_reindex (finCongr h1)
      (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (r - 1) hstep),
    hreindex, Matrix.charpoly_diagonal]; simp [w]

/-- **Terminal operator spectrum (general consecutive-weight form)** at step `r - 1`. -/
theorem spectrum_reductionSeqUnitMatrix_terminal_of_consec (hr : 1 < r) {lam : ℝ}
    {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k (hk : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam)
    {hstep : r - 1 ≤ r} :
    spectrum ℝ
        (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) ε₁ (r - 1) hstep).mulVecLin =
      {if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam} := by
  ext μ; rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_reductionSeqUnitMatrix_terminal_of_consec hr hiii]; simp

/-- **Terminal singleton weight for `fullReductionInterWeight hr hlam`** at step `r - 1`. -/
theorem reductionSeqVertexWeight_fullReduction_terminal (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0) :
    reductionSeqVertexWeight false (fourEigenUnitWeight lam) (fullReductionInterWeight hr hlam)
        (r - 1) ⟨r - 1, by omega⟩ =
      if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam :=
  reductionSeqVertexWeight_terminal_of_consec hr
    (fun _ hk _ hq hmod ↦ reductionSeqInterWeight_fullReduction_consec_eq hr hlam hk hq hmod)

/-- **Terminal root multiset for `fullReductionInterWeight hr hlam`** at step `r - 1`. -/
theorem roots_charpoly_reductionSeqUnitMatrix_fullReduction_terminal (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {hstep : r - 1 ≤ r} :
    (reductionSeqUnitMatrix false (fourEigenUnitWeight lam) (fullReductionInterWeight hr hlam)
        (r - 1) hstep).charpoly.roots =
      {if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam} :=
  roots_charpoly_reductionSeqUnitMatrix_terminal_of_consec hr
    (fun _ hk _ hq hmod ↦ reductionSeqInterWeight_fullReduction_consec_eq hr hlam hk hq hmod)

/-- **Terminal operator spectrum for `fullReductionInterWeight hr hlam`** at step `r - 1`. -/
theorem spectrum_reductionSeqUnitMatrix_fullReduction_terminal (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) {hstep : r - 1 ≤ r} :
    spectrum ℝ (reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam) (r - 1) hstep).mulVecLin =
      {if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam} :=
  spectrum_reductionSeqUnitMatrix_terminal_of_consec hr
    (fun _ hk _ hq hmod ↦ reductionSeqInterWeight_fullReduction_consec_eq hr hlam hk hq hmod)

private lemma roots_charpoly_unitThresholdMatrix_fullReduction_aux (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ∀ s (hs : s ≤ r - 1),
      (unitThresholdMatrix false (fourEigenUnitWeight lam)
          (fullReductionInterWeight hr hlam)).charpoly.roots =
        (reductionSeqUnitMatrix false (fourEigenUnitWeight lam)
            (fullReductionInterWeight hr hlam) s (hs.trans (Nat.sub_le r 1))).charpoly.roots +
          (Multiset.range s).map (reductionStepEigenvalue lam)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [roots_charpoly_unitThresholdMatrix_fullReduction_aux hr hlam k (by omega),
      roots_charpoly_reductionSeqUnitMatrix_fullReduction_step hr hlam (by omega : k + 1 < r),
      Multiset.range_succ, Multiset.map_cons, ← Multiset.singleton_add, add_assoc]

/-- Complete root-multiset decomposition of `T₁` under `fullReductionInterWeight hr hlam`. -/
theorem roots_charpoly_unitThresholdMatrix_fullReduction (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0) :
    (unitThresholdMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam)).charpoly.roots =
      {if r % 4 = 0 ∨ r % 4 = 1 then 0 else lam} +
        (Multiset.range (r - 1)).map (reductionStepEigenvalue lam) := by
  rw [roots_charpoly_unitThresholdMatrix_fullReduction_aux hr hlam (r - 1) le_rfl,
    roots_charpoly_reductionSeqUnitMatrix_fullReduction_terminal hr hlam]

/-- Under `fullReductionInterWeight hr hlam`, every eigenvalue of `T₁` lies in
`{-lam, 0, lam, 2 * lam}`. -/
theorem spectrum_unitThresholdMatrix_fullReduction_subset (hr : 1 < r) {lam : ℝ}
    (hlam : lam ≠ 0) :
    spectrum ℝ (unitThresholdMatrix false (fourEigenUnitWeight lam)
        (fullReductionInterWeight hr hlam)).mulVecLin ⊆ {-lam, 0, lam, 2 * lam} := by
  intro μ hμ
  rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly,
    roots_charpoly_unitThresholdMatrix_fullReduction hr hlam, Multiset.mem_add] at hμ
  rcases hμ with hterm | hstep
  · rw [Multiset.mem_singleton] at hterm; subst hterm; split_ifs <;> simp
  · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hstep
    rw [reductionStepEigenvalue_def]; split_ifs <;> simp

end TerminalWeightAndSpectrum

/-! ### 6. Backward Recurrence and Closed-Form Edge Weights (Section 6) -/

section ExplicitWeightFormulas
variable {r : ℕ}

/-- **Backward edge-weight recurrence (general sequence form)**: for `i + 1 < r`, `i % 2 = 0`,
`q ∈ {0, 2}` with `(i + 2) % 4 = q`, and `l ≤ i`,
`ε^{(i + 1 - l)}_{i + 1 - l, i + 2} = (q - 1) * lam / √2 ^ l`. -/
theorem reductionSeqInterWeight_sub_eq_of_step {lam : ℝ} {ε₁ : Fin r → Fin r → ℝ}
    (hii : ∀ k (hk : k + 1 < r) (j : Fin r), k + 1 < j.val →
      thresholdBagType false j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j)
    (hiii : ∀ k (hk : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam)
    {i : ℕ} (hi : i + 1 < r) (heven : i % 2 = 0) {q : ℕ} (hq : q ∈ ({0, 2} : Set ℕ))
    (hmod : (i + 2) % 4 = q) {l : ℕ} (hl : l ≤ i) :
    reductionSeqInterWeight ε₁ (i - l) ⟨i - l, by omega⟩ ⟨i + 1, hi⟩ =
      ((q : ℝ) - 1) * lam / Real.sqrt 2 ^ l := by
  induction l with
  | zero => simpa using hiii i hi q hq hmod
  | succ l ih =>
    have hbag : thresholdBagType false (i + 1) = true :=
      thresholdBagType_false_eq_true_iff.mpr (by omega)
    have hk_lt : (i - (l + 1)) + 1 < r := by omega
    have hstep_eq := hii (i - (l + 1)) hk_lt ⟨i + 1, hi⟩ (by simp; omega) hbag
    have hsucc := reductionSeqInterWeight_succ_self ε₁ hk_lt ⟨i + 1, hi⟩
    have hidx : i - (l + 1) + 1 = i - l := by omega
    have hfin : (⟨(i - (l + 1)) + 1, hk_lt⟩ : Fin r) = ⟨i - l, by omega⟩ :=
      Fin.ext (by simp [hidx])
    rw [hfin] at hstep_eq hsucc; nth_rw 1 [hidx] at hsucc; rw [hstep_eq]
    have hdiv : reductionSeqInterWeight ε₁ (i - (l + 1)) ⟨i - l, by omega⟩ ⟨i + 1, hi⟩ =
        reductionSeqInterWeight ε₁ (i - l) ⟨i - l, by omega⟩ ⟨i + 1, hi⟩ / Real.sqrt 2 := by
      rw [hsucc, mul_div_cancel_left₀ _ sqrt_two_ne_zero]
    rw [hdiv, ih (by omega), div_div, ← pow_succ]

/-- **Initial inter-bag weight closed form (general sequence form)**: for `1 ≤ i.val`, `i < j`,
`thresholdBagType false j.val = true`, and `q ∈ {0, 2}` with `(j.val + 1) % 4 = q`,
`ε₁ i j = (q - 1) * lam / √2 ^ (j.val - i.val)`. -/
theorem interWeight_eq_div_sqrt_two_pow_of_step {lam : ℝ} {ε₁ : Fin r → Fin r → ℝ}
    (hii : ∀ k (hk : k + 1 < r) (j : Fin r), k + 1 < j.val →
      thresholdBagType false j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j)
    (hiii : ∀ k (hk : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam)
    {i j : Fin r} (hi : 1 ≤ i.val) (hij : i < j) (hbag : thresholdBagType false j.val = true)
    {q : ℕ} (hq : q ∈ ({0, 2} : Set ℕ)) (hmod : (j.val + 1) % 4 = q) :
    ε₁ i j = ((q : ℝ) - 1) * lam / Real.sqrt 2 ^ (j.val - i.val) := by
  have hj_odd : j.val % 2 = 1 := thresholdBagType_false_eq_true_iff.mp hbag
  have hm_lt : (j.val - 1) + 1 < r := by have := j.isLt; omega
  have hrec := reductionSeqInterWeight_sub_eq_of_step hii hiii hm_lt (by omega) hq
    (by rw [show (j.val - 1) + 2 = j.val + 1 by omega]; exact hmod) (Nat.sub_le (j.val - 1) i.val)
  have hidx : j.val - 1 - (j.val - 1 - i.val) = i.val := by have : i.val < j.val := hij; omega
  have hfin_i : (⟨j.val - 1 - (j.val - 1 - i.val), by omega⟩ : Fin r) = i := Fin.ext hidx
  have hfin_j : (⟨(j.val - 1) + 1, hm_lt⟩ : Fin r) = j :=
    Fin.ext (by have : i.val < j.val := hij; dsimp; omega)
  rw [hfin_i, hfin_j] at hrec; nth_rw 1 [hidx] at hrec
  rw [reductionSeqInterWeight_eq_of_le ε₁ hi le_rfl j] at hrec
  rw [show j.val - i.val = (j.val - 1 - i.val) + 1 by have : i.val < j.val := hij; omega,
    pow_succ, ← div_div, ← hrec, mul_div_cancel_left₀ _ sqrt_two_ne_zero]

/-- Initial edge `(0, 1)` weight uniqueness (`ε₁ 0 1 = lam`) for any valid reduction sequence. -/
theorem interWeight_zero_one_eq_of_step (hr : 1 < r) {lam : ℝ} {ε₁ : Fin r → Fin r → ℝ}
    (hiii : ∀ k (hk : k + 1 < r) q, q ∈ ({0, 2} : Set ℕ) → (k + 2) % 4 = q →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = ((q : ℝ) - 1) * lam) :
    ε₁ ⟨0, Nat.zero_lt_of_lt hr⟩ ⟨1, hr⟩ = lam := by
  have h := hiii 0 hr 2 (by simp) rfl
  simp only [reductionSeqInterWeight_zero] at h
  norm_num at h
  exact h

/-- Initial row-`0` agreement (`ε₁ 0 j = ε₁ 1 j` for `3 ≤ j.val` on `⊗`-bags). -/
theorem interWeight_zero_eq_one_of_step (hr : 1 < r) {ε₁ : Fin r → Fin r → ℝ}
    (hii : ∀ k (hk : k + 1 < r) (j : Fin r), k + 1 < j.val →
      thresholdBagType false j.val = true →
      reductionSeqInterWeight ε₁ k ⟨k, Nat.lt_of_succ_lt hk⟩ j =
        reductionSeqInterWeight ε₁ k ⟨k + 1, hk⟩ j)
    {j : Fin r} (hj : 3 ≤ j.val) (hbag : thresholdBagType false j.val = true) :
    ε₁ ⟨0, Nat.zero_lt_of_lt hr⟩ j = ε₁ ⟨1, hr⟩ j := by
  simpa using hii 0 hr j (by omega) hbag

/-- **Backward edge-weight recurrence for `fullReductionInterWeight hr hlam`**. -/
theorem reductionSeqInterWeight_fullReduction_sub_eq (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {i : ℕ} (hi : i + 1 < r) (heven : i % 2 = 0) {q : ℕ} (hq : q ∈ ({0, 2} : Set ℕ))
    (hmod : (i + 2) % 4 = q) {l : ℕ} (hl : l ≤ i) :
    reductionSeqInterWeight (fullReductionInterWeight hr hlam) (i - l)
        ⟨i - l, by omega⟩ ⟨i + 1, hi⟩ =
      ((q : ℝ) - 1) * lam / Real.sqrt 2 ^ l :=
  reductionSeqInterWeight_sub_eq_of_step
    (fun _ hk _ hj hb ↦ reductionSeqInterWeight_fullReduction_step_eq hr hlam hk hj hb)
    (fun _ hk _ hq' hm ↦ reductionSeqInterWeight_fullReduction_consec_eq hr hlam hk hq' hm)
    hi heven hq hmod hl

/-- **Closed-form initial inter-bag weights for `fullReductionInterWeight hr hlam`**: for
`1 ≤ i.val`, `i < j`, `thresholdBagType false j.val = true`, and `q ∈ {0, 2}` with
`(j.val + 1) % 4 = q`, we have
`fullReductionInterWeight hr hlam i j = (q - 1) * lam / √2 ^ (j.val - i.val)`. -/
theorem fullReductionInterWeight_eq_div_sqrt_two_pow (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {i j : Fin r} (hi : 1 ≤ i.val) (hij : i < j) (hbag : thresholdBagType false j.val = true)
    {q : ℕ} (hq : q ∈ ({0, 2} : Set ℕ)) (hmod : (j.val + 1) % 4 = q) :
    fullReductionInterWeight hr hlam i j = ((q : ℝ) - 1) * lam / Real.sqrt 2 ^ (j.val - i.val) :=
  interWeight_eq_div_sqrt_two_pow_of_step
    (fun _ hk _ hj hb ↦ reductionSeqInterWeight_fullReduction_step_eq hr hlam hk hj hb)
    (fun _ hk _ hq' hm ↦ reductionSeqInterWeight_fullReduction_consec_eq hr hlam hk hq' hm)
    hi hij hbag hq hmod

/-- On edge `(0, 1)`, `fullReductionInterWeight hr hlam` equals `lam`. -/
@[simp] theorem fullReductionInterWeight_zero_one (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0) :
    fullReductionInterWeight hr hlam ⟨0, Nat.zero_lt_of_lt hr⟩ ⟨1, hr⟩ = lam :=
  interWeight_zero_one_eq_of_step hr
    (fun _ hk _ hq hm ↦ reductionSeqInterWeight_fullReduction_consec_eq hr hlam hk hq hm)

/-- On every `⊗`-bag `j` with `3 ≤ j.val`, `fullReductionInterWeight hr hlam` agrees on rows `0`
and `1`. -/
theorem fullReductionInterWeight_zero_eq_one (hr : 1 < r) {lam : ℝ} (hlam : lam ≠ 0)
    {j : Fin r} (hj : 3 ≤ j.val) (hbag : thresholdBagType false j.val = true) :
    fullReductionInterWeight hr hlam ⟨0, Nat.zero_lt_of_lt hr⟩ j =
      fullReductionInterWeight hr hlam ⟨1, hr⟩ j :=
  interWeight_zero_eq_one_of_step hr
    (fun _ hk _ hj' hb ↦ reductionSeqInterWeight_fullReduction_step_eq hr hlam hk hj' hb) hj hbag

end ExplicitWeightFormulas

/-! ### 7. Intended-Domain Joint Non-Vacuity Witness (`r = 6`, `m = 3`, `lam = 2`) -/

section Benchmark

private def reductionSeqSixBagFutureWeight (l j : Fin 6) : ℝ :=
  if l = 3 ∧ j = 5 then 3 else if l = 4 ∧ j = 5 then -5 else 0

/-- Joint non-vacuity witness on the `6`-bag threshold graph `(010101)` (`r = 6`, `lam = 2`),
certifying simultaneously the `m = 3` partial-reduction completion with distinct unprocessed weights
`3` and `-5` into bag `5` and the full `(r - 1) = 5`-step completion with exact `6`-eigenvalue
multiset `{-2, -2, 0, 2, 2, 4}` and operator spectrum `{-2, 0, 2, 4}`. -/
theorem exists_reductionSeq_sixBag_benchmark :
    (∃ εPartial : Fin 6 → Fin 6 → ℝ,
      εPartial 3 5 = 3 ∧ εPartial 4 5 = -5 ∧
      (∀ s (hs : s ≤ 3),
        reductionSeqUnitMatrix false (fourEigenUnitWeight 2) εPartial s (by omega) ∈
          (thresholdSeqGraph (fun t : Fin (6 - s) ↦
            thresholdBagType (thresholdBagType false s) t.val)).symmPattern ℝ) ∧
      (unitThresholdMatrix false (fourEigenUnitWeight 2) εPartial).charpoly.roots =
        (reductionSeqUnitMatrix false (fourEigenUnitWeight 2) εPartial 3
          (by decide)).charpoly.roots + {-2, 2, 4}) ∧
    (let hr : 1 < 6 := by decide
     let hlam : (2 : ℝ) ≠ 0 := by norm_num
     let εFull := fullReductionInterWeight hr hlam
     εFull 0 1 = 2 ∧ εFull 2 3 = -2 / Real.sqrt 2 ∧ εFull 0 5 = 1 / 2 ∧
     reductionSeqVertexWeight false (fourEigenUnitWeight 2) εFull 5 5 = 2 ∧
     (unitThresholdMatrix false (fourEigenUnitWeight 2) εFull).charpoly.roots =
       {-2, -2, 0, 2, 2, 4} ∧
     spectrum ℝ (unitThresholdMatrix false (fourEigenUnitWeight 2) εFull).mulVecLin =
       {-2, 0, 2, 4}) := by
  have hr6 : 1 < 6 := by decide
  have hlam2 : (2 : ℝ) ≠ 0 := by norm_num
  have hFut : ∀ l j : Fin 6, 3 ≤ l.val → l < j → thresholdBagType false j.val = true →
      reductionSeqSixBagFutureWeight l j ≠ 0 := by
    intro l j hl hlj hbag
    fin_cases l <;> fin_cases j <;> simp_all [reductionSeqSixBagFutureWeight]
  obtain ⟨εP, hagree, -, -, hpat, hstep⟩ :=
    exists_reductionSeq_of_one_lt hr6 hlam2 (m := 3) (by decide) (by decide) hFut
  refine ⟨⟨εP, hagree 3 5 (by decide) (by decide) (by decide),
      hagree 4 5 (by decide) (by decide) (by decide), fun s hs ↦ (hpat s hs).1, ?_⟩, ?_⟩
  · have h0 := (hstep 0 (by decide)).2.2.2.2.2.2.1
    have h1 := (hstep 1 (by decide)).2.2.2.2.2.2.1
    have h2 := (hstep 2 (by decide)).2.2.2.2.2.2.1
    rw [← reductionSeqUnitMatrix_zero false (fourEigenUnitWeight 2) εP (Nat.zero_le 6), h0, h1, h2]
    have hv0 : reductionStepEigenvalue (2 : ℝ) 0 = -2 := by norm_num [reductionStepEigenvalue_def]
    have hv1 : reductionStepEigenvalue (2 : ℝ) 1 = 2 := by norm_num [reductionStepEigenvalue_def]
    have hv2 : reductionStepEigenvalue (2 : ℝ) 2 = 4 := by norm_num [reductionStepEigenvalue_def]
    rw [hv0, hv1, hv2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · dsimp only
    let εFull := fullReductionInterWeight hr6 hlam2
    have h01 : εFull 0 1 = 2 := fullReductionInterWeight_zero_one hr6 hlam2
    have h23 : εFull 2 3 = -2 / Real.sqrt 2 := by
      simpa using fullReductionInterWeight_eq_div_sqrt_two_pow hr6 hlam2
        (i := (2 : Fin 6)) (j := (3 : Fin 6)) (by decide) (by decide) (by decide)
        (q := 0) (by simp) rfl
    have h15 : εFull 1 5 = 1 / 2 := by
      have h := fullReductionInterWeight_eq_div_sqrt_two_pow hr6 hlam2
        (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide) (by decide) (by decide)
        (q := 2) (by simp) rfl
      have hs4 : Real.sqrt 2 ^ (5 - 1) = 4 := by
        rw [show 5 - 1 = 2 + 2 from rfl, pow_add, sq, Real.mul_self_sqrt (by norm_num)]; norm_num
      change εFull 1 5 = (((2 : ℕ) : ℝ) - 1) * 2 / Real.sqrt 2 ^ (5 - 1) at h
      rw [h, hs4]; norm_num
    have h05 : εFull 0 5 = 1 / 2 :=
      (fullReductionInterWeight_zero_eq_one hr6 hlam2 (j := (5 : Fin 6))
        (by decide) (by decide)).trans h15
    have hterm : reductionSeqVertexWeight false (fourEigenUnitWeight 2) εFull 5 5 = 2 := by
      simpa using reductionSeqVertexWeight_fullReduction_terminal hr6 hlam2
    have hroots : (unitThresholdMatrix false (fourEigenUnitWeight 2) εFull).charpoly.roots =
        {-2, -2, 0, 2, 2, 4} := by
      rw [roots_charpoly_unitThresholdMatrix_fullReduction hr6 hlam2]
      have hr_mod : ¬ (6 % 4 = 0 ∨ 6 % 4 = 1) := by decide
      simp only [hr_mod, ↓reduceIte, show 6 - 1 = 5 from rfl, Multiset.range_succ,
        Multiset.range_zero, Multiset.map_cons, Multiset.map_zero, reductionStepEigenvalue_apply]
      norm_num
      simp only [← Multiset.singleton_add]
      ac_rfl
    refine ⟨h01, h23, h05, hterm, hroots, ?_⟩
    ext μ
    rw [Matrix.spectrum_real_mulVecLin_eq, Matrix.mem_spectrum_iff_mem_roots_charpoly, hroots]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

end Benchmark

end Papers.arxiv_2505_13024
