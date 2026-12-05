module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19276.LinearCRA

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Locally Sub-stochastic Weighted Automata and Normalization

Formalization of Section 5.1 (*Locally Sub-stochastic Weighted Automata*, `main.tex:528-625`) of
*Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`).

## Main definitions

* `Papers.arxiv_2510_19276.WFA.diagSim`: diagonal similarity transformation
  `M'_σ = D M_σ D⁻¹`, `λ' = λ ᵥ* D⁻¹`, `μ' = D μ` (`main.tex:578-591`).
* `zeroSubStochasticWFA`, `unitLoopSubStochasticWFA`: 1-state counterexample automata.

## Main results

* `perron_frobenius_diag_similarity` (`thm:diag-similarity`, `main.tex:553-576`): for every
  irreducible nonnegative `A` on a nonempty index type with `matrixSpectralRadius A < 1`, taking
  `D = diag(v⁻¹)` (for the Perron–Frobenius eigenvector `v > 0`) makes `B = D A D⁻¹` strictly row
  sub-stochastic with every row summing to `matrixSpectralRadius A < 1`.
* `diag_similarity_of_spectralRadius_lt_one`: general (possibly reducible) nonnegative diagonal
  normalization via `v = (I - A)⁻¹ 1 ≥ 1` and `D = diag(v⁻¹)`.
* `WFA.diagSim_series`, `WFA.diagSim_totalMatrix`, `diagSim_spectralRadius_lt_one`: semantics and
  spectral-radius invariance of diagonal similarity.
* `WFA.exists_harmonicNorm`: harmonic normalization `h = (I - M)⁻¹ μ > 0` converting any trimmed
  nonnegative WFA with `ρ(M) < 1` into an equivalent locally stochastic WFA (normalized when
  `totalMass = 1`).
* `exists_locallySubStochastic_not_stochastic_zero`, `exists_locallySubStochastic_not_finiteMass`,
  `not_iff_locallySubStochastic_literal`: counterexamples showing the literal `(⇐)` direction of
  `thm:local-substochastic` (`main.tex:612-617`) fails under the row-sum-only definition.
* `isStochasticRational_iff_exists_strictlyLocallySubStochastic_of_isStochastic`,
  `isStochasticRational_iff_exists_normalizedLocallyStochastic`,
  `isStochasticRational_iff_exists_trim_normalizedLocallyStochastic`: sharp repaired forms of
  `thm:local-substochastic`.
-/

public section

namespace Papers.arxiv_2510_19276

open Finset Matrix
open scoped BigOperators

/-! ### Diagonal similarity normalization (`thm:diag-similarity`, `main.tex:553-576`) -/

section DiagonalSimilarity

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem diag_mul_mul_diag_inv_apply (A : Matrix n n ℝ) (d : n → ℝ) (i j : n) :
    (diagonal d * A * diagonal (fun k ↦ (d k)⁻¹)) i j = d i * A i j * (d j)⁻¹ := by
  rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal]
  ring

/-- **Proposition `thm:diag-similarity`** (Perron–Frobenius normalization, `main.tex:553-576`):
let `A ∈ ℝ≥0^{n × n}` be irreducible on a nonempty index set `n` with `matrixSpectralRadius A < 1`.
Then there exists `d : n → ℝ` with `∀ i, 0 < d i` (namely `d i = (v i)⁻¹`, where `v > 0` is the
right Perron–Frobenius eigenvector of `A`) such that `B = diag(d) A diag(d)⁻¹` is strictly row
sub-stochastic, and in fact every row of `B` sums to `matrixSpectralRadius A < 1`. -/
theorem perron_frobenius_diag_similarity [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) (hr : matrixSpectralRadius A < 1) :
    ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
      IsStrictlyRowSubStochastic (diagonal d * A * diagonal (fun i ↦ (d i)⁻¹)) ∧
      ∀ i, ∑ j : n, (diagonal d * A * diagonal (fun k ↦ (d k)⁻¹)) i j =
        matrixSpectralRadius A := by
  obtain ⟨r, hrpos, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
  have hρ : matrixSpectralRadius A = r :=
    matrixSpectralRadius_eq_of_mulVec_eq_smul hA.nonneg hrpos.le hv hAv
  have hrow : ∀ i : n, ∑ j : n,
      (diagonal (fun k ↦ (v k)⁻¹) * A * diagonal (fun k ↦ ((v k)⁻¹)⁻¹)) i j =
        matrixSpectralRadius A := fun i ↦ by
    simp_rw [diag_mul_mul_diag_inv_apply, inv_inv]
    have hmul : ∑ j : n, (v i)⁻¹ * A i j * v j = (v i)⁻¹ * (A *ᵥ v) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, hAv, Pi.smul_apply, smul_eq_mul, hρ]
    field_simp [(hv i).ne']
  refine ⟨fun i ↦ (v i)⁻¹, fun i ↦ inv_pos.mpr (hv i), ?_, hrow⟩
  rw [isStrictlyRowSubStochastic_iff, isRowSubStochastic_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ (hrow i).le.trans hr.le⟩,
    Classical.arbitrary n, by rw [hrow]; exact hr⟩
  rw [diag_mul_mul_diag_inv_apply, inv_inv]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv i).le) (hA.nonneg i j)) (hv j).le

/-- General (possibly reducible) diagonal similarity normalization: for any nonnegative real
matrix `A` with `matrixSpectralRadius A < 1`, taking `v = (1 - A)⁻¹ *ᵥ 1 ≥ 1` and `d i = (v i)⁻¹`
produces a matrix `B = diag(d) A diag(d)⁻¹` whose every row sums strictly below `1`. -/
theorem diag_similarity_of_spectralRadius_lt_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : matrixSpectralRadius A < 1) :
    ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
      IsRowSubStochastic (diagonal d * A * diagonal (fun i ↦ (d i)⁻¹)) ∧
      ∀ i, ∑ j : n, (diagonal d * A * diagonal (fun k ↦ (d k)⁻¹)) i j < 1 := by
  have hinv_nn : ∀ i j, 0 ≤ (1 - A)⁻¹ i j :=
    ((matrixSpectralRadius_lt_one_iff_inv_nonneg hA).mp hr).2
  have hdet : IsUnit (1 - A).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr)
  let v : n → ℝ := (1 - A)⁻¹ *ᵥ (fun _ ↦ 1)
  have hv_ge_one : ∀ i : n, 1 ≤ v i := fun i ↦ by
    dsimp only [v]
    simp only [mulVec, dotProduct, mul_one]
    have h1le : (1 : ℝ) ≤ (1 - A)⁻¹ i i := by
      have h0 := pow_le_inv_one_sub_of_nonneg hA hr 0 i i
      simpa [pow_zero, Matrix.one_apply] using h0
    exact h1le.trans (Finset.single_le_sum (fun j _ ↦ hinv_nn i j) (Finset.mem_univ i))
  have hv_pos : ∀ i : n, 0 < v i := fun i ↦ lt_of_lt_of_le zero_lt_one (hv_ge_one i)
  have hAv : A *ᵥ v = fun i ↦ v i - 1 := by
    have h1 : (1 - A) *ᵥ v = fun _ ↦ 1 := by
      dsimp only [v]
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv (1 - A) hdet, one_mulVec]
    ext i
    have hi := congr_fun h1 i
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hi
    linarith
  have hrow : ∀ i : n,
      ∑ j : n, (diagonal (fun k ↦ (v k)⁻¹) * A * diagonal (fun k ↦ ((v k)⁻¹)⁻¹)) i j =
        1 - (v i)⁻¹ := fun i ↦ by
    simp_rw [diag_mul_mul_diag_inv_apply, inv_inv]
    have hmul : ∑ j : n, (v i)⁻¹ * A i j * v j = (v i)⁻¹ * (A *ᵥ v) i := by
      simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, hAv]
    field_simp [(hv_pos i).ne']
  refine ⟨fun i ↦ (v i)⁻¹, fun i ↦ inv_pos.mpr (hv_pos i), ?_, fun i ↦ ?_⟩
  · rw [isRowSubStochastic_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [diag_mul_mul_diag_inv_apply, inv_inv]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv_pos i).le) (hA i j)) (hv_pos j).le
    · rw [hrow i]
      linarith [inv_pos.mpr (hv_pos i)]
  · rw [hrow i]
    linarith [inv_pos.mpr (hv_pos i)]

end DiagonalSimilarity

/-! ### WFA diagonal similarity and harmonic normalization (`main.tex:578-592`) -/

section WFADiagSim

variable {α Q : Type*}

/-- Diagonal similarity transform of a WFA (`main.tex:581-586`):
`M'_a = D M_a D⁻¹`, `λ' = λ ᵥ* D⁻¹`, `μ' = D μ`. -/
noncomputable def WFA.diagSim (W : WFA α Q) (d : Q → ℝ) : WFA α Q where
  lam q := W.lam q * (d q)⁻¹
  mu a := Matrix.of fun p q ↦ d p * W.mu a p q * (d q)⁻¹
  gam q := d q * W.gam q

/-- Diagonal similarity with positive scaling preserves nonnegativity. -/
theorem WFA.diagSim_isNonneg {W : WFA α Q} (hW : W.IsNonneg)
    {d : Q → ℝ} (hd : ∀ q, 0 < d q) : (W.diagSim d).IsNonneg := by
  rw [WFA.isNonneg_iff] at hW ⊢
  refine ⟨fun q ↦ mul_nonneg (hW.1 q) (inv_nonneg.mpr (hd q).le), fun a i j ↦ ?_,
    fun q ↦ mul_nonneg (hd q).le (hW.2.2 q)⟩
  change 0 ≤ d i * W.mu a i j * (d j)⁻¹
  exact mul_nonneg (mul_nonneg (hd i).le (hW.2.1 a i j)) (inv_nonneg.mpr (hd j).le)

/-- The combined transition matrix transforms by the same diagonal similarity `D M D⁻¹`. -/
theorem WFA.diagSim_totalMatrix [Fintype α] [Fintype Q] [DecidableEq Q] (W : WFA α Q)
    (d : Q → ℝ) :
    (W.diagSim d).totalMatrix = diagonal d * W.totalMatrix * diagonal (fun q ↦ (d q)⁻¹) := by
  ext i j
  rw [WFA.totalMatrix_apply, Matrix.mul_assoc, diagonal_mul, mul_diagonal, WFA.totalMatrix_apply]
  have hterm : ∀ a : α, (W.diagSim d).mu a i j = d i * (W.mu a i j * (d j)⁻¹) := fun a ↦ by
    change d i * W.mu a i j * (d j)⁻¹ = _; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Tail weights transform by `(W.diagSim d).tail w q = d q * W.tail w q`. -/
theorem WFA.diagSim_tail [Fintype Q] (W : WFA α Q) {d : Q → ℝ}
    (hd : ∀ q, d q ≠ 0) (w : List α) (q : Q) :
    (W.diagSim d).tail w q = d q * W.tail w q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
    simp only [mulVec, dotProduct]
    have hterm : ∀ r : Q, (W.diagSim d).mu a q r * (W.diagSim d).tail w r =
        d q * (W.mu a q r * W.tail w r) := fun r ↦ by
      rw [ih r]
      change (d q * W.mu a q r * (d r)⁻¹) * (d r * W.tail w r) = _
      have hcancel : (d r)⁻¹ * d r = 1 := inv_mul_cancel₀ (hd r)
      calc d q * W.mu a q r * (d r)⁻¹ * (d r * W.tail w r)
          = d q * (W.mu a q r * ((d r)⁻¹ * d r) * W.tail w r) := by ring
        _ = d q * (W.mu a q r * W.tail w r) := by rw [hcancel, mul_one]
    simp_rw [hterm, ← Finset.mul_sum]

/-- Diagonal similarity with nonzero scaling leaves WFA semantics invariant (`main.tex:587-589`).
-/
theorem WFA.diagSim_series [Fintype Q] (W : WFA α Q) {d : Q → ℝ}
    (hd : ∀ q, d q ≠ 0) : (W.diagSim d).series = W.series := by
  funext w
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [W.diagSim_tail hd w q]
  change W.lam q * (d q)⁻¹ * (d q * W.tail w q) = W.lam q * W.tail w q
  have hcancel : (d q)⁻¹ * d q = 1 := inv_mul_cancel₀ (hd q)
  calc W.lam q * (d q)⁻¹ * (d q * W.tail w q)
      = W.lam q * ((d q)⁻¹ * d q) * W.tail w q := by ring
    _ = W.lam q * W.tail w q := by rw [hcancel, mul_one]

/-- Positive diagonal similarity preserves `matrixSpectralRadius < 1` for nonnegative matrices. -/
theorem diagSim_spectralRadius_lt_one [Fintype Q] [DecidableEq Q] {A : Matrix Q Q ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {d : Q → ℝ} (hd : ∀ q, 0 < d q) (hr : matrixSpectralRadius A < 1) :
    matrixSpectralRadius (diagonal d * A * diagonal (fun q ↦ (d q)⁻¹)) < 1 := by
  have hBnn : ∀ i j, 0 ≤ (diagonal d * A * diagonal (fun q ↦ (d q)⁻¹)) i j := fun i j ↦ by
    rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    exact mul_nonneg (hd i).le (mul_nonneg (hA i j) (inv_nonneg.mpr (hd j).le))
  have hdetA : IsUnit (1 - A).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr)
  have hinvA_nn : ∀ i j, 0 ≤ (1 - A)⁻¹ i j :=
    ((matrixSpectralRadius_lt_one_iff_inv_nonneg hA).mp hr).2
  let U : Matrix Q Q ℝ := diagonal d * (1 - A)⁻¹ * diagonal (fun q ↦ (d q)⁻¹)
  have hdd : diagonal (fun q ↦ (d q)⁻¹) * diagonal d = (1 : Matrix Q Q ℝ) := by
    rw [diagonal_mul_diagonal]
    convert Matrix.diagonal_one (α := ℝ) (n := Q) with q
    exact inv_mul_cancel₀ (hd q).ne'
  have hdd' : diagonal d * diagonal (fun q ↦ (d q)⁻¹) = (1 : Matrix Q Q ℝ) := by
    rw [diagonal_mul_diagonal]
    convert Matrix.diagonal_one (α := ℝ) (n := Q) with q
    exact mul_inv_cancel₀ (hd q).ne'
  have h1B : 1 - diagonal d * A * diagonal (fun q ↦ (d q)⁻¹) =
      diagonal d * (1 - A) * diagonal (fun q ↦ (d q)⁻¹) := by
    rw [mul_sub, mul_one, sub_mul, hdd']
  have hBU : (1 - diagonal d * A * diagonal (fun q ↦ (d q)⁻¹)) * U = 1 := by
    dsimp only [U]
    rw [h1B]
    calc diagonal d * (1 - A) * diagonal (fun q ↦ (d q)⁻¹) *
            (diagonal d * (1 - A)⁻¹ * diagonal (fun q ↦ (d q)⁻¹))
        = diagonal d * (1 - A) * (diagonal (fun q ↦ (d q)⁻¹) * diagonal d) *
            (1 - A)⁻¹ * diagonal (fun q ↦ (d q)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = diagonal d * ((1 - A) * (1 - A)⁻¹) * diagonal (fun q ↦ (d q)⁻¹) := by
            rw [hdd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv (1 - A) hdetA, Matrix.mul_one, hdd']
  have hUnn : ∀ i j, 0 ≤ U i j := fun i j ↦ by
    dsimp only [U]
    rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    exact mul_nonneg (hd i).le (mul_nonneg (hinvA_nn i j) (inv_nonneg.mpr (hd j).le))
  exact matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hBnn hBU hUnn

/-- **Harmonic normalization**: any trimmed nonnegative WFA `W` with
`matrixSpectralRadius W.totalMatrix < 1` admits a positive diagonal similarity `W'` that is
locally stochastic (`∀ q, (∑ a, ∑ q', W'.mu a q q') + W'.gam q = 1`), preserves `series` and
`matrixSpectralRadius < 1`, and satisfies
`∑ q, W'.lam q = W.lam ⬝ᵥ ((1 - W.totalMatrix)⁻¹ *ᵥ W.gam)`. -/
theorem WFA.exists_harmonicNorm [Fintype α] [Fintype Q] [DecidableEq Q]
    {W : WFA α Q} (hW : W.IsNonneg) (htrim : W.IsTrim)
    (hr : matrixSpectralRadius W.totalMatrix < 1) :
    ∃ W' : WFA α Q, W'.IsLocallyStochastic ∧ matrixSpectralRadius W'.totalMatrix < 1 ∧
      W'.series = W.series ∧
      ∑ q : Q, W'.lam q = W.lam ⬝ᵥ ((1 - W.totalMatrix)⁻¹ *ᵥ W.gam) := by
  have hW' := WFA.isNonneg_iff.mp hW
  have hMnn := W.totalMatrix_nonneg hW
  have hinv_nn : ∀ i j, 0 ≤ (1 - W.totalMatrix)⁻¹ i j :=
    ((matrixSpectralRadius_lt_one_iff_inv_nonneg hMnn).mp hr).2
  have hdet : IsUnit (1 - W.totalMatrix).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hMnn hr)
  let h : Q → ℝ := (1 - W.totalMatrix)⁻¹ *ᵥ W.gam
  have hh_pos : ∀ q : Q, 0 < h q := fun q ↦ by
    rcases (WFA.isCoReachable_iff.mp ((WFA.isTrim_iff.mp htrim q).2)) with ⟨k, r, hkpos, hgampos⟩
    have hle : (W.totalMatrix ^ k) q r ≤ (1 - W.totalMatrix)⁻¹ q r :=
      pow_le_inv_one_sub_of_nonneg hMnn hr k q r
    have hterm : 0 < (1 - W.totalMatrix)⁻¹ q r * W.gam r :=
      mul_pos (lt_of_lt_of_le hkpos hle) hgampos
    dsimp only [h]
    simp only [mulVec, dotProduct]
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hinv_nn q j) (hW'.2.2 j)) (Finset.mem_univ r))
  have hh_eq : W.totalMatrix *ᵥ h + W.gam = h := by
    have h1 : (1 - W.totalMatrix) *ᵥ h = W.gam := by
      dsimp only [h]
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv (1 - W.totalMatrix) hdet, one_mulVec]
    ext q
    have hq := congr_fun h1 q
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hq
    simp only [Pi.add_apply]
    linarith
  let d : Q → ℝ := fun q ↦ (h q)⁻¹
  have hd_pos : ∀ q, 0 < d q := fun q ↦ inv_pos.mpr (hh_pos q)
  refine ⟨W.diagSim d, ?_, ?_, W.diagSim_series (fun q ↦ (hd_pos q).ne'), ?_⟩
  · rw [WFA.isLocallyStochastic_iff]
    refine ⟨W.diagSim_isNonneg hW hd_pos, fun q ↦ ?_⟩
    have hsum_eq : ∑ a : α, ∑ q' : Q, (W.diagSim d).mu a q q' =
        ∑ q' : Q, (W.diagSim d).totalMatrix q q' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      exact (WFA.totalMatrix_apply (W.diagSim d) q q').symm
    rw [hsum_eq, W.diagSim_totalMatrix]
    have hrow : ∑ q' : Q, (diagonal d * W.totalMatrix * diagonal (fun k ↦ (d k)⁻¹)) q q' =
        (h q)⁻¹ * (W.totalMatrix *ᵥ h) q := by
      simp_rw [diag_mul_mul_diag_inv_apply, d, inv_inv]
      simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hrow]
    change (h q)⁻¹ * (W.totalMatrix *ᵥ h) q + (h q)⁻¹ * W.gam q = 1
    rw [← mul_add]
    have hq := congr_fun hh_eq q
    simp only [Pi.add_apply] at hq
    rw [hq, inv_mul_cancel₀ (hh_pos q).ne']
  · rw [W.diagSim_totalMatrix]
    exact diagSim_spectralRadius_lt_one hMnn hd_pos hr
  · simp only [WFA.diagSim, d, inv_inv, dotProduct, h]

/-- A locally stochastic WFA with `matrixSpectralRadius W.totalMatrix < 1` has total mass equal to
`∑ q, W.lam q`. -/
theorem WFA.hasSum_of_isLocallyStochastic [Fintype α] [Fintype Q]
    {W : WFA α Q} (hloc : W.IsLocallyStochastic) (hr : matrixSpectralRadius W.totalMatrix < 1) :
    HasSum W.series (∑ q : Q, W.lam q) := by
  classical
  rw [WFA.isLocallyStochastic_iff] at hloc
  have hsum := W.hasSum_of_spectralRadius_lt_one hloc.1 hr
  have hdet : IsUnit (1 - W.totalMatrix).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one
      (W.totalMatrix_nonneg hloc.1) hr)
  have h1 : (1 - W.totalMatrix) *ᵥ (fun _ ↦ (1 : ℝ)) = W.gam := by
    rw [sub_mulVec, one_mulVec]
    ext q
    simp only [Pi.sub_apply, mulVec, dotProduct, mul_one]
    have hq := hloc.2 q
    have hrow : ∑ q' : Q, W.totalMatrix q q' = ∑ a : α, ∑ q' : Q, W.mu a q q' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ ↦ W.totalMatrix_apply q q'
    rw [hrow]
    linarith
  have hinv : (1 - W.totalMatrix)⁻¹ *ᵥ W.gam = fun _ ↦ (1 : ℝ) := by
    rw [← h1, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  rw [hinv] at hsum
  simpa [dotProduct] using hsum

/-- Any locally stochastic WFA has partial length-grouped sums bounded by `∑ q, W.lam q`, hence
always has finite mass (`Summable W.series`). -/
theorem WFA.summable_of_isLocallyStochastic [Fintype α] [Fintype Q]
    {W : WFA α Q} (hloc : W.IsLocallyStochastic) : Summable W.series := by
  classical
  rw [WFA.isLocallyStochastic_iff] at hloc
  have hW' := WFA.isNonneg_iff.mp hloc.1
  have hMnn := W.totalMatrix_nonneg hloc.1
  rw [summable_list_iff_summable_length (W.series_nonneg hloc.1)]
  simp_rw [W.sum_series_length]
  have hnonneg : ∀ k : ℕ, 0 ≤ W.lam ⬝ᵥ (W.totalMatrix ^ k *ᵥ W.gam) := fun k ↦ by
    simp only [dotProduct, mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW'.1 i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg_of_nonneg hMnn k i j) (hW'.2.2 j))
  have h1 : (1 - W.totalMatrix) *ᵥ (fun _ ↦ (1 : ℝ)) = W.gam := by
    rw [sub_mulVec, one_mulVec]
    ext q
    simp only [Pi.sub_apply, mulVec, dotProduct, mul_one]
    have hq := hloc.2 q
    have hrow : ∑ q' : Q, W.totalMatrix q q' = ∑ a : α, ∑ q' : Q, W.mu a q q' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ ↦ W.totalMatrix_apply q q'
    rw [hrow]
    linarith
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, W.lam ⬝ᵥ (W.totalMatrix ^ k *ᵥ W.gam) =
      W.lam ⬝ᵥ (fun _ ↦ 1) - W.lam ⬝ᵥ (W.totalMatrix ^ N *ᵥ (fun _ ↦ 1)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← h1, mulVec_mulVec, mul_sub, Matrix.mul_one,
        sub_mulVec, dotProduct_sub, ← pow_succ]
      ring
  refine summable_of_sum_range_le hnonneg (c := ∑ q : Q, W.lam q) fun N ↦ ?_
  rw [htel N]
  have htail_nn : 0 ≤ W.lam ⬝ᵥ (W.totalMatrix ^ N *ᵥ (fun _ ↦ 1)) := by
    simp only [dotProduct, mulVec, mul_one]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW'.1 i)
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg_of_nonneg hMnn N i j)
  have hdot1 : W.lam ⬝ᵥ (fun _ ↦ (1 : ℝ)) = ∑ q : Q, W.lam q := by simp [dotProduct]
  linarith

end WFADiagSim

/-! ### Theorem `thm:local-substochastic`: Counterexamples to literal `(⇐)` and sharp repairs -/

section LocalSubStochasticChar

/-- Zero 1-state WFA: strictly locally sub-stochastic, yet its semantics is `0` (not stochastic).
-/
def zeroSubStochasticWFA : WFA Unit (Fin 1) where
  lam := ![0]
  mu _ := 0
  gam := ![0]

/-- Unit-loop 1-state WFA: locally sub-stochastic (`M = [[1]]`), yet assigns weight `1` to every
word `a^n` (not even finite-mass). -/
def unitLoopSubStochasticWFA : WFA Unit (Fin 1) where
  lam := ![1]
  mu _ := 1
  gam := ![1]

/-- **Counterexample 1 to literal `thm:local-substochastic`** (`main.tex:612-617`): there exists a
strictly locally sub-stochastic WFA whose language is identically zero and hence not stochastic. -/
theorem exists_locallySubStochastic_not_stochastic_zero :
    ∃ W : WFA Unit (Fin 1), W.IsStrictlyLocallySubStochastic ∧ ¬IsStochastic W.series := by
  refine ⟨zeroSubStochasticWFA, ?_, ?_⟩
  · rw [WFA.isStrictlyLocallySubStochastic_iff, WFA.isNonneg_iff,
      isStrictlyRowSubStochastic_iff, isRowSubStochastic_iff]
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num [zeroSubStochasticWFA],
      fun _ i j ↦ by fin_cases i; fin_cases j; norm_num [zeroSubStochasticWFA],
      fun i ↦ by fin_cases i; norm_num [zeroSubStochasticWFA]⟩,
      ⟨fun i j ↦ by simp [WFA.totalMatrix_apply, zeroSubStochasticWFA],
       fun i ↦ by simp [WFA.totalMatrix_apply, zeroSubStochasticWFA]⟩,
      0, by simp [WFA.totalMatrix_apply, zeroSubStochasticWFA]⟩
  · intro hst
    have hzero : zeroSubStochasticWFA.series = 0 := by
      funext w
      simp [Cslib.Automata.Weighted.Rep.series, dotProduct, zeroSubStochasticWFA]
    rw [hzero] at hst
    exact one_ne_zero (hst.hasSum.unique hasSum_zero)

/-- **Counterexample 2 to literal `thm:local-substochastic`** (`main.tex:612-617`): there exists a
locally sub-stochastic WFA whose language assigns weight `1` to every word and is not finite-mass.
-/
theorem exists_locallySubStochastic_not_finiteMass :
    ∃ W : WFA Unit (Fin 1), W.IsLocallySubStochastic ∧ ¬IsFiniteMass W.series := by
  refine ⟨unitLoopSubStochasticWFA, ?_, ?_⟩
  · rw [WFA.isLocallySubStochastic_iff, WFA.isNonneg_iff, isRowSubStochastic_iff]
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num [unitLoopSubStochasticWFA],
      fun _ i j ↦ by fin_cases i; fin_cases j; norm_num [unitLoopSubStochasticWFA],
      fun i ↦ by fin_cases i; norm_num [unitLoopSubStochasticWFA]⟩,
      fun i j ↦ by fin_cases i; fin_cases j; simp [WFA.totalMatrix_apply, unitLoopSubStochasticWFA],
      fun i ↦ by fin_cases i; simp [WFA.totalMatrix_apply, unitLoopSubStochasticWFA]⟩
  · intro hfin
    rw [isFiniteMass_iff] at hfin
    have htail : ∀ w : List Unit, unitLoopSubStochasticWFA.tail w 0 = 1 := fun w ↦ by
      induction w with
      | nil => simp [Cslib.Automata.Weighted.Rep.tail, unitLoopSubStochasticWFA]
      | cons _ w ih =>
        rw [Cslib.Automata.Weighted.Rep.tail]
        simp only [mulVec, dotProduct, Fin.sum_univ_one]
        rw [ih]
        simp [unitLoopSubStochasticWFA]
    have hser : ∀ w : List Unit, unitLoopSubStochasticWFA.series w = 1 := fun w ↦ by
      rw [Cslib.Automata.Weighted.Rep.series]
      simp only [dotProduct, Fin.sum_univ_one]
      rw [htail w]
      simp [unitLoopSubStochasticWFA]
    have hlen : Summable (fun n : ℕ ↦ ∑ v : Fin n → Unit,
        unitLoopSubStochasticWFA.series (List.ofFn v)) :=
      (summable_list_iff_summable_length
        (fun w ↦ by rw [hser w]; exact zero_le_one)).mp hfin
    have hone : (fun n : ℕ ↦ ∑ v : Fin n → Unit,
        unitLoopSubStochasticWFA.series (List.ofFn v)) = fun _ ↦ (1 : ℝ) := by
      ext n
      simp [hser]
    rw [hone] at hlen
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlen.tendsto_atTop_zero)

/-- Disproof of the literal biconditional in `thm:local-substochastic` (`main.tex:612-617`) under
the row-sum-only definition of local sub-stochasticity. -/
theorem not_iff_locallySubStochastic_literal :
    ¬∀ f : QuantLang Unit, IsStochasticRational f ↔
      ∃ (n : ℕ) (W : WFA Unit (Fin n)), W.IsLocallySubStochastic ∧ W.series = f := by
  intro hall
  obtain ⟨W, hsub, hnstoch⟩ := exists_locallySubStochastic_not_stochastic_zero
  rw [WFA.isStrictlyLocallySubStochastic_iff, isStrictlyRowSubStochastic_iff] at hsub
  have hloc : W.IsLocallySubStochastic :=
    WFA.isLocallySubStochastic_iff.mpr ⟨hsub.1, hsub.2.1⟩
  have hrat := (hall W.series).mpr ⟨1, W, hloc, rfl⟩
  exact hnstoch (isStochasticRational_iff.mp hrat).1

/-- **Sharp Repair 1 of `thm:local-substochastic`** (`main.tex:612-617`, for stochastic languages):
a stochastic language `f` belongs to `S^{rat}_{ℝ≥0}(α*)` if and only if it is realized by a
strictly locally sub-stochastic WFA (equivalently, a locally sub-stochastic WFA). -/
theorem isStochasticRational_iff_exists_strictlyLocallySubStochastic_of_isStochastic
    {α : Type*} [Fintype α] {f : QuantLang α} (hf : IsStochastic f) :
    IsStochasticRational f ↔
      ∃ (n : ℕ) (W : WFA α (Fin n)), W.IsStrictlyLocallySubStochastic ∧ W.series = f := by
  rw [isStochasticRational_iff, isRationalNonneg_iff]
  constructor
  · rintro ⟨_, ⟨n₀, W₀, hW₀, rfl⟩⟩
    obtain ⟨n, W₁, hW₁, htrim, hser₁⟩ := W₀.exists_trim_equiv hW₀
    have hsum₁ : Summable W₁.series := hser₁ ▸ hf.summable
    have hr₁ : matrixSpectralRadius W₁.totalMatrix < 1 :=
      W₁.spectralRadius_lt_one_of_summable_of_isTrim hW₁ htrim hsum₁
    obtain ⟨d, hd, hsub, hstrict⟩ :=
      diag_similarity_of_spectralRadius_lt_one (W₁.totalMatrix_nonneg hW₁) hr₁
    have hne : Nonempty (Fin n) := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      have h0 : W₁.series = 0 := by
        funext w
        simp [Cslib.Automata.Weighted.Rep.series, dotProduct]
      rw [← hser₁, h0] at hf
      exact one_ne_zero (hf.hasSum.unique hasSum_zero)
    refine ⟨n, W₁.diagSim d, ?_, (W₁.diagSim_series fun q ↦ (hd q).ne').trans hser₁⟩
    rw [WFA.isStrictlyLocallySubStochastic_iff, isStrictlyRowSubStochastic_iff,
      W₁.diagSim_totalMatrix]
    exact ⟨W₁.diagSim_isNonneg hW₁ hd, hsub, Classical.arbitrary (Fin n), hstrict _⟩
  · rintro ⟨n, W, hW, rfl⟩
    rw [WFA.isStrictlyLocallySubStochastic_iff] at hW
    exact ⟨hf, ⟨n, W, hW.1, rfl⟩⟩

/-- **Sharp Repair 2 of `thm:local-substochastic`** (`main.tex:612-617`, unconditional on `f`):
a quantitative language `f` belongs to `S^{rat}_{ℝ≥0}(α*)` if and only if it is realized by a
normalized locally stochastic WFA with `matrixSpectralRadius W.totalMatrix < 1`. -/
theorem isStochasticRational_iff_exists_normalizedLocallyStochastic
    {α : Type*} [Fintype α] (f : QuantLang α) :
    IsStochasticRational f ↔
      ∃ (n : ℕ) (W : WFA α (Fin n)),
        W.IsNormalizedLocallyStochastic ∧ matrixSpectralRadius W.totalMatrix < 1 ∧
          W.series = f := by
  rw [isStochasticRational_iff, isRationalNonneg_iff]
  constructor
  · rintro ⟨hf, ⟨n₀, W₀, hW₀, rfl⟩⟩
    obtain ⟨n, W₁, hW₁, htrim, hser₁⟩ := W₀.exists_trim_equiv hW₀
    have hsum₁ : HasSum W₁.series 1 := hser₁ ▸ hf.hasSum
    have hr₁ : matrixSpectralRadius W₁.totalMatrix < 1 :=
      W₁.spectralRadius_lt_one_of_summable_of_isTrim hW₁ htrim hsum₁.summable
    obtain ⟨W', hloc', hr', hser', hlam'⟩ := W₁.exists_harmonicNorm hW₁ htrim hr₁
    have htot : W₁.lam ⬝ᵥ ((1 - W₁.totalMatrix)⁻¹ *ᵥ W₁.gam) = 1 :=
      (W₁.hasSum_of_spectralRadius_lt_one hW₁ hr₁).unique hsum₁
    exact ⟨n, W', WFA.isNormalizedLocallyStochastic_iff.mpr ⟨hloc', hlam'.trans htot⟩, hr',
      hser'.trans hser₁⟩
  · rintro ⟨n, W, hnorm, hr, rfl⟩
    rw [WFA.isNormalizedLocallyStochastic_iff] at hnorm
    have hW := (WFA.isLocallyStochastic_iff.mp hnorm.1).1
    have hsum := W.hasSum_of_isLocallyStochastic hnorm.1 hr
    rw [hnorm.2] at hsum
    exact ⟨isStochastic_mk (W.series_nonneg hW) hsum, ⟨n, W, hW, rfl⟩⟩

/-- **Sharp Repair 3 of `thm:local-substochastic`** (purely local + graph-reachability form,
requiring no explicit spectral-radius hypothesis): a quantitative language `f` belongs to
`S^{rat}_{ℝ≥0}(α*)` if and only if it is realized by a trimmed normalized locally stochastic WFA.
-/
theorem isStochasticRational_iff_exists_trim_normalizedLocallyStochastic
    {α : Type*} [Fintype α] (f : QuantLang α) :
    IsStochasticRational f ↔
      ∃ (n : ℕ) (W : WFA α (Fin n)),
        W.IsNormalizedLocallyStochastic ∧ W.IsTrim ∧ W.series = f := by
  rw [isStochasticRational_iff, isRationalNonneg_iff]
  constructor
  · rintro ⟨hf, ⟨n₀, W₀, hW₀, rfl⟩⟩
    obtain ⟨n, W₁, hW₁, htrim, hser₁⟩ := W₀.exists_trim_equiv hW₀
    have hW₁' := WFA.isNonneg_iff.mp hW₁
    have hsum₁ : HasSum W₁.series 1 := hser₁ ▸ hf.hasSum
    have hr₁ : matrixSpectralRadius W₁.totalMatrix < 1 :=
      W₁.spectralRadius_lt_one_of_summable_of_isTrim hW₁ htrim hsum₁.summable
    have hMnn := W₁.totalMatrix_nonneg hW₁
    have hinv_nn : ∀ i j, 0 ≤ (1 - W₁.totalMatrix)⁻¹ i j :=
      ((matrixSpectralRadius_lt_one_iff_inv_nonneg hMnn).mp hr₁).2
    have hdet : IsUnit (1 - W₁.totalMatrix).det :=
      isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hMnn hr₁)
    let h : Fin n → ℝ := (1 - W₁.totalMatrix)⁻¹ *ᵥ W₁.gam
    have hh_pos : ∀ q : Fin n, 0 < h q := fun q ↦ by
      rcases WFA.isCoReachable_iff.mp ((WFA.isTrim_iff.mp htrim q).2) with ⟨k, r, hkpos, hgampos⟩
      have hle : (W₁.totalMatrix ^ k) q r ≤ (1 - W₁.totalMatrix)⁻¹ q r :=
        pow_le_inv_one_sub_of_nonneg hMnn hr₁ k q r
      dsimp only [h]; simp only [mulVec, dotProduct]
      exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hkpos hle) hgampos)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hinv_nn q j) (hW₁'.2.2 j)) (Finset.mem_univ r))
    let d : Fin n → ℝ := fun q ↦ (h q)⁻¹
    have hd_pos : ∀ q, 0 < d q := fun q ↦ inv_pos.mpr (hh_pos q)
    let W' := W₁.diagSim d
    have hpow' : ∀ (k : ℕ) (i j : Fin n),
        (W'.totalMatrix ^ k) i j = d i * (W₁.totalMatrix ^ k) i j * (d j)⁻¹ := by
      intro k
      induction k with
      | zero =>
        intro i j
        rw [pow_zero, pow_zero, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hd_pos i).ne']
        · simp [hij]
      | succ k ih =>
        intro i j
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        have hstep : ∀ r : Fin n, (W'.totalMatrix ^ k) i r * W'.totalMatrix r j =
            d i * ((W₁.totalMatrix ^ k) i r * W₁.totalMatrix r j) * (d j)⁻¹ := fun r ↦ by
          rw [ih i r, W₁.diagSim_totalMatrix, diag_mul_mul_diag_inv_apply]
          have hcancel : (d r)⁻¹ * d r = 1 := inv_mul_cancel₀ (hd_pos r).ne'
          calc d i * (W₁.totalMatrix ^ k) i r * (d r)⁻¹ * (d r * W₁.totalMatrix r j * (d j)⁻¹)
              = d i * ((W₁.totalMatrix ^ k) i r * ((d r)⁻¹ * d r) * W₁.totalMatrix r j) *
                  (d j)⁻¹ := by ring
            _ = d i * ((W₁.totalMatrix ^ k) i r * W₁.totalMatrix r j) * (d j)⁻¹ := by
                rw [hcancel, mul_one]
        simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum]
    have htrim' : W'.IsTrim := by
      rw [WFA.isTrim_iff]
      intro q
      rcases WFA.isTrim_iff.mp htrim q with ⟨hreach, hcoreach⟩
      rcases WFA.isReachable_iff.mp hreach with ⟨k₁, p₁, hlam₁, hpos₁⟩
      rcases WFA.isCoReachable_iff.mp hcoreach with ⟨k₂, r₂, hpos₂, hgam₂⟩
      rw [WFA.isReachable_iff, WFA.isCoReachable_iff]
      refine ⟨⟨k₁, p₁, mul_pos hlam₁ (inv_pos.mpr (hd_pos p₁)), ?_⟩,
        ⟨k₂, r₂, ?_, mul_pos (hd_pos r₂) hgam₂⟩⟩
      · rw [hpow']; exact mul_pos (mul_pos (hd_pos p₁) hpos₁) (inv_pos.mpr (hd_pos q))
      · rw [hpow']; exact mul_pos (mul_pos (hd_pos q) hpos₂) (inv_pos.mpr (hd_pos r₂))
    have hh_eq : W₁.totalMatrix *ᵥ h + W₁.gam = h := by
      have h1 : (1 - W₁.totalMatrix) *ᵥ h = W₁.gam := by
        dsimp only [h]
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv (1 - W₁.totalMatrix) hdet, one_mulVec]
      ext q
      have hq := congr_fun h1 q
      simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hq
      simp only [Pi.add_apply]; linarith
    have hloc' : W'.IsLocallyStochastic := by
      rw [WFA.isLocallyStochastic_iff]
      refine ⟨W₁.diagSim_isNonneg hW₁ hd_pos, fun q ↦ ?_⟩
      have hsum_eq : ∑ a : α, ∑ q' : Fin n, W'.mu a q q' = ∑ q' : Fin n, W'.totalMatrix q q' := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q' _ ↦ (W'.totalMatrix_apply q q').symm
      rw [hsum_eq, W₁.diagSim_totalMatrix]
      have hrow : ∑ q' : Fin n, (diagonal d * W₁.totalMatrix * diagonal (fun k ↦ (d k)⁻¹)) q q' =
          (h q)⁻¹ * (W₁.totalMatrix *ᵥ h) q := by
        simp_rw [diag_mul_mul_diag_inv_apply, d, inv_inv]
        simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hrow]
      change (h q)⁻¹ * (W₁.totalMatrix *ᵥ h) q + (h q)⁻¹ * W₁.gam q = 1
      rw [← mul_add]
      have hq := congr_fun hh_eq q
      simp only [Pi.add_apply] at hq
      rw [hq, inv_mul_cancel₀ (hh_pos q).ne']
    have htot : W₁.lam ⬝ᵥ ((1 - W₁.totalMatrix)⁻¹ *ᵥ W₁.gam) = 1 :=
      (W₁.hasSum_of_spectralRadius_lt_one hW₁ hr₁).unique hsum₁
    have hlam' : ∑ q : Fin n, W'.lam q = 1 := by
      simpa only [W', WFA.diagSim, d, inv_inv, dotProduct] using htot
    exact ⟨n, W', WFA.isNormalizedLocallyStochastic_iff.mpr ⟨hloc', hlam'⟩, htrim',
      (W₁.diagSim_series fun q ↦ (hd_pos q).ne').trans hser₁⟩
  · rintro ⟨n, W, hnorm, htrim, rfl⟩
    rw [WFA.isNormalizedLocallyStochastic_iff] at hnorm
    have hW := (WFA.isLocallyStochastic_iff.mp hnorm.1).1
    have hsum_fin := W.summable_of_isLocallyStochastic hnorm.1
    have hr := W.spectralRadius_lt_one_of_summable_of_isTrim hW htrim hsum_fin
    have hsum := W.hasSum_of_isLocallyStochastic hnorm.1 hr
    rw [hnorm.2] at hsum
    exact ⟨isStochastic_mk (W.series_nonneg hW) hsum, ⟨n, W, hW, rfl⟩⟩

end LocalSubStochasticChar

end Papers.arxiv_2510_19276
