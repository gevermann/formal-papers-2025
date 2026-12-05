module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Gelfand Matrix Classes and Hawkes Interaction Matrices (`arXiv:2505.15253v1`)

Foundational matrix-norm, spectral-radius, and parameter-constant infrastructure for Théo Leblanc,
*Exponential moments for Hawkes processes under minimal assumptions*
(`moment_exp_ECP_post_print.tex`, lines 95–173).

Using the canonical `[DecidableEq M]`-free `ℓ^∞` operator norm `Matrix.linftyOpNorm` (maximum
absolute row sum), we formalize the quantitative Gelfand power-decay class `InGelfandClass A r K`
(`A ∈ Ge(r, K)`), iterated matrix-vector norm bounds, Gelfand's spectral radius formula connecting
`Matrix.linftyOpNorm (A ^ n) ^ n⁻¹` to `Matrix.perronRoot A`, the multivariate Hawkes `L¹`
interaction matrix `hawkesMatrix` (with `L¹` finiteness guarding
`ENNReal.toReal ⊤ = 0`), the subcritical spectral-radius assumption
`SatisfiesAssumptionOne`, the exponential-moment constants
`hawkesC` and `hawkesXi`, and a concrete `Fin 2` non-normal
Hawkes witness whose `ℓ^∞` norm exceeds `1` while its Perron root is `1 / 2 < 1`.

## Main declarations

* `linftyOpNorm_zero`, `linftyOpNorm_eq_sup'_sum_abs`, `linftyOpNorm_eq_of_nonneg`,
  `row_sum_abs_le_linftyOpNorm`, `linftyOpNorm_le_iff`,
  `norm_mulVec_le_linftyOpNorm`, `linftyOpNorm_eq_opNorm`.
* `InGelfandClass`, `inGelfandClass_iff`,
  `InGelfandClass.norm_mulVec_iterate_le`, `InGelfandClass.mulVec_iterate_ones_le`,
  `InGelfandClass.mulVec_iterate_ones_apply_le`, `mulVec_iterate_nonneg`,
  `tendsto_linftyOpNorm_pow_rpow_perronRoot`,
  `exists_inGelfandClass_of_perronRoot_lt`, `perronRoot_le_of_inGelfandClass`,
  `inGelfandClass_of_subsingleton`, `inGelfandClass_zero`.
* `hawkesL1NormENN`, `hawkesMatrix`,
  `SatisfiesAssumptionOne`, `HawkesMatrixInGe`,
  `SatisfiesAssumptionOne.exists_hawkesMatrixInGe`,
  `HawkesMatrixInGe.satisfiesAssumptionOne`.
* `hawkesC`, `hawkesXi`, `one_le_hawkesC`,
  `hawkesC_pos`, `one_lt_one_add_div_two_mul`,
  `hawkesXi_pos`, `hawkesXi_lt_log_inv`,
  `exp_mul_hawkesXi_mul_hawkesC`, `hawkesC_mono_right`,
  `hawkesC_monotoneOn_left`, `tendsto_hawkesXi_zero_right`.
* `finTwoNonNormalHawkesMatrix`, `finTwoNonNormalHawkesKernel`,
  `perronRoot_finTwoNonNormalHawkesMatrix`,
  `one_lt_linftyOpNorm_finTwoNonNormalHawkesMatrix`,
  `exists_gt_one_inGelfandClass_finTwoNonNormalHawkesMatrix`,
  `one_lt_of_inGelfandClass_finTwoNonNormalHawkesMatrix`,
  `satisfiesAssumptionOne_finTwoNonNormalHawkesKernel`.

## Source correspondence

Corresponds to `moment_exp_ECP_post_print.tex`, Section 1
( through line 173):
*  (lines 119–121): `hawkesL1NormENN`,
  `hawkesMatrix`, `SatisfiesAssumptionOne` (including explicit
  `L¹` finiteness `hawkesL1NormENN h m' m < ⊤` to guard `ENNReal.toReal ⊤ = 0`).
*  (lines 133–139, 168): `Matrix.linftyOpNorm`, `linftyOpNorm_eq_sup'_sum_abs`,
  `InGelfandClass`, `InGelfandClass.norm_mulVec_iterate_le`,
  `InGelfandClass.mulVec_iterate_ones_le`, `HawkesMatrixInGe`.
* Gelfand's theorem and subcritical consequences (line 141):
  `tendsto_linftyOpNorm_pow_rpow_perronRoot`,
  `exists_inGelfandClass_of_perronRoot_lt`, `perronRoot_le_of_inGelfandClass`,
  `SatisfiesAssumptionOne.exists_hawkesMatrixInGe`,
  `HawkesMatrixInGe.satisfiesAssumptionOne`.
* Exponential-moment constants in , , and
   (lines 147–165): `hawkesC`,
  `hawkesXi`, `one_lt_one_add_div_two_mul`,
  `hawkesXi_pos`, `hawkesXi_lt_log_inv`,
  `exp_mul_hawkesXi_mul_hawkesC`, `hawkesC_mono_right`,
  `hawkesC_monotoneOn_left`, `hawkesC_zero_right`,
  `tendsto_hawkesXi_zero_right`.
* Univariate and zero-interaction special cases (lines 162–165):
  `inGelfandClass_of_subsingleton`, `inGelfandClass_of_subsingleton_of_nonneg`,
  `inGelfandClass_zero`, `hawkesMatrixInGe_zero`,
  `satisfiesAssumptionOne_zero`.
-/

@[expose] public section

noncomputable section

open scoped Matrix NNReal ENNReal Topology
open Filter MeasureTheory Matrix Set

namespace Papers.arxiv_2505_15253

/-! ### 1. Supplementary lemmas for `Matrix.linftyOpNorm` on real square matrices -/

section LinftyOpNorm

variable {M : Type*} [Fintype M]

@[simp, grind =]
theorem linftyOpNorm_zero : Matrix.linftyOpNorm (0 : Matrix M M ℝ) = 0 := by
  simp [Matrix.linftyOpNorm_def]

/-- On a nonempty finite index type, `Matrix.linftyOpNorm A` equals the maximum absolute row sum
`max_i ∑_j |A i j|`. -/
theorem linftyOpNorm_eq_sup'_sum_abs [Nonempty M] (A : Matrix M M ℝ) :
    Matrix.linftyOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |A i j|) := by
  rw [Matrix.linftyOpNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  refine (Finset.univ.apply_sup'_eq_sup'_comp Finset.univ_nonempty
    (f := fun i : M ↦ ∑ j : M, ‖A i j‖₊) (fun x : ℝ≥0 ↦ (x : ℝ))
    (fun _ _ ↦ NNReal.coe_max _ _)).trans ?_
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [NNReal.coe_sum]

/-- On a nonempty finite index type, the `ℓ^∞` operator norm of an entrywise nonnegative matrix
equals its maximum row sum `max_i ∑_j A i j`. -/
theorem linftyOpNorm_eq_of_nonneg [Nonempty M] {A : Matrix M M ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.linftyOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) := by
  rw [linftyOpNorm_eq_sup'_sum_abs]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA i j)

/-- Every absolute row sum `∑ j, |A i j|` is bounded above by `Matrix.linftyOpNorm A`. -/
theorem row_sum_abs_le_linftyOpNorm (A : Matrix M M ℝ) (i : M) :
    ∑ j : M, |A i j| ≤ Matrix.linftyOpNorm A := by
  have hle : (∑ j : M, ‖A i j‖₊) ≤ Finset.univ.sup fun k : M ↦ ∑ j : M, ‖A k j‖₊ :=
    Finset.le_sup (f := fun k : M ↦ ∑ j : M, ‖A k j‖₊) (Finset.mem_univ i)
  simpa [Matrix.linftyOpNorm_def, NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle

/-- For `c ≥ 0`, `Matrix.linftyOpNorm A ≤ c` holds if and only if every absolute row sum of `A` is
at most `c`. -/
theorem linftyOpNorm_le_iff {A : Matrix M M ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Matrix.linftyOpNorm A ≤ c ↔ ∀ i : M, ∑ j : M, |A i j| ≤ c := by
  constructor
  · exact fun h i ↦ (row_sum_abs_le_linftyOpNorm A i).trans h
  · intro h
    rw [Matrix.linftyOpNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mk]
    simpa using h i

/-- Under `Matrix.linftyOpNormedAddCommGroup`, `Matrix.linftyOpNorm A` coincides with `‖A‖`. -/
theorem linftyOpNorm_eq_opNorm (A : Matrix M M ℝ) :
    let _ : NormedAddCommGroup (Matrix M M ℝ) := Matrix.linftyOpNormedAddCommGroup
    Matrix.linftyOpNorm A = ‖A‖ := by
  let _ : NormedAddCommGroup (Matrix M M ℝ) := Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linftyOpNorm_def]
  exact (Matrix.linfty_opNorm_def A).symm

/-- The `ℓ^∞` vector norm of `A *ᵥ v` is bounded by `Matrix.linftyOpNorm A * ‖v‖`. -/
theorem norm_mulVec_le_linftyOpNorm (A : Matrix M M ℝ) (v : M → ℝ) :
    ‖A *ᵥ v‖ ≤ Matrix.linftyOpNorm A * ‖v‖ := by
  let _ : NormedAddCommGroup (Matrix M M ℝ) := Matrix.linftyOpNormedAddCommGroup
  rw [linftyOpNorm_eq_opNorm]
  exact Matrix.linfty_opNorm_mulVec A v

end LinftyOpNorm

/-! ### 2. The quantitative Gelfand power-decay class `Ge(r, K)` -/

section GelfandClass

variable {M : Type*} [Fintype M]

/-- Quantitative Gelfand power-decay property `A ∈ Ge(r, K)`: `0 ≤ r`, `0 ≤ K`, and
`Matrix.linftyOpNorm (A ^ n) ≤ K * r ^ n` for every positive integer `n ≥ 1`. -/
def InGelfandClass (A : Matrix M M ℝ) (r K : ℝ) : Prop :=
  let _ := Classical.decEq M
  0 ≤ r ∧ 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → Matrix.linftyOpNorm (A ^ n) ≤ K * r ^ n

theorem inGelfandClass_def (A : Matrix M M ℝ) (r K : ℝ) :
    InGelfandClass A r K =
      (let _ := Classical.decEq M
      0 ≤ r ∧ 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → Matrix.linftyOpNorm (A ^ n) ≤ K * r ^ n) := rfl

@[simp, grind =]
theorem inGelfandClass_iff [DecidableEq M] (A : Matrix M M ℝ) (r K : ℝ) :
    InGelfandClass A r K ↔
      0 ≤ r ∧ 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → Matrix.linftyOpNorm (A ^ n) ≤ K * r ^ n := by
  have hdec : ‹DecidableEq M› = Classical.decEq M :=
    Subsingleton.elim ‹DecidableEq M› (Classical.decEq M)
  rw [inGelfandClass_def]
  dsimp only
  rw [← hdec]

/-- If `InGelfandClass A r K` holds, then `0 ≤ r`. -/
theorem InGelfandClass.r_nonneg {A : Matrix M M ℝ} {r K : ℝ} (h : InGelfandClass A r K) :
    0 ≤ r :=
  h.1

/-- If `InGelfandClass A r K` holds, then `0 ≤ K`. -/
theorem InGelfandClass.K_nonneg {A : Matrix M M ℝ} {r K : ℝ} (h : InGelfandClass A r K) :
    0 ≤ K :=
  h.2.1

/-- If `InGelfandClass A r K` holds, then `Matrix.linftyOpNorm (A ^ n) ≤ K * r ^ n` for every
`n ≥ 1`. -/
theorem InGelfandClass.linftyOpNorm_pow_le [DecidableEq M] {A : Matrix M M ℝ} {r K : ℝ}
    (h : InGelfandClass A r K) {n : ℕ} (hn : 1 ≤ n) :
    Matrix.linftyOpNorm (A ^ n) ≤ K * r ^ n :=
  ((inGelfandClass_iff A r K).mp h).2.2 n hn

/-- Monotonicity of `InGelfandClass` in both parameters `r` and `K`. -/
theorem InGelfandClass.mono {A : Matrix M M ℝ} {r r' K K' : ℝ}
    (h : InGelfandClass A r K) (hr : r ≤ r') (hK : K ≤ K') :
    InGelfandClass A r' K' := by
  classical
  have hr0 : 0 ≤ r := h.r_nonneg
  have hK'0 : 0 ≤ K' := h.K_nonneg.trans hK
  rw [inGelfandClass_iff]
  refine ⟨hr0.trans hr, hK'0, fun n hn ↦ (h.linftyOpNorm_pow_le hn).trans ?_⟩
  exact mul_le_mul hK (pow_le_pow_left₀ hr0 hr n) (pow_nonneg hr0 n) hK'0

private theorem mulVec_iterate_eq_pow_mulVec [DecidableEq M] (A : Matrix M M ℝ) (n : ℕ)
    (v : M → ℝ) :
    (fun w ↦ A *ᵥ w)^[n] v = (A ^ n) *ᵥ v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Iterating `w ↦ A *ᵥ w` preserves entrywise nonnegativity when `A` and `v` are nonnegative. -/
theorem mulVec_iterate_nonneg {A : Matrix M M ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : M → ℝ}
    (hv : ∀ i, 0 ≤ v i) (n : ℕ) (i : M) :
    0 ≤ (fun w ↦ A *ᵥ w)^[n] v i := by
  induction n generalizing i with
  | zero => exact hv i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (ih j)

/-- Iterating `w ↦ A *ᵥ w` on the all-ones vector yields nonnegative entries when `A` is entrywise
nonnegative. -/
theorem mulVec_iterate_ones_nonneg {A : Matrix M M ℝ} (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (i : M) :
    0 ≤ (fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1) i :=
  mulVec_iterate_nonneg hA (fun _ ↦ zero_le_one) n i

/-- For `A ∈ Ge(r, K)` and `n ≥ 1`, the `n`-fold iterate of `w ↦ A *ᵥ w` satisfies
`‖(fun w ↦ A *ᵥ w)^[n] v‖ ≤ K * r ^ n * ‖v‖`. -/
theorem InGelfandClass.norm_mulVec_iterate_le {A : Matrix M M ℝ} {r K : ℝ}
    (h : InGelfandClass A r K) {n : ℕ} (hn : 1 ≤ n) (v : M → ℝ) :
    ‖(fun w ↦ A *ᵥ w)^[n] v‖ ≤ K * r ^ n * ‖v‖ := by
  classical
  rw [mulVec_iterate_eq_pow_mulVec]
  exact (norm_mulVec_le_linftyOpNorm (A ^ n) v).trans
    (mul_le_mul_of_nonneg_right (h.linftyOpNorm_pow_le hn) (norm_nonneg v))

/-- For `A ∈ Ge(r, K)` and `n ≥ 1`, `‖(fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1)‖ ≤ K * r ^ n`. -/
theorem InGelfandClass.norm_mulVec_iterate_ones_le {A : Matrix M M ℝ} {r K : ℝ}
    (h : InGelfandClass A r K) {n : ℕ} (hn : 1 ≤ n) :
    ‖(fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1)‖ ≤ K * r ^ n := by
  have h1 : ‖(fun _ : M ↦ (1 : ℝ))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hKr : 0 ≤ K * r ^ n := mul_nonneg h.K_nonneg (pow_nonneg h.r_nonneg n)
  exact (h.norm_mulVec_iterate_le hn (fun _ ↦ 1)).trans (mul_le_of_le_one_right hKr h1)

/-- For `A ∈ Ge(r, K)` and `n ≥ 1`, every coordinate of `(fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1)` has
absolute value at most `K * r ^ n`. -/
theorem InGelfandClass.mulVec_iterate_ones_le {A : Matrix M M ℝ} {r K : ℝ}
    (h : InGelfandClass A r K) {n : ℕ} (hn : 1 ≤ n) (i : M) :
    |(fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1) i| ≤ K * r ^ n := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm ((fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1)) i).trans
    (h.norm_mulVec_iterate_ones_le hn)

/-- For `A ∈ Ge(r, K)` and `n ≥ 1`, every coordinate of `(fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1)` is
bounded above by `K * r ^ n`. -/
theorem InGelfandClass.mulVec_iterate_ones_apply_le {A : Matrix M M ℝ} {r K : ℝ}
    (h : InGelfandClass A r K) {n : ℕ} (hn : 1 ≤ n) (i : M) :
    (fun w ↦ A *ᵥ w)^[n] (fun _ ↦ 1) i ≤ K * r ^ n :=
  (le_abs_self _).trans (h.mulVec_iterate_ones_le hn i)

private theorem map_ofReal_pow_eq [DecidableEq M] (A : Matrix M M ℝ) (n : ℕ) :
    (A.map Complex.ofReal) ^ n = (A ^ n).map Complex.ofReal := by
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private theorem norm_map_ofReal_eq_linftyOpNorm (B : Matrix M M ℝ) :
    let _ : NormedAddCommGroup (Matrix M M ℂ) := Matrix.linftyOpNormedAddCommGroup
    ‖B.map Complex.ofReal‖ = Matrix.linftyOpNorm B := by
  let _ : NormedAddCommGroup (Matrix M M ℂ) := Matrix.linftyOpNormedAddCommGroup
  dsimp only
  rw [Matrix.linfty_opNorm_def, Matrix.linftyOpNorm_def]
  refine congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ext
  simp [Matrix.map_apply]

/-- Gelfand's spectral radius formula for real square matrices in the `ℓ^∞` operator norm:
`(Matrix.linftyOpNorm (A ^ n)) ^ (n : ℝ)⁻¹` converges to `perronRoot A` as `n → ∞`. -/
theorem tendsto_linftyOpNorm_pow_rpow_perronRoot [DecidableEq M] (A : Matrix M M ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Matrix.linftyOpNorm (A ^ n) ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds (perronRoot A)) := by
  let _ : NormedRing (Matrix M M ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius A]
  simpa only [map_ofReal_pow_eq, norm_map_ofReal_eq_linftyOpNorm] using
    tendsto_gelfandRadius (A.map Complex.ofReal)

/-- For every real square matrix `A` and every `r > perronRoot A`, there exists `K > 0` such that
`InGelfandClass A r K`. -/
theorem exists_inGelfandClass_of_perronRoot_lt (A : Matrix M M ℝ) {r : ℝ}
    (hr : perronRoot A < r) :
    ∃ K : ℝ, 0 < K ∧ InGelfandClass A r K := by
  classical
  let _ : NormedRing (Matrix M M ℂ) := Matrix.linftyOpNormedRing
  have hr0 : 0 ≤ r := (perronRoot_nonneg A).trans hr.le
  have hg : gelfandRadius (A.map Complex.ofReal) < r := by
    rwa [← perronRoot_eq_gelfandRadius A]
  obtain ⟨K, hK, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (A.map Complex.ofReal) hg
  refine ⟨K, hK, ?_⟩
  rw [inGelfandClass_iff]
  refine ⟨hr0, hK.le, fun n _ ↦ ?_⟩
  simpa only [map_ofReal_pow_eq, norm_map_ofReal_eq_linftyOpNorm] using hpow n

/-- If `InGelfandClass A r K` holds, then `perronRoot A ≤ r`. -/
theorem perronRoot_le_of_inGelfandClass {A : Matrix M M ℝ} {r K : ℝ}
    (h : InGelfandClass A r K) :
    perronRoot A ≤ r := by
  classical
  let _ : NormedRing (Matrix M M ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius A]
  refine gelfandRadius_le_of_bound (C := max K ‖(1 : Matrix M M ℂ)‖) h.r_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [map_ofReal_pow_eq, norm_map_ofReal_eq_linftyOpNorm]
    exact (h.linftyOpNorm_pow_le hn1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h.r_nonneg n))

/-- On a subsingleton index type, every matrix `A` belongs to `Ge(|A i i|, 1)`. -/
theorem inGelfandClass_of_subsingleton [Subsingleton M] (A : Matrix M M ℝ) (i : M) :
    InGelfandClass A |A i i| 1 := by
  classical
  have huniv : (Finset.univ : Finset M) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  have hpow : ∀ n : ℕ, (A ^ n) i i = (A i i) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, huniv, Finset.sum_singleton, ih]
  rw [inGelfandClass_iff]
  refine ⟨abs_nonneg _, zero_le_one, fun n _ ↦ ?_⟩
  rw [one_mul, linftyOpNorm_le_iff (pow_nonneg (abs_nonneg _) n)]
  intro j
  rw [Subsingleton.elim j i, huniv, Finset.sum_singleton, hpow n, abs_pow]

/-- On a subsingleton index type, if `0 ≤ A i i`, then `A` belongs to `Ge(A i i, 1)`. -/
theorem inGelfandClass_of_subsingleton_of_nonneg [Subsingleton M] {A : Matrix M M ℝ} {i : M}
    (hA : 0 ≤ A i i) :
    InGelfandClass A (A i i) 1 := by
  simpa [abs_of_nonneg hA] using inGelfandClass_of_subsingleton A i

/-- For every `r ≥ 0`, the zero matrix belongs to `Ge(r, 0)`. -/
theorem inGelfandClass_zero {r : ℝ} (hr : 0 ≤ r) :
    InGelfandClass (0 : Matrix M M ℝ) r 0 := by
  classical
  rw [inGelfandClass_iff]
  refine ⟨hr, le_rfl, fun n hn ↦ ?_⟩
  rw [zero_pow (Nat.one_le_iff_ne_zero.mp hn), linftyOpNorm_zero, zero_mul]

end GelfandClass

/-! ### 3. Hawkes `L¹` interaction matrices and the subcriticality condition -/

section HawkesMatrix

/-- Extended `L¹(ℝ≥0)` norm of the Hawkes interaction function `h m m'`, indexed in the matrix
order `(m', m)` so entry `(m', m)` gives the mean number of type-`m` offspring of a type-`m'`
parent. -/
def hawkesL1NormENN {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m' m : M) : ℝ≥0∞ :=
  ∫⁻ s : ℝ≥0, (h m m' s : ℝ≥0∞) ∂TauCeti.nnvolume

theorem hawkesL1NormENN_def {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m' m : M) :
    hawkesL1NormENN h m' m = ∫⁻ s : ℝ≥0, (h m m' s : ℝ≥0∞) ∂TauCeti.nnvolume := rfl

@[simp, grind =]
theorem hawkesL1NormENN_zero {M : Type*} (m' m : M) :
    hawkesL1NormENN (0 : M → M → ℝ≥0 → ℝ≥0) m' m = 0 := by
  simp [hawkesL1NormENN_def]

/-- Real `L¹`-norm interaction matrix `H` of a multivariate Hawkes kernel `h`, with entry `(m', m)`
equal to `(hawkesL1NormENN h m' m).toReal`. -/
def hawkesMatrix {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) : Matrix M M ℝ :=
  fun m' m ↦ (hawkesL1NormENN h m' m).toReal

theorem hawkesMatrix_def {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) :
    hawkesMatrix h = fun m' m ↦ (hawkesL1NormENN h m' m).toReal := rfl

@[simp, grind =]
theorem hawkesMatrix_apply {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m' m : M) :
    hawkesMatrix h m' m = (hawkesL1NormENN h m' m).toReal := rfl

/-- Every entry of `hawkesMatrix h` is nonnegative. -/
theorem hawkesMatrix_nonneg {M : Type*} (h : M → M → ℝ≥0 → ℝ≥0) (m' m : M) :
    0 ≤ hawkesMatrix h m' m :=
  ENNReal.toReal_nonneg

@[simp, grind =]
theorem hawkesMatrix_zero {M : Type*} :
    hawkesMatrix (0 : M → M → ℝ≥0 → ℝ≥0) = 0 := by
  ext m' m
  simp

section Fintype

variable {M : Type*} [Fintype M]

/-- Subcriticality condition for a multivariate Hawkes interaction kernel `h`: every pairwise `L¹`
norm is finite and the Perron root (spectral radius) of `hawkesMatrix h` is strictly less than
`1`. -/
def SatisfiesAssumptionOne (h : M → M → ℝ≥0 → ℝ≥0) : Prop :=
  (∀ m' m : M, hawkesL1NormENN h m' m < ⊤) ∧ Matrix.perronRoot (hawkesMatrix h) < 1

theorem satisfiesAssumptionOne_def (h : M → M → ℝ≥0 → ℝ≥0) :
    SatisfiesAssumptionOne h =
      ((∀ m' m : M, hawkesL1NormENN h m' m < ⊤) ∧
        Matrix.perronRoot (hawkesMatrix h) < 1) := rfl

@[simp, grind =]
theorem satisfiesAssumptionOne_iff (h : M → M → ℝ≥0 → ℝ≥0) :
    SatisfiesAssumptionOne h ↔
      (∀ m' m : M, hawkesL1NormENN h m' m < ⊤) ∧
        Matrix.perronRoot (hawkesMatrix h) < 1 := Iff.rfl

/-- Under `SatisfiesAssumptionOne h`, every pairwise `L¹` norm is finite. -/
theorem SatisfiesAssumptionOne.hawkesL1NormENN_lt_top {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : SatisfiesAssumptionOne h) (m' m : M) :
    hawkesL1NormENN h m' m < ⊤ :=
  hh.1 m' m

/-- Under `SatisfiesAssumptionOne h`, the Perron root of `hawkesMatrix h` is strictly less than
`1`. -/
theorem SatisfiesAssumptionOne.perronRoot_lt_one {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : SatisfiesAssumptionOne h) :
    Matrix.perronRoot (hawkesMatrix h) < 1 :=
  hh.2

/-- Quantitative Gelfand-class membership for a Hawkes interaction kernel `h`: every pairwise `L¹`
norm is finite and `hawkesMatrix h` belongs to `Ge(r, K)`. -/
def HawkesMatrixInGe (h : M → M → ℝ≥0 → ℝ≥0) (r K : ℝ) : Prop :=
  (∀ m' m : M, hawkesL1NormENN h m' m < ⊤) ∧ InGelfandClass (hawkesMatrix h) r K

theorem hawkesMatrixInGe_def (h : M → M → ℝ≥0 → ℝ≥0) (r K : ℝ) :
    HawkesMatrixInGe h r K =
      ((∀ m' m : M, hawkesL1NormENN h m' m < ⊤) ∧
        InGelfandClass (hawkesMatrix h) r K) := rfl

@[simp, grind =]
theorem hawkesMatrixInGe_iff (h : M → M → ℝ≥0 → ℝ≥0) (r K : ℝ) :
    HawkesMatrixInGe h r K ↔
      (∀ m' m : M, hawkesL1NormENN h m' m < ⊤) ∧
        InGelfandClass (hawkesMatrix h) r K := Iff.rfl

/-- Under `HawkesMatrixInGe h r K`, every pairwise `L¹` norm is finite. -/
theorem HawkesMatrixInGe.hawkesL1NormENN_lt_top {h : M → M → ℝ≥0 → ℝ≥0} {r K : ℝ}
    (hh : HawkesMatrixInGe h r K) (m' m : M) :
    hawkesL1NormENN h m' m < ⊤ :=
  hh.1 m' m

/-- Under `HawkesMatrixInGe h r K`, `hawkesMatrix h` belongs to `Ge(r, K)`. -/
theorem HawkesMatrixInGe.inGelfandClass {h : M → M → ℝ≥0 → ℝ≥0} {r K : ℝ}
    (hh : HawkesMatrixInGe h r K) :
    InGelfandClass (hawkesMatrix h) r K :=
  hh.2

/-- If `SatisfiesAssumptionOne h` holds, there exist `r ∈ (0, 1)` above
`perronRoot (hawkesMatrix h)` and `K > 0` such that `HawkesMatrixInGe h r K`. -/
theorem SatisfiesAssumptionOne.exists_hawkesMatrixInGe {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : SatisfiesAssumptionOne h) :
    ∃ r K : ℝ, Matrix.perronRoot (hawkesMatrix h) < r ∧ 0 < r ∧ r < 1 ∧ 0 < K ∧
      HawkesMatrixInGe h r K := by
  set ρ := Matrix.perronRoot (hawkesMatrix h)
  have hρ0 : 0 ≤ ρ := Matrix.perronRoot_nonneg (hawkesMatrix h)
  have hρ1 : ρ < 1 := hh.2
  set r : ℝ := (ρ + 1) / 2 with hr_def
  have hρr : ρ < r := by linarith [hr_def]
  have hr0 : 0 < r := by linarith [hr_def]
  have hr1 : r < 1 := by linarith [hr_def]
  obtain ⟨K, hK, hGe⟩ := exists_inGelfandClass_of_perronRoot_lt (hawkesMatrix h) hρr
  exact ⟨r, K, hρr, hr0, hr1, hK, hh.1, hGe⟩

/-- If `HawkesMatrixInGe h r K` holds with `r < 1`, then `SatisfiesAssumptionOne h` holds. -/
theorem HawkesMatrixInGe.satisfiesAssumptionOne {h : M → M → ℝ≥0 → ℝ≥0} {r K : ℝ}
    (hh : HawkesMatrixInGe h r K) (hr : r < 1) :
    SatisfiesAssumptionOne h :=
  ⟨hh.1, (perronRoot_le_of_inGelfandClass hh.2).trans_lt hr⟩

/-- For every `r ≥ 0`, the zero interaction kernel satisfies `HawkesMatrixInGe 0 r 0`. -/
theorem hawkesMatrixInGe_zero {r : ℝ} (hr : 0 ≤ r) :
    HawkesMatrixInGe (0 : M → M → ℝ≥0 → ℝ≥0) r 0 := by
  refine ⟨fun _ _ ↦ by simp, ?_⟩
  rw [hawkesMatrix_zero]
  exact inGelfandClass_zero hr

/-- The zero interaction kernel satisfies `SatisfiesAssumptionOne`. -/
theorem satisfiesAssumptionOne_zero :
    SatisfiesAssumptionOne (0 : M → M → ℝ≥0 → ℝ≥0) :=
  (hawkesMatrixInGe_zero (r := 0) le_rfl).satisfiesAssumptionOne zero_lt_one

end Fintype

end HawkesMatrix

/-! ### 4. Exponential-moment constants `hawkesC` and `hawkesXi` -/

section Constants

/-- Quantitative cluster-growth constant `C_{r, K} = 1 + 2 * K / (1 - r)` appearing in the Hawkes
exponential-moment bound. -/
def hawkesC (r K : ℝ) : ℝ :=
  1 + 2 * K / (1 - r)

theorem hawkesC_def (r K : ℝ) : hawkesC r K = 1 + 2 * K / (1 - r) := rfl

/-- Quantitative exponential-moment threshold
`ξ_{r, K} = log ((1 + r) / (2 * r)) / hawkesC r K`. -/
def hawkesXi (r K : ℝ) : ℝ :=
  Real.log ((1 + r) / (2 * r)) / hawkesC r K

theorem hawkesXi_def (r K : ℝ) :
    hawkesXi r K = Real.log ((1 + r) / (2 * r)) / hawkesC r K := rfl

@[simp, grind =]
theorem hawkesC_zero_right (r : ℝ) : hawkesC r 0 = 1 := by
  simp [hawkesC_def]

/-- For `r < 1` and `K ≥ 0`, `1 ≤ hawkesC r K`. -/
theorem one_le_hawkesC {r K : ℝ} (hr : r < 1) (hK : 0 ≤ K) : 1 ≤ hawkesC r K := by
  rw [hawkesC_def, le_add_iff_nonneg_right]
  exact div_nonneg (mul_nonneg zero_le_two hK) (sub_pos.mpr hr).le

/-- For `r < 1` and `K ≥ 0`, `hawkesC r K` is strictly positive. -/
theorem hawkesC_pos {r K : ℝ} (hr : r < 1) (hK : 0 ≤ K) : 0 < hawkesC r K :=
  zero_lt_one.trans_le (one_le_hawkesC hr hK)

/-- For `0 < r < 1`, the ratio `(1 + r) / (2 * r)` is strictly greater than `1`. -/
theorem one_lt_one_add_div_two_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 < (1 + r) / (2 * r) := by
  rw [one_lt_div (by positivity)]
  linarith

/-- For `0 < r < 1` and `0 ≤ K`, the exponential-moment threshold `hawkesXi r K` is strictly
positive. -/
theorem hawkesXi_pos {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 ≤ K) :
    0 < hawkesXi r K := by
  rw [hawkesXi_def]
  exact div_pos (Real.log_pos (one_lt_one_add_div_two_mul hr0 hr1)) (hawkesC_pos hr1 hK)

/-- For `0 < r < 1` and `0 ≤ K`, `hawkesXi r K < log (1 / r)`. -/
theorem hawkesXi_lt_log_inv {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 ≤ K) :
    hawkesXi r K < Real.log (1 / r) := by
  have h1 : 1 < (1 + r) / (2 * r) := one_lt_one_add_div_two_mul hr0 hr1
  have hlog : 0 < Real.log ((1 + r) / (2 * r)) := Real.log_pos h1
  have hdiv : hawkesXi r K ≤ Real.log ((1 + r) / (2 * r)) := by
    rw [hawkesXi_def]
    exact div_le_self hlog.le (one_le_hawkesC hr1 hK)
  have hlt : (1 + r) / (2 * r) < 1 / r := by
    rw [div_lt_div_iff₀ (by positivity) hr0]
    nlinarith
  exact hdiv.trans_lt (Real.log_lt_log (zero_lt_one.trans h1) hlt)

/-- Algebraic identity `exp (u * hawkesXi r K * hawkesC r K) = ((1 + r) / (2 * r)) ^ u` for
`0 < r < 1` and `0 ≤ K`, linking the two equivalent forms of the Hawkes exponential-moment bound. -/
theorem exp_mul_hawkesXi_mul_hawkesC {r K u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 ≤ K) :
    Real.exp (u * hawkesXi r K * hawkesC r K) = ((1 + r) / (2 * r)) ^ u := by
  have hC : hawkesC r K ≠ 0 := (hawkesC_pos hr1 hK).ne'
  have hpos : 0 < (1 + r) / (2 * r) := zero_lt_one.trans (one_lt_one_add_div_two_mul hr0 hr1)
  rw [Real.rpow_def_of_pos hpos, hawkesXi_def]
  congr 1
  calc u * (Real.log ((1 + r) / (2 * r)) / hawkesC r K) * hawkesC r K
      = u * (Real.log ((1 + r) / (2 * r)) / hawkesC r K * hawkesC r K) := mul_assoc _ _ _
    _ = u * Real.log ((1 + r) / (2 * r)) := by rw [div_mul_cancel₀ _ hC]
    _ = Real.log ((1 + r) / (2 * r)) * u := mul_comm _ _

/-- For fixed `r < 1`, `hawkesC r` is monotone in `K`. -/
theorem hawkesC_mono_right {r : ℝ} (hr : r < 1) : Monotone (hawkesC r) := by
  intro K₁ K₂ hK
  rw [hawkesC_def, hawkesC_def]
  gcongr

/-- For fixed `K ≥ 0`, `hawkesC r₁ K ≤ hawkesC r₂ K` whenever `r₁ ≤ r₂ < 1`. -/
theorem hawkesC_le_hawkesC_left {r₁ r₂ K : ℝ} (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ < 1) (hK : 0 ≤ K) :
    hawkesC r₁ K ≤ hawkesC r₂ K := by
  rw [hawkesC_def, hawkesC_def]
  have hdiv : 2 * K / (1 - r₁) ≤ 2 * K / (1 - r₂) :=
    div_le_div_of_nonneg_left (mul_nonneg zero_le_two hK) (sub_pos.mpr hr₂)
      (sub_le_sub_left hr₁ 1)
  linarith

/-- For fixed `K ≥ 0`, `r ↦ hawkesC r K` is monotone on `(-∞, 1)`. -/
theorem hawkesC_monotoneOn_left {K : ℝ} (hK : 0 ≤ K) :
    MonotoneOn (fun r ↦ hawkesC r K) (Set.Iio 1) :=
  fun _ _ _ hr₂ hle ↦ hawkesC_le_hawkesC_left hle hr₂ hK

/-- As `r → 0⁺`, the zero-interaction threshold `hawkesXi r 0` diverges to `+∞`. -/
theorem tendsto_hawkesXi_zero_right :
    Filter.Tendsto (fun r : ℝ ↦ hawkesXi r 0) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * r⁻¹ + 1 / 2)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_atTop_add_const_right _ (1 / 2)
      (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero)
  have hrat : Filter.Tendsto (fun r : ℝ ↦ (1 + r) / (2 * r))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  have hlog : Filter.Tendsto (fun r : ℝ ↦ Real.log ((1 + r) / (2 * r)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hrat
  simpa [hawkesXi_def] using hlog

end Constants

/-! ### 5. Concrete `Fin 2` non-normal Hawkes witness with `‖H‖_∞ > 1` and `perronRoot H < 1` -/

section FinTwoWitness

/-- Upper-triangular `2 × 2` non-normal matrix `[[1/2, 2], [0, 1/2]]` whose `ℓ^∞` operator norm is
`5 / 2 > 1` while its Perron root is `1 / 2 < 1`, forcing `K > 1` in every `Ge(r, K)` bound with
`r < 1`. -/
def finTwoNonNormalHawkesMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 2], ![0, 1 / 2]]

theorem finTwoNonNormalHawkesMatrix_def :
    finTwoNonNormalHawkesMatrix = Matrix.of ![![(1 / 2 : ℝ), 2], ![0, 1 / 2]] := rfl

private theorem finTwoNonNormalHawkesMatrix_nonneg (i j : Fin 2) :
    0 ≤ finTwoNonNormalHawkesMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [finTwoNonNormalHawkesMatrix_def]

private theorem pow_finTwoNonNormalHawkesMatrix (n : ℕ) :
    finTwoNonNormalHawkesMatrix ^ n =
      Matrix.of ![![(1 / 2 : ℝ) ^ n, 4 * (n : ℝ) * (1 / 2 : ℝ) ^ n],
        ![0, (1 / 2 : ℝ) ^ n]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, finTwoNonNormalHawkesMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring

/-- The `ℓ^∞` operator norm of `finTwoNonNormalHawkesMatrix` equals `5 / 2`. -/
theorem linftyOpNorm_finTwoNonNormalHawkesMatrix :
    Matrix.linftyOpNorm finTwoNonNormalHawkesMatrix = 5 / 2 := by
  rw [linftyOpNorm_eq_of_nonneg finTwoNonNormalHawkesMatrix_nonneg]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  simp [huniv, finTwoNonNormalHawkesMatrix_def]
  norm_num

/-- The `ℓ^∞` operator norm of `finTwoNonNormalHawkesMatrix` is strictly greater than `1`. -/
theorem one_lt_linftyOpNorm_finTwoNonNormalHawkesMatrix :
    1 < Matrix.linftyOpNorm finTwoNonNormalHawkesMatrix := by
  rw [linftyOpNorm_finTwoNonNormalHawkesMatrix]
  norm_num

/-- Every subcritical Gelfand-class bound `InGelfandClass finTwoNonNormalHawkesMatrix r K` with
`r < 1` necessarily has prefactor `1 < K`. -/
theorem one_lt_of_inGelfandClass_finTwoNonNormalHawkesMatrix {r K : ℝ}
    (h : InGelfandClass finTwoNonNormalHawkesMatrix r K) (hr : r < 1) :
    1 < K := by
  have h1 : Matrix.linftyOpNorm (finTwoNonNormalHawkesMatrix ^ 1) ≤ K * r ^ 1 :=
    h.linftyOpNorm_pow_le le_rfl
  rw [pow_one, pow_one, linftyOpNorm_finTwoNonNormalHawkesMatrix] at h1
  have hK : 0 ≤ K := h.K_nonneg
  nlinarith

private theorem one_add_quad_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hnonneg : 0 ≤ (1 + δ) := by linarith
    have hmul : (1 + δ) * (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) ≤
        (1 + δ) ^ (k + 1) := by
      rw [pow_succ' (1 + δ) k]
      exact mul_le_mul_of_nonneg_left ih hnonneg
    refine le_trans ?_ hmul
    push_cast
    have hcub : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
      rcases k with _ | k'
      · simp
      · have hk1 : 0 ≤ ((k' + 1 : ℕ) : ℝ) - 1 := by simp
        exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hk1) zero_le_two)
          (pow_nonneg hδ 3)
    nlinarith

/-- The Perron root of `finTwoNonNormalHawkesMatrix` equals `1 / 2`. -/
theorem perronRoot_finTwoNonNormalHawkesMatrix :
    Matrix.perronRoot finTwoNonNormalHawkesMatrix = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hθ0 : 0 < θ := lt_trans (by norm_num) hθ
    set δ : ℝ := 2 * θ - 1
    have hδ : 0 < δ := by linarith
    set N : ℕ := Nat.ceil (8 / δ ^ 2) + 2 with hN_def
    have hN_pos : 0 < N := by positivity
    have hceil : 8 / δ ^ 2 ≤ (Nat.ceil (8 / δ ^ 2) : ℝ) := Nat.le_ceil _
    have hquad : 1 + 4 * (N : ℝ) < (1 + δ) ^ N := by
      have hq := one_add_quad_le_pow hδ.le N
      have h8 : 8 ≤ ((N : ℝ) - 2) * δ ^ 2 := by
        have hsub : (Nat.ceil (8 / δ ^ 2) : ℝ) = (N : ℝ) - 2 := by
          simp [hN_def]
        have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg δ)
        rwa [div_mul_cancel₀ 8 (pow_ne_zero 2 hδ.ne'), hsub] at hmul
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
        rw [hN_def]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (8 / δ ^ 2))]
      have hterm : 4 * (N : ℝ) < (N : ℝ) * δ + (N : ℝ) * ((N : ℝ) - 1) / 2 * δ ^ 2 := by
        have hprod : 4 * (N : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 2) / 2 * δ ^ 2 := by
          nlinarith
        have hstrict : (N : ℝ) * ((N : ℝ) - 2) / 2 * δ ^ 2 <
            (N : ℝ) * ((N : ℝ) - 1) / 2 * δ ^ 2 := by
          have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
          nlinarith
        have hNδ : 0 < (N : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hN_pos) hδ
        linarith
      linarith
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (finTwoNonNormalHawkesMatrix ^ N) i j < θ ^ N := by
      have hrew : (1 + δ) ^ N * (1 / 2 : ℝ) ^ N = θ ^ N := by
        rw [← mul_pow]
        congr 1
        linarith [show δ = 2 * θ - 1 from rfl]
      have hlt_top : (1 + 4 * (N : ℝ)) * (1 / 2 : ℝ) ^ N < θ ^ N := by
        rw [← hrew]
        exact mul_lt_mul_of_pos_right hquad (by positivity)
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [pow_finTwoNonNormalHawkesMatrix, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      · rw [pow_finTwoNonNormalHawkesMatrix, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
        have hle1 : (1 : ℝ) ≤ 1 + 4 * (N : ℝ) := le_add_of_nonneg_right (by positivity)
        have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        exact (le_mul_of_one_le_left hhalf hle1).trans_lt hlt_top
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt finTwoNonNormalHawkesMatrix_nonneg hN_pos hrow
    exact le_of_lt ((pow_lt_pow_iff_left₀
      (Matrix.perronRoot_nonneg finTwoNonNormalHawkesMatrix) hθ0.le hN_pos.ne').mp hlt)
  · refine Matrix.le_perronRoot_of_le_rowSum finTwoNonNormalHawkesMatrix_nonneg (by norm_num) ?_
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      norm_num [finTwoNonNormalHawkesMatrix_def, Fin.sum_univ_two]

/-- There exists `K > 1` such that `finTwoNonNormalHawkesMatrix` belongs to `Ge(3 / 4, K)`. -/
theorem exists_gt_one_inGelfandClass_finTwoNonNormalHawkesMatrix :
    ∃ K > 1, InGelfandClass finTwoNonNormalHawkesMatrix (3 / 4) K := by
  have hlt : Matrix.perronRoot finTwoNonNormalHawkesMatrix < 3 / 4 := by
    rw [perronRoot_finTwoNonNormalHawkesMatrix]
    norm_num
  obtain ⟨K, _, hGe⟩ := exists_inGelfandClass_of_perronRoot_lt
    finTwoNonNormalHawkesMatrix hlt
  exact ⟨K, one_lt_of_inGelfandClass_finTwoNonNormalHawkesMatrix hGe (by norm_num), hGe⟩

/-- Explicit step-function Hawkes interaction kernel on `Fin 2` realizing
`finTwoNonNormalHawkesMatrix`. -/
def finTwoNonNormalHawkesKernel (m m' : Fin 2) : ℝ≥0 → ℝ≥0 :=
  (Set.Ico (0 : ℝ≥0) 1).indicator fun _ ↦ ![![(1 / 2 : ℝ≥0), 0], ![2, 1 / 2]] m m'

theorem finTwoNonNormalHawkesKernel_def (m m' : Fin 2) :
    finTwoNonNormalHawkesKernel m m' =
      (Set.Ico (0 : ℝ≥0) 1).indicator fun _ ↦ ![![(1 / 2 : ℝ≥0), 0], ![2, 1 / 2]] m m' := rfl

private theorem hawkesL1NormENN_finTwoNonNormalHawkesKernel (m' m : Fin 2) :
    hawkesL1NormENN finTwoNonNormalHawkesKernel m' m =
      (![![(1 / 2 : ℝ≥0), 0], ![2, 1 / 2]] m m' : ℝ≥0∞) := by
  rw [hawkesL1NormENN_def, finTwoNonNormalHawkesKernel_def]
  have hcomp : (fun s : ℝ≥0 ↦
      (((Set.Ico (0 : ℝ≥0) 1).indicator
        (fun _ ↦ ![![(1 / 2 : ℝ≥0), 0], ![2, 1 / 2]] m m') s : ℝ≥0) : ℝ≥0∞)) =
      (Set.Ico (0 : ℝ≥0) 1).indicator
        (fun _ ↦ (![![(1 / 2 : ℝ≥0), 0], ![2, 1 / 2]] m m' : ℝ≥0∞)) := by
    ext s
    by_cases hs : s ∈ Set.Ico (0 : ℝ≥0) 1 <;> simp [hs]
  rw [hcomp, lintegral_indicator_const measurableSet_Ico, TauCeti.nnvolume_Ico]
  simp

@[simp, grind =]
theorem hawkesMatrix_finTwoNonNormalHawkesKernel :
    hawkesMatrix finTwoNonNormalHawkesKernel = finTwoNonNormalHawkesMatrix := by
  ext m' m
  rw [hawkesMatrix_apply, hawkesL1NormENN_finTwoNonNormalHawkesKernel,
    finTwoNonNormalHawkesMatrix_def]
  fin_cases m' <;> fin_cases m <;> norm_num

/-- The non-normal `Fin 2` interaction kernel `finTwoNonNormalHawkesKernel` satisfies
`SatisfiesAssumptionOne` despite having `ℓ^∞` operator norm `5 / 2 > 1`. -/
theorem satisfiesAssumptionOne_finTwoNonNormalHawkesKernel :
    SatisfiesAssumptionOne finTwoNonNormalHawkesKernel := by
  rw [satisfiesAssumptionOne_iff, hawkesMatrix_finTwoNonNormalHawkesKernel,
    perronRoot_finTwoNonNormalHawkesMatrix]
  refine ⟨fun m' m ↦ ?_, by norm_num⟩
  rw [hawkesL1NormENN_finTwoNonNormalHawkesKernel]
  exact ENNReal.coe_lt_top

end FinTwoWitness

end Papers.arxiv_2505_15253

end
