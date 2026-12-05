module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriel Barretto, Zachary Lubberts,
   "Limiting distributions of ratios of Binomial random variables", arXiv:2506.13071,
   https://arxiv.org/abs/2506.13071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Matrix Concentration, Slutsky Perturbations, and Binomial CLT Helpers

Analytical and probabilistic infrastructure for controlling quadratic Taylor remainders and linear
combinations of independent Binomial random variables under standard Lean axioms, supporting
Barretto and Lubberts (*Limiting distributions of ratios of Binomial random variables*,
`arXiv:2506.13071`).

## Main declarations

- `Papers.arxiv_2506_13071.exists_abs_eigenvalue_le_row_sum`,
  `Papers.arxiv_2506_13071.abs_eigenvalue_le_sum_abs`,
  `Papers.arxiv_2506_13071.opNorm_toEuclideanCLM_le_sum_abs`,
  `Papers.arxiv_2506_13071.abs_dotProduct_mulVec_le_opNorm`,
  `Papers.arxiv_2506_13071.abs_dotProduct_mulVec_le_sum_abs`: Gershgorin eigenvalue and
  Euclidean operator-norm bounds for real symmetric matrices and their quadratic forms.
- `Papers.arxiv_2506_13071.slutsky_add`,
  `Papers.arxiv_2506_13071.slutsky_add_sameSpace`: Slutsky's theorem for additive perturbations
  converging to `0` in probability across varying or fixed probability spaces.
- `Papers.arxiv_2506_13071.hasSubgaussianMGF_sub_binomial`,
  `Papers.arxiv_2506_13071.measureReal_abs_sub_binomial_ge_le`,
  `Papers.arxiv_2506_13071.measureReal_abs_sub_binomial_gt_sqrt_log_le`: Hoeffding sub-Gaussian
  moment-generating-function bound and exponential / `O(n ^ (-2))` tail bounds for centered
  Binomial random variables.
- `Papers.arxiv_2506_13071.tendsto_charFun_scaled_sub_binomial`,
  `Papers.arxiv_2506_13071.tendstoInDistribution_linear_comb_binomial`: pointwise characteristic
  function convergence and central limit theorem for asymptotically negligible linear combinations
  of two independent Binomial random variables.

## Source correspondence

- `main.tex`:
  - Section 2 (Slutsky perturbation lemma): `slutsky_add`, `slutsky_add_sameSpace`.
  - Section 2 (Gershgorin disk bound and quadratic-form Rayleigh quotient inequality):
    `exists_abs_eigenvalue_le_row_sum`, `abs_eigenvalue_le_sum_abs`,
    `opNorm_toEuclideanCLM_le_sum_abs`, `abs_dotProduct_mulVec_le_opNorm`,
    `abs_dotProduct_mulVec_le_sum_abs`.
  - Section 2 (high-probability concentration of centered Binomial variables):
    `hasSubgaussianMGF_sub_binomial`, `measureReal_abs_sub_binomial_ge_le`,
    `measureReal_abs_sub_binomial_gt_sqrt_log_le`.
  - Section 2 (Gaussian convergence of standardized Binomial linear combinations):
    `tendsto_charFun_scaled_sub_binomial`, `tendstoInDistribution_linear_comb_binomial`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2506_13071

/-! ### Symmetric Matrix Gershgorin and Rayleigh Quotient Bounds -/

/-- By Gershgorin's disk theorem, each eigenvalue of a real Hermitian matrix has magnitude at most
the `ℓ¹` sum of some row. -/
theorem exists_abs_eigenvalue_le_row_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    ∃ i : n, |hA.eigenvalues k| ≤ ∑ j, |A i j| := by
  let v : n → ℝ := ⇑(hA.eigenvectorBasis k)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero k)
  have hv_eig : Matrix.toLin' A v = hA.eigenvalues k • v := by
    rw [Matrix.toLin'_apply]
    exact hA.mulVec_eigenvectorBasis k
  have h_hasEig : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues k) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball h_hasEig
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  refine ⟨i, ?_⟩
  calc |hA.eigenvalues k|
      = |(hA.eigenvalues k - A i i) + A i i| := by ring_nf
    _ ≤ |hA.eigenvalues k - A i i| + |A i i| := abs_add_le _ _
    _ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) + |A i i| := add_le_add hi le_rfl
    _ = (∑ j ∈ Finset.univ.erase i, |A i j|) + |A i i| := by simp_rw [Real.norm_eq_abs]
    _ = ∑ j, |A i j| := by
      rw [add_comm]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ |A i j|) (Finset.mem_univ i)

/-- Every eigenvalue of a real Hermitian matrix has absolute value bounded by the sum of absolute
values of all matrix entries. -/
theorem abs_eigenvalue_le_sum_abs {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    |hA.eigenvalues k| ≤ ∑ i, ∑ j, |A i j| := by
  obtain ⟨i, hi⟩ := exists_abs_eigenvalue_le_row_sum hA k
  exact hi.trans <| Finset.single_le_sum
    (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i' j)) (Finset.mem_univ i)

section MatrixNorms

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of a real symmetric matrix is bounded by the sum of absolute values
of all its entries. -/
theorem opNorm_toEuclideanCLM_le_sum_abs {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ ∑ i, ∑ j, |A i j| := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  conv_lhs => rw [hHerm.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  change ‖Matrix.diagonal hHerm.eigenvalues‖ ≤ ∑ i, ∑ j, |A i j|
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j))).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_eigenvalue_le_sum_abs hHerm k

end MatrixNorms

/-- For any real square matrix `A` and vector `v`, the quadratic form `|v ⬝ᵥ (A *ᵥ v)|` is bounded
by `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ∑ j, v j ^ 2`. -/
theorem abs_dotProduct_mulVec_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : n → ℝ) :
    |dotProduct v (A *ᵥ v)| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ∑ j, v j ^ 2 := by
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hinner : dotProduct v (A *ᵥ v) = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ :=
    (Matrix.inner_toEuclideanCLM A x x).symm
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j, v j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Real.norm_eq_abs, sq_abs]
  calc |dotProduct v (A *ᵥ v)|
      = |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫| := by rw [hinner]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x) (norm_nonneg x)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 := by ring
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ∑ j, v j ^ 2 := by rw [hnorm_sq]

/-- For a real symmetric matrix `A` and vector `v`, the quadratic form `|v ⬝ᵥ (A *ᵥ v)|` is
bounded by `(∑ i, ∑ j, |A i j|) * ∑ j, v j ^ 2`. -/
theorem abs_dotProduct_mulVec_le_sum_abs {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (v : n → ℝ) :
    |dotProduct v (A *ᵥ v)| ≤ (∑ i, ∑ j, |A i j|) * ∑ j, v j ^ 2 := by
  classical
  exact (abs_dotProduct_mulVec_le_opNorm A v).trans
    (mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_le_sum_abs hA)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-! ### Slutsky's Theorem -/

/-- **Slutsky's theorem** for additive perturbations across varying probability spaces: if `X i`
converges in distribution to `Z` along a countably generated filter `l` and `Y i` converges to `0`
in probability along `l`, then `X i + Y i` converges in distribution to `Z` along `l`. -/
theorem slutsky_add {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {X Y : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X l Z P P') (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hY0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |Y i ω|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ X i ω + Y i ω) l Z P P' :=
  hX.add_of_tendstoInMeasure_zero hY (by simpa only [Real.norm_eq_abs] using hY0)

/-- **Slutsky's theorem** on a fixed probability space for sequences indexed by `ℕ`. -/
theorem slutsky_add_sameSpace {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X Filter.atTop Z (fun _ ↦ P) P')
    (hY : ∀ n, AEMeasurable (Y n) P)
    (hY0 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |Y n ω|}) Filter.atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ X n ω + Y n ω) Filter.atTop Z (fun _ ↦ P) P' :=
  slutsky_add hX hY hY0

/-! ### Binomial Sub-Gaussian MGF and Hoeffding Concentration -/

/-- A centered `Binomial(n, p)` random variable `(X : ℝ) - n * p` has a sub-Gaussian moment
generating function with variance proxy `n / 4`. -/
theorem hasSubgaussianMGF_sub_binomial (n : ℕ) (p : unitInterval) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} (hX : HasLaw X Bin(n, p) P) :
    HasSubgaussianMGF (fun ω ↦ (X ω : ℝ) - (n : ℝ) * (p : ℝ)) ((n : ℝ≥0) / 4) P := by
  have hBer_mem : ∀ᵐ x : ℝ ∂Ber((1 : ℝ), 0, p),
      x - (p : ℝ) ∈ Set.Icc (-(p : ℝ)) (1 - (p : ℝ)) := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ x - (p : ℝ) ∈ Set.Icc (-(p : ℝ)) (1 - (p : ℝ))} ⊆
        ({1, 0} : Set ℝ)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact hx ⟨by linarith [p.2.1], le_rfl⟩
      · rintro rfl
        exact hx ⟨by simp, by linarith [p.2.2]⟩
    refine measure_mono_null hsub ?_
    rw [bernoulliMeasure_apply p (by simp)]
    simp
  have hBer_mean : ∫ x : ℝ, (x - (p : ℝ)) ∂Ber((1 : ℝ), 0, p) = 0 := by
    rw [integral_sub (integrable_bernoulliMeasure _ _ _ _) (integrable_const _),
      TauCeti.Probability.integral_id_bernoulliMeasure, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hBer_subG : HasSubgaussianMGF (fun x : ℝ ↦ x - (p : ℝ)) (1 / 4 : ℝ≥0)
      Ber((1 : ℝ), 0, p) := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (by fun_prop) hBer_mem hBer_mean
    have hparam : (‖(1 - (p : ℝ)) - (-(p : ℝ))‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
      have hsub : (1 - (p : ℝ)) - (-(p : ℝ)) = 1 := by ring
      rw [hsub, nnNorm_one]
      norm_num
    rwa [hparam] at h
  have hBer_mgf (t : ℝ) :
      Real.exp (-t * (p : ℝ)) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ≤
        Real.exp (t ^ 2 / 8) := by
    have hle := hBer_subG.mgf_le t
    have hmgf : mgf (fun x : ℝ ↦ x - (p : ℝ)) Ber((1 : ℝ), 0, p) t =
        Real.exp (-t * (p : ℝ)) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t) := by
      rw [mgf, integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      rw [show t * (1 - (p : ℝ)) = -t * (p : ℝ) + t by ring, Real.exp_add,
        show t * (0 - (p : ℝ)) = -t * (p : ℝ) by ring]
      ring
    rw [hmgf] at hle
    refine hle.trans_eq ?_
    congr 1
    push_cast
    ring
  have hX_cast : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).comp hX
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hint : Integrable (fun ω ↦ Real.exp (t * (X ω : ℝ))) P :=
      (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
        hX_cast.aemeasurable).mp
        (by rw [hX_cast.map_eq]; exact integrable_map_cast_binomial _)
    have hfun : (fun ω ↦ Real.exp (t * ((X ω : ℝ) - (n : ℝ) * (p : ℝ)))) =
        fun ω ↦ Real.exp (-t * ((n : ℝ) * (p : ℝ))) * Real.exp (t * (X ω : ℝ)) := by
      ext ω
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun]
    exact hint.const_mul _
  · have hmgf_eq : mgf (fun ω ↦ (X ω : ℝ) - (n : ℝ) * (p : ℝ)) P t =
        (Real.exp (-t * (p : ℝ)) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t)) ^ n := by
      rw [mgf]
      have hfun : (fun ω ↦ Real.exp (t * ((X ω : ℝ) - (n : ℝ) * (p : ℝ)))) =
          fun ω ↦ Real.exp (-t * ((n : ℝ) * (p : ℝ))) * Real.exp (t * (X ω : ℝ)) := by
        ext ω
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfun, integral_const_mul, ← integral_map (f := fun x : ℝ ↦ Real.exp (t * x))
        hX_cast.aemeasurable (by fun_prop), hX_cast.map_eq]
      change Real.exp (-t * ((n : ℝ) * (p : ℝ))) * mgf id Bin(ℝ, n, p) t = _
      rw [TauCeti.Probability.mgf_id_map_cast_binomial, mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hmgf_eq]
    calc (Real.exp (-t * (p : ℝ)) * (1 - (p : ℝ) + (p : ℝ) * Real.exp t)) ^ n
        ≤ (Real.exp (t ^ 2 / 8)) ^ n := by
          refine pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) ?_) (hBer_mgf t) n
          nlinarith [p.2.1, p.2.2, Real.exp_pos t]
      _ = Real.exp (((((n : ℝ≥0) / 4 : ℝ≥0) : ℝ)) * t ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring

/-- Two-sided Hoeffding tail bound for a `Binomial(n, p)` random variable: for `0 ≤ ε`,
`P.real {ω | ε ≤ |X ω - n * p|} ≤ 2 * exp (-ε ^ 2 / (2 * n))`. -/
theorem measureReal_abs_sub_binomial_ge_le (n : ℕ) (p : unitInterval) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} (hX : HasLaw X Bin(n, p) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ))) := by
  have hsubG := hasSubgaussianMGF_sub_binomial n p hX
  have hct : |(n : ℝ) * (p : ℝ) - (n : ℝ) * (p : ℝ)| ≤ ε / 2 := by
    simpa using div_nonneg hε zero_le_two
  refine (TauCeti.Probability.measureReal_abs_sub_ge_le_of_hasSubgaussianMGF hsubG hct).trans_eq ?_
  congr 2
  push_cast
  ring

/-- Polynomial-decay concentration bound at the `C * √(n * log n)` scale for a `Binomial(n, p)`
random variable when `1 ≤ n` and `2 ≤ C`. -/
theorem measureReal_abs_sub_binomial_gt_sqrt_log_le (n : ℕ) (hn : 1 ≤ n) (p : unitInterval)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} (hX : HasLaw X Bin(n, p) P)
    {C : ℝ} (hC : 2 ≤ C) :
    P.real {ω | C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) <
      |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} ≤ C * (n : ℝ) ^ (-2 : ℤ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hC_nn : 0 ≤ C := by linarith
  let ε : ℝ := C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hε_nn : 0 ≤ ε := mul_nonneg hC_nn (Real.sqrt_nonneg _)
  have : IsFiniteMeasure P := hX.isFiniteMeasure
  have hmono : P.real {ω | ε < |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      P.real {ω | ε ≤ |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} :=
    measureReal_mono fun _ (hω : ε < _) ↦ le_of_lt hω
  have htail := measureReal_abs_sub_binomial_ge_le n p hX hε_nn
  have hε_sq : ε ^ 2 = C ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)]
  have hexp_eq : -ε ^ 2 / (2 * (n : ℝ)) = -(C ^ 2 / 2) * Real.log (n : ℝ) := by
    rw [hε_sq]
    field_simp
  have hC2_le : -(C ^ 2 / 2) ≤ -2 := by nlinarith
  have hexp_le : Real.exp (-ε ^ 2 / (2 * (n : ℝ))) ≤ (n : ℝ) ^ (-2 : ℤ) := by
    rw [hexp_eq]
    calc Real.exp (-(C ^ 2 / 2) * Real.log (n : ℝ))
        ≤ Real.exp (-2 * Real.log (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC2_le hlog_nn)
      _ = (Real.exp ((2 : ℕ) * Real.log (n : ℝ)))⁻¹ := by
          rw [← Real.exp_neg]
          congr 1
          norm_num
      _ = ((Real.exp (Real.log (n : ℝ))) ^ 2)⁻¹ := by rw [Real.exp_nat_mul]
      _ = (n : ℝ) ^ (-2 : ℤ) := by
          rw [Real.exp_log hn_pos]
          norm_num
  calc P.real {ω | ε < |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|}
      ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ))) := hmono.trans htail
    _ ≤ 2 * (n : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
    _ ≤ C * (n : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right hC (zpow_nonneg hn_pos.le _)

/-! ### Characteristic Function and CLT for Linear Combinations of Independent Binomials -/

private lemma charFun_map_scaled_sub_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (a t : ℝ) :
    charFun (P.map (fun ω ↦ a * ((X ω : ℝ) - (n : ℝ) * (p : ℝ)))) t =
      (charFun ((Ber((1 : ℝ), 0, p)).map (fun x : ℝ ↦ x - (p : ℝ))) (a * t)) ^ n := by
  have hX_cast : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).comp hX
  have hcomp1 : (fun ω ↦ a * ((X ω : ℝ) - (n : ℝ) * (p : ℝ))) =
      fun ω ↦ a * ((fun ω' ↦ (X ω' : ℝ) - (n : ℝ) * (p : ℝ)) ω) := rfl
  rw [hcomp1, charFun_map_mul_comp (by fun_prop) a t]
  have hcomp2 : (fun ω ↦ (X ω : ℝ) - (n : ℝ) * (p : ℝ)) =
      (fun x : ℝ ↦ x + (-(n : ℝ) * (p : ℝ))) ∘ (fun ω ↦ (X ω : ℝ)) := by
    ext ω
    simp [sub_eq_add_neg]
  rw [hcomp2, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX_cast.aemeasurable,
    hX_cast.map_eq, charFun_map_add_const, TauCeti.Probability.charFun_map_cast_binomial]
  have hBer : (fun x : ℝ ↦ x - (p : ℝ)) = fun x : ℝ ↦ x + (-(p : ℝ)) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hBer, charFun_map_add_const, TauCeti.Probability.charFun_bernoulliMeasure, mul_pow,
    ← Complex.exp_nat_mul]
  congr 2
  simp only [Real.inner_apply, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private lemma taylor_charFun_centered_bernoulli (p : unitInterval)
    (hp : 0 < (p : ℝ) * (1 - (p : ℝ))) :
    (fun u : ℝ ↦ charFun ((Ber((1 : ℝ), 0, p)).map (fun x : ℝ ↦ x - (p : ℝ))) u -
      (1 - (((p : ℝ) * (1 - (p : ℝ)) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2)) =o[𝓝 0]
      fun u : ℝ ↦ u ^ 2 := by
  let σ2 : ℝ := (p : ℝ) * (1 - (p : ℝ))
  let σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hp
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hp.le
  let μB : Measure ℝ := Ber((1 : ℝ), 0, p)
  let Y : ℝ → ℝ := fun x ↦ (x - (p : ℝ)) / σ
  have hY_meas : AEMeasurable Y μB := by fun_prop
  have hY_mean : μB[Y] = 0 := by
    have hfun : Y = fun x ↦ σ⁻¹ * (x - (p : ℝ)) := by
      ext x
      simp [Y, div_eq_inv_mul]
    rw [hfun, integral_const_mul,
      integral_sub (integrable_bernoulliMeasure _ _ _ _) (integrable_const _),
      TauCeti.Probability.integral_id_bernoulliMeasure, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, mul_zero]
  have hY_sq : μB[Y ^ 2] = 1 := by
    have hfun : Y ^ 2 = fun x ↦ (σ ^ 2)⁻¹ * (x - (p : ℝ)) ^ 2 := by
      ext x
      simp only [Pi.pow_apply, Y]
      ring
    have hvar : ∫ x : ℝ, (x - (p : ℝ)) ^ 2 ∂μB = σ2 := by
      rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, σ2]
      ring
    rw [hfun, integral_const_mul, hvar, ← hσ_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')
  have htend : Tendsto (fun u : ℝ ↦ σ * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul σ).continuousAt (x := 0) |>.tendsto
  have htay := (taylor_charFun_two hY_meas hY_mean hY_sq).comp_tendsto htend
  have hchar (u : ℝ) :
      charFun (μB.map Y) (σ * u) = charFun (μB.map (fun x : ℝ ↦ x - (p : ℝ))) u := by
    have hY_comp : Y = (σ⁻¹ * ·) ∘ (fun x : ℝ ↦ x - (p : ℝ)) := by
      ext x
      simp [Y, div_eq_inv_mul]
    rw [hY_comp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
      charFun_map_mul, inv_mul_cancel_left₀ hσ_pos.ne']
  have htay2 : (fun u : ℝ ↦ charFun (μB.map Y) (σ * u) - (1 - ((σ * u : ℝ) : ℂ) ^ 2 / 2))
      =o[𝓝 0] fun u : ℝ ↦ u ^ 2 := by
    refine (htay.congr' EventuallyEq.rfl (.of_forall fun u ↦ ?_)).of_const_mul_right (c := σ2)
    change (σ * u) ^ 2 = σ2 * u ^ 2
    rw [mul_pow, hσ_sq]
  refine htay2.congr' (.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hchar u]
  congr 2
  have hcoe : ((σ * u : ℝ) : ℂ) ^ 2 =
      (((p : ℝ) * (1 - (p : ℝ)) : ℝ) : ℂ) * (u : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, mul_pow, hσ_sq, Complex.ofReal_mul]
    simp [σ2]
  rw [hcoe]

/-- Pointwise convergence of the characteristic function of a scaled centered `Binomial(n i, p)`
random variable to `exp (-v * t ^ 2 / 2)` when `n i * a i ^ 2 * p * (1 - p) → v` and `a i → 0`. -/
theorem tendsto_charFun_scaled_sub_binomial (p : unitInterval) {ι : Type*} {l : Filter ι}
    (n : ι → ℕ) (a : ι → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hva : Tendsto (fun i ↦ (n i : ℝ) * a i ^ 2 * (p : ℝ) * (1 - (p : ℝ))) l (𝓝 v))
    (ha0 : Tendsto a l (𝓝 0)) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {X : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i)) (t : ℝ) :
    Tendsto (fun i ↦ charFun ((P i).map (fun ω ↦ a i * ((X i ω : ℝ) - (n i : ℝ) * (p : ℝ)))) t)
      l (𝓝 (Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2))) := by
  let φ : ℝ → ℂ := fun u ↦ charFun ((Ber((1 : ℝ), 0, p)).map (fun x : ℝ ↦ x - (p : ℝ))) u
  have hchar (i : ι) :
      charFun ((P i).map (fun ω ↦ a i * ((X i ω : ℝ) - (n i : ℝ) * (p : ℝ)))) t =
        (φ (a i * t)) ^ (n i) :=
    charFun_map_scaled_sub_binomial (hX i) (a i) t
  simp_rw [hchar]
  rcases (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)).eq_or_lt' with hσ2 | hσ2
  · rcases eq_or_ne l ⊥ with rfl | hl
    · exact tendsto_bot
    have : l.NeBot := ⟨hl⟩
    have hv0 : v = 0 := by
      have hva0 : (fun i ↦ (n i : ℝ) * a i ^ 2 * (p : ℝ) * (1 - (p : ℝ))) = fun _ ↦ 0 := by
        ext i
        rw [mul_assoc _ (p : ℝ) (1 - (p : ℝ)), hσ2, mul_zero]
      rw [hva0] at hva
      exact tendsto_nhds_unique hva tendsto_const_nhds
    have hφ1 : ∀ u : ℝ, φ u = 1 := fun u ↦ by
      have hBer : (fun x : ℝ ↦ x - (p : ℝ)) = fun x : ℝ ↦ x + (-(p : ℝ)) := by
        ext x
        simp [sub_eq_add_neg]
      simp only [φ, hBer, charFun_map_add_const, TauCeti.Probability.charFun_bernoulliMeasure,
        Real.inner_apply]
      rcases mul_eq_zero.mp hσ2 with hp0 | hp1
      · simp [hp0]
      · have hp1' : (p : ℝ) = 1 := (sub_eq_zero.mp hp1).symm
        simp only [hp1', Complex.ofReal_one, sub_self, zero_add, one_mul, Complex.ofReal_neg,
          neg_mul]
        rw [mul_comm (u : ℂ) Complex.I, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp [hφ1, hv0]
  · let σ2 : ℝ := (p : ℝ) * (1 - (p : ℝ))
    have htay := taylor_charFun_centered_bernoulli p hσ2
    let g : ℝ → ℂ := fun u ↦ φ u - (1 - (σ2 : ℂ) * (u : ℂ) ^ 2 / 2)
    have hg : g =o[𝓝 0] fun u : ℝ ↦ u ^ 2 := htay
    let u : ι → ℝ := fun i ↦ a i * t
    have hu0 : Tendsto u l (𝓝 0) := by simpa [u] using ha0.mul_const t
    let z : ι → ℂ := fun i ↦ φ (u i) - 1
    have hz_eq (i : ι) : z i = g (u i) - (σ2 : ℂ) * (u i : ℂ) ^ 2 / 2 := by
      simp [z, g]
      ring
    have hg0 : Tendsto (fun i ↦ g (u i)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hu0.eventually (hg.bound zero_lt_one) |>.mono fun i hi ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using hi) ?_
      simpa using hu0.pow 2
    have hz0 : Tendsto z l (𝓝 0) := by
      rw [show z = fun i ↦ g (u i) - (σ2 : ℂ) * (u i : ℂ) ^ 2 / 2 from funext hz_eq]
      have hquad0 : Tendsto (fun i ↦ (σ2 : ℂ) * (u i : ℂ) ^ 2 / 2) l (𝓝 0) := by
        have huc : Tendsto (fun i ↦ (u i : ℂ)) l (𝓝 0) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hu0).trans (by simp)
        simpa using (tendsto_const_nhds.mul (huc.pow 2)).div_const 2
      convert hg0.sub hquad0
      ring
    have hz_half : ∀ᶠ i in l, ‖z i‖ ≤ 1 / 2 :=
      hz0.norm.eventually (ge_mem_nhds (by norm_num))
    have hz_quad : ∀ᶠ i in l, ‖z i‖ ≤ (1 + σ2 / 2) * (u i) ^ 2 := by
      filter_upwards [hu0.eventually (hg.bound zero_lt_one)] with i hi
      rw [hz_eq]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖g (u i)‖ ≤ (u i) ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hi
      have h2 : ‖(σ2 : ℂ) * (u i : ℂ) ^ 2 / 2‖ = (σ2 / 2) * (u i) ^ 2 := by
        rw [norm_div, norm_mul, Complex.norm_of_nonneg hσ2.le, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_ofNat]
        ring
      linarith
    have hna2 : Tendsto (fun i ↦ (n i : ℝ) * a i ^ 2) l (𝓝 (v / σ2)) := by
      have hva' : Tendsto (fun i ↦ ((n i : ℝ) * a i ^ 2) * σ2) l (𝓝 v) := by
        refine hva.congr fun i ↦ ?_
        simp only [σ2]
        ring
      exact (hva'.div_const σ2).congr fun i ↦ mul_div_cancel_right₀ _ hσ2.ne'
    have hTerm1 : Tendsto (fun i ↦ (n i : ℂ) * (Complex.log (1 + z i) - z i)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero'
        (g := fun i ↦ (1 + σ2 / 2) ^ 2 * ((n i : ℝ) * a i ^ 2) * a i ^ 2 * t ^ 4)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [hz_half, hz_quad] with i hi_half hi_quad
        have hi_lt : ‖z i‖ < 1 := lt_of_le_of_lt hi_half (by norm_num)
        have hlog := Complex.norm_log_one_add_sub_self_le hi_lt
        have hinv : (1 - ‖z i‖)⁻¹ / 2 ≤ 1 := by
          have h12 : (1 / 2 : ℝ) ≤ 1 - ‖z i‖ := by linarith
          have hinv2 : (1 - ‖z i‖)⁻¹ ≤ 2 := by
            rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
            linarith
          linarith
        have hlog_sq : ‖Complex.log (1 + z i) - z i‖ ≤ ‖z i‖ ^ 2 := by
          calc ‖Complex.log (1 + z i) - z i‖
              ≤ ‖z i‖ ^ 2 * ((1 - ‖z i‖)⁻¹ / 2) := by simpa [mul_div_assoc] using hlog
            _ ≤ ‖z i‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
            _ = ‖z i‖ ^ 2 := mul_one _
        have hz_sq : ‖z i‖ ^ 2 ≤ ((1 + σ2 / 2) * (u i) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hi_quad 2
        rw [norm_mul, Complex.norm_natCast]
        calc (n i : ℝ) * ‖Complex.log (1 + z i) - z i‖
            ≤ (n i : ℝ) * (((1 + σ2 / 2) * (u i) ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (hlog_sq.trans hz_sq) (Nat.cast_nonneg _)
          _ = (1 + σ2 / 2) ^ 2 * ((n i : ℝ) * a i ^ 2) * a i ^ 2 * t ^ 4 := by
              simp only [u]
              ring
      · have ha2 : Tendsto (fun i ↦ a i ^ 2) l (𝓝 0) := by simpa using ha0.pow 2
        have hlim := (((tendsto_const_nhds (x := (1 + σ2 / 2) ^ 2)).mul hna2).mul ha2).mul_const
          (t ^ 4)
        simpa using hlim
    have hTerm2 : Tendsto (fun i ↦ (n i : ℂ) * g (u i)) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let M : ℝ := (v / σ2 + 1) * (t ^ 2 + 1)
      have hM_pos : 0 < M := mul_pos (add_pos_of_nonneg_of_pos (div_nonneg hv hσ2.le) zero_lt_one)
        (add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one)
      let δ : ℝ := (ε / 2) / M
      have hδ_pos : 0 < δ := div_pos (half_pos hε) hM_pos
      have hna2_lt : ∀ᶠ i in l, (n i : ℝ) * a i ^ 2 < v / σ2 + 1 :=
        hna2.eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hu0.eventually (hg.bound hδ_pos), hna2_lt] with i hi_g hi_na
      rw [dist_zero_right, norm_mul, Complex.norm_natCast]
      have hi_g' : ‖g (u i)‖ ≤ δ * (a i ^ 2 * t ^ 2) := by
        simpa [u, Real.norm_eq_abs, sq_abs, mul_pow] using hi_g
      calc (n i : ℝ) * ‖g (u i)‖
          ≤ (n i : ℝ) * (δ * (a i ^ 2 * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hi_g' (Nat.cast_nonneg _)
        _ = δ * ((n i : ℝ) * a i ^ 2) * t ^ 2 := by ring
        _ ≤ δ * (v / σ2 + 1) * (t ^ 2 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hi_na.le hδ_pos.le) (by linarith)
              (sq_nonneg t) (by positivity)
        _ = δ * M := by dsimp only [M]; ring
        _ = ε / 2 := by dsimp only [δ]; exact div_mul_cancel₀ _ hM_pos.ne'
        _ < ε := half_lt_self hε
    have hTerm3 : Tendsto (fun i ↦ (((n i : ℝ) * a i ^ 2 * σ2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
        l (𝓝 ((v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      have hva_r : Tendsto (fun i ↦ (n i : ℝ) * a i ^ 2 * σ2) l (𝓝 v) :=
        hva.congr fun i ↦ by simp only [σ2]; ring
      have hva_c : Tendsto (fun i ↦ (((n i : ℝ) * a i ^ 2 * σ2 : ℝ) : ℂ)) l (𝓝 (v : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hva_r
      exact (hva_c.mul_const _).div_const 2
    have hlog_lim : Tendsto (fun i ↦ (n i : ℂ) * Complex.log (1 + z i))
        l (𝓝 (-(v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      have hid (i : ι) : (n i : ℂ) * Complex.log (1 + z i) =
          (n i : ℂ) * (Complex.log (1 + z i) - z i) + (n i : ℂ) * g (u i) -
            (((n i : ℝ) * a i ^ 2 * σ2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 := by
        simp only [z, g, u, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
        ring
      simp_rw [hid]
      simpa [neg_div] using (hTerm1.add hTerm2).sub hTerm3
    have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp hlog_lim
    refine hexp_lim.congr' ?_
    filter_upwards [hz_half] with i hi_half
    have h1z_ne : 1 + z i ≠ 0 := by
      intro h0
      have hz1 : z i = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hz1, norm_neg, norm_one] at hi_half
      norm_num at hi_half
    have hφ_eq : φ (u i) = 1 + z i := by simp [z]
    dsimp only [Function.comp_apply]
    rw [hφ_eq, Complex.exp_nat_mul, Complex.exp_log h1z_ne]

/-- Central limit theorem for linear combinations of two independent binomial random variables:
if `X i ~ Binomial(n i, p)` and `Y i ~ Binomial(m i, p)` are independent with `a i → 0`,
`b i → 0`, `n i * a i ^ 2 * p * (1 - p) → v₁`, and `m i * b i ^ 2 * p * (1 - p) → v₂` along a
countably generated filter `l`, then `a i * (X i - n i * p) + b i * (Y i - m i * p)` converges
in distribution to `N(0, v₁ + v₂)`. -/
theorem tendstoInDistribution_linear_comb_binomial {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {p : unitInterval} {n m : ι → ℕ} {a b : ι → ℝ} {v₁ v₂ : ℝ}
    {X Y : ∀ i, Ω i → ℕ} {Z : Ω' → ℝ}
    (ha0 : Tendsto a l (𝓝 0)) (hb0 : Tendsto b l (𝓝 0))
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hva : Tendsto (fun i ↦ (n i : ℝ) * a i ^ 2 * (p : ℝ) * (1 - (p : ℝ))) l (𝓝 v₁))
    (hvb : Tendsto (fun i ↦ (m i : ℝ) * b i ^ 2 * (p : ℝ) * (1 - (p : ℝ))) l (𝓝 v₂))
    (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    (hZ : HasLaw Z (gaussianReal 0 ⟨v₁ + v₂, add_nonneg hv₁ hv₂⟩) P') :
    TendstoInDistribution
      (fun i ω ↦ a i * ((X i ω : ℝ) - (n i : ℝ) * (p : ℝ)) +
        b i * ((Y i ω : ℝ) - (m i : ℝ) * (p : ℝ)))
      l Z P P' := by
  let W : (i : ι) → Ω i → ℝ := fun i ω ↦
    a i * ((X i ω : ℝ) - (n i : ℝ) * (p : ℝ)) + b i * ((Y i ω : ℝ) - (m i : ℝ) * (p : ℝ))
  have hW_meas : ∀ i, AEMeasurable (W i) (P i) := fun i ↦
    ((Measurable.of_discrete.comp_aemeasurable (hX i).aemeasurable).sub_const _ |>.const_mul _).add
      ((Measurable.of_discrete.comp_aemeasurable (hY i).aemeasurable).sub_const _ |>.const_mul _)
  refine (tendstoInDistribution_iff_forall_seq_tendsto hW_meas hZ.aemeasurable).mpr fun u hu ↦ ?_
  refine TendstoInDistribution.of_tendsto_charFun (fun k ↦ hW_meas (u k)) hZ.aemeasurable
    fun t ↦ ?_
  have hchar_prod (k : ℕ) :
      charFun ((P (u k)).map (W (u k))) t =
        charFun ((P (u k)).map (fun ω ↦ a (u k) * ((X (u k) ω : ℝ) - (n (u k) : ℝ) * (p : ℝ))))
          t *
        charFun ((P (u k)).map (fun ω ↦ b (u k) * ((Y (u k) ω : ℝ) - (m (u k) : ℝ) * (p : ℝ))))
          t := by
    let f : ℕ → ℝ := fun x ↦ a (u k) * ((x : ℝ) - (n (u k) : ℝ) * (p : ℝ))
    let g : ℕ → ℝ := fun y ↦ b (u k) * ((y : ℝ) - (m (u k) : ℝ) * (p : ℝ))
    have hindep_fg : IndepFun (f ∘ X (u k)) (g ∘ Y (u k)) (P (u k)) :=
      (hindep (u k)).comp Measurable.of_discrete Measurable.of_discrete
    have hfun_eq : W (u k) = fun ω ↦ (f ∘ X (u k)) ω + (g ∘ Y (u k)) ω := rfl
    rw [hfun_eq]
    exact congrFun (hindep_fg.charFun_map_fun_add_eq_mul
      (Measurable.of_discrete.comp_aemeasurable (hX (u k)).aemeasurable)
      (Measurable.of_discrete.comp_aemeasurable (hY (u k)).aemeasurable)) t
  simp_rw [hchar_prod]
  have hlim1 := tendsto_charFun_scaled_sub_binomial p (n ∘ u) (a ∘ u) hv₁
    (hva.comp hu) (ha0.comp hu) (fun k ↦ hX (u k)) t
  have hlim2 := tendsto_charFun_scaled_sub_binomial p (m ∘ u) (b ∘ u) hv₂
    (hvb.comp hu) (hb0.comp hu) (fun k ↦ hY (u k)) t
  have hlim_Z : charFun (P'.map Z) t =
      Complex.exp (-(v₁ : ℂ) * (t : ℂ) ^ 2 / 2) *
        Complex.exp (-(v₂ : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have hcf : charFun (gaussianReal (0 : ℝ) ⟨v₁ + v₂, add_nonneg hv₁ hv₂⟩) t =
        Complex.exp (-(v₁ : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (-(v₂ : ℂ) * (t : ℂ) ^ 2 / 2) := by
      have h := charFun_gaussianReal (μ := 0) (v := NNReal.mk (v₁ + v₂) (add_nonneg hv₁ hv₂)) t
      change charFun (gaussianReal (0 : ℝ) ⟨v₁ + v₂, add_nonneg hv₁ hv₂⟩) t = _ at h
      rw [h, ← Complex.exp_add]
      congr 1
      simp only [NNReal.coe_mk, Complex.ofReal_add, Complex.ofReal_zero]
      ring
    rw [hZ.map_eq, hcf]
  rw [hlim_Z]
  exact hlim1.mul hlim2

end Papers.arxiv_2506_13071
