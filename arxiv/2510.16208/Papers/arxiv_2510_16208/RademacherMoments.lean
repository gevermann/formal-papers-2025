module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.Defs
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Rademacher Action Moments and Isotropic Kronecker Covariates

This module formalizes the moment, sub-Gaussianity, and Kronecker-covariate isotropy properties
for uniform Rademacher exploration actions from Sunmook Choi, Yahya Sattar, Yassir Jedra,
Maryam Fazel, and Sarah Dean, *Explore-then-Commit for Nonstationary Linear Bandits with Latent
Dynamics* (`arXiv:2510.16208v1`), under standard Lean axioms:

1. Coordinate properties, centered isotropy, identity sub-Gaussian covariance proxy, and fourth
   and mixed second-moment bounds for uniform Rademacher action vectors on `{-1, +1}^p`.
2. Centered isotropy of the Kronecker regression covariates `ũ_t = ū_{t-1} ⊗ u_t` for independent
   centered isotropic actions, and the uniform fourth-moment bound `𝔼[(vᵀ ũ_t)^4] ≤ 9 ‖v‖_2^4`
   (`m_4 = 9`) for Rademacher exploration.

## Main declarations

* `Papers.arxiv_2510_16208.norm_toLp_eq_sqrt_of_mem_vertexActions`
* `Papers.arxiv_2510_16208.ae_mem_vertexActions_of_hasLaw_rademacherVecMeasure`
* `Papers.arxiv_2510_16208.isCenteredIsotropic_of_hasLaw_rademacherVecMeasure`
* `Papers.arxiv_2510_16208.hasSubgaussianCovProxy_of_hasLaw_rademacherVecMeasure`
* `Papers.arxiv_2510_16208.integrable_rademacher_fourth_moment_dotProduct`
* `Papers.arxiv_2510_16208.rademacher_fourth_moment_dotProduct_le`
* `Papers.arxiv_2510_16208.integrable_rademacher_second_moment_mul_dotProduct`
* `Papers.arxiv_2510_16208.rademacher_second_moment_mul_dotProduct_le`
* `Papers.arxiv_2510_16208.covariateVec_centered_isotropic`
* `Papers.arxiv_2510_16208.integrable_covariateVec_fourth_moment`
* `Papers.arxiv_2510_16208.covariateVec_fourth_moment_le_nine`

## Source correspondence

* `supplement.tex` (`arXiv:2510.16208v1`): Section 2.1 and Section 2.6
  (`\label{supp:subsec:bounded-fourth-moment}`, Equations `\label{eqn:forth_moment_expression}`,
  and `\label{eqn:bound_on_zk_zl_square}`).

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### 1. Rademacher Vector Moments and Sub-Gaussianity -/

private theorem continuous_finsetSum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem continuous_dotProduct_const {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ dotProduct q x) :=
  continuous_finsetSum_real univ fun i _ ↦ continuous_const.mul (continuous_apply i)

private theorem hasLaw_coord_of_hasLaw_rademacherVecMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ)
    (i : Fin p) : HasLaw (fun ω ↦ u ω i) TauCeti.Probability.rademacherMeasure μ := by
  rw [rademacherVecMeasure_def] at hu
  exact (MeasureTheory.measurePreserving_eval _ i).fun_comp_hasLaw hu

private theorem iIndepFun_coord_of_hasLaw_rademacherVecMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ) :
    iIndepFun (fun (i : Fin p) ω ↦ u ω i) μ := by
  have : IsProbabilityMeasure μ := hu.isProbabilityMeasure
  rw [ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi
    (hasLaw_coord_of_hasLaw_rademacherVecMeasure hu), ← rademacherVecMeasure_def]
  exact hu

/-- Every vertex action in `{-1, +1}^p` has Euclidean norm `√p`. -/
theorem norm_toLp_eq_sqrt_of_mem_vertexActions {p : ℕ} {x : Fin p → ℝ} (hx : x ∈ vertexActions p) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt p := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = (p : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
    exact (sum_congr rfl fun i _ ↦ mem_vertexSet_sq_eq_one hx i).trans (by simp)
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- A random vector with law `rademacherVecMeasure p` takes values in `vertexActions p` almost
everywhere and has Euclidean norm `√p` almost everywhere. -/
theorem ae_mem_vertexActions_of_hasLaw_rademacherVecMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ) :
    (∀ᵐ ω ∂μ, u ω ∈ vertexActions p) ∧ (∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (u ω)‖ = Real.sqrt p) := by
  have hmem : ∀ᵐ ω ∂μ, u ω ∈ vertexActions p := by
    simp only [mem_vertexSet_iff, ae_all_iff]; intro i
    have hi := (hasLaw_coord_of_hasLaw_rademacherVecMeasure hu i).map_eq
    exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hi).mono
      fun _ hω ↦ hω.symm
  exact ⟨hmem, hmem.mono fun _ hω ↦ norm_toLp_eq_sqrt_of_mem_vertexActions hω⟩

/-- A random vector distributed according to `rademacherVecMeasure p` is centered and isotropic. -/
theorem isCenteredIsotropic_of_hasLaw_rademacherVecMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ) :
    IsCenteredIsotropic u μ := by
  have : IsProbabilityMeasure μ := hu.isProbabilityMeasure
  have hcoord := hasLaw_coord_of_hasLaw_rademacherVecMeasure hu
  have hind := iIndepFun_coord_of_hasLaw_rademacherVecMeasure hu
  rw [isCenteredIsotropic_def]
  refine ⟨fun i ↦
    ⟨(hcoord i).integrable (TauCeti.Probability.integrable_rademacherMeasure id),
      by rw [(hcoord i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]⟩,
    fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    refine ⟨by simpa only [Function.comp_def, sq] using
      (hcoord i).integrable_comp (TauCeti.Probability.integrable_pow_rademacherMeasure 2), ?_⟩
    have hval : ∫ ω, u ω i * u ω i ∂μ = ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure := by
      simpa only [Function.comp_def, sq] using
        (hcoord i).integral_comp (f := fun x : ℝ ↦ x ^ 2)
          (Continuous.aestronglyMeasurable (continuous_pow 2))
    rw [hval, TauCeti.Probability.integral_pow_rademacherMeasure]; simp
  · have hij_ind : IndepFun (fun ω ↦ u ω i) (fun ω ↦ u ω j) μ := hind.indepFun hij
    have hi_int := (hcoord i).integrable (TauCeti.Probability.integrable_rademacherMeasure id)
    have hj_int := (hcoord j).integrable (TauCeti.Probability.integrable_rademacherMeasure id)
    refine ⟨hij_ind.integrable_mul hi_int hj_int, ?_⟩
    rw [hij_ind.integral_fun_mul_eq_mul_integral hi_int.aestronglyMeasurable
      hj_int.aestronglyMeasurable, (hcoord i).integral_eq,
      TauCeti.Probability.integral_id_rademacherMeasure, zero_mul]
    simp [hij]

private theorem hasSubgaussianMGF_rademacherMeasure_id :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure where
  integrable_exp_mul := TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure
  mgf_le t := by
    rw [TauCeti.Probability.mgf_id_rademacherMeasure]
    simpa only [NNReal.coe_one, one_mul] using Real.cosh_le_exp_half_sq t

/-- A uniform Rademacher random vector on `{-1, +1}^p` has sub-Gaussian covariance proxy `I_p`. -/
theorem hasSubgaussianCovProxy_of_hasLaw_rademacherVecMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ) :
    HasSubgaussianCovProxy u (1 : Matrix (Fin p) (Fin p) ℝ) μ := by
  have : IsProbabilityMeasure μ := hu.isProbabilityMeasure
  have hcoord := hasLaw_coord_of_hasLaw_rademacherVecMeasure hu
  have hind := iIndepFun_coord_of_hasLaw_rademacherVecMeasure hu
  rw [hasSubgaussianCovProxy_def]
  refine ⟨Matrix.PosSemidef.one, hu.aemeasurable, fun v ↦ ?_⟩
  have hterm : ∀ i : Fin p,
      HasSubgaussianMGF (fun ω ↦ v i * u ω i) (Real.toNNReal (v i ^ 2)) μ := fun i ↦ by
    have h1 : HasSubgaussianMGF (fun ω ↦ u ω i) 1 μ := by
      rw [← HasSubgaussianMGF.id_map_iff (hcoord i).aemeasurable, (hcoord i).map_eq]
      exact hasSubgaussianMGF_rademacherMeasure_id
    have hc : (⟨v i ^ 2, sq_nonneg (v i)⟩ : ℝ≥0) * 1 = Real.toNNReal (v i ^ 2) := by
      ext; simp [Real.coe_toNNReal _ (sq_nonneg (v i))]
    exact hc ▸ h1.const_mul (v i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (hind.comp (fun i x ↦ v i * x) fun i ↦ measurable_const_mul (v i)) (s := univ)
    fun i _ ↦ hterm i
  have hparam : (∑ i : Fin p, Real.toNNReal (v i ^ 2)) =
      Real.toNNReal (quadForm (1 : Matrix (Fin p) (Fin p) ℝ) v) := by
    ext; rw [NNReal.coe_sum, quadForm_def, Matrix.one_mulVec, dotProduct,
      Real.coe_toNNReal _ (sum_nonneg fun i _ ↦ mul_self_nonneg (v i))]
    exact sum_congr rfl fun i _ ↦ by rw [Real.coe_toNNReal _ (sq_nonneg (v i)), sq]
  rw [← hparam]
  simpa only [dotProduct, Function.comp_def] using hsum

private theorem integrable_of_continuous_rademacherPi {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) := by
  set ν := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) 1).exists_bound_of_continuousOn hf.continuousOn
  have hall : ∀ᵐ x ∂ν, ∀ i : ι, |x i| ≤ 1 := by
    rw [ae_all_iff]; intro i
    have hmap := (MeasureTheory.measurePreserving_eval
      (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
      with x hx; rcases hx with h | h <;> simp [h]
  refine Integrable.of_bound hf.aestronglyMeasurable C (hall.mono fun x hx ↦ hC x ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa only [Real.norm_eq_abs] using hx

private theorem rademacherPi_sum_moments {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (s : Finset ι) :
    let ν := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
    (∫ x, (∑ i ∈ s, q i * x i) ∂ν = 0) ∧ (∫ x, (∑ i ∈ s, q i * x i) ^ 2 ∂ν = ∑ i ∈ s, q i ^ 2) ∧
    (∫ x, (∑ i ∈ s, q i * x i) ^ 3 ∂ν = 0) ∧
    (∫ x, (∑ i ∈ s, q i * x i) ^ 4 ∂ν =
      (∑ i ∈ s, q i ^ 4) + 3 * ∑ i ∈ s, ∑ j ∈ s.erase i, q i ^ 2 * q j ^ 2) := by
  intro ν
  have hind_pi : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i) ν :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    set A : (ι → ℝ) → ℝ := fun x ↦ q a * x a
    set B : (ι → ℝ) → ℝ := fun x ↦ ∑ i ∈ s, q i * x i
    have hAB_ind : IndepFun A B ν := by
      have hfin := hind_pi.indepFun_finset ({a} : Finset ι) s
        (Finset.disjoint_singleton_left.mpr ha) fun _ ↦ measurable_pi_apply _
      let φA : (({a} : Finset ι) → ℝ) → ℝ := fun u ↦ q a * u ⟨a, mem_singleton_self a⟩
      let φB : (s → ℝ) → ℝ := fun u ↦ ∑ i ∈ s.attach, q i.1 * u i
      exact (hfin.comp (by fun_prop : Measurable φA)
        (continuous_finsetSum_real s.attach fun i _ ↦
          continuous_const.mul (continuous_apply i)).measurable).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl)
        (Filter.Eventually.of_forall fun x ↦ Finset.sum_attach s fun i ↦ q i * x i)
    have hA_law : HasLaw (fun x : ι → ℝ ↦ x a) TauCeti.Probability.rademacherMeasure ν :=
      (MeasureTheory.measurePreserving_eval
        (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) a).hasLaw
    have hA_pow (m : ℕ) : ∫ x, (x a) ^ m ∂ν = if Even m then 1 else 0 := by
      simpa only [Function.comp_def, TauCeti.Probability.integral_pow_rademacherMeasure] using
        hA_law.integral_comp (f := fun t : ℝ ↦ t ^ m)
          (Continuous.aestronglyMeasurable (continuous_pow m))
    have hA1 : ∫ x, A x ∂ν = 0 := by
      simp only [A, integral_const_mul, show (∫ x, x a ∂ν) = ∫ x, (x a) ^ 1 ∂ν by simp, hA_pow 1]
      simp
    have hA2 : ∫ x, A x ^ 2 ∂ν = q a ^ 2 := by
      rw [show (fun x ↦ A x ^ 2) = fun x ↦ q a ^ 2 * (x a) ^ 2 by ext; simp [A]; ring,
        integral_const_mul, hA_pow 2]
      simp
    have hA3 : ∫ x, A x ^ 3 ∂ν = 0 := by
      rw [show (fun x ↦ A x ^ 3) = fun x ↦ q a ^ 3 * (x a) ^ 3 by ext; simp [A]; ring,
        integral_const_mul, hA_pow 3]
      simp [show ¬ Even 3 by decide]
    have hA4 : ∫ x, A x ^ 4 ∂ν = q a ^ 4 := by
      rw [show (fun x ↦ A x ^ 4) = fun x ↦ q a ^ 4 * (x a) ^ 4 by ext; simp [A]; ring,
        integral_const_mul, hA_pow 4]
      simp [show Even 4 by decide]
    have hA_c : Continuous A := continuous_const.mul (continuous_apply a)
    have hB_c : Continuous B :=
      continuous_finsetSum_real s fun i _ ↦ continuous_const.mul (continuous_apply i)
    have hAp (k : ℕ) : Integrable (fun x ↦ A x ^ k) ν :=
      integrable_of_continuous_rademacherPi (hA_c.pow k)
    have hBp (k : ℕ) : Integrable (fun x ↦ B x ^ k) ν :=
      integrable_of_continuous_rademacherPi (hB_c.pow k)
    have hint_add {f g : (ι → ℝ) → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
        Integrable (fun x ↦ f x + g x) ν := hf.add hg
    have hcross (k m : ℕ) : ∫ x, A x ^ k * B x ^ m ∂ν = (∫ x, A x ^ k ∂ν) * (∫ x, B x ^ m ∂ν) :=
      (hAB_ind.comp (measurable_id.pow_const k)
        (measurable_id.pow_const m)).integral_fun_mul_eq_mul_integral
        (hAp k).aestronglyMeasurable (hBp m).aestronglyMeasurable
    have ihB1 : ∫ x, B x ∂ν = 0 := ih1
    have ihB2 : ∫ x, B x ^ 2 ∂ν = ∑ i ∈ s, q i ^ 2 := ih2
    have ihB3 : ∫ x, B x ^ 3 ∂ν = 0 := ih3
    have ihB4 : ∫ x, B x ^ 4 ∂ν =
      (∑ i ∈ s, q i ^ 4) + 3 * ∑ i ∈ s, ∑ j ∈ s.erase i, q i ^ 2 * q j ^ 2 := ih4
    have hsum_pt (x : ι → ℝ) : ∑ i ∈ insert a s, q i * x i = A x + B x := sum_insert ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp_rw [hsum_pt]
      rw [integral_add (by simpa using hAp 1) (by simpa using hBp 1), hA1, ihB1, add_zero]
    · have hiAB : Integrable (fun x ↦ 2 * (A x ^ 1 * B x ^ 1)) ν :=
        integrable_of_continuous_rademacherPi
          (continuous_const.mul ((hA_c.pow 1).mul (hB_c.pow 1)))
      simp_rw [hsum_pt]
      rw [show (fun x ↦ (A x + B x) ^ 2) =
          fun x ↦ (A x ^ 2 + B x ^ 2) + 2 * (A x ^ 1 * B x ^ 1) by ext; ring,
        integral_add (hint_add (hAp 2) (hBp 2)) hiAB, integral_add (hAp 2) (hBp 2),
        integral_const_mul, hcross 1 1]
      simp only [pow_one, hA1, hA2, ihB2, zero_mul, mul_zero, add_zero, sum_insert ha]
    · have hi1 : Integrable (fun x ↦ 3 * (A x ^ 2 * B x ^ 1)) ν :=
        integrable_of_continuous_rademacherPi
          (continuous_const.mul ((hA_c.pow 2).mul (hB_c.pow 1)))
      have hi2 : Integrable (fun x ↦ 3 * (A x ^ 1 * B x ^ 2)) ν :=
        integrable_of_continuous_rademacherPi
          (continuous_const.mul ((hA_c.pow 1).mul (hB_c.pow 2)))
      simp_rw [hsum_pt]
      rw [show (fun x ↦ (A x + B x) ^ 3) = fun x ↦ (A x ^ 3 + B x ^ 3) +
          (3 * (A x ^ 2 * B x ^ 1) + 3 * (A x ^ 1 * B x ^ 2)) by ext; ring,
        integral_add (hint_add (hAp 3) (hBp 3)) (hint_add hi1 hi2), integral_add (hAp 3) (hBp 3),
        integral_add hi1 hi2, integral_const_mul, integral_const_mul, hcross 2 1, hcross 1 2]
      simp only [pow_one, hA1, hA3, ihB1, ihB3, mul_zero, zero_mul, add_zero]
    · have hi22 : Integrable (fun x ↦ 6 * (A x ^ 2 * B x ^ 2)) ν :=
        integrable_of_continuous_rademacherPi
          (continuous_const.mul ((hA_c.pow 2).mul (hB_c.pow 2)))
      have hi31 : Integrable (fun x ↦ 4 * (A x ^ 3 * B x ^ 1)) ν :=
        integrable_of_continuous_rademacherPi
          (continuous_const.mul ((hA_c.pow 3).mul (hB_c.pow 1)))
      have hi13 : Integrable (fun x ↦ 4 * (A x ^ 1 * B x ^ 3)) ν :=
        integrable_of_continuous_rademacherPi
          (continuous_const.mul ((hA_c.pow 1).mul (hB_c.pow 3)))
      simp_rw [hsum_pt]
      rw [show (fun x ↦ (A x + B x) ^ 4) = fun x ↦ ((A x ^ 4 + B x ^ 4) +
          6 * (A x ^ 2 * B x ^ 2)) + (4 * (A x ^ 3 * B x ^ 1) + 4 * (A x ^ 1 * B x ^ 3)) by
          ext; ring,
        integral_add (hint_add (hint_add (hAp 4) (hBp 4)) hi22) (hint_add hi31 hi13),
        integral_add (hint_add (hAp 4) (hBp 4)) hi22, integral_add (hAp 4) (hBp 4),
        integral_add hi31 hi13, integral_const_mul, integral_const_mul, integral_const_mul,
        hcross 2 2, hcross 3 1, hcross 1 3]
      simp only [pow_one, hA1, hA2, hA3, hA4, ihB2, ihB4, zero_mul, mul_zero, add_zero]
      rw [sum_insert ha, sum_insert ha, erase_insert ha]
      have hsplit : ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, q i ^ 2 * q j ^ 2 =
          (∑ i ∈ s, q i ^ 2 * q a ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, q i ^ 2 * q j ^ 2 := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun i hi ↦ ?_
        rw [erase_insert_of_ne (fun h ↦ ha (by subst h; exact hi)),
          sum_insert (fun hm ↦ ha (mem_of_mem_erase hm))]
      have hs1 : ∑ j ∈ s, q a ^ 2 * q j ^ 2 = q a ^ 2 * ∑ i ∈ s, q i ^ 2 := (mul_sum ..).symm
      have hs2 : ∑ i ∈ s, q i ^ 2 * q a ^ 2 = q a ^ 2 * ∑ i ∈ s, q i ^ 2 := by
        rw [← sum_mul, mul_comm]
      rw [hsplit, hs1, hs2]; ring

private theorem rademacherPi_fourth_moment_le {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    ∫ x, (dotProduct q x) ^ 4 ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) ≤
      3 * (∑ i : ι, q i ^ 2) ^ 2 := by
  classical
  simp only [dotProduct]; rw [(rademacherPi_sum_moments q univ).2.2.2]
  have hexp : (∑ i : ι, q i ^ 2) ^ 2 =
      (∑ i : ι, q i ^ 4) + ∑ i : ι, ∑ j ∈ univ.erase i, q i ^ 2 * q j ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_sum_erase univ (fun j ↦ q i ^ 2 * q j ^ 2) (mem_univ i)]; ring
  rw [hexp]; linarith [sum_nonneg (s := univ) fun i _ ↦ (by positivity : 0 ≤ q i ^ 4)]

/-- Integrability of `(q ⬝ᵥ u)^4` when `u` has law `rademacherVecMeasure p`. -/
theorem integrable_rademacher_fourth_moment_dotProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ)
    (q : Fin p → ℝ) : Integrable (fun ω ↦ (dotProduct q (u ω)) ^ 4) μ := by
  rw [rademacherVecMeasure_def] at hu
  exact hu.integrable_comp (integrable_of_continuous_rademacherPi
    ((continuous_dotProduct_const q).pow 4))

/-- Fourth-moment bound for linear forms of uniform Rademacher random vectors:
`𝔼[(qᵀ u)^4] ≤ 3 ‖q‖_2^4`. -/
theorem rademacher_fourth_moment_dotProduct_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ)
    (q : Fin p → ℝ) : ∫ ω, (dotProduct q (u ω)) ^ 4 ∂μ ≤ 3 * ‖WithLp.toLp 2 q‖ ^ 4 := by
  rw [rademacherVecMeasure_def] at hu
  have hcomp : ∫ ω, (dotProduct q (u ω)) ^ 4 ∂μ = ∫ x : Fin p → ℝ, (dotProduct q x) ^ 4
      ∂(Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure) :=
    hu.integral_comp (f := fun x : Fin p → ℝ ↦ (dotProduct q x) ^ 4)
      ((continuous_dotProduct_const q).pow 4).aestronglyMeasurable
  rw [hcomp]; refine (rademacherPi_fourth_moment_le q).trans_eq ?_
  have h2 : ‖WithLp.toLp 2 q‖ ^ 2 = ∑ i : Fin p, q i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  calc 3 * (∑ i : Fin p, q i ^ 2) ^ 2 = 3 * (‖WithLp.toLp 2 q‖ ^ 2) ^ 2 := by rw [h2]
    _ = 3 * ‖WithLp.toLp 2 q‖ ^ 4 := by ring

/-- Integrability of `(q₁ ⬝ᵥ u)^2 (q₂ ⬝ᵥ u)^2` when `u` has law `rademacherVecMeasure p`. -/
theorem integrable_rademacher_second_moment_mul_dotProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ)
    (q₁ q₂ : Fin p → ℝ) :
    Integrable (fun ω ↦ (dotProduct q₁ (u ω)) ^ 2 * (dotProduct q₂ (u ω)) ^ 2) μ := by
  rw [rademacherVecMeasure_def] at hu
  exact hu.integrable_comp (integrable_of_continuous_rademacherPi
    (((continuous_dotProduct_const q₁).pow 2).mul ((continuous_dotProduct_const q₂).pow 2)))

/-- Mixed second-moment bound for linear forms of uniform Rademacher random vectors:
`𝔼[(q₁ᵀ u)^2 (q₂ᵀ u)^2] ≤ 3 ‖q₁‖_2^2 ‖q₂‖_2^2`. -/
theorem rademacher_second_moment_mul_dotProduct_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {u : Ω → Fin p → ℝ} (hu : HasLaw u (rademacherVecMeasure p) μ)
    (q₁ q₂ : Fin p → ℝ) :
    ∫ ω, (dotProduct q₁ (u ω)) ^ 2 * (dotProduct q₂ (u ω)) ^ 2 ∂μ ≤
      3 * ‖WithLp.toLp 2 q₁‖ ^ 2 * ‖WithLp.toLp 2 q₂‖ ^ 2 := by
  by_cases hq₁ : ‖WithLp.toLp 2 q₁‖ = 0
  · have h0 : q₁ = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hq₁); subst h0; simp
  by_cases hq₂ : ‖WithLp.toLp 2 q₂‖ = 0
  · have h0 : q₂ = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hq₂); subst h0; simp
  set c₁ := ‖WithLp.toLp 2 q₁‖
  set c₂ := ‖WithLp.toLp 2 q₂‖
  have hc₁ : 0 < c₁ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq₁)
  have hc₂ : 0 < c₂ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq₂)
  have hint₁ := (integrable_rademacher_fourth_moment_dotProduct hu q₁).div_const (c₁ ^ 4)
  have hint₂ := (integrable_rademacher_fourth_moment_dotProduct hu q₂).div_const (c₂ ^ 4)
  have hint_sum : Integrable (fun ω ↦
      (dotProduct q₁ (u ω)) ^ 4 / c₁ ^ 4 + (dotProduct q₂ (u ω)) ^ 4 / c₂ ^ 4) μ :=
    hint₁.add hint₂
  have hpt : ∀ ω : Ω, ((dotProduct q₁ (u ω)) ^ 2 * (dotProduct q₂ (u ω)) ^ 2) /
      (c₁ ^ 2 * c₂ ^ 2) ≤ ((dotProduct q₁ (u ω)) ^ 4 / c₁ ^ 4 +
        (dotProduct q₂ (u ω)) ^ 4 / c₂ ^ 4) / 2 := fun ω ↦ by
    set a := (dotProduct q₁ (u ω)) ^ 2 / c₁ ^ 2
    set b := (dotProduct q₂ (u ω)) ^ 2 / c₂ ^ 2
    have hab : a * b = ((dotProduct q₁ (u ω)) ^ 2 * (dotProduct q₂ (u ω)) ^ 2) /
        (c₁ ^ 2 * c₂ ^ 2) := by simp only [a, b]; ring
    have ha2 : a ^ 2 = (dotProduct q₁ (u ω)) ^ 4 / c₁ ^ 4 := by simp only [a]; ring
    have hb2 : b ^ 2 = (dotProduct q₂ (u ω)) ^ 4 / c₂ ^ 4 := by simp only [b]; ring
    linarith [sq_nonneg (a - b)]
  have hint_le := integral_mono
    ((integrable_rademacher_second_moment_mul_dotProduct hu q₁ q₂).div_const (c₁ ^ 2 * c₂ ^ 2))
    (hint_sum.div_const 2) hpt
  have hrhs_eq : ∫ ω, ((dotProduct q₁ (u ω)) ^ 4 / c₁ ^ 4 +
      (dotProduct q₂ (u ω)) ^ 4 / c₂ ^ 4) / 2 ∂μ =
      ((∫ ω, (dotProduct q₁ (u ω)) ^ 4 ∂μ) / c₁ ^ 4 +
        (∫ ω, (dotProduct q₂ (u ω)) ^ 4 ∂μ) / c₂ ^ 4) / 2 := by
    rw [integral_div]; congr 1
    exact (integral_add hint₁ hint₂).trans (by rw [integral_div, integral_div])
  rw [integral_div, hrhs_eq] at hint_le
  have hb₁ := (div_le_iff₀ (by positivity : 0 < c₁ ^ 4)).mpr
    (rademacher_fourth_moment_dotProduct_le hu q₁)
  have hb₂ := (div_le_iff₀ (by positivity : 0 < c₂ ^ 4)).mpr
    (rademacher_fourth_moment_dotProduct_le hu q₂)
  have hdiv_le : (∫ ω, (dotProduct q₁ (u ω)) ^ 2 * (dotProduct q₂ (u ω)) ^ 2 ∂μ) /
      (c₁ ^ 2 * c₂ ^ 2) ≤ 3 := by linarith
  rw [div_le_iff₀ (by positivity)] at hdiv_le; linarith

/-! ### 2. Isotropic Kronecker Covariates and Fourth-Moment Bound `m_4 = 9` -/

private theorem integrable_pi_entry {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {f : Ω → ι → ℝ} (h : ∀ i : ι, Integrable (fun ω ↦ f ω i) μ) :
    Integrable f μ ∧ ∀ i : ι, (∫ ω, f ω ∂μ) i = ∫ ω, f ω i ∂μ := by
  classical
  have hf_eq : f = fun ω ↦ ∑ i : ι, (f ω i) • Pi.single i (1 : ℝ) := by
    ext ω i₀; simp [Pi.single_apply]
  have hint : Integrable f μ := by
    rw [hf_eq]; exact MeasureTheory.integrable_finsetSum univ fun i _ ↦ (h i).smul_const _
  refine ⟨hint, fun i₀ ↦ ?_⟩
  conv_lhs => rw [hf_eq]
  rw [MeasureTheory.integral_finsetSum univ fun i _ ↦ (h i).smul_const _,
    Finset.sum_apply, sum_eq_single i₀]
  · rw [integral_smul_const]; simp
  · intro i _ hi; rw [integral_smul_const]; simp [hi.symm]
  · intro hi; exact False.elim (hi (mem_univ i₀))

private theorem integrable_sqMatrix_entry {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {μ : Measure Ω} {M : Ω → Matrix d d ℝ}
    (h : ∀ i j : d, Integrable (fun ω ↦ M ω i j) μ) :
    Integrable M μ ∧ ∀ i j : d, (∫ ω, M ω ∂μ) i j = ∫ ω, M ω i j ∂μ := by
  have hM_eq : M = fun ω ↦ ∑ ij : d × d, (M ω ij.1 ij.2) • Matrix.single ij.1 ij.2 (1 : ℝ) := by
    ext ω i₀ j₀
    rw [Matrix.sum_apply, sum_eq_single (i₀, j₀)]
    · simp [Matrix.single]
    · rintro ⟨i, j⟩ _ hij
      have hne : ¬ (i = i₀ ∧ j = j₀) := fun ⟨hi, hj⟩ ↦ hij (Prod.ext hi hj)
      simp [Matrix.single, hne]
    · intro hmem; exact False.elim (hmem (mem_univ (i₀, j₀)))
  have hint : Integrable M μ := by
    rw [hM_eq]; exact MeasureTheory.integrable_finsetSum univ fun ij _ ↦ (h ij.1 ij.2).smul_const _
  refine ⟨hint, fun i₀ j₀ ↦ ?_⟩
  conv_lhs => rw [hM_eq]
  rw [MeasureTheory.integral_finsetSum univ fun ij _ ↦ (h ij.1 ij.2).smul_const _]
  simp only [Matrix.sum_apply]; rw [sum_eq_single (i₀, j₀)]
  · rw [integral_smul_const]; simp
  · rintro ⟨i, j⟩ _ hij; rw [integral_smul_const]
    have h0 : Matrix.single i j (1 : ℝ) i₀ j₀ = 0 := by
      simp only [Matrix.single, Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ False.elim (hij (Prod.ext hi hj))
    simp [h0]
  · intro hij; exact False.elim (hij (mem_univ (i₀, j₀)))

/-- For mutually independent centered isotropic actions `u_0, ..., u_H` and `L ≤ t ≤ H`, the
Kronecker covariate `ũ_t = ū_{t-1} ⊗ u_t` has integrable zero-mean coordinates, integrable outer
product, and identity second-moment matrix `𝔼[ũ_t ũ_tᵀ] = I`. -/
theorem covariateVec_centered_isotropic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L H t : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_iso : ∀ s ≤ H, IsCenteredIsotropic (u s) μ) (htL : L ≤ t) (htH : t ≤ H) :
    (Integrable (fun ω ↦ covariateVec L (fun s ↦ u s ω) t) μ ∧
      ∫ ω, covariateVec L (fun s ↦ u s ω) t ∂μ = 0) ∧
    (Integrable (fun ω ↦ Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t)) μ ∧
      ∫ ω, Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t) ∂μ = 1) := by
  have hu_unpack := fun s hs ↦ (isCenteredIsotropic_def (u s) μ).mp (hu_iso s hs)
  have hu_aem : ∀ s : Fin (H + 1), AEMeasurable (u s.1) μ := fun s ↦
    aemeasurable_pi_iff.2 fun i ↦ ((hu_unpack s.1 (Nat.le_of_lt_succ s.2)).1 i).1.aemeasurable
  have hmean_entry : ∀ idx : (Fin L × Fin p) × Fin p,
      Integrable (fun ω ↦ covariateVec L (fun s ↦ u s ω) t idx) μ ∧
      ∫ ω, covariateVec L (fun s ↦ u s ω) t idx ∂μ = 0 := by
    rintro ⟨⟨k, b⟩, a⟩
    have hs_lt : t - 1 - k.1 < t := by omega
    have hs_le : t - 1 - k.1 ≤ H := by omega
    have hne : (⟨t - 1 - k.1, Nat.lt_succ_of_le hs_le⟩ : Fin (H + 1)) ≠
        ⟨t, Nat.lt_succ_of_le htH⟩ := fun h ↦ hs_lt.ne (congrArg Fin.val h)
    have hind : IndepFun (fun ω ↦ u (t - 1 - k.1) ω b) (fun ω ↦ u t ω a) μ :=
      (hu_indep.indepFun hne).comp (measurable_pi_apply b) (measurable_pi_apply a)
    have hi₁ := (hu_unpack (t - 1 - k.1) hs_le).1 b
    have hi₂ := (hu_unpack t htH).1 a
    simp only [covariateVec_apply]
    exact ⟨hind.integrable_mul hi₁.1 hi₂.1, by
      rw [hind.integral_fun_mul_eq_mul_integral hi₁.1.aestronglyMeasurable
        hi₂.1.aestronglyMeasurable, hi₁.2, zero_mul]⟩
  obtain ⟨hcov_int, hcov_eval⟩ := integrable_pi_entry fun idx ↦ (hmean_entry idx).1
  have hcov_zero : ∫ ω, covariateVec L (fun s ↦ u s ω) t ∂μ = 0 := by
    ext idx; rw [hcov_eval idx, (hmean_entry idx).2, Pi.zero_apply]
  have houter_entry : ∀ idx₁ idx₂ : (Fin L × Fin p) × Fin p,
      Integrable (fun ω ↦ Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t) idx₁ idx₂) μ ∧
      ∫ ω, Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t) idx₁ idx₂ ∂μ = if idx₁ = idx₂ then 1 else 0 := by
    rintro ⟨⟨k₁, b₁⟩, a₁⟩ ⟨⟨k₂, b₂⟩, a₂⟩
    have hs₁_lt : t - 1 - k₁.1 < t := by omega
    have hs₂_lt : t - 1 - k₂.1 < t := by omega
    have hs₁_le : t - 1 - k₁.1 ≤ H := by omega
    have hs₂_le : t - 1 - k₂.1 ≤ H := by omega
    let i₁ : Fin (H + 1) := ⟨t - 1 - k₁.1, Nat.lt_succ_of_le hs₁_le⟩
    let i₂ : Fin (H + 1) := ⟨t - 1 - k₂.1, Nat.lt_succ_of_le hs₂_le⟩
    let it : Fin (H + 1) := ⟨t, Nat.lt_succ_of_le htH⟩
    let S : Finset (Fin (H + 1)) := {i₁, i₂}
    let T : Finset (Fin (H + 1)) := {it}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]; intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact hs₁_lt.ne (congrArg Fin.val h.symm)
      · exact hs₂_lt.ne (congrArg Fin.val (Finset.mem_singleton.mp h).symm)
    let φS : (S → Fin p → ℝ) → ℝ := fun w ↦ w ⟨i₁, by simp [S]⟩ b₁ * w ⟨i₂, by simp [S]⟩ b₂
    let φT : (T → Fin p → ℝ) → ℝ := fun w ↦
      w ⟨it, mem_singleton_self it⟩ a₁ * w ⟨it, mem_singleton_self it⟩ a₂
    have hind_FG : IndepFun (fun ω ↦ u (t - 1 - k₁.1) ω b₁ * u (t - 1 - k₂.1) ω b₂)
        (fun ω ↦ u t ω a₁ * u t ω a₂) μ := by
      simpa only [φS, φT, Function.comp_def] using
        (hu_indep.indepFun_finset₀ S T hST hu_aem).comp
          (by fun_prop : Measurable φS) (by fun_prop : Measurable φT)
    have hG := (hu_unpack t htH).2 a₁ a₂
    have hF : Integrable (fun ω ↦ u (t - 1 - k₁.1) ω b₁ * u (t - 1 - k₂.1) ω b₂) μ ∧
        ∫ ω, u (t - 1 - k₁.1) ω b₁ * u (t - 1 - k₂.1) ω b₂ ∂μ =
          if k₁ = k₂ ∧ b₁ = b₂ then 1 else 0 := by
      by_cases hk : k₁ = k₂
      · subst hk; have h := (hu_unpack (t - 1 - k₁.1) hs₁_le).2 b₁ b₂
        exact ⟨h.1, by simp [h.2]⟩
      · have hi_ne : i₁ ≠ i₂ := fun h ↦ hk <| Fin.ext <| by
          have hv : t - 1 - k₁.1 = t - 1 - k₂.1 := congrArg Fin.val h
          have hk₁ := k₁.2; have hk₂ := k₂.2
          omega
        have hind₁₂ : IndepFun (fun ω ↦ u (t - 1 - k₁.1) ω b₁)
            (fun ω ↦ u (t - 1 - k₂.1) ω b₂) μ :=
          (hu_indep.indepFun hi_ne).comp (measurable_pi_apply b₁) (measurable_pi_apply b₂)
        have h₁ := (hu_unpack (t - 1 - k₁.1) hs₁_le).1 b₁
        have h₂ := (hu_unpack (t - 1 - k₂.1) hs₂_le).1 b₂
        refine ⟨hind₁₂.integrable_mul h₁.1 h₂.1, ?_⟩
        rw [hind₁₂.integral_fun_mul_eq_mul_integral h₁.1.aestronglyMeasurable
          h₂.1.aestronglyMeasurable, h₁.2, zero_mul]
        simp [hk]
    have hrew : (fun ω ↦ Matrix.vecMulVec (covariateVec L (fun s ↦ u s ω) t)
        (covariateVec L (fun s ↦ u s ω) t) ((k₁, b₁), a₁) ((k₂, b₂), a₂)) =
        fun ω ↦ (u (t - 1 - k₁.1) ω b₁ * u (t - 1 - k₂.1) ω b₂) * (u t ω a₁ * u t ω a₂) := by
      ext ω; simp only [Matrix.vecMulVec_apply, covariateVec_apply]; ring
    rw [hrew]; refine ⟨hind_FG.integrable_mul hF.1 hG.1, ?_⟩
    rw [hind_FG.integral_fun_mul_eq_mul_integral hF.1.aestronglyMeasurable
      hG.1.aestronglyMeasurable, hF.2, hG.2]
    by_cases hk : k₁ = k₂ <;> by_cases hb : b₁ = b₂ <;> by_cases ha : a₁ = a₂ <;>
      simp [Prod.ext_iff, hk, hb, ha]
  obtain ⟨hM_int, hM_eval⟩ := integrable_sqMatrix_entry fun i j ↦ (houter_entry i j).1
  exact ⟨⟨hcov_int, hcov_zero⟩, ⟨hM_int, Matrix.ext fun i j ↦ by
    rw [hM_eval i j, (houter_entry i j).2, Matrix.one_apply]⟩⟩

private theorem hasLaw_flat_rademacher {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p H : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_law : ∀ s ≤ H, HasLaw (u s) (rademacherVecMeasure p) μ) :
    HasLaw (fun ω (sb : Fin (H + 1) × Fin p) ↦ u sb.1.1 ω sb.2)
      (Measure.pi fun _ : Fin (H + 1) × Fin p ↦ TauCeti.Probability.rademacherMeasure) μ := by
  have : IsProbabilityMeasure μ := (hu_law 0 (Nat.zero_le H)).isProbabilityMeasure
  set μ₀ := Measure.pi fun _ : Fin (H + 1) × Fin p ↦ TauCeti.Probability.rademacherMeasure
  have hblocks : HasLaw (fun ω (s : Fin (H + 1)) ↦ u s.1 ω)
      (Measure.pi fun _ : Fin (H + 1) ↦ rademacherVecMeasure p) μ :=
    hu_indep.hasLaw_pi fun s ↦ hu_law s.1 (Nat.le_of_lt_succ s.2)
  let curryMap : (Fin (H + 1) × Fin p → ℝ) → (Fin (H + 1) → Fin p → ℝ) := fun z s b ↦ z (s, b)
  let uncurryMap : (Fin (H + 1) → Fin p → ℝ) → (Fin (H + 1) × Fin p → ℝ) := fun w sb ↦ w sb.1 sb.2
  have hcurry_meas : Measurable curryMap :=
    measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun b ↦ measurable_pi_apply (s, b)
  have huncurry_meas : Measurable uncurryMap :=
    measurable_pi_iff.2 fun sb ↦ (measurable_pi_apply sb.2).comp (measurable_pi_apply sb.1)
  have hind_base : iIndepFun (fun (sb : Fin (H + 1) × Fin p) (z : Fin (H + 1) × Fin p → ℝ) ↦ z sb)
      μ₀ := ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  let embS : Fin (H + 1) → Fin p ↪ Fin (H + 1) × Fin p :=
    fun s ↦ ⟨fun b ↦ (s, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let S : Fin (H + 1) → Finset (Fin (H + 1) × Fin p) := fun s ↦ univ.map (embS s)
  have hdisj : Pairwise (Disjoint on S) := by
    intro s₁ s₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨b₂, _, hb₂⟩ := Finset.mem_map.mp hx₂
    exact hne (Prod.mk.inj hb₂).1.symm
  let ψ : ∀ s : Fin (H + 1), (S s → ℝ) → Fin p → ℝ :=
    fun s w b ↦ w ⟨(s, b), Finset.mem_map.mpr ⟨b, mem_univ b, rfl⟩⟩
  have hind_curry : iIndepFun (fun s z ↦ curryMap z s) μ₀ := by
    simpa only [ψ, curryMap, Function.comp_def] using
      (hind_base.finsets_comp (fun _ ↦ (measurable_pi_apply _).aemeasurable) S hdisj).comp ψ
        fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  have hlaw_curry : HasLaw curryMap
      (Measure.pi fun _ : Fin (H + 1) ↦ rademacherVecMeasure p) μ₀ := by
    refine hind_curry.hasLaw_pi fun s ↦ ?_
    rw [rademacherVecMeasure_def]
    exact (hind_base.precomp fun b₁ b₂ h ↦ by simpa using h).hasLaw_pi fun b ↦
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin (H + 1) × Fin p ↦ TauCeti.Probability.rademacherMeasure) (s, b)).hasLaw
  have hmp_uncurry : MeasurePreserving uncurryMap
      (Measure.pi fun _ : Fin (H + 1) ↦ rademacherVecMeasure p) μ₀ :=
    ⟨huncurry_meas, by
      rw [← hlaw_curry.map_eq, Measure.map_map huncurry_meas hcurry_meas]
      have hid : uncurryMap ∘ curryMap = id := by ext z sb; rfl
      rw [hid, Measure.map_id]⟩
  exact hmp_uncurry.fun_comp_hasLaw hblocks

/-- Integrability of `(vᵀ ũ_t)^4` under uniform Rademacher actions. -/
theorem integrable_covariateVec_fourth_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L H t : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_law : ∀ s ≤ H, HasLaw (u s) (rademacherVecMeasure p) μ)
    (htL : L ≤ t) (htH : t ≤ H) (v : (Fin L × Fin p) × Fin p → ℝ) :
    Integrable (fun ω ↦ (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4) μ := by
  have hflat := hasLaw_flat_rademacher hu_indep hu_law
  let F : (Fin (H + 1) × Fin p → ℝ) → ℝ := fun z ↦
    (∑ kba : (Fin L × Fin p) × Fin p, v kba * (z (⟨t - 1 - kba.1.1.1, by omega⟩, kba.1.2) *
      z (⟨t, Nat.lt_succ_of_le htH⟩, kba.2))) ^ 4
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact Continuous.pow (continuous_finsetSum_real univ fun kba _ ↦
      continuous_const.mul
        ((continuous_apply ((⟨t - 1 - kba.1.1.1, by omega⟩ : Fin (H + 1)), kba.1.2)).mul
          (continuous_apply ((⟨t, Nat.lt_succ_of_le htH⟩ : Fin (H + 1)), kba.2)))) 4
  have hint := hflat.integrable_comp (integrable_of_continuous_rademacherPi hF_cont)
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [F, Function.comp_def, dotProduct]
  congr 1
  exact sum_congr rfl fun kba _ ↦ by
    rw [covariateVec_apply L (fun s ↦ u s ω) t kba.1.1 kba.1.2 kba.2]

/-- Uniform fourth-moment bound `m_4 = 9` for Rademacher Kronecker covariates: for every
`v ∈ ℝ^{p^2 L}`, `𝔼[(vᵀ ũ_t)^4] ≤ 9 ‖v‖_2^4`. -/
theorem covariateVec_fourth_moment_le_nine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p L H t : ℕ} {u : ℕ → Ω → Fin p → ℝ}
    (hu_indep : iIndepFun (fun s : Fin (H + 1) ↦ u s.1) μ)
    (hu_law : ∀ s ≤ H, HasLaw (u s) (rademacherVecMeasure p) μ)
    (htL : L ≤ t) (htH : t ≤ H) (v : (Fin L × Fin p) × Fin p → ℝ) :
    ∫ ω, (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4 ∂μ ≤
      9 * ‖WithLp.toLp 2 v‖ ^ 4 := by
  have : IsProbabilityMeasure μ := (hu_law 0 (Nat.zero_le H)).isProbabilityMeasure
  set μ₀ := Measure.pi fun _ : Fin (H + 1) × Fin p ↦ TauCeti.Probability.rademacherMeasure
  set νp := rademacherVecMeasure p
  set νLp := Measure.pi fun _ : Fin L × Fin p ↦ TauCeti.Probability.rademacherMeasure
  let emb₁ : Fin p ↪ Fin (H + 1) × Fin p :=
    ⟨fun a ↦ (⟨t, Nat.lt_succ_of_le htH⟩, a), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let emb₂ : Fin L × Fin p ↪ Fin (H + 1) × Fin p :=
    ⟨fun kb ↦ (⟨t - 1 - kb.1.1, by omega⟩, kb.2), fun kb₁ kb₂ h ↦ by
      rcases Prod.mk.inj h with ⟨h₁, h₂⟩
      have hv : t - 1 - kb₁.1.1 = t - 1 - kb₂.1.1 := congrArg Fin.val h₁
      have hk₁ := kb₁.1.2; have hk₂ := kb₂.1.2
      exact Prod.ext (Fin.ext (by omega)) h₂⟩
  have hemb₁ (a : Fin p) : emb₁ a = (⟨t, Nat.lt_succ_of_le htH⟩, a) := rfl
  have hemb₂ (kb : Fin L × Fin p) : emb₂ kb = (⟨t - 1 - kb.1.1, by omega⟩, kb.2) := rfl
  have hind₀ : iIndepFun (fun sb (z : Fin (H + 1) × Fin p → ℝ) ↦ z sb) μ₀ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hl₁ : HasLaw (fun z a ↦ z (emb₁ a)) νp μ₀ := by
    rw [show νp = Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure from
      rademacherVecMeasure_def p]
    exact (hind₀.precomp emb₁.injective).hasLaw_pi fun a ↦
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin (H + 1) × Fin p ↦ TauCeti.Probability.rademacherMeasure) (emb₁ a)).hasLaw
  have hl₂ : HasLaw (fun z kb ↦ z (emb₂ kb)) νLp μ₀ :=
    (hind₀.precomp emb₂.injective).hasLaw_pi fun kb ↦
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin (H + 1) × Fin p ↦ TauCeti.Probability.rademacherMeasure) (emb₂ kb)).hasLaw
  have hdisj : Disjoint (univ.map emb₁) (univ.map emb₂) := by
    rw [Finset.disjoint_left]; intro sb h₁ h₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨kb, _, hkb⟩ := Finset.mem_map.mp h₂
    rw [hemb₁, hemb₂] at hkb
    have hv : t - 1 - kb.1.1 = t := congrArg (fun x : Fin (H + 1) × Fin p ↦ x.1.1) hkb
    have hk := kb.1.2; omega
  let φ₁ : (univ.map emb₁ → ℝ) → Fin p → ℝ :=
    fun w a ↦ w ⟨emb₁ a, Finset.mem_map.mpr ⟨a, mem_univ a, rfl⟩⟩
  let φ₂ : (univ.map emb₂ → ℝ) → Fin L × Fin p → ℝ :=
    fun w kb ↦ w ⟨emb₂ kb, Finset.mem_map.mpr ⟨kb, mem_univ kb, rfl⟩⟩
  have hind_pair : IndepFun (fun z a ↦ z (emb₁ a)) (fun z kb ↦ z (emb₂ kb)) μ₀ := by
    simpa only [φ₁, φ₂, Function.comp_def] using
      (hind₀.indepFun_finset (univ.map emb₁) (univ.map emb₂) hdisj fun _ ↦
        measurable_pi_apply _).comp (by fun_prop : Measurable φ₁) (by fun_prop : Measurable φ₂)
  have hlaw_proj := (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hl₁ hl₂).mp hind_pair
  have hpair := hlaw_proj.fun_comp (hasLaw_flat_rademacher hu_indep hu_law)
  let colVec : Fin L × Fin p → Fin p → ℝ := fun kb a ↦ v (kb, a)
  let F : (Fin p → ℝ) × (Fin L × Fin p → ℝ) → ℝ := fun xy ↦
    (∑ kb : Fin L × Fin p, (dotProduct (colVec kb) xy.1) * xy.2 kb) ^ 4
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact Continuous.pow (continuous_finsetSum_real univ fun kb _ ↦
      ((continuous_dotProduct_const (colVec kb)).comp continuous_fst).mul
        ((continuous_apply kb).comp continuous_snd)) 4
  have hproj_cont : Continuous (fun z : Fin (H + 1) × Fin p → ℝ ↦
      (fun a ↦ z (emb₁ a), fun kb ↦ z (emb₂ kb))) :=
    Continuous.prodMk (continuous_pi fun _ ↦ continuous_apply _)
      (continuous_pi fun _ ↦ continuous_apply _)
  have hF_int : Integrable F (νp.prod νLp) := by
    rw [← hlaw_proj.map_eq]
    exact (integrable_map_measure hF_cont.aestronglyMeasurable
      hproj_cont.measurable.aemeasurable).mpr
      (integrable_of_continuous_rademacherPi (hF_cont.comp hproj_cont))
  have hlhs : ∫ ω, (dotProduct v (covariateVec L (fun s ↦ u s ω) t)) ^ 4 ∂μ =
      ∫ xy, F xy ∂(νp.prod νLp) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
      (hpair.integral_comp hF_cont.aestronglyMeasurable)
    simp only [F, colVec, hemb₁, hemb₂, dotProduct, covariateVec_apply, Function.comp_def,
      Fintype.sum_prod_type]
    congr 1; refine sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [sum_mul]; exact sum_congr rfl fun a _ ↦ by ring
  rw [hlhs, MeasureTheory.integral_prod F hF_int]
  have hinner : ∀ x : Fin p → ℝ, ∫ y, F (x, y) ∂νLp ≤
      3 * ∑ kb₁ : Fin L × Fin p, ∑ kb₂ : Fin L × Fin p,
        (dotProduct (colVec kb₁) x) ^ 2 * (dotProduct (colVec kb₂) x) ^ 2 := fun x ↦ by
    let qx : Fin L × Fin p → ℝ := fun kb ↦ dotProduct (colVec kb) x
    change ∫ y, (dotProduct qx y) ^ 4 ∂νLp ≤ _
    exact (rademacherPi_fourth_moment_le qx).trans_eq (by simp [qx, sq, sum_mul_sum])
  have hid_νp : HasLaw (fun x : Fin p → ℝ ↦ x) νp νp := HasLaw.id
  have hrhs_int := (MeasureTheory.integrable_finsetSum univ fun kb₁ _ ↦
    MeasureTheory.integrable_finsetSum univ fun kb₂ _ ↦
      integrable_rademacher_second_moment_mul_dotProduct hid_νp
        (colVec kb₁) (colVec kb₂)).const_mul 3
  have hstep := integral_mono hF_int.integral_prod_left hrhs_int hinner
  rw [integral_const_mul, MeasureTheory.integral_finsetSum univ fun kb₁ _ ↦
    MeasureTheory.integrable_finsetSum univ fun kb₂ _ ↦
      integrable_rademacher_second_moment_mul_dotProduct hid_νp (colVec kb₁) (colVec kb₂)] at hstep
  have hsum_le : ∑ kb₁ : Fin L × Fin p, ∫ x, ∑ kb₂ : Fin L × Fin p,
      (dotProduct (colVec kb₁) x) ^ 2 * (dotProduct (colVec kb₂) x) ^ 2 ∂νp ≤
      ∑ kb₁ : Fin L × Fin p, ∑ kb₂ : Fin L × Fin p,
        3 * ‖WithLp.toLp 2 (colVec kb₁)‖ ^ 2 * ‖WithLp.toLp 2 (colVec kb₂)‖ ^ 2 := by
    refine sum_le_sum fun kb₁ _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum univ fun kb₂ _ ↦
      integrable_rademacher_second_moment_mul_dotProduct hid_νp (colVec kb₁) (colVec kb₂)]
    exact sum_le_sum fun kb₂ _ ↦
      rademacher_second_moment_mul_dotProduct_le hid_νp (colVec kb₁) (colVec kb₂)
  refine hstep.trans ((mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq ?_)
  have hnorm_v : ‖WithLp.toLp 2 v‖ ^ 4 =
      (∑ kb : Fin L × Fin p, ‖WithLp.toLp 2 (colVec kb)‖ ^ 2) ^ 2 := by
    have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ kb : Fin L × Fin p, ‖WithLp.toLp 2 (colVec kb)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      exact sum_congr rfl fun kb _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
    calc ‖WithLp.toLp 2 v‖ ^ 4 = (‖WithLp.toLp 2 v‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [h2]
  rw [hnorm_v, sq, sum_mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun kb₁ _ ↦ ?_
  rw [mul_sum, mul_sum]; exact sum_congr rfl fun kb₂ _ ↦ by ring

end Papers.arxiv_2510_16208
