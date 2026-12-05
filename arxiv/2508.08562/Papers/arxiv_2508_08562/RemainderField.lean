module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.GradientSmallBall
public import Papers.arxiv_2508_08562.HarmonicProjection

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# First-Order Tangent Remainder Field and Sharp $L^2(\mathbb{P})$ Increment Bound

Defines the first-order tangent-plane Taylor remainder field `remField` around $x \in \mathbb{S}^2$
at scale $r_m = e^{-m} L_m^{-1}$:
$R_m(y) = (T(y) - T(x)) - \langle y, v_0 \rangle \partial_{v_0} T_{\le L_m}(x) -
\langle y, v_1 \rangle \partial_{v_1} T_{\le L_m}(x)$,
establishes measurability, sample-path continuity, square-integrability, zero expectation, and
joint Gaussianity, and proves the sharp two-regime $L^2(\mathbb{P})$ increment bound
`remField_l2_increment_le`.

## Main declarations

* `Papers.arxiv_2508_08562.remField`, `Papers.arxiv_2508_08562.remField_def`:
  first-order tangent remainder field $R_m(y)$.
* `Papers.arxiv_2508_08562.remField_x_eq_zero`,
  `Papers.arxiv_2508_08562.measurable_remField`,
  `Papers.arxiv_2508_08562.continuous_remField`,
  `Papers.arxiv_2508_08562.memLp_two_remField`,
  `Papers.arxiv_2508_08562.integral_remField_eq_zero`,
  `Papers.arxiv_2508_08562.isGaussianProcess_remField`:
  regularity and Gaussian process properties of `remField`.
* `Papers.arxiv_2508_08562.remField_l2_increment_le`:
  two-regime $L^2(\mathbb{P})$ increment bound controlling $d_{R_m}(y, z)$ simultaneously by
  $K_0 d_T(y, z)$ and $D_m = \sqrt{28 c} \, L_m^{-1}$.

## Source correspondence

* Supports the critical-regime Chung LIL vanishing theorem (`ae_liminf_phi_mul_ballSup_eq_zero`
  in `WeakChungLIL.lean`) refuting `Final_Paper.tex:267-276` and
  `Final_Paper.tex:415-419` (`\label{prop.weak.Chung}`, part (ii)).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-- First-order tangent-plane Taylor remainder field
$R_m(y, \omega) = (T(y, \omega) - T(x, \omega)) -
\langle y, v_0 \rangle \partial_{v_0} T_{\le L_m}(x)(\omega) -
\langle y, v_1 \rangle \partial_{v_1} T_{\le L_m}(x)(\omega)$. -/
@[expose] def remField {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x v₀ v₁ : Sphere2) (m : ℕ)
    (y : Sphere2) (ω : Ω) : ℝ :=
  (T y ω - T x ω) -
    (@inner ℝ _ _ y.1 v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω +
      @inner ℝ _ _ y.1 v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω)

/-- Definitional unfolding of `remField`. -/
theorem remField_def {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x v₀ v₁ : Sphere2) (m : ℕ)
    (y : Sphere2) (ω : Ω) :
    remField T x v₀ v₁ m y ω = (T y ω - T x ω) -
      (@inner ℝ _ _ y.1 v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω +
        @inner ℝ _ _ y.1 v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω) := rfl

/-- Vanishing of `remField` at the basepoint $x$ when $v_0, v_1 \perp x$. -/
theorem remField_x_eq_zero {Ω : Type*} (T : Sphere2 → Ω → ℝ) {x v₀ v₁ : Sphere2}
    (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0) (m : ℕ) (ω : Ω) :
    remField T x v₀ v₁ m x ω = 0 := by simp [remField, hx₀, hx₁]

/-- Measurability of `remField T x v₀ v₁ m y`. -/
theorem measurable_remField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x v₀ v₁ : Sphere2) (m : ℕ) (y : Sphere2) :
    Measurable (remField T x v₀ v₁ m y) :=
  ((hT.measurable y).sub (hT.measurable x)).sub
    (((measurable_gradPartial hT x ![v₀, v₁] _ 0).const_mul _).add
      ((measurable_gradPartial hT x ![v₀, v₁] _ 1).const_mul _))

/-- Continuity of sample paths $y \mapsto R_m(y, \omega)$ on $\mathbb{S}^2$. -/
theorem continuous_remField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x v₀ v₁ : Sphere2) (m : ℕ) (ω : Ω) :
    Continuous (fun y : Sphere2 ↦ remField T x v₀ v₁ m y ω) :=
  ((hT.continuous_paths ω).sub continuous_const).sub
    (((continuous_subtype_val.inner continuous_const).mul continuous_const).add
      ((continuous_subtype_val.inner continuous_const).mul continuous_const))

/-- Square-integrability of `remField T x v₀ v₁ m y` in $L^2(\mathbb{P})$. -/
theorem memLp_two_remField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x v₀ v₁ : Sphere2) (m : ℕ) (y : Sphere2) :
    MemLp (remField T x v₀ v₁ m y) 2 P :=
  ((hT.memLp_two y).sub (hT.memLp_two x)).sub
    (((memLp_two_gradPartial hT x ![v₀, v₁] _ 0).const_mul _).add
      ((memLp_two_gradPartial hT x ![v₀, v₁] _ 1).const_mul _))

/-- Zero expectation $\mathbb{E}[R_m(y)] = 0$. -/
theorem integral_remField_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x v₀ v₁ : Sphere2) (m : ℕ) (y : Sphere2) :
    ∫ ω, remField T x v₀ v₁ m y ω ∂P = 0 := by
  have h1 : Integrable (fun ω ↦ T y ω - T x ω) P :=
    ((hT.memLp_two y).sub (hT.memLp_two x)).integrable one_le_two
  have h2 : Integrable (fun ω ↦
      @inner ℝ _ _ y.1 v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω) P :=
    ((memLp_two_gradPartial hT x ![v₀, v₁] _ 0).const_mul _).integrable one_le_two
  have h3 : Integrable (fun ω ↦
      @inner ℝ _ _ y.1 v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω) P :=
    ((memLp_two_gradPartial hT x ![v₀, v₁] _ 1).const_mul _).integrable one_le_two
  have h23 : Integrable (fun ω ↦
      @inner ℝ _ _ y.1 v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω +
      @inner ℝ _ _ y.1 v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω) P :=
    h2.add h3
  dsimp only [remField]
  rw [integral_sub h1 h23, integral_sub ((hT.memLp_two y).integrable one_le_two)
    ((hT.memLp_two x).integrable one_le_two),
    show ∫ ω, (@inner ℝ _ _ y.1 v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω +
      @inner ℝ _ _ y.1 v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω) ∂P =
      ∫ ω, @inner ℝ _ _ y.1 v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω ∂P +
      ∫ ω, @inner ℝ _ _ y.1 v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω ∂P from
      integral_add h2 h3,
    integral_const_mul, integral_const_mul, hT.integral_eq_zero y, hT.integral_eq_zero x,
    integral_gradPartial_eq_zero hT x ![v₀, v₁] _ 0,
    integral_gradPartial_eq_zero hT x ![v₀, v₁] _ 1]
  ring

/-- Joint Gaussianity of the remainder field $y \mapsto R_m(y)$. -/
theorem isGaussianProcess_remField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x v₀ v₁ : Sphere2) (m : ℕ) :
    IsGaussianProcess (remField T x v₀ v₁ m) P := by
  classical
  refine (isGaussianProcess_sphericalLayerProj_and_tangentGradProj hT).of_isGaussianProcess
    fun y ↦ ?_
  let S := Finset.Icc 1 (lilL m)
  let I : Finset (Sphere2 ⊕ (ℕ × Sphere2) ⊕ (ℕ × Sphere2 × Sphere2)) :=
    {Sum.inl y, Sum.inl x} ∪ (S.image fun ℓ ↦ Sum.inr (Sum.inr (ℓ, v₀, x))) ∪
      (S.image fun ℓ ↦ Sum.inr (Sum.inr (ℓ, v₁, x)))
  have hyI : Sum.inl y ∈ I := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hxI : Sum.inl x ∈ I := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have h0I (ℓ : S) : Sum.inr (Sum.inr (ℓ.1, v₀, x)) ∈ I :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ℓ.2))
  have h1I (ℓ : S) : Sum.inr (Sum.inr (ℓ.1, v₁, x)) ∈ I :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ℓ.2)
  let idx0 : S → I := fun ℓ ↦ ⟨Sum.inr (Sum.inr (ℓ.1, v₀, x)), h0I ℓ⟩
  let idx1 : S → I := fun ℓ ↦ ⟨Sum.inr (Sum.inr (ℓ.1, v₁, x)), h1I ℓ⟩
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun g ↦ (g ⟨Sum.inl y, hyI⟩ - g ⟨Sum.inl x, hxI⟩) -
        (@inner ℝ _ _ y.1 v₀.1 * ∑ ℓ ∈ S.attach, g (idx0 ℓ) +
          @inner ℝ _ _ y.1 v₁.1 * ∑ ℓ ∈ S.attach, g (idx1 ℓ))
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← Finset.mul_sum]; ring
      cont := by fun_prop }
  refine ⟨I, L, fun ω ↦ ?_⟩
  have hsum (j : Fin 2) (v : Sphere2) (hv : ![v₀, v₁] j = v) :
      (∑ ℓ ∈ S.attach, tangentGradProj T ℓ.1 v x ω) = gradPartial T x ![v₀, v₁] S j ω := by
    rw [Finset.sum_attach S fun ℓ ↦ tangentGradProj T ℓ v x ω, gradPartial_def, hv]
  dsimp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Finset.restrict, idx0, idx1, remField]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hsum 0 v₀ rfl, hsum 1 v₁ rfl]

private lemma differentiable_deriv_legendrePoly_wk (ℓ : ℕ) :
    Differentiable ℝ (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) := by
  rw [show deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) =
      fun s : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval s from
    funext (Polynomial.deriv_legendre_eval_eq ℓ)]
  exact (Polynomial.derivative (Polynomial.legendre ℓ)).differentiable

private lemma abs_one_sub_legendrePoly_sub_linear_le {ℓ : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    |1 - (Polynomial.legendre ℓ).eval t - ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - t)| ≤
      (ℓ : ℝ) ^ 4 * (1 - t) ^ 2 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt; · rw [Polynomial.legendre_eval_one]; simp
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)
    (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) hlt
    (Polynomial.legendre ℓ).differentiable.continuous.continuousOn
    fun s _ ↦ by rw [Polynomial.deriv_legendre_eval_eq]; exact (Polynomial.legendre ℓ).hasDerivAt s
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope
    (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s))
    (deriv (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s))) hξ.2
    (differentiable_deriv_legendrePoly_wk ℓ).continuous.continuousOn
    fun s _ ↦ (differentiable_deriv_legendrePoly_wk ℓ s).hasDerivAt
  have hd2 :=
    Polynomial.abs_secondDeriv_legendre_eval_le (ℓ := ℓ)
      ⟨by linarith [ht.1, hξ.1, hη.1], hη.2.le⟩
  rw [Polynomial.legendre_eval_one] at hslope1
  have h1 := (div_eq_iff (by linarith)).mp hslope1.symm
  have h2 := (div_eq_iff (by linarith [hξ.2])).mp hslope2.symm
  rw [show 1 - (Polynomial.legendre ℓ).eval t - ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * (1 - t) =
      -(deriv (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)) η * (1 - ξ) * (1 - t)) by
      rw [← deriv_legendrePoly_eval_one ℓ]; linear_combination h1 - (1 - t) * h2,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith [hξ.2] : 0 ≤ 1 - ξ),
    abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  nlinarith [mul_le_mul hd2 (by linarith [hξ.1] : 1 - ξ ≤ 1 - t) (by linarith [hξ.2])
    (by positivity), (by linarith : 0 ≤ 1 - t)]

private lemma abs_deriv_legendrePoly_sub_le {ℓ : ℕ} {s t : ℝ} (hs : s ∈ Set.Icc (-1) 1)
    (ht : t ∈ Set.Icc (-1) 1) :
    |deriv (fun u : ℝ ↦ (Polynomial.legendre ℓ).eval u) s -
        deriv (fun u : ℝ ↦ (Polynomial.legendre ℓ).eval u) t| ≤ (ℓ : ℝ) ^ 4 * |s - t| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ differentiable_deriv_legendrePoly_wk ℓ u)
    (fun u hu ↦ by
      simpa [Real.norm_eq_abs] using Polynomial.abs_secondDeriv_legendre_eval_le hu)
    (convex_Icc (-1 : ℝ) 1) ht hs

private lemma sphere_frame_bounds {x v₀ v₁ y z : Sphere2} {r : ℝ}
    (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hframe : ∀ u : EuclideanSpace ℝ (Fin 3), u = (@inner ℝ _ _ u x.1) • x.1 +
      (@inner ℝ _ _ u v₀.1) • v₀.1 + (@inner ℝ _ _ u v₁.1) • v₁.1)
    (hy : y ∈ closedGeodesicBall x r) (hz : z ∈ closedGeodesicBall x r) :
    1 - @inner ℝ _ _ y.1 z.1 = ‖y.1 - z.1‖ ^ 2 / 2 ∧ ‖y.1 - z.1‖ ≤ 2 * r ∧
    |@inner ℝ _ _ (y.1 - z.1) x.1| ≤ r * ‖y.1 - z.1‖ ∧
    ‖y.1 - z.1‖ ^ 2 = @inner ℝ _ _ (y.1 - z.1) x.1 ^ 2 +
      @inner ℝ _ _ (y.1 - z.1) v₀.1 ^ 2 + @inner ℝ _ _ (y.1 - z.1) v₁.1 ^ 2 ∧
    |@inner ℝ _ _ (y.1 - z.1) v₀.1 * @inner ℝ _ _ z.1 v₀.1 +
      @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ z.1 v₁.1| ≤ r * ‖y.1 - z.1‖ ∧
    1 - @inner ℝ _ _ y.1 x.1 ≤ r ^ 2 / 2 := by
  have hyx : ‖y.1 - x.1‖ ≤ r := (norm_sub_le_geodesicDist y x).trans
    (by rw [geodesicDist_comm]; exact mem_closedGeodesicBall.mp hy)
  have hzx : ‖z.1 - x.1‖ ≤ r := (norm_sub_le_geodesicDist z x).trans
    (by rw [geodesicDist_comm]; exact mem_closedGeodesicBall.mp hz)
  have hyz_r : ‖y.1 - z.1‖ ≤ 2 * r :=
    (show ‖y.1 - z.1‖ = ‖(y.1 - x.1) - (z.1 - x.1)‖ by congr 1; abel) ▸
      (norm_sub_le _ _).trans (by linarith)
  have hsq_eq (a b : Sphere2) : ‖a.1 - b.1‖ ^ 2 = 2 * (1 - @inner ℝ _ _ a.1 b.1) := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp a.2, mem_sphere_zero_iff_norm.mp b.2]; ring
  have hcx : |@inner ℝ _ _ (y.1 - z.1) x.1| ≤ r * ‖y.1 - z.1‖ := by
    have h2 : 2 * @inner ℝ _ _ (y.1 - z.1) x.1 = ‖z.1 - x.1‖ ^ 2 - ‖y.1 - x.1‖ ^ 2 := by
      rw [hsq_eq z x, hsq_eq y x, inner_sub_left]; ring
    have habs : |‖z.1 - x.1‖ - ‖y.1 - x.1‖| ≤ ‖y.1 - z.1‖ :=
      (abs_norm_sub_norm_le _ _).trans_eq (by
        rw [show (z.1 - x.1) - (y.1 - x.1) = -(y.1 - z.1) by abel, norm_neg])
    have hmul : |2 * @inner ℝ _ _ (y.1 - z.1) x.1| ≤ ‖y.1 - z.1‖ * (2 * r) := by
      rw [h2, show ‖z.1 - x.1‖ ^ 2 - ‖y.1 - x.1‖ ^ 2 =
        (‖z.1 - x.1‖ - ‖y.1 - x.1‖) * (‖z.1 - x.1‖ + ‖y.1 - x.1‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul habs (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    rw [abs_mul, abs_of_pos zero_lt_two] at hmul; linarith
  have hnorm_sq (u : EuclideanSpace ℝ (Fin 3)) :
      ‖u‖ ^ 2 = @inner ℝ _ _ u x.1 ^ 2 + @inner ℝ _ _ u v₀.1 ^ 2 + @inner ℝ _ _ u v₁.1 ^ 2 := by
    have h1 := congrArg (@inner ℝ _ _ u) (hframe u)
    rw [real_inner_self_eq_norm_sq] at h1
    simp only [inner_add_right, real_inner_smul_right] at h1; linarith
  have hbz : |@inner ℝ _ _ (y.1 - z.1) v₀.1 * @inner ℝ _ _ z.1 v₀.1 +
      @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ z.1 v₁.1| ≤ r * ‖y.1 - z.1‖ := by
    have hz0 : @inner ℝ _ _ z.1 v₀.1 = @inner ℝ _ _ (z.1 - x.1) v₀.1 := by
      rw [inner_sub_left, hx₀, sub_zero]
    have hz1 : @inner ℝ _ _ z.1 v₁.1 = @inner ℝ _ _ (z.1 - x.1) v₁.1 := by
      rw [inner_sub_left, hx₁, sub_zero]
    have ha_sq : @inner ℝ _ _ (y.1 - z.1) v₀.1 ^ 2 + @inner ℝ _ _ (y.1 - z.1) v₁.1 ^ 2 ≤
        ‖y.1 - z.1‖ ^ 2 := by
      linarith [hnorm_sq (y.1 - z.1), sq_nonneg (@inner ℝ _ _ (y.1 - z.1) x.1)]
    have hb_sq : @inner ℝ _ _ (z.1 - x.1) v₀.1 ^ 2 + @inner ℝ _ _ (z.1 - x.1) v₁.1 ^ 2 ≤ r ^ 2 := by
      have := hnorm_sq (z.1 - x.1)
      nlinarith [sq_nonneg (@inner ℝ _ _ (z.1 - x.1) x.1), norm_nonneg (z.1 - x.1)]
    have hcs : (@inner ℝ _ _ (y.1 - z.1) v₀.1 * @inner ℝ _ _ z.1 v₀.1 +
        @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ z.1 v₁.1) ^ 2 ≤ (r * ‖y.1 - z.1‖) ^ 2 := by
      rw [hz0, hz1]
      have hid : (@inner ℝ _ _ (y.1 - z.1) v₀.1 * @inner ℝ _ _ (z.1 - x.1) v₀.1 +
          @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ (z.1 - x.1) v₁.1) ^ 2 +
          (@inner ℝ _ _ (y.1 - z.1) v₀.1 * @inner ℝ _ _ (z.1 - x.1) v₁.1 -
          @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ (z.1 - x.1) v₀.1) ^ 2 =
          (@inner ℝ _ _ (y.1 - z.1) v₀.1 ^ 2 + @inner ℝ _ _ (y.1 - z.1) v₁.1 ^ 2) *
          (@inner ℝ _ _ (z.1 - x.1) v₀.1 ^ 2 + @inner ℝ _ _ (z.1 - x.1) v₁.1 ^ 2) := by ring
      nlinarith only [hid, ha_sq, hb_sq, sq_nonneg (@inner ℝ _ _ (y.1 - z.1) v₀.1 ^ 2 +
        @inner ℝ _ _ (y.1 - z.1) v₁.1 ^ 2), sq_nonneg (@inner ℝ _ _ (y.1 - z.1) v₀.1 *
        @inner ℝ _ _ (z.1 - x.1) v₁.1 -
        @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ (z.1 - x.1) v₀.1)]
    exact (sq_le_sq.mp hcs).trans_eq
      (abs_of_nonneg (mul_nonneg ((norm_nonneg _).trans hyx) (norm_nonneg _)))
  exact ⟨by linarith [hsq_eq y z], hyz_r, hcx, hnorm_sq (y.1 - z.1), hbz,
    by have := hsq_eq y x; nlinarith [norm_nonneg (y.1 - x.1)]⟩

private lemma integral_basis4_linComb_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {x v₀ v₁ : Sphere2} (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hv₀₁ : @inner ℝ _ _ v₀.1 v₁.1 = 0) (y z : Sphere2)
    (ℓ₁ ℓ₂ : ℕ) (p q : Fin 4 → ℝ) :
    let e (ℓ : ℕ) : Fin 4 → Ω → ℝ := ![sphericalLayerProj T ℓ y, sphericalLayerProj T ℓ z,
      tangentGradProj T ℓ v₀ x, tangentGradProj T ℓ v₁ x]
    ∫ ω, (∑ i : Fin 4, p i * e ℓ₁ i ω) * (∑ j : Fin 4, q j * e ℓ₂ j ω) ∂P =
      if ℓ₁ = ℓ₂ then
        C ℓ₁ * ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          (p 0 * q 0 + p 1 * q 1 +
            (p 0 * q 1 + p 1 * q 0) * (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ y.1 z.1) +
            (p 0 * q 2 + p 2 * q 0) *
              deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ y.1 x.1) *
              @inner ℝ _ _ y.1 v₀.1 +
            (p 0 * q 3 + p 3 * q 0) *
              deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ y.1 x.1) *
              @inner ℝ _ _ y.1 v₁.1 +
            (p 1 * q 2 + p 2 * q 1) *
              deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ z.1 x.1) *
              @inner ℝ _ _ z.1 v₀.1 +
            (p 1 * q 3 + p 3 * q 1) *
              deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ z.1 x.1) *
              @inner ℝ _ _ z.1 v₁.1 +
            (p 2 * q 2 + p 3 * q 3) * ((ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + 1) / 2))
      else 0 := by
  intro e
  have he_mem (ℓ : ℕ) (i : Fin 4) : MemLp (e ℓ i) 2 P := by
    fin_cases i
    · exact memLp_two_sphericalLayerProj hT ℓ y
    · exact memLp_two_sphericalLayerProj hT ℓ z
    · exact memLp_two_tangentGradProj hT ℓ v₀ x
    · exact memLp_two_tangentGradProj hT ℓ v₁ x
  have hint (i j : Fin 4) : Integrable (fun ω ↦ (p i * q j) * (e ℓ₁ i ω * e ℓ₂ j ω)) P :=
    ((he_mem ℓ₁ i).integrable_mul (he_mem ℓ₂ j)).const_mul (p i * q j)
  rw [show (fun ω ↦ (∑ i : Fin 4, p i * e ℓ₁ i ω) * (∑ j : Fin 4, q j * e ℓ₂ j ω)) =
      fun ω ↦ ∑ i : Fin 4, ∑ j : Fin 4, (p i * q j) * (e ℓ₁ i ω * e ℓ₂ j ω) from
      funext fun ω ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  have hterm (i j : Fin 4) :
      ∫ ω, (p i * q j) * (e ℓ₁ i ω * e ℓ₂ j ω) ∂P = (p i * q j) * ∫ ω, e ℓ₁ i ω * e ℓ₂ j ω ∂P :=
    integral_const_mul _ _
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, hterm]
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ; simp only [↓reduceIte, Fin.sum_univ_four, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, integral_sphericalLayerProj_mul hT ℓ₁ ℓ₁,
      integral_sphericalLayerProj_mul_tangentGradProj hT ℓ₁ ℓ₁ _ hx₀,
      integral_sphericalLayerProj_mul_tangentGradProj hT ℓ₁ ℓ₁ _ hx₁,
      integral_tangentGradProj_mul hT ℓ₁ ℓ₁ hx₀ hx₀, integral_tangentGradProj_mul hT ℓ₁ ℓ₁ hx₀ hx₁,
      integral_tangentGradProj_mul hT ℓ₁ ℓ₁ hx₁ hx₀, integral_tangentGradProj_mul hT ℓ₁ ℓ₁ hx₁ hx₁,
      inner_self_sphere2, Polynomial.legendre_eval_one, hv₀₁,
      show ∀ a b : Sphere2, ∫ ω, tangentGradProj T ℓ₁ a x ω * sphericalLayerProj T ℓ₁ b ω ∂P =
        ∫ ω, sphericalLayerProj T ℓ₁ b ω * tangentGradProj T ℓ₁ a x ω ∂P from
        fun a b ↦ by congr 1 with ω; ring,
      real_inner_comm z.1 y.1, real_inner_comm v₀.1, real_inner_comm v₁.1, real_inner_comm x.1]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hℓ]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : ∫ ω, e ℓ₁ i ω * e ℓ₂ j ω ∂P = 0 := by
      fin_cases i <;> fin_cases j <;> simp [e, integral_sphericalLayerProj_mul hT _ _ _ _,
        integral_sphericalLayerProj_mul_tangentGradProj hT _ _ _ hx₀,
        integral_sphericalLayerProj_mul_tangentGradProj hT _ _ _ hx₁,
        integral_tangentGradProj_mul hT _ _ hx₀ hx₀, integral_tangentGradProj_mul hT _ _ hx₀ hx₁,
        integral_tangentGradProj_mul hT _ _ hx₁ hx₀, integral_tangentGradProj_mul hT _ _ hx₁ hx₁,
        mul_comm (tangentGradProj T ℓ₁ _ x _), hℓ, Ne.symm hℓ]
    rw [hij, mul_zero]

private lemma sum_Ioc_rpow_neg_three_le {L M : ℕ} (hL : 2 ≤ L) :
    ∑ ℓ ∈ Finset.Ioc L M, (ℓ : ℝ) ^ (-3 : ℝ) ≤ (L : ℝ) ^ (-2 : ℝ) := by
  by_cases hLM : L ≤ M
  · have hterm (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
        (ℓ : ℝ) ^ (-3 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) ^ (-2 : ℝ) - (ℓ : ℝ) ^ (-2 : ℝ) := by
      set a : ℝ := ((ℓ - 1 : ℕ) : ℝ); set b : ℝ := (ℓ : ℝ)
      have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (by omega : 1 ≤ ℓ - 1)
      have hb_eq : b = a + 1 := by dsimp [a, b]; push_cast [show 1 ≤ ℓ by omega]; ring
      have hnum : 0 < (a + 1) ^ 2 - a ^ 2 := by nlinarith only [ha1]
      rw [show b ^ (-3 : ℝ) = (b ^ 3)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num,
        show a ^ (-2 : ℝ) = (a ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num,
        show b ^ (-2 : ℝ) = (b ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith)]; norm_num, hb_eq,
        inv_sub_inv (by positivity) (by positivity),
        inv_le_comm₀ (by positivity) (div_pos hnum (by positivity)), inv_div, div_le_iff₀ hnum]
      nlinarith only [ha1, sq_nonneg a]
    have hsum : ∑ ℓ ∈ Finset.Ioc L M, (ℓ : ℝ) ^ (-3 : ℝ) ≤
        ∑ ℓ ∈ Finset.Ioc L M, (((ℓ - 1 : ℕ) : ℝ) ^ (-2 : ℝ) - (ℓ : ℝ) ^ (-2 : ℝ)) :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hterm ℓ (by have := (Finset.mem_Ioc.mp hℓ).1; omega)
    have hbij : ∑ ℓ ∈ Finset.Ioc L M, (((ℓ - 1 : ℕ) : ℝ) ^ (-2 : ℝ) - (ℓ : ℝ) ^ (-2 : ℝ)) =
        ∑ k ∈ Finset.range (M - L),
          (((L + k : ℕ) : ℝ) ^ (-2 : ℝ) - ((L + (k + 1) : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      Finset.sum_bij (fun ℓ _ ↦ ℓ - L - 1)
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hℓ; omega))
        (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Ioc] at h₁ h₂; omega)
        (fun k hk ↦ ⟨L + k + 1, Finset.mem_Ioc.mpr ⟨by omega,
          by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
        (fun ℓ hℓ ↦ by rw [Finset.mem_Ioc] at hℓ; congr 3 <;> omega)
    rw [hbij, Finset.sum_range_sub' (fun k ↦ ((L + k : ℕ) : ℝ) ^ (-2 : ℝ)) (M - L)] at hsum
    simpa using hsum.trans (sub_le_self _ (Real.rpow_nonneg (by positivity) _))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma remField_low_layer_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {c r : ℝ} (hr : 0 ≤ r) (hC_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    {x v₀ v₁ y z : Sphere2} (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0)
    (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0) (hv₀₁ : @inner ℝ _ _ v₀.1 v₁.1 = 0)
    (h1_yz : 1 - @inner ℝ _ _ y.1 z.1 = ‖y.1 - z.1‖ ^ 2 / 2) (hyz_r : ‖y.1 - z.1‖ ≤ 2 * r)
    (hcx : |@inner ℝ _ _ (y.1 - z.1) x.1| ≤ r * ‖y.1 - z.1‖)
    (hnorm_sq : ‖y.1 - z.1‖ ^ 2 = @inner ℝ _ _ (y.1 - z.1) x.1 ^ 2 +
      @inner ℝ _ _ (y.1 - z.1) v₀.1 ^ 2 + @inner ℝ _ _ (y.1 - z.1) v₁.1 ^ 2)
    (hbz : |@inner ℝ _ _ (y.1 - z.1) v₀.1 * @inner ℝ _ _ z.1 v₀.1 +
      @inner ℝ _ _ (y.1 - z.1) v₁.1 * @inner ℝ _ _ z.1 v₁.1| ≤ r * ‖y.1 - z.1‖)
    (h1_yx : 1 - @inner ℝ _ _ y.1 x.1 ≤ r ^ 2 / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let a₀ := @inner ℝ _ _ (y.1 - z.1) v₀.1
    let a₁ := @inner ℝ _ _ (y.1 - z.1) v₁.1
    ∫ ω, ((sphericalLayerProj T ℓ y ω - sphericalLayerProj T ℓ z ω) -
      (a₀ * tangentGradProj T ℓ v₀ x ω + a₁ * tangentGradProj T ℓ v₁ x ω)) ^ 2 ∂P ≤
      6 * c * (ℓ : ℝ) * r ^ 2 * ‖y.1 - z.1‖ ^ 2 := by
  intro a₀ a₁
  set d := ‖y.1 - z.1‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  let coef : Fin 4 → ℝ := ![1, -1, -a₀, -a₁]
  have hl2 := integral_basis4_linComb_mul hT hx₀ hx₁ hv₀₁ y z ℓ ℓ coef coef
  have hfun_eq : (fun ω ↦ ((sphericalLayerProj T ℓ y ω - sphericalLayerProj T ℓ z ω) -
      (a₀ * tangentGradProj T ℓ v₀ x ω + a₁ * tangentGradProj T ℓ v₁ x ω)) ^ 2) =
      fun ω ↦ (∑ i : Fin 4, coef i * ![sphericalLayerProj T ℓ y, sphericalLayerProj T ℓ z,
        tangentGradProj T ℓ v₀ x, tangentGradProj T ℓ v₁ x] i ω) *
        (∑ j : Fin 4, coef j * ![sphericalLayerProj T ℓ y, sphericalLayerProj T ℓ z,
          tangentGradProj T ℓ v₀ x, tangentGradProj T ℓ v₁ x] j ω) := by
    ext ω; simp only [coef, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hfun_eq, hl2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  set Lr : ℝ := (ℓ : ℝ)
  have hLr1 : (1 : ℝ) ≤ Lr := Nat.one_le_cast.mpr hℓ
  have hLr_pos : 0 < Lr := by linarith only [hLr1]
  set p₁ : ℝ := Lr * (Lr + 1) / 2
  set r_leg :=
    1 - (Polynomial.legendre ℓ).eval (@inner ℝ _ _ y.1 z.1) - p₁ * (1 - @inner ℝ _ _ y.1 z.1)
  set d_y := deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ y.1 x.1) - p₁
  set d_yz := deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ y.1 x.1) -
    deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ z.1 x.1)
  set c_x := @inner ℝ _ _ (y.1 - z.1) x.1
  set b_z := a₀ * @inner ℝ _ _ z.1 v₀.1 + a₁ * @inner ℝ _ _ z.1 v₁.1
  have hp₁_le : p₁ ≤ Lr ^ 4 := by
    have h1 : p₁ ≤ Lr ^ 2 := by dsimp [p₁]; nlinarith only [hLr1]
    have hsq : 1 ≤ Lr ^ 2 := one_le_pow₀ hLr1
    have h2 : Lr ^ 2 ≤ Lr ^ 4 := by nlinarith only [hsq, sq_nonneg Lr]
    linarith only [h1, h2]
  have hr_leg : |r_leg| ≤ Lr ^ 4 * r ^ 2 * d ^ 2 := by
    have h1 := abs_one_sub_legendrePoly_sub_linear_le (ℓ := ℓ) (inner_mem_Icc_sphere2 y z)
    have hd_sq : d ^ 2 ≤ 4 * r ^ 2 := by nlinarith only [hd_nn, hyz_r, hr]
    have h4 : (1 - @inner ℝ _ _ y.1 z.1) ^ 2 ≤ r ^ 2 * d ^ 2 := by
      rw [h1_yz, show (d ^ 2 / 2) ^ 2 = d ^ 2 * (d ^ 2 / 4) by ring]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hd_sq]) (sq_nonneg d)).trans_eq
        (mul_comm _ _)
    exact h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))
  have hd_y : |d_y| ≤ Lr ^ 4 * (r ^ 2 / 2) := by
    have h1 := deriv_legendrePoly_eval_one ℓ ▸
      abs_deriv_legendrePoly_sub_le (ℓ := ℓ) (inner_mem_Icc_sphere2 y x)
        (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (-1) 1)
    rw [abs_of_nonpos (sub_nonpos.mpr (inner_mem_Icc_sphere2 y x).2), neg_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h1_yx (by positivity))
  have hd_yz : |d_yz| ≤ Lr ^ 4 * (r * d) := by
    have h1 := abs_deriv_legendrePoly_sub_le (ℓ := ℓ) (inner_mem_Icc_sphere2 y x)
      (inner_mem_Icc_sphere2 z x)
    rw [← inner_sub_left] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hcx (by positivity))
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 ≤ d ^ 2 := by linarith only [hnorm_sq, sq_nonneg c_x]
  have hcx_sq : p₁ * c_x ^ 2 ≤ Lr ^ 4 * r ^ 2 * d ^ 2 := by
    have hcsq : c_x ^ 2 ≤ (r * d) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg c_x) hcx 2
    exact (mul_le_mul hp₁_le hcsq (sq_nonneg c_x) (by positivity)).trans_eq (by ring)
  have hdy_term : 2 * |d_y| * (a₀ ^ 2 + a₁ ^ 2) ≤ Lr ^ 4 * r ^ 2 * d ^ 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hd_y zero_le_two) ha_sq
      (add_nonneg (sq_nonneg a₀) (sq_nonneg a₁)) (by positivity)).trans_eq (by ring)
  have hdyz_term : 2 * |d_yz| * |b_z| ≤ 2 * Lr ^ 4 * r ^ 2 * d ^ 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hd_yz zero_le_two) hbz
      (abs_nonneg b_z) (by positivity)).trans_eq (by ring)
  have hmain : p₁ * c_x ^ 2 + 2 * r_leg - 2 * d_y * (a₀ ^ 2 + a₁ ^ 2) - 2 * d_yz * b_z ≤
      6 * Lr ^ 4 * r ^ 2 * d ^ 2 := by
    linarith only [(abs_le.mp hr_leg).2, hcx_sq, hdy_term, hdyz_term,
      show -2 * d_y * (a₀ ^ 2 + a₁ ^ 2) ≤ 2 * |d_y| * (a₀ ^ 2 + a₁ ^ 2) by
        nlinarith only [neg_abs_le d_y, add_nonneg (sq_nonneg a₀) (sq_nonneg a₁)],
      show -(2 * d_yz * b_z) ≤ 2 * |d_yz| * |b_z| by
        nlinarith only [neg_le_abs (d_yz * b_z), abs_mul d_yz b_z]]
  have ha0_eq : a₀ = @inner ℝ _ _ y.1 v₀.1 - @inner ℝ _ _ z.1 v₀.1 := inner_sub_left _ _ _
  have ha1_eq : a₁ = @inner ℝ _ _ y.1 v₁.1 - @inner ℝ _ _ z.1 v₁.1 := inner_sub_left _ _ _
  have hid : coef 0 * coef 0 + coef 1 * coef 1 +
      (coef 0 * coef 1 + coef 1 * coef 0) * (Polynomial.legendre ℓ).eval (@inner ℝ _ _ y.1 z.1) +
      (coef 0 * coef 2 + coef 2 * coef 0) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ y.1 x.1) *
        @inner ℝ _ _ y.1 v₀.1 +
      (coef 0 * coef 3 + coef 3 * coef 0) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ y.1 x.1) *
        @inner ℝ _ _ y.1 v₁.1 +
      (coef 1 * coef 2 + coef 2 * coef 1) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ z.1 x.1) *
        @inner ℝ _ _ z.1 v₀.1 +
      (coef 1 * coef 3 + coef 3 * coef 1) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ z.1 x.1) *
        @inner ℝ _ _ z.1 v₁.1 +
      (coef 2 * coef 2 + coef 3 * coef 3) * (Lr * (Lr + 1) / 2) =
      p₁ * c_x ^ 2 + 2 * r_leg - 2 * d_y * (a₀ ^ 2 + a₁ ^ 2) - 2 * d_yz * b_z := by
    simp only [coef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    dsimp [p₁, r_leg, d_y, d_yz, b_z]
    rw [show 1 - @inner ℝ _ _ y.1 z.1 = d ^ 2 / 2 from h1_yz,
      show d ^ 2 = c_x ^ 2 + a₀ ^ 2 + a₁ ^ 2 from hnorm_sq, ha0_eq, ha1_eq]
    ring
  have hfac : (2 * Lr + 1) / (4 * Real.pi) ≤ Lr := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hLr1, Real.two_le_pi]
  have hCℓ : C ℓ * ((2 * Lr + 1) / (4 * Real.pi)) * Lr ^ 4 ≤ c * Lr := by
    have hrpow : Lr ^ (-4 : ℝ) * Lr * Lr ^ 4 = Lr := by
      rw [Real.rpow_neg hLr_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hLr_pos.ne']
    have h1 := mul_le_mul (hC_hi ℓ hℓ) hfac (by positivity)
      ((hT.spectrum_nonneg ℓ).trans (hC_hi ℓ hℓ))
    calc C ℓ * ((2 * Lr + 1) / (4 * Real.pi)) * Lr ^ 4
        ≤ (c * (ℓ : ℝ) ^ (-4 : ℝ) * Lr) * Lr ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c * (Lr ^ (-4 : ℝ) * Lr * Lr ^ 4) := by dsimp [Lr]; ring
      _ = c * Lr := by rw [hrpow]
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hmain (mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity))).trans
    (by
      rw [show C ℓ * ((2 * Lr + 1) / (4 * Real.pi)) * (6 * Lr ^ 4 * r ^ 2 * d ^ 2) =
        6 * (C ℓ * ((2 * Lr + 1) / (4 * Real.pi)) * Lr ^ 4) * r ^ 2 * d ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hCℓ (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring))
        (sq_nonneg r)) (sq_nonneg d))

private lemma remField_trunc_l2_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {c D_eq ε₁ : ℝ} (hc : 1 ≤ c) (hC_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    (hD_eq : 0 < D_eq) (h_lb : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      D_eq⁻¹ * rho (geodesicDist y z) ^ 2 ≤ canonicalMetric P T y z ^ 2)
    {x v₀ v₁ : Sphere2} (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hv₀₁ : @inner ℝ _ _ v₀.1 v₁.1 = 0)
    (hframe : ∀ u : EuclideanSpace ℝ (Fin 3), u = (@inner ℝ _ _ u x.1) • x.1 +
      (@inner ℝ _ _ u v₀.1) • v₀.1 + (@inner ℝ _ _ u v₁.1) • v₁.1)
    (L M : ℕ) (hL : 4 ≤ L) (hLM : L ≤ M) {r : ℝ} (hr : 0 < r) (hLr : (L : ℝ) * r ≤ 1)
    (h2r : 2 * r ≤ min ε₁ (Real.exp (-1)))
    {y z : Sphere2} (hy : y ∈ closedGeodesicBall x r) (hz : z ∈ closedGeodesicBall x r) :
    let G0 := gradPartial T x ![v₀, v₁] (Finset.Icc 1 L) 0
    let G1 := gradPartial T x ![v₀, v₁] (Finset.Icc 1 L) 1
    let a₀ := @inner ℝ _ _ (y.1 - z.1) v₀.1; let a₁ := @inner ℝ _ _ (y.1 - z.1) v₁.1
    let F := fun ω ↦ (∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω -
      ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) - (a₀ * G0 ω + a₁ * G1 ω)
    ∫ ω, F ω ^ 2 ∂P ≤ (6 * c * D_eq + 1) * canonicalMetric P T y z ^ 2 ∧
      ∫ ω, F ω ^ 2 ∂P ≤ 28 * c * (L : ℝ) ^ (-2 : ℝ) := by
  intro G0 G1 a₀ a₁ F
  let e (ℓ : ℕ) : Fin 4 → Ω → ℝ := ![sphericalLayerProj T ℓ y, sphericalLayerProj T ℓ z,
    tangentGradProj T ℓ v₀ x, tangentGradProj T ℓ v₁ x]
  let coef (ℓ : ℕ) : Fin 4 → ℝ :=
    ![1, -1, if 1 ≤ ℓ ∧ ℓ ≤ L then -a₀ else 0, if 1 ≤ ℓ ∧ ℓ ≤ L then -a₁ else 0]
  let f : ℕ → Ω → ℝ := fun ℓ ω ↦ ∑ i : Fin 4, coef ℓ i * e ℓ i ω
  have hf_eq (ℓ : ℕ) (ω : Ω) : f ℓ ω = (sphericalLayerProj T ℓ y ω - sphericalLayerProj T ℓ z ω) -
      if ℓ ∈ Finset.Icc 1 L then a₀ * tangentGradProj T ℓ v₀ x ω + a₁ * tangentGradProj T ℓ v₁ x ω
      else 0 := by
    simp only [f, e, coef, Fin.sum_univ_four, Finset.mem_Icc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    split_ifs <;> ring
  have hf_sum (ω : Ω) : F ω = ∑ ℓ ∈ Finset.range (M + 1), f ℓ ω := by
    have hsub : Finset.Icc 1 L ⊆ Finset.range (M + 1) := fun ℓ hℓ ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hℓ; omega)
    simp_rw [hf_eq]; dsimp [F, G0, G1]
    simp only [gradPartial_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hsub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hf_mem (ℓ : ℕ) : MemLp (f ℓ) 2 P := by
    refine memLp_finset_sum_wk Finset.univ fun i _ ↦ ?_
    fin_cases i
    · convert memLp_two_sphericalLayerProj hT ℓ y using 1; ext ω; simp [e, coef]
    · convert (memLp_two_sphericalLayerProj hT ℓ z).neg using 1; ext ω; simp [e, coef]
    · by_cases h : 1 ≤ ℓ ∧ ℓ ≤ L
      · convert (memLp_two_tangentGradProj hT ℓ v₀ x).const_mul (-a₀) using 1
        ext ω; simp [e, coef, h]
      · convert (MemLp.zero (p := 2) (μ := P) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P) using 1
        ext ω; simp [e, coef, h]
    · by_cases h : 1 ≤ ℓ ∧ ℓ ≤ L
      · convert (memLp_two_tangentGradProj hT ℓ v₁ x).const_mul (-a₁) using 1
        ext ω; simp [e, coef, h]
      · convert (MemLp.zero (p := 2) (μ := P) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P) using 1
        ext ω; simp [e, coef, h]
  have hint_prod (ℓ₁ ℓ₂ : ℕ) (hne : ℓ₁ ≠ ℓ₂) : ∫ ω, f ℓ₁ ω * f ℓ₂ ω ∂P = 0 := by
    simpa [f, e, hne] using integral_basis4_linComb_mul hT hx₀ hx₁ hv₀₁ y z ℓ₁ ℓ₂ (coef ℓ₁)
      (coef ℓ₂)
  have hI_split : ∫ ω, F ω ^ 2 ∂P = (∫ ω, f 0 ω ^ 2 ∂P) +
      (∑ ℓ ∈ Finset.Icc 1 L, ∫ ω, f ℓ ω ^ 2 ∂P) +
      ∑ ℓ ∈ Finset.Ioc L M, ∫ ω, f ℓ ω ^ 2 ∂P := by
    have hsq_sum : (fun ω ↦ F ω ^ 2) = fun ω ↦
        ∑ ℓ₁ ∈ Finset.range (M + 1), ∑ ℓ₂ ∈ Finset.range (M + 1), f ℓ₁ ω * f ℓ₂ ω := funext
      fun ω ↦ by
        rw [hf_sum ω, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have hi (ℓ₁ ℓ₂ : ℕ) : Integrable (fun ω ↦ f ℓ₁ ω * f ℓ₂ ω) P :=
      (hf_mem ℓ₁).integrable_mul (hf_mem ℓ₂)
    have hort : ∫ ω, F ω ^ 2 ∂P = ∑ ℓ ∈ Finset.range (M + 1), ∫ ω, f ℓ ω ^ 2 ∂P := by
      rw [hsq_sum, integral_finsetSum _ fun ℓ₁ _ ↦ integrable_finsetSum _ fun ℓ₂ _ ↦ hi ℓ₁ ℓ₂]
      refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
      rw [integral_finsetSum _ fun ℓ₂ _ ↦ hi ℓ₁ ℓ₂, Finset.sum_eq_single ℓ₁
        (fun ℓ₂ _ hne ↦ hint_prod ℓ₁ ℓ₂ hne.symm) (fun h ↦ absurd hℓ₁ h)]
      congr 1 with ω; ring
    have hs1 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hs2 : Finset.Icc 1 M = Finset.Icc 1 L ∪ Finset.Ioc L M := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hort, hs1, Finset.sum_insert (by simp), hs2, Finset.sum_union
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
    ring
  have hI0 : ∫ ω, f 0 ω ^ 2 ∂P = 0 := by
    have h0 := integral_basis4_linComb_mul hT hx₀ hx₁ hv₀₁ y z 0 0 (coef 0) (coef 0)
    simp only [sq, f, e] at h0 ⊢; rw [h0]; simp [coef]
  obtain ⟨h1_yz, hyz_r, hcx, hnorm_sq, hbz, h1_yx⟩ := sphere_frame_bounds hx₀ hx₁ hframe hy hz
  have hI_low : ∑ ℓ ∈ Finset.Icc 1 L, ∫ ω, f ℓ ω ^ 2 ∂P ≤
      6 * c * (L : ℝ) ^ 2 * r ^ 2 * ‖y.1 - z.1‖ ^ 2 := by
    have hterm (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) :
        ∫ ω, f ℓ ω ^ 2 ∂P ≤ 6 * c * (ℓ : ℝ) * r ^ 2 * ‖y.1 - z.1‖ ^ 2 := by
      have hℓm := Finset.mem_Icc.mp hℓ
      have hsub := remField_low_layer_sq_le hT hr.le hC_hi hx₀ hx₁ hv₀₁ h1_yz hyz_r hcx
        hnorm_sq hbz h1_yx hℓm.1
      refine (le_of_eq ?_).trans hsub
      congr 1 with ω; rw [hf_eq, ite_eq_left_iff.mpr fun hn ↦ absurd hℓ hn]
    calc ∑ ℓ ∈ Finset.Icc 1 L, ∫ ω, f ℓ ω ^ 2 ∂P
        ≤ ∑ ℓ ∈ Finset.Icc 1 L, 6 * c * (ℓ : ℝ) * r ^ 2 * ‖y.1 - z.1‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ _ℓ ∈ Finset.Icc 1 L, 6 * c * (L : ℝ) * r ^ 2 * ‖y.1 - z.1‖ ^ 2 :=
          Finset.sum_le_sum fun ℓ hℓ ↦ by
            have hle : (ℓ : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.mp hℓ).2
            gcongr
      _ = 6 * c * (L : ℝ) ^ 2 * r ^ 2 * ‖y.1 - z.1‖ ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul]; ring
  let g : ℕ → ℝ := fun k ↦ C (k + 1) * ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
    (1 - (Polynomial.legendre (k + 1)).eval (Real.cos (geodesicDist y z)))
  have hI_high_eq (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ioc L M) : ∫ ω, f ℓ ω ^ 2 ∂P = g (ℓ - 1) := by
    have hnot : ¬ (1 ≤ ℓ ∧ ℓ ≤ L) := fun h ↦ by have := (Finset.mem_Ioc.mp hℓ).1; omega
    have hl2 := integral_basis4_linComb_mul hT hx₀ hx₁ hv₀₁ y z ℓ ℓ (coef ℓ) (coef ℓ)
    simp only [sq, f, e, ↓reduceIte] at hl2 ⊢
    rw [hl2]; simp only [coef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hnot, ↓reduceIte]
    dsimp [g]
    rw [show ℓ - 1 + 1 = ℓ by have := (Finset.mem_Ioc.mp hℓ).1; omega, cos_geodesicDist]; ring
  have hg_nn (k : ℕ) : 0 ≤ g k := mul_nonneg (mul_nonneg (hT.spectrum_nonneg _) (by positivity))
    (Polynomial.one_sub_legendre_cos_nonneg (k + 1) (geodesicDist y z))
  have hg_le (k : ℕ) : g k ≤ 4 * c * ((k + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hfac : (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hk1, Real.two_le_pi]
    have hP := (abs_le.mp (Polynomial.abs_legendre_eval_le_one (k + 1)
      ⟨Real.neg_one_le_cos (geodesicDist y z), Real.cos_le_one (geodesicDist y z)⟩)).1
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hk_pos.le,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hk_pos.ne']
    have h1 := mul_le_mul
      (mul_le_mul (hC_hi (k + 1) (by omega)) hfac (by positivity) (by positivity))
      (show 1 - (Polynomial.legendre (k + 1)).eval (Real.cos (geodesicDist y z)) ≤ 2 by linarith)
      (Polynomial.one_sub_legendre_cos_nonneg _ _) (by positivity)
    refine h1.trans_eq ?_
    calc (c * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ))) * 2
        = 4 * c * (((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
      _ = 4 * c * ((k + 1 : ℕ) : ℝ) ^ (-3 : ℝ) := by rw [hrpow]
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn hg_le
    (((summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow_inv (p := 3)).mpr (by norm_num) |>.congr
      fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) 3).symm)).mul_left (4 * c))
  have hI_high_canon : ∑ ℓ ∈ Finset.Ioc L M, ∫ ω, f ℓ ω ^ 2 ∂P ≤ canonicalMetric P T y z ^ 2 := by
    rw [Finset.sum_congr rfl hI_high_eq, hT.canonicalMetric_sq_eq y z,
      ← Finset.sum_image (f := g) (g := fun ℓ ↦ ℓ - 1) fun a ha b hb hab ↦ by
        dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb; omega]
    exact hg_sum.sum_le_tsum _ fun _ _ ↦ hg_nn _
  have hI_high_L : ∑ ℓ ∈ Finset.Ioc L M, ∫ ω, f ℓ ω ^ 2 ∂P ≤ 4 * c * (L : ℝ) ^ (-2 : ℝ) := by
    rw [Finset.sum_congr rfl hI_high_eq]
    refine (Finset.sum_le_sum fun ℓ hℓ ↦ (hg_le (ℓ - 1)).trans_eq (by
      rw [show ℓ - 1 + 1 = ℓ by have := (Finset.mem_Ioc.mp hℓ).1; omega])).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_three_le (by omega)) (by positivity)
  have hnorm_canon : ‖y.1 - z.1‖ ^ 2 ≤ D_eq * canonicalMetric P T y z ^ 2 := by
    rcases eq_or_lt_of_le (geodesicDist_nonneg y z) with h0 | hpos
    · obtain rfl : y = z := geodesicDist_eq_zero.mp h0.symm; simp
    · have hgeod_le : geodesicDist y z ≤ 2 * r := by
        have htri := geodesicDist_triangle y x z; rw [geodesicDist_comm y x] at htri
        linarith [mem_closedGeodesicBall.mp hy, mem_closedGeodesicBall.mp hz]
      have hlog : 1 ≤ |Real.log (geodesicDist y z)| := by
        have h := Real.log_le_log hpos (hgeod_le.trans (h2r.trans (min_le_right _ _)))
        rw [Real.log_exp] at h; rw [abs_of_neg (by linarith)]; linarith
      have hrho : geodesicDist y z ^ 2 ≤ rho (geodesicDist y z) ^ 2 := by
        rw [rho_of_pos hpos, mul_pow, Real.sq_sqrt (abs_nonneg _)]
        exact le_mul_of_one_le_right (sq_nonneg _) hlog
      have hch : ‖y.1 - z.1‖ ^ 2 ≤ geodesicDist y z ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_geodesicDist y z) 2
      have hmul := mul_le_mul_of_nonneg_left
        (h_lb y z (hgeod_le.trans (h2r.trans (min_le_left _ _)))) hD_eq.le
      rw [← mul_assoc, mul_inv_cancel₀ hD_eq.ne', one_mul] at hmul
      exact (hch.trans hrho).trans hmul
  have hLr_sq : (L : ℝ) ^ 2 * r ^ 2 ≤ 1 := by
    have hnn : 0 ≤ (L : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le; nlinarith only [hLr, hnn]
  have hlow_canon : ∑ ℓ ∈ Finset.Icc 1 L, ∫ ω, f ℓ ω ^ 2 ∂P ≤
      6 * c * D_eq * canonicalMetric P T y z ^ 2 :=
    hI_low.trans (by
      rw [show 6 * c * (L : ℝ) ^ 2 * r ^ 2 * ‖y.1 - z.1‖ ^ 2 =
        6 * c * ((L : ℝ) ^ 2 * r ^ 2) * ‖y.1 - z.1‖ ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLr_sq (by positivity))
        (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left hnorm_canon (by positivity)).trans_eq
          (by ring)))
  have hlow_L : ∑ ℓ ∈ Finset.Icc 1 L, ∫ ω, f ℓ ω ^ 2 ∂P ≤ 24 * c * (L : ℝ) ^ (-2 : ℝ) := by
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hLr4 : ((L : ℝ) * r) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hLr
    have hrpow : (L : ℝ) ^ 2 * r ^ 2 * (4 * r ^ 2) =
        4 * ((L : ℝ) * r) ^ 4 * (L : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hL_pos.ne']
    have hsq_r : ‖y.1 - z.1‖ ^ 2 ≤ 4 * r ^ 2 := by
      nlinarith only [hyz_r, hr, norm_nonneg (y.1 - z.1)]
    have hnn_L : 0 ≤ 6 * c * (L : ℝ) ^ (-2 : ℝ) := by positivity
    refine hI_low.trans ((mul_le_mul_of_nonneg_left hsq_r (by positivity)).trans ?_)
    calc 6 * c * (L : ℝ) ^ 2 * r ^ 2 * (4 * r ^ 2)
        = 6 * c * (4 * ((L : ℝ) * r) ^ 4 * (L : ℝ) ^ (-2 : ℝ)) := by rw [← hrpow]; ring
      _ ≤ 24 * c * (L : ℝ) ^ (-2 : ℝ) := by nlinarith only [hLr4, hnn_L]
  rw [hI_split, hI0, zero_add]
  exact ⟨(add_le_add hlow_canon hI_high_canon).trans_eq (by ring),
    (add_le_add hlow_L hI_high_L).trans_eq (by ring)⟩

/-- Sharp two-regime $L^2(\mathbb{P})$ increment bound for `remField T x v₀ v₁ m` on
$\overline{B}_{r_m}(x)$:
$\mathbb{E}[(R_m(y) - R_m(z))^2] \le \min(K_0 \, d_T(y, z),\ D_m)^2$, where
$K_0 = \sqrt{6 c D_{\mathrm{eq}} + 1}$ and $D_m = \sqrt{28 c} \, L_m^{-1}$. -/
theorem remField_l2_increment_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {c D_eq ε₁ : ℝ} (hc : 1 ≤ c) (hC_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    (hD_eq : 0 < D_eq) (h_lb : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      D_eq⁻¹ * rho (geodesicDist y z) ^ 2 ≤ canonicalMetric P T y z ^ 2)
    {x v₀ v₁ : Sphere2} (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hv₀₁ : @inner ℝ _ _ v₀.1 v₁.1 = 0)
    (hframe : ∀ u : EuclideanSpace ℝ (Fin 3), u = (@inner ℝ _ _ u x.1) • x.1 +
      (@inner ℝ _ _ u v₀.1) • v₀.1 + (@inner ℝ _ _ u v₁.1) • v₁.1)
    {m : ℕ} (hm : 2 * lilR m ≤ min ε₁ (Real.exp (-1)))
    {y z : Sphere2} (hy : y ∈ closedGeodesicBall x (lilR m))
    (hz : z ∈ closedGeodesicBall x (lilR m)) :
    ∫ ω, (remField T x v₀ v₁ m y ω - remField T x v₀ v₁ m z ω) ^ 2 ∂P ≤
      (min (Real.sqrt (6 * c * D_eq + 1) * canonicalMetric P T y z)
        (Real.sqrt (28 * c) * (lilL m : ℝ)⁻¹)) ^ 2 := by
  let K₀ := Real.sqrt (6 * c * D_eq + 1)
  let D_m := Real.sqrt (28 * c) * (lilL m : ℝ)⁻¹
  let B := (min (K₀ * canonicalMetric P T y z) D_m) ^ 2
  have hK₀_sq : K₀ ^ 2 = 6 * c * D_eq + 1 := Real.sq_sqrt (by positivity)
  have hL_pos : (0 : ℝ) < lilL m := by exact_mod_cast lt_of_lt_of_le (by norm_num) (lilL_ge_four m)
  have hDm_sq : D_m ^ 2 = 28 * c * (lilL m : ℝ) ^ (-2 : ℝ) := by
    dsimp [D_m]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg hL_pos.le, Real.rpow_two, inv_pow]
  let f : Ω → ℝ := fun ω ↦ remField T x v₀ v₁ m y ω - remField T x v₀ v₁ m z ω
  let F : ℕ → Ω → ℝ := fun M ω ↦ (∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω -
      ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) -
    (@inner ℝ _ _ (y.1 - z.1) v₀.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 0 ω +
     @inner ℝ _ _ (y.1 - z.1) v₁.1 * gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL m)) 1 ω)
  have hB_trunc (M : ℕ) (hM : lilL m ≤ M) : ∫ ω, F M ω ^ 2 ∂P ≤ B := by
    have hLr : (lilL m : ℝ) * lilR m ≤ 1 := by
      rw [lilR_def, mul_inv, mul_left_comm, mul_inv_cancel₀ hL_pos.ne', mul_one]
      exact inv_le_one_of_one_le₀ (Real.one_le_exp (Nat.cast_nonneg _))
    have htr := remField_trunc_l2_le hT hc hC_hi hD_eq h_lb hx₀ hx₁ hv₀₁ hframe (lilL m) M
      (lilL_ge_four m) hM (lilR_pos m) hLr hm hy hz
    rcases le_total (K₀ * canonicalMetric P T y z) D_m with h | h
    · simpa [B, min_eq_left h, mul_pow, hK₀_sq] using htr.1
    · simpa [B, min_eq_right h, hDm_sq] using htr.2
  have hB_nn : 0 ≤ B := sq_nonneg _
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let ε : ℝ := η / (B + 1); have hε : 0 < ε := div_pos hη (by linarith)
  have hf_mem : MemLp f 2 P :=
    (memLp_two_remField hT x v₀ v₁ m y).sub (memLp_two_remField hT x v₀ v₁ m z)
  have hF_mem (M : ℕ) : MemLp (F M) 2 P := by
    have hS (u : Sphere2) :
        MemLp (fun ω ↦ ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ u ω) 2 P :=
      memLp_finset_sum_wk _ fun ℓ _ ↦ memLp_two_sphericalLayerProj hT ℓ u
    exact ((hS y).sub (hS z)).sub (((memLp_two_gradPartial hT x ![v₀, v₁] _ 0).const_mul _).add
      ((memLp_two_gradPartial hT x ![v₀, v₁] _ 1).const_mul _))
  have hdiff_eq (M : ℕ) (ω : Ω) :
      f ω - F M ω = (T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) -
        (T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) := by
    dsimp [f, F, remField]; simp only [inner_sub_left]; ring
  have hdiff_le (M : ℕ) : ∫ ω, (f ω - F M ω) ^ 2 ∂P ≤
      2 * ∫ ω, (T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) ^ 2 ∂P +
      2 * ∫ ω, (T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) ^ 2 ∂P := by
    have hmy : MemLp (fun ω ↦ T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) 2 P :=
      (hT.memLp_two y).sub (memLp_finset_sum_wk _ fun ℓ _ ↦ memLp_two_sphericalLayerProj hT ℓ y)
    have hmz : MemLp (fun ω ↦ T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) 2 P :=
      (hT.memLp_two z).sub (memLp_finset_sum_wk _ fun ℓ _ ↦ memLp_two_sphericalLayerProj hT ℓ z)
    rw [show (fun ω ↦ (f ω - F M ω) ^ 2) = fun ω ↦
        ((T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) -
         (T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω)) ^ 2 from
        funext fun ω ↦ by rw [hdiff_eq M ω],
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hmy.integrable_sq.const_mul 2)
        (hmz.integrable_sq.const_mul 2)]
    exact integral_mono ((hf_mem.sub (hF_mem M)).integrable_sq.congr
        (.of_forall fun ω ↦ by dsimp; rw [hdiff_eq M ω]))
      ((hmy.integrable_sq.const_mul 2).add (hmz.integrable_sq.const_mul 2)) fun ω ↦ by
        nlinarith [sq_nonneg ((T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) +
          (T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω))]
  have hpt (M : ℕ) (ω : Ω) : f ω ^ 2 ≤ (1 + ε⁻¹) * (f ω - F M ω) ^ 2 + (1 + ε) * F M ω ^ 2 := by
    have hsq : 0 ≤ ε * ((f ω - F M ω) / ε - F M ω) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
    have hid : ε * ((f ω - F M ω) / ε - F M ω) ^ 2 =
        ((1 + ε⁻¹) * (f ω - F M ω) ^ 2 + (1 + ε) * F M ω ^ 2) - f ω ^ 2 := by
      field_simp [hε.ne']; ring
    linarith
  have hint_bd (M : ℕ) (hM : lilL m ≤ M) :
      ∫ ω, f ω ^ 2 ∂P ≤ (1 + ε⁻¹) *
        (2 * ∫ ω, (T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) ^ 2 ∂P +
         2 * ∫ ω, (T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) ^ 2 ∂P) +
        (1 + ε) * B := by
    have h1 := integral_mono hf_mem.integrable_sq
      (((hf_mem.sub (hF_mem M)).integrable_sq.const_mul (1 + ε⁻¹)).add
        ((hF_mem M).integrable_sq.const_mul (1 + ε))) (hpt M)
    dsimp only [Pi.add_apply] at h1
    rw [integral_add ((hf_mem.sub (hF_mem M)).integrable_sq.const_mul (1 + ε⁻¹))
      ((hF_mem M).integrable_sq.const_mul (1 + ε)), integral_const_mul, integral_const_mul] at h1
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hdiff_le M) (by positivity))
      (mul_le_mul_of_nonneg_left (hB_trunc M hM) (by positivity)))
  have hlim : Tendsto (fun M : ℕ ↦ (1 + ε⁻¹) *
      (2 * ∫ ω, (T y ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ y ω) ^ 2 ∂P +
       2 * ∫ ω, (T z ω - ∑ ℓ ∈ Finset.range (M + 1), sphericalLayerProj T ℓ z ω) ^ 2 ∂P) +
      (1 + ε) * B) atTop (𝓝 ((1 + ε) * B)) := by
    have hy_lim := (tendsto_l2_sum_sphericalLayerProj hT y).comp (tendsto_add_atTop_nat 1)
    have hz_lim := (tendsto_l2_sum_sphericalLayerProj hT z).comp (tendsto_add_atTop_nat 1)
    simpa using ((hy_lim.const_mul 2).add (hz_lim.const_mul 2)).const_mul (1 + ε⁻¹) |>.add
      tendsto_const_nhds
  have hfinal := ge_of_tendsto hlim (eventually_atTop.mpr ⟨lilL m, hint_bd⟩)
  have hεB : ε * B ≤ η := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

end Papers.arxiv_2508_08562
