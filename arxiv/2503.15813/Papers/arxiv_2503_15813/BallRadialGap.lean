module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2503_15813.TrialFunctions
public import Papers.arxiv_2503_15813.NeumannSpectrum

import PaperLib.Analysis.ODE.WeightedRadialRobin.Eigenvalues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Trial-Subspace Upper Bound and Radial Spectral Gap on Gaussian Balls

This module establishes the first two ingredients in the spectral identification of the Neumann
eigenvalues on an origin-centered Gaussian ball $B_R = \mathrm{ball}(0, R) \subset \mathbb{R}^m$
($1 \le m$, $0 < R$) under standard Lean axioms:

1. **$(m + 1)$-dimensional trial-subspace upper bound**: using $\mathrm{span}\{1, v_1, \dots, v_m\}$
   in `GaussianH1 m B_R`, $\mu_m(B_R) \le \mu_1^{\mathrm{ODE}}(B_R)$.
2. **Wronskian spectral gap against the second $\ell = 0$ radial Neumann mode**: the second radial
   Neumann eigenvalue $\tau_2$ of the $\ell = 0$ Gaussian Sturm–Liouville problem satisfies
   $\mu_1^{\mathrm{ODE}}(B_R) < \tau_2$, providing the radial Poincaré inequality on mean-zero
   spherical averages.

## Main declarations

* `Papers.arxiv_2503_15813.polarSphereConst`,
  `Papers.arxiv_2503_15813.setIntegral_gaussian_ball_radial`: polar radial integration on $B_R$.
* `Papers.arxiv_2503_15813.trial_ball_energy_and_norm_pos`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_ball_le_radialBallEig`: coordinate trial-function
  Rayleigh identity and upper bound $\mu_m(B_R) \le \mu_1^{\mathrm{ODE}}(B_R)$.
* `Papers.arxiv_2503_15813.exists_second_radial_robin_gaussian_gap`: Wronskian spectral gap
  $\mu_1^{\mathrm{ODE}}(B_R) < \tau_2$ and radial Poincaré bound for mean-zero $C^1([0, R])$
  functions.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 2, eqs. `(2.1)`–`(2.4)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module ODE ProbabilityTheory Set TauCeti
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Real
  Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Polar Integration and Upper Bound $\mu_m(B_R) \le \mu_1^{\mathrm{ODE}}(B_R)$ -/

section UpperBound

/-- Polar spherical normalization constant $(2\pi)^{-m/2}\,\sigma(\mathbb{S}^{m-1})$ for standard
Gaussian radial integrals on `ℝ^m`. -/
def polarSphereConst (m : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ) / 2) *
    (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ

/-- Definitional unfolding of `polarSphereConst`. -/
theorem polarSphereConst_def (m : ℕ) :
    polarSphereConst m =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ := by
  unfold polarSphereConst
  rfl

/-- Positivity of `polarSphereConst m` for $1 \le m$. -/
theorem polarSphereConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < polarSphereConst m := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  rw [polarSphereConst_def]
  positivity

/-- Polar integration formula for continuous radial integrands $x \mapsto f(\|x\|)$ on $B_R$. -/
theorem setIntegral_gaussian_ball_radial {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, f ‖x‖ ∂gaussianMeasure m =
      polarSphereConst m * ∫ r in (0 : ℝ)..R, f r * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  let c₁ : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2)
  have hcont_x : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦
      f ‖x‖ * gaussianDensityReal m x) (closedBall 0 R) := by
    refine (hf.comp continuous_norm.continuousOn fun x hx ↦ ?_).mul
      (continuous_gaussianDensityReal m).continuousOn
    exact ⟨norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦
      f ‖x‖ * gaussianDensityReal m x) (ball 0 R) volume :=
    (hcont_x.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [gaussianMeasure_eq_withDensity, restrict_withDensity measurableSet_ball,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianDensityReal m).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr1 : (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        (ENNReal.ofReal (gaussianDensityReal m x)).toReal • f ‖x‖) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, f ‖x‖ * gaussianDensityReal m x := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos m x).le, smul_eq_mul, mul_comm]
  rw [hcongr1, setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hcongr2 : (∫ s in Ioo (0 : ℝ) R, s ^ (m - 1) •
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          f ‖s • (θ : EuclideanSpace ℝ (Fin m))‖ *
            gaussianDensityReal m (s • (θ : EuclideanSpace ℝ (Fin m)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere) =
      ∫ s in Ioo (0 : ℝ) R,
        (c₁ * (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real Set.univ) *
          (f s * s ^ (m - 1) * Real.exp (-s ^ 2 / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsph : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        f ‖s • (θ : EuclideanSpace ℝ (Fin m))‖ *
          gaussianDensityReal m (s • (θ : EuclideanSpace ℝ (Fin m))) =
        f s * (c₁ * Real.exp (-s ^ 2 / 2)) := fun θ ↦ by
      have hn : ‖s • (θ : EuclideanSpace ℝ (Fin m))‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      rw [gaussianDensityReal_def, hn]
    simp_rw [hsph, integral_const, smul_eq_mul]
    dsimp only [c₁]
    ring
  rw [hcongr2, integral_const_mul, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo, polarSphereConst_def]

private lemma gaussianMeasure_singleton_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    gaussianMeasure m ({0} : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact gaussianMeasure_absolutelyContinuous_volume m (measure_singleton 0)

private lemma inner_lp_ball_eq_zero_of_coordNeg {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (i : Fin m)
    (u v : Lp E 2 ((gaussianMeasure m).restrict
      (⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin m)))))
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hae : (fun x ↦ ⟪u x, v x⟫_ℝ) =ᵐ[(gaussianMeasure m).restrict
      (⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin m)))] g)
    (hodd : ∀ x, g (coordNegEquiv m i x) = -g x) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [L2.inner_def, integral_congr_ae hae]
  have hTs : coordNegEquiv m i ⁻¹' ball (0 : EuclideanSpace ℝ (Fin m)) R =
      ball (0 : EuclideanSpace ℝ (Fin m)) R := by
    ext x
    simp
  have hinv := setIntegral_gaussian_comp_linearIsometryEquiv (coordNegEquiv m i)
    measurableSet_ball hTs g
  have hneg : ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
        g (coordNegEquiv m i x) ∂gaussianMeasure m =
      -(∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, g x ∂gaussianMeasure m) := by
    simp_rw [hodd]
    exact integral_neg _
  change ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, g x ∂gaussianMeasure m = 0
  linarith

/-- Each coordinate trial function $v_{e_i}$ on $B_R$ has zero Gaussian mean, i.e. is orthogonal
in $L^2(B_R, d\gamma_m)$ to the constant function `1`. -/
theorem inner_value_trial_const_one_eq_zero {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i : Fin m) :
    ⟪GaussianH1.value (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1)),
      GaussianH1.value (GaussianH1.const (1 : ℝ) :
        GaussianH1 m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩)⟫_ℝ = 0 := by
  refine inner_lp_ball_eq_zero_of_coordNeg R i _ _
    (trialFunVal m hm hR (EuclideanSpace.single i 1)) ?_
    (trialFunVal_coordNeg_self m hm hR i)
  filter_upwards [value_trialGaussianH1_ae m hm hR ⟨ball 0 R, isOpen_ball⟩
      (EuclideanSpace.single i 1),
    Lp.coeFn_const 2 ((gaussianMeasure m).restrict
      (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin m)))) (1 : ℝ)] with x hx1 hx2
  rw [hx1, GaussianH1.value_const, hx2, Function.const_apply, RCLike.inner_apply, conj_trivial,
    one_mul]

/-- Distinct coordinate trial functions $v_{e_i}, v_{e_j}$ ($i \ne j$) are orthogonal in
$L^2(B_R, d\gamma_m)$. -/
theorem inner_value_trial_ne_eq_zero {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {i j : Fin m} (hij : i ≠ j) :
    ⟪GaussianH1.value (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1)),
      GaussianH1.value (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩
        (EuclideanSpace.single j 1))⟫_ℝ = 0 := by
  refine inner_lp_ball_eq_zero_of_coordNeg R i _ _
    (fun x ↦ trialFunVal m hm hR (EuclideanSpace.single i 1) x *
      trialFunVal m hm hR (EuclideanSpace.single j 1) x) ?_ fun x ↦ by
    rw [trialFunVal_coordNeg_self, trialFunVal_coordNeg_ne m hm hR hij.symm, neg_mul]
  filter_upwards [value_trialGaussianH1_ae m hm hR ⟨ball 0 R, isOpen_ball⟩
      (EuclideanSpace.single i 1),
    value_trialGaussianH1_ae m hm hR ⟨ball 0 R, isOpen_ball⟩
      (EuclideanSpace.single j 1)] with x hxi hxj
  rw [hxi, hxj, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_gradient_trial_ne_eq_zero {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {i j : Fin m} (hij : i ≠ j) :
    ⟪GaussianH1.gradient (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1)),
      GaussianH1.gradient (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩
        (EuclideanSpace.single j 1))⟫_ℝ = 0 := by
  refine inner_lp_ball_eq_zero_of_coordNeg R i _ _
    (fun x ↦ ⟪trialGradVal m hm hR (EuclideanSpace.single i 1) x,
      trialGradVal m hm hR (EuclideanSpace.single j 1) x⟫_ℝ) ?_ fun x ↦ by
    rw [trialGradVal_coordNeg_self, trialGradVal_coordNeg_ne m hm hR hij.symm, inner_neg_left,
      (coordNegEquiv m i).inner_map_map]
  filter_upwards [gradient_trialGaussianH1_ae m hm hR ⟨ball 0 R, isOpen_ball⟩
      (EuclideanSpace.single i 1),
    gradient_trialGaussianH1_ae m hm hR ⟨ball 0 R, isOpen_ball⟩
      (EuclideanSpace.single j 1)] with x hxi hxj
  rw [hxi, hxj]

/-- All coordinate trial functions $v_{e_i}$ have equal $L^2(B_R, d\gamma_m)$ norm squared. -/
theorem norm_value_trial_sq_eq {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (i j : Fin m) :
    ‖GaussianH1.value (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1))‖ ^ 2 =
      ‖GaussianH1.value (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single j 1))‖ ^ 2 := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let μ := (gaussianMeasure m).restrict (B : Set (EuclideanSpace ℝ (Fin m)))
  let T := coordSwapEquiv m i j
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hae (k : Fin m) : (fun x ↦
        ‖GaussianH1.value (trialGaussianH1 m hm hR B (EuclideanSpace.single k 1)) x‖ ^ 2) =ᵐ[μ]
      fun x ↦ trialFunVal m hm hR (EuclideanSpace.single k 1) x ^ 2 := by
    filter_upwards [value_trialGaussianH1_ae m hm hR B (EuclideanSpace.single k 1)] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae (hae i), integral_congr_ae (hae j)]
  have hTs : T ⁻¹' (B : Set (EuclideanSpace ℝ (Fin m))) = B := by
    ext x
    simp [B, T]
  have hinv := setIntegral_gaussian_comp_linearIsometryEquiv T measurableSet_ball hTs
    (fun x ↦ trialFunVal m hm hR (EuclideanSpace.single j 1) x ^ 2)
  have hcongr : (fun x ↦ trialFunVal m hm hR (EuclideanSpace.single j 1) (T x) ^ 2) =
      fun x ↦ trialFunVal m hm hR (EuclideanSpace.single i 1) x ^ 2 :=
    funext fun x ↦ by dsimp only [T]; rw [trialFunVal_coordSwap]
  rw [hcongr] at hinv
  exact hinv

private lemma norm_gradient_trial_sq_eq {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (i j : Fin m) :
    ‖GaussianH1.gradient (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1))‖ ^ 2 =
      ‖GaussianH1.gradient (trialGaussianH1 m hm hR
        ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single j 1))‖ ^ 2 := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let μ := (gaussianMeasure m).restrict (B : Set (EuclideanSpace ℝ (Fin m)))
  let T := coordSwapEquiv m i j
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hae (k : Fin m) : (fun x ↦
        ‖GaussianH1.gradient (trialGaussianH1 m hm hR B (EuclideanSpace.single k 1)) x‖ ^ 2) =ᵐ[μ]
      fun x ↦ ‖trialGradVal m hm hR (EuclideanSpace.single k 1) x‖ ^ 2 := by
    filter_upwards [gradient_trialGaussianH1_ae m hm hR B (EuclideanSpace.single k 1)] with x hx
    rw [hx]
  rw [integral_congr_ae (hae i), integral_congr_ae (hae j)]
  have hTs : T ⁻¹' (B : Set (EuclideanSpace ℝ (Fin m))) = B := by
    ext x
    simp [B, T]
  have hinv := setIntegral_gaussian_comp_linearIsometryEquiv T measurableSet_ball hTs
    (fun x ↦ ‖trialGradVal m hm hR (EuclideanSpace.single j 1) x‖ ^ 2)
  have hcongr : (fun x ↦ ‖trialGradVal m hm hR (EuclideanSpace.single j 1) (T x)‖ ^ 2) =
      fun x ↦ ‖trialGradVal m hm hR (EuclideanSpace.single i 1) x‖ ^ 2 :=
    funext fun x ↦ by
      dsimp only [T]
      rw [trialGradVal_coordSwap, LinearIsometryEquiv.norm_map]
  rw [hcongr] at hinv
  exact hinv

/-- Each coordinate trial function $v_{e_i}$ on $B_R$ has strictly positive $L^2(B_R, d\gamma_m)$
norm and exact Rayleigh energy $\|\nabla v_{e_i}\|^2 = \mu_1^{\mathrm{ODE}}(B_R)\,\|v_{e_i}\|^2$. -/
theorem trial_ball_energy_and_norm_pos {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i : Fin m) :
    0 < ‖GaussianH1.value (trialGaussianH1 m hm hR
          ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1))‖ ^ 2 ∧
      ‖GaussianH1.gradient (trialGaussianH1 m hm hR
          ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ (EuclideanSpace.single i 1))‖ ^ 2 =
        radialBallEig m hm hR *
          ‖GaussianH1.value (trialGaussianH1 m hm hR
            ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩
            (EuclideanSpace.single i 1))‖ ^ 2 := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let μ := (gaussianMeasure m).restrict (B : Set (EuclideanSpace ℝ (Fin m)))
  let v : Fin m → GaussianH1 m B :=
    fun k ↦ trialGaussianH1 m hm hR B (EuclideanSpace.single k 1)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hint_val (k : Fin m) : Integrable (fun x ↦
      trialFunVal m hm hR (EuclideanSpace.single k 1) x ^ 2) μ := by
    refine Integrable.of_bound
      (((contDiff_one_trialFunVal m hm hR _).continuous.pow 2).aestronglyMeasurable)
      ((radialBallEigenfun m hm hR R * ‖EuclideanSpace.single k (1 : ℝ)‖) ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (mul_nonneg (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).le
        (norm_nonneg _)), abs_abs]
      exact norm_trialFunVal_le m hm hR _ x)
  have hint_grad (k : Fin m) : Integrable (fun x ↦
      ‖trialGradVal m hm hR (EuclideanSpace.single k 1) x‖ ^ 2) μ := by
    obtain ⟨C, hC⟩ := exists_bound_trialGradVal m hm hR (EuclideanSpace.single k 1)
    refine Integrable.of_bound
      (((continuous_trialGradVal m hm hR _).norm.pow 2).aestronglyMeasurable) (C ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have hval_sum : (m : ℝ) * ‖GaussianH1.value (v i)‖ ^ 2 =
      polarSphereConst m * ∫ r in (0 : ℝ)..R,
        radialBallEigenfun m hm hR r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
    have hsum_eq : ∑ k : Fin m, ‖GaussianH1.value (v k)‖ ^ 2 =
        (m : ℝ) * ‖GaussianH1.value (v i)‖ ^ 2 := by
      calc
        ∑ k : Fin m, ‖GaussianH1.value (v k)‖ ^ 2
          = ∑ _k : Fin m, ‖GaussianH1.value (v i)‖ ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ norm_value_trial_sq_eq hm hR k i
        _ = (m : ℝ) * ‖GaussianH1.value (v i)‖ ^ 2 := by simp
    rw [← hsum_eq]
    have hterm (k : Fin m) : ‖GaussianH1.value (v k)‖ ^ 2 =
        ∫ x in (B : Set (EuclideanSpace ℝ (Fin m))),
          trialFunVal m hm hR (EuclideanSpace.single k 1) x ^ 2 ∂gaussianMeasure m := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [value_trialGaussianH1_ae m hm hR B (EuclideanSpace.single k 1)] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    rw [← integral_finsetSum _ fun k _ ↦ hint_val k]
    have hpt : (fun x : EuclideanSpace ℝ (Fin m) ↦
          ∑ k : Fin m, trialFunVal m hm hR (EuclideanSpace.single k 1) x ^ 2) =
        fun x ↦ radialExtension m hm hR ‖x‖ ^ 2 := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp [radialExtension_of_le m hm hR hR.le]
      · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hcoord : ∀ k : Fin m,
            trialFunVal m hm hR (EuclideanSpace.single k 1) x ^ 2 =
              radialDivExtension m hm hR ‖x‖ ^ 2 * (x k) ^ 2 := fun k ↦ by
          simp only [trialFunVal_def, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
          ring
        simp_rw [hcoord, ← Finset.mul_sum]
        have hsum_sq : ∑ k : Fin m, (x k) ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        rw [hsum_sq, show radialDivExtension m hm hR ‖x‖ ^ 2 * ‖x‖ ^ 2 =
          (‖x‖ * radialDivExtension m hm hR ‖x‖) ^ 2 by ring,
          mul_radialDivExtension_eq m hm hR hr]
    rw [hpt]
    have hcongr : ∫ x in (B : Set (EuclideanSpace ℝ (Fin m))),
          radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          radialBallEigenfun m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [radialExtension_of_le m hm hR (mem_ball_zero_iff.1 hx).le]
    rw [hcongr]
    exact setIntegral_gaussian_ball_radial hm hR
      ((isWeightedRadialSol_radialBallEigenfun m hm hR).continuousOn.pow 2)
  have hgrad_sum : (m : ℝ) * ‖GaussianH1.gradient (v i)‖ ^ 2 =
      polarSphereConst m * ∫ r in (0 : ℝ)..R,
        (deriv (radialBallEigenfun m hm hR) r ^ 2 +
          (m - 1 : ℝ) / r ^ 2 * radialBallEigenfun m hm hR r ^ 2) *
          r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
    have hsum_eq : ∑ k : Fin m, ‖GaussianH1.gradient (v k)‖ ^ 2 =
        (m : ℝ) * ‖GaussianH1.gradient (v i)‖ ^ 2 := by
      calc
        ∑ k : Fin m, ‖GaussianH1.gradient (v k)‖ ^ 2
          = ∑ _k : Fin m, ‖GaussianH1.gradient (v i)‖ ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ norm_gradient_trial_sq_eq hm hR k i
        _ = (m : ℝ) * ‖GaussianH1.gradient (v i)‖ ^ 2 := by simp
    rw [← hsum_eq]
    have hterm (k : Fin m) : ‖GaussianH1.gradient (v k)‖ ^ 2 =
        ∫ x in (B : Set (EuclideanSpace ℝ (Fin m))),
          ‖trialGradVal m hm hR (EuclideanSpace.single k 1) x‖ ^ 2 ∂gaussianMeasure m := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [gradient_trialGaussianH1_ae m hm hR B (EuclideanSpace.single k 1)] with x hx
      rw [hx]
    simp_rw [hterm]
    rw [← integral_finsetSum _ fun k _ ↦ hint_grad k]
    let fGrad : ℝ → ℝ := fun r ↦
      deriv (radialBallEigenfun m hm hR) r ^ 2 +
        (m - 1 : ℝ) * radialBallEigenfunFactor m hm hR r ^ 2
    have hfGrad_cont : ContinuousOn fGrad (Icc 0 R) := by
      have hd_cont : Continuous (deriv (radialBallEigenfun m hm hR)) :=
        (contDiff_one_iff_deriv.1 (contDiff_one_radialBallEigenfun m hm hR)).2
      exact (hd_cont.continuousOn.pow 2).add
        (continuousOn_const.mul
          ((contDiff_one_radialBallEigenfunFactor m hm hR).continuous.pow 2).continuousOn)
    have hae_grad : (fun x : EuclideanSpace ℝ (Fin m) ↦
          ∑ k : Fin m, ‖trialGradVal m hm hR (EuclideanSpace.single k 1) x‖ ^ 2) =ᵐ[μ]
        fun x ↦ fGrad ‖x‖ := by
      have h0 : ({0} : Set (EuclideanSpace ℝ (Fin m)))ᶜ ∈ ae μ := by
        rw [mem_ae_iff, compl_compl]
        exact nonpos_iff_eq_zero.1
          ((Measure.restrict_apply_le _ _).trans (gaussianMeasure_singleton_zero_eq_zero hm).le)
      filter_upwards [h0, ae_restrict_mem measurableSet_ball] with x hx0 hxB
      have hx : x ≠ 0 := hx0
      have hxR : ‖x‖ ≤ R := (mem_ball_zero_iff.1 hxB).le
      have hsum_sq : ∑ k : Fin m, (x k) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      have hterm_k : ∀ k : Fin m,
          ‖trialGradVal m hm hR (EuclideanSpace.single k 1) x‖ ^ 2 =
            radialExtensionDeriv m hm hR ‖x‖ ^ 2 * ((x k) ^ 2 / ‖x‖ ^ 2) +
              radialDivExtension m hm hR ‖x‖ ^ 2 * (1 - (x k) ^ 2 / ‖x‖ ^ 2) := fun k ↦ by
        rw [norm_sq_trialGradVal_eq m hm hR _ hx]
        simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
        have hnorm1 : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by simp
        rw [hnorm1]
      have hsum_div : ∑ k : Fin m, (x k) ^ 2 / ‖x‖ ^ 2 = 1 := by
        rw [← Finset.sum_div, hsum_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))]
      have hsum_one_sub : ∑ k : Fin m, (1 - (x k) ^ 2 / ‖x‖ ^ 2) = (m - 1 : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hsum_div]
      simp_rw [hterm_k, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_div, hsum_one_sub,
        radialExtensionDeriv_of_le m hm hR hxR, radialDivExtension_of_le m hm hR hxR]
      dsimp only [fGrad]
      ring
    rw [integral_congr_ae hae_grad]
    change ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, fGrad ‖x‖ ∂gaussianMeasure m = _
    rw [setIntegral_gaussian_ball_radial hm hR hfGrad_cont]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hR.le] at hr
    have hr0 : r ≠ 0 := hr.1.ne'
    dsimp only [fGrad]
    rw [radialBallEigenfun_eq_mul_factor]
    field_simp [hr0]
  have hval_pos : 0 < ‖GaussianH1.value (v i)‖ ^ 2 := by
    have hprod_pos : 0 < (m : ℝ) * ‖GaussianH1.value (v i)‖ ^ 2 := by
      rw [hval_sum]
      exact mul_pos (polarSphereConst_pos hm) (integral_radialBallEigenfun_sq_pos m hm hR)
    exact pos_of_mul_pos_right hprod_pos hm_pos.le
  refine ⟨hval_pos, ?_⟩
  have hmul_eq : (m : ℝ) * ‖GaussianH1.gradient (v i)‖ ^ 2 =
      (m : ℝ) * (radialBallEig m hm hR * ‖GaussianH1.value (v i)‖ ^ 2) := by
    rw [hgrad_sum, integral_radialBallEigenfun_energy_eq m hm hR, ← mul_assoc,
      mul_comm (polarSphereConst m), mul_assoc, ← hval_sum]
    ring
  exact mul_left_cancel₀ hm_ne hmul_eq

/-- Upper bound $\mu_m(B_R) \le \mu_1^{\mathrm{ODE}}(B_R)$ via the $(m + 1)$-dimensional trial
subspace $\mathrm{span}\{1, v_1, \dots, v_m\} \subset H^1(B_R, d\gamma_m)$. -/
theorem neumannEigenvalue_ball_le_radialBallEig (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ m ≤
      radialBallEig m hm hR := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let e : Option (Fin m) → GaussianH1 m B
    | none => GaussianH1.const 1
    | some i => trialGaussianH1 m hm hR B (EuclideanSpace.single i 1)
  have he_val_ne : ∀ a : Option (Fin m), GaussianH1.value (e a) ≠ 0 := by
    rintro (_ | i) h0
    · have hpos := norm_value_const_one_pos (Ω := B) ⟨0, mem_ball_self hR⟩
      rw [show (GaussianH1.const (1 : ℝ) : GaussianH1 m B) = e none from rfl, h0, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    · have hpos := (trial_ball_energy_and_norm_pos hm hR i).1
      change 0 < ‖GaussianH1.value (e (some i))‖ ^ 2 at hpos
      rw [h0, norm_zero, zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
  have he_val_orth : Pairwise fun a b ↦
      ⟪GaussianH1.value (e a), GaussianH1.value (e b)⟫_ℝ = 0 := by
    rintro (_ | i) (_ | j) hab
    · exact (hab rfl).elim
    · rw [real_inner_comm]
      exact inner_value_trial_const_one_eq_zero hm hR j
    · exact inner_value_trial_const_one_eq_zero hm hR i
    · exact inner_value_trial_ne_eq_zero hm hR (fun h ↦ hab (congrArg some h))
  have he_grad_orth : Pairwise fun a b ↦
      ⟪GaussianH1.gradient (e a), GaussianH1.gradient (e b)⟫_ℝ = 0 := by
    rintro (_ | i) (_ | j) hab
    · exact (hab rfl).elim
    · simp [e, GaussianH1.gradient_const]
    · simp [e, GaussianH1.gradient_const]
    · exact inner_gradient_trial_ne_eq_zero hm hR (fun h ↦ hab (congrArg some h))
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hinner : ⟪GaussianH1.value (∑ b : Option (Fin m), c b • e b),
        GaussianH1.value (e a)⟫_ℝ = 0 := by
      rw [hc, ← GaussianH1.valueL_apply, map_zero, inner_zero_left]
    rw [← GaussianH1.valueL_apply, map_sum, sum_inner] at hinner
    have hsum : (∑ b : Option (Fin m),
          ⟪GaussianH1.valueL m B (c b • e b), GaussianH1.value (e a)⟫_ℝ) =
        c a * ‖GaussianH1.value (e a)‖ ^ 2 := by
      rw [Finset.sum_eq_single a]
      · rw [map_smul, GaussianH1.valueL_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
      · intro b _ hba
        rw [map_smul, GaussianH1.valueL_apply, real_inner_smul_left, he_val_orth hba, mul_zero]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hsum, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hinner
    exact hinner.resolve_right (he_val_ne a)
  let W : Submodule ℝ (GaussianH1 m B) := Submodule.span ℝ (Set.range e)
  have : Module.Finite ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have hdim : Module.finrank ℝ W = m + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_fin]
  refine neumannEigenvalue_le_of_finrank (W := W) hdim fun u hu _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  have hgrad_pyth : ‖GaussianH1.gradient (∑ a : Option (Fin m), c a • e a)‖ ^ 2 =
      ∑ a : Option (Fin m), c a ^ 2 * ‖GaussianH1.gradient (e a)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← GaussianH1.gradientL_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [map_smul, GaussianH1.gradientL_apply, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    · intro b _ hba
      simp only [map_smul, GaussianH1.gradientL_apply, real_inner_smul_left, real_inner_smul_right,
        he_grad_orth hba.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hval_pyth : ‖GaussianH1.value (∑ a : Option (Fin m), c a • e a)‖ ^ 2 =
      ∑ a : Option (Fin m), c a ^ 2 * ‖GaussianH1.value (e a)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← GaussianH1.valueL_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [map_smul, GaussianH1.valueL_apply, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    · intro b _ hba
      simp only [map_smul, GaussianH1.valueL_apply, real_inner_smul_left, real_inner_smul_right,
        he_val_orth hba.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hgrad_pyth, hval_pyth, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases a with _ | i
  · dsimp only [e]
    rw [GaussianH1.gradient_const, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (zero_le_one.trans (one_lt_radialBallEig m hm hR).le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [(trial_ball_energy_and_norm_pos hm hR i).2]
    exact le_of_eq (by ring)

end UpperBound

/-! ### 2. Wronskian Spectral Gap $\mu_1^{\mathrm{ODE}}(B_R) < \tau_2$ for the Second $\ell = 0$
Mode -/

section SecondRadialModeGap

private lemma integral_neg_of_nonpos_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_np : ∀ r ∈ Icc a b, f r ≤ 0)
    (x : ℝ) (hx : x ∈ Icc a b) (hx_neg : f x < 0) :
    ∫ r in a..b, f r < 0 := by
  have hpos : 0 < ∫ r in a..b, -f r := by
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1
        ((hf_cont.neg x hx).eventually (Ioi_mem_nhds (half_lt_self (neg_pos.2 hx_neg)))))
    let c : ℝ := max a (x - ε / 2)
    let d : ℝ := min b (x + ε / 2)
    have hcd : c < d := by
      dsimp only [c, d]
      exact max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
    have hc_ge : a ≤ c := le_max_left _ _
    have hd_le : d ≤ b := min_le_left _ _
    have hi1 : IntervalIntegrable (fun s ↦ -f s) volume a c :=
      (hf_cont.neg.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
    have hi2 : IntervalIntegrable (fun s ↦ -f s) volume c d :=
      (hf_cont.neg.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
    have hi3 : IntervalIntegrable (fun s ↦ -f s) volume d b :=
      (hf_cont.neg.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
    have hpos_cd : 0 < ∫ s in c..d, -f s := by
      have hle := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hi2
        fun s hs ↦ by
          have hdist : dist s x < ε := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hs.1, le_max_right a (x - ε / 2)],
              by linarith [hs.2, min_le_right b (x + ε / 2)]⟩
          exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      exact (mul_pos (sub_pos.2 hcd) (half_pos (neg_pos.2 hx_neg))).trans_le hle
    have hnn1 : 0 ≤ ∫ s in a..c, -f s :=
      intervalIntegral.integral_nonneg hc_ge fun s hs ↦
        neg_nonneg.2 (hf_np s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩)
    have hnn3 : 0 ≤ ∫ s in d..b, -f s :=
      intervalIntegral.integral_nonneg hd_le fun s hs ↦
        neg_nonneg.2 (hf_np s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩)
    have hsum : (∫ s in a..c, -f s) + (∫ s in c..d, -f s) + ∫ s in d..b, -f s =
        ∫ s in a..b, -f s := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    linarith
  rw [intervalIntegral.integral_neg] at hpos
  linarith

/-- **Wronskian spectral gap against the second $\ell = 0$ radial Neumann mode**: there exists a
second radial Neumann eigenvalue $\tau_2 > \mu_1^{\mathrm{ODE}}(B_R)$ such that every
$v \in C^1([0, R])$ satisfying $\int_0^R v(r) r^{m-1} e^{-r^2/2}\,dr = 0$ obeys
$\tau_2 \int_0^R v(r)^2 r^{m-1} e^{-r^2/2}\,dr \le \int_0^R v'(r)^2 r^{m-1} e^{-r^2/2}\,dr$. -/
theorem exists_second_radial_robin_gaussian_gap (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∃ τ₂ : ℝ, radialBallEig m hm hR < τ₂ ∧
      ∀ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Icc 0 R) →
        (∫ r in (0 : ℝ)..R, v r * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) = 0) →
        τ₂ * ∫ r in (0 : ℝ)..R, v r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) ≤
          ∫ r in (0 : ℝ)..R,
            derivWithin v (Icc 0 R) r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
  let hh := contDiffOn_gaussianWeight R
  set τ₁ := weightedRadialRobinFirstEig m 0 hm hR hh 0
  set w₁ := weightedRadialShoot m 0 hm hR hh τ₁
  have hu₀ : IsWeightedRadialSol m 0 gaussianWeight 0 R (fun _ ↦ 1) := by
    refine ⟨contDiffOn_const, continuousOn_const, ?_, fun r _ ↦ ?_⟩
    · have hdz : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun _ ↦ deriv_const _ _
      rw [hdz]
      exact continuousOn_const
    · have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) r = 0 := deriv_const r 1
      have hd2 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) r = 0 := by
        have hdz : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun _ ↦ deriv_const _ _
        rw [hdz]
        exact deriv_const r 0
      rw [hd1, hd2]
      simp
  have hτ₁_eq : τ₁ = 0 :=
    (weightedRadialRobinFirstEig_unique m 0 hm hR hh 0 hu₀ (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ deriv_const 0 1) (fun h1 ↦ by omega) (by simp [deriv_const])).symm
  have hw₁_eq : ∀ r ∈ Icc 0 R, w₁ r = 1 := by
    intro r hr
    have hmul := eq_mul_weightedRadialShoot_zero m hm hR hh (hτ₁_eq.symm ▸ hu₀)
      (fun _ ↦ deriv_const 0 1) r hr
    simpa [w₁] using hmul.symm
  obtain ⟨τ₂, f, a, hτ₁_lt, ha, hf_sol, hf0, hdf0, hdfR, hf_pos, hfa, hf_neg, _, _, hpicone⟩ :=
    exists_second_radial_robin_sol m hm hR hh 0
  have hτ₂_pos : 0 < τ₂ := by linarith
  have hdfR0 : deriv f R = 0 := by linarith
  have hdf_neg : ∀ r ∈ Ioo 0 R, deriv f r < 0 := by
    let P : ℝ → ℝ := fun s ↦ s ^ (m - 1) * Real.exp (-s ^ 2 / 2) * deriv f s
    have hP_cont : ContinuousOn P (Icc 0 R) :=
      ((continuous_pow (m - 1)).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hh.continuousOn))).mul hf_sol.continuousOn_deriv
    have hP_deriv : ∀ s ∈ Ioo 0 R,
        HasDerivAt P (-τ₂ * s ^ (m - 1) * Real.exp (-s ^ 2 / 2) * f s) s := fun s hs ↦ by
      have hd := hf_sol.hasDerivAt_divergence hm hh hs
      simpa [P, gaussianWeight_apply] using hd
    have hP0 : P 0 = 0 := by
      dsimp only [P]
      rw [hdf0, mul_zero]
    have hPR : P R = 0 := by
      dsimp only [P]
      rw [hdfR0, mul_zero]
    have hP_anti : StrictAntiOn P (Icc 0 a) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 a)
        (hP_cont.mono (Icc_subset_Icc_right ha.2.le)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hP_deriv s ⟨hs.1, hs.2.trans ha.2⟩).deriv]
      have hpos_s : 0 < τ₂ * s ^ (m - 1) * Real.exp (-s ^ 2 / 2) * f s :=
        mul_pos (mul_pos (mul_pos hτ₂_pos (pow_pos hs.1 _)) (Real.exp_pos _))
          (hf_pos s ⟨hs.1.le, hs.2⟩)
      linarith
    have hP_mono : StrictMonoOn P (Icc a R) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a R)
        (hP_cont.mono (Icc_subset_Icc_left ha.1.le)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hP_deriv s ⟨ha.1.trans hs.1, hs.2⟩).deriv]
      have hneg_s : τ₂ * s ^ (m - 1) * Real.exp (-s ^ 2 / 2) * f s < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos hτ₂_pos (pow_pos (ha.1.trans hs.1) _))
          (Real.exp_pos _)) (hf_neg s ⟨hs.1, hs.2.le⟩)
      linarith
    intro r hr
    have hPr_neg : P r < 0 := by
      rcases le_or_gt r a with hra | hra
      · rw [← hP0]
        exact hP_anti ⟨le_rfl, ha.1.le⟩ ⟨hr.1.le, hra⟩ hr.1
      · rw [← hPR]
        exact hP_mono ⟨hra.le, hr.2.le⟩ ⟨ha.2.le, le_rfl⟩ hr.2
    have hwt_pos : 0 < r ^ (m - 1) * Real.exp (-r ^ 2 / 2) :=
      mul_pos (pow_pos hr.1 _) (Real.exp_pos _)
    by_contra! hnn
    have : 0 ≤ P r := mul_nonneg hwt_pos.le hnn
    linarith
  have hμ_lt : radialBallEig m hm hR < τ₂ := by
    set g := radialBallEigenfun m hm hR
    set y := radialBallEigenfunFactor m hm hR
    set μ := radialBallEig m hm hR
    have hg_sol := isWeightedRadialSol_radialBallEigenfun m hm hR
    have hg_c1 := contDiff_one_radialBallEigenfun m hm hR
    have hy_c1 := contDiff_one_radialBallEigenfunFactor m hm hR
    let A : ℝ → ℝ := fun r ↦ ((m - 1 : ℝ) / r - r) * deriv f r + τ₂ * f r
    have hf_d2 : ∀ r ∈ Ioo 0 R, deriv (deriv f) r = -A r := fun r hr ↦ by
      have hode := hf_sol.ode_eq hr
      rw [deriv_gaussianWeight] at hode
      dsimp only [A]
      simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero] at hode
      linarith
    have hg_d2 : ∀ r ∈ Ioo 0 R,
        deriv (deriv g) r =
          -((m - 1 : ℝ) / r - r) * deriv g r - (μ - (m - 1 : ℝ) / r ^ 2) * g r :=
      fun r hr ↦ by
        have hode := radialBallEigenfun_ode_eq m hm hR hr
        dsimp only [g, μ] at hode ⊢
        linarith
    let W : ℝ → ℝ :=
      fun r ↦ r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * (deriv g r * deriv f r + g r * A r)
    have hW_deriv : ∀ r ∈ Ioo 0 R,
        HasDerivAt W
          (((τ₂ - 1) - μ) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r) r := by
      intro r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      have hwt : HasDerivAt (fun s : ℝ ↦ s ^ (m - 1) * Real.exp (-s ^ 2 / 2))
          (((m - 1 : ℝ) / r - r) * (r ^ (m - 1) * Real.exp (-r ^ 2 / 2))) r := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
            ((-r) * Real.exp (-r ^ 2 / 2)) r := by
          have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-r) r := by
            simpa using (hasDerivAt_pow 2 r).neg.div_const 2 |>.congr_deriv (by ring)
          exact h1.exp.congr_deriv (by ring)
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (m - 1))
            (((m - 1 : ℝ) / r) * r ^ (m - 1)) r := by
          rcases eq_or_lt_of_le hm with rfl | hm2
          · simpa using hasDerivAt_const r (1 : ℝ)
          · have h1 := hasDerivAt_pow (m - 1) r
            refine h1.congr_deriv ?_
            have hm_cast : (((m - 1 : ℕ) : ℝ)) = (m - 1 : ℝ) := by
              rw [Nat.cast_sub hm, Nat.cast_one]
            have hpow_eq : r ^ (m - 1 - 1) * r = r ^ (m - 1) := by
              rw [← pow_succ]
              congr 1
              omega
            rw [hm_cast]
            field_simp [hr0]
            rw [mul_assoc, hpow_eq]
        refine (hpow.mul hexp).congr_deriv ?_
        ring
      have hdg : HasDerivAt (deriv g) (deriv (deriv g) r) r := hg_sol.hasDerivAt_deriv hr
      have hdf : HasDerivAt (deriv f) (-A r) r := by
        rw [← hf_d2 r hr]
        exact hf_sol.hasDerivAt_deriv hr
      have hg : HasDerivAt g (deriv g r) r := hg_sol.hasDerivAt_left hr
      have hA : HasDerivAt A
          ((-(m - 1 : ℝ) / r ^ 2 - 1) * deriv f r + ((m - 1 : ℝ) / r - r) * (-A r) +
            τ₂ * deriv f r) r := by
        have hc : HasDerivAt (fun s : ℝ ↦ (m - 1 : ℝ) / s - s)
            (-(m - 1 : ℝ) / r ^ 2 - 1) r := by
          have h1 := ((hasDerivAt_const r (m - 1 : ℝ)).div (hasDerivAt_id' r) hr0).sub
            (hasDerivAt_id' r)
          refine h1.congr_deriv ?_
          ring
        exact (hc.mul hdf).add ((hf_sol.hasDerivAt_left hr).const_mul τ₂)
      refine (hwt.mul ((hdg.mul hdf).add (hg.mul hA))).congr_deriv ?_
      rw [hg_d2 r hr]
      dsimp only [A, Pi.add_apply, Pi.mul_apply]
      field_simp [hr0]
      ring
    let ψ : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (-r ^ 2 / 2) *
      (deriv g r * deriv f r + ((m - 1 : ℝ) * y r - r * g r) * deriv f r + τ₂ * g r * f r)
    have hW_eq_ψ : ∀ r : ℝ, 0 < r → W r = ψ r := fun r hr ↦ by
      dsimp only [W, ψ, A]
      have hgy : g r = r * y r := radialBallEigenfun_eq_mul_factor m hm hR r
      have hterm : g r * (((m - 1 : ℝ) / r - r) * deriv f r + τ₂ * f r) =
          ((m - 1 : ℝ) * y r - r * g r) * deriv f r + τ₂ * g r * f r := by
        rw [hgy]
        field_simp [hr.ne']
      rw [hterm]
      ring
    have hψ_cont : ContinuousOn ψ (Icc 0 R) := by
      have hdg_cont : Continuous (deriv g) := (contDiff_one_iff_deriv.1 hg_c1).2
      exact ((continuous_pow (m - 1)).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn hh.continuousOn)).mul
        (((hdg_cont.continuousOn.mul hf_sol.continuousOn_deriv).add
          (((continuousOn_const.mul hy_c1.continuous.continuousOn).sub
            (continuous_id.continuousOn.mul hg_c1.continuous.continuousOn)).mul
            hf_sol.continuousOn_deriv)).add
          ((continuousOn_const.mul hg_c1.continuous.continuousOn).mul hf_sol.continuousOn))
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ, g]
      rw [hdf0, radialBallEigenfun_zero]
      ring
    have hWR : W R < 0 := by
      dsimp only [W, A, g]
      rw [deriv_radialBallEigenfun_right, hdfR0]
      have hR_pos : 0 < R ^ (m - 1) * Real.exp (-R ^ 2 / 2) :=
        mul_pos (pow_pos hR _) (Real.exp_pos _)
      have hgR : 0 < radialBallEigenfun m hm hR R :=
        radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩
      have hfR : f R < 0 := hf_neg R ⟨ha.2, le_rfl⟩
      have hprod : τ₂ * radialBallEigenfun m hm hR R * f R < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hτ₂_pos hgR) hfR
      calc
        R ^ (m - 1) * Real.exp (-R ^ 2 / 2) *
            (0 * 0 + radialBallEigenfun m hm hR R * (((m - 1 : ℝ) / R - R) * 0 + τ₂ * f R))
          = (R ^ (m - 1) * Real.exp (-R ^ 2 / 2)) *
              (τ₂ * radialBallEigenfun m hm hR R * f R) := by
              ring
        _ < 0 := mul_neg_of_pos_of_neg hR_pos hprod
    have hψR : ψ R < 0 := by rwa [← hW_eq_ψ R hR]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1
        ((hψ_cont 0 ⟨le_rfl, hR.le⟩).eventually
          (Ioi_mem_nhds (show ψ R / 2 < ψ 0 by linarith [hψ0, hψR]))))
    let ε : ℝ := min (R / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hR) (half_pos hδ_pos)
    have hε_lt : ε < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    have hψε : ψ R / 2 < ψ ε := by
      have hdist : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
      exact hδ hdist ⟨hε_pos.le, hε_lt.le⟩
    have hWε : W R / 2 < W ε := by
      rw [hW_eq_ψ ε hε_pos, hW_eq_ψ R hR]
      exact hψε
    have hW_cont : ContinuousOn W (Icc ε R) :=
      (hψ_cont.mono (Icc_subset_Icc_left hε_pos.le)).congr fun r hr ↦
        hW_eq_ψ r (hε_pos.trans_le hr.1)
    have hint_cont : ContinuousOn (fun r ↦
        ((τ₂ - 1) - μ) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r) (Icc ε R) :=
      ((((continuousOn_const.mul (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn
          (hh.continuousOn.mono (Icc_subset_Icc_left hε_pos.le)))).mul
        (hg_c1.continuous.continuousOn)).mul
        (hf_sol.continuousOn_deriv.mono (Icc_subset_Icc_left hε_pos.le)))
    have hftc : W R - W ε = ∫ r in ε..R,
        ((τ₂ - 1) - μ) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε_lt.le hW_cont
        (fun r hr ↦ hW_deriv r ⟨hε_pos.trans hr.1, hr.2⟩)
        (hint_cont.intervalIntegrable_of_Icc hε_lt.le)).symm
    have hconst : (∫ r in ε..R,
          ((τ₂ - 1) - μ) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r) =
        ((τ₂ - 1) - μ) *
          ∫ r in ε..R, r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    have hint_neg : ∫ r in ε..R, r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r < 0 := by
      have hcont : ContinuousOn (fun r ↦ r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r)
          (Icc ε R) :=
        (((continuous_pow (m - 1)).continuousOn.mul
          (Real.continuous_exp.comp_continuousOn
            (hh.continuousOn.mono (Icc_subset_Icc_left hε_pos.le)))).mul
          hg_c1.continuous.continuousOn).mul
          (hf_sol.continuousOn_deriv.mono (Icc_subset_Icc_left hε_pos.le))
      have hnp : ∀ r ∈ Icc ε R,
          r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r ≤ 0 := by
        intro r hr
        have hpos1 : 0 < r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r :=
          mul_pos (mul_pos (pow_pos (hε_pos.trans_le hr.1) _) (Real.exp_pos _))
            (radialBallEigenfun_pos m hm hR r ⟨hε_pos.trans_le hr.1, hr.2⟩)
        have hle : deriv f r ≤ 0 := by
          rcases lt_or_eq_of_le hr.2 with hrR | rfl
          · exact (hdf_neg r ⟨hε_pos.trans_le hr.1, hrR⟩).le
          · exact hdfR0.le
        exact mul_nonpos_of_nonneg_of_nonpos hpos1.le hle
      let mid : ℝ := (ε + R) / 2
      have hmid_pos : 0 < mid := by dsimp only [mid]; linarith
      have hmid_lt : mid < R := by dsimp only [mid]; linarith
      have hmid : mid ∈ Icc ε R := ⟨by dsimp only [mid]; linarith, hmid_lt.le⟩
      have hmid_neg : mid ^ (m - 1) * Real.exp (-mid ^ 2 / 2) * g mid * deriv f mid < 0 :=
        mul_neg_of_pos_of_neg
          (mul_pos (mul_pos (pow_pos hmid_pos _) (Real.exp_pos _))
            (radialBallEigenfun_pos m hm hR mid ⟨hmid_pos, hmid_lt.le⟩))
          (hdf_neg mid ⟨hmid_pos, hmid_lt⟩)
      exact integral_neg_of_nonpos_continuousOn hε_lt hcont hnp mid hmid hmid_neg
    have hprod_neg : ((τ₂ - 1) - μ) *
        ∫ r in ε..R, r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r < 0 := by
      rw [← hconst, ← hftc]
      linarith
    have hsub_pos : 0 < (τ₂ - 1) - μ := by
      by_contra! hle
      have : 0 ≤ ((τ₂ - 1) - μ) *
          ∫ r in ε..R, r ^ (m - 1) * Real.exp (-r ^ 2 / 2) * g r * deriv f r :=
        mul_nonneg_of_nonpos_of_nonpos hle hint_neg.le
      linarith
    linarith
  refine ⟨τ₂, hμ_lt, fun v hv horth ↦ ?_⟩
  have horth' : ∫ r in (0 : ℝ)..R, v r * w₁ r * r ^ (m - 1) * Real.exp (gaussianWeight r) = 0 := by
    have hcongr : (∫ r in (0 : ℝ)..R, v r * w₁ r * r ^ (m - 1) * Real.exp (gaussianWeight r)) =
        ∫ r in (0 : ℝ)..R, v r * r ^ (m - 1) * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [hw₁_eq r hr, gaussianWeight_apply, mul_one]
    rwa [hcongr]
  have hpic := hpicone v hv horth'
  simp only [zero_mul, add_zero, gaussianWeight_apply] at hpic
  exact hpic

end SecondRadialModeGap

end Papers.arxiv_2503_15813

end
