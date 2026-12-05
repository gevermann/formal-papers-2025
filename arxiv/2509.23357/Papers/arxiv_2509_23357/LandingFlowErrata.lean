module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.LandingFlow

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Errata Counterexamples for Positive-Noise ($\sigma > 0$) Denoising Landing Flow

Formalizes two $\mathbb{S}^1$ counterexamples refuting the paper's $\tau_0$ factor-of-$1/2$ and
non-gradient accumulation-point claims in Section 4 Theorem 3 (`thm:flowSigmaPositive`,
`iclr2026_conference_camera.tex:565-581`, proof lines 2289–2351) of `arXiv:2509.23357v2`, inside
`namespace Papers.«arxiv-2509.23357»`:

- `erratum_flowSigmaPositive_tau0_half`: explicit $\mathbb{S}^1$ counterexample to the paper's
  $\frac{1}{2}(C/\eta + 1)\epsilon$ tube threshold.
- `erratum_flowSigmaPositive_nonGradient_periodicOrbit`: explicit $C^\infty$ periodic orbit on
  $\mathbb{S}^1$ refuting the non-gradient barrier argument in Appendix F.4 lines 2341–2351.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

noncomputable section

local notation "Euc" => EuclideanSpace ℝ

/-! ### 3. Erratum Counterexample 1: Factor-of-1/2 Error in $\tau_0$ -/

/-- $\mathbb{S}^1$ counterexample refuting the paper's $\tau_0 = \frac{1}{2}(C/\eta + 1)\epsilon$
bound in Theorem 3 (`thm:flowSigmaPositive`, line 573, and Appendix F.4 line 2326): with
$\tau = 1/2$, $\eta = 1$, $\epsilon = 1/4$, $f \equiv 0$ ($C = L = 0$), and $s(x) = \|x\|^{-1} x +
\frac{1}{4} e_1$, `ProjUniformApprox unitCircle (1/2) (1/4) s` and $\epsilon \le \min\{\tau,
2\tau / (1 + C/\eta)\}$ hold, yet the stationary point $x_* = \frac{5}{4} e_1 \in
\mathcal{T}(1/2)$ satisfies $\mathrm{dist}_{\mathbb{S}^1}(x_*) = 1/4 > 1/8 =
\frac{1}{2}(C/\eta + 1)\epsilon$. -/
theorem erratum_flowSigmaPositive_tau0_half :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (‖x‖⁻¹ • x) + (1 / 4 : ℝ) • unitCircleBase
    let xStar : EuclideanSpace ℝ (Fin 2) := (5 / 4 : ℝ) • unitCircleBase
    ProjUniformApprox unitCircle (1 / 2 : ℝ) (1 / 4 : ℝ) s ∧
    (1 / 4 : ℝ) ≤ min (1 / 2 : ℝ) (2 * (1 / 2 : ℝ) / (1 + 0 / 1)) ∧
    xStar ∈ tubularNhbd unitCircle (1 / 2 : ℝ) ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ xStar) (landingField s f 1 xStar) t) ∧
    MapClusterPt xStar atTop (fun _ : ℝ ↦ xStar) ∧
    (1 / 2 : ℝ) * (0 / 1 + 1) * (1 / 4 : ℝ) < Metric.infDist xStar unitCircle := by
  intro f s xStar
  have hreach : ENNReal.ofReal (1 / 2 : ℝ) ≤ Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hne0_of_tub : ∀ y ∈ tubularNhbd unitCircle (1 / 2 : ℝ), y ≠ 0 := by
    intro y hy h0; subst h0
    have hlt := (mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty).mp hy
    have hge1 : 1 ≤ Metric.infDist (0 : Euc (Fin 2)) unitCircle := by
      obtain ⟨p, hp, hdist⟩ := isClosed_unitCircle.exists_infDist_eq_dist unitCircle_nonempty 0
      rw [dist_zero_left, show ‖p‖ = 1 from by simpa [unitCircle_def] using hp] at hdist
      linarith
    linarith
  have hs_eq_on : Set.EqOn s
      (fun y ↦ Metric.nearestPointProj unitCircle y + (1 / 4 : ℝ) • unitCircleBase)
      (tubularNhbd unitCircle (1 / 2 : ℝ)) := fun y hy ↦ by
    dsimp [s]; rw [nearestPointProj_unitCircle (hne0_of_tub y hy)]
  have happrox : ProjUniformApprox unitCircle (1 / 2 : ℝ) (1 / 4 : ℝ) s := by
    intro y hy; refine ⟨?_, ?_⟩
    · rw [hs_eq_on hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_unitCircleBase, mul_one]
    · have hev : s =ᶠ[𝓝 y]
          fun z ↦ Metric.nearestPointProj unitCircle z + (1 / 4 : ℝ) • unitCircleBase :=
        Filter.Eventually.mono ((isOpen_tubularNhbd unitCircle (1 / 2 : ℝ)).mem_nhds hy)
          fun z hz ↦ hs_eq_on hz
      have hπ_diff : DifferentiableAt ℝ (Metric.nearestPointProj unitCircle) y := by
        obtain ⟨_, _, hUC⟩ := unitCircle_inManifold
        exact (contDiffAt_nearestPointProj hUC le_rfl
          (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty hreach hy)
          ).differentiableAt (by simp)
      have hfd : fderiv ℝ s y = projJacobian unitCircle y := by
        rw [hev.fderiv_eq, (hπ_diff.hasFDerivAt.add_const _).fderiv, projJacobian_def]
      rw [hfd, sub_self, norm_zero]; norm_num
  have hxStar_norm : ‖xStar‖ = 5 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one]
  have hxStar_ne0 : xStar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hxStar_norm; norm_num at hxStar_norm
  have hπxStar : Metric.nearestPointProj unitCircle xStar = unitCircleBase := by
    rw [nearestPointProj_unitCircle hxStar_ne0,
      hxStar_norm]; dsimp [xStar]; rw [smul_smul]; norm_num
  have hxStar_tub : xStar ∈ tubularNhbd unitCircle (1 / 2 : ℝ) := by
    rw [tubularNhbd_eq_biUnion_ball, mem_iUnion₂]
    refine ⟨unitCircleBase, unitCircleBase_mem_unitCircle, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm,
      show xStar - unitCircleBase = (1 / 4 : ℝ) • unitCircleBase by dsimp [xStar]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one]; norm_num
  have hsxStar : s xStar = xStar := by
    rw [hs_eq_on hxStar_tub]; dsimp only; rw [hπxStar]; dsimp [xStar]; module
  have hV0 : landingField s f 1 xStar = 0 := by
    have hgrad0 : ∇ f (s xStar) = 0 :=
      (hasGradientAt_iff_hasFDerivAt.mpr
        (by simpa using hasFDerivAt_const (0 : ℝ) (s xStar))).gradient
    rw [landingField_def, hgrad0, map_zero, neg_zero, hsxStar, sub_self, smul_zero, add_zero]
  have hinf_xStar : Metric.infDist xStar unitCircle = 1 / 4 := by
    have hx_unp :=
      tubularNhbd_subset_unpSet unitCircle_nonempty isClosed_unitCircle hreach hxStar_tub
    rw [← Metric.dist_nearestPointProj_of_mem_unpSet hx_unp, hπxStar, dist_eq_norm,
      show xStar - unitCircleBase = (1 / 4 : ℝ) • unitCircleBase by dsimp [xStar]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitCircleBase, mul_one]
  refine ⟨happrox, by norm_num, hxStar_tub,
    fun t ↦ by rw [hV0]; exact hasDerivAt_const t xStar,
    tendsto_const_nhds.mapClusterPt, ?_⟩
  rw [hinf_xStar]; norm_num

/-! ### 4. Erratum Counterexample 2: Non-Gradient $s$ Periodic Orbit on $\mathbb{S}^1$ -/

private def rot90 : Euc (Fin 2) →L[ℝ] Euc (Fin 2) :=
  ({ toFun := fun v ↦ !₂[-v 1, v 0]
     map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
     map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp } :
    Euc (Fin 2) →ₗ[ℝ] Euc (Fin 2)).toContinuousLinearMap

private lemma rot90_apply (v : Euc (Fin 2)) : rot90 v = !₂[-v 1, v 0] := rfl

private lemma norm_rot90 (v : Euc (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot90_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]; ring_nf

private lemma opNorm_rot90_le : ‖rot90‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [norm_rot90, one_mul]

private lemma inner_rot90_self (v : Euc (Fin 2)) : ⟪rot90 v, v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [rot90_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial]; ring

private lemma inner_rot90_rot90 (u v : Euc (Fin 2)) : ⟪rot90 u, rot90 v⟫ = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot90_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial]; ring

private lemma inner_rot90_unitCircle_combo {y p : Euc (Fin 2)} (hp : p ∈ unitCircle)
    (hy_eq : y = ‖y‖ • p) (a b : ℝ) :
    ⟪rot90 y, a • p + b • rot90 p⟫ = b * ‖y‖ := by
  have hp1 : ‖p‖ = 1 := by simpa [unitCircle_def] using hp
  conv_lhs => rw [hy_eq]
  rw [map_smul, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
    inner_rot90_self p, inner_rot90_rot90 p p, real_inner_self_eq_norm_sq, hp1]
  simp; ring

private lemma unitCircle_dist_bounds {y : Euc (Fin 2)} {ε : ℝ}
    (h2ε : 2 * ε ≤ (1 / 2000 : ℝ)) (hy_inf : Metric.infDist y unitCircle ≤ 2 * ε) :
    y ∈ tubularNhbd unitCircle (1 / 1000 : ℝ) ∧
    (3 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4 ∧
    ‖y - Metric.nearestPointProj unitCircle y‖ ≤ 2 * ε := by
  have hreach : ENNReal.ofReal (1 / 1000 : ℝ) < Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hy_tub : y ∈ tubularNhbd unitCircle (1 / 1000 : ℝ) :=
    (mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty).mpr (hy_inf.trans_lt (by linarith))
  have hy_unp := tubularNhbd_subset_unpSet unitCircle_nonempty isClosed_unitCircle hreach.le hy_tub
  have hp1 : ‖Metric.nearestPointProj unitCircle y‖ = 1 := by
    simpa [unitCircle_def] using nearestPointProj_mem_of_mem_tubularNhbd
      unitCircle_nonempty isClosed_unitCircle hreach.le hy_tub
  have hxp : ‖y - Metric.nearestPointProj unitCircle y‖ ≤ 2 * ε := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hy_unp]; exact hy_inf
  have h1 : ‖Metric.nearestPointProj unitCircle y‖ ≤
      ‖y - Metric.nearestPointProj unitCircle y‖ + ‖y‖ := by
    have h := norm_add_le (Metric.nearestPointProj unitCircle y - y) y
    rw [sub_add_cancel, norm_sub_rev] at h; exact h
  have h2 : ‖y‖ ≤ ‖y - Metric.nearestPointProj unitCircle y‖ +
      ‖Metric.nearestPointProj unitCircle y‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - Metric.nearestPointProj unitCircle y)
      (Metric.nearestPointProj unitCircle y)
  exact ⟨hy_tub, by linarith, by linarith, hxp⟩

private def bumpOuter : ContDiffBump (0 : Euc (Fin 2)) where
  rIn := 1 + 2 * (1 / 1000 : ℝ)
  rOut := 1 + 4 * (1 / 1000 : ℝ)
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpInner : ContDiffBump (0 : Euc (Fin 2)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def periodicOrbitObj0 (x : Euc (Fin 2)) : ℝ :=
  bumpOuter x * (-Real.arctan ((99 / 100 : ℝ) * x 1 / (1 - (99 / 100 : ℝ) * x 0)))

private lemma denom_pos_of_lt_five_tau {x : Euc (Fin 2)}
    (hx : ‖x‖ < 1 + 5 * (1 / 1000 : ℝ)) : 0 < 1 - (99 / 100 : ℝ) * x 0 := by
  have hx0_sq : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1)]
  have hx0_le : x 0 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  linarith

private lemma contDiff_periodicOrbitObj0 : ContDiff ℝ (2 : ℕ) periodicOrbitObj0 := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : ‖x‖ < 1 + 5 * (1 / 1000 : ℝ)
  · have hdiv_cd : ContDiffAt ℝ (2 : ℕ)
        (fun z : Euc (Fin 2) ↦ (99 / 100 : ℝ) * z 1 / (1 - (99 / 100 : ℝ) * z 0)) x :=
      (contDiff_const.contDiffAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffAt)).div
        (contDiff_const.contDiffAt.sub (contDiff_const.contDiffAt.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt)))
        (denom_pos_of_lt_five_tau hx).ne'
    exact bumpOuter.contDiffAt.mul (hdiv_cd.arctan.neg)
  · rw [not_lt] at hx
    have hopen : IsOpen {z : Euc (Fin 2) | 1 + 4 * (1 / 1000 : ℝ) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : periodicOrbitObj0 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (lt_of_lt_of_le (by norm_num) hx)] with z hz
      have h0 : bumpOuter z = 0 := bumpOuter.zero_of_le_dist (by
        change 1 + 4 * (1 / 1000 : ℝ) ≤ dist z 0; rw [dist_zero_right]; exact hz.le)
      simp [periodicOrbitObj0, h0]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

private lemma exists_grad_bounds_periodicOrbitObj0 :
    ∃ C₀ ≥ 0, ∃ L₀ ≥ 0,
      (∀ x, ‖∇ periodicOrbitObj0 x‖ ≤ C₀) ∧
      (∀ x y, ‖∇ periodicOrbitObj0 x - ∇ periodicOrbitObj0 y‖ ≤ L₀ * ‖x - y‖) := by
  let K : Set (Euc (Fin 2)) := Metric.closedBall 0 (1 + 5 * (1 / 1000 : ℝ))
  have hK_comp : IsCompact K := isCompact_closedBall 0 _
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hcd1_grad : ContDiff ℝ 1 (∇ periodicOrbitObj0) :=
    contDiff_periodicOrbitObj0.gradient_right le_rfl
  obtain ⟨z₁, _, hz₁⟩ := hK_comp.exists_isMaxOn hK_ne hcd1_grad.continuous.norm.continuousOn
  obtain ⟨z₂, _, hz₂⟩ := hK_comp.exists_isMaxOn hK_ne
    (hcd1_grad.continuous_fderiv one_ne_zero).norm.continuousOn
  let C₀ : ℝ := max ‖∇ periodicOrbitObj0 z₁‖ 0
  let L₀ : ℝ := max ‖fderiv ℝ (∇ periodicOrbitObj0) z₂‖ 0
  have hopen : IsOpen {z : Euc (Fin 2) | 1 + 4 * (1 / 1000 : ℝ) < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hzero_out : ∀ x, 1 + 4 * (1 / 1000 : ℝ) < ‖x‖ → ∇ periodicOrbitObj0 x = 0 := by
    intro x hx
    have hev : periodicOrbitObj0 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      have h0 : bumpOuter z = 0 := bumpOuter.zero_of_le_dist (by
        change 1 + 4 * (1 / 1000 : ℝ) ≤ dist z 0; rw [dist_zero_right]; exact hz.le)
      simp [periodicOrbitObj0, h0]
    exact ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).gradient
  refine ⟨C₀, le_max_right _ _, L₀, le_max_right _ _, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ K
    · exact (hz₁ hx).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [hzero_out x (lt_trans (by norm_num) hx), norm_zero]; exact le_max_right _ _
  · have hlip := lipschitzWith_of_nnNorm_fderiv_le (C := L₀.toNNReal)
      (hcd1_grad.differentiable one_ne_zero) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L₀ (le_max_right _ _)]
        by_cases hx : x ∈ K
        · exact (hz₂ hx).trans (le_max_left _ _)
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          have hev : (∇ periodicOrbitObj0) =ᶠ[𝓝 x] fun _ ↦ (0 : Euc (Fin 2)) :=
            Filter.Eventually.mono (hopen.mem_nhds (lt_trans (by norm_num) hx))
              fun z hz ↦ hzero_out z hz
          rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
    intro x y; simpa only [dist_eq_norm,
      Real.coe_toNNReal L₀ (le_max_right _ _)] using hlip.dist_le_mul x y

private lemma gradient_periodicOrbitObj0_of_mem_ball {x : Euc (Fin 2)}
    (hx : x ∈ Metric.ball (0 : Euc (Fin 2)) (1 + 2 * (1 / 1000 : ℝ))) :
    let r : ℝ := 99 / 100
    let Q : ℝ := (1 - r * x 0) ^ 2 + r ^ 2 * x 1 ^ 2
    ∇ periodicOrbitObj0 x = !₂[-r ^ 2 * x 1 / Q, -r * (1 - r * x 0) / Q] := by
  intro r Q
  have hx_lt : ‖x‖ < 1 + 2 * (1 / 1000 : ℝ) := by simpa [Metric.mem_ball] using hx
  have hD : 0 < 1 - r * x 0 := denom_pos_of_lt_five_tau (by linarith)
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hev : periodicOrbitObj0 =ᶠ[𝓝 x] fun z ↦ -Real.arctan (r * z 1 / (1 - r * z 0)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    simp [periodicOrbitObj0, bumpOuter.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), r]
  have hnum : HasFDerivAt (fun z : Euc (Fin 2) ↦ r * z 1)
      (r • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.const_mul r : HasFDerivAt _ _ x)
  have hden : HasFDerivAt (fun z : Euc (Fin 2) ↦ 1 - r * z 0)
      (-(r • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.const_mul r :
      HasFDerivAt _ _ x).const_sub 1)
  have hinv_den : HasFDerivAt (fun z : Euc (Fin 2) ↦ (1 - r * z 0)⁻¹)
      (-((1 - r * x 0) ^ 2)⁻¹ • (-(r • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))) x :=
    (hasDerivAt_inv hD.ne').comp_hasFDerivAt x hden
  have hdiv_fd : HasFDerivAt (fun z : Euc (Fin 2) ↦ r * z 1 / (1 - r * z 0))
      ((r * x 1) • (-((1 - r * x 0) ^ 2)⁻¹ •
        (-(r • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))) +
        (1 - r * x 0)⁻¹ • (r • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) x :=
    (hnum.mul hinv_den).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
      (div_eq_mul_inv (r * z 1) (1 - r * z 0)).symm)
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((((Real.hasDerivAt_arctan _).comp_hasFDerivAt x hdiv_fd).neg.congr_of_eventuallyEq
      hev).congr_fderiv ?_)).gradient
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [neg_apply, add_apply, smul_apply, EuclideanSpace.coe_proj,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    smul_eq_mul, Q]
  have h1u : 1 + (r * x 1 / (1 - r * x 0)) ^ 2 =
      ((1 - r * x 0) ^ 2 + r ^ 2 * x 1 ^ 2) / (1 - r * x 0) ^ 2 := by field_simp [hD.ne']
  rw [h1u]; field_simp [hD.ne', hQ_pos.ne']; ring

private lemma inner_rot90_neg_grad_periodicOrbitObj0_gt {p : Euc (Fin 2)} (hp : p ∈ unitCircle) :
    -(1 / 2 : ℝ) < ⟪rot90 p, -∇ periodicOrbitObj0 p⟫ := by
  have hp_norm : ‖p‖ = 1 := by simpa [unitCircle_def] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have h1 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    linarith [show ‖p‖ ^ 2 = 1 by rw [hp_norm, one_pow]]
  have hp_ball : p ∈ Metric.ball (0 : Euc (Fin 2)) (1 + 2 * (1 / 1000 : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right, hp_norm]; norm_num
  rw [gradient_periodicOrbitObj0_of_mem_ball hp_ball]
  set r : ℝ := 99 / 100; set Q : ℝ := (1 - r * p 0) ^ 2 + r ^ 2 * p 1 ^ 2
  have hQ_eq : Q = 1 - 2 * r * p 0 + r ^ 2 := by dsimp [Q]; linear_combination r ^ 2 * hp_sq
  have hQ_pos : 0 < Q := by
    have hD : 0 < 1 - r * p 0 := denom_pos_of_lt_five_tau (by linarith)
    dsimp [Q]; positivity
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [rot90_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  have hid : -(-r ^ 2 * p 1 / Q) * (-p 1) + -(-r * (1 - r * p 0) / Q) * p 0 =
      (1 / 2 : ℝ) * ((1 - r ^ 2) / Q - 1) := by
    have hnum : -(-r ^ 2 * p 1) * (-p 1) + -(-r * (1 - r * p 0)) * p 0 =
        (1 / 2 : ℝ) * ((1 - r ^ 2) - Q) := by rw [hQ_eq]; linear_combination -r ^ 2 * hp_sq
    field_simp [hQ_pos.ne']; linarith
  have hpos : 0 < (1 - r ^ 2) / Q :=
    div_pos (by rw [show r = 99 / 100 from rfl]; norm_num) hQ_pos
  linarith

private lemma riemannianGrad_periodicOrbitObj0_base :
    riemannianGrad unitCircle periodicOrbitObj0 unitCircleBase = !₂[0, -99] := by
  have hb_ball : unitCircleBase ∈ Metric.ball (0 : Euc (Fin 2)) (1 + 2 * (1 / 1000 : ℝ)) := by
    rw [Metric.mem_ball, dist_zero_right, norm_unitCircleBase]; norm_num
  have hgrad : ∇ periodicOrbitObj0 unitCircleBase = !₂[0, -99] := by
    rw [gradient_periodicOrbitObj0_of_mem_ball hb_ball]
    ext i; fin_cases i <;> simp [unitCircleBase_def]; norm_num
  rw [riemannianGrad_def, tangentProj_def, hgrad, Submodule.starProjection_eq_self_iff.mpr]
  rw [mem_tangentSubspace_unitCircle_iff unitCircleBase_mem_unitCircle, PiLp.inner_apply,
    Fin.sum_univ_two]; simp [unitCircleBase_def]

private def unitCircleRadialSmooth (x : Euc (Fin 2)) : Euc (Fin 2) :=
  (1 - bumpInner x) • (‖x‖⁻¹ • x)

private lemma contDiff_unitCircleRadialSmooth : ContDiff ℝ 2 unitCircleRadialSmooth := by
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : ‖x‖ < 1 / 4
  · have hev : unitCircleRadialSmooth =ᶠ[𝓝 x] fun _ ↦ (0 : Euc (Fin 2)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
      have h1 : bumpInner z = 1 := bumpInner.one_of_mem_closedBall
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.le))
      simp [unitCircleRadialSmooth, h1]
    exact (contDiffAt_const (c := (0 : Euc (Fin 2)))).congr_of_eventuallyEq hev
  · rw [not_lt] at hx
    have hx_ne0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
    exact (contDiffAt_const.sub bumpInner.contDiffAt).smul
      (((contDiffAt_id.norm ℝ hx_ne0).inv (norm_ne_zero_iff.mpr hx_ne0)).smul contDiffAt_id)

private lemma unitCircleRadialSmooth_eq_proj {x : Euc (Fin 2)}
    (hx : x ∈ tubularNhbd unitCircle (1 / 1000 : ℝ)) :
    unitCircleRadialSmooth x = Metric.nearestPointProj unitCircle x := by
  have hlt := (mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty).mp hx
  obtain ⟨p, hp, hxp⟩ := isClosed_unitCircle.exists_infDist_eq_dist unitCircle_nonempty x
  have hp1 : ‖p‖ = 1 := by simpa [unitCircle_def] using hp
  have hx_gt : 1 / 2 < ‖x‖ := by
    have htri : ‖p‖ ≤ ‖p - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (p - x) x
    rw [norm_sub_rev, ← dist_eq_norm, ← hxp] at htri; linarith
  have hx_ne0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_gt; norm_num at hx_gt
  have h0 : bumpInner x = 0 :=
    bumpInner.zero_of_le_dist (by change 1 / 2 ≤ dist x 0; rw [dist_zero_right]; linarith)
  simp [unitCircleRadialSmooth, h0, nearestPointProj_unitCircle hx_ne0]

private def periodicOrbitField (ε : ℝ) (x : Euc (Fin 2)) : Euc (Fin 2) :=
  unitCircleRadialSmooth x + ((3 / 4 : ℝ) * ε) • rot90 (unitCircleRadialSmooth x)

private lemma contDiff_periodicOrbitField (ε : ℝ) : ContDiff ℝ 2 (periodicOrbitField ε) :=
  contDiff_unitCircleRadialSmooth.add
    ((rot90.contDiff.comp contDiff_unitCircleRadialSmooth).const_smul ((3 / 4 : ℝ) * ε))

private lemma projUniformApprox_periodicOrbitField {ε : ℝ} (hε : 0 ≤ ε) :
    ProjUniformApprox unitCircle (1 / 1000 : ℝ) ε (periodicOrbitField ε) := by
  have hreach : ENNReal.ofReal (1 / 1000 : ℝ) ≤ Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨_, _, hUC⟩ := unitCircle_inManifold
  intro x hx
  have hp1 : ‖Metric.nearestPointProj unitCircle x‖ = 1 := by
    simpa [unitCircle_def] using
      nearestPointProj_mem_of_mem_tubularNhbd unitCircle_nonempty isClosed_unitCircle hreach hx
  have heq_on : Set.EqOn (periodicOrbitField ε)
      (fun z ↦ Metric.nearestPointProj unitCircle z +
        ((3 / 4 : ℝ) * ε) • rot90 (Metric.nearestPointProj unitCircle z))
      (tubularNhbd unitCircle (1 / 1000 : ℝ)) := fun z hz ↦ by
    simp [periodicOrbitField, unitCircleRadialSmooth_eq_proj hz]
  refine ⟨?_, ?_⟩
  · rw [heq_on hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_rot90, hp1, mul_one]; linarith
  · have hev : periodicOrbitField ε =ᶠ[𝓝 x]
        fun z ↦ Metric.nearestPointProj unitCircle z +
          ((3 / 4 : ℝ) * ε) • rot90 (Metric.nearestPointProj unitCircle z) :=
      Filter.Eventually.mono ((isOpen_tubularNhbd unitCircle (1 / 1000 : ℝ)).mem_nhds hx)
        fun z hz ↦ heq_on hz
    have hπ_diff : DifferentiableAt ℝ (Metric.nearestPointProj unitCircle) x :=
      (contDiffAt_nearestPointProj hUC le_rfl
        (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty hreach hx)
        ).differentiableAt (by simp)
    have hfd1 : HasFDerivAt
        (fun z ↦ Metric.nearestPointProj unitCircle z +
          ((3 / 4 : ℝ) * ε) • rot90 (Metric.nearestPointProj unitCircle z))
        (projJacobian unitCircle x +
          ((3 / 4 : ℝ) * ε) • (rot90.comp (projJacobian unitCircle x))) x := by
      rw [projJacobian_def]
      exact hπ_diff.hasFDerivAt.add
        ((rot90.hasFDerivAt.comp x hπ_diff.hasFDerivAt).const_smul ((3 / 4 : ℝ) * ε))
    rw [hev.fderiv_eq, hfd1.fderiv, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hP_norm : ‖projJacobian unitCircle x‖ ≤ 4 / 3 := by
      have hreach_lt : ENNReal.ofReal (1 / 1000 : ℝ) < Metric.federerReachEdist unitCircle := by
        rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
      have hUC_τ : InManifoldClass 1 2 (1 / 1000 : ℝ) _ unitCircle :=
        ⟨hUC.1, hUC.2.1, hUC.2.2.1, by norm_num, hreach_lt, hUC.2.2.2.2.2⟩
      rw [norm_projJacobian_eq_norm_sqDistHessian_inv hUC_τ le_rfl
        (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty hreach hx)]
      refine (norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hUC_τ le_rfl
        hreach_lt hx).trans ?_
      rw [invReach_unitCircle]; norm_num
    calc (3 / 4 : ℝ) * ε * ‖rot90.comp (projJacobian unitCircle x)‖
        ≤ (3 / 4 : ℝ) * ε * (‖rot90‖ * ‖projJacobian unitCircle x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ (3 / 4 : ℝ) * ε * (1 * (4 / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul opNorm_rot90_le hP_norm (norm_nonneg _) zero_le_one)
            (by positivity)
      _ = ε := by ring

private lemma periodicOrbit_winding_proj {x : ℝ → Euc (Fin 2)} {v_cut : Euc (Fin 2) → Euc (Fin 2)}
    (hx0 : x 0 = unitCircleBase) (hx_deriv : ∀ t, HasDerivAt x (v_cut (x t)) t)
    (hv_cont : Continuous v_cut) (hx_norm_ge : ∀ t ≥ 0, (3 / 4 : ℝ) ≤ ‖x t‖)
    {c_ω : ℝ} (hc_ω : 0 < c_ω)
    (hω_ge : ∀ t ≥ 0, c_ω ≤ ⟪rot90 (x t), v_cut (x t)⟫ / ‖x t‖ ^ 2) :
    ∃ (t_seq : ℕ → ℝ),
      Tendsto t_seq atTop atTop ∧
      ∀ n : ℕ, Metric.nearestPointProj unitCircle (x (t_seq n)) = unitCircleBase := by
  let angVel : ℝ → ℝ := fun t ↦ ⟪rot90 (x t), v_cut (x t)⟫ / max (‖x t‖ ^ 2) (1 / 4 : ℝ)
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hω_cont : Continuous angVel :=
    ((rot90.continuous.comp hx_cont).inner (hv_cont.comp hx_cont)).div
      ((hx_cont.norm.pow 2).max continuous_const)
      fun t ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  let θ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, angVel u
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  have hθ_deriv : ∀ t, HasDerivAt θ (angVel t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable 0 t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
  have hω_eq : ∀ t ≥ 0, angVel t = ⟪rot90 (x t), v_cut (x t)⟫ / ‖x t‖ ^ 2 := fun t ht ↦ by
    have hmax : max (‖x t‖ ^ 2) (1 / 4 : ℝ) = ‖x t‖ ^ 2 :=
      max_eq_left (by nlinarith [hx_norm_ge t ht])
    dsimp only [angVel]; rw [hmax]
  let N₁ : ℝ → ℝ := fun t ↦ Real.cos (θ t) * x t 0 + Real.sin (θ t) * x t 1
  let N₂ : ℝ → ℝ := fun t ↦ -Real.sin (θ t) * x t 0 + Real.cos (θ t) * x t 1
  let q₁ : ℝ → ℝ := fun t ↦ N₁ t / ‖x t‖; let q₂ : ℝ → ℝ := fun t ↦ N₂ t / ‖x t‖
  have hq_const : ∀ t ≥ 0, q₁ t = 1 ∧ q₂ t = 0 := by
    have hderiv_q : ∀ t ≥ 0, HasDerivAt q₁ 0 t ∧ HasDerivAt q₂ 0 t := by
      intro t ht; have hnt : 0 < ‖x t‖ := lt_of_lt_of_le (by norm_num) (hx_norm_ge t ht)
      have hx0_d : HasDerivAt (fun u ↦ x u 0) (v_cut (x t) 0) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t (hx_deriv t)
      have hx1_d : HasDerivAt (fun u ↦ x u 1) (v_cut (x t) 1) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt t (hx_deriv t)
      have hnorm_d : HasDerivAt (fun u ↦ ‖x u‖) (⟪x t, v_cut (x t)⟫ / ‖x t‖) t := by
        have hsqrt_d := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnt).ne').comp t (hx_deriv t).norm_sq
        refine (hsqrt_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          simp [Real.sqrt_sq (norm_nonneg (x u))])).congr_deriv ?_
        rw [Real.sqrt_sq hnt.le]; field_simp [hnt.ne']
      have hcos_d : HasDerivAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ t) * angVel t) t := by
        change HasDerivAt (Real.cos ∘ θ) (-Real.sin (θ t) * angVel t) t
        simpa [mul_comm] using (Real.hasDerivAt_cos (θ t)).comp t (hθ_deriv t)
      have hsin_d : HasDerivAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ t) * angVel t) t := by
        change HasDerivAt (Real.sin ∘ θ) (Real.cos (θ t) * angVel t) t
        simpa [mul_comm] using (Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t)
      have hnsq : ‖x t‖ ^ 2 = x t 0 ^ 2 + x t 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hinner_xv : ⟪x t, v_cut (x t)⟫ = x t 0 * v_cut (x t) 0 + x t 1 * v_cut (x t) 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial, mul_comm]
      have hω_coord : angVel t = (-x t 1 * v_cut (x t) 0 + x t 0 * v_cut (x t) 1) / ‖x t‖ ^ 2 := by
        rw [hω_eq t ht, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [rot90_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      refine ⟨?_, ?_⟩
      · have hd1 := ((hcos_d.mul hx0_d).add (hsin_d.mul hx1_d)).div hnorm_d hnt.ne'
        refine hd1.congr_deriv ?_
        dsimp only [Pi.add_apply, Pi.mul_apply]
        rw [hω_coord, hinner_xv]; field_simp [hnt.ne']; rw [hnsq]; ring
      · have hd2 := ((hsin_d.neg.mul hx0_d).add (hcos_d.mul hx1_d)).div hnorm_d hnt.ne'
        refine hd2.congr_deriv ?_
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
        rw [hω_coord, hinner_xv]; field_simp [hnt.ne']; rw [hnsq]; ring
    have hbase_norm : ‖(!₂[(1 : ℝ), 0] : Euc (Fin 2))‖ = 1 := by
      simpa [unitCircleBase_def] using norm_unitCircleBase
    intro t ht
    exact ⟨(constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu ↦ (hderiv_q u hu.1).1.continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv_q u hu.1).1.hasDerivWithinAt) t ⟨ht, le_rfl⟩).trans
        (by simp [q₁, N₁, hθ0, hx0, unitCircleBase_def, hbase_norm]),
      (constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu ↦ (hderiv_q u hu.1).2.continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv_q u hu.1).2.hasDerivWithinAt) t ⟨ht, le_rfl⟩).trans
        (by simp [q₂, N₂, hθ0, hx0, unitCircleBase_def])⟩
  have hθ_lb : ∀ t ≥ 0, c_ω * t ≤ θ t := fun t ht ↦ by
    have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun u _ ↦ (((hasDerivAt_id u).const_mul c_ω).sub
        (hθ_deriv u)).continuousAt.continuousWithinAt)
      (fun u _ ↦ (((hasDerivAt_id u).const_mul c_ω).sub (hθ_deriv u)).hasDerivWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; linarith [hω_eq u hu.1.le, hω_ge u hu.1.le])
    have hle := hant ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    change c_ω * id t - θ t ≤ c_ω * id 0 - θ 0 at hle
    rw [id_eq, id_eq, mul_zero, hθ0, sub_self] at hle; linarith
  have hθ_cont : Continuous θ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hω_cont.intervalIntegrable a b) 0
  have hex_t : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ θ t = 2 * Real.pi * n := fun n ↦ by
    let T_n : ℝ := (2 * Real.pi * n) / c_ω
    have hTn_ge : 2 * Real.pi * n ≤ θ T_n := by
      linarith [hθ_lb T_n (by positivity), mul_div_cancel₀ (2 * Real.pi * n) hc_ω.ne']
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ T_n)
      hθ_cont.continuousOn ⟨by rw [hθ0]; positivity, hTn_ge⟩
    exact ⟨t, ht_mem.1, ht_eq⟩
  choose t_seq ht_nonneg ht_eq using hex_t
  refine ⟨t_seq, ?_, fun n ↦ ?_⟩
  · rw [tendsto_atTop_atTop]; intro B
    obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, le_rfl, le_max_right B 0⟩ : (Icc 0 (max B 0)).Nonempty) hθ_cont.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt ((max (θ u_max) 0 + 1) / (2 * Real.pi))
    refine ⟨N, fun n hn ↦ ?_⟩; by_contra hlt; rw [not_le] at hlt
    have hle_max : 2 * Real.pi * n ≤ max (θ u_max) 0 := by
      rw [← ht_eq n]; exact (hu_max ⟨ht_nonneg n,
        hlt.le.trans (le_max_left B 0)⟩).trans (le_max_left _ _)
    have hN_mul : max (θ u_max) 0 + 1 < 2 * Real.pi * N := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hN]
    have hn_mul : 2 * Real.pi * N ≤ 2 * Real.pi * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
    linarith
  · set t := t_seq n; obtain ⟨hq1, hq2⟩ := hq_const t (ht_nonneg n)
    have hnt : 0 < ‖x t‖ := lt_of_lt_of_le (by norm_num) (hx_norm_ge t (ht_nonneg n))
    have hx_ne : x t ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnt; exact lt_irrefl 0 hnt
    have hcos : Real.cos (θ t) = 1 := by
      rw [ht_eq n, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi n
    have hsin : Real.sin (θ t) = 0 := by
      rw [ht_eq n, show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * n)
    have hx0_eq : x t 0 / ‖x t‖ = 1 := by
      dsimp only [q₁, N₁] at hq1; rw [hcos, hsin, one_mul, zero_mul, add_zero] at hq1; exact hq1
    have hx1_eq : x t 1 / ‖x t‖ = 0 := by
      dsimp only [q₂, N₂] at hq2
      rw [hcos, hsin, neg_zero, zero_mul, zero_add, one_mul] at hq2; exact hq2
    rw [nearestPointProj_unitCircle hx_ne]
    ext i; fin_cases i
    · simp [unitCircleBase_def, inv_mul_eq_div, hx0_eq]
    · simp [unitCircleBase_def, inv_mul_eq_div, hx1_eq]

private lemma periodicOrbit_ang_err_bound {M_bound ε C₀ L₀ : ℝ}
    (hUC : InManifoldClass 1 2 (1 / 1000 : ℝ) M_bound unitCircle)
    (hL₀ : 0 ≤ L₀)
    (hC₀_bd : ∀ z, ‖∇ periodicOrbitObj0 z‖ ≤ C₀)
    (hL₀_bd : ∀ z₁ z₂, ‖∇ periodicOrbitObj0 z₁ - ∇ periodicOrbitObj0 z₂‖ ≤ L₀ * ‖z₁ - z₂‖)
    (hε_pos : 0 < ε) (h2ε : 2 * ε ≤ (1 / 2000 : ℝ))
    {y : Euc (Fin 2)} (hy_inf : Metric.infDist y unitCircle ≤ 2 * ε) :
    let p := Metric.nearestPointProj unitCircle y
    let L_P := invReach unitCircle / (1 - (1 / 1000 : ℝ) * invReach unitCircle)
    |⟪rot90 y, -(fderiv ℝ (periodicOrbitField ε) y)
      (∇ periodicOrbitObj0 (periodicOrbitField ε y))⟫ -
      ⟪rot90 p, -∇ periodicOrbitObj0 p⟫| ≤
      ((7 + 2 * L_P) * C₀ + L₀) * ε := by
  intro p L_P
  have hreach : ENNReal.ofReal (1 / 1000 : ℝ) < Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  obtain ⟨hy_tub, _, _, hyp⟩ := unitCircle_dist_bounds h2ε hy_inf
  have hpM : p ∈ unitCircle :=
    nearestPointProj_mem_of_mem_tubularNhbd unitCircle_nonempty isClosed_unitCircle hreach.le hy_tub
  have hp1 : ‖p‖ = 1 := by
    have hmem : p ∈ unitCircle := hpM; simpa [unitCircle_def] using hmem
  have hs_approx := projUniformApprox_periodicOrbitField hε_pos.le
  have hP_y_norm : ‖projJacobian unitCircle y‖ ≤ 4 / 3 := by
    rw [norm_projJacobian_eq_norm_sqDistHessian_inv hUC le_rfl
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty hreach.le hy_tub)]
    refine (norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hUC le_rfl hreach hy_tub).trans ?_
    rw [invReach_unitCircle]; norm_num
  have hds_norm : ‖fderiv ℝ (periodicOrbitField ε) y‖ ≤ 3 := by
    have h1 := norm_sub_le (fderiv ℝ (periodicOrbitField ε) y - projJacobian unitCircle y)
      (-projJacobian unitCircle y)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [(hs_approx y hy_tub).2, hP_y_norm, show ε ≤ 1 by linarith]
  have hP_diff : ‖projJacobian unitCircle y - projJacobian unitCircle p‖ ≤ 2 * L_P * ε := by
    have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd
      unitCircle_nonempty hreach.le hy_tub
    have hsub_le := (norm_sub_rev (projJacobian unitCircle y) (projJacobian unitCircle p)).symm ▸
      (norm_projJacobian_nearestPointProj_sub_le hUC le_rfl hx_tube).1.trans
        ((norm_projJacobian_nearestPointProj_sub_le hUC le_rfl hx_tube).2.1.trans
          (norm_projJacobian_nearestPointProj_sub_le hUC le_rfl hx_tube).2.2)
    have hden_pos : 0 < 1 - (1 / 1000 : ℝ) * invReach unitCircle := by
      rw [invReach_unitCircle]; norm_num
    have hden_le : 1 - (1 / 1000 : ℝ) * invReach unitCircle ≤
        1 - ‖y - p‖ * invReach unitCircle :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (hyp.trans (by linarith))
        (invReach_nonneg unitCircle)) 1
    rw [div_eq_mul_inv] at hsub_le
    refine hsub_le.trans ?_
    calc (‖y - p‖ * invReach unitCircle) * (1 - ‖y - p‖ * invReach unitCircle)⁻¹
        ≤ (2 * ε * invReach unitCircle) * (1 - (1 / 1000 : ℝ) * invReach unitCircle)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hyp (invReach_nonneg unitCircle))
            (inv_anti₀ hden_pos hden_le) (inv_nonneg.mpr (hden_pos.trans_le hden_le).le)
            (mul_nonneg (by positivity) (invReach_nonneg unitCircle))
      _ = 2 * L_P * ε := by dsimp only [L_P]; ring
  have hsym_p : ⟪rot90 p, -projJacobian unitCircle p (∇ periodicOrbitObj0 p)⟫ =
      ⟪rot90 p, -∇ periodicOrbitObj0 p⟫ := by
    rw [projJacobian_unitCircle_of_mem hpM, tangentProj_def, inner_neg_right, inner_neg_right]
    congr 1
    have hrot_tan : (tangentSubspace unitCircle p).starProjection (rot90 p) = rot90 p := by
      rw [Submodule.starProjection_eq_self_iff, mem_tangentSubspace_unitCircle_iff hpM,
        real_inner_comm]; exact inner_rot90_self p
    calc ⟪rot90 p, (tangentSubspace unitCircle p).starProjection (∇ periodicOrbitObj0 p)⟫
        = ⟪(tangentSubspace unitCircle p).starProjection (rot90 p), ∇ periodicOrbitObj0 p⟫ :=
          (Submodule.inner_starProjection_left_eq_right (tangentSubspace unitCircle p)
            (rot90 p) (∇ periodicOrbitObj0 p)).symm
      _ = ⟪rot90 p, ∇ periodicOrbitObj0 p⟫ := by rw [hrot_tan]
  set s_y := periodicOrbitField ε y; set g_sy := ∇ periodicOrbitObj0 s_y
  set g_p := ∇ periodicOrbitObj0 p
  have hsplit : ⟪rot90 y, -(fderiv ℝ (periodicOrbitField ε) y) g_sy⟫ -
      ⟪rot90 p, -∇ periodicOrbitObj0 p⟫ =
      ⟪rot90 (y - p), -(fderiv ℝ (periodicOrbitField ε) y) g_sy⟫ +
      ⟪rot90 p, -(fderiv ℝ (periodicOrbitField ε) y - projJacobian unitCircle y) g_sy⟫ +
      ⟪rot90 p, -(projJacobian unitCircle y - projJacobian unitCircle p) g_sy⟫ +
      ⟪rot90 p, -projJacobian unitCircle p (g_sy - g_p)⟫ := by
    rw [← hsym_p]
    simp only [map_sub, sub_apply, inner_sub_left, inner_neg_right, inner_sub_right]
    ring
  have ht1 : |⟪rot90 (y - p), -(fderiv ℝ (periodicOrbitField ε) y) g_sy⟫| ≤ 6 * C₀ * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [norm_rot90, norm_neg]
    exact ((mul_le_mul hyp ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hds_norm
      (hC₀_bd s_y) (norm_nonneg _) (by norm_num))) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
  have ht2 : |⟪rot90 p, -(fderiv ℝ (periodicOrbitField ε) y - projJacobian unitCircle y) g_sy⟫| ≤
      C₀ * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [norm_rot90, hp1, one_mul, norm_neg]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hs_approx y hy_tub).2 (hC₀_bd s_y) (norm_nonneg _) hε_pos.le)).trans_eq (by ring)
  have ht3 : |⟪rot90 p, -(projJacobian unitCircle y - projJacobian unitCircle p) g_sy⟫| ≤
      2 * L_P * C₀ * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_; rw [norm_rot90, hp1, one_mul, norm_neg]
    have hLP0 : 0 ≤ L_P := by dsimp only [L_P]; rw [invReach_unitCircle]; norm_num
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hP_diff (hC₀_bd s_y) (norm_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two hLP0) hε_pos.le))).trans_eq (by ring)
  have ht4 : |⟪rot90 p, -projJacobian unitCircle p (g_sy - g_p)⟫| ≤ L₀ * ε := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_rot90, hp1, one_mul, norm_neg, projJacobian_unitCircle_of_mem hpM, tangentProj_def]
    exact ((tangentSubspace unitCircle p).norm_starProjection_apply_le _).trans
      ((hL₀_bd s_y p).trans (mul_le_mul_of_nonneg_left (hs_approx y hy_tub).1 hL₀))
  rw [hsplit]
  have habs := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
  linarith [show 6 * C₀ * ε + C₀ * ε + 2 * L_P * C₀ * ε + L₀ * ε =
    ((7 + 2 * L_P) * C₀ + L₀) * ε by ring]

private lemma periodicOrbit_rot90_inner_eq {ε : ℝ} (h2ε : 2 * ε ≤ (1 / 2000 : ℝ))
    {y : Euc (Fin 2)} (hy_inf : Metric.infDist y unitCircle ≤ 2 * ε) :
    ⟪rot90 y, landingField (periodicOrbitField ε) (fun z ↦ ε * periodicOrbitObj0 z) 1 y⟫ =
      (3 / 4 : ℝ) * ε * ‖y‖ +
      ε * ⟪rot90 y, -(fderiv ℝ (periodicOrbitField ε) y)
        (∇ periodicOrbitObj0 (periodicOrbitField ε y))⟫ := by
  let p := Metric.nearestPointProj unitCircle y
  have hreach : ENNReal.ofReal (1 / 1000 : ℝ) < Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  obtain ⟨hy_tub, hy_ge, _, _⟩ := unitCircle_dist_bounds h2ε hy_inf
  have hpM : p ∈ unitCircle :=
    nearestPointProj_mem_of_mem_tubularNhbd unitCircle_nonempty isClosed_unitCircle hreach.le hy_tub
  have hy_ne0 : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_ge; norm_num at hy_ge
  have hy_eq : y = ‖y‖ • p := by
    dsimp [p]; rw [nearestPointProj_unitCircle hy_ne0, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy_ne0), one_smul]
  have hs_y : periodicOrbitField ε y = p + ((3 / 4 : ℝ) * ε) • rot90 p := by
    simp [periodicOrbitField, unitCircleRadialSmooth_eq_proj hy_tub, p]
  have hgrad_f : ∇ (fun z ↦ ε * periodicOrbitObj0 z) (periodicOrbitField ε y) =
      ε • ∇ periodicOrbitObj0 (periodicOrbitField ε y) := by
    have hd := (contDiff_periodicOrbitObj0.differentiable (by norm_num)) (periodicOrbitField ε y)
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((hd.hasFDerivAt.const_mul ε).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        |>.congr_fderiv ?_)).gradient
    ext v; simp [smul_eq_mul]
  rw [landingField_def, inner_add_right, one_smul, hgrad_f, hs_y, map_smul,
    inner_neg_right, inner_neg_right, real_inner_smul_right,
    show p + ((3 / 4 : ℝ) * ε) • rot90 p - y =
      (1 - ‖y‖) • p + ((3 / 4 : ℝ) * ε) • rot90 p by
      conv_lhs => rw [hy_eq]
      module,
    inner_rot90_unitCircle_combo hpM hy_eq]; ring

/-- $\mathbb{S}^1$ periodic-orbit counterexample refuting the non-gradient barrier argument in
Appendix F.4 of Theorem 3 (`thm:flowSigmaPositive`, lines 578–579 and 2341–2351): there exist
globally $C^\infty$ (in particular $C^2$) functions $f : \mathbb{R}^2 \to \mathbb{R}$ and
$s : \mathbb{R}^2 \to \mathbb{R}^2$ and $\epsilon > 0$ satisfying `ProjUniformApprox unitCircle
(1/1000) ε s` and $\epsilon \le \min\{\tau, 2\tau/(1 + C/\eta)\}$ ($\tau = 1/1000$, $\eta = 1$)
whose forward trajectory from $e_1 \in \mathbb{S}^1$ winds endlessly around $\mathbb{S}^1$ and
has an accumulation point $x_* \in \mathcal{T}(1/1000)$ violating both
$\|G_s^\eta(x_*)\| \le \eta\epsilon$ and the Riemannian gradient bound of Theorem 3. -/
theorem erratum_flowSigmaPositive_nonGradient_periodicOrbit :
    let τ : ℝ := 1 / 1000
    let η : ℝ := 1
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ε C L : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧ 0 ≤ C ∧ 0 ≤ L ∧
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 s ∧
      (∀ y ∈ tubularNhbd unitCircle τ, ‖∇ f y‖ ≤ C) ∧
      (∀ y ∈ tubularNhbd unitCircle τ, ∀ z ∈ tubularNhbd unitCircle τ,
        ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) ∧
      ProjUniformApprox unitCircle τ ε s ∧
      ε ≤ min τ (2 * τ / (1 + C / η)) ∧
      x 0 = unitCircleBase ∧
      (∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧ x t ∈ tubularNhbd unitCircle τ) ∧
      MapClusterPt xStar atTop x ∧
      xStar ∈ tubularNhbd unitCircle τ ∧
      η * ε < ‖landingNegField s f η xStar‖ ∧
      (2 * (L + C + 2 * η) +
        ((1 + C / η) * invReach unitCircle) / (1 - τ * invReach unitCircle) * C) * ε <
        ‖riemannianGrad unitCircle f (Metric.nearestPointProj unitCircle xStar)‖ := by
  intro τ η
  obtain ⟨M_bound, _, hUC₀⟩ := exists_inManifoldClass_unitCircle 2 le_rfl (τ := τ)
    (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, L₀, hL₀, hC₀_bd, hL₀_bd⟩ := exists_grad_bounds_periodicOrbitObj0
  let L_P : ℝ := invReach unitCircle / (1 - (1 / 1000 : ℝ) * invReach unitCircle)
  let K_err : ℝ := (7 + 2 * L_P) * C₀ + L₀
  have hK_err0 : 0 ≤ K_err := by
    dsimp only [K_err, L_P]; rw [invReach_unitCircle]; norm_num; positivity
  let ε : ℝ := min (1 / 4000 : ℝ)
    (min (1 / (C₀ + 1)) (min (1 / (32 * (K_err + 1))) (1 / (L₀ + C₀ + 1))))
  have hε_pos : 0 < ε := by
    dsimp [ε]; refine lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε_le_quarter_tau : ε ≤ 1 / 4000 := min_le_left _ _
  have hε_C₀ : ε * C₀ ≤ 1 := by
    have h1 : ε ≤ 1 / (C₀ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < C₀ + 1)).mp h1; nlinarith
  have hε_Kerr : K_err * ε ≤ 1 / 32 := by
    have h1 : ε ≤ 1 / (32 * (K_err + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (K_err + 1))).mp h1; nlinarith
  have hε_LC : (L₀ + C₀) * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (L₀ + C₀ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < L₀ + C₀ + 1)).mp h1; nlinarith
  let f : Euc (Fin 2) → ℝ := fun y ↦ ε * periodicOrbitObj0 y
  let s : Euc (Fin 2) → Euc (Fin 2) := periodicOrbitField ε
  let C : ℝ := ε * C₀; let L : ℝ := ε * L₀
  have hC0 : 0 ≤ C := mul_nonneg hε_pos.le hC₀; have hL0 : 0 ≤ L := mul_nonneg hε_pos.le hL₀
  have hgrad_f : ∀ y, ∇ f y = ε • ∇ periodicOrbitObj0 y := fun y ↦ by
    have hd := (contDiff_periodicOrbitObj0.differentiable (by norm_num)) y
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((hd.hasFDerivAt.const_mul ε).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        |>.congr_fderiv ?_)).gradient
    ext v; simp [smul_eq_mul]
  have hC_bd : ∀ y ∈ tubularNhbd unitCircle τ, ‖∇ f y‖ ≤ C := fun y _ ↦ by
    rw [hgrad_f y, norm_smul, Real.norm_of_nonneg hε_pos.le]
    exact mul_le_mul_of_nonneg_left (hC₀_bd y) hε_pos.le
  have hL_bd : ∀ y ∈ tubularNhbd unitCircle τ, ∀ z ∈ tubularNhbd unitCircle τ,
      ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖ := fun y _ z _ ↦ by
    rw [hgrad_f y, hgrad_f z, ← smul_sub, norm_smul, Real.norm_of_nonneg hε_pos.le]
    exact (mul_le_mul_of_nonneg_left (hL₀_bd y z) hε_pos.le).trans_eq (by dsimp [L]; ring)
  have hreach : ENNReal.ofReal τ < Metric.federerReachEdist unitCircle := by
    rw [federerReachEdist_unitCircle]; dsimp [τ]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hτ_inv_le_2ε : (C / η + 1) * ε ≤ 2 * ε := by dsimp [C, η]; nlinarith [hε_pos]
  have hτ_inv_lt : (C / η + 1) * ε < τ := by dsimp [τ]; linarith
  have hs_maps : MapsTo s (tubularNhbd unitCircle τ) (tubularNhbd unitCircle τ) :=
    mapsTo_tubularNhbd_of_projUniformApprox_lt unitCircle_nonempty isClosed_unitCircle hreach.le
      (by dsimp [τ]; linarith) (projUniformApprox_periodicOrbitField hε_pos.le)
  let r_max : ℝ := max (Metric.infDist unitCircleBase unitCircle) ((C / η + 1) * ε)
  have hr_max_lt : r_max < τ := by
    dsimp [r_max]; rw [Metric.infDist_zero_of_mem unitCircleBase_mem_unitCircle]
    exact max_lt (by dsimp [τ]; norm_num) hτ_inv_lt
  obtain ⟨χ_cut, K_cut, hχ_range, hχ_one, hv_lip⟩ :=
    exists_cutoff_lipschitz_landingField (τ := τ) unitCircle_nonempty isCompact_unitCircle
      (hη := show (0 : ℝ) < η by norm_num) hC0 hr_max_lt
      (contDiff_periodicOrbitField ε).continuous.continuousOn
      ((contDiff_periodicOrbitField ε).continuous_fderiv (by norm_num)).continuousOn
      (fun _ hK hKU ↦ lipschitz_pair_of_contDiffOn_two (isOpen_tubularNhbd unitCircle τ) hK hKU
        (contDiff_periodicOrbitField ε).contDiffOn)
      hs_maps hC_bd hL_bd (le_max_left _ _)
  let v_cut : Euc (Fin 2) → Euc (Fin 2) := fun y ↦ χ_cut y • landingField s f η y
  let x : ℝ → Euc (Fin 2) := fun t ↦ TauCeti.flowOfLipschitz v_cut hv_lip t unitCircleBase
  have hx0 : x 0 = unitCircleBase := Flow.map_zero_apply _ unitCircleBase
  have hx_vcut : ∀ t, HasDerivAt x (v_cut (x t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hv_lip unitCircleBase t
  have hx_inf_rmax : ∀ t ≥ 0, Metric.infDist (x t) unitCircle ≤ r_max := fun t ht ↦ by
    have h1 := sublevel_invariance_of_sqDist_deriv hUC₀ le_rfl hreach
      (hη := show (0 : ℝ) < η by norm_num) hτ_inv_lt
      (projUniformApprox_periodicOrbitField hε_pos.le)
      (fun y hy ↦ hC_bd (s y) (hs_maps hy)) (fun y ↦ (hχ_range y).1) hx_vcut
      (hx0 ▸ (mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty).mp
        (self_subset_tubularNhbd unitCircle (by dsimp [τ]; norm_num)
          unitCircleBase_mem_unitCircle)) ht
    rwa [hx0] at h1
  have hx_inf_2ε : ∀ t ≥ 0, Metric.infDist (x t) unitCircle ≤ 2 * ε := fun t ht ↦
    (hx_inf_rmax t ht).trans (by
      dsimp [r_max]; rw [Metric.infDist_zero_of_mem unitCircleBase_mem_unitCircle]
      exact max_le (by positivity) hτ_inv_le_2ε)
  have hx_ode : ∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧
      x t ∈ tubularNhbd unitCircle τ := by
    intro t ht; have hd := hx_vcut t
    rw [show v_cut (x t) = landingField s f η (x t) by
      change χ_cut (x t) • landingField s f η (x t) = landingField s f η (x t)
      rw [hχ_one (x t) (hx_inf_rmax t ht), one_smul]] at hd
    exact ⟨hd, (mem_tubularNhbd_iff_infDist_lt unitCircle_nonempty).mpr
      ((hx_inf_rmax t ht).trans_lt hr_max_lt)⟩
  have hrot_inner_lb : ∀ y, Metric.infDist y unitCircle ≤ 2 * ε →
      (1 / 32 : ℝ) * ε ≤ ⟪rot90 y, landingField s f η y⟫ := by
    intro y hy_inf; obtain ⟨hy_tub, hy_ge, _, _⟩ := unitCircle_dist_bounds (by linarith) hy_inf
    have hpM : Metric.nearestPointProj unitCircle y ∈ unitCircle :=
      nearestPointProj_mem_of_mem_tubularNhbd unitCircle_nonempty
        isClosed_unitCircle hreach.le hy_tub
    have herr := periodicOrbit_ang_err_bound hUC₀ hL₀ hC₀_bd hL₀_bd hε_pos (by linarith) hy_inf
    rw [show landingField s f η y =
      landingField (periodicOrbitField ε) (fun z ↦ ε * periodicOrbitObj0 z) 1 y from rfl,
      periodicOrbit_rot90_inner_eq (by linarith) hy_inf]
    have hdiff_ge : -(1 / 2 : ℝ) - 1 / 32 ≤
        ⟪rot90 y, -(fderiv ℝ s y) (∇ periodicOrbitObj0 (s y))⟫ := by
      linarith [(abs_le.mp herr).1, inner_rot90_neg_grad_periodicOrbitObj0_gt hpM]
    nlinarith [hy_ge, hε_pos]
  obtain ⟨t_seq, ht_tend, ht_proj⟩ := periodicOrbit_winding_proj hx0 hx_vcut hv_lip.continuous
    (fun t ht ↦ (unitCircle_dist_bounds (by linarith) (hx_inf_2ε t ht)).2.1)
    (c_ω := (1 / 64 : ℝ) * ε) (mul_pos (by norm_num) hε_pos)
    (fun t ht ↦ by
      obtain ⟨_, hy_ge, hy_le, _⟩ := unitCircle_dist_bounds (by linarith) (hx_inf_2ε t ht)
      have h1 : (1 / 32 : ℝ) * ε ≤ ⟪rot90 (x t), v_cut (x t)⟫ := by
        simpa [v_cut, hχ_one (x t) (hx_inf_rmax t ht)] using
          hrot_inner_lb (x t) (hx_inf_2ε t ht)
      have hnsq_le : ‖x t‖ ^ 2 ≤ 2 := by nlinarith
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < ‖x t‖ ^ 2)).mpr (by nlinarith))
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp ht_tend) 0
  let s_seq : ℕ → ℝ := fun n ↦ t_seq (n + N₀)
  have hs_nonneg : ∀ n : ℕ, 0 ≤ s_seq n := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  let K₀ : Set (Euc (Fin 2)) := {y | Metric.infDist y unitCircle ≤ 2 * ε}
  obtain ⟨xStar, hxStar_K₀, φ, hφ_mono, hx_subseq⟩ :=
    (isCompact_infDist_le_tube unitCircle_nonempty isCompact_unitCircle _).tendsto_subseq
      fun n ↦ hx_inf_2ε (s_seq n) (hs_nonneg n)
  have hxStar_cl : MapClusterPt xStar atTop x := by
    rw [mapClusterPt_iff_frequently]; intro U hU; rw [Filter.frequently_atTop]; intro B
    obtain ⟨M_idx, hM_idx⟩ := (tendsto_atTop_atTop.mp
      ((ht_tend.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop)) B
    obtain ⟨K_idx, hK_idx⟩ := Filter.eventually_atTop.mp (hx_subseq hU)
    refine ⟨s_seq (φ (max M_idx K_idx)), hM_idx _ (le_max_left _ _), hK_idx _ (le_max_right _ _)⟩
  obtain ⟨hxStar_tub, hxStar_ge, hxStar_le, _⟩ := unitCircle_dist_bounds (by linarith) hxStar_K₀
  have hπ_xStar : Metric.nearestPointProj unitCircle xStar = unitCircleBase := by
    obtain ⟨_, _, hUC₂⟩ := unitCircle_inManifold
    have hπ_cont : ContinuousAt (Metric.nearestPointProj unitCircle) xStar :=
      (contDiffAt_nearestPointProj hUC₂ le_rfl
        (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd unitCircle_nonempty
          hreach.le hxStar_tub)).continuousAt
    exact tendsto_nhds_unique (hπ_cont.tendsto.comp hx_subseq)
      (tendsto_const_nhds.congr fun k ↦ (ht_proj (φ k + N₀)).symm)
  have hG_norm : η * ε < ‖landingNegField s f η xStar‖ := by
    have hrot_neg_base : ⟪rot90 unitCircleBase, -∇ periodicOrbitObj0 unitCircleBase⟫ = 99 := by
      have hb_ball : unitCircleBase ∈ Metric.ball (0 : Euc (Fin 2)) (1 + 2 * (1 / 1000 : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right, norm_unitCircleBase]; norm_num
      rw [gradient_periodicOrbitObj0_of_mem_ball hb_ball, PiLp.inner_apply, Fin.sum_univ_two]
      simp [rot90_apply, unitCircleBase_def]; norm_num
    have herr := periodicOrbit_ang_err_bound hUC₀ hL₀ hC₀_bd hL₀_bd
      hε_pos (by linarith) hxStar_K₀
    dsimp only at herr; rw [hπ_xStar, hrot_neg_base] at herr
    have hinner_pos : 90 * ε ≤ ⟪rot90 xStar, landingField s f η xStar⟫ := by
      rw [show landingField s f η xStar =
        landingField (periodicOrbitField ε) (fun z ↦ ε * periodicOrbitObj0 z) 1 xStar from rfl,
        periodicOrbit_rot90_inner_eq (by linarith) hxStar_K₀]
      have hge98 : 99 - 1 / 32 ≤
          ⟪rot90 xStar, -(fderiv ℝ s xStar) (∇ periodicOrbitObj0 (s xStar))⟫ := by
        linarith [(abs_le.mp herr).1]
      nlinarith [hxStar_ge, hxStar_le, hε_pos]
    have hcs : ⟪rot90 xStar, landingField s f η xStar⟫ ≤ 2 * ‖landingNegField s f η xStar‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_rot90, landingField_eq_neg_landingNegField, norm_neg]
      exact mul_le_mul_of_nonneg_right (hxStar_le.trans (by norm_num)) (norm_nonneg _)
    dsimp [η]; linarith
  have hriem_gt :
      (2 * (L + C + 2 * η) +
        ((1 + C / η) * invReach unitCircle) / (1 - τ * invReach unitCircle) * C) * ε <
      ‖riemannianGrad unitCircle f (Metric.nearestPointProj unitCircle xStar)‖ := by
    rw [hπ_xStar, riemannianGrad_def, hgrad_f unitCircleBase, map_smul, ← riemannianGrad_def,
      norm_smul, Real.norm_of_nonneg hε_pos.le, riemannianGrad_periodicOrbitObj0_base]
    have hnorm99 : ‖(!₂[(0 : ℝ), -99] : Euc (Fin 2))‖ = 99 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
      rw [show (9801 : ℝ) = 99 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hnorm99]
    have hrhs_lt : 2 * (L + C + 2 * η) +
        ((1 + C / η) * invReach unitCircle) / (1 - τ * invReach unitCircle) * C < 99 := by
      rw [invReach_unitCircle]; dsimp [L, C, τ, η]
      have h1 : ε * L₀ + ε * C₀ ≤ 1 := by linarith
      have hdiv : (1 + ε * C₀ / 1) * 1 / (1 - 1 / 1000 * 1) ≤ 3 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      have h2 : (1 + ε * C₀ / 1) * 1 / (1 - 1 / 1000 * 1) * (ε * C₀) ≤ 3 :=
        (mul_le_mul hdiv hε_C₀ hC0 (by norm_num)).trans_eq (mul_one 3)
      linarith
    linarith [mul_lt_mul_of_pos_right hrhs_lt hε_pos]
  refine ⟨f, s, ε, C, L, x, xStar, hε_pos, hC0, hL0,
    contDiff_const.mul contDiff_periodicOrbitObj0, contDiff_periodicOrbitField ε,
    hC_bd, hL_bd, projUniformApprox_periodicOrbitField hε_pos.le,
    ?_, hx0, hx_ode, hxStar_cl, hxStar_tub, hG_norm, hriem_gt⟩
  exact le_min (by dsimp [τ]; linarith)
    ((le_div_iff₀ (by dsimp [η]; positivity)).mpr (by dsimp [C, τ, η]; nlinarith [hε_C₀, hε_pos]))

end

end Papers.arxiv_2509_23357
