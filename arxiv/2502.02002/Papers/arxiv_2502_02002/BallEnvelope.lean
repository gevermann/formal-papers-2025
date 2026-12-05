module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Papers.arxiv_2502_02002.ConvexConvergence

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.Strong

/-!
# Ball Envelope Smoothing, Normalized Gradient Descent, and Adaptive Step Sizes

This module formalizes Section 5, Section 6, and Appendix H of
`arXiv:2502.02002v2` (`arXiv:2502.02002`) on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations and source correspondence

- Ball envelope lower bound, coercion, infimal convolution, and convexity: `realBrox_nonempty`,
  `ballEnvelope_le_self`,
  `realBallEnvelope_le_self`, `realBallEnvelope_le_self_of_continuous`, `ballEnvelope_erealOfReal`,
  `ballEnvelope_eq_infConv_charIndicator`, `ballEnvelope_eq_charIndicator_infConv`,
  `convex_epigraph_ballEnvelope`, `convexOn_realBallEnvelope`.
- `L`-smoothness and gradient formula: `differentiable_realBallEnvelope`,
  `hasLipschitzGrad_realBallEnvelope`, `gradient_realBallEnvelope_eq`.
- Global minimizers and optimal value:
  `realBallEnvelope_eq_self_of_mem_realMinimizers`, `realMinimizers_subset_realBallEnvelope`,
  `realOptVal_realBallEnvelope`, `realMinimizers_realBallEnvelope_eq_add_closedBall`,
  `realMinimizers_realBallEnvelope_eq_infDist`.
- Equivalence between `BPM` on `f` and normalized gradient descent on `N_f^t`:
  `eq_sub_smul_gradient_realBallEnvelope_of_mem_realBrox`, `bpm_eq_normalizedGD_realBallEnvelope`.
- Adaptive and Polyak step sizes and strongly convex smooth bounds:
  `envelopeEffectiveStepsize_eq`,
  `bpm_const_step_effectiveStepsize_le`, `bpm_const_step_envelopeStepsize_le`,
  `polyakStepsize_realBallEnvelope_eq`, `envelopeEffectiveStepsize_eq_polyakStepsize`,
  `polyakStepsize_bounds_of_strongConvexOn_hasLipschitzGrad`,
  `effectiveStepsize_bounds_of_strongConvexOn_hasLipschitzGrad`,
  `effectiveStepsize_bounds_at_half_dist`, `polyakStepsize_lt_effectiveStepsize_of_norm_sub_lt`,
  and anisotropic `(μ < L)` witness `exists_smoothStronglyConvex_ballEnvelope_witness`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_02002

open Filter Metric Set TauCeti Topology VariationalAnalysis
open scoped Pointwise RealInnerProductSpace

/-! ### Lower bounds, real coercion, infimal convolution, and convexity of the ball envelope -/

section EnvelopeBasic

variable {d : ℕ}

/-- Lower semicontinuous real objectives attain their minimum on `Metric.closedBall x t` for
`0 ≤ t`. -/
theorem realBrox_nonempty {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LowerSemicontinuous f) {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) : (realBrox f t x).Nonempty := by
  rw [← brox_erealOfReal]; exact brox_nonempty (lowerSemicontinuous_erealOfReal hf) ht x

/-- For `0 ≤ t`, the extended-real ball envelope minorizes the objective pointwise:
`ballEnvelope f t x ≤ f x`. -/
theorem ballEnvelope_le_self (f : EuclideanSpace ℝ (Fin d) → EReal) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : ballEnvelope f t x ≤ f x := by
  rw [ballEnvelope_def]; exact biInf_le f (mem_closedBall_self ht)

/-- For `0 ≤ t` and `f` bounded below on `Metric.closedBall x t`, `realBallEnvelope f t x ≤ f x`. -/
theorem realBallEnvelope_le_self {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hbdd : BddBelow (f '' Metric.closedBall x t)) :
    realBallEnvelope f t x ≤ f x := by
  rw [realBallEnvelope_def]; exact csInf_le hbdd ⟨x, mem_closedBall_self ht, rfl⟩

/-- For any continuous `f : ℝ^d → ℝ` and `0 ≤ t`, `realBallEnvelope f t x ≤ f x`. -/
theorem realBallEnvelope_le_self_of_continuous {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    realBallEnvelope f t x ≤ f x :=
  realBallEnvelope_le_self ht ((isCompact_closedBall x t).bddBelow_image hf.continuousOn)

/-- For continuous `f : ℝ^d → ℝ` and `0 ≤ t`, the extended-real ball envelope of `erealOfReal f`
coincides with the coerced real ball envelope `realBallEnvelope f t`. -/
theorem ballEnvelope_erealOfReal {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ballEnvelope (erealOfReal f) t x = (realBallEnvelope f t x : EReal) := by
  obtain ⟨u, hu⟩ := realBrox_nonempty hf.lowerSemicontinuous ht x
  have hu_er : u ∈ brox (erealOfReal f) t x := by rwa [brox_erealOfReal]
  rw [ballEnvelope_eq_of_mem_brox hu_er, realBallEnvelope_eq_of_mem_realBrox hu, erealOfReal_apply]

/-- Infimal-convolution representation `N_f^t = f □ δ_{B_t(0)}` for any objective `f > -∞` and
radius `t : ℝ`. -/
theorem ballEnvelope_eq_infConv_charIndicator {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hf : ∀ z, f z ≠ ⊥) (t : ℝ) :
    ballEnvelope f t = VariationalAnalysis.infConv f
      (VariationalAnalysis.charIndicator (Metric.closedBall 0 t)) := by
  ext x; rw [ballEnvelope_def, VariationalAnalysis.infConv_apply]; refine iInf_congr fun z ↦ ?_
  have hmem : z ∈ Metric.closedBall x t ↔
      x - z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  by_cases hz : z ∈ Metric.closedBall x t
  · simp [hz, hmem.1 hz]
  · have hxz : x - z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t := fun h ↦ hz (hmem.2 h)
    simp [hz, VariationalAnalysis.charIndicator_of_notMem hxz, EReal.add_top_of_ne_bot (hf z)]

/-- Commuted infimal-convolution representation `N_f^t = δ_{B_t(0)} □ f` for any objective `f > -∞`
and radius `t : ℝ`. -/
theorem ballEnvelope_eq_charIndicator_infConv {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hf : ∀ z, f z ≠ ⊥) (t : ℝ) :
    ballEnvelope f t = VariationalAnalysis.infConv
      (VariationalAnalysis.charIndicator (Metric.closedBall 0 t)) f := by
  rw [VariationalAnalysis.infConv_comm, ballEnvelope_eq_infConv_charIndicator hf]

/-- Epigraphical convexity preservation of the ball envelope: if `f > -∞` has convex epigraph, then
`ballEnvelope f t` has convex epigraph. -/
theorem convex_epigraph_ballEnvelope {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2}) (t : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | ballEnvelope f t p.1 ≤ p.2} := by
  rw [ballEnvelope_eq_infConv_charIndicator hf_bot t]
  exact VariationalAnalysis.convex_epigraph_infConv hf_bot
    (VariationalAnalysis.charIndicator_ne_bot _) hf_conv
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_closedBall 0 t))

/-- Real-valued convexity preservation: if `f : ℝ^d → ℝ` is convex on `Set.univ` and `0 ≤ t`, then
`realBallEnvelope f t` is convex on `Set.univ`. -/
theorem convexOn_realBallEnvelope {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {t : ℝ} (ht : 0 ≤ t) :
    ConvexOn ℝ Set.univ (realBallEnvelope f t) := by
  have hf_cont : Continuous f := continuousOn_univ.1 (by simpa using hf_conv.continuousOn_interior)
  rw [← convex_epigraph_erealOfReal_iff,
    show erealOfReal (realBallEnvelope f t) = ballEnvelope (erealOfReal f) t from
      funext fun x ↦ (ballEnvelope_erealOfReal hf_cont ht x).symm]
  exact convex_epigraph_ballEnvelope (fun z ↦ EReal.coe_ne_bot (f z))
    (convex_epigraph_erealOfReal_iff.2 hf_conv) t

end EnvelopeBasic

/-! ### `L`-smoothness and gradient formula of the ball envelope -/

section EnvelopeSmoothness

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}

private lemma gradient_eq_smul_and_normal_closedBall_of_mem_realBrox
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x u : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t) (hu : u ∈ realBrox f t x) :
    (∃ c : ℝ, 0 ≤ c ∧ gradient f u = c • (x - u)) ∧
      ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ t → ⟪gradient f u, w - (x - u)⟫ ≤ 0 := by
  obtain ⟨c, hc, hsub, _⟩ := exists_nonneg_realBrox_le hf_conv ht hu
  rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv u,
    mem_singleton_iff] at hsub
  refine ⟨⟨c, hc, hsub.symm⟩, fun w hw ↦ ?_⟩
  by_cases hg0 : gradient f u = 0
  · simp [hg0]
  · have hu_not_min : u ∉ minimizers (erealOfReal f) := fun hu_min ↦ by
      have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) u :=
        (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
          (innerₗ (EuclideanSpace ℝ (Fin d))) (isProperPotential_erealOfReal f)).2 hu_min
      rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv u,
        mem_singleton_iff] at hzero
      exact hg0 hzero.symm
    have hempty : Metric.closedBall x t ∩ minimizers (erealOfReal f) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z hz ↦ hu_not_min
        ((brox_subset_minimizers_of_inter_nonempty ⟨z, hz⟩).2 (by rwa [brox_erealOfReal]))
    have hnorm : ‖x - u‖ = t :=
      (existsUnique_mem_brox_and_norm_sub_eq (isProperPotential_erealOfReal f)
        (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous)
        (convex_epigraph_erealOfReal_iff.2 hf_conv) (by simp) ht.le hempty).2 u
        (by rwa [brox_erealOfReal])
    rw [← hsub, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
    have hcs : ⟪x - u, w⟫ ≤ t ^ 2 := by
      calc ⟪x - u, w⟫ ≤ ‖x - u‖ * ‖w‖ := real_inner_le_norm _ _
        _ = t * ‖w‖ := by rw [hnorm]
        _ ≤ t * t := mul_le_mul_of_nonneg_left hw ht.le
        _ = t ^ 2 := (sq t).symm
    exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith)

private lemma gradient_mem_subdifferential_realBallEnvelope (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 ≤ t)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f t x) :
    gradient f u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (erealOfReal (realBallEnvelope f t)) x := by
  rw [show erealOfReal (realBallEnvelope f t) = fun w ↦ (realBallEnvelope f t w : EReal) from
      funext (erealOfReal_def _), TauCeti.mem_subdifferential_coe_iff]
  intro y
  rw [realBallEnvelope_eq_of_mem_realBrox hu, innerₗ_apply_apply, real_inner_comm,
    realBallEnvelope_def]
  refine le_csInf ⟨f y, y, mem_closedBall_self ht, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have htan := hf_conv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt u) z
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hu_eq : u = x := sub_eq_zero.1 (norm_le_zero_iff.1 (mem_closedBall_iff_norm.1 hu.1))
    have hz_eq : z = y := sub_eq_zero.1 (norm_le_zero_iff.1 (mem_closedBall_iff_norm.1 hz))
    rwa [← hu_eq, ← hz_eq]
  · have hf_diff : Differentiable ℝ f := fun w ↦ (hLip.hasFDerivAt w).differentiableAt
    have hnc := (gradient_eq_smul_and_normal_closedBall_of_mem_realBrox
      hf_diff hf_conv ht_pos hu).2 (y - z)
      (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz)
    rw [show (y - z) - (x - u) = (y - x) - (z - u) by abel, inner_sub_right] at hnc
    linarith

private lemma norm_gradient_sub_le_of_mem_realBrox (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 ≤ t)
    {x₁ x₂ u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : u₁ ∈ realBrox f t x₁) (hu₂ : u₂ ∈ realBrox f t x₂) :
    ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖x₁ - x₂‖ := by
  rcases hLip.nonneg.eq_or_lt with rfl | hL_pos
  · exact (hLip.lipschitz u₁ u₂).trans (by simp)
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [sub_eq_zero.1 (norm_le_zero_iff.1 (mem_closedBall_iff_norm.1 hu₁.1)),
        sub_eq_zero.1 (norm_le_zero_iff.1 (mem_closedBall_iff_norm.1 hu₂.1))]
      exact hLip.lipschitz x₁ x₂
    · have hf_diff : Differentiable ℝ f := fun z ↦ (hLip.hasFDerivAt z).differentiableAt
      have hn₁ := (gradient_eq_smul_and_normal_closedBall_of_mem_realBrox
        hf_diff hf_conv ht_pos hu₁).2 (x₂ - u₂)
        (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hu₂.1)
      have hn₂ := (gradient_eq_smul_and_normal_closedBall_of_mem_realBrox
        hf_diff hf_conv ht_pos hu₂).2 (x₁ - u₁)
        (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hu₁.1)
      have hmono_nc : 0 ≤ ⟪gradient f u₁ - gradient f u₂, (x₁ - u₁) - (x₂ - u₂)⟫ := by
        rw [show (x₂ - u₂) - (x₁ - u₁) = -((x₁ - u₁) - (x₂ - u₂)) by abel,
          inner_neg_right] at hn₁
        rw [inner_sub_left]; linarith
      have hcoco := (baillon_haddad_iff hL_pos hLip.hasFDerivAt).1 ⟨hf_conv, hLip.lipschitz⟩ u₁ u₂
      have hmul := mul_le_mul_of_nonneg_left hcoco hL_pos.le
      rw [← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul] at hmul
      have hdecomp : ⟪gradient f u₁ - gradient f u₂, u₁ - u₂⟫ +
          ⟪gradient f u₁ - gradient f u₂, (x₁ - u₁) - (x₂ - u₂)⟫ =
          ⟪gradient f u₁ - gradient f u₂, x₁ - x₂⟫ := by
        rw [← inner_add_right]; congr 1; abel
      have hsq : ‖gradient f u₁ - gradient f u₂‖ ^ 2 ≤
          L * (‖gradient f u₁ - gradient f u₂‖ * ‖x₁ - x₂‖) :=
        (by nlinarith [mul_nonneg hL_pos.le hmono_nc] :
          ‖gradient f u₁ - gradient f u₂‖ ^ 2 ≤ L * ⟪gradient f u₁ - gradient f u₂, x₁ - x₂⟫).trans
          (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hL_pos.le)
      by_cases hgn0 : ‖gradient f u₁ - gradient f u₂‖ = 0
      · rw [hgn0]; positivity
      · exact le_of_mul_le_mul_left (by linarith [sq ‖gradient f u₁ - gradient f u₂‖])
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgn0))

private lemma hasLipschitzGrad_and_gradient_realBallEnvelope_aux (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.HasLipschitzGrad L (realBallEnvelope f t) (gradient (realBallEnvelope f t)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ u ∈ realBrox f t x,
        gradient (realBallEnvelope f t) x = gradient f u := by
  let uSel : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (realBrox_nonempty hLip.continuous.lowerSemicontinuous ht x).choose
  have huSel : ∀ x, uSel x ∈ realBrox f t x :=
    fun x ↦ (realBrox_nonempty hLip.continuous.lowerSemicontinuous ht x).choose_spec
  obtain ⟨_, hLip_g⟩ := VariationalAnalysis.hasLipschitzGrad_of_mem_subdifferential_lipschitz
    (h := erealOfReal (realBallEnvelope f t)) hLip.nonneg
    (fun x ↦ gradient_mem_subdifferential_realBallEnvelope hf_conv hLip ht (huSel x))
    (fun x₁ x₂ ↦ norm_gradient_sub_le_of_mem_realBrox hf_conv hLip ht (huSel x₁) (huSel x₂))
  rw [show (fun y ↦ (erealOfReal (realBallEnvelope f t) y).toReal) = realBallEnvelope f t by
    ext y; simp] at hLip_g
  have hgrad_eq_g : gradient (realBallEnvelope f t) = fun x ↦ gradient f (uSel x) :=
    funext fun x ↦ (hasGradientAt_iff_hasFDerivAt.2 (hLip_g.hasFDerivAt x)).gradient
  refine ⟨hgrad_eq_g.symm ▸ hLip_g, fun x u hu ↦ ?_⟩
  rw [congrFun hgrad_eq_g x]
  have hdiff0 := norm_gradient_sub_le_of_mem_realBrox hf_conv hLip ht (huSel x) hu
  rwa [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hdiff0

/-- Differentiability of `realBallEnvelope f t` for any convex `L`-smooth objective `f : ℝ^d → ℝ`
and radius `0 ≤ t`. -/
theorem differentiable_realBallEnvelope (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (realBallEnvelope f t) := fun x ↦
  ((hasLipschitzGrad_and_gradient_realBallEnvelope_aux hf_conv hLip ht).1.hasFDerivAt
    x).differentiableAt

/-- Preservation of `L`-smoothness by the ball envelope: if `f : ℝ^d → ℝ` is convex with
`L`-Lipschitz gradient and `0 ≤ t`, then `realBallEnvelope f t` has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_realBallEnvelope (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.HasLipschitzGrad L (realBallEnvelope f t) (gradient (realBallEnvelope f t)) :=
  (hasLipschitzGrad_and_gradient_realBallEnvelope_aux hf_conv hLip ht).1

/-- Envelope gradient evaluation formula: for convex `L`-smooth `f : ℝ^d → ℝ`, `0 ≤ t`, `x ∈ ℝ^d`,
and any `u ∈ realBrox f t x`, `gradient (realBallEnvelope f t) x = gradient f u`. -/
theorem gradient_realBallEnvelope_eq (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f t x) :
    gradient (realBallEnvelope f t) x = gradient f u :=
  (hasLipschitzGrad_and_gradient_realBallEnvelope_aux hf_conv hLip ht).2 x u hu

end EnvelopeSmoothness

/-! ### Global minimizer sets and optimal value of the ball envelope -/

section EnvelopeMinimizers

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- At any global minimizer `x_star ∈ realMinimizers f` and radius `0 ≤ t`,
`realBallEnvelope f t x_star = f x_star`. -/
theorem realBallEnvelope_eq_self_of_mem_realMinimizers {t : ℝ} (ht : 0 ≤ t)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f) :
    realBallEnvelope f t x_star = f x_star := by
  have hbdd : BddBelow (f '' Metric.closedBall x_star t) :=
    ⟨f x_star, by rintro _ ⟨z, _, rfl⟩; exact mem_realMinimizers_iff.1 hx_star z⟩
  exact le_antisymm (realBallEnvelope_le_self ht hbdd)
    (le_csInf ⟨f x_star, x_star, mem_closedBall_self ht, rfl⟩
      (by rintro _ ⟨z, _, rfl⟩; exact mem_realMinimizers_iff.1 hx_star z))

/-- Every global minimizer of `f` is a global minimizer of `realBallEnvelope f t` for `0 ≤ t`:
`realMinimizers f ⊆ realMinimizers (realBallEnvelope f t)`. -/
theorem realMinimizers_subset_realBallEnvelope {t : ℝ} (ht : 0 ≤ t) :
    realMinimizers f ⊆ realMinimizers (realBallEnvelope f t) := fun _ hx_star ↦ by
  rw [mem_realMinimizers_iff, realBallEnvelope_eq_self_of_mem_realMinimizers ht hx_star]
  exact fun y ↦ le_csInf ⟨f y, y, mem_closedBall_self ht, rfl⟩
    (by rintro _ ⟨z, _, rfl⟩; exact mem_realMinimizers_iff.1 hx_star z)

/-- Whenever `realMinimizers f` is nonempty and `0 ≤ t`, `realBallEnvelope f t` and `f` share the
same global minimum value: `realOptVal (realBallEnvelope f t) = realOptVal f`. -/
theorem realOptVal_realBallEnvelope {t : ℝ} (ht : 0 ≤ t) (hmin : (realMinimizers f).Nonempty) :
    realOptVal (realBallEnvelope f t) = realOptVal f := by
  obtain ⟨x_star, hx_star⟩ := hmin
  rw [← apply_eq_realOptVal_of_mem_realMinimizers
      (realMinimizers_subset_realBallEnvelope ht hx_star),
    realBallEnvelope_eq_self_of_mem_realMinimizers ht hx_star,
    apply_eq_realOptVal_of_mem_realMinimizers hx_star]

/-- Minkowski-sum characterization of the global minimizer set of `realBallEnvelope f t`: for lower
semicontinuous `f : ℝ^d → ℝ` with `(realMinimizers f).Nonempty` and `0 ≤ t`,
`realMinimizers (realBallEnvelope f t) = realMinimizers f + Metric.closedBall 0 t`. -/
theorem realMinimizers_realBallEnvelope_eq_add_closedBall (hf : LowerSemicontinuous f) {t : ℝ}
    (ht : 0 ≤ t) (hmin : (realMinimizers f).Nonempty) :
    realMinimizers (realBallEnvelope f t) = realMinimizers f + Metric.closedBall 0 t := by
  obtain ⟨x_star, hx_star⟩ := hmin
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨u, hu⟩ := realBrox_nonempty hf ht x
    have hfu_le : f u ≤ f x_star := by
      rw [← realBallEnvelope_eq_of_mem_realBrox hu,
        ← realBallEnvelope_eq_self_of_mem_realMinimizers ht hx_star]
      exact mem_realMinimizers_iff.1 hx x_star
    have hu_min : u ∈ realMinimizers f :=
      mem_realMinimizers_iff.2 fun z ↦ hfu_le.trans (mem_realMinimizers_iff.1 hx_star z)
    have hxu_ball : x - u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hu.1
    exact Set.mem_add.2 ⟨u, hu_min, x - u, hxu_ball, add_sub_cancel u x⟩
  · rcases Set.mem_add.1 hx with ⟨y, hy_min, v, hv_ball, rfl⟩
    have hy_in_ball : y ∈ Metric.closedBall (y + v) t := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv_ball
    have hbdd : BddBelow (f '' Metric.closedBall (y + v) t) :=
      ⟨f y, by rintro _ ⟨z, _, rfl⟩; exact mem_realMinimizers_iff.1 hy_min z⟩
    rw [mem_realMinimizers_iff]; intro w
    refine (csInf_le hbdd ⟨y, hy_in_ball, rfl⟩).trans ?_
    rw [← realBallEnvelope_eq_self_of_mem_realMinimizers ht hy_min]
    exact mem_realMinimizers_iff.1 (realMinimizers_subset_realBallEnvelope ht hy_min) w

/-- Distance sublevel characterization of the global minimizer set of `realBallEnvelope f t`: for
lower semicontinuous `f : ℝ^d → ℝ` with `(realMinimizers f).Nonempty` and `0 ≤ t`,
`realMinimizers (realBallEnvelope f t) = {x | Metric.infDist x (realMinimizers f) ≤ t}`. -/
theorem realMinimizers_realBallEnvelope_eq_infDist (hf : LowerSemicontinuous f) {t : ℝ}
    (ht : 0 ≤ t) (hmin : (realMinimizers f).Nonempty) :
    realMinimizers (realBallEnvelope f t) = {x | Metric.infDist x (realMinimizers f) ≤ t} := by
  rw [realMinimizers_realBallEnvelope_eq_add_closedBall hf ht hmin]; ext x; rw [mem_ofPred]
  refine ⟨fun hx ↦ ?_, fun hdist ↦ ?_⟩
  · rcases Set.mem_add.1 hx with ⟨y, hy, v, hv, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hy).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
  · obtain ⟨y, hy, hd⟩ := (isClosed_realMinimizers hf).exists_infDist_eq_dist hmin x
    exact Set.mem_add.2 ⟨y, hy, x - y, by
      rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, ← hd], add_sub_cancel y x⟩

end EnvelopeMinimizers

/-! ### Normalized gradient descent reformulation of `BPM` on the ball envelope -/

section NormalizedGDReformulation

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}

/-- Single-step normalized gradient descent representation of `realBrox`: if `f : ℝ^d → ℝ` is
convex and `L`-smooth, `0 < t`, `u ∈ realBrox f t x`, and `u ∉ realMinimizers f`, then
`gradient (realBallEnvelope f t) x ≠ 0` and
`u = x - (t / ‖gradient (realBallEnvelope f t) x‖) • gradient (realBallEnvelope f t) x`. -/
theorem eq_sub_smul_gradient_realBallEnvelope_of_mem_realBrox (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℝ} (ht : 0 < t)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f t x) (hu_not_min : u ∉ realMinimizers f) :
    gradient (realBallEnvelope f t) x ≠ 0 ∧
      u = x - (t / ‖gradient (realBallEnvelope f t) x‖) • gradient (realBallEnvelope f t) x := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hLip.hasFDerivAt z).differentiableAt
  have hgrad_env := gradient_realBallEnvelope_eq hf_conv hLip ht.le x hu
  have hg_ne : gradient f u ≠ 0 := fun hg0 ↦ hu_not_min <| by
    have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) u := by
      rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv u, mem_singleton_iff]
      exact hg0.symm
    have hmin_er : u ∈ minimizers (erealOfReal f) :=
      (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn
        (innerₗ (EuclideanSpace ℝ (Fin d))) (isProperPotential_erealOfReal f)).1 hzero
    rwa [minimizers_erealOfReal] at hmin_er
  have hu_not_min_er : u ∉ minimizers (erealOfReal f) := by rwa [minimizers_erealOfReal]
  have hempty : Metric.closedBall x t ∩ minimizers (erealOfReal f) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun z hz ↦ hu_not_min_er
      ((brox_subset_minimizers_of_inter_nonempty ⟨z, hz⟩).2 (by rwa [brox_erealOfReal]))
  have hnorm : ‖x - u‖ = t :=
    (existsUnique_mem_brox_and_norm_sub_eq (isProperPotential_erealOfReal f)
      (lowerSemicontinuous_erealOfReal hLip.continuous.lowerSemicontinuous)
      (convex_epigraph_erealOfReal_iff.2 hf_conv) (by simp) ht.le hempty).2 u
      (by rwa [brox_erealOfReal])
  obtain ⟨⟨c, hc, hgrad_c⟩, _⟩ :=
    gradient_eq_smul_and_normal_closedBall_of_mem_realBrox hf_diff hf_conv ht hu
  have hc_ne : c ≠ 0 := fun hc0 ↦ hg_ne (by simp [hgrad_c, hc0])
  have hnorm_g : ‖gradient f u‖ = c * t := by
    rw [hgrad_c, norm_smul, Real.norm_of_nonneg hc, hnorm]
  refine ⟨by rwa [hgrad_env], ?_⟩
  rw [hgrad_env, hnorm_g, hgrad_c, smul_smul,
    show t / (c * t) * c = 1 by field_simp [ht.ne', hc_ne], one_smul, sub_sub_cancel]

/-- Equivalence between `BPM` on a convex `L`-smooth objective `f : ℝ^d → ℝ` and normalized
gradient descent on `realBallEnvelope f (t k)`: whenever `0 < t k`,
`x (k + 1) ∈ realBrox f (t k) (x k)`, and `x (k + 1) ∉ realMinimizers f`,
`gradient (realBallEnvelope f (t k)) (x k) ≠ 0` and
`x (k + 1) = x k - (t k / ‖gradient (realBallEnvelope f (t k)) (x k)‖) •
  gradient (realBallEnvelope f (t k)) (x k)`. -/
theorem bpm_eq_normalizedGD_realBallEnvelope (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (ht : 0 < t k)
    (hx : x (k + 1) ∈ realBrox f (t k) (x k)) (hnot_min : x (k + 1) ∉ realMinimizers f) :
    gradient (realBallEnvelope f (t k)) (x k) ≠ 0 ∧
      x (k + 1) =
        x k - (t k / ‖gradient (realBallEnvelope f (t k)) (x k)‖) •
          gradient (realBallEnvelope f (t k)) (x k) :=
  eq_sub_smul_gradient_realBallEnvelope_of_mem_realBrox hf_conv hLip ht hx hnot_min

end NormalizedGDReformulation

/-! ### Adaptive and Polyak step-size identities and strongly convex smooth bounds -/

section AdaptiveAndPolyakStepsizes

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Envelope effective step-size identity: for convex `L`-smooth `f`, `0 ≤ t k`, and
`x (k + 1) ∈ realBrox f (t k) (x k)`,
`t k / ‖gradient (realBallEnvelope f (t k)) (x k)‖ = t k / ‖gradient f (x (k + 1))‖`. -/
theorem envelopeEffectiveStepsize_eq {L : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (ht : 0 ≤ t k)
    (hx : x (k + 1) ∈ realBrox f (t k) (x k)) :
    t k / ‖gradient (realBallEnvelope f (t k)) (x k)‖ = t k / ‖gradient f (x (k + 1))‖ := by
  rw [gradient_realBallEnvelope_eq hf_conv hLip ht (x k) hx]

/-- Under constant positive radius `t₀ > 0`, the effective `BPM` step size `t₀ / ‖gradient f (x k)‖`
increases across iterations as long as `gradient f (x (k + 1)) ≠ 0`. -/
theorem bpm_const_step_effectiveStepsize_le (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsRealBPMSeq f (fun _ ↦ t₀) x) {k : ℕ}
    (hg : gradient f (x (k + 1)) ≠ 0) :
    t₀ / ‖gradient f (x k)‖ ≤ t₀ / ‖gradient f (x (k + 1))‖ :=
  div_le_div_of_nonneg_left ht₀.le (norm_pos_iff.2 hg)
    (bpm_norm_gradient_le hf_diff hf_conv hseq (fun _ ↦ ht₀) k)

/-- Under constant positive radius `t₀ > 0` and `L`-smoothness, the ball-envelope step-size sequence
`k ↦ t₀ / ‖gradient (realBallEnvelope f t₀) (x k)‖` is non-decreasing while
`gradient f (x (k + 2)) ≠ 0`. -/
theorem bpm_const_step_envelopeStepsize_le {L : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsRealBPMSeq f (fun _ ↦ t₀) x) {k : ℕ}
    (hg : gradient f (x (k + 2)) ≠ 0) :
    t₀ / ‖gradient (realBallEnvelope f t₀) (x k)‖ ≤
      t₀ / ‖gradient (realBallEnvelope f t₀) (x (k + 1))‖ := by
  have hf_diff : Differentiable ℝ f := fun z ↦ (hLip.hasFDerivAt z).differentiableAt
  rw [gradient_realBallEnvelope_eq hf_conv hLip ht₀.le (x k) (hseq k),
    gradient_realBallEnvelope_eq hf_conv hLip ht₀.le (x (k + 1)) (hseq (k + 1))]
  exact bpm_const_step_effectiveStepsize_le hf_diff hf_conv ht₀ hseq hg

/-- Polyak step-size equivalence: for convex `L`-smooth `f`, `x_star ∈ realMinimizers f`, `0 ≤ t k`,
and `x (k + 1) ∈ realBrox f (t k) (x k)`, the Polyak step size of `realBallEnvelope f (t k)` at
`x k` equals the Polyak step size of `f` evaluated at the next iterate `x (k + 1)`. -/
theorem polyakStepsize_realBallEnvelope_eq {L : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f (gradient f)) (γ : ℝ) {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (ht : 0 ≤ t k) (hx_star : x_star ∈ realMinimizers f)
    (hx : x (k + 1) ∈ realBrox f (t k) (x k)) :
    TauCeti.polyakStepsize γ (realBallEnvelope f (t k) x_star) (realBallEnvelope f (t k))
        (gradient (realBallEnvelope f (t k)) (x k)) (x k) =
      TauCeti.polyakStepsize γ (f x_star) f (gradient f (x (k + 1))) (x (k + 1)) := by
  rw [TauCeti.polyakStepsize_def, TauCeti.polyakStepsize_def,
    realBallEnvelope_eq_of_mem_realBrox hx,
    realBallEnvelope_eq_self_of_mem_realMinimizers ht hx_star,
    gradient_realBallEnvelope_eq hf_conv hLip ht (x k) hx]

/-- Choosing radius `t k = (f (x (k + 1)) - f x_star) / ‖gradient f (x (k + 1))‖` makes the
effective step size `t k / ‖gradient f (x (k + 1))‖` recover the unrelaxed Polyak step size
exactly. -/
theorem envelopeEffectiveStepsize_eq_polyakStepsize {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (ht_eq : t k = (f (x (k + 1)) - f x_star) / ‖gradient f (x (k + 1))‖) :
    t k / ‖gradient f (x (k + 1))‖ =
      TauCeti.polyakStepsize 1 (f x_star) f (gradient f (x (k + 1))) (x (k + 1)) := by
  rw [ht_eq, TauCeti.polyakStepsize_def, one_mul, div_div, sq]

private lemma strongConvex_smooth_grad_norm_bounds {μ L : ℝ}
    (hf_sc : StrongConvexOn Set.univ μ f) (hLip : TauCeti.HasLipschitzGrad L f (gradient f))
    {x_star y : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    (hy_ne : y ≠ x_star) :
    μ * ‖y - x_star‖ ≤ ‖gradient f y‖ ∧ ‖gradient f y‖ ≤ L * ‖y - x_star‖ := by
  have hg_star : gradient f x_star = 0 := hLip.grad_eq_zero_of_isMin hx_star
  have hd_pos : 0 < ‖y - x_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hy_ne)
  have h1 := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hLip.hasFDerivAt y) x_star
  have h2 := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hLip.hasFDerivAt x_star) y
  rw [hg_star, inner_zero_left, add_zero] at h2
  rw [norm_sub_rev x_star y, show x_star - y = -(y - x_star) by abel, inner_neg_right] at h1
  have hcs := (by linarith : μ * ‖y - x_star‖ ^ 2 ≤ ⟪gradient f y, y - x_star⟫).trans
    (real_inner_le_norm (gradient f y) (y - x_star))
  exact ⟨le_of_mul_le_mul_right (by linarith [sq ‖y - x_star‖]) hd_pos,
    by simpa [hg_star] using hLip.lipschitz y x_star⟩

/-- Uniform two-sided bounds on the Polyak step size `(f (x (k + 1)) - f x_star) / ‖∇f(x_{k+1})‖^2`
when `f` is `μ`-strongly convex (`0 < μ`) and `L`-smooth and `x (k + 1) ≠ x_star`. -/
theorem polyakStepsize_bounds_of_strongConvexOn_hasLipschitzGrad {μ L : ℝ}
    (hf_sc : StrongConvexOn Set.univ μ f) (hLip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hμ : 0 < μ) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hx_star : x_star ∈ realMinimizers f)
    (hne : x (k + 1) ≠ x_star) :
    1 / (2 * L) ≤ (f (x (k + 1)) - f x_star) / ‖gradient f (x (k + 1))‖ ^ 2 ∧
      (f (x (k + 1)) - f x_star) / ‖gradient f (x (k + 1))‖ ^ 2 ≤ 1 / (2 * μ) := by
  let y := x (k + 1)
  have hd_pos : 0 < ‖y - x_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨hgrad_low, hgrad_upp⟩ := strongConvex_smooth_grad_norm_bounds hf_sc hLip hx_star hne
  have hgn_pos : 0 < ‖gradient f y‖ := (mul_pos hμ hd_pos).trans_le hgrad_low
  have hL_pos : 0 < L := pos_of_mul_pos_left (hgn_pos.trans_le hgrad_upp) hd_pos.le
  have hgn_sq_pos : 0 < ‖gradient f y‖ ^ 2 := sq_pos_of_pos hgn_pos
  have hself_L : ‖gradient f y‖ ^ 2 ≤ 2 * L * (f y - f x_star) :=
    hLip.norm_grad_sq_le_two_mul_sub_of_isMin hx_star y
  have htan := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hLip.hasFDerivAt y) x_star
  rw [norm_sub_rev x_star y, show x_star - y = -(y - x_star) by abel, inner_neg_right] at htan
  have hcs := real_inner_le_norm (gradient f y) (y - x_star)
  have hpl_μ : 2 * μ * (f y - f x_star) ≤ ‖gradient f y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : f y - f x_star ≤ ‖gradient f y‖ * ‖y - x_star‖ - μ / 2 * ‖y - x_star‖ ^ 2)
      (by positivity : 0 ≤ 2 * μ)
    nlinarith [sq_nonneg (‖gradient f y‖ - μ * ‖y - x_star‖)]
  exact ⟨(div_le_div_iff₀ (mul_pos two_pos hL_pos) hgn_sq_pos).2 (by linarith),
    (div_le_div_iff₀ hgn_sq_pos (mul_pos two_pos hμ)).2 (by linarith)⟩

/-- Two-sided bounds on the `BPM` effective step size `t k / ‖gradient f (x (k + 1))‖` when `f` is
`μ`-strongly convex (`0 < μ`) and `L`-smooth, `0 ≤ t k`, and `x (k + 1) ≠ x_star`. -/
theorem effectiveStepsize_bounds_of_strongConvexOn_hasLipschitzGrad {μ L : ℝ}
    (hf_sc : StrongConvexOn Set.univ μ f) (hLip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hμ : 0 < μ) {t : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} (ht : 0 ≤ t k)
    (hx_star : x_star ∈ realMinimizers f) (hne : x (k + 1) ≠ x_star) :
    t k / (L * ‖x (k + 1) - x_star‖) ≤ t k / ‖gradient f (x (k + 1))‖ ∧
      t k / ‖gradient f (x (k + 1))‖ ≤ t k / (μ * ‖x (k + 1) - x_star‖) := by
  have hd_pos : 0 < ‖x (k + 1) - x_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨hlow, hupp⟩ := strongConvex_smooth_grad_norm_bounds hf_sc hLip hx_star hne
  have hμd_pos : 0 < μ * ‖x (k + 1) - x_star‖ := mul_pos hμ hd_pos
  exact ⟨div_le_div_of_nonneg_left ht (hμd_pos.trans_le hlow) hupp,
    div_le_div_of_nonneg_left ht hμd_pos hlow⟩

/-- Coincidence of the Polyak and `BPM` effective step-size sandwich endpoints when
`t k = ‖x (k + 1) - x_star‖ / 2` and `x (k + 1) ≠ x_star`. -/
theorem effectiveStepsize_bounds_at_half_dist {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hne : x (k + 1) ≠ x_star) :
    (‖x (k + 1) - x_star‖ / 2) / (L * ‖x (k + 1) - x_star‖) = 1 / (2 * L) ∧
      (‖x (k + 1) - x_star‖ / 2) / (μ * ‖x (k + 1) - x_star‖) = 1 / (2 * μ) := by
  have hd_ne : ‖x (k + 1) - x_star‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  exact ⟨by field_simp [hd_ne, hL.ne'], by field_simp [hd_ne, hμ.ne']⟩

/-- Under constant positive radius `t₀ > 0`, once `‖x (k + 1) - x_star‖ < 2 * μ * t₀ / L` (with
`x (k + 1) ≠ x_star`), the lower bound `t₀ / (L * ‖x (k + 1) - x_star‖)` on the `BPM` effective
step size strictly surpasses the Polyak upper bound `1 / (2 * μ)`, so `BPM` takes strictly larger
steps than the Polyak step size. -/
theorem polyakStepsize_lt_effectiveStepsize_of_norm_sub_lt {μ L t₀ : ℝ}
    (hf_sc : StrongConvexOn Set.univ μ f) (hLip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hμ : 0 < μ) (ht₀ : 0 < t₀) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hx_star : x_star ∈ realMinimizers f)
    (hne : x (k + 1) ≠ x_star) (hdist : ‖x (k + 1) - x_star‖ < 2 * μ * t₀ / L) :
    1 / (2 * μ) < t₀ / (L * ‖x (k + 1) - x_star‖) ∧
      (f (x (k + 1)) - f x_star) / ‖gradient f (x (k + 1))‖ ^ 2 <
        t₀ / ‖gradient f (x (k + 1))‖ := by
  have hd_pos : 0 < ‖x (k + 1) - x_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨hlow, hupp⟩ := strongConvex_smooth_grad_norm_bounds hf_sc hLip hx_star hne
  have hL_pos : 0 < L := pos_of_mul_pos_left ((mul_pos hμ hd_pos).trans_le (hlow.trans hupp))
    hd_pos.le
  have hlt : 1 / (2 * μ) < t₀ / (L * ‖x (k + 1) - x_star‖) :=
    (div_lt_div_iff₀ (mul_pos two_pos hμ) (mul_pos hL_pos hd_pos)).2
      (by linarith [(lt_div_iff₀ hL_pos).1 hdist])
  exact ⟨hlt, (polyakStepsize_bounds_of_strongConvexOn_hasLipschitzGrad hf_sc hLip hμ hx_star
    hne).2.trans_lt (hlt.trans_le (effectiveStepsize_bounds_of_strongConvexOn_hasLipschitzGrad
    hf_sc hLip hμ (t := fun _ ↦ t₀) ht₀.le hx_star hne).1)⟩

end AdaptiveAndPolyakStepsizes

/-! ### Anisotropic `(μ < L)` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with genuine anisotropic conditioning
`μ = 1 < L = 2` (`¬ HasLipschitzGrad 1 f (gradient f)`), instantiating `L`-smoothness of the ball
envelope, strict enlargement of the global minimizer set, the normalized gradient descent update,
Polyak step-size equivalence, and non-degenerate two-sided sandwich bounds. -/
theorem exists_smoothStronglyConvex_ballEnvelope_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ f ∧ StrongConvexOn Set.univ 1 f ∧
      TauCeti.HasLipschitzGrad 2 f (gradient f) ∧ ¬ TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      TauCeti.HasLipschitzGrad 2 (realBallEnvelope f (1 / 2))
        (gradient (realBallEnvelope f (1 / 2))) ∧
      realMinimizers f = {0} ∧
      realMinimizers (realBallEnvelope f (1 / 2)) = Metric.closedBall 0 (1 / 2) ∧
      realMinimizers f ⊂ realMinimizers (realBallEnvelope f (1 / 2)) ∧
      IsRealBPMSeq f (fun _ ↦ (1 / 2 : ℝ)) x ∧
      x 0 = EuclideanSpace.single 0 2 ∧ x 1 ∉ realMinimizers f ∧
      gradient (realBallEnvelope f (1 / 2)) (x 0) ≠ 0 ∧
      x 1 = x 0 - ((1 / 2 : ℝ) / ‖gradient (realBallEnvelope f (1 / 2)) (x 0)‖) •
        gradient (realBallEnvelope f (1 / 2)) (x 0) ∧
      TauCeti.polyakStepsize 1 (realBallEnvelope f (1 / 2) 0) (realBallEnvelope f (1 / 2))
          (gradient (realBallEnvelope f (1 / 2)) (x 0)) (x 0) =
        TauCeti.polyakStepsize 1 (f 0) f (gradient f (x 1)) (x 1) ∧
      (1 / (2 * (2 : ℝ)) ≤ (f (x 1) - f 0) / ‖gradient f (x 1)‖ ^ 2 ∧
        (f (x 1) - f 0) / ‖gradient f (x 1)‖ ^ 2 ≤ 1 / (2 * (1 : ℝ))) ∧
      ((1 / 2 : ℝ) / (2 * ‖x 1 - 0‖) ≤ (1 / 2 : ℝ) / ‖gradient f (x 1)‖ ∧
        (1 / 2 : ℝ) / ‖gradient f (x 1)‖ ≤ (1 / 2 : ℝ) / (1 * ‖x 1 - 0‖)) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by dsimp [e₁]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2 + ⟪e₁, z⟫ ^ 2 / 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z + ⟪e₁, z⟫ • e₁
  have hfd_q : ∀ z, HasFDerivAt (fun w ↦ ⟪e₁, w⟫ ^ 2 / 2)
      (innerSL ℝ (⟪e₁, z⟫ • e₁)) z := fun z ↦ by
    convert (((innerSL ℝ e₁).hasFDerivAt (x := z)).mul
      ((innerSL ℝ e₁).hasFDerivAt (x := z))).const_mul (1 / 2 : ℝ) using 1
    · ext w; simp; ring
    · ext v; simp [innerSL_apply_apply]; ring
  have hfd_f : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦
    ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt z).add (hfd_q z)).congr_fderiv
      (by ext v; simp [g])
  have hLip_g : TauCeti.HasLipschitzGrad 2 f g := ⟨by norm_num, hfd_f, fun u v ↦ by
    rw [show g u - g v = (u - v) + ⟪e₁, u - v⟫ • e₁ by
      dsimp [g]; rw [inner_sub_right, sub_smul]; abel]
    have htri := norm_add_le (u - v) (⟪e₁, u - v⟫ • e₁)
    rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one] at htri
    have hcs : |⟪e₁, u - v⟫| ≤ ‖u - v‖ := by
      simpa [he₁_norm] using abs_real_inner_le_norm e₁ (u - v)
    linarith⟩
  have hgrad_g : gradient f = g :=
    funext fun z ↦ (hasGradientAt_iff_hasFDerivAt.2 (hfd_f z)).gradient
  have hLip : TauCeti.HasLipschitzGrad 2 f (gradient f) := hgrad_g.symm ▸ hLip_g
  have hnot_Lip1 : ¬ TauCeti.HasLipschitzGrad 1 f (gradient f) := fun h1 ↦ by
    have hle := h1.lipschitz e₁ 0
    rw [hgrad_g] at hle; dsimp [g] at hle
    rw [real_inner_self_eq_norm_sq, he₁_norm, inner_zero_right, zero_smul, add_zero, sub_zero,
      one_pow, one_smul, ← two_smul ℝ e₁, norm_smul, Real.norm_ofNat, he₁_norm, sub_zero,
      he₁_norm] at hle
    norm_num at hle
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex, show (fun z ↦ f z - 1 / 2 * ‖z‖ ^ 2) =
      (fun z ↦ ⟪e₁, z⟫ ^ 2 / 2) by ext z; dsimp [f]; ring,
      convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
        (fun z _ ↦ (hfd_q z).hasFDerivWithinAt)]
    intro u _ v _
    simp only [sub_apply, innerSL_apply_apply, real_inner_smul_left, inner_sub_right]
    nlinarith [sq_nonneg (⟪e₁, u⟫ - ⟪e₁, v⟫)]
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.1 (hf_sc.mono zero_le_one)
  have hLip_env := hasLipschitzGrad_realBallEnvelope hf_conv hLip (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hmin_f : realMinimizers f = {0} := by
    ext z; rw [mem_realMinimizers_iff, mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz0 y ↦ by
      subst hz0; dsimp [f]; rw [norm_zero, inner_zero_right, zero_pow two_ne_zero, zero_div,
        add_zero]; positivity⟩
    have hle : ‖z‖ ^ 2 / 2 + ⟪e₁, z⟫ ^ 2 / 2 ≤ 0 := by simpa [f] using hz 0
    exact norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (by nlinarith [sq_nonneg ⟪e₁, z⟫]) (sq_nonneg ‖z‖)))
  have h0_min : (0 : EuclideanSpace ℝ (Fin 2)) ∈ realMinimizers f := hmin_f ▸ mem_singleton 0
  have hmin_env : realMinimizers (realBallEnvelope f (1 / 2)) = Metric.closedBall 0 (1 / 2) := by
    rw [realMinimizers_realBallEnvelope_eq_add_closedBall hLip.continuous.lowerSemicontinuous
      (by norm_num) ⟨0, h0_min⟩, hmin_f, singleton_add]; simp
  have hssub : realMinimizers f ⊂ realMinimizers (realBallEnvelope f (1 / 2)) := by
    rw [hmin_f, hmin_env, ssubset_iff_subset_ne]
    refine ⟨singleton_subset_iff.2 (mem_closedBall_self (by norm_num)), fun heq ↦ ?_⟩
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    have hp_norm : ‖p‖ = 1 / 2 := by
      dsimp [p]; rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    have hp0 : p = 0 := mem_singleton_iff.1 (heq ▸ by
      rw [Metric.mem_closedBall, dist_zero_right, hp_norm])
    rw [hp0, norm_zero] at hp_norm; norm_num at hp_norm
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  obtain ⟨x_er, hx0_eq, hseq_er⟩ := exists_isBPMSeq
    (lowerSemicontinuous_erealOfReal hLip.continuous.lowerSemicontinuous)
    (fun _ ↦ by norm_num : ∀ _ : ℕ, (0 : ℝ) ≤ 1 / 2) x₀
  have hseq : IsRealBPMSeq f (fun _ ↦ (1 / 2 : ℝ)) x_er := isBPMSeq_erealOfReal_iff.1 hseq_er
  have hx1_not_min : x_er 1 ∉ realMinimizers f := by
    rw [hmin_f, mem_singleton_iff]; intro hx1_zero
    have hball : x_er 1 ∈ Metric.closedBall (x_er 0) (1 / 2) := (hseq 0).1
    have hx0_norm : ‖x₀‖ = 2 := by
      dsimp [x₀]; rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    rw [hx1_zero, hx0_eq, Metric.mem_closedBall, dist_zero_left, hx0_norm] at hball
    norm_num at hball
  have hx1_ne : x_er 1 ≠ 0 := fun h0 ↦ hx1_not_min (h0 ▸ h0_min)
  obtain ⟨hgrad_ne, hngd⟩ := bpm_eq_normalizedGD_realBallEnvelope hf_conv hLip
    (t := fun _ ↦ (1 / 2 : ℝ)) (k := 0) (by norm_num) (hseq 0) hx1_not_min
  exact ⟨f, x_er, hf_conv, hf_sc, hLip, hnot_Lip1, hLip_env, hmin_f, hmin_env, hssub, hseq,
    hx0_eq, hx1_not_min, hgrad_ne, hngd,
    polyakStepsize_realBallEnvelope_eq hf_conv hLip 1 (t := fun _ ↦ (1 / 2 : ℝ)) (k := 0)
      (by norm_num) h0_min (hseq 0),
    polyakStepsize_bounds_of_strongConvexOn_hasLipschitzGrad hf_sc hLip zero_lt_one
      (x := x_er) (k := 0) h0_min hx1_ne,
    effectiveStepsize_bounds_of_strongConvexOn_hasLipschitzGrad hf_sc hLip zero_lt_one
      (t := fun _ ↦ (1 / 2 : ℝ)) (x := x_er) (k := 0) (by norm_num) h0_min hx1_ne⟩

end Papers.arxiv_2502_02002

end
