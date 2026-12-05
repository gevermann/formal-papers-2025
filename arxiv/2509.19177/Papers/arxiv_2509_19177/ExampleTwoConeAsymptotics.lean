module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_19177.AlphaStableIntegrals
public import Papers.arxiv_2509_19177.LyapunovAsymptotics

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.LiminfLimsup

/-!
# Example 4.2 (Part I): Negatively Skewed $\alpha$-Stable Kernels and Cone Asymptotics

This module sets up the multivariate $\alpha$-stable jump kernels on negatively skewed cones,
inward radial drift fields, closed-form growth functions, drift domination, and
small-ball-to-drift asymptotics from Example 4.2 (Section 4) of Yana Mokanu, *On ergodic property
of some Lévy-type processes in $\mathbb{R}^d$* (`arXiv:2509.19177v1`):

- **Smooth origin cutoff, kernel, inward drift, and annulus comparison function**:
  `originCutoff`, `skewConeAlphaStableKernel`, `radialNegDrift`, `phiAnnCone`.
- **Lévy-measure, domain, local boundedness, and drift bound**:
  `isLevyMeasure_skewConeAlphaStableKernel`, `mem_levyTypeDomain_skewConeAlphaStableKernel`,
  `bddAbove_levyTypeOp_skewConeAlphaStableKernel`, `driftGen_skewConeAlphaStableKernel_le`.
- **Exact closed-form growth formulas outside the unit ball**:
  `phiBallPos_skewConeAlphaStableKernel_eq`, `phiAnnCone_skewConeAlphaStableKernel_gt_one`,
  `phiAnnCone_skewConeAlphaStableKernel_eq_one`, `phiAnnCone_skewConeAlphaStableKernel_lt_one`,
  `phiBig_eq_mul_phiAnnCone`, `phiDrift_eq_max_phiAnnCone`,
  `phiLarge_skewConeAlphaStableKernel_eq`.
- **Ball-to-drift ratios and drift lower bounds**:
  `cTildeDriftPos_skewConeAlphaStableKernel_eq_zero`,
  `cTildeDriftNeg_skewConeAlphaStableKernel_eq_zero`, `eventually_phiDrift_eq_gt_one`,
  `hasDriftLowerBound_skewCone_gt_one`, `eventually_phiDrift_eq_eq_one`,
  `hasDriftLowerBound_skewCone_eq_one`, `eventually_phiDrift_eq_lt_one`,
  `hasDriftLowerBound_skewCone_lt_one`.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Section 4, Example 4.2.

## Formalization notes

- In Example 4.2, a radially symmetric $\alpha$-stable kernel has vanishing annulus drift
  integral, and $\ell(x) = |x|^\eta$ requires an explicit inward direction $-\|x\|^\eta e_x$
  (`radialNegDrift`, $\eta > 0$) as well as restricting the jump measure to `negCone x ζ₀`
  (`skewConeAlphaStableKernel`, with smooth origin cutoff `originCutoff x` vanishing near $0$ and
  equal to $1$ for $\|x\| \ge 1$ so `x ↦ q(x, ξ)` is continuous at $0$) with $1/2 \le \zeta_0 < 1$,
  $p < \alpha$, and $\gamma_{\mathrm{drift}} \le p$ (or $\min$ exponent).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### Common Filter and Weight Helpers -/

section Helpers

/-- The cobounded filter on `EuclideanSpace ℝ (Fin d)` is nontrivial whenever `0 < d`. -/
lemma cobounded_neBot_dim {d : ℕ} (hd : 0 < d) :
    (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := by
  rw [Filter.hasBasis_cobounded_norm.neBot_iff]
  intro R _
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  refine ⟨(max R 0) • e, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (le_max_right R 0),
    show ‖e‖ = 1 by simp [e], mul_one]
  exact le_max_left R 0

/-- For every threshold `R : ℝ`, `R < ‖x‖` holds eventually along `cobounded`. -/
lemma eventually_norm_gt_cobounded {d : ℕ} (R : ℝ) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)), R < ‖x‖ :=
  tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)

private lemma volume_singleton_zero {d : ℕ} (hd : 0 < d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; exact measure_singleton 0

/-- Negative norm powers `‖x‖ ^ q` (`q < 0`) tend to `0` along `cobounded`. -/
lemma tendsto_norm_rpow_zero_of_neg {d : ℕ} {q : ℝ} (hq : q < 0) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
  ((tendsto_rpow_neg_atTop (neg_pos.mpr hq)).congr fun r ↦ by
    rw [neg_neg]).comp tendsto_norm_cobounded_atTop

/-- Evaluation of an `ENNReal.ofReal` ratio `limsup` along `cobounded` from real-valued ratio
convergence in positive dimension `0 < d`. -/
lemma limsup_ofReal_div_eq_of_tendsto {d : ℕ} (hd : 0 < d)
    (num den : EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ}
    (hnum : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 ≤ num x)
    (hden : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < den x)
    (htend : Tendsto (fun x ↦ num x / den x) (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 c)) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x))
      (cobounded (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal c := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  have hcongr : (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x)) =ᶠ[
      cobounded (EuclideanSpace ℝ (Fin d))] fun x ↦ ENNReal.ofReal (num x / den x) := by
    filter_upwards [hnum, hden] with x _ hdx; exact (ENNReal.ofReal_div_of_pos hdx).symm
  rw [Filter.limsup_congr hcongr]
  exact ((ENNReal.continuous_ofReal.tendsto c).comp htend).limsup_eq

private lemma one_add_norm_sq_rpow_le_on_closedBall {d : ℕ} (β R : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 R) :
    (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ max 1 ((1 + (max R 0) ^ 2) ^ (β / 2)) := by
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left R 0)
  have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have h12 : 1 + ‖x‖ ^ 2 ≤ 1 + (max R 0) ^ 2 := by gcongr
  rcases le_or_gt 0 (β / 2) with hβ | hβ
  · exact (Real.rpow_le_rpow (by positivity) h12 hβ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1 hβ.le).trans_eq (Real.one_rpow _)
      |>.trans (le_max_left _ _)

/-- Lower bound `‖x‖ ^ β ≤ (1 + ‖x‖ ^ 2) ^ (β / 2)` for `0 ≤ β`. -/
lemma norm_rpow_le_one_add_norm_sq_rpow {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ β ≤ (1 + ‖x‖ ^ 2) ^ (β / 2) := by
  have hsq : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hrpow := Real.rpow_le_rpow (sq_nonneg ‖x‖) hsq (div_nonneg hβ zero_le_two)
  have heq : (‖x‖ ^ 2) ^ (β / 2) = ‖x‖ ^ β := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat]; ring_nf
  exact heq ▸ hrpow

end Helpers

/-! ### Multivariate $\alpha$-Stable Jump Kernels on Negatively Skewed Cones -/

section ExampleTwoCone

/-- Smooth radial origin cutoff $\chi_0(x) = \eta(2\|x\|^2 - 1)$ vanishing on `ball 0 (1 / 2)` and
equal to $1$ for $\|x\| \ge 1$. -/
def originCutoff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition (2 * ‖x‖ ^ 2 - 1)

/-- Definitional unfolding of `originCutoff`. -/
theorem originCutoff_def {d : ℕ} :
    (originCutoff : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) := rfl

/-- Pointwise evaluation of `originCutoff`. -/
@[simp, grind =]
theorem originCutoff_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    originCutoff x = Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) := rfl

/-- Nonnegativity of `originCutoff`. -/
theorem originCutoff_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ originCutoff x :=
  Real.smoothTransition.nonneg _

/-- Upper bound `originCutoff x ≤ 1`. -/
theorem originCutoff_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : originCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `originCutoff` vanishes identically on `‖x‖ ≤ 1 / 2`. -/
theorem originCutoff_eq_zero_of_le_half {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1 / 2) : originCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])

/-- `originCutoff` equals `1` outside the open unit ball (`1 ≤ ‖x‖`). -/
theorem originCutoff_eq_one_of_one_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ ‖x‖) : originCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

/-- Continuity of `originCutoff`. -/
theorem continuous_originCutoff {d : ℕ} :
    Continuous (originCutoff : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Real.smoothTransition.continuous.comp
    ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const)

/-- Multivariate $\alpha$-stable jump kernel restricted to the negatively skewed cone
$\{u \mid \langle x, u \rangle \le -\zeta_0 \|x\| \|u\|\}$ with smooth state-dependent intensity
$\chi_0(x)(1 + \|x\|^2)^{\beta / 2}$. -/
def skewConeAlphaStableKernel (d : ℕ) (α β ζ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (negCone x ζ₀)).withDensity
    (fun u : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖u‖ ^ (-(d : ℝ) - α)))

/-- Definitional unfolding of `skewConeAlphaStableKernel`. -/
theorem skewConeAlphaStableKernel_def (d : ℕ) (α β ζ₀ : ℝ) :
    skewConeAlphaStableKernel d α β ζ₀ = fun x : EuclideanSpace ℝ (Fin d) ↦
      (volume.restrict (negCone x ζ₀)).withDensity
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖u‖ ^ (-(d : ℝ) - α))) :=
  rfl

/-- Pointwise evaluation of `skewConeAlphaStableKernel`. -/
@[simp, grind =]
theorem skewConeAlphaStableKernel_apply (d : ℕ) (α β ζ₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    skewConeAlphaStableKernel d α β ζ₀ x =
      (volume.restrict (negCone x ζ₀)).withDensity
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖u‖ ^ (-(d : ℝ) - α))) :=
  rfl

/-- Inward radial drift vector field $\ell(x) = -\|x\|^\eta e_x$ on $\mathbb{R}^d$. -/
def radialNegDrift {d : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(‖x‖ ^ η) • unitVec x

/-- Definitional unfolding of `radialNegDrift`. -/
theorem radialNegDrift_def {d : ℕ} (η : ℝ) :
    (radialNegDrift η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ -(‖x‖ ^ η) • unitVec x := rfl

/-- Pointwise evaluation of `radialNegDrift`. -/
@[simp, grind =]
theorem radialNegDrift_apply {d : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialNegDrift η x = -(‖x‖ ^ η * ‖x‖⁻¹) • x := by
  rw [radialNegDrift_def]
  dsimp only
  rw [unitVec_apply, neg_smul, neg_smul, smul_smul]

/-- Directional unit-vector representation of `radialNegDrift`. -/
theorem radialNegDrift_eq {d : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialNegDrift η x = -(‖x‖ ^ η) • unitVec x := rfl

/-- Annulus first-moment comparison function
$\phi^{\mathrm{ann}}_\tau(x) = \|x\|^{p - 1} \int_{\mathcal{A}(\|x\|^\tau, \|x\|)} \|u\|\,
\nu(x, \mathrm{d}u)$ for `skewConeAlphaStableKernel d α β ζ₀`. -/
def phiAnnCone (d : ℕ) (α β ζ₀ p tau : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ (p - 1) *
    ∫ u in annulus0 (‖x‖ ^ tau) ‖x‖, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x)

/-- Definitional unfolding of `phiAnnCone`. -/
theorem phiAnnCone_def (d : ℕ) (α β ζ₀ p tau : ℝ) :
    phiAnnCone d α β ζ₀ p tau = fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ (p - 1) *
        ∫ u in annulus0 (‖x‖ ^ tau) ‖x‖, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x) := rfl

/-- Pointwise evaluation of `phiAnnCone`. -/
@[grind =]
theorem phiAnnCone_apply (d : ℕ) (α β ζ₀ p tau : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiAnnCone d α β ζ₀ p tau x =
      ‖x‖ ^ (p - 1) *
        ∫ u in annulus0 (‖x‖ ^ tau) ‖x‖, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x) := rfl

private abbrev coneWeight {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  originCutoff x * (1 + ‖x‖ ^ 2) ^ (β / 2)

private lemma coneWeight_nonneg {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ coneWeight β x :=
  mul_nonneg (originCutoff_nonneg x) (by positivity)

private lemma coneWeight_eq_of_one_le {d : ℕ} (β : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ ‖x‖) : coneWeight β x = (1 + ‖x‖ ^ 2) ^ (β / 2) := by
  rw [coneWeight, originCutoff_eq_one_of_one_le hx, one_mul]

private lemma coneWeight_le_on_closedBall {d : ℕ} (β R : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 R) :
    coneWeight β x ≤ max 1 ((1 + (max R 0) ^ 2) ^ (β / 2)) :=
  (mul_le_of_le_one_left (by positivity) (originCutoff_le_one x)).trans
    (one_add_norm_sq_rpow_le_on_closedBall β R hx)

private abbrev coneDensity (d : ℕ) (α β : ℝ) (x u : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (coneWeight β x * ‖u‖ ^ (-(d : ℝ) - α))

private lemma measurable_coneDensity (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (coneDensity d α β x) := by
  fun_prop

private lemma integrableOn_skewConeAlphaStableKernel_iff {d : ℕ}
    (α β ζ₀ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IntegrableOn g s (skewConeAlphaStableKernel d α β ζ₀ x) ↔
      IntegrableOn (fun u ↦ g u * (coneWeight β x * ‖u‖ ^ (-(d : ℝ) - α)))
        (s ∩ negCone x ζ₀) volume := by
  rw [skewConeAlphaStableKernel_apply]
  change Integrable g
      (((volume.restrict (negCone x ζ₀)).withDensity (coneDensity d α β x)).restrict s) ↔
    Integrable (fun u ↦ g u * (coneWeight β x * ‖u‖ ^ (-(d : ℝ) - α)))
      (volume.restrict (s ∩ negCone x ζ₀))
  rw [restrict_withDensity hs, Measure.restrict_restrict hs,
    integrable_withDensity_iff (measurable_coneDensity d α β x)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (coneWeight_nonneg β x) (Real.rpow_nonneg (norm_nonneg u) _))]

private lemma setIntegral_skewConeAlphaStableKernel_eq {d : ℕ}
    (α β ζ₀ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ u in s, g u ∂(skewConeAlphaStableKernel d α β ζ₀ x) =
      coneWeight β x * ∫ u in s ∩ negCone x ζ₀, g u * ‖u‖ ^ (-(d : ℝ) - α) ∂volume := by
  rw [skewConeAlphaStableKernel_apply]
  change ∫ u in s, g u ∂((volume.restrict (negCone x ζ₀)).withDensity (coneDensity d α β x)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_coneDensity d α β x)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hs]
  have hrew : (fun u : EuclideanSpace ℝ (Fin d) ↦ (coneDensity d α β x u).toReal • g u) =
      fun u ↦ coneWeight β x * (g u * ‖u‖ ^ (-(d : ℝ) - α)) := by
    ext u
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (coneWeight_nonneg β x) (Real.rpow_nonneg (norm_nonneg u) _)), smul_eq_mul]
    ring
  rw [hrew, Measure.restrict_restrict hs, integral_const_mul]

private lemma norm_radialNegDrift_eq {d : ℕ} (η : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖radialNegDrift η x‖ = ‖x‖ ^ η := by
  rw [radialNegDrift_eq, norm_smul, norm_neg,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) η), norm_unitVec_of_ne_zero hx, mul_one]

private lemma angleCos_radialNegDrift_eq {d : ℕ} (η : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    angleCos x (radialNegDrift η x) = -1 := by
  have hc_pos : 0 < ‖x‖ ^ η := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) η
  have hnorm : ‖-(‖x‖ ^ η) • unitVec x‖ = ‖x‖ ^ η := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hc_pos.le, norm_unitVec_of_ne_zero hx, mul_one]
  have hunit : unitVec (radialNegDrift η x) = -unitVec x := by
    rw [radialNegDrift_eq, unitVec_apply, hnorm, neg_smul, smul_neg, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [angleCos_apply, hunit, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_unitVec_of_ne_zero hx, one_pow]

/-- For every $d > 0$, $0 < \alpha < 2$, $\beta, \zeta_0 \in \mathbb{R}$, and
$x \in \mathbb{R}^d$, `skewConeAlphaStableKernel d α β ζ₀ x` is a Lévy measure. -/
theorem isLevyMeasure_skewConeAlphaStableKernel {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (β ζ₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsLevyMeasure (skewConeAlphaStableKernel d α β ζ₀ x) := by
  refine ⟨?_, ?_⟩
  · rw [skewConeAlphaStableKernel_apply, withDensity_apply _ isClosed_singleton.measurableSet]
    exact setLIntegral_measure_zero _ _
      (le_antisymm ((Measure.restrict_apply_le _ _).trans (volume_singleton_zero hd).le) bot_le)
  · rw [skewConeAlphaStableKernel_apply,
      lintegral_withDensity_eq_lintegral_mul (volume.restrict (negCone x ζ₀))
        (measurable_coneDensity d α β x) (by fun_prop)]
    refine (setLIntegral_le_lintegral (negCone x ζ₀) _).trans_lt ?_
    have hball_int :=
      (integrableOn_ball_alphaStable_sq hd hα2 zero_le_one).const_mul (coneWeight β x)
    have hcompl_int :=
      (integrableOn_complBall_alphaStable_rpow hd hα0 zero_lt_one).const_mul (coneWeight β x)
    have h1 : ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        coneDensity d α β x u * ENNReal.ofReal (min (‖u‖ ^ 2) 1) ∂volume < ⊤ := by
      refine lt_of_le_of_lt
        (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u _ ↦ ?_)) hball_int.2
      rw [← ENNReal.ofReal_mul (mul_nonneg (coneWeight_nonneg β x)
        (Real.rpow_nonneg (norm_nonneg u) _)), Real.eNorm_eq_ofReal (mul_nonneg
        (coneWeight_nonneg β x) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := mul_le_mul_of_nonneg_left (min_le_left (‖u‖ ^ 2) 1)
        (mul_nonneg (coneWeight_nonneg β x) (Real.rpow_nonneg (norm_nonneg u) (-(d : ℝ) - α)))
      linarith
    have h2 : ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
        coneDensity d α β x u * ENNReal.ofReal (min (‖u‖ ^ 2) 1) ∂volume < ⊤ := by
      refine lt_of_le_of_lt
        (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u _ ↦ ?_)) hcompl_int.2
      rw [← ENNReal.ofReal_mul (mul_nonneg (coneWeight_nonneg β x)
        (Real.rpow_nonneg (norm_nonneg u) _)), Real.eNorm_eq_ofReal (mul_nonneg
        (coneWeight_nonneg β x) (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
          (Real.rpow_nonneg (norm_nonneg u) _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmin : min (‖u‖ ^ 2) 1 ≤ ‖u‖ ^ (0 : ℝ) := by
        rw [Real.rpow_zero]; exact min_le_right _ _
      have hle := mul_le_mul_of_nonneg_left hmin
        (mul_nonneg (coneWeight_nonneg β x) (Real.rpow_nonneg (norm_nonneg u) (-(d : ℝ) - α)))
      linarith
    rw [← lintegral_add_compl _ measurableSet_ball]
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

/-- For $0 < p$, $p < \alpha < 2$, and $\beta, \zeta_0 \in \mathbb{R}$, every
radial power Lyapunov function $V(x) = 1 + \varphi(x)^p$ belongs to
`levyTypeDomain (skewConeAlphaStableKernel d α β ζ₀)`. -/
theorem mem_levyTypeDomain_skewConeAlphaStableKernel {d : ℕ} (hd : 0 < d)
    {p α : ℝ} (hp0 : 0 < p) (hpα : p < α) (hα2 : α < 2)
    (β ζ₀ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    radialPowerLyapunov p φ ∈ levyTypeDomain (skewConeAlphaStableKernel d α β ζ₀) := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff hp0
    (isLevyMeasure_skewConeAlphaStableKernel hd (hp0.trans hpα) hα2 β ζ₀) hφ]
  intro x
  rw [integrableOn_skewConeAlphaStableKernel_iff α β ζ₀ x (measurableSet_complBall0 1)]
  have hdom : IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ coneWeight β x * (‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α)))
      (Metric.ball 0 1)ᶜ volume :=
    (integrableOn_complBall_alphaStable_rpow hd hpα zero_lt_one).const_mul (coneWeight β x)
  exact (hdom.mono_set inter_subset_left).congr_fun (fun u _ ↦ by ring)
    ((measurableSet_complBall0 1).inter (measurableSet_negCone x ζ₀))

/-- Local boundedness on closed balls $\overline{B}(0, R)$ of the Lévy-type operator associated
with `radialNegDrift η` and `skewConeAlphaStableKernel d α β ζ₀` when $\eta \ge 0$. -/
theorem bddAbove_levyTypeOp_skewConeAlphaStableKernel {d : ℕ} (hd : 0 < d)
    {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpα : p < α) (hα2 : α < 2)
    (β ζ₀ : ℝ) {η : ℝ} (hη : 0 ≤ η)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) (R : ℝ) :
    BddAbove
      ((levyTypeOp (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
        (radialPowerLyapunov p φ)) '' Metric.closedBall 0 R) := by
  have hα0 : 0 < α := hp0.trans hpα
  let W : ℝ → ℝ := fun R₁ ↦ max 1 ((1 + (max R₁ 0) ^ 2) ^ (β / 2))
  have hW_nn : ∀ R₁, 0 ≤ W R₁ := fun R₁ ↦ zero_le_one.trans (le_max_left _ _)
  refine bddAbove_levyTypeOp_closedBall (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
    hp0 hp1 hφ (isLevyMeasure_skewConeAlphaStableKernel hd hα0 hα2 β ζ₀)
    (mem_levyTypeDomain_skewConeAlphaStableKernel hd hp0 hpα hα2 β ζ₀ hφ)
    (fun R₁ ↦ ⟨(max R₁ 0) ^ η, by
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      have hxR : ‖x‖ ≤ max R₁ 0 := (mem_closedBall_zero_iff.mp hx).trans (le_max_left R₁ 0)
      rw [radialNegDrift_eq, norm_smul, norm_neg,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) η)]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg x) η)
        (norm_unitVec_le_one x)).trans (Real.rpow_le_rpow (norm_nonneg x) hxR hη)⟩)
    (fun R₁ ↦ ⟨W R₁ * (unitSphereArea d / (2 - α)), by
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      rw [setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x (measurableSet_openBall0 1)]
      have hint_mono :
          ∫ u in openBall0 1 ∩ negCone x ζ₀, ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) ∂volume ≤
            ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
              ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) ∂volume :=
        setIntegral_mono_set (integrableOn_ball_alphaStable_sq hd hα2 zero_le_one)
          (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _))
          (ae_of_all _ fun u hu ↦ by simpa [openBall0_def] using hu.1)
      have heq_ball : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - α) ∂volume = unitSphereArea d / (2 - α) := by
        rw [integral_ball_alphaStable_sq hd hα2 zero_le_one, Real.one_rpow, mul_one]
      exact mul_le_mul (coneWeight_le_on_closedBall β R₁ hx)
        (hint_mono.trans_eq heq_ball)
        (integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _))
        (hW_nn R₁)⟩)
    (fun R₁ ↦ ⟨W R₁ * (unitSphereArea d / (α - p)), by
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      rw [setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x (measurableSet_complBall0 1)]
      have hint_mono :
          ∫ u in complBall0 1 ∩ negCone x ζ₀, ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α) ∂volume ≤
            ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
              ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α) ∂volume :=
        setIntegral_mono_set (integrableOn_complBall_alphaStable_rpow hd hpα zero_lt_one)
          (ae_of_all _ fun u ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
            (Real.rpow_nonneg (norm_nonneg u) _))
          (ae_of_all _ fun u hu ↦ by simpa [complBall0_def] using hu.1)
      have heq_compl : ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
          ‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α) ∂volume = unitSphereArea d / (α - p) := by
        rw [integral_complBall_alphaStable_rpow hd hpα zero_lt_one, Real.one_rpow, mul_one]
      exact mul_le_mul (coneWeight_le_on_closedBall β R₁ hx)
        (hint_mono.trans_eq heq_compl)
        (integral_nonneg fun u ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
          (Real.rpow_nonneg (norm_nonneg u) _))
        (hW_nn R₁)⟩)
    R

/-- Drift component upper bound $\mathcal{L}^{\mathrm{drift}} V(x) \le
-p \zeta_0 \phi^{\mathrm{drift}}(x)$ for `radialNegDrift η` and
`skewConeAlphaStableKernel d α β ζ₀` when $1/2 \le \zeta_0 < 1$ and $\|x\| > 1$. -/
theorem driftGen_skewConeAlphaStableKernel_le {d : ℕ} (hd : 0 < d)
    {p α : ℝ} (hp0 : 0 < p) (hα0 : 0 < α) (hα2 : α < 2)
    (β : ℝ) {ζ₀ : ℝ} (hζ0 : 1 / 2 ≤ ζ₀) (hζ1 : ζ₀ < 1) (η : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    driftGen (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      (radialPowerLyapunov p φ) x ≤
      -p * ζ₀ * phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x := by
  have hζ_nn : 0 ≤ ζ₀ := by linarith
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  have hν := isLevyMeasure_skewConeAlphaStableKernel hd hα0 hα2 β ζ₀ x
  rw [driftGen_radialPowerLyapunov_eq (radialNegDrift η) p hφ hν hx]
  have h1 : ‖radialNegDrift η x‖ * angleCos x (radialNegDrift η x) ≤
      -ζ₀ * ‖radialNegDrift η x‖ := by
    rw [angleCos_radialNegDrift_eq η hx0]; nlinarith [norm_nonneg (radialNegDrift η x)]
  set s : Set (EuclideanSpace ℝ (Fin d)) := annulus0 1 ‖x‖
  have hs : MeasurableSet s := measurableSet_annulus0 1 ‖x‖
  have hint_norm : IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α))
      (s ∩ negCone x ζ₀) volume := by
    have hset : s ∩ negCone x ζ₀ =
        {u : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ (0 : ℝ) ≤ ‖u‖ ∧ ‖u‖ < ‖x‖} ∩
          negCone x ζ₀ := by simp [s, annulus0_def]
    rw [hset]
    exact integrableOn_annulus_negCone_alphaStable_norm hd hx0 hζ_nn hζ1
      (α := α) (R := ‖x‖) (τ := (0 : ℝ)) hx le_rfl zero_le_one
  have hint_rhs := hint_norm.const_mul (-ζ₀)
  have hint_lhs : IntegrableOn
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (‖u‖ * angleCos x u) * ‖u‖ ^ (-(d : ℝ) - α))
      (s ∩ negCone x ζ₀) volume := by
    refine hint_norm.mono' ?_ (ae_of_all _ fun u ↦ ?_)
    · exact ((show Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
          ⟪unitVec x, u⟫ * ‖u‖ ^ (-(d : ℝ) - α) by fun_prop).aestronglyMeasurable).congr
        (ae_of_all _ fun u ↦ by dsimp only; rw [inner_unitVec_eq_norm_mul_angleCos x u])
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg u),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg u) (abs_angleCos_le_one x u))
        (Real.rpow_nonneg (norm_nonneg u) _)
  have h2 : ∫ u in s, ‖u‖ * angleCos x u ∂(skewConeAlphaStableKernel d α β ζ₀ x) ≤
      -ζ₀ * ∫ u in s, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x) := by
    rw [setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x hs,
      setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x hs]
    have hmono :
        ∫ u in s ∩ negCone x ζ₀, (‖u‖ * angleCos x u) * ‖u‖ ^ (-(d : ℝ) - α) ∂volume ≤
          ∫ u in s ∩ negCone x ζ₀, -ζ₀ * (‖u‖ * ‖u‖ ^ (-(d : ℝ) - α)) ∂volume := by
      refine setIntegral_mono_on hint_lhs hint_rhs (hs.inter (measurableSet_negCone x ζ₀))
        fun u ⟨_, hu_cone⟩ ↦ ?_
      rw [mem_negCone_iff] at hu_cone
      have hinner : ‖u‖ * angleCos x u ≤ -ζ₀ * ‖u‖ := by
        rw [← inner_unitVec_eq_norm_mul_angleCos x u, unitVec_apply, inner_smul_left,
          RCLike.conj_to_real]
        have hmul := mul_le_mul_of_nonneg_left hu_cone (inv_nonneg.mpr hx_pos.le)
        exact hmul.trans_eq (by field_simp [hx_pos.ne'])
      exact (mul_le_mul_of_nonneg_right hinner
        (Real.rpow_nonneg (norm_nonneg u) (-(d : ℝ) - α))).trans_eq (mul_assoc _ _ _)
    rw [integral_const_mul] at hmono
    have hle_w := mul_le_mul_of_nonneg_left hmono (coneWeight_nonneg β x)
    linarith
  have hmax : max ‖radialNegDrift η x‖ (∫ u in s, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x)) ≤
      ‖radialNegDrift η x‖ + ∫ u in s, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x) :=
    max_le (le_add_of_nonneg_right (integral_nonneg fun _ ↦ norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hsum : ‖radialNegDrift η x‖ * angleCos x (radialNegDrift η x) +
      ∫ u in s, ‖u‖ * angleCos x u ∂(skewConeAlphaStableKernel d α β ζ₀ x) ≤
      -ζ₀ * max ‖radialNegDrift η x‖
        (∫ u in s, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x)) :=
    (by linarith : _ ≤ -ζ₀ * (‖radialNegDrift η x‖ +
      ∫ u in s, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x))).trans
        (mul_le_mul_of_nonpos_left hmax (neg_nonpos.mpr hζ_nn))
  calc
    p * ‖x‖ ^ (p - 1) * (‖radialNegDrift η x‖ * angleCos x (radialNegDrift η x) +
        ∫ u in s, ‖u‖ * angleCos x u ∂(skewConeAlphaStableKernel d α β ζ₀ x))
        ≤ p * ‖x‖ ^ (p - 1) * (-ζ₀ * max ‖radialNegDrift η x‖
            (∫ u in s, ‖u‖ ∂(skewConeAlphaStableKernel d α β ζ₀ x))) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hp0.le (Real.rpow_nonneg hx_pos.le _))
    _ = -p * ζ₀ * phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x := by
          rw [phiDrift_apply]; ring

/-! #### Exact Closed-Form Growth Expressions Outside the Unit Ball -/

/-- Closed-form formula for $\phi^{\mathrm{ball}}_+$ of `skewConeAlphaStableKernel d α β ζ₀` when
$1 < \|x\|$. -/
theorem phiBallPos_skewConeAlphaStableKernel_eq {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα2 : α < 2) (β : ℝ)
    {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) (p lam : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    phiBallPos (skewConeAlphaStableKernel d α β ζ₀) p lam x =
      negConeVolRatio d ζ₀ * (unitSphereArea d / (2 - α)) *
        (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 2 + lam * (2 - α)) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiBallPos_apply,
    setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x (measurableSet_openBall0 _),
    coneWeight_eq_of_one_le β hx.le, openBall0_def,
    integral_ball_negCone_alphaStable_sq hd (norm_ne_zero_iff.mp hx_pos.ne') hζ0 hζ1 hα2
      (Real.rpow_nonneg hx_pos.le lam), ← Real.rpow_mul hx_pos.le, Real.rpow_add hx_pos]
  ring

/-- Closed-form formula for $\phi^{\mathrm{ann}}_\tau$ when $1 < \alpha$ and $1 < \|x\|$. -/
theorem phiAnnCone_skewConeAlphaStableKernel_gt_one {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα : 1 < α) (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    (p : ℝ) {tau : ℝ} (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    phiAnnCone d α β ζ₀ p tau x =
      negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)) *
        (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) * (‖x‖ ^ ((1 - α) * tau) - ‖x‖ ^ (1 - α)) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  rw [phiAnnCone_apply,
    setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x (measurableSet_annulus0 _ _),
    coneWeight_eq_of_one_le β hx.le, annulus0_def,
    integral_annulus_negCone_alphaStable_norm_gt_one hd hx0 hζ0 hζ1 hα hx htau0 htau1]
  ring

/-- Closed-form formula for $\phi^{\mathrm{ann}}_\tau$ when $\alpha = 1$ and $1 < \|x\|$. -/
theorem phiAnnCone_skewConeAlphaStableKernel_eq_one {d : ℕ} (hd : 0 < d)
    (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    (p : ℝ) {tau : ℝ} (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    phiAnnCone d 1 β ζ₀ p tau x =
      negConeVolRatio d ζ₀ * unitSphereArea d * (1 - tau) *
        (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) * Real.log ‖x‖ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  rw [phiAnnCone_apply,
    setIntegral_skewConeAlphaStableKernel_eq 1 β ζ₀ x (measurableSet_annulus0 _ _),
    coneWeight_eq_of_one_le β hx.le, annulus0_def,
    integral_annulus_negCone_alphaStable_norm_eq_one hd hx0 hζ0 hζ1 rfl hx htau0 htau1]
  ring

/-- Closed-form formula for $\phi^{\mathrm{ann}}_\tau$ when $\alpha < 1$ and $1 < \|x\|$. -/
theorem phiAnnCone_skewConeAlphaStableKernel_lt_one {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα : α < 1) (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    (p : ℝ) {tau : ℝ} (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    phiAnnCone d α β ζ₀ p tau x =
      negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)) *
        (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) * (‖x‖ ^ (1 - α) - ‖x‖ ^ ((1 - α) * tau)) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  rw [phiAnnCone_apply,
    setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x (measurableSet_annulus0 _ _),
    coneWeight_eq_of_one_le β hx.le, annulus0_def,
    integral_annulus_negCone_alphaStable_norm_lt_one hd hx0 hζ0 hζ1 hα hx htau0 htau1]
  ring

/-- Exact identity $\phi^{\mathrm{big}}(x) = \frac{p}{2} \phi^{\mathrm{ann}}_\lambda(x)$. -/
theorem phiBig_eq_mul_phiAnnCone (d : ℕ) (α β ζ₀ p lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    phiBig (skewConeAlphaStableKernel d α β ζ₀) p lam x =
      (p / 2) * phiAnnCone d α β ζ₀ p lam x := by
  rw [phiBig_apply, phiAnnCone_apply]; ring

/-- Exact identity
$\phi^{\mathrm{drift}}(x) = \max(\|x\|^{p - 1 + \eta}, \phi^{\mathrm{ann}}_0(x))$
for $\|x\| > 1$. -/
theorem phiDrift_eq_max_phiAnnCone {d : ℕ} (α β ζ₀ p η : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x =
      max (‖x‖ ^ (p - 1 + η)) (phiAnnCone d α β ζ₀ p 0 x) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiDrift_apply, phiAnnCone_apply, norm_radialNegDrift_eq η (norm_ne_zero_iff.mp hx_pos.ne'),
    Real.rpow_zero, mul_max_of_nonneg _ _ (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_add hx_pos]

/-- Closed-form formula for $\phi^{\mathrm{large}}$ when $p < \alpha$ and $\|x\| > 1$. -/
theorem phiLarge_skewConeAlphaStableKernel_eq {d : ℕ} (hd : 0 < d)
    {p α : ℝ} (hpα : p < α) (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    phiLarge (skewConeAlphaStableKernel d α β ζ₀) p x =
      negConeVolRatio d ζ₀ * (unitSphereArea d / (α - p)) *
        (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - α) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiLarge_apply,
    setIntegral_skewConeAlphaStableKernel_eq α β ζ₀ x (measurableSet_complBall0 ‖x‖),
    coneWeight_eq_of_one_le β hx.le, complBall0_def,
    integral_complBall_negCone_alphaStable_rpow hd (norm_ne_zero_iff.mp hx_pos.ne') hζ0 hζ1 hpα
      hx_pos]
  ring

/-! #### Unified Drift-Domination and Small-Ball-to-Drift Asymptotics -/

private lemma eventually_phiDrift_eq_phiAnnCone {d : ℕ}
    {p α β ζ₀ η K₀ γ₀ : ℝ} (hK₀ : 0 < K₀) (hγ₀ : 0 ≤ γ₀)
    (hβ_pos : 0 < β) (hηβ : η < β)
    (hlow : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + γ₀) ≤ phiAnnCone d α β ζ₀ p 0 x) :
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x =
        phiAnnCone d α β ζ₀ p 0 x) ∧
    (0 < p - 1 + β + γ₀ →
      HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
        p K₀ (p - 1 + β + γ₀)) := by
  have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      ‖x‖ ^ (η - β - γ₀) ≤ K₀ :=
    (tendsto_norm_rpow_zero_of_neg (d := d) (by linarith)).eventually (eventually_le_nhds hK₀)
  have hev_eq : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x =
        phiAnnCone d α β ζ₀ p 0 x := by
    filter_upwards [eventually_norm_gt_cobounded 1, hlow, hsmall] with x hx hx_low hx_sm
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hpow_le : ‖x‖ ^ (p - 1 + η) ≤ K₀ * ‖x‖ ^ (p - 1 + β + γ₀) := by
      have hsplit : ‖x‖ ^ (p - 1 + η) = ‖x‖ ^ (η - β - γ₀) * ‖x‖ ^ (p - 1 + β + γ₀) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [hsplit]; exact mul_le_mul_of_nonneg_right hx_sm (Real.rpow_nonneg hx_pos.le _)
    have hβ_le := norm_rpow_le_one_add_norm_sq_rpow hβ_pos.le x
    have hpow_comb : ‖x‖ ^ (p - 1 + β + γ₀) = ‖x‖ ^ β * ‖x‖ ^ (p - 1 + γ₀) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hle_ann : ‖x‖ ^ (p - 1 + η) ≤ phiAnnCone d α β ζ₀ p 0 x :=
      calc
        ‖x‖ ^ (p - 1 + η) ≤ K₀ * ‖x‖ ^ (p - 1 + β + γ₀) := hpow_le
        _ = K₀ * ‖x‖ ^ β * ‖x‖ ^ (p - 1 + γ₀) := by rw [hpow_comb]; ring
        _ ≤ K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + γ₀) := by gcongr
        _ ≤ phiAnnCone d α β ζ₀ p 0 x := hx_low
    rw [phiDrift_eq_max_phiAnnCone α β ζ₀ p η hx, max_eq_right hle_ann]
  refine ⟨hev_eq, fun hγ_pos ↦ ⟨hK₀, hγ_pos, ?_⟩⟩
  filter_upwards [eventually_norm_gt_cobounded 1, hlow, hev_eq] with x hx hx_low heq
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hβ_le := norm_rpow_le_one_add_norm_sq_rpow hβ_pos.le x
  have hpow_comb : ‖x‖ ^ (p - 1 + β + γ₀) = ‖x‖ ^ β * ‖x‖ ^ (p - 1 + γ₀) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  rw [heq]
  calc
    K₀ * ‖x‖ ^ (p - 1 + β + γ₀)
        = K₀ * ‖x‖ ^ β * ‖x‖ ^ (p - 1 + γ₀) := by rw [hpow_comb]; ring
    _ ≤ K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + γ₀) := by gcongr
    _ ≤ phiAnnCone d α β ζ₀ p 0 x := hx_low

private lemma phiAnnCone_zero_lower_bound_lt_one {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα_lt : α < 1) (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) (p : ℝ) :
    let K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)))
    0 < K₀ ∧ ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + (1 - α)) ≤
        phiAnnCone d α β ζ₀ p 0 x := by
  have hc_pos := negConeVolRatio_pos hd hζ0 hζ1
  have hS_pos := unitSphereArea_pos hd
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  set K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)))
  refine ⟨by positivity, ?_⟩
  have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      ‖x‖ ^ (α - 1) ≤ 1 / 2 :=
    (tendsto_norm_rpow_zero_of_neg (d := d) (sub_neg.mpr hα_lt)).eventually
      (eventually_le_nhds (by norm_num))
  filter_upwards [eventually_norm_gt_cobounded 1, hsmall] with x hx hx_sm
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiAnnCone_skewConeAlphaStableKernel_lt_one hd hα_lt β hζ0 hζ1 p le_rfl zero_le_one hx,
    mul_zero, Real.rpow_zero]
  have hsub : (1 / 2 : ℝ) * ‖x‖ ^ (1 - α) ≤ ‖x‖ ^ (1 - α) - 1 := by
    have h1 : (1 : ℝ) = ‖x‖ ^ (α - 1) * ‖x‖ ^ (1 - α) := by rw [← Real.rpow_add hx_pos]; simp
    linarith [mul_le_mul_of_nonneg_right hx_sm (Real.rpow_nonneg hx_pos.le (1 - α))]
  have hpre_nn : 0 ≤ negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)) *
      (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) := by positivity
  calc
    K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + (1 - α))
        = (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)) *
            (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1)) * ((1 / 2 : ℝ) * ‖x‖ ^ (1 - α)) := by
          rw [Real.rpow_add hx_pos]; dsimp only [K₀]; ring
    _ ≤ (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)) *
            (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1)) * (‖x‖ ^ (1 - α) - 1) :=
          mul_le_mul_of_nonneg_left hsub hpre_nn

private lemma phiAnnCone_zero_lower_bound_eq_one {d : ℕ} (hd : 0 < d)
    (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) (p : ℝ) :
    let K₀ : ℝ := negConeVolRatio d ζ₀ * unitSphereArea d
    0 < K₀ ∧ ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) ≤ phiAnnCone d 1 β ζ₀ p 0 x := by
  have hc_pos := negConeVolRatio_pos hd hζ0 hζ1
  have hS_pos := unitSphereArea_pos hd
  set K₀ : ℝ := negConeVolRatio d ζ₀ * unitSphereArea d
  refine ⟨mul_pos hc_pos hS_pos, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded (Real.exp 1)] with x hx
  have hx1 : 1 < ‖x‖ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
  have hlog : 1 ≤ Real.log ‖x‖ :=
    (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hx.le
  rw [phiAnnCone_skewConeAlphaStableKernel_eq_one hd β hζ0 hζ1 p le_rfl zero_le_one hx1,
    sub_zero, mul_one]
  exact le_mul_of_one_le_right (by positivity) hlog

private lemma phiAnnCone_zero_lower_bound_gt_one {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα_gt : 1 < α) (β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) (p : ℝ) :
    let K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)))
    0 < K₀ ∧ ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) ≤ phiAnnCone d α β ζ₀ p 0 x := by
  have hc_pos := negConeVolRatio_pos hd hζ0 hζ1
  have hS_pos := unitSphereArea_pos hd
  have hα1 : 0 < α - 1 := sub_pos.mpr hα_gt
  set K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)))
  refine ⟨by positivity, ?_⟩
  have hsmall : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      ‖x‖ ^ (1 - α) ≤ 1 / 2 :=
    (tendsto_norm_rpow_zero_of_neg (d := d) (sub_neg.mpr hα_gt)).eventually
      (eventually_le_nhds (by norm_num))
  filter_upwards [eventually_norm_gt_cobounded 1, hsmall] with x hx hx_sm
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiAnnCone_skewConeAlphaStableKernel_gt_one hd hα_gt β hζ0 hζ1 p le_rfl zero_le_one hx,
    mul_zero, Real.rpow_zero]
  have hpre_nn : 0 ≤ negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)) *
      (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1) := by positivity
  calc
    K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1)
        = (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)) *
            (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1)) * (1 / 2 : ℝ) := by dsimp only [K₀]; ring
    _ ≤ (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)) *
            (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1)) * (1 - ‖x‖ ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpre_nn

private lemma phiAnnCone_zero_lower_bound {d : ℕ} (hd : 0 < d)
    (α β : ℝ) {ζ₀ : ℝ} (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) (p : ℝ) :
    ∃ K₀ > (0 : ℝ), let γ₀ : ℝ := if α < 1 then 1 - α else 0
      0 ≤ γ₀ ∧ ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + γ₀) ≤ phiAnnCone d α β ζ₀ p 0 x := by
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · obtain ⟨hK₀, hlow⟩ := phiAnnCone_zero_lower_bound_lt_one hd hα_lt β hζ0 hζ1 p
    exact ⟨_, hK₀, by simp [hα_lt]; linarith, by simpa only [hα_lt, ↓reduceIte] using hlow⟩
  · obtain ⟨hK₀, hlow⟩ := phiAnnCone_zero_lower_bound_eq_one hd β hζ0 hζ1 p
    exact ⟨_, hK₀, by simp, by simpa only [lt_self_iff_false, ↓reduceIte, add_zero] using hlow⟩
  · have hnot : ¬(α < 1) := not_lt.mpr hα_gt.le
    obtain ⟨hK₀, hlow⟩ := phiAnnCone_zero_lower_bound_gt_one hd hα_gt β hζ0 hζ1 p
    exact ⟨_, hK₀, by simp [hnot], by simpa only [hnot, ↓reduceIte, add_zero] using hlow⟩

/-- Upper asymptotic ball-to-drift ratio $\tilde{C}^{\mathrm{drift}}_+ = 0$ across all
$\alpha \in (0, 2)$. -/
theorem cTildeDriftPos_skewConeAlphaStableKernel_eq_zero {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα2 : α < 2) (hβ : 1 - p < β) (hηβ : η < β)
    (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cTildeDriftPos (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam = 0 := by
  obtain ⟨K₀, hK₀, hγ₀, hlow⟩ := phiAnnCone_zero_lower_bound hd α β hζ0 hζ1 p
  set γ₀ : ℝ := if α < 1 then 1 - α else 0
  obtain ⟨hev_eq, _⟩ := eventually_phiDrift_eq_phiAnnCone hK₀ hγ₀ (by linarith) hηβ hlow
  have hpos_dr : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      0 < phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x := by
    filter_upwards [eventually_norm_gt_cobounded 1, hlow, hev_eq] with x hx hx_low heq
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    rw [heq]; exact lt_of_lt_of_le (by positivity) hx_low
  set C_ball : ℝ := negConeVolRatio d ζ₀ * (unitSphereArea d / (2 - α))
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hC_nn : 0 ≤ C_ball :=
    mul_nonneg (negConeVolRatio_pos hd hζ0 hζ1).le (div_nonneg (unitSphereArea_pos hd).le h2α.le)
  have hexp_neg : lam * (2 - α) - 1 - γ₀ < 0 := by
    by_cases hα1 : α < 1
    · simp only [γ₀, hα1, ↓reduceIte]; nlinarith
    · have h1α : 1 ≤ α := not_lt.mp hα1; simp only [γ₀, hα1, ↓reduceIte]; nlinarith
  have htend_bound : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (C_ball / K₀) * ‖x‖ ^ (lam * (2 - α) - 1 - γ₀))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_norm_rpow_zero_of_neg (d := d) hexp_neg).const_mul (C_ball / K₀)
  have hratio_zero : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      phiBallPos (skewConeAlphaStableKernel d α β ζ₀) p lam x /
        phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_bound
      (Eventually.of_forall fun x ↦
        div_nonneg (phiBallPos_nonneg _ _ _ x) (phiDrift_nonneg _ _ _ x)) ?_
    filter_upwards [eventually_norm_gt_cobounded 1, hlow, hev_eq] with x hx hx_low heq
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hden_pos : 0 < K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + γ₀) := by positivity
    rw [phiBallPos_skewConeAlphaStableKernel_eq hd hα2 β hζ0 hζ1 p lam hx, heq]
    calc
      (C_ball * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 2 + lam * (2 - α))) /
          phiAnnCone d α β ζ₀ p 0 x
          ≤ (C_ball * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 2 + lam * (2 - α))) /
              (K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + γ₀)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hx_low
      _ = (C_ball / K₀) * (‖x‖ ^ (p - 2 + lam * (2 - α)) / ‖x‖ ^ (p - 1 + γ₀)) := by
            have hw_ne : ((1 + ‖x‖ ^ 2) ^ (β / 2) : ℝ) ≠ 0 := by positivity
            field_simp [hw_ne, hK₀.ne']
      _ = (C_ball / K₀) * ‖x‖ ^ (lam * (2 - α) - 1 - γ₀) := by
            rw [← Real.rpow_sub hx_pos]; congr 2; ring
  rw [cTildeDriftPos_def, ← ENNReal.ofReal_zero]
  exact limsup_ofReal_div_eq_of_tendsto hd _ _
    (Eventually.of_forall fun x ↦ phiBallPos_nonneg _ _ _ x) hpos_dr hratio_zero

/-- Lower asymptotic ball-to-drift ratio $\tilde{C}^{\mathrm{drift}}_- = 0$ across all
$\alpha \in (0, 2)$. -/
theorem cTildeDriftNeg_skewConeAlphaStableKernel_eq_zero {d : ℕ} (hd : 0 < d)
    {p lam α β ζ₀ η : ℝ} (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα0 : 0 < α) (hα2 : α < 2) (hβ : 1 - p < β) (hηβ : η < β)
    (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    cTildeDriftNeg (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p lam = 0 := by
  have hle := cTildeDriftNeg_le_cTildeDriftPos hd (radialNegDrift η)
    (skewConeAlphaStableKernel d α β ζ₀) p lam
    (isLevyMeasure_skewConeAlphaStableKernel hd hα0 hα2 β ζ₀)
  rw [cTildeDriftPos_skewConeAlphaStableKernel_eq_zero hd hp1 hlam0 hlam1 hα2 hβ hηβ
    hζ0 hζ1] at hle
  exact le_zero_iff.mp hle

/-! #### Regime-Specific Drift Asymptotic Equivalences and Lower Bounds -/

/-- Asymptotic annulus identification, strict positivity, and power-law lower bound for
$\phi^{\mathrm{drift}}$ when $1 < \alpha$. -/
theorem eventually_phiDrift_eq_gt_one {d : ℕ} (hd : 0 < d)
    {p α β ζ₀ η : ℝ} (hp1 : p < 1) (hα1 : 1 < α)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    let K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)))
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x =
        phiAnnCone d α β ζ₀ p 0 x) ∧
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      0 < phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x) ∧
    HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      p K₀ (p - 1 + β) := by
  set K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)))
  obtain ⟨hK₀, hlow⟩ := phiAnnCone_zero_lower_bound_gt_one hd hα1 β hζ0 hζ1 p
  have hlow' : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + 0) ≤ phiAnnCone d α β ζ₀ p 0 x := by
    simpa only [add_zero] using hlow
  obtain ⟨hev_eq, hlb⟩ := eventually_phiDrift_eq_phiAnnCone hK₀ le_rfl (by linarith) hηβ hlow'
  have hlb' : HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      p K₀ (p - 1 + β) := by simpa only [add_zero] using hlb (by linarith)
  refine ⟨hev_eq, ?_, hlb'⟩
  filter_upwards [eventually_norm_gt_cobounded 1, hlb'.2.2] with x hx hx_low
  exact lt_of_lt_of_le (mul_pos hK₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)) hx_low

/-- Drift lower bound `HasDriftLowerBound` for $1 < \alpha$ with exponent $p - 1 + \beta$. -/
theorem hasDriftLowerBound_skewCone_gt_one {d : ℕ} (hd : 0 < d)
    {p α β ζ₀ η : ℝ} (hp1 : p < 1) (hα1 : 1 < α)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      p ((1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (α - 1)))) (p - 1 + β) :=
  (eventually_phiDrift_eq_gt_one hd hp1 hα1 hβ hηβ hζ0 hζ1).2.2

/-- Asymptotic annulus identification, strict positivity, and power-law lower bound for
$\phi^{\mathrm{drift}}$ when $\alpha = 1$. -/
theorem eventually_phiDrift_eq_eq_one {d : ℕ} (hd : 0 < d)
    {p β ζ₀ η : ℝ} (hp1 : p < 1) (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    let K₀ : ℝ := negConeVolRatio d ζ₀ * unitSphereArea d
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p x =
        phiAnnCone d 1 β ζ₀ p 0 x) ∧
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      0 < phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀) p x) ∧
    HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀)
      p K₀ (p - 1 + β) := by
  set K₀ : ℝ := negConeVolRatio d ζ₀ * unitSphereArea d
  obtain ⟨hK₀, hlow⟩ := phiAnnCone_zero_lower_bound_eq_one hd β hζ0 hζ1 p
  have hlow' : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K₀ * (1 + ‖x‖ ^ 2) ^ (β / 2) * ‖x‖ ^ (p - 1 + 0) ≤ phiAnnCone d 1 β ζ₀ p 0 x := by
    simpa only [add_zero] using hlow
  obtain ⟨hev_eq, hlb⟩ := eventually_phiDrift_eq_phiAnnCone hK₀ le_rfl (by linarith) hηβ hlow'
  have hlb' : HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀)
      p K₀ (p - 1 + β) := by simpa only [add_zero] using hlb (by linarith)
  refine ⟨hev_eq, ?_, hlb'⟩
  filter_upwards [eventually_norm_gt_cobounded 1, hlb'.2.2] with x hx hx_low
  exact lt_of_lt_of_le (mul_pos hK₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)) hx_low

/-- Drift lower bound `HasDriftLowerBound` for $\alpha = 1$ with exponent $p - 1 + \beta$. -/
theorem hasDriftLowerBound_skewCone_eq_one {d : ℕ} (hd : 0 < d)
    {p β ζ₀ η : ℝ} (hp1 : p < 1) (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d 1 β ζ₀)
      p (negConeVolRatio d ζ₀ * unitSphereArea d) (p - 1 + β) :=
  (eventually_phiDrift_eq_eq_one hd hp1 hβ hηβ hζ0 hζ1).2.2

/-- Asymptotic annulus identification, strict positivity, and power-law lower bound for
$\phi^{\mathrm{drift}}$ when $\alpha < 1$. -/
theorem eventually_phiDrift_eq_lt_one {d : ℕ} (hd : 0 < d)
    {p α β ζ₀ η : ℝ} (hp1 : p < 1) (hα1 : α < 1)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    let K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)))
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x =
        phiAnnCone d α β ζ₀ p 0 x) ∧
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      0 < phiDrift (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀) p x) ∧
    HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      p K₀ (p + β - α) := by
  set K₀ : ℝ := (1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)))
  obtain ⟨hK₀, hlow⟩ := phiAnnCone_zero_lower_bound_lt_one hd hα1 β hζ0 hζ1 p
  obtain ⟨hev_eq, hlb⟩ :=
    eventually_phiDrift_eq_phiAnnCone hK₀ (sub_nonneg.mpr hα1.le) (by linarith) hηβ hlow
  have hlb' : HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      p K₀ (p + β - α) := by
    rw [← show p - 1 + β + (1 - α) = p + β - α by ring]; exact hlb (by linarith)
  refine ⟨hev_eq, ?_, hlb'⟩
  filter_upwards [eventually_norm_gt_cobounded 1, hlb'.2.2] with x hx hx_low
  exact lt_of_lt_of_le (mul_pos hK₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)) hx_low

/-- Drift lower bound `HasDriftLowerBound` for $\alpha < 1$ with exponent
$p + \beta - \alpha$. -/
theorem hasDriftLowerBound_skewCone_lt_one {d : ℕ} (hd : 0 < d)
    {p α β ζ₀ η : ℝ} (hp1 : p < 1) (hα1 : α < 1)
    (hβ : 1 - p < β) (hηβ : η < β) (hζ0 : 0 ≤ ζ₀) (hζ1 : ζ₀ < 1) :
    HasDriftLowerBound (radialNegDrift η) (skewConeAlphaStableKernel d α β ζ₀)
      p ((1 / 2 : ℝ) * (negConeVolRatio d ζ₀ * (unitSphereArea d / (1 - α)))) (p + β - α) :=
  (eventually_phiDrift_eq_lt_one hd hp1 hα1 hβ hηβ hζ0 hζ1).2.2

end ExampleTwoCone

end Papers.arxiv_2509_19177
