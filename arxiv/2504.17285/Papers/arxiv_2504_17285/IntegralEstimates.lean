module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Papers.arxiv_2504_17285.Defs
public import Papers.arxiv_2504_17285.Regimes

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Annular Integral Estimates for the 3D Steady Tropical Climate System

This module defines the five annular integral quantities $J_1, J_2, J_3, J_4, J_5$ and establishes
their Hölder, $L^p$-interpolation, and Young inequality bounds on concentric spherical shells
$B(0, t) \setminus B(0, s)$ for $\frac{3}{2} R \le s < t \le 2R$ in Lean with standard axioms:

1. **Quadratic energy flux $J_1$** (`termJ1`): Young-type $L^6$–$L^p$ absorption bound and
   uniform $L^6$ scaling bound.
2. **Cubic velocity flux $J_2$** (`termJ2`): $L^p$ volume-scaling bound for $p \ge 3$,
   log-convex $L^p$–$L^6$ interpolation bound for $1 \le p < 3$, and Young absorption bound for
   $\frac{3}{2} < p < 3$.
3. **Bogovskii and convective magnetic flux $J_3$** (`termJ3`): Young absorption, $L^q$–$L^6$
   interpolation, and $q \ge 2p'$ volume-scaling bounds for $\frac{3}{2} < p \le \frac{9}{2}$.
4. **Convective thermal flux $J_4$** (`termJ4`): Young absorption, $L^r$–$L^6$ interpolation,
   and $r \ge 2p'$ volume-scaling bounds for $\frac{3}{2} < p \le \frac{9}{2}$.

## Main declarations

* `Papers.«arxiv-2504.17285».termJ1` – `Papers.«arxiv-2504.17285».termJ5`: the five annular
  integral quantities $J_1, J_2, J_3, J_4, J_5$.
* `Papers.«arxiv-2504.17285».exists_termJ1_le_young`,
  `Papers.«arxiv-2504.17285».exists_termJ1_le_l6`: estimates for $J_1$.
* `Papers.«arxiv-2504.17285».exists_termJ2_le_of_three_le`,
  `Papers.«arxiv-2504.17285».termJ2_le_of_lt_three`,
  `Papers.«arxiv-2504.17285».exists_termJ2_le_young_of_lt_three`: estimates for $J_2$.
* `Papers.«arxiv-2504.17285».exists_termJ3_le_young`,
  `Papers.«arxiv-2504.17285».exists_termJ3_le_interp`,
  `Papers.«arxiv-2504.17285».exists_termJ3_le_of_ge_two_conjExp`: estimates for $J_3$.
* `Papers.«arxiv-2504.17285».exists_termJ4_le_young`,
  `Papers.«arxiv-2504.17285».termJ4_le_interp`,
  `Papers.«arxiv-2504.17285».exists_termJ4_le_of_ge_two_conjExp`: estimates for $J_4$.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 2:
  definitions of $J_1$–$J_5$ (lines 412–416), `\label{Lem2.4}` (`\eqref{ine2.3}`–`\eqref{ine2.4}`,
  lines 420–439), `\label{Lem2.5}` (`\eqref{ine2.5}`–`\eqref{ine2.7}`, lines 442–460),
  `\label{Lem2.6}` (`\eqref{ine2.8}`–`\eqref{ine2.10}`, lines 463–483), and
  `\label{Lem2.7}` (`\eqref{ine2.11}`–`\eqref{ine2.13}`, lines 485–506).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_17285

open MeasureTheory Metric Set
open scoped ENNReal NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Definitions of the annular integral quantities $J_1, J_2, J_3, J_4, J_5$ -/

/-- Quadratic annular energy quantity
`J₁ = (t - s)⁻² ∫_{B_t \ B_s} (‖u‖² + ‖v‖² + |θ - \overline{θ}_R|²) dx`. -/
def termJ1 (R s t : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / (t - s) ^ 2) *
    ∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2)

/-- Unfolding lemma for `termJ1`. -/
theorem termJ1_def (R s t : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    termJ1 R s t u v θ =
      (1 / (t - s) ^ 2) *
        ∫ x in annulusSet s t, (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + |θ x - thetaMean R θ| ^ 2) :=
  rfl

/-- Cubic annular velocity quantity `J₂ = (t - s)⁻¹ ∫_{B_t \ B_R} ‖u‖³ dx`. -/
def termJ2 (R s t : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (t - s)) * ∫ x in annulusSet R t, ‖u x‖ ^ 3

/-- Unfolding lemma for `termJ2`. -/
theorem termJ2_def (R s t : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    termJ2 R s t u = (1 / (t - s)) * ∫ x in annulusSet R t, ‖u x‖ ^ 3 :=
  rfl

/-- Bogovskii and magnetic convective annular quantity
`J₃ = ∫_{B_t \ B_{2t/3}} ‖v‖² ‖Dw‖ dx + (t - s)⁻¹ ∫_{B_t \ B_s} ‖v‖² ‖u‖ dx`. -/
def termJ3 (s t : ℝ)
    (u v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ x in annulusSet (2 * t / 3) t, ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖) +
    (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ ^ 2 * ‖u x‖

/-- Unfolding lemma for `termJ3`. -/
theorem termJ3_def (s t : ℝ)
    (u v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    termJ3 s t u v w =
      (∫ x in annulusSet (2 * t / 3) t, ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖) +
        (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ ^ 2 * ‖u x‖ :=
  rfl

/-- Convective thermal annular quantity
`J₄ = (t - s)⁻¹ ∫_{B_t \ B_s} |θ - \overline{θ}_R|² ‖u‖ dx`. -/
def termJ4 (R s t : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / (t - s)) * ∫ x in annulusSet s t, |θ x - thetaMean R θ| ^ 2 * ‖u x‖

/-- Unfolding lemma for `termJ4`. -/
theorem termJ4_def (R s t : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    termJ4 R s t u θ =
      (1 / (t - s)) * ∫ x in annulusSet s t, |θ x - thetaMean R θ| ^ 2 * ‖u x‖ :=
  rfl

/-- Cross magnetic-thermal annular quantity
`J₅ = (t - s)⁻¹ ∫_{B_t \ B_s} ‖v‖ |θ - \overline{θ}_R| dx`. -/
def termJ5 (R s t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ|

/-- Unfolding lemma for `termJ5`. -/
theorem termJ5_def (R s t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    termJ5 R s t v θ =
      (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ * |θ x - thetaMean R θ| :=
  rfl

/-! ## Geometry, integrability, and `L^p` helper lemmas on concentric shells -/

private noncomputable def unitBallVol3 : ℝ :=
  volume.real (Metric.ball (0 : Euc3) 1)

private lemma unitBallVol3_pos : 0 < unitBallVol3 := by
  rw [unitBallVol3, Measure.real]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc3) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma annulusSet_subset_of_le {r₁ r₂ r₁' r₂' : ℝ} (h₁ : r₁' ≤ r₁) (h₂ : r₂ ≤ r₂') :
    annulusSet r₁ r₂ ⊆ annulusSet r₁' r₂' := by
  intro x hx
  rw [annulusSet_def, Set.mem_sdiff, mem_ball, mem_ball] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 h₂, fun h ↦ hx.2 (lt_of_lt_of_le h h₁)⟩

private lemma annulusSet_measure_lt_top (r₁ r₂ : ℝ) : volume (annulusSet r₁ r₂) < ⊤ :=
  (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top

private lemma volume_real_annulusSet_le_eight_mul {r₁ r₂ R : ℝ} (hr₂ : 0 ≤ r₂) (hR : r₂ ≤ 2 * R) :
    volume.real (annulusSet r₁ r₂) ≤ (8 * unitBallVol3) * R ^ 3 := by
  calc
    volume.real (annulusSet r₁ r₂)
        ≤ unitBallVol3 * r₂ ^ 3 := volume_real_annulusSet_le hr₂
    _ ≤ unitBallVol3 * (2 * R) ^ 3 := by
        have := unitBallVol3_pos.le
        gcongr
    _ = (8 * unitBallVol3) * R ^ 3 := by ring

private lemma integrableOn_annulusSet_of_continuous {f : Euc3 → ℝ} (hf : Continuous f)
    (r₁ r₂ : ℝ) : IntegrableOn f (annulusSet r₁ r₂) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set
    (Set.sdiff_subset.trans Metric.ball_subset_closedBall)

private lemma memLp_annulusSet_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (p : ℝ≥0∞) (r₁ r₂ : ℝ) :
    MemLp f p (volume.restrict (annulusSet r₁ r₂)) := by
  have : IsFiniteMeasure (volume.restrict (annulusSet r₁ r₂)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using annulusSet_measure_lt_top r₁ r₂⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Euc3) r₂).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (measurableSet_annulusSet r₁ r₂)]
  exact Filter.Eventually.of_forall fun x hx ↦
    hC x ((Set.sdiff_subset.trans Metric.ball_subset_closedBall) hx)

private lemma lpNorm_mono_annulusSet {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (p : ℝ≥0∞) {r₁ r₂ r₁' r₂' : ℝ}
    (h₁ : r₁' ≤ r₁) (h₂ : r₂ ≤ r₂') :
    lpNorm f p (volume.restrict (annulusSet r₁ r₂)) ≤
      lpNorm f p (volume.restrict (annulusSet r₁' r₂')) := by
  have hmem : MemLp f p (volume.restrict (annulusSet r₁' r₂')) :=
    memLp_annulusSet_of_continuous hf p r₁' r₂'
  rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono (annulusSet_subset_of_le h₁ h₂) le_rfl))

private lemma integral_norm_rpow_eq_lpNorm_rpow {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {p : ℝ} (hp : 0 < p) (r₁ r₂ : ℝ) :
    ∫ x in annulusSet r₁ r₂, ‖f x‖ ^ p =
      lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet r₁ r₂)) ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

private lemma lpNorm_le_lpNorm_mul_measureReal_rpow {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (r₁ r₂ : ℝ) :
    lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet r₁ r₂)) ≤
      lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) *
        volume.real (annulusSet r₁ r₂) ^ (1 / p - 1 / q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hpq_e : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
  have hmem : MemLp f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) :=
    memLp_annulusSet_of_continuous hf (ENNReal.ofReal q) r₁ r₂
  have hfin : (volume.restrict (annulusSet r₁ r₂)) Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using annulusSet_measure_lt_top r₁ r₂
  have h := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (annulusSet r₁ r₂)) hpq_e hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le] at h
  have hmul_ne_top :
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) *
        ((volume.restrict (annulusSet r₁ r₂)) Set.univ) ^ (1 / p - 1 / q) ≠ ⊤ :=
    ENNReal.mul_ne_top hmem.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (one_div_le_one_div_of_le hp hpq)) hfin.ne)
  have hreal := ENNReal.toReal_mono hmul_ne_top h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  simpa [Measure.real, Measure.restrict_apply_univ, MeasureTheory.toReal_eLpNorm] using hreal

private lemma lpNorm_rpow_le_of_exponent_le {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {r₁ r₂ R : ℝ} (hr₂ : 0 ≤ r₂) (hR : r₂ ≤ 2 * R) :
    lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet r₁ r₂)) ^ p ≤
      (8 * unitBallVol3) ^ (1 - p / q) * R ^ (3 - 3 * p / q) *
        lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) ^ p := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hR0 : 0 ≤ R := by linarith
  have hexp_nonneg : 0 ≤ 1 - p / q := sub_nonneg.2 ((div_le_one hq).2 hpq)
  have hexp_eq : (1 / p - 1 / q) * p = 1 - p / q := by
    field_simp [hp.ne', hq.ne']
  have hexp3 : (3 : ℕ) * (1 - p / q) = 3 - 3 * p / q := by push_cast; ring
  have h1 := Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg
    (lpNorm_le_lpNorm_mul_measureReal_rpow hf hp hpq r₁ r₂) hp.le
  rw [Real.mul_rpow MeasureTheory.lpNorm_nonneg (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul measureReal_nonneg, hexp_eq] at h1
  have hvol : volume.real (annulusSet r₁ r₂) ^ (1 - p / q) ≤
      (8 * unitBallVol3) ^ (1 - p / q) * R ^ (3 - 3 * p / q) := by
    calc
      volume.real (annulusSet r₁ r₂) ^ (1 - p / q)
          ≤ ((8 * unitBallVol3) * R ^ 3) ^ (1 - p / q) :=
            Real.rpow_le_rpow measureReal_nonneg
              (volume_real_annulusSet_le_eight_mul hr₂ hR) hexp_nonneg
      _ = (8 * unitBallVol3) ^ (1 - p / q) * (R ^ (3 : ℕ)) ^ (1 - p / q) :=
            Real.mul_rpow (mul_nonneg (by norm_num) unitBallVol3_pos.le) (pow_nonneg hR0 3)
      _ = (8 * unitBallVol3) ^ (1 - p / q) * R ^ (3 - 3 * p / q) := by
            rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR0, hexp3]
  calc
    lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet r₁ r₂)) ^ p
        ≤ lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) ^ p *
            volume.real (annulusSet r₁ r₂) ^ (1 - p / q) := h1
    _ ≤ lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) ^ p *
          ((8 * unitBallVol3) ^ (1 - p / q) * R ^ (3 - 3 * p / q)) :=
        mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
    _ = (8 * unitBallVol3) ^ (1 - p / q) * R ^ (3 - 3 * p / q) *
          lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) ^ p := by
        ring

private lemma lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {p q s θ η : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hθη : θ + η = 1) (hexp : 1 / s = θ / p + η / q) (r₁ r₂ : ℝ) :
    lpNorm f (ENNReal.ofReal s) (volume.restrict (annulusSet r₁ r₂)) ≤
      lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet r₁ r₂)) ^ θ *
        lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet r₁ r₂)) ^ η := by
  let μ := volume.restrict (annulusSet r₁ r₂)
  have hmp : MemLp f (ENNReal.ofReal p) μ :=
    memLp_annulusSet_of_continuous hf (ENNReal.ofReal p) r₁ r₂
  have hmq : MemLp f (ENNReal.ofReal q) μ :=
    memLp_annulusSet_of_continuous hf (ENNReal.ofReal q) r₁ r₂
  have ha : 0 ≤ θ * s / p := by positivity
  have hb : 0 ≤ η * s / q := by positivity
  have hab : θ * s / p + η * s / q = 1 := by
    calc
      θ * s / p + η * s / q = s * (θ / p + η / q) := by ring
      _ = s * (1 / s) := by rw [hexp]
      _ = 1 := mul_one_div_cancel hs.ne'
  have hmeas : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ := hf.aestronglyMeasurable.eNorm
  have hpt : ∀ x, ‖f x‖ₑ ^ s = (‖f x‖ₑ ^ p) ^ (θ * s / p) * (‖f x‖ₑ ^ q) ^ (η * s / q) := by
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
      (by positivity) (by positivity)]
    congr 1
    exact (calc
      p * (θ * s / p) + q * (η * s / q)
          = θ * s + η * s := by
            rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne']
      _ = (θ + η) * s := by ring
      _ = s := by rw [hθη, one_mul]).symm
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ s ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (θ * s / p) * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (η * s / q) := by
    simp_rw [hpt]
    exact ENNReal.lintegral_mul_norm_pow_le (hmeas.pow_const p) (hmeas.pow_const q) ha hb hab
  have hrpow := ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hs.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hrpow
  have hexp_p : θ * s / p * (1 / s) = (1 / p) * θ := by field_simp [hs.ne', hp.ne']
  have hexp_q : η * s / q * (1 / s) = (1 / q) * η := by field_simp [hs.ne', hq.ne']
  rw [hexp_p, hexp_q, ENNReal.rpow_mul, ENNReal.rpow_mul] at hrpow
  have hlp (r : ℝ) (hr : 0 < r) :
      (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r) = eLpNorm f (ENNReal.ofReal r) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  rw [hlp s hs, hlp p hp, hlp q hq] at hrpow
  have hne_top :
      eLpNorm f (ENNReal.ofReal p) μ ^ θ * eLpNorm f (ENNReal.ofReal q) μ ^ η ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ hmp.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hη hmq.eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hne_top hrpow
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal
  simpa [MeasureTheory.toReal_eLpNorm] using hreal

private lemma exists_young_mul_rpow_le {a b ε : ℝ} (hab : a.HolderConjugate b) (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      A * B ^ (2 / b) ≤ ε * B ^ 2 + C_ε * A ^ a := by
  have hb0 : 0 < b := hab.symm.pos
  have ha0 : 0 < a := hab.pos
  let c : ℝ := (ε * b) ^ (1 / b)
  have hc0 : 0 < c := Real.rpow_pos_of_pos (mul_pos hε hb0) _
  refine ⟨c⁻¹ ^ a / a, div_pos (Real.rpow_pos_of_pos (inv_pos.2 hc0) _) ha0, ?_⟩
  intro A B hA hB
  have hrewrite : A * B ^ (2 / b) = (c⁻¹ * A) * (c * B ^ (2 / b)) := by
    calc
      A * B ^ (2 / b) = (c⁻¹ * c) * (A * B ^ (2 / b)) := by
        rw [inv_mul_cancel₀ hc0.ne', one_mul]
      _ = (c⁻¹ * A) * (c * B ^ (2 / b)) := by ring
  rw [hrewrite]
  have hy := Real.young_inequality_of_nonneg (a := c⁻¹ * A) (b := c * B ^ (2 / b))
    (p := a) (q := b) (mul_nonneg (inv_nonneg.2 hc0.le) hA)
    (mul_nonneg hc0.le (Real.rpow_nonneg hB (2 / b))) hab
  have hterm1 : (c⁻¹ * A) ^ a / a = (c⁻¹ ^ a / a) * A ^ a := by
    rw [Real.mul_rpow (inv_nonneg.2 hc0.le) hA]; ring
  have hterm2 : (c * B ^ (2 / b)) ^ b / b = ε * B ^ 2 := by
    rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hB (2 / b)), ← Real.rpow_mul hB,
      div_mul_cancel₀ _ hb0.ne']
    have hcb : c ^ b = ε * b := by
      dsimp [c]
      rw [← Real.rpow_mul (mul_nonneg hε.le hb0.le), one_div_mul_cancel hb0.ne', Real.rpow_one]
    rw [hcb, Real.rpow_two]
    field_simp [hb0.ne']
  linarith

/-! ## Estimates for $J_1$ -/

private lemma exists_l2_sq_le_young_l6_lp {F : Type*} [NormedAddCommGroup F]
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ C_ε C₀ : ℝ, 0 < C_ε ∧ 0 < C₀ ∧
      ∀ {R s t : ℝ} {f : Euc3 → F},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous f →
        (1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖f x‖ ^ 2 ≤
          ε * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_ε / (t - s) ^ (6 / p - 1)) *
            lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 +
          (C₀ / (t - s) ^ 2) * R ^ (3 - 6 / p) *
            lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  by_cases hp2 : 2 ≤ p
  · have hV := unitBallVol3_pos
    refine ⟨1, (8 * unitBallVol3) ^ (1 - 2 / p), zero_lt_one,
      Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    intro R s t f hR hs hst ht hf
    have hts : 0 < t - s := sub_pos.2 hst
    have ht0 : 0 ≤ t := by linarith
    have hp_pos : 0 < p := by linarith
    have hint : ∫ x in annulusSet s t, ‖f x‖ ^ 2 =
        lpNorm f (ENNReal.ofReal 2) (volume.restrict (annulusSet s t)) ^ (2 : ℝ) := by
      rw [← integral_norm_rpow_eq_lpNorm_rpow hf zero_lt_two s t]
      simp_rw [Real.rpow_two]
    have hholder := lpNorm_rpow_le_of_exponent_le hf zero_lt_two hp2 (r₁ := s) ht0 ht
    have hexp3 : 3 - 3 * (2 : ℝ) / p = 3 - 6 / p := by ring
    rw [hexp3] at hholder
    have hmono := lpNorm_mono_annulusSet hf (ENNReal.ofReal p)
      (show R ≤ s by linarith) ht
    have hmono_sq :
        lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) ^ (2 : ℝ) ≤
          lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
      have hsq := pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 2
      simpa [Real.rpow_two] using hsq
    have hmain : (1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖f x‖ ^ 2 ≤
        ((8 * unitBallVol3) ^ (1 - 2 / p) / (t - s) ^ 2) * R ^ (3 - 6 / p) *
          lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
      rw [hint]
      calc
        (1 / (t - s) ^ 2) *
            lpNorm f (ENNReal.ofReal 2) (volume.restrict (annulusSet s t)) ^ (2 : ℝ)
            ≤ (1 / (t - s) ^ 2) *
                ((8 * unitBallVol3) ^ (1 - 2 / p) * R ^ (3 - 6 / p) *
                  lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) ^ (2 : ℝ)) := by
              gcongr
        _ ≤ (1 / (t - s) ^ 2) *
              ((8 * unitBallVol3) ^ (1 - 2 / p) * R ^ (3 - 6 / p) *
                lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmono_sq (by positivity)) (by positivity)
        _ = ((8 * unitBallVol3) ^ (1 - 2 / p) / (t - s) ^ 2) * R ^ (3 - 6 / p) *
              lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
              ring
    have hnonneg1 : 0 ≤ ε * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 :=
      mul_nonneg hε.le (sq_nonneg _)
    have hnonneg2 : 0 ≤ (1 / (t - s) ^ (6 / p - 1)) *
        lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
      mul_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hts.le _)) (sq_nonneg _)
    linarith
  · push Not at hp2
    have hp_pos : 0 < p := by linarith
    have h6p : 0 < 6 - p := by linarith
    have h2p : 0 < 2 - p := by linarith
    let a : ℝ := (6 - p) / (2 * p)
    let b : ℝ := (6 - p) / (3 * (2 - p))
    have hab : a.HolderConjugate b := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · dsimp [a]
        rw [one_lt_div (by positivity)]
        linarith
      · dsimp [a, b]
        field_simp [h6p.ne', hp_pos.ne', h2p.ne']
        ring
    obtain ⟨C_ε, hC_ε, hyoung⟩ := exists_young_mul_rpow_le hab hε
    refine ⟨C_ε, 1, hC_ε, zero_lt_one, ?_⟩
    intro R s t f hR hs hst ht hf
    have hts : 0 < t - s := sub_pos.2 hst
    let θ : ℝ := 2 * p / (6 - p)
    let η : ℝ := 3 * (2 - p) / (6 - p)
    have hθ : 0 ≤ θ := by positivity
    have hη : 0 ≤ η := by positivity
    have hθη : θ + η = 1 := by
      dsimp [θ, η]
      field_simp [h6p.ne']
      ring
    have hexp : 1 / (2 : ℝ) = θ / p + η / 6 := by
      dsimp [θ, η]
      field_simp [h6p.ne', hp_pos.ne']
      ring
    have hinterp := lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow hf hp_pos (by norm_num : (0 : ℝ) < 6)
      zero_lt_two hθ hη hθη hexp s t
    have hsq := Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg hinterp (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.mul_rpow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
      (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
      ← Real.rpow_mul MeasureTheory.lpNorm_nonneg,
      ← Real.rpow_mul MeasureTheory.lpNorm_nonneg] at hsq
    have h2b : 2 / b = η * 2 := by
      dsimp [b, η]
      field_simp [h6p.ne', h2p.ne']
    have hint : ∫ x in annulusSet s t, ‖f x‖ ^ 2 =
        lpNorm f (ENNReal.ofReal 2) (volume.restrict (annulusSet s t)) ^ (2 : ℝ) := by
      rw [← integral_norm_rpow_eq_lpNorm_rpow hf zero_lt_two s t]
      simp_rw [Real.rpow_two]
    have h6_eq : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := by norm_num
    rw [h6_eq] at hsq
    let Np := lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet s t))
    let N6 := lpNorm f 6 (volume.restrict (annulusSet s t))
    have hprod_le : (1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖f x‖ ^ 2 ≤
        ((1 / (t - s) ^ 2) * Np ^ (θ * 2)) * N6 ^ (2 / b) := by
      rw [hint, h2b]
      calc
        (1 / (t - s) ^ 2) *
            lpNorm f (ENNReal.ofReal 2) (volume.restrict (annulusSet s t)) ^ (2 : ℝ)
            ≤ (1 / (t - s) ^ 2) * (Np ^ (θ * 2) * N6 ^ (η * 2)) := by gcongr
        _ = ((1 / (t - s) ^ 2) * Np ^ (θ * 2)) * N6 ^ (η * 2) := by ring
    have hy_app := hyoung (A := (1 / (t - s) ^ 2) * Np ^ (θ * 2)) (B := N6)
      (mul_nonneg (by positivity) (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
      MeasureTheory.lpNorm_nonneg
    have hAa : ((1 / (t - s) ^ 2) * Np ^ (θ * 2)) ^ a =
        (1 / (t - s) ^ (6 / p - 1)) * Np ^ 2 := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
        ← Real.rpow_mul MeasureTheory.lpNorm_nonneg]
      have hts_pow : (1 / (t - s) ^ 2) ^ a = 1 / (t - s) ^ (6 / p - 1) := by
        rw [one_div, one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (t - s) 2,
          ← Real.rpow_mul hts.le]
        congr 2
        dsimp [a]
        field_simp [hp_pos.ne']
      have hNp_pow : Np ^ (θ * 2 * a) = Np ^ 2 := by
        have hex : θ * 2 * a = (2 : ℕ) := by
          dsimp [θ, a]
          field_simp [h6p.ne', hp_pos.ne']
        rw [hex, Real.rpow_natCast]
      rw [hts_pow, hNp_pow]
    have hN6_mono : N6 ^ 2 ≤ lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 :=
      pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg
        (lpNorm_mono_annulusSet hf 6 (show R ≤ s by linarith) le_rfl) 2
    have hNp_mono : Np ^ 2 ≤
        lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
      pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg
        (lpNorm_mono_annulusSet hf (ENNReal.ofReal p) (show R ≤ s by linarith) ht) 2
    have hnonneg3 : 0 ≤ (1 / (t - s) ^ 2) * R ^ (3 - 6 / p) *
        lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hR.le _)) (sq_nonneg _)
    calc
      (1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖f x‖ ^ 2
          ≤ ε * N6 ^ 2 + C_ε * ((1 / (t - s) ^ 2) * Np ^ (θ * 2)) ^ a :=
            hprod_le.trans hy_app
      _ = ε * N6 ^ 2 + (C_ε / (t - s) ^ (6 / p - 1)) * Np ^ 2 := by
            rw [hAa]; ring
      _ ≤ ε * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 +
            (C_ε / (t - s) ^ (6 / p - 1)) *
              lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
            gcongr
      _ ≤ ε * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 +
            (C_ε / (t - s) ^ (6 / p - 1)) *
              lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 +
            (1 / (t - s) ^ 2) * R ^ (3 - 6 / p) *
              lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
            linarith

/-- Young-type $L^6$–$L^p$ absorption estimate for `termJ1` on $B_t \setminus B_s$. -/
theorem exists_termJ1_le_young {p q r ε δ σ : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ C_ε C_δ C_σ C : ℝ, 0 < C_ε ∧ 0 < C_δ ∧ 0 < C_σ ∧ 0 < C ∧
      ∀ {R s t : ℝ} {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → Continuous θ →
        termJ1 R s t u v θ ≤
          ε * lpNorm u 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_ε / (t - s) ^ (6 / p - 1)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 +
          (C / (t - s) ^ 2) * R ^ (3 - 6 / p) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 +
          δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_δ / (t - s) ^ (6 / q - 1)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 +
          (C / (t - s) ^ 2) * R ^ (3 - 6 / q) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 +
          σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_σ / (t - s) ^ (6 / r - 1)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ 2 +
          (C / (t - s) ^ 2) * R ^ (3 - 6 / r) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  obtain ⟨C_ε, C_u, hC_ε, hC_u, hu_est⟩ := exists_l2_sq_le_young_l6_lp (F := Euc3) hp hε
  obtain ⟨C_δ, C_v, hC_δ, hC_v, hv_est⟩ := exists_l2_sq_le_young_l6_lp (F := Euc3) hq hδ
  obtain ⟨C_σ, C_θ, hC_σ, hC_θ, hθ_est⟩ := exists_l2_sq_le_young_l6_lp (F := ℝ) hr hσ
  let C : ℝ := max (max C_u C_v) C_θ
  have hC : 0 < C := lt_of_lt_of_le hC_u (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_ε, C_δ, C_σ, C, hC_ε, hC_δ, hC_σ, hC, ?_⟩
  intro R s t u v θ hR hs hst ht hu hv hθ
  have hts : 0 < t - s := sub_pos.2 hst
  have hθ_sub : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  have hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (annulusSet s t) volume :=
    integrableOn_annulusSet_of_continuous (hu.norm.pow 2) s t
  have hint_v : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) (annulusSet s t) volume :=
    integrableOn_annulusSet_of_continuous (hv.norm.pow 2) s t
  have hint_θ : IntegrableOn (fun x ↦ |θ x - thetaMean R θ| ^ 2) (annulusSet s t) volume :=
    integrableOn_annulusSet_of_continuous (hθ_sub.abs.pow 2) s t
  have hsplit : termJ1 R s t u v θ =
      (1 / (t - s) ^ 2) * (∫ x in annulusSet s t, ‖u x‖ ^ 2) +
      (1 / (t - s) ^ 2) * (∫ x in annulusSet s t, ‖v x‖ ^ 2) +
      (1 / (t - s) ^ 2) * ∫ x in annulusSet s t, ‖θ x - thetaMean R θ‖ ^ 2 := by
    rw [termJ1_def]
    rw [integral_add (f := fun x ↦ ‖u x‖ ^ 2 + ‖v x‖ ^ 2)
      (g := fun x ↦ |θ x - thetaMean R θ| ^ 2) (hint_u.fun_add hint_v) hint_θ]
    rw [integral_add (f := fun x ↦ ‖u x‖ ^ 2) (g := fun x ↦ ‖v x‖ ^ 2) hint_u hint_v]
    simp only [Real.norm_eq_abs]
    ring
  have bu := hu_est hR hs hst ht hu
  have bv := hv_est hR hs hst ht hv
  have bθ := hθ_est hR hs hst ht hθ_sub
  have hCu_le : C_u ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCv_le : C_v ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCθ_le : C_θ ≤ C := le_max_right _ _
  have hmono_u : (C_u / (t - s) ^ 2) * R ^ (3 - 6 / p) *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 ≤
      (C / (t - s) ^ 2) * R ^ (3 - 6 / p) *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
    gcongr
  have hmono_v : (C_v / (t - s) ^ 2) * R ^ (3 - 6 / q) *
      lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 ≤
      (C / (t - s) ^ 2) * R ^ (3 - 6 / q) *
        lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
    gcongr
  have hmono_θ : (C_θ / (t - s) ^ 2) * R ^ (3 - 6 / r) *
      lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) ^ 2 ≤
      (C / (t - s) ^ 2) * R ^ (3 - 6 / r) *
        lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
    gcongr
  rw [hsplit]
  linarith

private lemma l2_sq_le_l6_annulusSet {F : Type*} [NormedAddCommGroup F]
    {R s t : ℝ} {f : Euc3 → F} (hR : 0 < R) (hs : 3 * R / 2 ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ 2 * R)
    (hf : Continuous f) :
    ∫ x in annulusSet s t, ‖f x‖ ^ 2 ≤
      (8 * unitBallVol3) ^ ((2 : ℝ) / 3) * R ^ 2 *
        lpNorm f 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  have hV := unitBallVol3_pos
  have hint : ∫ x in annulusSet s t, ‖f x‖ ^ 2 =
      lpNorm f (ENNReal.ofReal 2) (volume.restrict (annulusSet s t)) ^ (2 : ℝ) := by
    rw [← integral_norm_rpow_eq_lpNorm_rpow hf zero_lt_two s t]
    simp_rw [Real.rpow_two]
  have hholder := lpNorm_rpow_le_of_exponent_le hf zero_lt_two (by norm_num : (2 : ℝ) ≤ 6)
    (r₁ := s) ht0 ht
  have h6_eq : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := by norm_num
  have hexp1 : 1 - (2 : ℝ) / 6 = 2 / 3 := by norm_num
  have hexp2 : 3 - 3 * (2 : ℝ) / 6 = (2 : ℕ) := by norm_num
  rw [h6_eq, hexp1, hexp2, Real.rpow_natCast] at hholder
  have hmono := lpNorm_mono_annulusSet hf 6 (show R ≤ s by linarith) ht
  have hmono_sq : lpNorm f 6 (volume.restrict (annulusSet s t)) ^ (2 : ℝ) ≤
      lpNorm f 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
    simpa [Real.rpow_two] using pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 2
  rw [hint]
  calc
    lpNorm f (ENNReal.ofReal 2) (volume.restrict (annulusSet s t)) ^ (2 : ℝ)
        ≤ (8 * unitBallVol3) ^ ((2 : ℝ) / 3) * R ^ 2 *
            lpNorm f 6 (volume.restrict (annulusSet s t)) ^ (2 : ℝ) := hholder
    _ ≤ (8 * unitBallVol3) ^ ((2 : ℝ) / 3) * R ^ 2 *
          lpNorm f 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
          mul_le_mul_of_nonneg_left hmono_sq (by positivity)

/-- Uniform $L^6$ bound for `termJ1` on $B_t \setminus B_s$. -/
theorem exists_termJ1_le_l6 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → Continuous θ →
        termJ1 R s t u v θ ≤
          (C * R ^ 2 / (t - s) ^ 2) *
            (lpNorm u 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 +
              lpNorm v 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 +
              lpNorm (fun x ↦ θ x - thetaMean R θ) 6
                (volume.restrict (annulusSet R (2 * R))) ^ 2) := by
  have hV := unitBallVol3_pos
  refine ⟨(8 * unitBallVol3) ^ ((2 : ℝ) / 3), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro R s t u v θ hR hs hst ht hu hv hθ
  have ht0 : 0 ≤ t := by linarith
  have hθ_sub : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  have hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (annulusSet s t) volume :=
    integrableOn_annulusSet_of_continuous (hu.norm.pow 2) s t
  have hint_v : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) (annulusSet s t) volume :=
    integrableOn_annulusSet_of_continuous (hv.norm.pow 2) s t
  have hint_θ : IntegrableOn (fun x ↦ |θ x - thetaMean R θ| ^ 2) (annulusSet s t) volume :=
    integrableOn_annulusSet_of_continuous (hθ_sub.abs.pow 2) s t
  have bu := l2_sq_le_l6_annulusSet hR hs ht0 ht hu
  have bv := l2_sq_le_l6_annulusSet hR hs ht0 ht hv
  have bθ := l2_sq_le_l6_annulusSet hR hs ht0 ht hθ_sub
  simp only [Real.norm_eq_abs] at bθ
  rw [termJ1_def]
  rw [integral_add (f := fun x ↦ ‖u x‖ ^ 2 + ‖v x‖ ^ 2)
    (g := fun x ↦ |θ x - thetaMean R θ| ^ 2) (hint_u.fun_add hint_v) hint_θ]
  rw [integral_add (f := fun x ↦ ‖u x‖ ^ 2) (g := fun x ↦ ‖v x‖ ^ 2) hint_u hint_v]
  calc
    (1 / (t - s) ^ 2) *
        ((∫ x in annulusSet s t, ‖u x‖ ^ 2) + (∫ x in annulusSet s t, ‖v x‖ ^ 2) +
          ∫ x in annulusSet s t, |θ x - thetaMean R θ| ^ 2)
        ≤ (1 / (t - s) ^ 2) *
            ((8 * unitBallVol3) ^ ((2 : ℝ) / 3) * R ^ 2 *
              (lpNorm u 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 +
                lpNorm v 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 +
                lpNorm (fun x ↦ θ x - thetaMean R θ) 6
                  (volume.restrict (annulusSet R (2 * R))) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
    _ = ((8 * unitBallVol3) ^ ((2 : ℝ) / 3) * R ^ 2 / (t - s) ^ 2) *
          (lpNorm u 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 +
            lpNorm v 6 (volume.restrict (annulusSet R (2 * R))) ^ 2 +
            lpNorm (fun x ↦ θ x - thetaMean R θ) 6
              (volume.restrict (annulusSet R (2 * R))) ^ 2) := by
          ring

/-! ## Estimates for $J_2$ -/

/-- $L^p$ volume-scaling estimate for `termJ2` when $p \ge 3$. -/
theorem exists_termJ2_le_of_three_le {p : ℝ} (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous u →
        termJ2 R s t u ≤
          (C / (t - s)) * R ^ (3 - 9 / p) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 3 := by
  have hV := unitBallVol3_pos
  refine ⟨(8 * unitBallVol3) ^ (1 - 3 / p), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro R s t u hR hs hst ht hu
  have ht0 : 0 ≤ t := by linarith
  have hts : 0 < t - s := sub_pos.2 hst
  have hint : ∫ x in annulusSet R t, ‖u x‖ ^ 3 =
      lpNorm u (ENNReal.ofReal 3) (volume.restrict (annulusSet R t)) ^ (3 : ℝ) := by
    rw [← integral_norm_rpow_eq_lpNorm_rpow hu (by norm_num : (0 : ℝ) < 3) R t]
    simp_rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  have hholder := lpNorm_rpow_le_of_exponent_le hu (by norm_num : (0 : ℝ) < 3) hp
    (r₁ := R) ht0 ht
  have hexp3 : 3 - 3 * (3 : ℝ) / p = 3 - 9 / p := by ring
  rw [hexp3] at hholder
  have hmono := lpNorm_mono_annulusSet hu (ENNReal.ofReal p) (le_rfl : R ≤ R) ht
  have hmono_cube :
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (3 : ℝ) ≤
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 3 := by
    have hcube := pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 3
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [termJ2_def, hint]
  calc
    (1 / (t - s)) * lpNorm u (ENNReal.ofReal 3) (volume.restrict (annulusSet R t)) ^ (3 : ℝ)
        ≤ (1 / (t - s)) *
            ((8 * unitBallVol3) ^ (1 - 3 / p) * R ^ (3 - 9 / p) *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (hholder.trans (mul_le_mul_of_nonneg_left hmono_cube (by positivity)))
            (div_nonneg zero_le_one hts.le)
    _ = ((8 * unitBallVol3) ^ (1 - 3 / p) / (t - s)) * R ^ (3 - 9 / p) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 3 := by
          ring

/-- $L^p$–$L^6$ interpolation estimate for `termJ2` when $1 \le p < 3$. -/
theorem termJ2_le_of_lt_three {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3)
    {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (_hR : 0 < R) (_hs : 3 * R / 2 ≤ s) (_hst : s < t) (_ht : t ≤ 2 * R) (hu : Continuous u) :
    termJ2 R s t u ≤
      (1 / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^
        (3 * p / (6 - p)) *
      lpNorm u 6 (volume.restrict (annulusSet R t)) ^ ((18 - 6 * p) / (6 - p)) := by
  have hp_pos : 0 < p := by linarith
  have h6p : 0 < 6 - p := by linarith
  let θ : ℝ := p / (6 - p)
  let η : ℝ := (6 - 2 * p) / (6 - p)
  have hθ : 0 ≤ θ := by positivity
  have hη : 0 ≤ η := div_nonneg (by linarith) h6p.le
  have hθη : θ + η = 1 := by
    dsimp [θ, η]
    field_simp [h6p.ne']
    ring
  have hexp : 1 / (3 : ℝ) = θ / p + η / 6 := by
    dsimp [θ, η]
    field_simp [h6p.ne', hp_pos.ne']
    ring
  have hinterp := lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow hu hp_pos (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) < 3) hθ hη hθη hexp R t
  have hcube := Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg hinterp (by norm_num : (0 : ℝ) ≤ 3)
  rw [Real.mul_rpow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
    (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
    ← Real.rpow_mul MeasureTheory.lpNorm_nonneg,
    ← Real.rpow_mul MeasureTheory.lpNorm_nonneg] at hcube
  have h6_eq : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := by norm_num
  have hp_pow : θ * 3 = 3 * p / (6 - p) := by dsimp [θ]; ring
  have h6_pow : η * 3 = (18 - 6 * p) / (6 - p) := by dsimp [η]; ring
  rw [h6_eq, hp_pow, h6_pow] at hcube
  have hint : ∫ x in annulusSet R t, ‖u x‖ ^ 3 =
      lpNorm u (ENNReal.ofReal 3) (volume.restrict (annulusSet R t)) ^ (3 : ℝ) := by
    rw [← integral_norm_rpow_eq_lpNorm_rpow hu (by norm_num : (0 : ℝ) < 3) R t]
    simp_rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  rw [termJ2_def, hint]
  calc
    (1 / (t - s)) * lpNorm u (ENNReal.ofReal 3) (volume.restrict (annulusSet R t)) ^ (3 : ℝ)
        ≤ (1 / (t - s)) *
            (lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (3 * p / (6 - p)) *
              lpNorm u 6 (volume.restrict (annulusSet R t)) ^ ((18 - 6 * p) / (6 - p))) := by
          gcongr
    _ = (1 / (t - s)) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^ (3 * p / (6 - p)) *
          lpNorm u 6 (volume.restrict (annulusSet R t)) ^ ((18 - 6 * p) / (6 - p)) := by
          ring

/-- Young-type $L^6$–$L^p$ absorption estimate for `termJ2` when $\frac{3}{2} < p < 3$. -/
theorem exists_termJ2_le_young_of_lt_three {p ε : ℝ} (hp1 : 3 / 2 < p) (hp3 : p < 3) (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → Continuous u →
        termJ2 R s t u ≤
          ε * lpNorm u 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_ε / (t - s) ^ ((6 - p) / (2 * p - 3))) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              (3 * p / (2 * p - 3)) := by
  have hp_pos : 0 < p := by linarith
  have h6p : 0 < 6 - p := by linarith
  have h2p3 : 0 < 2 * p - 3 := by linarith
  have h3p : 0 < 3 - p := by linarith
  let a : ℝ := (6 - p) / (2 * p - 3)
  let b : ℝ := (6 - p) / (3 * (3 - p))
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [a]
      rw [one_lt_div h2p3]
      linarith
    · dsimp [a, b]
      field_simp [h6p.ne', h2p3.ne', h3p.ne']
      ring
  obtain ⟨C_ε, hC_ε, hyoung⟩ := exists_young_mul_rpow_le hab hε
  refine ⟨C_ε, hC_ε, ?_⟩
  intro R s t u hR hs hst ht hu
  have hts : 0 < t - s := sub_pos.2 hst
  have hinterp := termJ2_le_of_lt_three (by linarith) hp3 hR hs hst ht hu
  have h2b : 2 / b = (18 - 6 * p) / (6 - p) := by
    dsimp [b]
    field_simp [h6p.ne', h3p.ne']
    ring
  let Np := lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t))
  let N6 := lpNorm u 6 (volume.restrict (annulusSet R t))
  have hy_app := hyoung (A := (1 / (t - s)) * Np ^ (3 * p / (6 - p))) (B := N6)
    (mul_nonneg (by positivity) (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
    MeasureTheory.lpNorm_nonneg
  have hAa : ((1 / (t - s)) * Np ^ (3 * p / (6 - p))) ^ a =
      (1 / (t - s) ^ ((6 - p) / (2 * p - 3))) * Np ^ (3 * p / (2 * p - 3)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
      ← Real.rpow_mul MeasureTheory.lpNorm_nonneg, one_div, one_div, Real.inv_rpow hts.le]
    have hex : 3 * p / (6 - p) * a = 3 * p / (2 * p - 3) := by
      dsimp [a]
      field_simp [h6p.ne', h2p3.ne']
    rw [hex]
  have hNp_mono : Np ≤ lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) le_rfl ht
  have hNp_pow : Np ^ (3 * p / (2 * p - 3)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
        (3 * p / (2 * p - 3)) :=
    Real.rpow_le_rpow
      (MeasureTheory.lpNorm_nonneg (f := u) (p := ENNReal.ofReal p)
        (μ := volume.restrict (annulusSet R t))) hNp_mono (by positivity)
  have hcoef : 0 ≤ C_ε / (t - s) ^ ((6 - p) / (2 * p - 3)) :=
    div_nonneg hC_ε.le (Real.rpow_nonneg hts.le _)
  calc
    termJ2 R s t u
        ≤ ((1 / (t - s)) * Np ^ (3 * p / (6 - p))) * N6 ^ (2 / b) := by
          rwa [h2b]
    _ ≤ ε * N6 ^ 2 + C_ε * ((1 / (t - s)) * Np ^ (3 * p / (6 - p))) ^ a := hy_app
    _ = ε * N6 ^ 2 +
          (C_ε / (t - s) ^ ((6 - p) / (2 * p - 3))) * Np ^ (3 * p / (2 * p - 3)) := by
          rw [hAa]; ring
    _ ≤ ε * lpNorm u 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_ε / (t - s) ^ ((6 - p) / (2 * p - 3))) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              (3 * p / (2 * p - 3)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hNp_pow hcoef) _

/-! ## Shared Hölder and interpolation helpers for $J_3$ and $J_4$ -/

private lemma conjExp_bounds_of_regime {p : ℝ} (hp1 : 3 / 2 < p) (_hp2 : p ≤ 9 / 2) :
    1 < conjExp p ∧ conjExp p < 3 ∧ 0 < 3 - conjExp p ∧ 0 < 2 * conjExp p := by
  have hp1' : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  rw [conjExp_def]
  have hgt1 : 1 < p / (p - 1) := (one_lt_div hp1').2 (by linarith)
  have hlt3 : p / (p - 1) < 3 := (div_lt_iff₀ hp1').2 (by linarith)
  exact ⟨hgt1, hlt3, by linarith, by linarith⟩

private lemma holderConj_conjExp {p : ℝ} (hp : 1 < p) : (conjExp p).HolderConjugate p := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hp0 : 0 < p := by linarith
  rw [Real.holderConjugate_iff, conjExp_def]
  refine ⟨(one_lt_div hp1).2 (by linarith), ?_⟩
  field_simp [hp0.ne', hp1.ne']
  ring

private lemma integral_sq_mul_le_holder {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {p r₁ r₂ R t : ℝ} (hp : 1 < p)
    (h1 : R ≤ r₁) (h2 : r₂ ≤ t) {f : Euc3 → F} {g : Euc3 → G}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x in annulusSet r₁ r₂, ‖f x‖ ^ 2 * ‖g x‖ ≤
      lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 *
        lpNorm g (ENNReal.ofReal p) (volume.restrict (annulusSet r₁ r₂)) := by
  have hp0 : 0 < p := by linarith
  have hconj := holderConj_conjExp hp
  have hp'0 : 0 < conjExp p := hconj.pos
  have h2p'0 : 0 < 2 * conjExp p := by positivity
  let μ := volume.restrict (annulusSet r₁ r₂)
  have hmf : MemLp f (ENNReal.ofReal (2 * conjExp p)) μ :=
    memLp_annulusSet_of_continuous hf (ENNReal.ofReal (2 * conjExp p)) r₁ r₂
  have hmg : MemLp g (ENNReal.ofReal p) μ :=
    memLp_annulusSet_of_continuous hg (ENNReal.ofReal p) r₁ r₂
  have hint_fn : Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖g x‖) μ :=
    integrableOn_annulusSet_of_continuous ((hf.norm.pow 2).mul hg.norm) r₁ r₂
  have hofReal : ∫ x in annulusSet r₁ r₂, ‖f x‖ ^ 2 * ‖g x‖ =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ‖g x‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
      hint_fn.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← Real.rpow_natCast ‖f x‖ 2,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg 2), ofReal_norm,
      ofReal_norm, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (hf.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)) hg.aestronglyMeasurable.eNorm
  simp_rw [← ENNReal.rpow_mul] at hholder
  have h2div : 1 / conjExp p = (1 / (2 * conjExp p)) * 2 := by field_simp [hp'0.ne']
  rw [h2div, ENNReal.rpow_mul] at hholder
  have hf_lp : (∫⁻ x, ‖f x‖ₑ ^ (2 * conjExp p) ∂μ) ^ (1 / (2 * conjExp p)) =
      eLpNorm f (ENNReal.ofReal (2 * conjExp p)) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal h2p'0.le]
  have hg_lp : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  rw [hf_lp, hg_lp] at hholder
  have hne_top :
      eLpNorm f (ENNReal.ofReal (2 * conjExp p)) μ ^ (2 : ℝ) *
        eLpNorm g (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmf.eLpNorm_ne_top)
      hmg.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hne_top hholder
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  have hnorm_eq :
      (eLpNorm f (ENNReal.ofReal (2 * conjExp p)) μ).toReal ^ (2 : ℝ) =
        lpNorm f (ENNReal.ofReal (2 * conjExp p)) μ ^ 2 := by
    rw [MeasureTheory.toReal_eLpNorm, Real.rpow_two]
  dsimp only [Pi.mul_apply] at hreal
  rw [← hofReal, hnorm_eq, MeasureTheory.toReal_eLpNorm] at hreal
  have hmono := lpNorm_mono_annulusSet hf (ENNReal.ofReal (2 * conjExp p)) h1 h2
  have hmono_sq :
      lpNorm f (ENNReal.ofReal (2 * conjExp p)) μ ^ 2 ≤
        lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 :=
    pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 2
  exact hreal.trans (mul_le_mul_of_nonneg_right hmono_sq MeasureTheory.lpNorm_nonneg)

private lemma l2p'_sq_le_interp {F : Type*} [NormedAddCommGroup F]
    {p q : ℝ} (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq1 : 1 ≤ q) (hq2 : q < 2 * conjExp p)
    {f : Euc3 → F} (hf : Continuous f) (R t : ℝ) :
    lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 ≤
      lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^
        (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) *
      lpNorm f 6 (volume.restrict (annulusSet R t)) ^
        ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)) := by
  obtain ⟨hp'1, hp'3, h3p', h2p'0⟩ := conjExp_bounds_of_regime hp1 hp2
  have hq0 : 0 < q := by linarith
  have h6q : 0 < 6 - q := by linarith
  have hp'0 : 0 < conjExp p := by linarith
  let θ : ℝ := (3 - conjExp p) * q / ((6 - q) * conjExp p)
  let η : ℝ := (6 * conjExp p - 3 * q) / ((6 - q) * conjExp p)
  have hθ : 0 ≤ θ := by positivity
  have hη : 0 ≤ η := div_nonneg (by linarith) (by positivity)
  have hθη : θ + η = 1 := by
    dsimp [θ, η]
    field_simp [h6q.ne', hp'0.ne']
    ring
  have hexp : 1 / (2 * conjExp p) = θ / q + η / 6 := by
    dsimp [θ, η]
    field_simp [h6q.ne', hp'0.ne', hq0.ne']
    ring
  have hinterp := lpNorm_le_lpNorm_rpow_mul_lpNorm_rpow hf hq0 (by norm_num : (0 : ℝ) < 6)
    h2p'0 hθ hη hθη hexp R t
  have hsq := Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg hinterp (by norm_num : (0 : ℝ) ≤ 2)
  rw [Real.mul_rpow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
    (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
    ← Real.rpow_mul MeasureTheory.lpNorm_nonneg,
    ← Real.rpow_mul MeasureTheory.lpNorm_nonneg] at hsq
  have h6_eq : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := by norm_num
  have hq_pow : θ * 2 = 2 * (3 - conjExp p) * q / ((6 - q) * conjExp p) := by
    dsimp [θ]; ring
  have h6_pow : η * 2 = (12 * conjExp p - 6 * q) / ((6 - q) * conjExp p) := by
    dsimp [η]; ring
  rw [h6_eq, hq_pow, h6_pow, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hsq
  exact hsq

private lemma exists_holder_prod_l2p'_sq_le_young {F : Type*} [NormedAddCommGroup F]
    {p q C₀ δ : ℝ} (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq1 : 1 ≤ q) (hq2 : q < 2 * conjExp p)
    (hC₀ : 0 < C₀) (hδ : 0 < δ) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {R s t A : ℝ} {f : Euc3 → F},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R → 0 ≤ A → Continuous f →
        (C₀ / (t - s)) * A *
          lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 ≤
          δ * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_δ / (t - s) ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q))) *
            A ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q)) *
            lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  obtain ⟨hp'1, hp'3, h3p', h2p'0⟩ := conjExp_bounds_of_regime hp1 hp2
  have hq0 : 0 < q := by linarith
  have h6q : 0 < 6 - q := by linarith
  have hp'0 : 0 < conjExp p := by linarith
  have h12p'6q : 0 < 12 * conjExp p - 6 * q := by linarith
  let a : ℝ := (6 - q) * conjExp p / ((3 - conjExp p) * q)
  let b : ℝ := (6 - q) * conjExp p / (3 * (2 * conjExp p - q))
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [a]
      rw [one_lt_div (by positivity)]
      nlinarith
    · dsimp [a, b]
      have h2p'q : 0 < 2 * conjExp p - q := by linarith
      field_simp [h6q.ne', hp'0.ne', h3p'.ne', hq0.ne', h2p'q.ne']
      ring
  obtain ⟨C_y, hC_y, hyoung⟩ := exists_young_mul_rpow_le hab hδ
  refine ⟨C_y * C₀ ^ a, mul_pos hC_y (Real.rpow_pos_of_pos hC₀ _), ?_⟩
  intro R s t A f hR hs hst ht hA hf
  have hts : 0 < t - s := sub_pos.2 hst
  have hinterp := l2p'_sq_le_interp hp1 hp2 hq1 hq2 hf R t
  have h2b : 2 / b = (12 * conjExp p - 6 * q) / ((6 - q) * conjExp p) := by
    dsimp [b]
    have h2p'q : 0 < 2 * conjExp p - q := by linarith
    field_simp [h6q.ne', hp'0.ne', h2p'q.ne']
    ring
  let Nq := lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R t))
  let N6 := lpNorm f 6 (volume.restrict (annulusSet R t))
  let X := (C₀ / (t - s)) * A * Nq ^ (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p))
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (by positivity) hA)
    (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
  have hprod : (C₀ / (t - s)) * A *
      lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 ≤
      X * N6 ^ (2 / b) := by
    rw [h2b]
    calc
      (C₀ / (t - s)) * A *
          lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2
          ≤ (C₀ / (t - s)) * A *
              (Nq ^ (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) *
                N6 ^ ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p))) := by
            gcongr
      _ = X * N6 ^ ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)) := by
            dsimp [X]; ring
  have hy_app := hyoung hX0
    (MeasureTheory.lpNorm_nonneg (f := f) (p := 6) (μ := volume.restrict (annulusSet R t)))
  have hXa : X ^ a = (C₀ ^ a / (t - s) ^ a) * A ^ a * Nq ^ 2 := by
    dsimp [X]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
      Real.mul_rpow (by positivity) hA, Real.div_rpow hC₀.le hts.le,
      ← Real.rpow_mul MeasureTheory.lpNorm_nonneg]
    have hNq_pow : Nq ^ (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p) * a) = Nq ^ 2 := by
      have hex : 2 * (3 - conjExp p) * q / ((6 - q) * conjExp p) * a = (2 : ℕ) := by
        dsimp [a]
        field_simp [h6q.ne', hp'0.ne', h3p'.ne', hq0.ne']
      rw [hex, Real.rpow_natCast]
    rw [hNq_pow]
  have hNq_mono : Nq ^ 2 ≤
      lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
    pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg
      (lpNorm_mono_annulusSet hf (ENNReal.ofReal q) le_rfl ht) 2
  calc
    (C₀ / (t - s)) * A *
        lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2
        ≤ δ * N6 ^ 2 + C_y * X ^ a := hprod.trans hy_app
    _ = δ * N6 ^ 2 + ((C_y * C₀ ^ a) / (t - s) ^ a) * A ^ a * Nq ^ 2 := by
        rw [hXa]; ring
    _ ≤ δ * lpNorm f 6 (volume.restrict (annulusSet R t)) ^ 2 +
          ((C_y * C₀ ^ a) / (t - s) ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q))) *
            A ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q)) *
            lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
        gcongr

private lemma l2p'_sq_le_of_ge_two_conjExp {F : Type*} [NormedAddCommGroup F]
    {p q R t : ℝ} (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq : 2 * conjExp p ≤ q)
    (hR : 0 < R) (ht0 : 0 ≤ t) (ht : t ≤ 2 * R) {f : Euc3 → F} (hf : Continuous f) :
    lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 ≤
      (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * R ^ (3 - 3 / p - 6 / q) *
        lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  have hV := unitBallVol3_pos
  obtain ⟨_, _, _, h2p'0⟩ := conjExp_bounds_of_regime hp1 hp2
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hholder := lpNorm_le_lpNorm_mul_measureReal_rpow hf h2p'0 hq R t
  have hsq := pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hholder 2
  rw [mul_pow, ← Real.rpow_natCast (volume.real (annulusSet R t) ^ _) 2,
    ← Real.rpow_mul measureReal_nonneg] at hsq
  have hexp_1 : (1 / (2 * conjExp p) - 1 / q) * (2 : ℕ) = 1 - 1 / p - 2 / q := by
    rw [conjExp_def]
    push_cast
    field_simp [hp0.ne', hp1'.ne', hq0.ne']
  have hexp_nonneg : 0 ≤ 1 - 1 / p - 2 / q := by
    rw [← hexp_1]
    exact mul_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le h2p'0 hq)) (by norm_num)
  have hexp_3 : (3 : ℕ) * (1 - 1 / p - 2 / q) = 3 - 3 / p - 6 / q := by
    push_cast; ring
  rw [hexp_1] at hsq
  have hvol : volume.real (annulusSet R t) ^ (1 - 1 / p - 2 / q) ≤
      (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * R ^ (3 - 3 / p - 6 / q) := by
    calc
      volume.real (annulusSet R t) ^ (1 - 1 / p - 2 / q)
          ≤ ((8 * unitBallVol3) * R ^ 3) ^ (1 - 1 / p - 2 / q) :=
            Real.rpow_le_rpow measureReal_nonneg
              (volume_real_annulusSet_le_eight_mul ht0 ht) hexp_nonneg
      _ = (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * (R ^ (3 : ℕ)) ^ (1 - 1 / p - 2 / q) :=
            Real.mul_rpow (by positivity) (by positivity)
      _ = (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * R ^ (3 - 3 / p - 6 / q) := by
            rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le, hexp_3]
  have hmono := lpNorm_mono_annulusSet hf (ENNReal.ofReal q) (le_rfl : R ≤ R) ht
  have hmono_sq :
      lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ 2 ≤
        lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
    pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 2
  calc
    lpNorm f (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2
        ≤ lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^ 2 *
            volume.real (annulusSet R t) ^ (1 - 1 / p - 2 / q) := hsq
    _ ≤ lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
          ((8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * R ^ (3 - 3 / p - 6 / q)) :=
          mul_le_mul hmono_sq hvol (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _)
    _ = (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * R ^ (3 - 3 / p - 6 / q) *
          lpNorm f (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
          ring

/-! ## Estimates for $J_3$ -/

private lemma termJ3_le_holder_prod {p C_bog R s t : ℝ}
    {u v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hp : 1 < p) (hCbog : 0 < C_bog) (_hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t)
    (ht : t ≤ 2 * R) (hu : Continuous u) (hv : Continuous v) (hw_cd : ContDiff ℝ 1 w)
    (hw_bd : lpNorm (fderiv ℝ w) (ENNReal.ofReal p) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
      (C_bog / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t))) :
    termJ3 s t u v w ≤
      ((C_bog + 1) / (t - s)) *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
        lpNorm v (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hw_cont : Continuous (fderiv ℝ w) := hw_cd.continuous_fderiv one_ne_zero
  have hR_2t3 : R ≤ 2 * t / 3 := by linarith
  have hR_s : R ≤ s := by linarith
  have h1 := integral_sq_mul_le_holder hp hR_2t3 (le_refl t) hv hw_cont
  have h2 := integral_sq_mul_le_holder hp hR_s (le_refl t) hv hu
  have hu_mono1 : lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) hR_s (le_refl t)
  have hw_le : lpNorm (fderiv ℝ w) (ENNReal.ofReal p)
      (volume.restrict (annulusSet (2 * t / 3) t)) ≤
      (C_bog / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) :=
    hw_bd.trans (mul_le_mul_of_nonneg_left hu_mono1 (by positivity))
  have h1' : ∫ x in annulusSet (2 * t / 3) t, ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖ ≤
      lpNorm v (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 *
        ((C_bog / (t - s)) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t))) :=
    h1.trans (mul_le_mul_of_nonneg_left hw_le (sq_nonneg _))
  have h2' : ∫ x in annulusSet s t, ‖v x‖ ^ 2 * ‖u x‖ ≤
      lpNorm v (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) :=
    h2.trans (mul_le_mul_of_nonneg_left hu_mono1 (sq_nonneg _))
  rw [termJ3_def]
  calc
    (∫ x in annulusSet (2 * t / 3) t, ‖v x‖ ^ 2 * ‖fderiv ℝ w x‖) +
        (1 / (t - s)) * ∫ x in annulusSet s t, ‖v x‖ ^ 2 * ‖u x‖
        ≤ lpNorm v (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 *
            ((C_bog / (t - s)) *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t))) +
          (1 / (t - s)) *
            (lpNorm v (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t))) :=
          add_le_add h1' (mul_le_mul_of_nonneg_left h2' (by positivity))
    _ = ((C_bog + 1) / (t - s)) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
          lpNorm v (ENNReal.ofReal (2 * conjExp p)) (volume.restrict (annulusSet R t)) ^ 2 := by
          ring

/-- Young-type $L^6$–$L^q$ absorption estimate for `termJ3` when $1 \le q < 2p'$. -/
theorem exists_termJ3_le_young {p q C_bog δ : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq1 : 1 ≤ q) (hq2 : q < 2 * conjExp p)
    (hCbog : 0 < C_bog) (hδ : 0 < δ) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {R s t : ℝ} {u v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → ContDiff ℝ 1 w →
        lpNorm (fderiv ℝ w) (ENNReal.ofReal p) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
          (C_bog / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) →
        termJ3 s t u v w ≤
          δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_δ / (t - s) ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q))) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              ((6 - q) * conjExp p / ((3 - conjExp p) * q)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  obtain ⟨hp'1, hp'3, h3p', _⟩ := conjExp_bounds_of_regime hp1 hp2
  have hq0 : 0 < q := by linarith
  have h6q : 0 < 6 - q := by linarith
  have hp'0 : 0 < conjExp p := by linarith
  obtain ⟨C_δ, hC_δ, hyoung⟩ := exists_holder_prod_l2p'_sq_le_young (F := Euc3)
    hp1 hp2 hq1 hq2 (by linarith : 0 < C_bog + 1) hδ
  refine ⟨C_δ, hC_δ, ?_⟩
  intro R s t u v w hR hs hst ht hu hv hw_cd hw_bd
  have hbase := termJ3_le_holder_prod (by linarith) hCbog hR hs hst ht hu hv hw_cd hw_bd
  have hy := hyoung hR hs hst ht
    (MeasureTheory.lpNorm_nonneg (f := u) (p := ENNReal.ofReal p)
      (μ := volume.restrict (annulusSet R t))) hv
  have hu_mono : lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) le_rfl ht
  have hts : 0 < t - s := sub_pos.2 hst
  have hexp_nonneg : 0 ≤ (6 - q) * conjExp p / ((3 - conjExp p) * q) := by positivity
  have hu_pow :
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^
        ((6 - q) * conjExp p / ((3 - conjExp p) * q)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
        ((6 - q) * conjExp p / ((3 - conjExp p) * q)) :=
    Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg hu_mono hexp_nonneg
  have hcoef_nonneg : 0 ≤ C_δ / (t - s) ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q)) := by
    positivity
  calc
    termJ3 s t u v w
        ≤ δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
            (C_δ / (t - s) ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q))) *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^
                ((6 - q) * conjExp p / ((3 - conjExp p) * q)) *
              lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
          hbase.trans hy
    _ ≤ δ * lpNorm v 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_δ / (t - s) ^ ((6 - q) * conjExp p / ((3 - conjExp p) * q))) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              ((6 - q) * conjExp p / ((3 - conjExp p) * q)) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_pow hcoef_nonneg) (sq_nonneg _)) _

/-- $L^q$–$L^6$ interpolation estimate for `termJ3` when $1 \le q < 2p'$. -/
theorem exists_termJ3_le_interp {p q C_bog : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq1 : 1 ≤ q) (hq2 : q < 2 * conjExp p)
    (hCbog : 0 < C_bog) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {u v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → ContDiff ℝ 1 w →
        lpNorm (fderiv ℝ w) (ENNReal.ofReal p) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
          (C_bog / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) →
        termJ3 s t u v w ≤
          (C / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
          lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^
            (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) *
          lpNorm v 6 (volume.restrict (annulusSet R t)) ^
            ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)) := by
  refine ⟨C_bog + 1, by linarith, ?_⟩
  intro R s t u v w hR hs hst ht hu hv hw_cd hw_bd
  have hts : 0 < t - s := sub_pos.2 hst
  have hbase := termJ3_le_holder_prod (by linarith) hCbog hR hs hst ht hu hv hw_cd hw_bd
  have hinterp := l2p'_sq_le_interp hp1 hp2 hq1 hq2 hv R t
  have hpref : 0 ≤ ((C_bog + 1) / (t - s)) *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) :=
    mul_nonneg (div_nonneg (by linarith) hts.le) MeasureTheory.lpNorm_nonneg
  calc
    termJ3 s t u v w
        ≤ ((C_bog + 1) / (t - s)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
            (lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^
              (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) *
            lpNorm v 6 (volume.restrict (annulusSet R t)) ^
              ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p))) :=
          hbase.trans (mul_le_mul_of_nonneg_left hinterp hpref)
    _ = ((C_bog + 1) / (t - s)) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
          lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R t)) ^
            (2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)) *
          lpNorm v 6 (volume.restrict (annulusSet R t)) ^
            ((12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)) := by
          ring

/-- Volume-scaling estimate for `termJ3` when $q \ge 2p'$. -/
theorem exists_termJ3_le_of_ge_two_conjExp {p q C_bog : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq : 2 * conjExp p ≤ q) (hCbog : 0 < C_bog) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {u v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous v → ContDiff ℝ 1 w →
        lpNorm (fderiv ℝ w) (ENNReal.ofReal p) (volume.restrict (annulusSet (2 * t / 3) t)) ≤
          (C_bog / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) →
        termJ3 s t u v w ≤
          (C / (t - s)) * R ^ (3 - 3 / p - 6 / q) *
            lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) := by
  have hV := unitBallVol3_pos
  refine ⟨(C_bog + 1) * (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q),
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro R s t u v w hR hs hst ht hu hv hw_cd hw_bd
  have hts : 0 < t - s := sub_pos.2 hst
  have hbase := termJ3_le_holder_prod (by linarith) hCbog hR hs hst ht hu hv hw_cd hw_bd
  have hvol := l2p'_sq_le_of_ge_two_conjExp hp1 hp2 hq hR (by linarith) ht hv
  have hu_mono : lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) le_rfl ht
  have hpref_nonneg : 0 ≤ ((C_bog + 1) / (t - s)) *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    mul_nonneg (div_nonneg (by linarith) hts.le) MeasureTheory.lpNorm_nonneg
  calc
    termJ3 s t u v w
        ≤ ((C_bog + 1) / (t - s)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) *
            ((8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) * R ^ (3 - 3 / p - 6 / q) *
              lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2) :=
          hbase.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_mono (div_nonneg (by linarith) hts.le))
            (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hvol hpref_nonneg))
    _ = ((C_bog + 1) * (8 * unitBallVol3) ^ (1 - 1 / p - 2 / q) / (t - s)) *
          R ^ (3 - 3 / p - 6 / q) *
          lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) := by
          ring

/-! ## Estimates for $J_4$ -/

private lemma termJ4_le_holder_prod {p R s t : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t)
    (hu : Continuous u) (hθ : Continuous θ) :
    termJ4 R s t u θ ≤
      (1 / (t - s)) *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
        lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal (2 * conjExp p))
          (volume.restrict (annulusSet R t)) ^ 2 := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hθ_sub : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  have hR_s : R ≤ s := by linarith
  have hholder := integral_sq_mul_le_holder hp hR_s (le_refl t) hθ_sub hu
  simp only [Real.norm_eq_abs] at hholder
  have hu_mono : lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) hR_s (le_refl t)
  rw [termJ4_def]
  calc
    (1 / (t - s)) * ∫ x in annulusSet s t, |θ x - thetaMean R θ| ^ 2 * ‖u x‖
        ≤ (1 / (t - s)) *
            (lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal (2 * conjExp p))
              (volume.restrict (annulusSet R t)) ^ 2 *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t))) := by
          gcongr
          exact hholder.trans (mul_le_mul_of_nonneg_left hu_mono (sq_nonneg _))
    _ = (1 / (t - s)) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
          lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal (2 * conjExp p))
            (volume.restrict (annulusSet R t)) ^ 2 := by
          ring

/-- Young-type $L^6$–$L^r$ absorption estimate for `termJ4` when $1 \le r < 2p'$. -/
theorem exists_termJ4_le_young {p r σ : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hr1 : 1 ≤ r) (hr2 : r < 2 * conjExp p)
    (hσ : 0 < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous θ →
        termJ4 R s t u θ ≤
          σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_σ / (t - s) ^ ((6 - r) * conjExp p / ((3 - conjExp p) * r))) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              ((6 - r) * conjExp p / ((3 - conjExp p) * r)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ 2 := by
  obtain ⟨hp'1, hp'3, h3p', _⟩ := conjExp_bounds_of_regime hp1 hp2
  have hr0 : 0 < r := by linarith
  have h6r : 0 < 6 - r := by linarith
  have hp'0 : 0 < conjExp p := by linarith
  obtain ⟨C_σ, hC_σ, hyoung⟩ := exists_holder_prod_l2p'_sq_le_young (F := ℝ)
    hp1 hp2 hr1 hr2 zero_lt_one hσ
  refine ⟨C_σ, hC_σ, ?_⟩
  intro R s t u θ hR hs hst ht hu hθ
  have hts : 0 < t - s := sub_pos.2 hst
  have hθ_sub : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  have hbase := termJ4_le_holder_prod (p := p) (by linarith) hR hs hst hu hθ
  have hy := hyoung hR hs hst ht
    (MeasureTheory.lpNorm_nonneg (f := u) (p := ENNReal.ofReal p)
      (μ := volume.restrict (annulusSet R t))) hθ_sub
  have hu_mono : lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) le_rfl ht
  have hexp_nonneg : 0 ≤ (6 - r) * conjExp p / ((3 - conjExp p) * r) := by positivity
  have hu_pow :
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^
        ((6 - r) * conjExp p / ((3 - conjExp p) * r)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
        ((6 - r) * conjExp p / ((3 - conjExp p) * r)) :=
    Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg hu_mono hexp_nonneg
  have hcoef_nonneg : 0 ≤ C_σ / (t - s) ^ ((6 - r) * conjExp p / ((3 - conjExp p) * r)) := by
    positivity
  calc
    termJ4 R s t u θ
        ≤ σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
            (C_σ / (t - s) ^ ((6 - r) * conjExp p / ((3 - conjExp p) * r))) *
              lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ^
                ((6 - r) * conjExp p / ((3 - conjExp p) * r)) *
              lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
                (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
          hbase.trans hy
    _ ≤ σ * lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^ 2 +
          (C_σ / (t - s) ^ ((6 - r) * conjExp p / ((3 - conjExp p) * r))) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^
              ((6 - r) * conjExp p / ((3 - conjExp p) * r)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_pow hcoef_nonneg) (sq_nonneg _)) _

/-- $L^r$–$L^6$ interpolation estimate for `termJ4` when $1 \le r < 2p'$. -/
theorem termJ4_le_interp {p r : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hr1 : 1 ≤ r) (hr2 : r < 2 * conjExp p)
    {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hs : 3 * R / 2 ≤ s) (hst : s < t) (_ht : t ≤ 2 * R)
    (hu : Continuous u) (hθ : Continuous θ) :
    termJ4 R s t u θ ≤
      (1 / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
      lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R t)) ^
        (2 * (3 - conjExp p) * r / ((6 - r) * conjExp p)) *
      lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^
        ((12 * conjExp p - 6 * r) / ((6 - r) * conjExp p)) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hθ_sub : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  have hbase := termJ4_le_holder_prod (p := p) (by linarith) hR hs hst hu hθ
  have hinterp := l2p'_sq_le_interp hp1 hp2 hr1 hr2 hθ_sub R t
  have hpref : 0 ≤ (1 / (t - s)) *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) :=
    mul_nonneg (div_nonneg zero_le_one hts.le) MeasureTheory.lpNorm_nonneg
  calc
    termJ4 R s t u θ
        ≤ (1 / (t - s)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
            (lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R t)) ^
              (2 * (3 - conjExp p) * r / ((6 - r) * conjExp p)) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^
              ((12 * conjExp p - 6 * r) / ((6 - r) * conjExp p))) :=
          hbase.trans (mul_le_mul_of_nonneg_left hinterp hpref)
    _ = (1 / (t - s)) * lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) *
          lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
            (volume.restrict (annulusSet R t)) ^
            (2 * (3 - conjExp p) * r / ((6 - r) * conjExp p)) *
          lpNorm (fun x ↦ θ x - thetaMean R θ) 6 (volume.restrict (annulusSet R t)) ^
            ((12 * conjExp p - 6 * r) / ((6 - r) * conjExp p)) := by
          ring

/-- Volume-scaling estimate for `termJ4` when $r \ge 2p'$. -/
theorem exists_termJ4_le_of_ge_two_conjExp {p r : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hr : 2 * conjExp p ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R s t : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {θ : EuclideanSpace ℝ (Fin 3) → ℝ},
        0 < R → 3 * R / 2 ≤ s → s < t → t ≤ 2 * R →
        Continuous u → Continuous θ →
        termJ4 R s t u θ ≤
          (C / (t - s)) * R ^ (3 - 3 / p - 6 / r) *
            lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
              (volume.restrict (annulusSet R (2 * R))) ^ 2 *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) := by
  have hV := unitBallVol3_pos
  refine ⟨(8 * unitBallVol3) ^ (1 - 1 / p - 2 / r),
    Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro R s t u θ hR hs hst ht hu hθ
  have hts : 0 < t - s := sub_pos.2 hst
  have hθ_sub : Continuous (fun x ↦ θ x - thetaMean R θ) := hθ.sub continuous_const
  have hbase := termJ4_le_holder_prod (p := p) (by linarith) hR hs hst hu hθ
  have hvol := l2p'_sq_le_of_ge_two_conjExp hp1 hp2 hr hR (by linarith) ht hθ_sub
  have hu_mono : lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R t)) ≤
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    lpNorm_mono_annulusSet hu (ENNReal.ofReal p) le_rfl ht
  have hpref_nonneg : 0 ≤ (1 / (t - s)) *
      lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) :=
    mul_nonneg (div_nonneg zero_le_one hts.le) MeasureTheory.lpNorm_nonneg
  calc
    termJ4 R s t u θ
        ≤ (1 / (t - s)) *
            lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) *
            ((8 * unitBallVol3) ^ (1 - 1 / p - 2 / r) * R ^ (3 - 3 / p - 6 / r) *
              lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
                (volume.restrict (annulusSet R (2 * R))) ^ 2) :=
          hbase.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_mono (div_nonneg zero_le_one hts.le))
            (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hvol hpref_nonneg))
    _ = ((8 * unitBallVol3) ^ (1 - 1 / p - 2 / r) / (t - s)) *
          R ^ (3 - 3 / p - 6 / r) *
          lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
            (volume.restrict (annulusSet R (2 * R))) ^ 2 *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) := by
          ring

end Papers.arxiv_2504_17285

end
end
