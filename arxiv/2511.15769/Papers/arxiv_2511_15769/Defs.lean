module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Models with Accelerated
   Failure Conditionals", arXiv:2511.15769 (v1), https://arxiv.org/abs/2511.15769v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Core Definitions for Models with Accelerated Failure Conditionals

This module defines the shared mathematical predicates, survival-density structures, planar joint
density and measure, hazard-ratio functionals, sample moment statistics, and independence-proposal
Metropolis–Hastings acceptance ratio for models with accelerated failure conditionals
(`arXiv:2511.15769v1`):

- `Papers.arxiv_2511_15769.HasAcceleratedFailureConditionals`: conditional survival specification
  $P(X > x) = \bar{F}_0(x)$ and $P(X > x, Y > y) = \bar{F}_0(x)\,\bar{F}_1(\beta(x) y)$ for
  positive lifetimes $X, Y > 0$, together with equivalence to the conditional-probability identity
  $P(Y > y \mid X > x) = \bar{F}_1(\beta(x) y)$ and marginal survival recovery
  $P(Y > y) = \bar{F}_1(\beta(0) y)$.
- `Papers.arxiv_2511_15769.IsSmoothLifetimePair`: differentiable survival-density pair
  $(\bar{F}, f)$ on $[0, \infty)$ with $\bar{F}(0) = 1$, $\lim_{x \to \infty} \bar{F}(x) = 0$, and
  $-\bar{F}' = f > 0$ on $(0, \infty)$.
- `Papers.arxiv_2511_15769.afcScaleScore`, `Papers.arxiv_2511_15769.afcJointDensity`, and
  `Papers.arxiv_2511_15769.afcJointMeasure`: scale-score function
  $S(t) = f_1(t) / [t f_1(t)]'$, planar mixed-partial density, and induced measure on
  $\mathbb{R} \times \mathbb{R}$.
- `Papers.arxiv_2511_15769.hazardRatio`, `Papers.arxiv_2511_15769.scaledHazard`,
  `Papers.arxiv_2511_15769.afcAccel`, sample moments, and
  `Papers.arxiv_2511_15769.mhAcceptRatio`.

## Main declarations

* `Papers.arxiv_2511_15769.HasAcceleratedFailureConditionals`
* `Papers.arxiv_2511_15769.IsSmoothLifetimePair`
* `Papers.arxiv_2511_15769.afcScaleScore`
* `Papers.arxiv_2511_15769.afcJointDensity`
* `Papers.arxiv_2511_15769.afcJointMeasure`
* `Papers.arxiv_2511_15769.hazardRatio`
* `Papers.arxiv_2511_15769.scaledHazard`
* `Papers.arxiv_2511_15769.afcAccel`
* `Papers.arxiv_2511_15769.sampleMeanFst`, `Papers.arxiv_2511_15769.sampleMeanSnd`,
  `Papers.arxiv_2511_15769.sampleCov`, `Papers.arxiv_2511_15769.sampleVarFst`,
  `Papers.arxiv_2511_15769.sampleVarSnd`
* `Papers.arxiv_2511_15769.mhAcceptRatio`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* `\label{eq: general marginal}`, `\label{eq: general joint}`
  (`main.tex:88-113`): `HasAcceleratedFailureConditionals`,
  `HasAcceleratedFailureConditionals.cond_gt_eq`,
  `hasAcceleratedFailureConditionals_of_cond_gt`,
  `HasAcceleratedFailureConditionals.marginal_snd_gt`,
  `hasDerivAt_marginalSurvival_snd`.
* Scale-score function and mixed-partial density (`main.tex:117-140`):
  `afcScaleScore`, `afcJointDensity`, `afcJointMeasure`.
* `\label{eq: beta(x) general}`, `\label{eq: tau bounds}`
  (`main.tex:153-213`): `afcAccel`, `hazardRatio`, `scaledHazard`.
* Independence-proposal Metropolis–Hastings acceptance ratio (`main.tex:702-721`):
  `mhAcceptRatio`.
* Sample moment definitions (`main.tex:1273-1280`): `sampleMeanFst`, `sampleMeanSnd`,
  `sampleCov`, `sampleVarFst`, `sampleVarSnd`.

## Formalization Notes

In `main.tex:1278`, the first-coordinate sample variance $S_1$ is printed as
$\frac{1}{n}\sum_{i=1}^n (x_{2i} - M_2)^2$ (duplicating $S_2$) rather than
$\frac{1}{n}\sum_{i=1}^n (x_{1i} - M_1)^2$; `sampleVarFst` records the first-coordinate sample
variance and `Papers/arxiv_2511_15769/Lomax.lean` proves both moment recovery for `sampleVarFst`
and a counterexample for the duplicated formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Accelerated failure conditionals specification -/

section Conditionals

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `HasAcceleratedFailureConditionals X Y P S₀ S₁ β` states that `(X, Y)` are almost surely
strictly positive real random variables under `P` with marginal survival `P(X > x) = S₀ x` for
`x > 0` and joint survival `P(X > x, Y > y) = S₀ x * S₁ (β x * y)` for `x, y > 0`. -/
def HasAcceleratedFailureConditionals (X Y : Ω → ℝ) (P : Measure Ω)
    (S₀ S₁ β : ℝ → ℝ) : Prop :=
  Measurable X ∧ Measurable Y ∧
    P {ω | X ω ≤ 0} = 0 ∧ P {ω | Y ω ≤ 0} = 0 ∧
    (∀ x > 0, P.real {ω | x < X ω} = S₀ x) ∧
    (∀ x > 0, ∀ y > 0, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ (β x * y))

theorem hasAcceleratedFailureConditionals_def (X Y : Ω → ℝ) (P : Measure Ω)
    (S₀ S₁ β : ℝ → ℝ) :
    HasAcceleratedFailureConditionals X Y P S₀ S₁ β =
      (Measurable X ∧ Measurable Y ∧
        P {ω | X ω ≤ 0} = 0 ∧ P {ω | Y ω ≤ 0} = 0 ∧
        (∀ x > 0, P.real {ω | x < X ω} = S₀ x) ∧
        (∀ x > 0, ∀ y > 0, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ (β x * y))) := by
  rfl

@[simp, grind =]
theorem hasAcceleratedFailureConditionals_iff {X Y : Ω → ℝ} {P : Measure Ω}
    {S₀ S₁ β : ℝ → ℝ} :
    HasAcceleratedFailureConditionals X Y P S₀ S₁ β ↔
      Measurable X ∧ Measurable Y ∧
        P {ω | X ω ≤ 0} = 0 ∧ P {ω | Y ω ≤ 0} = 0 ∧
        (∀ x > 0, P.real {ω | x < X ω} = S₀ x) ∧
        (∀ x > 0, ∀ y > 0, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ (β x * y)) := by
  rfl

/-- Equivalence between the joint survival identity `P(X > x, Y > y) = S₀ x * S₁ (β x * y)` and
the conditional survival specification `P(Y > y | X > x) = S₁ (β x * y)` whenever `0 < S₀ x`. -/
theorem HasAcceleratedFailureConditionals.cond_gt_eq
    {X Y : Ω → ℝ} {P : Measure Ω} {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hS₀ : 0 < S₀ x) :
    (P[{ω | y < Y ω} | {ω | x < X ω}]).toReal = S₁ (β x * y) := by
  rw [hasAcceleratedFailureConditionals_iff] at h
  have hmX : MeasurableSet {ω | x < X ω} := measurableSet_Ioi.preimage h.1
  rw [ProbabilityTheory.cond_apply hmX, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hinter : ({ω | x < X ω} ∩ {ω | y < Y ω}) = {ω | x < X ω ∧ y < Y ω} := rfl
  rw [hinter]
  change (P.real {ω | x < X ω})⁻¹ * P.real {ω | x < X ω ∧ y < Y ω} = S₁ (β x * y)
  rw [h.2.2.2.2.1 x hx, h.2.2.2.2.2 x hx y hy, inv_mul_cancel_left₀ hS₀.ne']

/-- Conversely, the conditional survival law `P(Y > y | X > x) = S₁ (β x * y)` together with
`P(X > x) = S₀ x > 0` yields the accelerated failure conditionals specification. -/
theorem hasAcceleratedFailureConditionals_of_cond_gt
    {X Y : Ω → ℝ} {P : Measure Ω} {S₀ S₁ β : ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hX0 : P {ω | X ω ≤ 0} = 0) (hY0 : P {ω | Y ω ≤ 0} = 0)
    (hmarg : ∀ x > 0, P.real {ω | x < X ω} = S₀ x)
    (hS₀_pos : ∀ x > 0, 0 < S₀ x)
    (hcond : ∀ x > 0, ∀ y > 0, (P[{ω | y < Y ω} | {ω | x < X ω}]).toReal = S₁ (β x * y)) :
    HasAcceleratedFailureConditionals X Y P S₀ S₁ β := by
  rw [hasAcceleratedFailureConditionals_iff]
  refine ⟨hX, hY, hX0, hY0, hmarg, fun x hx y hy ↦ ?_⟩
  have hmX : MeasurableSet {ω | x < X ω} := measurableSet_Ioi.preimage hX
  have hc := hcond x hx y hy
  rw [ProbabilityTheory.cond_apply hmX, ENNReal.toReal_mul, ENNReal.toReal_inv] at hc
  have hinter : ({ω | x < X ω} ∩ {ω | y < Y ω}) = {ω | x < X ω ∧ y < Y ω} := rfl
  rw [hinter] at hc
  change (P.real {ω | x < X ω})⁻¹ * P.real {ω | x < X ω ∧ y < Y ω} = S₁ (β x * y) at hc
  rw [hmarg x hx] at hc
  have hne : S₀ x ≠ 0 := (hS₀_pos x hx).ne'
  calc P.real {ω | x < X ω ∧ y < Y ω}
      = S₀ x * ((S₀ x)⁻¹ * P.real {ω | x < X ω ∧ y < Y ω}) := by field_simp [hne]
    _ = S₀ x * S₁ (β x * y) := by rw [hc]

/-- Right-hand limit `x → 0⁺` of the joint survival recovers the marginal survival of `Y`:
`P(Y > y) = S₁ (β 0 * y)` for every `y > 0`. -/
theorem HasAcceleratedFailureConditionals.marginal_snd_gt
    {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {S₀ S₁ β : ℝ → ℝ}
    (h : HasAcceleratedFailureConditionals X Y P S₀ S₁ β)
    (hS₀_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (hβ_zero : Tendsto β (𝓝[>] 0) (𝓝 (β 0)))
    {y : ℝ} (hy : 0 < y) (hS₁_cont : ContinuousAt S₁ (β 0 * y)) :
    P.real {ω | y < Y ω} = S₁ (β 0 * y) := by
  rw [hasAcceleratedFailureConditionals_iff] at h
  let xseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hx_pos : ∀ n, 0 < xseq n := fun n ↦ by dsimp [xseq]; positivity
  have hx_anti : Antitone xseq := fun m n hmn ↦ by
    dsimp [xseq]
    gcongr
  have hx_tendsto : Tendsto xseq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hx_pos⟩
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp htop
  let A : ℕ → Set Ω := fun n ↦ {ω | xseq n < X ω ∧ y < Y ω}
  have hA_mono : Monotone A := fun m n hmn ω hω ↦ ⟨(hx_anti hmn).trans_lt hω.1, hω.2⟩
  have hUnion : (⋃ n, A n) = {ω | 0 < X ω ∧ y < Y ω} := by
    ext ω
    simp only [mem_iUnion, A, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn1, hn2⟩
      exact ⟨(hx_pos n).trans hn1, hn2⟩
    · rintro ⟨hXpos, hY⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hXpos
      exact ⟨n, by simpa [xseq, one_div] using hn, hY⟩
  have hprob_tendsto : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 (P.real (⋃ n, A n))) := by
    simp only [Measure.real]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop hA_mono)
  have hY_ae : P {ω | 0 < X ω ∧ y < Y ω} = P {ω | y < Y ω} := by
    refine measure_congr ?_
    have hXpos_ae : ∀ᵐ ω ∂P, 0 < X ω := by
      rw [ae_iff]
      simpa [not_lt] using h.2.2.1
    filter_upwards [hXpos_ae] with ω hω
    simp [hω]
  have hprob_eq : P.real (⋃ n, A n) = P.real {ω | y < Y ω} := by
    simp [hUnion, Measure.real, hY_ae]
  have hrhs_tendsto :
      Tendsto (fun n ↦ S₀ (xseq n) * S₁ (β (xseq n) * y)) atTop (𝓝 (1 * S₁ (β 0 * y))) := by
    refine (hS₀_zero.comp hx_tendsto).mul ?_
    exact hS₁_cont.tendsto.comp ((hβ_zero.comp hx_tendsto).mul_const y)
  rw [one_mul] at hrhs_tendsto
  have hfun_eq : (fun n ↦ P.real (A n)) = fun n ↦ S₀ (xseq n) * S₁ (β (xseq n) * y) := by
    ext n
    exact h.2.2.2.2.2 (xseq n) (hx_pos n) y hy
  rw [hfun_eq, hprob_eq] at hprob_tendsto
  exact tendsto_nhds_unique hprob_tendsto hrhs_tendsto

end Conditionals

/-- Marginal density scaling identity for `Y`: if `-S₁' = f₁`, then `y ↦ S₁ (β₀ * y)` has
derivative `-(β₀ * f₁ (β₀ * y))`, so the marginal density of `Y` is `β₀ * f₁ (β₀ * y)`. -/
theorem hasDerivAt_marginalSurvival_snd {S₁ f₁ : ℝ → ℝ} {β₀ y : ℝ}
    (hS₁ : HasDerivAt S₁ (-f₁ (β₀ * y)) (β₀ * y)) :
    HasDerivAt (fun u : ℝ ↦ S₁ (β₀ * u)) (-(β₀ * f₁ (β₀ * y))) y := by
  have hlin : HasDerivAt (fun u : ℝ ↦ β₀ * u) β₀ y := by
    simpa using (hasDerivAt_id y).const_mul β₀
  have hcomp : HasDerivAt (S₁ ∘ fun u : ℝ ↦ β₀ * u) (-f₁ (β₀ * y) * β₀) y :=
    HasDerivAt.comp y hS₁ hlin
  exact hcomp.congr_deriv (by ring)

/-! ### Smooth lifetime survival-density pairs -/

/-- `IsSmoothLifetimePair S f` states that `S` is a survival function on `[0, ∞)` with `S 0 = 1`,
right-continuous at `0`, vanishing at `+∞`, and having strictly positive measurable density
`f = -S'` on `(0, ∞)`. -/
def IsSmoothLifetimePair (S f : ℝ → ℝ) : Prop :=
  S 0 = 1 ∧ ContinuousWithinAt S (Ici 0) 0 ∧ Tendsto S atTop (𝓝 0) ∧
    (∀ x > 0, HasDerivAt S (-f x) x) ∧ (∀ x > 0, 0 < f x) ∧ Measurable f

theorem isSmoothLifetimePair_def (S f : ℝ → ℝ) :
    IsSmoothLifetimePair S f =
      (S 0 = 1 ∧ ContinuousWithinAt S (Ici 0) 0 ∧ Tendsto S atTop (𝓝 0) ∧
        (∀ x > 0, HasDerivAt S (-f x) x) ∧ (∀ x > 0, 0 < f x) ∧ Measurable f) := by
  rfl

@[simp, grind =]
theorem isSmoothLifetimePair_iff {S f : ℝ → ℝ} :
    IsSmoothLifetimePair S f ↔
      S 0 = 1 ∧ ContinuousWithinAt S (Ici 0) 0 ∧ Tendsto S atTop (𝓝 0) ∧
        (∀ x > 0, HasDerivAt S (-f x) x) ∧ (∀ x > 0, 0 < f x) ∧ Measurable f := by
  rfl

/-- A smooth lifetime survival function is continuous on `[0, ∞)`. -/
theorem IsSmoothLifetimePair.continuousOn_Ici {S f : ℝ → ℝ} (h : IsSmoothLifetimePair S f) :
    ContinuousOn S (Ici 0) := by
  rw [isSmoothLifetimePair_iff] at h
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · exact h.2.1
  · exact (h.2.2.2.1 x hx_pos).continuousAt.continuousWithinAt

/-- A smooth lifetime survival function is strictly decreasing on `[0, ∞)`. -/
theorem IsSmoothLifetimePair.strictAntiOn_Ici {S f : ℝ → ℝ} (h : IsSmoothLifetimePair S f) :
    StrictAntiOn S (Ici 0) := by
  have hc := h.continuousOn_Ici
  rw [isSmoothLifetimePair_iff] at h
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hc ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(h.2.2.2.1 x hx).deriv]
  exact neg_lt_zero.mpr (h.2.2.2.2.1 x hx)

/-- Tail integrability of `f` on `(x, ∞)` for any `x ≥ 0` in a smooth lifetime pair. -/
theorem IsSmoothLifetimePair.integrableOn_Ioi {S f : ℝ → ℝ} (h : IsSmoothLifetimePair S f)
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn f (Ioi x) := by
  have hcont : ContinuousWithinAt S (Ici x) x :=
    (h.continuousOn_Ici x hx).mono (Ici_subset_Ici.mpr hx)
  rw [isSmoothLifetimePair_iff] at h
  have hderiv : ∀ u ∈ Ioi x, HasDerivAt S (-f u) u := fun u hu ↦
    h.2.2.2.1 u (hx.trans_lt hu)
  have hneg : ∀ u ∈ Ioi x, -f u ≤ 0 := fun u hu ↦
    neg_nonpos.mpr (h.2.2.2.2.1 u (hx.trans_lt hu)).le
  exact integrable_neg_iff.mp (integrableOn_Ioi_deriv_of_nonpos hcont hderiv hneg h.2.2.1)

/-- Tail integral recovery `∫ u in (x, ∞), f u = S x` for any `x ≥ 0`. -/
theorem IsSmoothLifetimePair.integral_Ioi_eq {S f : ℝ → ℝ} (h : IsSmoothLifetimePair S f)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in Ioi x, f u = S x := by
  have hcont : ContinuousWithinAt S (Ici x) x :=
    (h.continuousOn_Ici x hx).mono (Ici_subset_Ici.mpr hx)
  rw [isSmoothLifetimePair_iff] at h
  have hderiv : ∀ u ∈ Ioi x, HasDerivAt S (-f u) u := fun u hu ↦
    h.2.2.2.1 u (hx.trans_lt hu)
  have hneg : ∀ u ∈ Ioi x, -f u ≤ 0 := fun u hu ↦
    neg_nonpos.mpr (h.2.2.2.2.1 u (hx.trans_lt hu)).le
  have hint := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hneg h.2.2.1
  have hsub : (∫ u in Ioi x, f u) = -∫ u in Ioi x, -f u := by
    rw [← integral_neg]
    simp
  rw [hsub, hint, zero_sub, neg_neg]

/-- Strict positivity `0 < S x` for all `x ≥ 0` in a smooth lifetime pair. -/
theorem IsSmoothLifetimePair.pos_of_nonneg {S f : ℝ → ℝ} (h : IsSmoothLifetimePair S f)
    {x : ℝ} (hx : 0 ≤ x) : 0 < S x := by
  have hs := h.strictAntiOn_Ici
  rw [isSmoothLifetimePair_iff] at h
  by_contra hle
  push Not at hle
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  have hlt : S (x + 1) < S x := hs hx hx1 (by linarith)
  have hneg : S (x + 1) < 0 := hlt.trans_le hle
  have hanti : ∀ y : ℝ, x + 1 ≤ y → S y ≤ S (x + 1) := fun y hy ↦
    hs.antitoneOn hx1 (hx1.trans hy) hy
  have hlim : 0 ≤ S (x + 1) :=
    le_of_tendsto h.2.2.1 (eventually_atTop.mpr ⟨x + 1, hanti⟩)
  linarith

/-- Upper bound `S x ≤ 1` for all `x ≥ 0` in a smooth lifetime pair. -/
theorem IsSmoothLifetimePair.le_one_of_nonneg {S f : ℝ → ℝ} (h : IsSmoothLifetimePair S f)
    {x : ℝ} (hx : 0 ≤ x) : S x ≤ 1 := by
  have hs := h.strictAntiOn_Ici
  rw [isSmoothLifetimePair_iff] at h
  rw [← h.1]
  exact hs.antitoneOn (le_refl 0) hx hx

/-! ### Scale-score function, mixed-partial density, and bivariate AFC measure -/

/-- The scale-score function `S(t) = f₁(t) / [t f₁(t)]'` appearing in the mixed-partial
nonnegativity bounds for accelerated failure conditionals (`main.tex:140`). -/
def afcScaleScore (f₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  f₁ t / deriv (fun u : ℝ ↦ u * f₁ u) t

theorem afcScaleScore_def (f₁ : ℝ → ℝ) (t : ℝ) :
    afcScaleScore f₁ t = f₁ t / deriv (fun u : ℝ ↦ u * f₁ u) t := by
  rfl

@[simp, grind =]
theorem afcScaleScore_apply (f₁ : ℝ → ℝ) (t : ℝ) :
    afcScaleScore f₁ t = f₁ t / deriv (fun u : ℝ ↦ u * f₁ u) t := by
  rfl

/-- The planar bivariate density of an accelerated failure conditionals specification on `(0, ∞)²`,
vanishing outside the open positive quadrant (`main.tex:129-131`):
`f₀(x) f₁(β(x) y) β(x) - β'(x) S₀(x) [t f₁(t)]'|_{t = β(x) y}`. -/
def afcJointDensity (S₀ f₀ f₁ β β' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    f₀ x * f₁ (β x * y) * β x - β' x * S₀ x * deriv (fun u : ℝ ↦ u * f₁ u) (β x * y)
  else 0

theorem afcJointDensity_def (S₀ f₀ f₁ β β' : ℝ → ℝ) (x y : ℝ) :
    afcJointDensity S₀ f₀ f₁ β β' x y =
      if 0 < x ∧ 0 < y then
        f₀ x * f₁ (β x * y) * β x - β' x * S₀ x * deriv (fun u : ℝ ↦ u * f₁ u) (β x * y)
      else 0 := by
  rfl

@[simp, grind =]
theorem afcJointDensity_of_pos (S₀ f₀ f₁ β β' : ℝ → ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    afcJointDensity S₀ f₀ f₁ β β' x y =
      f₀ x * f₁ (β x * y) * β x - β' x * S₀ x * deriv (fun u : ℝ ↦ u * f₁ u) (β x * y) := by
  simp [afcJointDensity, hx, hy]

@[simp, grind =]
theorem afcJointDensity_of_nonpos_left (S₀ f₀ f₁ β β' : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    afcJointDensity S₀ f₀ f₁ β β' x y = 0 := by
  have : ¬ 0 < x := not_lt.mpr hx
  simp [afcJointDensity, this]

@[simp, grind =]
theorem afcJointDensity_of_nonpos_right (S₀ f₀ f₁ β β' : ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    afcJointDensity S₀ f₀ f₁ β β' x y = 0 := by
  have : ¬ 0 < y := not_lt.mpr hy
  simp [afcJointDensity, this]

/-- Planar Borel measurability of `Function.uncurry (afcJointDensity S₀ f₀ f₁ β β')`. -/
theorem measurable_uncurry_afcJointDensity {S₀ f₀ f₁ β β' : ℝ → ℝ}
    (hS₀ : Measurable S₀) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hβ : Measurable β) (hβ'_meas : Measurable β') :
    Measurable (Function.uncurry (afcJointDensity S₀ f₀ f₁ β β')) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)
  have harg : Measurable (fun p : ℝ × ℝ ↦ β p.1 * p.2) :=
    (hβ.comp measurable_fst).mul measurable_snd
  have hinner : Measurable (fun p : ℝ × ℝ ↦
      f₀ p.1 * f₁ (β p.1 * p.2) * β p.1 -
        β' p.1 * S₀ p.1 * deriv (fun u : ℝ ↦ u * f₁ u) (β p.1 * p.2)) := by
    refine (((hf₀.comp measurable_fst).mul (hf₁.comp harg)).mul (hβ.comp measurable_fst)).sub ?_
    exact ((hβ'_meas.comp measurable_fst).mul (hS₀.comp measurable_fst)).mul
      ((measurable_deriv (fun u : ℝ ↦ u * f₁ u)).comp harg)
  exact Measurable.ite hset hinner measurable_const

/-- The canonical bivariate measure on `ℝ × ℝ` induced by `afcJointDensity` with respect to planar
Lebesgue measure. -/
def afcJointMeasure (S₀ f₀ f₁ β β' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (afcJointDensity S₀ f₀ f₁ β β' p.1 p.2))

theorem afcJointMeasure_def (S₀ f₀ f₁ β β' : ℝ → ℝ) :
    afcJointMeasure S₀ f₀ f₁ β β' =
      volume.withDensity
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (afcJointDensity S₀ f₀ f₁ β β' p.1 p.2)) := by
  rfl

/-! ### Hazard ratio, scaled hazard, acceleration function, and statistical estimators -/

/-- The hazard-ratio function `r(x, τ) = τ * h₀(τ * x) / h₀(x)` with the continuous-extension
convention `r(x, 0) = 0` (`main.tex:205, 211, 260`). -/
def hazardRatio (h₀ : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  if τ = 0 then 0 else τ * h₀ (τ * x) / h₀ x

theorem hazardRatio_def (h₀ : ℝ → ℝ) (x τ : ℝ) :
    hazardRatio h₀ x τ = if τ = 0 then 0 else τ * h₀ (τ * x) / h₀ x := by
  rfl

@[simp, grind =]
theorem hazardRatio_zero (h₀ : ℝ → ℝ) (x : ℝ) : hazardRatio h₀ x 0 = 0 := by
  simp [hazardRatio]

@[simp, grind =]
theorem hazardRatio_of_ne_zero (h₀ : ℝ → ℝ) (x : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    hazardRatio h₀ x τ = τ * h₀ (τ * x) / h₀ x := by
  simp [hazardRatio, hτ]

/-- The scaled hazard function `ϕ(x) = x * h₀(x)` (`main.tex:212`). -/
def scaledHazard (h₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * h₀ x

theorem scaledHazard_def (h₀ : ℝ → ℝ) (x : ℝ) : scaledHazard h₀ x = x * h₀ x := by
  rfl

@[simp, grind =]
theorem scaledHazard_apply (h₀ : ℝ → ℝ) (x : ℝ) : scaledHazard h₀ x = x * h₀ x := by
  rfl

/-- The extreme-bound acceleration function `β(x) = γ / [S₀(τ * x)] ^ cStar` on `[0, ∞)`, set to
`γ` for `x < 0` (`main.tex:156, 186`). -/
def afcAccel (γ cStar : ℝ) (S₀ : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  if 0 ≤ x then γ / (S₀ (τ * x)) ^ cStar else γ

theorem afcAccel_def (γ cStar : ℝ) (S₀ : ℝ → ℝ) (τ x : ℝ) :
    afcAccel γ cStar S₀ τ x = if 0 ≤ x then γ / (S₀ (τ * x)) ^ cStar else γ := by
  rfl

@[simp, grind =]
theorem afcAccel_of_nonneg (γ cStar : ℝ) (S₀ : ℝ → ℝ) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    afcAccel γ cStar S₀ τ x = γ / (S₀ (τ * x)) ^ cStar := by
  simp [afcAccel, hx]

@[simp, grind =]
theorem afcAccel_of_neg (γ cStar : ℝ) (S₀ : ℝ → ℝ) (τ : ℝ) {x : ℝ} (hx : x < 0) :
    afcAccel γ cStar S₀ τ x = γ := by
  simp [afcAccel, not_le.mpr hx]

/-- Sample mean `M₁ = n⁻¹ ∑ i, x₁ᵢ` of the first coordinate (`main.tex:1275`). -/
def sampleMeanFst {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (obs i).1

theorem sampleMeanFst_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    sampleMeanFst obs = (n : ℝ)⁻¹ * ∑ i, (obs i).1 := by
  rfl

/-- Sample mean `M₂ = n⁻¹ ∑ i, x₂ᵢ` of the second coordinate (`main.tex:1276`). -/
def sampleMeanSnd {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (obs i).2

theorem sampleMeanSnd_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    sampleMeanSnd obs = (n : ℝ)⁻¹ * ∑ i, (obs i).2 := by
  rfl

/-- Sample covariance `S₁₂ = n⁻¹ ∑ i, (x₁ᵢ - M₁)(x₂ᵢ - M₂)` (`main.tex:1277`). -/
def sampleCov {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ((obs i).1 - sampleMeanFst obs) * ((obs i).2 - sampleMeanSnd obs)

theorem sampleCov_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    sampleCov obs =
      (n : ℝ)⁻¹ * ∑ i, ((obs i).1 - sampleMeanFst obs) * ((obs i).2 - sampleMeanSnd obs) := by
  rfl

/-- Intended first-coordinate sample variance `S₁ = n⁻¹ ∑ i, (x₁ᵢ - M₁)²` (`main.tex:1278`). -/
def sampleVarFst {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ((obs i).1 - sampleMeanFst obs) ^ 2

theorem sampleVarFst_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    sampleVarFst obs = (n : ℝ)⁻¹ * ∑ i, ((obs i).1 - sampleMeanFst obs) ^ 2 := by
  rfl

/-- Second-coordinate sample variance `S₂ = n⁻¹ ∑ i, (x₂ᵢ - M₂)²` (`main.tex:1279`). -/
def sampleVarSnd {n : ℕ} (obs : Fin n → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ((obs i).2 - sampleMeanSnd obs) ^ 2

theorem sampleVarSnd_def {n : ℕ} (obs : Fin n → ℝ × ℝ) :
    sampleVarSnd obs = (n : ℝ)⁻¹ * ∑ i, ((obs i).2 - sampleMeanSnd obs) ^ 2 := by
  rfl

/-- The independence-proposal Metropolis–Hastings acceptance ratio
`α_a = min((f_{X,Y}(x*, y*) q(x, y | x*, y*)) / (f_{X,Y}(x, y) q(x*, y* | x, y)), 1)` with
`q(u, v | ·) = f_X(u) f_Y(v)` (`main.tex:703-707`). -/
def mhAcceptRatio (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (x y xStar yStar : ℝ) : ℝ :=
  min ((fXY xStar yStar * (fX x * fY y)) / (fXY x y * (fX xStar * fY yStar))) 1

theorem mhAcceptRatio_def (fXY : ℝ → ℝ → ℝ) (fX fY : ℝ → ℝ) (x y xStar yStar : ℝ) :
    mhAcceptRatio fXY fX fY x y xStar yStar =
      min ((fXY xStar yStar * (fX x * fY y)) / (fXY x y * (fX xStar * fY yStar))) 1 := by
  rfl

end Papers.arxiv_2511_15769
