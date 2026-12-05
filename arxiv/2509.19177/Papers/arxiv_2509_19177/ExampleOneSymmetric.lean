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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.LiminfLimsup

/-!
# Example 4.1: One-Dimensional Symmetric State-Dependent Jump Kernels

This module formalizes Example 4.1 from Section 4 of Yana Mokanu, *On ergodic property of some
Lévy-type processes in $\mathbb{R}^d$* (`arXiv:2509.19177v1`), together with standing symbol
verification `(A1')` and `(A1'')`:

- **Symmetric state-dependent jump kernel**: `symmGrowthJumpKernel`, supported at
  $\pm \frac{1}{2} e_0$ on $\mathbb{R}^1$ with state-dependent intensity
  $\frac{1}{2}(1 + \|x\|^2)^{\beta / 2}$.
- **Lévy-measure, domain, and local boundedness**: `isLevyMeasure_symmGrowthJumpKernel`,
  `mem_levyTypeDomain_symmGrowthJumpKernel`, `bddAbove_levyTypeOp_symmGrowthJumpKernel`.
- **Asymptotic growth constants and small-ball lower bound**:
  `phiDrift_symmGrowthJumpKernel_eq_zero`, `driftGen_symmGrowthJumpKernel_of_one_lt`,
  `phiBallPos_symmGrowthJumpKernel_of_one_lt`, `phiBallNeg_symmGrowthJumpKernel_of_one_lt`,
  `phiBig_symmGrowthJumpKernel_of_one_lt`, `phiLarge_symmGrowthJumpKernel_of_one_lt`,
  `hasBallNegLowerBound_symmGrowthJumpKernel`, `cBall_symmGrowthJumpKernel`,
  `cTail_symmGrowthJumpKernel`, `cTildeDriftNeg_symmGrowthJumpKernel`.
- **Foster–Lyapunov generator inequalities**: `exists_isGeneratorLyapunov_symmGrowthJumpKernel`,
  `exists_isGeneratorLyapunov_symmGrowthJumpKernel_canonical`,
  `exists_isGeneratorLyapunov_symmGrowthJumpKernel_example` with concave rate
  $u \mapsto K u^{(p - 2 + \beta)/p}$ for $2 - p < \beta \le 2$.
- **Standing symbol conditions `(A1')` and `(A1'')`**:
  `hasBoundedContSymbol_symmGrowthJumpKernel` for all $\beta \in \mathbb{R}$ and
  `hasVanishingLargeScaleSymbol_symmGrowthJumpKernel` for $\beta < 2$.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Section 4, Example 4.1.

## Formalization notes

- In Example 4.1, a spatially constant finite symmetric jump measure yields decaying small-ball
  growth $\phi^{\mathrm{ball}}_-(x) = c \|x\|^{p - 2}$ and $LV(x) \to 0$; `symmGrowthJumpKernel`
  supplies the state-dependent jump intensity $\frac{1}{2}(1 + \|x\|^2)^{\beta/2}$ with
  $2 - p < \beta \le 2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### Common Filter and Weight Helpers -/

section Helpers

private lemma cobounded_neBot_dim {d : ℕ} (hd : 0 < d) :
    (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := by
  rw [Filter.hasBasis_cobounded_norm.neBot_iff]
  intro R _
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨(max R 0) • e, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (le_max_right R 0), he, mul_one]
  exact le_max_left R 0

private lemma eventually_norm_gt_cobounded {d : ℕ} (R : ℝ) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)), R < ‖x‖ :=
  tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)

private lemma limsup_ofReal_div_eq_zero_of_eventually_zero {d : ℕ} (hd : 0 < d)
    (num den : EuclideanSpace ℝ (Fin d) → ℝ)
    (h0 : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), num x = 0) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x))
      (cobounded (EuclideanSpace ℝ (Fin d))) = 0 := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  have hev : (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x)) =ᶠ[
      cobounded (EuclideanSpace ℝ (Fin d))] fun _ ↦ (0 : ℝ≥0∞) :=
    h0.mono fun x hx ↦ by simp [hx]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

private lemma limsup_ofReal_div_eq_of_tendsto {d : ℕ} (hd : 0 < d)
    (num den : EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ}
    (hnum : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 ≤ num x)
    (hden : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < den x)
    (htend : Tendsto (fun x ↦ num x / den x) (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 c)) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x))
      (cobounded (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal c := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  have hcongr : (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x)) =ᶠ[
      cobounded (EuclideanSpace ℝ (Fin d))] fun x ↦ ENNReal.ofReal (num x / den x) := by
    filter_upwards [hnum, hden] with x _ hdx
    exact (ENNReal.ofReal_div_of_pos hdx).symm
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

private lemma norm_rpow_le_one_add_norm_sq_rpow {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ β ≤ (1 + ‖x‖ ^ 2) ^ (β / 2) := by
  have hsq : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hrpow := Real.rpow_le_rpow (sq_nonneg ‖x‖) hsq (div_nonneg hβ zero_le_two)
  have heq : (‖x‖ ^ 2) ^ (β / 2) = ‖x‖ ^ β := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat]
    ring_nf
  exact heq ▸ hrpow

end Helpers

/-! ### One-Dimensional Symmetric State-Dependent Jump Kernel -/

section ExampleOne

/-- Symmetric state-dependent jump kernel on $\mathbb{R}^1$ supported at $\pm \frac{1}{2} e_0$
with intensity $\frac{1}{2}(1 + \|x\|^2)^{\beta / 2}$. -/
def symmGrowthJumpKernel (β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal ((1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (β / 2)) •
    (Measure.dirac ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
      Measure.dirac (-((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))))

/-- Definitional unfolding of `symmGrowthJumpKernel`. -/
theorem symmGrowthJumpKernel_def (β : ℝ) :
    symmGrowthJumpKernel β = fun x : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (β / 2)) •
        (Measure.dirac ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
          Measure.dirac (-((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))) := rfl

/-- Pointwise evaluation of `symmGrowthJumpKernel`. -/
@[simp, grind =]
theorem symmGrowthJumpKernel_apply (β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    symmGrowthJumpKernel β x =
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (β / 2)) •
        (Measure.dirac ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
          Measure.dirac (-((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))) := rfl

private abbrev symmJumpVec : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_symmJumpVec : ‖symmJumpVec‖ = 1 / 2 := by
  simp [norm_smul]

private lemma symmJumpVec_ne_zero : symmJumpVec ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_symmJumpVec]
  norm_num

private abbrev symmGrowthWt (β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (β / 2)

private lemma symmGrowthWt_pos (β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 < symmGrowthWt β x := by
  positivity

private lemma setIntegral_symmGrowthJumpKernel_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (β : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : MeasurableSet s)
    (h1 : symmJumpVec ∈ s) (h2 : -symmJumpVec ∈ s)
    (g : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ u in s, g u ∂(symmGrowthJumpKernel β x) =
      symmGrowthWt β x • (g symmJumpVec + g (-symmJumpVec)) := by
  rw [symmGrowthJumpKernel_apply, ← integral_indicator hs, integral_smul_measure,
    ENNReal.toReal_ofReal (symmGrowthWt_pos β x).le,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, Set.indicator_of_mem h1, Set.indicator_of_mem h2]

private lemma setIntegral_symmGrowthJumpKernel_of_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (β : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : MeasurableSet s)
    (h1 : symmJumpVec ∉ s) (h2 : -symmJumpVec ∉ s)
    (g : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ u in s, g u ∂(symmGrowthJumpKernel β x) = 0 := by
  rw [symmGrowthJumpKernel_apply, ← integral_indicator hs, integral_smul_measure,
    ENNReal.toReal_ofReal (symmGrowthWt_pos β x).le,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
    add_zero, smul_zero]

/-- For every $\beta \in \mathbb{R}$ and $x \in \mathbb{R}^1$, `symmGrowthJumpKernel β x` is a
Lévy measure. -/
theorem isLevyMeasure_symmGrowthJumpKernel (β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    IsLevyMeasure (symmGrowthJumpKernel β x) := by
  refine ⟨?_, ?_⟩
  · have h01 : symmJumpVec ∉ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦
      symmJumpVec_ne_zero (Set.mem_singleton_iff.mp h)
    have h02 : -symmJumpVec ∉ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦
      neg_ne_zero.mpr symmJumpVec_ne_zero (Set.mem_singleton_iff.mp h)
    rw [symmGrowthJumpKernel_apply, smul_apply, add_apply,
      Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Set.indicator_of_notMem h01, Set.indicator_of_notMem h02, add_zero, smul_zero]
  · rw [symmGrowthJumpKernel_apply, lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac, lintegral_dirac]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-- Every radial power Lyapunov function $V(x) = 1 + \varphi(x)^p$ ($0 < p$) belongs to
`levyTypeDomain (symmGrowthJumpKernel β)` for all $\beta \in \mathbb{R}$. -/
theorem mem_levyTypeDomain_symmGrowthJumpKernel {p β : ℝ} (hp0 : 0 < p)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : IsRadialCutoff p φ) :
    radialPowerLyapunov p φ ∈ levyTypeDomain (symmGrowthJumpKernel β) := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff hp0
    (isLevyMeasure_symmGrowthJumpKernel β) hφ]
  intro x
  rw [symmGrowthJumpKernel_apply]
  exact ((integrable_dirac eNorm_lt_top).add_measure
    (integrable_dirac eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top |>.integrableOn

/-- On every closed ball $\overline{B}(0, R)$, the driftless Lévy-type operator associated with
`symmGrowthJumpKernel β` applied to $V(x) = 1 + \varphi(x)^p$ is bounded above. -/
theorem bddAbove_levyTypeOp_symmGrowthJumpKernel {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : IsRadialCutoff p φ) (R : ℝ) :
    BddAbove
      ((levyTypeOp 0 (symmGrowthJumpKernel β) (radialPowerLyapunov p φ)) ''
        Metric.closedBall 0 R) := by
  refine bddAbove_levyTypeOp_closedBall 0 (symmGrowthJumpKernel β) hp0 hp1 hφ
    (isLevyMeasure_symmGrowthJumpKernel β) (mem_levyTypeDomain_symmGrowthJumpKernel hp0 hφ)
    (fun _ ↦ ⟨0, by rintro _ ⟨x, _, rfl⟩; simp⟩)
    (fun R₁ ↦ ⟨(1 / 4 : ℝ) * max 1 ((1 + (max R₁ 0) ^ 2) ^ (β / 2)), by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have h1 : symmJumpVec ∈ openBall0 (1 : ℝ) := by
        rw [mem_openBall0_iff, norm_symmJumpVec]
        norm_num
      have h2 : -symmJumpVec ∈ openBall0 (1 : ℝ) := by
        rw [mem_openBall0_iff, norm_neg, norm_symmJumpVec]
        norm_num
      rw [setIntegral_symmGrowthJumpKernel_of_mem β x (measurableSet_openBall0 1) h1 h2,
        norm_neg, smul_eq_mul, norm_symmJumpVec]
      have hwt : symmGrowthWt β x ≤ (1 / 2 : ℝ) * max 1 ((1 + (max R₁ 0) ^ 2) ^ (β / 2)) :=
        mul_le_mul_of_nonneg_left (one_add_norm_sq_rpow_le_on_closedBall β R₁ hx) (by norm_num)
      linarith⟩)
    (fun _ ↦ ⟨0, by
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      have h1 : symmJumpVec ∉ complBall0 (1 : ℝ) := by
        rw [mem_complBall0_iff, norm_symmJumpVec]
        norm_num
      have h2 : -symmJumpVec ∉ complBall0 (1 : ℝ) := by
        rw [mem_complBall0_iff, norm_neg, norm_symmJumpVec]
        norm_num
      rw [setIntegral_symmGrowthJumpKernel_of_notMem β x (measurableSet_complBall0 1) h1 h2]⟩)
    R

/-- Vanishing of $\phi^{\mathrm{drift}}$ for `symmGrowthJumpKernel β`. -/
theorem phiDrift_symmGrowthJumpKernel_eq_zero (β p : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    phiDrift 0 (symmGrowthJumpKernel β) p x = 0 := by
  have h1 : symmJumpVec ∉ annulus0 (1 : ℝ) ‖x‖ := by
    rw [mem_annulus0_iff]
    rintro ⟨hge, _⟩
    rw [norm_symmJumpVec] at hge
    linarith
  have h2 : -symmJumpVec ∉ annulus0 (1 : ℝ) ‖x‖ := by
    rw [mem_annulus0_iff, norm_neg]
    rintro ⟨hge, _⟩
    rw [norm_symmJumpVec] at hge
    linarith
  rw [phiDrift_apply, Pi.zero_apply, norm_zero,
    setIntegral_symmGrowthJumpKernel_of_notMem β x (measurableSet_annulus0 1 ‖x‖) h1 h2,
    max_self, mul_zero]

/-- Vanishing of $\mathcal{L}^{\mathrm{drift}} V(x)$ for `symmGrowthJumpKernel β` outside the
unit ball. -/
theorem driftGen_symmGrowthJumpKernel_of_one_lt (β p : ℝ)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    driftGen 0 (symmGrowthJumpKernel β) (radialPowerLyapunov p φ) x = 0 := by
  have h1 : symmJumpVec ∉ annulus0 (1 : ℝ) ‖x‖ := by
    rw [mem_annulus0_iff]
    rintro ⟨hge, _⟩
    rw [norm_symmJumpVec] at hge
    linarith
  have h2 : -symmJumpVec ∉ annulus0 (1 : ℝ) ‖x‖ := by
    rw [mem_annulus0_iff, norm_neg]
    rintro ⟨hge, _⟩
    rw [norm_symmJumpVec] at hge
    linarith
  rw [driftGen_radialPowerLyapunov_eq 0 p hφ (isLevyMeasure_symmGrowthJumpKernel β x) hx,
    Pi.zero_apply, norm_zero, zero_mul, zero_add,
    setIntegral_symmGrowthJumpKernel_of_notMem β x (measurableSet_annulus0 1 ‖x‖) h1 h2,
    mul_zero]

/-- Exact formula for $\phi^{\mathrm{ball}}_+$ of `symmGrowthJumpKernel β` outside the unit
ball. -/
theorem phiBallPos_symmGrowthJumpKernel_of_one_lt (β p : ℝ) {lam : ℝ} (hlam0 : 0 < lam)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiBallPos (symmGrowthJumpKernel β) p lam x =
      (1 / 4 : ℝ) * ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ 2) ^ (β / 2) := by
  have hr : 1 < ‖x‖ ^ lam := Real.one_lt_rpow hx hlam0
  have h1 : symmJumpVec ∈ openBall0 (‖x‖ ^ lam) := by
    rw [mem_openBall0_iff, norm_symmJumpVec]
    linarith
  have h2 : -symmJumpVec ∈ openBall0 (‖x‖ ^ lam) := by
    rw [mem_openBall0_iff, norm_neg, norm_symmJumpVec]
    linarith
  rw [phiBallPos_apply,
    setIntegral_symmGrowthJumpKernel_of_mem β x (measurableSet_openBall0 _) h1 h2,
    norm_neg, smul_eq_mul, norm_symmJumpVec]
  ring

/-- Exact formula for $\phi^{\mathrm{ball}}_-$ of `symmGrowthJumpKernel β` outside the unit
ball. -/
theorem phiBallNeg_symmGrowthJumpKernel_of_one_lt (β p : ℝ) {lam : ℝ} (hlam0 : 0 < lam)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiBallNeg (symmGrowthJumpKernel β) p lam x =
      (1 / 4 : ℝ) * ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ 2) ^ (β / 2) := by
  have hr : 1 < ‖x‖ ^ lam := Real.one_lt_rpow hx hlam0
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h1 : symmJumpVec ∈ openBall0 (‖x‖ ^ lam) := by
    rw [mem_openBall0_iff, norm_symmJumpVec]
    linarith
  have h2 : -symmJumpVec ∈ openBall0 (‖x‖ ^ lam) := by
    rw [mem_openBall0_iff, norm_neg, norm_symmJumpVec]
    linarith
  have hcos1 : angleCos x symmJumpVec ^ 2 = 1 :=
    angleCos_sq_eq_one_of_dim_one hx0 symmJumpVec_ne_zero
  have hcos2 : angleCos x (-symmJumpVec) ^ 2 = 1 := by
    rw [angleCos_neg_right, neg_sq, hcos1]
  rw [phiBallNeg_apply,
    setIntegral_symmGrowthJumpKernel_of_mem β x (measurableSet_openBall0 _) h1 h2,
    norm_neg, hcos1, hcos2, smul_eq_mul, norm_symmJumpVec]
  ring

/-- Vanishing of $\phi^{\mathrm{big}}$ for `symmGrowthJumpKernel β` outside the unit ball. -/
theorem phiBig_symmGrowthJumpKernel_of_one_lt (β p : ℝ) {lam : ℝ} (hlam0 : 0 < lam)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiBig (symmGrowthJumpKernel β) p lam x = 0 := by
  have hr1 : 1 < ‖x‖ ^ lam := Real.one_lt_rpow hx hlam0
  have h1 : symmJumpVec ∉ annulus0 (‖x‖ ^ lam) ‖x‖ := by
    rw [mem_annulus0_iff]
    rintro ⟨hge, _⟩
    rw [norm_symmJumpVec] at hge
    linarith
  have h2 : -symmJumpVec ∉ annulus0 (‖x‖ ^ lam) ‖x‖ := by
    rw [mem_annulus0_iff, norm_neg]
    rintro ⟨hge, _⟩
    rw [norm_symmJumpVec] at hge
    linarith
  rw [phiBig_apply,
    setIntegral_symmGrowthJumpKernel_of_notMem β x (measurableSet_annulus0 _ _) h1 h2,
    mul_zero]

/-- Vanishing of $\phi^{\mathrm{large}}$ for `symmGrowthJumpKernel β` outside the unit ball. -/
theorem phiLarge_symmGrowthJumpKernel_of_one_lt (β p : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiLarge (symmGrowthJumpKernel β) p x = 0 := by
  have h1 : symmJumpVec ∉ complBall0 ‖x‖ := by
    rw [mem_complBall0_iff, norm_symmJumpVec]
    linarith
  have h2 : -symmJumpVec ∉ complBall0 ‖x‖ := by
    rw [mem_complBall0_iff, norm_neg, norm_symmJumpVec]
    linarith
  rw [phiLarge_apply,
    setIntegral_symmGrowthJumpKernel_of_notMem β x (measurableSet_complBall0 _) h1 h2]

/-- Polynomial small-ball lower bound `HasBallNegLowerBound (symmGrowthJumpKernel β) p lam (1 / 4)
(p - 2 + β)` for `p < 1`, `0 < lam`, and `2 - p < β`. -/
theorem hasBallNegLowerBound_symmGrowthJumpKernel {p lam β : ℝ}
    (hp1 : p < 1) (hlam0 : 0 < lam) (hβ : 2 - p < β) :
    HasBallNegLowerBound (symmGrowthJumpKernel β) p lam (1 / 4) (p - 2 + β) := by
  have hβ_pos : 0 < β := by linarith
  refine ⟨by norm_num, by linarith, (eventually_norm_gt_cobounded 1).mono fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiBallNeg_symmGrowthJumpKernel_of_one_lt β p hlam0 hx]
  have hpow_add : ‖x‖ ^ (p - 2 + β) = ‖x‖ ^ (p - 2) * ‖x‖ ^ β :=
    Real.rpow_add hx_pos (p - 2) β
  have hrpow := norm_rpow_le_one_add_norm_sq_rpow hβ_pos.le x
  calc
    (1 / 4 : ℝ) * ‖x‖ ^ (p - 2 + β)
        = (1 / 4 : ℝ) * ‖x‖ ^ (p - 2) * ‖x‖ ^ β := by rw [hpow_add]; ring
    _ ≤ (1 / 4 : ℝ) * ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ 2) ^ (β / 2) :=
        mul_le_mul_of_nonneg_left hrpow
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))

/-- Asymptotic anisotropy constant $C^{\mathrm{ball}} = 1$ for `symmGrowthJumpKernel β`. -/
theorem cBall_symmGrowthJumpKernel (β p : ℝ) {lam : ℝ} (hlam0 : 0 < lam) :
    cBall (symmGrowthJumpKernel β) p lam = 1 := by
  have hpos : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in cobounded (EuclideanSpace ℝ (Fin 1)),
      0 < phiBallNeg (symmGrowthJumpKernel β) p lam x := by
    filter_upwards [eventually_norm_gt_cobounded 1] with x hx
    rw [phiBallNeg_symmGrowthJumpKernel_of_one_lt β p hlam0 hx]
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    positivity
  have hratio : Tendsto (fun x ↦ phiBallPos (symmGrowthJumpKernel β) p lam x /
      phiBallNeg (symmGrowthJumpKernel β) p lam x)
      (cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_norm_gt_cobounded 1] with x hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hval_pos : 0 < (1 / 4 : ℝ) * ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ 2) ^ (β / 2) := by
      positivity
    rw [phiBallPos_symmGrowthJumpKernel_of_one_lt β p hlam0 hx,
      phiBallNeg_symmGrowthJumpKernel_of_one_lt β p hlam0 hx, div_self hval_pos.ne']
  rw [cBall_def, ← ENNReal.ofReal_one]
  exact limsup_ofReal_div_eq_of_tendsto zero_lt_one _ _
    (Eventually.of_forall fun x ↦ phiBallPos_nonneg _ _ _ x) hpos hratio

/-- Asymptotic tail-to-ball ratio $C^{\mathrm{tail}} = 0$ for `symmGrowthJumpKernel β`. -/
theorem cTail_symmGrowthJumpKernel (β p : ℝ) {lam : ℝ} (hlam0 : 0 < lam) :
    cTail (symmGrowthJumpKernel β) p lam = 0 := by
  rw [cTail_def]
  refine limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _ ?_
  filter_upwards [eventually_norm_gt_cobounded 1] with x hx
  rw [phiBig_symmGrowthJumpKernel_of_one_lt β p hlam0 hx,
    phiLarge_symmGrowthJumpKernel_of_one_lt β p hx, max_self]

/-- Lower asymptotic ball-to-drift ratio $\tilde{C}^{\mathrm{drift}}_- = \infty$ for
`symmGrowthJumpKernel β`. -/
theorem cTildeDriftNeg_symmGrowthJumpKernel (β p : ℝ) {lam : ℝ} (hlam0 : 0 < lam) :
    cTildeDriftNeg 0 (symmGrowthJumpKernel β) p lam = ⊤ := by
  have : (cobounded (EuclideanSpace ℝ (Fin 1))).NeBot := cobounded_neBot_dim zero_lt_one
  rw [cTildeDriftNeg_def]
  have hev : (fun x ↦ ENNReal.ofReal (phiBallNeg (symmGrowthJumpKernel β) p lam x) /
      ENNReal.ofReal (phiDrift 0 (symmGrowthJumpKernel β) p x)) =ᶠ[
      cobounded (EuclideanSpace ℝ (Fin 1))] fun _ ↦ (⊤ : ℝ≥0∞) := by
    filter_upwards [eventually_norm_gt_cobounded 1] with x hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    have hneg_pos : 0 < phiBallNeg (symmGrowthJumpKernel β) p lam x := by
      rw [phiBallNeg_symmGrowthJumpKernel_of_one_lt β p hlam0 hx]
      positivity
    rw [phiDrift_symmGrowthJumpKernel_eq_zero β p x, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hneg_pos).ne']
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- **Foster–Lyapunov generator inequality for one-dimensional symmetric state-dependent jump
kernels**: for $0 < p < 1$, $0 < \lambda < 1$, and $2 - p < \beta \le 2$, the radial power
Lyapunov function $V(x) = 1 + \varphi(x)^p$ satisfies `IsGeneratorLyapunov` with concave rate
function $u \mapsto K u^{(p - 2 + \beta)/p}$ for some $K > 0$. -/
theorem exists_isGeneratorLyapunov_symmGrowthJumpKernel {p lam β : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hβ_gt : 2 - p < β) (hβ_le : β ≤ 2)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : IsRadialCutoff p φ) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp 0 (symmGrowthJumpKernel β))
        (radialPowerLyapunov p φ) (fun u : ℝ ↦ K * u ^ ((p - 2 + β) / p)) K_set C := by
  have hdrift : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin 1)),
      driftGen 0 (symmGrowthJumpKernel β) (radialPowerLyapunov p φ) x ≤
        -p * 0 * phiDrift 0 (symmGrowthJumpKernel β) p x := by
    filter_upwards [eventually_norm_gt_cobounded 1] with x hx
    rw [driftGen_symmGrowthJumpKernel_of_one_lt β p hφ hx, mul_zero, zero_mul]
  have hineq : (p / 2) * ((cBall (symmGrowthJumpKernel β) p lam).toReal + p - 2) +
      2 * (cTail (symmGrowthJumpKernel β) p lam).toReal < 0 := by
    rw [cBall_symmGrowthJumpKernel β p hlam0, cTail_symmGrowthJumpKernel β p hlam0]
    simp only [ENNReal.toReal_one, ENNReal.toReal_zero, mul_zero, add_zero]
    nlinarith
  exact isGeneratorLyapunov_ball_case2a zero_lt_one 0 (symmGrowthJumpKernel β)
    hp0 hp1 hlam1 hφ (isLevyMeasure_symmGrowthJumpKernel β)
    (mem_levyTypeDomain_symmGrowthJumpKernel hp0 hφ)
    (bddAbove_levyTypeOp_symmGrowthJumpKernel hp0 hp1 hφ)
    hdrift (hasBallNegLowerBound_symmGrowthJumpKernel hp1 hlam0 hβ_gt)
    (by linarith)
    (by rw [cBall_symmGrowthJumpKernel β p hlam0]; exact ENNReal.one_ne_top)
    (by rw [cTail_symmGrowthJumpKernel β p hlam0]; exact ENNReal.zero_ne_top)
    (cTildeDriftNeg_symmGrowthJumpKernel β p hlam0) hineq

/-- Canonical cutoff instantiation of `exists_isGeneratorLyapunov_symmGrowthJumpKernel` with
$\varphi = \varphi_{\mathrm{can}}$. -/
theorem exists_isGeneratorLyapunov_symmGrowthJumpKernel_canonical {p lam β : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hβ_gt : 2 - p < β) (hβ_le : β ≤ 2) :
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp 0 (symmGrowthJumpKernel β))
        (radialPowerLyapunov p (canonicalRadialCutoff 1 p))
        (fun u : ℝ ↦ K * u ^ ((p - 2 + β) / p)) K_set C :=
  exists_isGeneratorLyapunov_symmGrowthJumpKernel hp0 hp1 hlam0 hlam1 hβ_gt hβ_le
    (isRadialCutoff_canonicalRadialCutoff hp0)

/-! #### Standing Symbol Assumptions `(A1')` and `(A1'')` -/

private lemma levyTypeSymbol_symmGrowthJumpKernel_eq (β : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 1)) :
    levyTypeSymbol 0 (symmGrowthJumpKernel β) x ξ =
      (symmGrowthWt β x : ℂ) *
        (levyTypeSymbolIntegrand ξ symmJumpVec +
          levyTypeSymbolIntegrand ξ (-symmJumpVec)) := by
  rw [levyTypeSymbol_apply, Pi.zero_apply, inner_zero_left, Complex.ofReal_zero, zero_mul,
    neg_zero, zero_add, symmGrowthJumpKernel_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (symmGrowthWt_pos β x).le,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, Complex.real_smul]

private lemma norm_levyTypeSymbolIntegrand_of_norm_eq_half
    {ξ u : EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ = 1 / 2) :
    ‖levyTypeSymbolIntegrand ξ u‖ ≤ (3 / 4 : ℝ) * ‖ξ‖ ^ 2 := by
  have hu1 : ‖u‖ < 1 := by linarith
  rw [levyTypeSymbolIntegrand_apply, ite_eq_left_iff.mpr (fun h ↦ (h hu1).elim)]
  set θ : ℝ := ⟪ξ, u⟫
  have hrew : 1 - Complex.exp ((θ : ℂ) * Complex.I) + (θ : ℂ) * Complex.I =
      -(Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I) := by ring
  rw [hrew, norm_neg]
  have hcexp : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
    by_cases hθ : |θ| ≤ 1
    · have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hθ
      have h1 := Complex.norm_exp_sub_one_sub_id_le hnorm
      have hsq : ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hsq] at h1
      nlinarith [sq_nonneg θ]
    · have hgt : 1 < |θ| := not_le.mp hθ
      have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      calc
        ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
            ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ :=
              norm_sub_le _ _
        _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| := by
              refine add_le_add (norm_sub_le _ _) ?_
              simp [Complex.norm_real, Real.norm_eq_abs]
        _ = 2 + |θ| := by rw [hexp, norm_one]; ring
        _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ]
  have hcs : |θ| ≤ ‖ξ‖ * (1 / 2 : ℝ) := by
    simpa [θ, hu] using abs_real_inner_le_norm ξ u
  calc
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
        ≤ 3 * θ ^ 2 := hcexp
    _ = 3 * |θ| ^ 2 := by rw [sq_abs]
    _ ≤ 3 * (‖ξ‖ * (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (3 / 4 : ℝ) * ‖ξ‖ ^ 2 := by ring

private lemma norm_levyTypeSymbol_symmGrowthJumpKernel_le (β : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖levyTypeSymbol 0 (symmGrowthJumpKernel β) x ξ‖ ≤
      symmGrowthWt β x * ((3 / 2 : ℝ) * ‖ξ‖ ^ 2) := by
  rw [levyTypeSymbol_symmGrowthJumpKernel_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (symmGrowthWt_pos β x).le]
  have h1 : ‖levyTypeSymbolIntegrand ξ symmJumpVec‖ ≤ (3 / 4 : ℝ) * ‖ξ‖ ^ 2 :=
    norm_levyTypeSymbolIntegrand_of_norm_eq_half norm_symmJumpVec
  have h2 : ‖levyTypeSymbolIntegrand ξ (-symmJumpVec)‖ ≤ (3 / 4 : ℝ) * ‖ξ‖ ^ 2 :=
    norm_levyTypeSymbolIntegrand_of_norm_eq_half (by rw [norm_neg, norm_symmJumpVec])
  have hsum : ‖levyTypeSymbolIntegrand ξ symmJumpVec +
      levyTypeSymbolIntegrand ξ (-symmJumpVec)‖ ≤ (3 / 2 : ℝ) * ‖ξ‖ ^ 2 :=
    (norm_add_le _ _).trans (by linarith)
  exact mul_le_mul_of_nonneg_left hsum (symmGrowthWt_pos β x).le

/-- Standing symbol regularity condition `(A1')` for `symmGrowthJumpKernel β` for all
$\beta \in \mathbb{R}$. -/
theorem hasBoundedContSymbol_symmGrowthJumpKernel (β : ℝ) :
    HasBoundedContSymbol (levyTypeSymbol 0 (symmGrowthJumpKernel β)) := by
  rw [hasBoundedContSymbol_iff]
  refine ⟨fun R ↦ ?_, fun ξ ↦ ?_, fun x ↦ levyTypeSymbol_zero 0 (symmGrowthJumpKernel β) x⟩
  · refine ⟨(1 / 2 : ℝ) * max 1 ((1 + (max R 0) ^ 2) ^ (β / 2)) *
        ((3 / 2 : ℝ) * (max R 0) ^ 2), fun x hx ξ hξ ↦ ?_⟩
    have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hwt : symmGrowthWt β x ≤ (1 / 2 : ℝ) * max 1 ((1 + (max R 0) ^ 2) ^ (β / 2)) :=
      mul_le_mul_of_nonneg_left (one_add_norm_sq_rpow_le_on_closedBall β R hx_ball) (by norm_num)
    have hξm : ‖ξ‖ ≤ max R 0 := hξ.trans (le_max_left R 0)
    have hξsq : (3 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ (3 / 2 : ℝ) * (max R 0) ^ 2 := by gcongr
    exact (norm_levyTypeSymbol_symmGrowthJumpKernel_le β x ξ).trans
      (mul_le_mul hwt hξsq (by positivity) (by positivity))
  · have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        levyTypeSymbol 0 (symmGrowthJumpKernel β) x ξ) =
        fun x ↦ ((symmGrowthWt β x : ℂ) *
          (levyTypeSymbolIntegrand ξ symmJumpVec +
            levyTypeSymbolIntegrand ξ (-symmJumpVec))) :=
      funext fun x ↦ levyTypeSymbol_symmGrowthJumpKernel_eq β x ξ
    rw [heq]
    have hwt_cont : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ symmGrowthWt β x := by
      have hbase : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) + ‖x‖ ^ 2 :=
        continuous_const.add (continuous_norm.pow 2)
      have hrpow : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
          ((1 : ℝ) + ‖x‖ ^ 2) ^ (β / 2) :=
        hbase.rpow_const fun x ↦ Or.inl (by positivity)
      exact continuous_const.mul hrpow
    exact (Complex.continuous_ofReal.comp hwt_cont).mul continuous_const

/-- Standing large-scale vanishing symbol condition `(A1'')` for `symmGrowthJumpKernel β`
whenever $\beta < 2$. -/
theorem hasVanishingLargeScaleSymbol_symmGrowthJumpKernel {β : ℝ} (hβ : β < 2) :
    HasVanishingLargeScaleSymbol (levyTypeSymbol 0 (symmGrowthJumpKernel β)) := by
  rw [hasVanishingLargeScaleSymbol_iff]
  set C_β : ℝ := (3 / 4 : ℝ) * max 1 ((2 : ℝ) ^ (β / 2))
  have hC_nn : 0 ≤ C_β := by positivity
  set γ : ℝ := max β 0 - 2
  have hγ_neg : γ < 0 := by
    dsimp only [γ]
    have hmax : max β 0 < 2 := max_lt hβ zero_lt_two
    linarith
  have htend : Tendsto (fun R : ℝ ↦ C_β * R ^ γ) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_neg] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hγ_neg)).const_mul C_β
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (htend.eventually (eventually_le_nhds hε)))
  refine ⟨max R₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1), fun R hR x hx ξ hξ ↦ ?_⟩
  have hR_ge1 : 1 ≤ R := (le_max_right R₁ 1).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR_le : C_β * R ^ γ ≤ ε := (hR₁ R ((le_max_left R₁ 1).trans hR)).2
  have hbase_le : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ max 1 ((2 : ℝ) ^ (β / 2)) * R ^ (max β 0) := by
    have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have h1R : 1 ≤ R ^ 2 := one_le_pow₀ hR_ge1
    have h2R : 1 + ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
      linarith
    rcases le_or_gt β 0 with hβ0 | hβ0
    · have hmax0 : max β 0 = 0 := max_eq_right hβ0
      have hr1 : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ 1 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by linarith)).trans_eq (Real.one_rpow _)
      rw [hmax0, Real.rpow_zero, mul_one]
      exact hr1.trans (le_max_left 1 _)
    · have hmaxβ : max β 0 = β := max_eq_left hβ0.le
      have hr2 : (1 + ‖x‖ ^ 2) ^ (β / 2) ≤ (2 * R ^ 2) ^ (β / 2) :=
        Real.rpow_le_rpow (by positivity) h2R (by linarith)
      have hsplit : (2 * R ^ 2) ^ (β / 2) = (2 : ℝ) ^ (β / 2) * R ^ β := by
        rw [Real.mul_rpow zero_le_two (sq_nonneg R), ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat]
        ring_nf
      rw [hmaxβ]
      exact hr2.trans (hsplit ▸ mul_le_mul_of_nonneg_right (le_max_right 1 _)
        (Real.rpow_nonneg hR_pos.le β))
  have hξsq : ‖ξ‖ ^ 2 ≤ R ^ (-2 : ℝ) := by
    have h1 : ‖ξ‖ ^ 2 ≤ (R⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
    have h2 : (R⁻¹) ^ 2 = R ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_natCast (R ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat]
      ring_nf
    exact h1.trans_eq h2
  have hbound : symmGrowthWt β x * ((3 / 2 : ℝ) * ‖ξ‖ ^ 2) ≤ C_β * R ^ γ := by
    have hcomb : R ^ (max β 0) * R ^ (-2 : ℝ) = R ^ γ := by
      rw [← Real.rpow_add hR_pos]
      rfl
    calc
      symmGrowthWt β x * ((3 / 2 : ℝ) * ‖ξ‖ ^ 2)
          = ((1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (β / 2)) * ((3 / 2 : ℝ) * ‖ξ‖ ^ 2) := rfl
      _ ≤ ((1 / 2 : ℝ) * (max 1 ((2 : ℝ) ^ (β / 2)) * R ^ (max β 0))) *
            ((3 / 2 : ℝ) * R ^ (-2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase_le (by norm_num))
            (mul_le_mul_of_nonneg_left hξsq (by norm_num)) (by positivity) (by positivity)
      _ = C_β * (R ^ (max β 0) * R ^ (-2 : ℝ)) := by dsimp only [C_β]; ring
      _ = C_β * R ^ γ := by rw [hcomb]
  exact (norm_levyTypeSymbol_symmGrowthJumpKernel_le β x ξ).trans (hbound.trans hR_le)

/-- Concrete parameter witness for the one-dimensional symmetric state-dependent jump kernel with
$p = 1/2$, $\lambda = 1/2$, and $\beta = 7/4 \in (2 - p, 2)$, jointly satisfying `(A1')`, `(A1'')`,
and `IsGeneratorLyapunov`. -/
theorem exists_isGeneratorLyapunov_symmGrowthJumpKernel_example :
    let p : ℝ := 1 / 2
    let β : ℝ := 7 / 4
    HasBoundedContSymbol (levyTypeSymbol 0 (symmGrowthJumpKernel β)) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol 0 (symmGrowthJumpKernel β)) ∧
    ∃ (K : ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      0 < K ∧ IsGeneratorLyapunov (levyTypeOp 0 (symmGrowthJumpKernel β))
        (radialPowerLyapunov p (canonicalRadialCutoff 1 p))
        (fun u : ℝ ↦ K * u ^ ((p - 2 + β) / p)) K_set C :=
  ⟨hasBoundedContSymbol_symmGrowthJumpKernel (7 / 4),
    hasVanishingLargeScaleSymbol_symmGrowthJumpKernel (by norm_num),
    exists_isGeneratorLyapunov_symmGrowthJumpKernel_canonical (lam := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end ExampleOne

end Papers.arxiv_2509_19177
