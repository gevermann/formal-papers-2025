module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.BridgeCaseStudies
public import Papers.arxiv_2512_24915.SinusoidalApplication

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Suspension-Bridge Existence, Uniqueness, Alternative Upper Profiles, and Case-Study Convergence

This module establishes under standard Lean axioms the main suspension-bridge existence,
uniqueness, positivity, and monotone-iteration convergence theorems for the dimensional classical
Melan equation, practical sag-span and `(a, b, n)`-threshold corollaries, alternative hyperbolic
Navier upper-solution profiles and the universal `c < 80 / L⁵` necessary condition across all
nonnegative concave upper profiles, and the complete dynamical convergence analysis for the
`L = 100` m shortened Waal River bridge (`example62Bridge`) in `arXiv:2512.24915v1`.

## Main declarations

* `Papers.arxiv_2512_24915.SuspensionBridge.sigma_cond_iff_6_12`,
  `Papers.arxiv_2512_24915.theorem_6_1_bridge_unique_nonneg_sol`,
  `Papers.arxiv_2512_24915.theorem_6_1_bridge_unique_positive_sol`: bridge lower/upper solutions,
  unique classical Melan solution in `[0, (L / 100) sin(π x / L)]`, strict interior positivity for
  nontrivial loads, and uniform monotone and arbitrary-initial-value convergence.
* `Papers.arxiv_2512_24915.remark_6_1_practical_bridge_convergence`,
  `Papers.arxiv_2512_24915.remark_6_2_paramB_bridge_convergence`: practical sag-span
  (`n ∈ [1/14, 1/5]`) and `(a, b, n)`-threshold uniqueness and convergence corollaries.
* `Papers.arxiv_2512_24915.sinhUpperSol`, `Papers.arxiv_2512_24915.cubicSinhUpperSol`,
  `Papers.arxiv_2512_24915.remark_6_3_universal_paramC_lt`,
  `Papers.arxiv_2512_24915.example61Bridge_no_concave_upperSol_sigma`,
  `Papers.arxiv_2512_24915.example63Bridge_no_concave_upperSol_sigma`: hyperbolic Navier upper
  profiles, universal `c < 80 / L⁵` necessary bound for arbitrary nonnegative concave upper
  profiles, and structural obstruction on `example61Bridge` and `example63Bridge`.
* `Papers.arxiv_2512_24915.example_6_2_any_admissible_load_convergence`,
  `Papers.arxiv_2512_24915.example_6_2_load200_convergence`: full convergence, uniqueness,
  positivity, and iterate-bracketing theorems for `example62Bridge`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 5 (hyperbolic upper profiles,
  line 1084) and Section 6: Theorem 6.1, Remark 6.1, Remark 6.2, Example 6.1, Example 6.2,
  Remark 6.3, and Example 6.3, equations `(6.1)`–`(6.26)` (lines 1282–1515).

## Formalization Notes

* In Section 6, Theorem 6.1 omits the standing load sign hypotheses `0 ≤ p` a.e. and
  `¬ (p =ᵐ 0)` required for `α ≡ 0` to be a lower solution and for the unique solution in
  `[0, (L / 100) sin(π x / L)]` to be strictly positive on `(0, L)`. Counterexamples on
  `example62Bridge` are proved in `BridgeCaseStudies.lean`
  (`example62Bridge_neg_load_counterexample`, `example62Bridge_zero_load_sol_zero`); both the
  nonnegative-load repair (`theorem_6_1_bridge_unique_nonneg_sol`) and the strictly positive
  repair (`theorem_6_1_bridge_unique_positive_sol`) are proved below. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Main Suspension-Bridge Existence, Uniqueness, and Convergence Theorems -/

section BridgeMainTheorems

/-- Equivalence between `B.paramN ≤ (4 B.paramM / B.L³) σ(√B.paramM B.L)` and the explicit
`(a, c, n)` bridge threshold `c (1 + π² / (800 n)) ≤ (4 (√(a + c L³ / (400 n π)) L)² / L⁵)
σ(√(a + c L³ / (400 n π)) L)`. -/
theorem SuspensionBridge.sigma_cond_iff_6_12 (B : SuspensionBridge) :
    B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) ↔
      B.paramC * (1 + Real.pi ^ 2 / (800 * B.n)) ≤
        4 * (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L) ^ 2 / B.L ^ 5 *
          melanSigma (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L) := by
  have hL_ne : B.L ≠ 0 := B.hL.ne'
  have hM_nn : 0 ≤ B.paramM := B.paramM_pos.le
  have hrhs : 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) =
      4 * (√B.paramM * B.L) ^ 2 / B.L ^ 5 * melanSigma (√B.paramM * B.L) := by
    rw [mul_pow, Real.sq_sqrt hM_nn]
    field_simp [hL_ne]
  rw [B.paramN_eq, hrhs, B.paramM_eq]

/-- **Suspension-bridge existence, uniqueness, and monotone iterative convergence for general
nonnegative live loads**: for any `B : SuspensionBridge` with `1 / 15.32 ≤ B.n` satisfying the
hyperbolic threshold and any integrable load `p` on `[0, B.L]` with `0 ≤ p ≤ B.liveLoadBound`
almost everywhere on `(0, B.L)`, `0` and `(B.L / 100) sin(π x / B.L)` are lower and upper
solutions of the normalized bridge problem, the dimensional classical Melan equation admits a
unique solution `w` in `[0, (B.L / 100) sin(π x / B.L)]`, and `{α_n}`, `{β_n}`, and `{u_n}` for
every `u₀` in the sector converge uniformly on `[0, B.L]` to `w`. -/
theorem theorem_6_1_bridge_unique_nonneg_sol (B : SuspensionBridge) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 B.L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), 0 ≤ p x)
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), p x ≤ B.liveLoadBound x)
    (hn : 1 / 15.32 ≤ B.n)
    (hsigma : B.paramC * (1 + Real.pi ^ 2 / (800 * B.n)) ≤
      4 * (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L) ^ 2 / B.L ^ 5 *
        melanSigma (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L)) :
    let pNorm := fun x ↦ p x / B.EI
    let β := sinUpperSol B.deckAmplitude B.L
    let w := melanMinSol B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0
    IsLowerSol B.paramA B.paramB B.paramC B.L pNorm 0 ∧
      IsUpperSol B.paramA B.paramB B.paramC B.L pNorm β ∧
      IsClassicalMelanSol B p w ∧
      InOrderSector B.L 0 β w ∧
      EqOn w (melanMaxSol B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm β) (Icc 0 B.L) ∧
      (∀ v, IsClassicalMelanSol B p v → InOrderSector B.L 0 β v → EqOn v w (Icc 0 B.L)) ∧
      melanContractionRho B.paramA B.paramB B.paramC B.paramM B.paramN B.L 0 < 1 ∧
      TendstoUniformlyOn (melanLowerSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0)
        w atTop (Icc 0 B.L) ∧
      TendstoUniformlyOn (melanUpperSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm β)
        w atTop (Icc 0 B.L) ∧
      (∀ u₀, InOrderSector B.L 0 β u₀ →
        TendstoUniformlyOn
          (melanIterSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm u₀)
          w atTop (Icc 0 B.L)) := by
  intro pNorm β w
  have hsig_MN : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) :=
    B.sigma_cond_iff_6_12.mpr hsigma
  have huniq : B.deckAmplitude * (B.L ^ 3 / 4) *
      (2 * B.paramB / Real.pi + B.paramB * Real.pi ^ 2 / 4) ≤ 1 :=
    B.uniqueness_cond_of_sigma_cond hn hsig_MN
  have hpN_int : IntegrableOn pNorm (Icc 0 B.L) := hp.div_const B.EI
  have hpN_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), 0 ≤ pNorm x := by
    filter_upwards [hp_nn] with x hx
    exact div_nonneg hx B.hEI.le
  have hpN_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L),
      pNorm x ≤ (B.deckAmplitude * (Real.pi ^ 4 / B.L ^ 4) +
          B.paramA * B.deckAmplitude * (Real.pi ^ 2 / B.L ^ 2) +
          2 * B.paramB * B.deckAmplitude ^ 2 * (Real.pi / B.L)) * Real.sin (Real.pi / B.L * x) +
        2 * B.deckAmplitude * B.paramC * (B.L / Real.pi) := by
    filter_upwards [hp_ub] with x hx
    exact ((B.div_EI_le_iff_le_liveLoadBound p x).mpr hx).trans_eq (by ring)
  have hsig_sin : B.paramC + B.paramB * B.deckAmplitude * (Real.pi ^ 2 / B.L ^ 2) ≤
      4 * (B.paramA + 2 * B.paramB * B.deckAmplitude * (B.L / Real.pi)) / B.L ^ 3 *
        melanSigma (√(B.paramA + 2 * B.paramB * B.deckAmplitude * (B.L / Real.pi)) * B.L) := by
    rwa [← B.paramM_eq_sinusoidal, ← B.paramN_eq_sinusoidal]
  have hu := sinusoidal_uniqueness_nonneg B.paramA_pos B.paramB_pos B.paramC_pos B.hL
    B.deckAmplitude_pos hpN_int hpN_nn hpN_ub hsig_sin huniq
  dsimp only at hu
  rw [← B.paramM_eq_sinusoidal, ← B.paramN_eq_sinusoidal] at hu
  obtain ⟨hw_sol, hw_sec, heq_mm, hw_uniq, hρ_lt, hlow_c, hup_c, hany_c⟩ := hu
  refine ⟨B.isLowerSol_zero_of_nonneg hp_nn, B.isUpperSol_deckSin hp_ub,
    (isClassicalMelanSol_iff_isMelanNormalizedSol B p w).mpr hw_sol, hw_sec, heq_mm,
    fun v hv_sol hv_sec ↦ hw_uniq v
      ((isClassicalMelanSol_iff_isMelanNormalizedSol B p v).mp hv_sol) hv_sec,
    hρ_lt, hlow_c, hup_c, fun u₀ hu₀ ↦ (hany_c u₀ hu₀).2⟩

/-- **Suspension-bridge existence, uniqueness, and strict positivity for nontrivial nonnegative
live loads**: under the hypotheses of `theorem_6_1_bridge_unique_nonneg_sol` together with
`¬ (p =ᵐ 0)` on `(0, B.L)`, the unique classical Melan solution `w` in
`[0, (B.L / 100) sin(π x / B.L)]` is strictly positive (`0 < w(x)`) and strictly concave
`w''(x) < 0` at every interior point `x ∈ (0, B.L)`. -/
theorem theorem_6_1_bridge_unique_positive_sol (B : SuspensionBridge) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 B.L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 B.L)] 0))
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), p x ≤ B.liveLoadBound x)
    (hn : 1 / 15.32 ≤ B.n)
    (hsigma : B.paramC * (1 + Real.pi ^ 2 / (800 * B.n)) ≤
      4 * (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L) ^ 2 / B.L ^ 5 *
        melanSigma (√(B.paramA + B.paramC * B.L ^ 3 / (400 * B.n * Real.pi)) * B.L)) :
    let pNorm := fun x ↦ p x / B.EI
    let β := sinUpperSol B.deckAmplitude B.L
    let w := melanMinSol B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0
    IsLowerSol B.paramA B.paramB B.paramC B.L pNorm 0 ∧
      IsUpperSol B.paramA B.paramB B.paramC B.L pNorm β ∧
      IsClassicalMelanSol B p w ∧
      InOrderSector B.L 0 β w ∧
      (∀ x ∈ Ioo 0 B.L, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 B.L) x < 0) ∧
      EqOn w (melanMaxSol B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm β) (Icc 0 B.L) ∧
      (∀ v, IsClassicalMelanSol B p v → InOrderSector B.L 0 β v → EqOn v w (Icc 0 B.L)) ∧
      TendstoUniformlyOn (melanLowerSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0)
        w atTop (Icc 0 B.L) ∧
      TendstoUniformlyOn (melanUpperSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm β)
        w atTop (Icc 0 B.L) ∧
      (∀ u₀, InOrderSector B.L 0 β u₀ →
        TendstoUniformlyOn
          (melanIterSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm u₀)
          w atTop (Icc 0 B.L)) := by
  intro pNorm β w
  have h61 := theorem_6_1_bridge_unique_nonneg_sol B hp hp_nn hp_ub hn hsigma
  dsimp only at h61
  obtain ⟨hα, hβ, hw_cl, hw_sec, heq_mm, hw_uniq, -, hlow_c, hup_c, hany_c⟩ := h61
  have hpN_ne : ¬ (pNorm =ᵐ[volume.restrict (Ioo 0 B.L)] 0) := by
    intro h0
    refine hp_ne ?_
    filter_upwards [h0] with x hx
    simp only [pNorm, Pi.zero_apply, div_eq_zero_iff, B.hEI.ne', or_false] at hx
    exact hx
  have hsig_MN : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L) :=
    B.sigma_cond_iff_6_12.mpr hsigma
  have hM_bd : B.paramA + B.paramB * (∫ x in 0..B.L, β x) ≤ B.paramM := by
    rw [sinusoidal_paramM_eq B.hL, ← B.paramM_eq_sinusoidal]
  have hN_bd :
      B.paramC - B.paramB * sInf (iteratedDerivWithin 2 β (Icc 0 B.L) '' Icc 0 B.L) ≤
        B.paramN := by
    rw [sinusoidal_paramN_eq B.deckAmplitude_pos.le B.hL, ← B.paramN_eq_sinusoidal]
  have hpos : ∀ x ∈ Ioo 0 B.L, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 B.L) x < 0 :=
    fun _x hx ↦ strict_pos_of_isMelanNormalizedSol_inOrderSector_zero B.paramB_pos.le B.hL
      B.paramM_pos B.paramN_pos.le hsig_MN (hp.div_const B.EI)
      (by filter_upwards [hp_nn] with z hz; exact div_nonneg hz B.hEI.le) hpN_ne
      (contDiff_sinUpperSol B.deckAmplitude B.L).contDiffOn
      (fun z hz ↦ ⟨sinUpperSol_nonneg B.deckAmplitude_pos.le B.hL hz,
        deriv2_sinUpperSol_nonpos B.deckAmplitude_pos.le B.hL hz⟩)
      hM_bd hN_bd ((isClassicalMelanSol_iff_isMelanNormalizedSol B p w).mp hw_cl) hw_sec hx
  exact ⟨hα, hβ, hw_cl, hw_sec, hpos, heq_mm, hw_uniq, hlow_c, hup_c, hany_c⟩

/-- **Practical sag-span uniqueness and convergence**: for any suspension bridge with sag-span
ratio in the practical design range `[1 / 14, 1 / 5]`, the hyperbolic applicability condition
alone suffices for uniqueness and uniform iterative convergence to a strictly positive classical
Melan solution under any nontrivial nonnegative admissible live load. -/
theorem remark_6_1_practical_bridge_convergence (B : SuspensionBridge)
    (hn : B.n ∈ Icc (1 / 14 : ℝ) (1 / 5))
    (hsigma : B.paramN ≤ 4 * B.paramM / B.L ^ 3 * melanSigma (√B.paramM * B.L))
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 B.L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 B.L)] 0))
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), p x ≤ B.liveLoadBound x) :
    let pNorm := fun x ↦ p x / B.EI
    let β := sinUpperSol B.deckAmplitude B.L
    let w := melanMinSol B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0
    IsClassicalMelanSol B p w ∧
      InOrderSector B.L 0 β w ∧
      (∀ x ∈ Ioo 0 B.L, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 B.L) x < 0) ∧
      (∀ v, IsClassicalMelanSol B p v → InOrderSector B.L 0 β v → EqOn v w (Icc 0 B.L)) ∧
      TendstoUniformlyOn (melanLowerSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0)
        w atTop (Icc 0 B.L) ∧
      TendstoUniformlyOn (melanUpperSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm β)
        w atTop (Icc 0 B.L) := by
  intro pNorm β w
  have hn_ge := (remark_6_1_practical_sag_uniqueness B hn).1
  have h := theorem_6_1_bridge_unique_positive_sol B hp hp_nn hp_ne hp_ub hn_ge
    (B.sigma_cond_iff_6_12.mp hsigma)
  dsimp only at h
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

/-- **Equivalent `(a, b, n)`-threshold bridge convergence**: uniqueness and uniform iterative
convergence to a strictly positive classical Melan solution under the `(a, b, n)` form of the
hyperbolic threshold. -/
theorem remark_6_2_paramB_bridge_convergence (B : SuspensionBridge)
    (hn : 1 / 15.32 ≤ B.n)
    (hsigmaB : (800 * B.n + Real.pi ^ 2) / 100 * B.paramB ≤
      4 * (√(B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi)) * B.L) ^ 2 / B.L ^ 4 *
        melanSigma (√(B.paramA + B.paramB * B.L ^ 2 / (50 * Real.pi)) * B.L))
    {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 B.L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 B.L)] 0))
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 B.L), p x ≤ B.liveLoadBound x) :
    let pNorm := fun x ↦ p x / B.EI
    let β := sinUpperSol B.deckAmplitude B.L
    let w := melanMinSol B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0
    IsClassicalMelanSol B p w ∧
      InOrderSector B.L 0 β w ∧
      (∀ x ∈ Ioo 0 B.L, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 B.L) x < 0) ∧
      (∀ v, IsClassicalMelanSol B p v → InOrderSector B.L 0 β v → EqOn v w (Icc 0 B.L)) ∧
      TendstoUniformlyOn (melanLowerSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm 0)
        w atTop (Icc 0 B.L) ∧
      TendstoUniformlyOn (melanUpperSeq B.paramA B.paramB B.paramC B.paramM B.paramN B.L pNorm β)
        w atTop (Icc 0 B.L) := by
  intro pNorm β w
  have hsig_MN := B.sigma_cond_iff_paramB.mpr hsigmaB
  have h := theorem_6_1_bridge_unique_positive_sol B hp hp_nn hp_ne hp_ub hn
    (B.sigma_cond_iff_6_12.mp hsig_MN)
  dsimp only at h
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

end BridgeMainTheorems

/-! ### Alternative Hyperbolic Upper Profiles and Universal `c < 80 / L⁵` Bound -/

section AlternativeProfilesAndUniversalBound

/-- Hyperbolic-quadratic Navier upper-solution profile
`β(x) = λ ((sinh L / 2) (L x - x²) - (sinh L - sinh(L - x) - sinh x))`. -/
def sinhUpperSol (lam L x : ℝ) : ℝ :=
  lam * (Real.sinh L / 2 * (L * x - x ^ 2) - (Real.sinh L - Real.sinh (L - x) - Real.sinh x))

/-- Definitional unfolding of `sinhUpperSol`. -/
theorem sinhUpperSol_def (lam L : ℝ) :
    sinhUpperSol lam L = fun x ↦
      lam * (Real.sinh L / 2 * (L * x - x ^ 2) -
        (Real.sinh L - Real.sinh (L - x) - Real.sinh x)) := by rfl

/-- Pointwise evaluation of `sinhUpperSol`. -/
@[simp, grind =]
theorem sinhUpperSol_apply (lam L x : ℝ) :
    sinhUpperSol lam L x =
      lam * (Real.sinh L / 2 * (L * x - x ^ 2) -
        (Real.sinh L - Real.sinh (L - x) - Real.sinh x)) := by rfl

/-- Smoothness of `sinhUpperSol lam L` of arbitrary order on `ℝ`. -/
theorem contDiff_sinhUpperSol (lam L : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (sinhUpperSol lam L) := by
  rw [sinhUpperSol_def]
  exact contDiff_const.mul
    ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2))).sub
      ((contDiff_const.sub (Real.contDiff_sinh.comp (contDiff_const.sub contDiff_id))).sub
        Real.contDiff_sinh))

private lemma iteratedDeriv_two_sinhUpperSol_eq (lam L : ℝ) :
    iteratedDeriv 2 (sinhUpperSol lam L) =
      fun x ↦ -lam * (Real.sinh L - Real.sinh (L - x) - Real.sinh x) := by
  have hd1 : iteratedDeriv 1 (sinhUpperSol lam L) =
      fun x ↦ lam * (Real.sinh L / 2 * (L - 2 * x) - Real.cosh (L - x) + Real.cosh x) :=
    funext fun x ↦ by
      rw [iteratedDeriv_one, sinhUpperSol_def]
      have hq : HasDerivAt (fun t ↦ Real.sinh L / 2 * (L * t - t ^ 2))
          (Real.sinh L / 2 * (L - 2 * x)) x :=
        (((hasDerivAt_id' x).const_mul L).sub (hasDerivAt_pow 2 x)).const_mul
          (Real.sinh L / 2) |>.congr_deriv (by push_cast; ring)
      have hs1 : HasDerivAt (fun t ↦ Real.sinh (L - t)) (-Real.cosh (L - x)) x :=
        (((hasDerivAt_const x L).sub (hasDerivAt_id' x)).sinh).congr_deriv
          (by dsimp only [Pi.sub_apply]; ring)
      exact ((hq.sub (((hasDerivAt_const x (Real.sinh L)).sub hs1).sub
        (Real.hasDerivAt_sinh x))).const_mul lam).congr_deriv (by ring) |>.deriv
  ext x; rw [iteratedDeriv_succ, hd1]
  have hq2 : HasDerivAt (fun t ↦ Real.sinh L / 2 * (L - 2 * t)) (-Real.sinh L) x :=
    (((hasDerivAt_const x L).sub ((hasDerivAt_id' x).const_mul 2)).const_mul
      (Real.sinh L / 2)).congr_deriv (by ring)
  have hc1 : HasDerivAt (fun t ↦ Real.cosh (L - t)) (-Real.sinh (L - x)) x :=
    (((hasDerivAt_const x L).sub (hasDerivAt_id' x)).cosh).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring)
  exact (((hq2.sub hc1).add (Real.hasDerivAt_cosh x)).const_mul lam).congr_deriv
    (by ring) |>.deriv

/-- Second derivative `(sinhUpperSol lam L)''(x) = -λ (sinh L - sinh(L - x) - sinh x)` on
`[0, L]` (`0 < L`). -/
theorem iteratedDerivWithin_two_sinhUpperSol {L : ℝ} (hL : 0 < L) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (sinhUpperSol lam L) (Icc 0 L) x =
      -lam * (Real.sinh L - Real.sinh (L - x) - Real.sinh x) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL (contDiff_sinhUpperSol lam L) hx,
    iteratedDeriv_two_sinhUpperSol_eq]

/-- Membership `sinhUpperSol lam L ∈ InDomainDK L` (`0 < L`) and concavity/nonnegativity on
`[0, L]` (`0 ≤ lam`). -/
theorem sinhUpperSol_properties {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) :
    InDomainDK L (sinhUpperSol lam L) ∧
      (∀ x ∈ Icc 0 L, 0 ≤ sinhUpperSol lam L x ∧
        iteratedDerivWithin 2 (sinhUpperSol lam L) (Icc 0 L) x ≤ 0) := by
  have hdk : InDomainDK L (sinhUpperSol lam L) := by
    refine inDomainDK_iff.mpr
      ⟨MemW41Icc.of_contDiffOn hL.le (contDiff_sinhUpperSol lam L).contDiffOn,
        isNavierBC_iff.mpr
          ⟨by simp [sinhUpperSol_apply],
           by rw [sinhUpperSol_apply, sub_self, Real.sinh_zero]; ring, ?_, ?_⟩⟩
    · rw [iteratedDerivWithin_two_sinhUpperSol hL lam (left_mem_Icc.mpr hL.le)]; simp
    · rw [iteratedDerivWithin_two_sinhUpperSol hL lam (right_mem_Icc.mpr hL.le)]; simp
  have hd2_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 (sinhUpperSol lam L) (Icc 0 L) x ≤ 0 :=
    fun x hx ↦ by
      rw [iteratedDerivWithin_two_sinhUpperSol hL lam hx]
      have hθ : Real.sinh L - Real.sinh (L - x) - Real.sinh x = melanTheta 1 L x := by
        rw [melanTheta_def]; simp
      rw [hθ]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (melanTheta_nonneg hx)
  refine ⟨hdk, fun x hx ↦ ⟨?_, hd2_np x hx⟩⟩
  rw [eq_green0Op_opK0 hL (hdk.inDomainD0 hL.le) hx, green0Op_apply]
  refine intervalIntegral.integral_nonneg hL.le fun s hs ↦
    mul_nonneg (green0_nonneg hL hx hs) ?_
  rw [opK0_apply]
  linarith [hd2_np s hs]

/-- Cubic-hyperbolic Navier upper-solution profile
`β(x) = λ ((L² - 6) x + 6 L sinh x / sinh L - x³)`. -/
def cubicSinhUpperSol (lam L x : ℝ) : ℝ :=
  lam * ((L ^ 2 - 6) * x + 6 * L * Real.sinh x / Real.sinh L - x ^ 3)

/-- Definitional unfolding of `cubicSinhUpperSol`. -/
theorem cubicSinhUpperSol_def (lam L : ℝ) :
    cubicSinhUpperSol lam L =
      fun x ↦ lam * ((L ^ 2 - 6) * x + 6 * L * Real.sinh x / Real.sinh L - x ^ 3) := by rfl

/-- Pointwise evaluation of `cubicSinhUpperSol`. -/
@[simp, grind =]
theorem cubicSinhUpperSol_apply (lam L x : ℝ) :
    cubicSinhUpperSol lam L x =
      lam * ((L ^ 2 - 6) * x + 6 * L * Real.sinh x / Real.sinh L - x ^ 3) := by rfl

/-- Smoothness of `cubicSinhUpperSol lam L` of arbitrary order on `ℝ`. -/
theorem contDiff_cubicSinhUpperSol (lam L : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (cubicSinhUpperSol lam L) := by
  rw [cubicSinhUpperSol_def]
  exact contDiff_const.mul
    (((contDiff_const.mul contDiff_id).add
      ((contDiff_const.mul Real.contDiff_sinh).div_const (Real.sinh L))).sub
      (contDiff_id.pow 3))

private lemma iteratedDeriv_two_cubicSinhUpperSol_eq (lam L : ℝ) :
    iteratedDeriv 2 (cubicSinhUpperSol lam L) =
      fun x ↦ 6 * lam * (L * Real.sinh x / Real.sinh L - x) := by
  have hd1 : iteratedDeriv 1 (cubicSinhUpperSol lam L) =
      fun x ↦ lam * ((L ^ 2 - 6) + 6 * L * Real.cosh x / Real.sinh L - 3 * x ^ 2) :=
    funext fun x ↦ by
      rw [iteratedDeriv_one, cubicSinhUpperSol_def]
      have h1 : HasDerivAt (fun t ↦ (L ^ 2 - 6) * t) (L ^ 2 - 6) x :=
        ((hasDerivAt_id' x).const_mul (L ^ 2 - 6)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t ↦ 6 * L * Real.sinh t / Real.sinh L)
          (6 * L * Real.cosh x / Real.sinh L) x :=
        (((Real.hasDerivAt_sinh x).const_mul (6 * L)).div_const (Real.sinh L))
      exact (((h1.add h2).sub (hasDerivAt_pow 3 x)).const_mul lam).congr_deriv
        (by push_cast; ring) |>.deriv
  ext x; rw [iteratedDeriv_succ, hd1]
  have h2 : HasDerivAt (fun t ↦ 6 * L * Real.cosh t / Real.sinh L)
      (6 * L * Real.sinh x / Real.sinh L) x :=
    (((Real.hasDerivAt_cosh x).const_mul (6 * L)).div_const (Real.sinh L))
  have h3 : HasDerivAt (fun t ↦ 3 * t ^ 2) (6 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by push_cast; ring)
  exact ((((hasDerivAt_const x (L ^ 2 - 6)).add h2).sub h3).const_mul lam).congr_deriv
    (by ring) |>.deriv

/-- Membership `cubicSinhUpperSol lam L ∈ InDomainDK L` (`0 < L`) and concavity/nonnegativity on
`[0, L]` (`0 ≤ lam`). -/
theorem cubicSinhUpperSol_properties {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) :
    InDomainDK L (cubicSinhUpperSol lam L) ∧
      (∀ x ∈ Icc 0 L, 0 ≤ cubicSinhUpperSol lam L x ∧
        iteratedDerivWithin 2 (cubicSinhUpperSol lam L) (Icc 0 L) x ≤ 0) := by
  have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hd2_on : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 (cubicSinhUpperSol lam L) (Icc 0 L) x =
      6 * lam * (L * Real.sinh x / Real.sinh L - x) := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL (contDiff_cubicSinhUpperSol lam L) hx,
      iteratedDeriv_two_cubicSinhUpperSol_eq]
  have hdk : InDomainDK L (cubicSinhUpperSol lam L) := by
    refine inDomainDK_iff.mpr
      ⟨MemW41Icc.of_contDiffOn hL.le (contDiff_cubicSinhUpperSol lam L).contDiffOn,
        isNavierBC_iff.mpr ⟨by simp [cubicSinhUpperSol_apply], ?_, ?_, ?_⟩⟩
    · rw [cubicSinhUpperSol_apply]; field_simp [hsh.ne']; ring
    · rw [hd2_on 0 (left_mem_Icc.mpr hL.le)]; simp
    · rw [hd2_on L (right_mem_Icc.mpr hL.le)]; field_simp [hsh.ne']; ring
  let g : ℝ → ℝ := fun x ↦ L * Real.sinh x - x * Real.sinh L
  have hg_smooth : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k g :=
    (contDiff_const.mul Real.contDiff_sinh).sub (contDiff_id.mul contDiff_const)
  have hg_d0 : InDomainD0 L g := inDomainD0_iff.mpr
    ⟨MemW21Icc.of_contDiffOn hL.le hg_smooth.contDiffOn, by simp [g], by simp [g]⟩
  have hg_d2 : ∀ s ∈ Icc 0 L, iteratedDerivWithin 2 g (Icc 0 L) s = L * Real.sinh s :=
    fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv_of_contDiff hL hg_smooth hs]
      have hg1 : iteratedDeriv 1 g = fun t ↦ L * Real.cosh t - Real.sinh L := funext fun t ↦ by
        rw [iteratedDeriv_one]
        exact (((Real.hasDerivAt_sinh t).const_mul L).sub
          (((hasDerivAt_id' t).mul_const (Real.sinh L)).congr_deriv (one_mul _))).deriv
      rw [iteratedDeriv_succ, hg1]
      exact (((Real.hasDerivAt_cosh s).const_mul L).sub (hasDerivAt_const s (Real.sinh L))).deriv
        |>.trans (sub_zero _)
  have hg_np : ∀ x ∈ Icc 0 L, g x ≤ 0 := fun x hx ↦ by
    rw [← neg_nonneg, eq_green0Op_opK0 hL hg_d0 hx, green0Op_apply, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hL.le fun s hs ↦ ?_
    rw [opK0_apply, hg_d2 s hs, mul_neg, neg_neg]
    exact mul_nonneg (green0_nonneg hL hx hs) (mul_nonneg hL.le (Real.sinh_nonneg_iff.mpr hs.1))
  have hd2_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 (cubicSinhUpperSol lam L) (Icc 0 L) x ≤ 0 :=
    fun x hx ↦ by
      rw [hd2_on x hx]
      have hsub : L * Real.sinh x / Real.sinh L - x ≤ 0 := by
        have hgx := hg_np x hx
        dsimp only [g] at hgx
        rw [sub_nonpos, div_le_iff₀ hsh]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
  refine ⟨hdk, fun x hx ↦ ⟨?_, hd2_np x hx⟩⟩
  rw [eq_green0Op_opK0 hL (hdk.inDomainD0 hL.le) hx, green0Op_apply]
  refine intervalIntegral.integral_nonneg hL.le fun s hs ↦
    mul_nonneg (green0_nonneg hL hx hs) ?_
  rw [opK0_apply]
  linarith [hd2_np s hs]

/-- **Universal `c < 80 / L⁵` necessary condition across all nonnegative concave upper profiles**:
for ANY `β ∈ C²[0, L]` satisfying `0 ≤ β(x)` and `β''(x) ≤ 0` on `[0, L]`, if `0 < a`, `0 ≤ b`,
`0 < L`, `a + b ∫₀^L β ≤ M`, `c - b inf_{[0, L]} β'' ≤ N`, and
`N ≤ (4 M / L³) σ(√M L)`, then necessarily `c < 80 / L⁵`. -/
theorem remark_6_3_universal_paramC_lt {a b c M N L : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hL : 0 < L) {β : ℝ → ℝ} (hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L))
    (hβ_ord : ∀ x ∈ Icc 0 L, 0 ≤ β x ∧ iteratedDerivWithin 2 β (Icc 0 L) x ≤ 0)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hsigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) :
    c < 80 / L ^ 5 := by
  have hI_nn : 0 ≤ ∫ x in 0..L, β x :=
    intervalIntegral.integral_nonneg hL.le fun x hx ↦ (hβ_ord x hx).1
  have hM_pos : 0 < M := by linarith [mul_nonneg hb hI_nn]
  have hsInf_np : sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ 0 := by
    have hd2_cont := hβ_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
    have hbdd : BddBelow (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) :=
      (isCompact_Icc.image_of_continuousOn hd2_cont).bddBelow
    have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
    exact (csInf_le hbdd ⟨0, h0_mem, rfl⟩).trans (hβ_ord 0 h0_mem).2
  have hc_le_N : c ≤ N := by
    have hbs : b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb hsInf_np
    linarith
  exact (hc_le_N.trans hsigma).trans_lt (four_mul_div_cube_melanSigma_lt hM_pos hL)

/-- On `example61Bridge`, no nonnegative concave profile `β ∈ C²[0, 150]` of any shape can satisfy
the monotone-iteration shift bounds and hyperbolic maximum-principle condition. -/
theorem example61Bridge_no_concave_upperSol_sigma :
    ¬ ∃ (β : ℝ → ℝ) (M N : ℝ),
        ContDiffOn ℝ 2 β (Icc 0 example61Bridge.L) ∧
        (∀ x ∈ Icc 0 example61Bridge.L,
          0 ≤ β x ∧ iteratedDerivWithin 2 β (Icc 0 example61Bridge.L) x ≤ 0) ∧
        example61Bridge.paramA +
            example61Bridge.paramB * (∫ x in 0..example61Bridge.L, β x) ≤ M ∧
        example61Bridge.paramC -
            example61Bridge.paramB *
              sInf (iteratedDerivWithin 2 β (Icc 0 example61Bridge.L) ''
                Icc 0 example61Bridge.L) ≤ N ∧
        N ≤ 4 * M / example61Bridge.L ^ 3 * melanSigma (√M * example61Bridge.L) := by
  rintro ⟨β, M, N, hβ_c2, hβ_ord, hM_bd, hN_bd, hsig⟩
  have hlt := remark_6_3_universal_paramC_lt example61Bridge.paramA_pos
    example61Bridge.paramB_pos.le example61Bridge.hL hβ_c2 hβ_ord hM_bd hN_bd hsig
  have hgt : 80 / example61Bridge.L ^ 5 < example61Bridge.paramC := by
    rw [SuspensionBridge.paramC_def]
    simp only [example61Bridge_L, example61Bridge_EI, example61Bridge_H, example61Bridge_q,
      example61Bridge_Ec, example61Bridge_Ac, example61Bridge_Lc]
    norm_num
  linarith

/-- On `example63Bridge`, no nonnegative concave profile `β ∈ C²[0, 460]` of any shape can satisfy
the monotone-iteration shift bounds and hyperbolic maximum-principle condition. -/
theorem example63Bridge_no_concave_upperSol_sigma :
    ¬ ∃ (β : ℝ → ℝ) (M N : ℝ),
        ContDiffOn ℝ 2 β (Icc 0 example63Bridge.L) ∧
        (∀ x ∈ Icc 0 example63Bridge.L,
          0 ≤ β x ∧ iteratedDerivWithin 2 β (Icc 0 example63Bridge.L) x ≤ 0) ∧
        example63Bridge.paramA +
            example63Bridge.paramB * (∫ x in 0..example63Bridge.L, β x) ≤ M ∧
        example63Bridge.paramC -
            example63Bridge.paramB *
              sInf (iteratedDerivWithin 2 β (Icc 0 example63Bridge.L) ''
                Icc 0 example63Bridge.L) ≤ N ∧
        N ≤ 4 * M / example63Bridge.L ^ 3 * melanSigma (√M * example63Bridge.L) := by
  rintro ⟨β, M, N, hβ_c2, hβ_ord, hM_bd, hN_bd, hsig⟩
  have hlt := remark_6_3_universal_paramC_lt example63Bridge.paramA_pos
    example63Bridge.paramB_pos.le example63Bridge.hL hβ_c2 hβ_ord hM_bd hN_bd hsig
  have hgt : 80 / example63Bridge.L ^ 5 < example63Bridge.paramC := by
    rw [SuspensionBridge.paramC_def]
    simp only [example63Bridge_L, example63Bridge_EI, example63Bridge_H, example63Bridge_q,
      example63Bridge_Ec, example63Bridge_Ac, example63Bridge_Lc]
    norm_num
  linarith

end AlternativeProfilesAndUniversalBound

/-! ### Complete Convergence Instantiation on the Shortened Waal River Bridge (`example62Bridge`) -/

section Example62Convergence

/-- For every integrable nontrivial nonnegative live load `p` on `[0, 100]` bounded a.e. by
`example62Bridge.liveLoadBound`, the shortened Waal River bridge (`example62Bridge`) admits a
unique classical Melan solution `w` in `[0, sin(π x / 100)]`, strictly positive and strictly
concave on `(0, 100)`, to which `{α_n}`, `{β_n}`, and `{u_n}` converge uniformly on `[0, 100]`. -/
theorem example_6_2_any_admissible_load_convergence {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 example62Bridge.L))
    (hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 example62Bridge.L), 0 ≤ p x)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 example62Bridge.L)] 0))
    (hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 example62Bridge.L),
      p x ≤ example62Bridge.liveLoadBound x) :
    let pNorm := fun x ↦ p x / example62Bridge.EI
    let β := sinUpperSol example62Bridge.deckAmplitude example62Bridge.L
    let w := melanMinSol example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
      example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm 0
    IsClassicalMelanSol example62Bridge p w ∧
      InOrderSector example62Bridge.L 0 β w ∧
      (∀ x ∈ Ioo 0 example62Bridge.L,
        0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 example62Bridge.L) x < 0) ∧
      (∀ v, IsClassicalMelanSol example62Bridge p v → InOrderSector example62Bridge.L 0 β v →
        EqOn v w (Icc 0 example62Bridge.L)) ∧
      TendstoUniformlyOn
        (melanLowerSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
          example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm 0)
        w atTop (Icc 0 example62Bridge.L) ∧
      TendstoUniformlyOn
        (melanUpperSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
          example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm β)
        w atTop (Icc 0 example62Bridge.L) := by
  intro pNorm β w
  have hn_mem : example62Bridge.n ∈ Icc (1 / 14 : ℝ) (1 / 5) := by
    rw [example62Bridge_n]; constructor <;> norm_num
  exact remark_6_1_practical_bridge_convergence example62Bridge hn_mem
    example62Bridge_satisfies_sigma_cond hp hp_nn hp_ne hp_ub

/-- Under the uniform `200` kN/m live load on `example62Bridge`, the monotone iterative sequences
`{α_n}` and `{β_n}` converge uniformly on `[0, 100]` with contraction rate `ρ < 1` to the unique
strictly positive classical Melan solution `w` in `[0, sin(π x / 100)]`, bracketed on `(0, 100)`
for every `n ≥ 1` by `0 < example62LowerOne x ≤ α_n(x) ≤ w(x) ≤ β_n(x) ≤ example62UpperOne x`. -/
theorem example_6_2_load200_convergence :
    let pNorm : ℝ → ℝ := fun _ ↦ 200 / example62Bridge.EI
    let β := sinUpperSol example62Bridge.deckAmplitude example62Bridge.L
    let w := melanMinSol example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
      example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm 0
    let ρ := melanContractionRho example62Bridge.paramA example62Bridge.paramB
      example62Bridge.paramC example62Bridge.paramM example62Bridge.paramN example62Bridge.L 0
    IsClassicalMelanSol example62Bridge (fun _ ↦ 200) w ∧
      InOrderSector example62Bridge.L 0 β w ∧
      (∀ x ∈ Ioo (0 : ℝ) 100, 0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 100) x < 0) ∧
      (∀ v, IsClassicalMelanSol example62Bridge (fun _ ↦ 200) v →
        InOrderSector example62Bridge.L 0 β v → EqOn v w (Icc 0 100)) ∧
      ρ < 1 ∧
      TendstoUniformlyOn
        (melanLowerSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
          example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm 0)
        w atTop (Icc 0 100) ∧
      TendstoUniformlyOn
        (melanUpperSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
          example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm β)
        w atTop (Icc 0 100) ∧
      (∀ n, 1 ≤ n → ∀ x ∈ Ioo (0 : ℝ) 100,
        0 < example62LowerOne x ∧
        example62LowerOne x ≤
          melanLowerSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
            example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm 0 n x ∧
        melanLowerSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
            example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm 0 n x ≤ w x ∧
        w x ≤
          melanUpperSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
            example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm β n x ∧
        melanUpperSeq example62Bridge.paramA example62Bridge.paramB example62Bridge.paramC
            example62Bridge.paramM example62Bridge.paramN example62Bridge.L pNorm β n x ≤
          example62UpperOne x) := by
  intro pNorm β w ρ
  have hp_int : IntegrableOn (fun _ : ℝ ↦ (200 : ℝ)) (Icc 0 example62Bridge.L) :=
    continuousOn_const.integrableOn_Icc
  have hp_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 example62Bridge.L), 0 ≤ (200 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hp_ne : ¬ ((fun _ : ℝ ↦ (200 : ℝ)) =ᵐ[volume.restrict (Ioo 0 example62Bridge.L)] 0) := by
    rw [not_ae_eq_zero_iff_integral_pos example62Bridge.hL hp_int hp_nn,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, example62Bridge_L]
    norm_num
  have hp_ub : ∀ᵐ x ∂volume.restrict (Ioo 0 example62Bridge.L),
      (200 : ℝ) ≤ example62Bridge.liveLoadBound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact example62Bridge_load_200_le x (Ioo_subset_Icc_self hx)
  have hsig612 := example62Bridge.sigma_cond_iff_6_12.mp example62Bridge_satisfies_sigma_cond
  have h61n := theorem_6_1_bridge_unique_nonneg_sol example62Bridge hp_int hp_nn hp_ub
    example62Bridge_sag_ge hsig612
  dsimp only at h61n
  obtain ⟨hα, hβ, hw_cl, hw_sec, -, hw_uniq, hρ_lt, hlow_c, hup_c, -⟩ := h61n
  have h61p := theorem_6_1_bridge_unique_positive_sol example62Bridge hp_int hp_nn hp_ne hp_ub
    example62Bridge_sag_ge hsig612
  dsimp only at h61p
  have hpos := h61p.2.2.2.2.1
  have hM_bd : example62Bridge.paramA +
      example62Bridge.paramB * (∫ x in 0..example62Bridge.L, β x) ≤ example62Bridge.paramM := by
    rw [sinusoidal_paramM_eq example62Bridge.hL, ← example62Bridge.paramM_eq_sinusoidal]
  have hN_bd : example62Bridge.paramC -
      example62Bridge.paramB *
        sInf (iteratedDerivWithin 2 β (Icc 0 example62Bridge.L) '' Icc 0 example62Bridge.L) ≤
      example62Bridge.paramN := by
    rw [sinusoidal_paramN_eq example62Bridge.deckAmplitude_pos.le example62Bridge.hL,
      ← example62Bridge.paramN_eq_sinusoidal]
  have hord : ∀ z ∈ Icc 0 example62Bridge.L, (0 : ℝ → ℝ) z ≤ β z ∧
      iteratedDerivWithin 2 β (Icc 0 example62Bridge.L) z ≤
        iteratedDerivWithin 2 (0 : ℝ → ℝ) (Icc 0 example62Bridge.L) z :=
    fun z hz ↦ ⟨(sinUpperSol_order_zero example62Bridge.deckAmplitude_pos.le
        example62Bridge.hL z hz).2.1,
      (sinUpperSol_order_zero example62Bridge.deckAmplitude_pos.le
        example62Bridge.hL z hz).2.2.1⟩
  obtain ⟨-, -, hlow_mono, hup_anti, -⟩ := melanLowerUpperSeq_monotone
    example62Bridge.paramB_pos.le example62Bridge.hL example62Bridge.paramM_pos
    example62Bridge.paramN_pos example62Bridge_satisfies_sigma_cond
    (hp_int.div_const example62Bridge.EI) hα hβ hM_bd hN_bd hord
  have hw_norm : IsMelanNormalizedSol example62Bridge.paramA example62Bridge.paramB
      example62Bridge.paramC example62Bridge.L pNorm w :=
    (isClassicalMelanSol_iff_isMelanNormalizedSol example62Bridge _ w).mp hw_cl
  refine ⟨hw_cl, hw_sec,
    by rw [← example62Bridge_L]; exact hpos,
    fun v hv_cl hv_sec ↦ by rw [← example62Bridge_L]; exact hw_uniq v hv_cl hv_sec,
    hρ_lt,
    by rw [← example62Bridge_L]; exact hlow_c,
    by rw [← example62Bridge_L]; exact hup_c,
    fun n hn x hx ↦ ?_⟩
  have hxL : x ∈ Icc 0 example62Bridge.L := by
    simpa only [example62Bridge_L] using Ioo_subset_Icc_self hx
  have hsand := melanLowerUpperSeq_sandwich_of_sol example62Bridge.paramB_pos.le
    example62Bridge.hL example62Bridge.paramM_pos example62Bridge.paramN_pos
    example62Bridge_satisfies_sigma_cond (hp_int.div_const example62Bridge.EI)
    hα hβ hM_bd hN_bd hord hw_norm hw_sec n hxL
  exact ⟨(example62_first_iterates_strict_order hx).1,
    by simpa only [example62LowerOne_def] using (hlow_mono hn x hxL).1,
    hsand.1, hsand.2.1,
    by simpa only [example62UpperOne_def] using (hup_anti hn x hxL).1⟩

end Example62Convergence

end Papers.arxiv_2512_24915

end
