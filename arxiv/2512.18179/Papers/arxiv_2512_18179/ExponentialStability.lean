module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18179.MultiplierEstimate
public import Papers.arxiv_2512_18179.ObservabilityEstimate

import PaperLib.Analysis.ODE.KomornikDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform Exponential Energy Stability for the Delayed Degenerate Beam (Theorem 2)

Proof of uniform exponential decay of the energy functional `beamEnergy` (`eq:39`) along both
classical and general mild solutions of the delayed degenerate Euler–Bernoulli beam system
(`Theorem 2`, `eq:119`–`eq:123` of `arXiv:2512.18179v1`) under standard Lean axioms.

Combining Lemma 2 (`integral_beamEnergy_le_lyapunovL`) with Lemma 3
(`observability_estimate_of_isClassicalSolution`) at the canonical choice
`δ_tilde = canonicalTildeDelta` (`eq:121`) yields Komornik's linear tail-integral estimate
`∫ r in s..T, E(U r) ≤ M_{κ_b,κ_r} E(U s)` for every classical solution (`eq:122`). Extending this
estimate to every initial datum `U₀ ∈ ℋ` via density of `D(𝔸)` (`dense_beamOperatorDomain`),
semigroup contraction (`norm_beamOrbit_sub_le`), and dominated convergence, `ODE.KomornikDecay`
gives the uniform decay `E(U t) ≤ E(U 0) exp(1 - t / M_{κ_b,κ_r})` (`eq:119`), tail-integral decay,
`L¹([0, ∞))` integrability, and `E(U t) → 0` as `t → +∞`, together with `(WD)`/`(SD)`
specializations and joint non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2512_18179.canonicalDecayConstM`,
  `Papers.arxiv_2512_18179.canonicalDecayConstM_pos`
* `Papers.arxiv_2512_18179.integral_beamEnergy_le_decayConstM_of_isClassicalSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_exp_decay_of_isClassicalSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_tail_integral_decay_of_isClassicalSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_tendsto_zero_of_isClassicalSolution`
* `Papers.arxiv_2512_18179.integral_beamEnergy_le_decayConstM_of_beamOrbit`,
  `Papers.arxiv_2512_18179.integral_beamEnergy_le_decayConstM_of_isMildSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_exp_decay_of_beamOrbit`,
  `Papers.arxiv_2512_18179.beamEnergy_exp_decay_of_isMildSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_tail_integral_decay_of_isMildSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_integrableOn_Ici_of_isMildSolution`,
  `Papers.arxiv_2512_18179.beamEnergy_tendsto_zero_of_isMildSolution`
* `Papers.arxiv_2512_18179.beam_theorem2`,
  `Papers.arxiv_2512_18179.beam_theorem2_of_isWeaklyDegenerate`,
  `Papers.arxiv_2512_18179.beam_theorem2_of_isStronglyDegenerate`,
  `Papers.arxiv_2512_18179.beam_theorem2_nonvacuous_wd`,
  `Papers.arxiv_2512_18179.beam_theorem2_nonvacuous_sd`

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:120`–`eq:123` (lines 1700–1798): `canonicalDecayConstM`,
  `integral_beamEnergy_le_decayConstM_of_isClassicalSolution`.
* Theorem 2 (`\label{th2}`, `eq:119`, lines 1683–1801):
  `beamEnergy_exp_decay_of_isClassicalSolution`, `beamEnergy_exp_decay_of_isMildSolution`,
  `beam_theorem2`, `beam_theorem2_of_isWeaklyDegenerate`, `beam_theorem2_of_isStronglyDegenerate`.

## Formalization Notes

* Theorem 2 (`\label{th2}`, `eq:119`–`eq:123`) holds verbatim with unmodified `M_{κ_b,κ_r}` because
  Lemma 2 (`integral_beamEnergy_le_lyapunovL`) absorbs the boundary term omitted between `eq:90` and
  `eq:69` into unmodified `C₀` (`lyapunovBoundaryConstC0`) for sufficiently small `ε > 0`
  (`canonicalLyapunovEps`). Under `IsDegenerateWeight σ`, the stabilization threshold
  `upsilonConst σ q₀ q₂ < 2` (`eq:49`, `a2.tex:810`) is equivalent to `q₂ / q₀ < 2`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace TauCeti.Semigroups intervalIntegral
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical Decay Constant and Classical-Solution Komornik Bounds (`eq:120`–`eq:123`) -/

/-- Canonical Komornik decay rate constant `M_{κ_b,κ_r}` (`eq:123`) evaluated at the canonical
midpoint parameter `ε = canonicalLyapunovEps`. -/
def canonicalDecayConstM (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ : ℝ) : ℝ :=
  decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ
    (canonicalLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ)

/-- Definitional formula for `canonicalDecayConstM`. -/
theorem canonicalDecayConstM_def :
    canonicalDecayConstM = fun σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ↦
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ
        (canonicalLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ) := by rfl

/-- Evaluation formula for `canonicalDecayConstM`. -/
@[simp, grind =] theorem canonicalDecayConstM_apply
    (σ : ℝ → ℝ) (q : W1Inf) (q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ : ℝ) :
    canonicalDecayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ =
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ
        (canonicalLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ) := by rfl

/-- Strict positivity of `canonicalDecayConstM`. -/
theorem canonicalDecayConstM_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf}
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ} (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    0 < canonicalDecayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ :=
  decayConstM_pos hσ hq hratio hκb hκr hg (canonicalLyapunovEps_pos hσ hq hg)

section Stability

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ
local notation "𝔸" => beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ

/-- **Komornik integral observability bound along classical solutions (`eq:120`–`eq:122`)**:
for every `0 ≤ r ≤ T` and admissible `ε`, `∫ t in r..T, E(U t) ≤ M_{κ_b,κ_r}(ε) E(U r)`. -/
theorem integral_beamEnergy_le_decayConstM_of_isClassicalSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsClassicalSolution 𝔸 U₀ U)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    ∫ t in r..T, beamEnergy (U t) ≤
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε * beamEnergy (U r) := by
  have hL := integral_beamEnergy_le_lyapunovL hratio hg hε hsol hr hrT
  have hδt := canonicalTildeDelta_pos hσ hq hratio κ_b κ_r τ
  have hobs := observability_estimate_of_isClassicalSolution hκb_pos hκr_pos hg hδt hsol hr hrT
  have hsub : uIcc r T ⊆ Ici 0 := by
    rw [uIcc_of_le hrT]
    exact fun _ hx ↦ hr.trans hx.1
  have hU_uIcc : ContinuousOn U (uIcc r T) := hsol.continuousOn.mono hsub
  have hu1_int : IntervalIntegrable (fun t ↦ (U t).u.evalOneL ^ 2) volume r T := by
    have hc : ContinuousOn (fun t ↦ (U t).u.evalOneL) (uIcc r T) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply]
        using (DegenerateH2Clamped.evalOneL.comp
          BeamEnergySpace.uL).continuous.comp_continuousOn hU_uIcc
    exact (hc.pow 2).intervalIntegrable
  have hux1_int : IntervalIntegrable (fun t ↦ (U t).u.derivOneL ^ 2) volume r T := by
    have hc : ContinuousOn (fun t ↦ (U t).u.derivOneL) (uIcc r T) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply]
        using (DegenerateH2Clamped.derivOneL.comp
          BeamEnergySpace.uL).continuous.comp_continuousOn hU_uIcc
    exact (hc.pow 2).intervalIntegrable
  rw [← intervalIntegral.integral_add hu1_int hux1_int] at hL
  have hC0_nn : 0 ≤ ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r :=
    mul_nonneg hε.eps_pos.le (lyapunovBoundaryConstC0_pos hσ hq κ_b κ_r).le
  have hest :
      ε * bulkDecayRate σ q₀ q₂ τ * (∫ t in r..T, beamEnergy (U t)) ≤
        lyapunovL ε (U r) - lyapunovL ε (U T) +
          2 * ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
            (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ * (∫ t in r..T, beamEnergy (U t)) +
              obsConstC3 σ q₀ κ_b κ_r * (beamEnergy (U T) + beamEnergy (U r)) +
              obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ
                (canonicalTildeDelta σ q q₀ q₂ κ_b κ_r τ) *
                (beamEnergy (U r) - beamEnergy (U T))) := by
    have hmul := mul_le_mul_of_nonneg_left hobs hC0_nn
    linarith
  exact integral_energy_le_decayConstM_mul hσ hq hratio hκb_pos hκr_pos hg
    (beamEnergy_nonneg (U T)) (beamEnergy_antitoneOn_of_isClassicalSolution hg hsol hr
      (hr.trans hrT) hrT)
    hε.theta1Const_pos.le (lyapunovL_equiv hε.eps_pos.le (U T)).1
    (lyapunovL_equiv hε.eps_pos.le (U r)).2 hε.eps_pos hest

/-- Pointwise exponential energy decay along every classical solution of `beamOperator` for all
`t ≥ 0` (`eq:119`). -/
theorem beamEnergy_exp_decay_of_isClassicalSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsClassicalSolution 𝔸 U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    beamEnergy (U t) ≤
      beamEnergy U₀ * Real.exp (1 - t / decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε) := by
  have hdec := ODE.komornik_exp_decay_zero_of_integral_le
    (fun s _ ↦ beamEnergy_nonneg (U s))
    (beamEnergy_antitoneOn_of_isClassicalSolution hg hsol)
    (decayConstM_pos hσ hq hratio hκb_pos hκr_pos hg hε.eps_pos)
    (fun s T hs hT ↦
      integral_beamEnergy_le_decayConstM_of_isClassicalSolution hratio hκb_pos hκr_pos hg hε hsol
        hs hT)
    ht
  rwa [beam_classicalSolution_apply_zero hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hsol]
    at hdec

/-- Tail-integral exponential energy decay along every classical solution of `beamOperator` on
`[s, T]` for `0 ≤ s ≤ T`. -/
theorem beamEnergy_tail_integral_decay_of_isClassicalSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsClassicalSolution 𝔸 U₀ U)
    {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
    ∫ r in s..T, beamEnergy (U r) ≤
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε * beamEnergy U₀ *
        Real.exp (-s / decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε) := by
  have hdec := ODE.integral_le_mul_exp_of_antitoneOn_integral_le
    (beamEnergy_antitoneOn_of_isClassicalSolution hg hsol)
    (decayConstM_pos hσ hq hratio hκb_pos hκr_pos hg hε.eps_pos)
    (fun _ _ hu hT' ↦
      integral_beamEnergy_le_decayConstM_of_isClassicalSolution hratio hκb_pos hκr_pos hg hε hsol
        hu hT')
    hs hT
  simpa only [sub_zero,
    beam_classicalSolution_apply_zero hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hsol] using hdec

/-- Asymptotic vanishing `E(U t) → 0` as `t → +∞` along every classical solution. -/
theorem beamEnergy_tendsto_zero_of_isClassicalSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsClassicalSolution 𝔸 U₀ U) :
    Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) :=
  ODE.tendsto_atTop_zero_of_komornik
    (fun s _ ↦ beamEnergy_nonneg (U s))
    (beamEnergy_antitoneOn_of_isClassicalSolution hg hsol)
    (decayConstM_pos hσ hq hratio hκb_pos hκr_pos hg hε.eps_pos)
    (fun _ _ hs hT ↦
      integral_beamEnergy_le_decayConstM_of_isClassicalSolution hratio hκb_pos hκr_pos hg hε hsol
        hs hT)

/-! ### 2. Density Extension to All Semigroup Orbits and Mild Solutions -/

private lemma exists_seq_domain_tendsto_and_norm_le
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) (U₀ : ℋ) :
    ∃ V : ℕ → ℋ, (∀ n : ℕ, V n ∈ (𝔸).domain) ∧ Tendsto V atTop (𝓝 U₀) ∧
      ∀ n : ℕ, ‖V n‖ ≤ ‖U₀‖ + 1 := by
  have hcl : U₀ ∈ closure ((𝔸).domain : Set ℋ) := by
    rw [(dense_beamOperatorDomain (hσ := hσ) (q := q) (hq := hq) (κ_r := κ_r) (κ_v := κ_v)
      (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d) (γ := γ) (τ := τ) (hκb := hκb) (hκr := hκr)
      (hγ := hγ) (hτ := hτ) hg).closure_eq]
    trivial
  obtain ⟨W, hW_mem, hW_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hW_tend 1 zero_lt_one
  refine ⟨fun n ↦ W (n + N), fun n ↦ hW_mem (n + N),
    hW_tend.comp (tendsto_add_atTop_nat N), fun n ↦ ?_⟩
  have hdist : ‖W (n + N) - U₀‖ < 1 := by
    simpa only [dist_eq_norm] using hN (n + N) (Nat.le_add_left N n)
  have htri := norm_le_norm_sub_add (W (n + N)) U₀
  linarith

/-- **Komornik integral observability bound for every semigroup orbit `U₀ ∈ ℋ`**, obtained by
approximating `U₀` in the dense domain `D(𝔸)` and passing to the limit via semigroup
contraction and dominated convergence. -/
theorem integral_beamEnergy_le_decayConstM_of_beamOrbit
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    (U₀ : ℋ) {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    ∫ t in r..T, beamEnergy (beamOrbit hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg U₀ t) ≤
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε *
        beamEnergy (beamOrbit hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg U₀ r) := by
  obtain ⟨V, hV_dom, hV_tend, hV_bd⟩ := exists_seq_domain_tendsto_and_norm_le hg U₀
  let orb : ℋ → ℝ → ℋ := beamOrbit hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg
  let M : ℝ := decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε
  let F : ℕ → ℝ → ℝ := fun n t ↦ beamEnergy (orb (V n) t)
  let f : ℝ → ℝ := fun t ↦ beamEnergy (orb U₀ t)
  have hF_le : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ ≤ (‖U₀‖ + 1) ^ 2 / 2 := fun n t ↦ by
    have hnn : 0 ≤ F n t := beamEnergy_nonneg _
    rw [Real.norm_of_nonneg hnn]
    dsimp only [F]
    rw [beamEnergy_apply]
    have hnorm : ‖orb (V n) t‖ ≤ ‖U₀‖ + 1 :=
      (norm_beamOrbit_le hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg (V n) t).trans
        (hV_bd n)
    have hsq : ‖orb (V n) t‖ ^ 2 ≤ (‖U₀‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  have hlim_pt : ∀ t : ℝ, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)) := fun t ↦ by
    have horb_tend : Tendsto (fun n ↦ orb (V n) t) atTop (𝓝 (orb U₀ t)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          (tendsto_iff_dist_tendsto_zero.mp hV_tend)
      simpa only [dist_eq_norm] using
        norm_beamOrbit_sub_le hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg (V n) U₀ t
    exact (continuous_beamEnergy.continuousAt.tendsto).comp horb_tend
  have hL_tend : Tendsto (fun n ↦ ∫ t in r..T, F n t) atTop (𝓝 (∫ t in r..T, f t)) := by
    simp only [intervalIntegral.integral_of_le hrT]
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (‖U₀‖ + 1) ^ 2 / 2)
      (fun n ↦ (continuous_beamEnergy.comp
        (beamOrbit_continuous hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg
          (V n))).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ Filter.Eventually.of_forall (hF_le n))
      (Filter.Eventually.of_forall hlim_pt)
  have hR_tend : Tendsto (fun n ↦ M * F n r) atTop (𝓝 (M * f r)) :=
    tendsto_const_nhds.mul (hlim_pt r)
  have hbound : ∀ n : ℕ, ∫ t in r..T, F n t ≤ M * F n r := fun n ↦
    integral_beamEnergy_le_decayConstM_of_isClassicalSolution hratio hκb_pos hκr_pos hg hε
      (beam_isClassicalSolution_realOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg
        (hV_dom n))
      hr hrT
  exact le_of_tendsto_of_tendsto' hL_tend hR_tend hbound

/-- **Komornik integral observability bound for every mild solution `U` (`U₀ ∈ ℋ`)**:
for every `0 ≤ r ≤ T` and admissible `ε`, `∫ t in r..T, E(U t) ≤ M_{κ_b,κ_r}(ε) E(U r)`. -/
theorem integral_beamEnergy_le_decayConstM_of_isMildSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsMildSolution 𝔸 U₀ U)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    ∫ t in r..T, beamEnergy (U t) ≤
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε * beamEnergy (U r) := by
  have hint_eq :
      ∫ t in r..T, beamEnergy (U t) =
        ∫ t in r..T, beamEnergy
          (beamOrbit hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg U₀ t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hrT] at ht
    rw [beam_mildSolution_eq_realOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg hsol
      (hr.trans ht.1)]
  rw [hint_eq, beam_mildSolution_eq_realOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg
    hsol hr]
  exact integral_beamEnergy_le_decayConstM_of_beamOrbit hratio hκb_pos hκr_pos hg hε U₀ hr hrT

/-- Pointwise exponential energy decay along every semigroup orbit `beamOrbit ... U₀` for all
`t ≥ 0` (`eq:119`). -/
theorem beamEnergy_exp_decay_of_beamOrbit
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    (U₀ : ℋ) {t : ℝ} (ht : 0 ≤ t) :
    beamEnergy (beamOrbit hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg U₀ t) ≤
      beamEnergy U₀ * Real.exp (1 - t / decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε) := by
  have hmild := beam_isMildSolution_realOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg U₀
  have hdec := ODE.komornik_exp_decay_zero_of_integral_le
    (fun s _ ↦ beamEnergy_nonneg _)
    (beamEnergy_antitoneOn_of_isMildSolution hg hmild)
    (decayConstM_pos hσ hq hratio hκb_pos hκr_pos hg hε.eps_pos)
    (fun s T hs hT ↦
      integral_beamEnergy_le_decayConstM_of_beamOrbit hratio hκb_pos hκr_pos hg hε U₀ hs hT)
    ht
  rwa [beamOrbit_zero] at hdec

/-- Pointwise exponential energy decay along every mild solution `U` for all `t ≥ 0` (`eq:119`). -/
theorem beamEnergy_exp_decay_of_isMildSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsMildSolution 𝔸 U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    beamEnergy (U t) ≤
      beamEnergy (U 0) * Real.exp (1 - t / decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε) := by
  rw [beam_mildSolution_eq_realOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg hsol ht,
    beam_mildSolution_apply_zero hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hsol]
  exact beamEnergy_exp_decay_of_beamOrbit hratio hκb_pos hκr_pos hg hε U₀ ht

/-- Tail-integral exponential energy decay along every mild solution `U` on `[s, T]` for
`0 ≤ s ≤ T`. -/
theorem beamEnergy_tail_integral_decay_of_isMildSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsMildSolution 𝔸 U₀ U)
    {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
    ∫ r in s..T, beamEnergy (U r) ≤
      decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε * beamEnergy (U 0) *
        Real.exp (-s / decayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ε) := by
  have hdec := ODE.integral_le_mul_exp_of_antitoneOn_integral_le
    (beamEnergy_antitoneOn_of_isMildSolution hg hsol)
    (decayConstM_pos hσ hq hratio hκb_pos hκr_pos hg hε.eps_pos)
    (fun _ _ hu hT' ↦
      integral_beamEnergy_le_decayConstM_of_isMildSolution hratio hκb_pos hκr_pos hg hε hsol hu hT')
    hs hT
  simpa only [sub_zero] using hdec

/-- Global `L¹([0, ∞))` integrability of `t ↦ beamEnergy (U t)` along every mild solution `U`. -/
theorem beamEnergy_integrableOn_Ici_of_isMildSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsMildSolution 𝔸 U₀ U) :
    IntegrableOn (fun t ↦ beamEnergy (U t)) (Ici 0) volume :=
  ODE.integrableOn_Ici_of_komornik
    (fun s _ ↦ beamEnergy_nonneg (U s))
    (beamEnergy_antitoneOn_of_isMildSolution hg hsol)
    (fun _ _ hs hT ↦
      integral_beamEnergy_le_decayConstM_of_isMildSolution hratio hκb_pos hκr_pos hg hε hsol hs hT)

/-- Asymptotic vanishing `E(U t) → 0` as `t → +∞` along every mild solution `U`. -/
theorem beamEnergy_tendsto_zero_of_isMildSolution
    (hratio : q₂ / q₀ < 2) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε)
    {U₀ : ℋ} {U : ℝ → ℋ} (hsol : IsMildSolution 𝔸 U₀ U) :
    Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) :=
  ODE.tendsto_atTop_zero_of_komornik
    (fun s _ ↦ beamEnergy_nonneg (U s))
    (beamEnergy_antitoneOn_of_isMildSolution hg hsol)
    (decayConstM_pos hσ hq hratio hκb_pos hκr_pos hg hε.eps_pos)
    (fun _ _ hs hT ↦
      integral_beamEnergy_le_decayConstM_of_isMildSolution hratio hκb_pos hκr_pos hg hε hsol hs hT)

end Stability

/-! ### 3. Theorem 2, Weak/Strong Specializations, and Non-Vacuity Witnesses -/

/-- **Theorem 2 (`\label{th2}`, `eq:119`–`eq:123`, `a2.tex:1683–1801`)**: under `(WD)` or `(SD)`,
axial-force hypotheses (`eq:5`, `eq:49`: `Υ_{σ,q} < 2 ↔ q₂ / q₀ < 2`), positive boundary stiffness
gains `κ_b, κ_r > 0`, and admissible delay control gains (`eq:4`, `eq:24a`), there exists a
strictly positive decay constant `M = M_{κ_b,κ_r}` (`canonicalDecayConstM`, independent of initial
data `U₀`) such that every mild (hence also classical) solution `U` satisfies
`E(U t) ≤ E(U 0) exp(1 - t / M)` for all `t ∈ [M, +∞)` (and indeed all `t ≥ 0`) and decays
exponentially to `0`. -/
theorem beam_theorem2 {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    (κ_r κ_v κ_b κ_a κ_d γ τ : ℝ) (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hγ : 0 < γ) (hτ : 0 < τ) (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    ∃ M : ℝ, 0 < M ∧
      M = canonicalDecayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ∧
      ∀ (U₀ : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb.le hκr.le hγ hτ)
        (U : ℝ → BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb.le hκr.le hγ hτ),
        IsMildSolution
          (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb.le hκr.le hγ hτ) U₀ U →
          (∀ t : ℝ, M ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
          (∀ t : ℝ, 0 ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
          Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) := by
  let M : ℝ := canonicalDecayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ
  have hM_pos : 0 < M := canonicalDecayConstM_pos hσ hq hratio hκb hκr hg
  have hε := isAdmissibleLyapunovEps_canonicalLyapunovEps hσ hq hg
  refine ⟨M, hM_pos, rfl, fun U₀ U hsol ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    exact beamEnergy_exp_decay_of_isMildSolution hratio hκb hκr hg hε hsol
      (hM_pos.le.trans ht)
  · intro t ht
    exact beamEnergy_exp_decay_of_isMildSolution hratio hκb hκr hg hε hsol ht
  · exact beamEnergy_tendsto_zero_of_isMildSolution hratio hκb hκr hg hε hsol

/-- Specialization of `beam_theorem2` to weakly degenerate flexural rigidity weights `(WD)`. -/
theorem beam_theorem2_of_isWeaklyDegenerate {σ : ℝ → ℝ} (hwd : IsWeaklyDegenerate σ) (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    (κ_r κ_v κ_b κ_a κ_d γ τ : ℝ) (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hγ : 0 < γ) (hτ : 0 < τ) (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    ∃ M : ℝ, 0 < M ∧
      M = canonicalDecayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ∧
      ∀ (U₀ : BeamEnergySpace hwd.isDegenerateWeight q hq κ_b κ_r γ τ hκb.le hκr.le hγ hτ)
        (U : ℝ → BeamEnergySpace hwd.isDegenerateWeight q hq κ_b κ_r γ τ hκb.le hκr.le hγ hτ),
        IsMildSolution
          (beamOperator hwd.isDegenerateWeight q hq κ_r κ_v κ_b κ_a κ_d γ τ
            hκb.le hκr.le hγ hτ) U₀ U →
          (∀ t : ℝ, M ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
          (∀ t : ℝ, 0 ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
          Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) :=
  beam_theorem2 hwd.isDegenerateWeight q hq hratio κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg

/-- Specialization of `beam_theorem2` to strongly degenerate flexural rigidity weights `(SD)`. -/
theorem beam_theorem2_of_isStronglyDegenerate {σ : ℝ → ℝ} (hsd : IsStronglyDegenerate σ) (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (hratio : q₂ / q₀ < 2)
    (κ_r κ_v κ_b κ_a κ_d γ τ : ℝ) (hκb : 0 < κ_b) (hκr : 0 < κ_r)
    (hγ : 0 < γ) (hτ : 0 < τ) (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    ∃ M : ℝ, 0 < M ∧
      M = canonicalDecayConstM σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d τ γ ∧
      ∀ (U₀ : BeamEnergySpace hsd.isDegenerateWeight q hq κ_b κ_r γ τ hκb.le hκr.le hγ hτ)
        (U : ℝ → BeamEnergySpace hsd.isDegenerateWeight q hq κ_b κ_r γ τ hκb.le hκr.le hγ hτ),
        IsMildSolution
          (beamOperator hsd.isDegenerateWeight q hq κ_r κ_v κ_b κ_a κ_d γ τ
            hκb.le hκr.le hγ hτ) U₀ U →
          (∀ t : ℝ, M ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
          (∀ t : ℝ, 0 ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
          Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) :=
  beam_theorem2 hsd.isDegenerateWeight q hq hratio κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg

/-- **Joint non-vacuity witness for Theorem 2 in the weakly degenerate regime**:
`σ(x) = x^{1/2}`, `q(x) = 1 + x / 2`, and `(κ_r, κ_v, κ_b, κ_a, κ_d, τ, γ) = (1, 2, 1, 1, 1, 1, 2)`
jointly satisfy every hypothesis of `beam_theorem2_of_isWeaklyDegenerate` (`upsilonConst < 2`,
`0 < κ_b`, `0 < κ_r`, `IsAdmissibleControlGains`) and admit a nonzero state `U₀ ≠ 0`
(`0 < beamEnergy U₀`) whose solution decays exponentially to `0` at rate `1 / M`. -/
theorem beam_theorem2_nonvacuous_wd :
    ∃ (hwd : IsWeaklyDegenerate (degPowerWeight 1 (1 / 2)))
      (hq : IsAdmissibleAxialForce axialForceLinearWitness 1 (3 / 2) (1 / 2))
      (hg : IsAdmissibleControlGains 1 2 1 1 1 1 2)
      (M : ℝ)
      (U₀ : BeamEnergySpace hwd.isDegenerateWeight axialForceLinearWitness hq 1 1 2 1
        zero_le_one zero_le_one (by norm_num) zero_lt_one)
      (U : ℝ → BeamEnergySpace hwd.isDegenerateWeight axialForceLinearWitness hq 1 1 2 1
        zero_le_one zero_le_one (by norm_num) zero_lt_one),
      upsilonConst (degPowerWeight 1 (1 / 2)) 1 (1 / 2) < 2 ∧
      0 < M ∧
      0 < beamEnergy U₀ ∧
      IsClassicalSolution
        (beamOperator hwd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
          zero_le_one zero_le_one (by norm_num) zero_lt_one) U₀ U ∧
      IsMildSolution
        (beamOperator hwd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
          zero_le_one zero_le_one (by norm_num) zero_lt_one) U₀ U ∧
      (∀ t : ℝ, M ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
      (∀ t : ℝ, 0 ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
      Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) := by
  have hwd : IsWeaklyDegenerate (degPowerWeight 1 (1 / 2)) :=
    isWeaklyDegenerate_degPowerWeight zero_lt_one (by norm_num) (by norm_num)
  have hq : IsAdmissibleAxialForce axialForceLinearWitness 1 (3 / 2) (1 / 2) :=
    isAdmissibleAxialForce_axialForceLinearWitness
  have hg : IsAdmissibleControlGains 1 2 1 1 1 1 2 := isAdmissibleControlGains_witness
  have hratio : (1 / 2 : ℝ) / 1 < 2 := by norm_num
  have hups : upsilonConst (degPowerWeight 1 (1 / 2)) 1 (1 / 2) < 2 :=
    upsilonConst_axialForceLinearWitness_lt_two hwd.isDegenerateWeight
  obtain ⟨M, hM_pos, rfl, hthm⟩ := beam_theorem2_of_isWeaklyDegenerate hwd
    axialForceLinearWitness hq hratio 1 2 1 1 1 2 1 zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one hg
  obtain ⟨U₀, hU₀_ne, hU₀_dom⟩ := exists_nonzero_mem_beamOperator_domain
    hwd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
    zero_le_one zero_le_one (by norm_num) zero_lt_one hg
  let U := beamOrbit hwd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
    zero_le_one zero_le_one (by norm_num) zero_lt_one hg U₀
  have hclass := beam_isClassicalSolution_realOperator hwd.isDegenerateWeight
    axialForceLinearWitness hq 1 2 1 1 1 2 1 zero_le_one zero_le_one (by norm_num) zero_lt_one
    hg hU₀_dom
  have hmild := beam_isMildSolution_realOperator hwd.isDegenerateWeight
    axialForceLinearWitness hq 1 2 1 1 1 2 1 zero_le_one zero_le_one (by norm_num) zero_lt_one
    hg U₀
  obtain ⟨hdecM, hdec0, htend⟩ := hthm U₀ U hmild
  have hE_pos : 0 < beamEnergy U₀ := by
    rw [beamEnergy_apply]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hU₀_ne)) two_pos
  exact ⟨hwd, hq, hg, _, U₀, U, hups, hM_pos, hE_pos, hclass, hmild, hdecM, hdec0, htend⟩

/-- **Joint non-vacuity witness for Theorem 2 in the strongly degenerate regime**:
`σ(x) = x`, `q(x) = 1 + x / 2`, and `(κ_r, κ_v, κ_b, κ_a, κ_d, τ, γ) = (1, 2, 1, 1, 1, 1, 2)`
jointly satisfy every hypothesis of `beam_theorem2_of_isStronglyDegenerate` (`upsilonConst < 2`,
`0 < κ_b`, `0 < κ_r`, `IsAdmissibleControlGains`) and admit a nonzero state `U₀ ≠ 0`
(`0 < beamEnergy U₀`) whose solution decays exponentially to `0` at rate `1 / M`. -/
theorem beam_theorem2_nonvacuous_sd :
    ∃ (hsd : IsStronglyDegenerate (degPowerWeight 1 1))
      (hq : IsAdmissibleAxialForce axialForceLinearWitness 1 (3 / 2) (1 / 2))
      (hg : IsAdmissibleControlGains 1 2 1 1 1 1 2)
      (M : ℝ)
      (U₀ : BeamEnergySpace hsd.isDegenerateWeight axialForceLinearWitness hq 1 1 2 1
        zero_le_one zero_le_one (by norm_num) zero_lt_one)
      (U : ℝ → BeamEnergySpace hsd.isDegenerateWeight axialForceLinearWitness hq 1 1 2 1
        zero_le_one zero_le_one (by norm_num) zero_lt_one),
      upsilonConst (degPowerWeight 1 1) 1 (1 / 2) < 2 ∧
      0 < M ∧
      0 < beamEnergy U₀ ∧
      IsClassicalSolution
        (beamOperator hsd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
          zero_le_one zero_le_one (by norm_num) zero_lt_one) U₀ U ∧
      IsMildSolution
        (beamOperator hsd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
          zero_le_one zero_le_one (by norm_num) zero_lt_one) U₀ U ∧
      (∀ t : ℝ, M ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
      (∀ t : ℝ, 0 ≤ t → beamEnergy (U t) ≤ beamEnergy (U 0) * Real.exp (1 - t / M)) ∧
      Tendsto (fun t ↦ beamEnergy (U t)) atTop (𝓝 0) := by
  have hsd : IsStronglyDegenerate (degPowerWeight 1 1) :=
    isStronglyDegenerate_degPowerWeight zero_lt_one le_rfl (by norm_num)
  have hq : IsAdmissibleAxialForce axialForceLinearWitness 1 (3 / 2) (1 / 2) :=
    isAdmissibleAxialForce_axialForceLinearWitness
  have hg : IsAdmissibleControlGains 1 2 1 1 1 1 2 := isAdmissibleControlGains_witness
  have hratio : (1 / 2 : ℝ) / 1 < 2 := by norm_num
  have hups : upsilonConst (degPowerWeight 1 1) 1 (1 / 2) < 2 :=
    upsilonConst_axialForceLinearWitness_lt_two hsd.isDegenerateWeight
  obtain ⟨M, hM_pos, rfl, hthm⟩ := beam_theorem2_of_isStronglyDegenerate hsd
    axialForceLinearWitness hq hratio 1 2 1 1 1 2 1 zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one hg
  obtain ⟨U₀, hU₀_ne, hU₀_dom⟩ := exists_nonzero_mem_beamOperator_domain
    hsd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
    zero_le_one zero_le_one (by norm_num) zero_lt_one hg
  let U := beamOrbit hsd.isDegenerateWeight axialForceLinearWitness hq 1 2 1 1 1 2 1
    zero_le_one zero_le_one (by norm_num) zero_lt_one hg U₀
  have hclass := beam_isClassicalSolution_realOperator hsd.isDegenerateWeight
    axialForceLinearWitness hq 1 2 1 1 1 2 1 zero_le_one zero_le_one (by norm_num) zero_lt_one
    hg hU₀_dom
  have hmild := beam_isMildSolution_realOperator hsd.isDegenerateWeight
    axialForceLinearWitness hq 1 2 1 1 1 2 1 zero_le_one zero_le_one (by norm_num) zero_lt_one
    hg U₀
  obtain ⟨hdecM, hdec0, htend⟩ := hthm U₀ U hmild
  have hE_pos : 0 < beamEnergy U₀ := by
    rw [beamEnergy_apply]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hU₀_ne)) two_pos
  exact ⟨hsd, hq, hg, _, U₀, U, hups, hM_pos, hE_pos, hclass, hmild, hdecM, hdec0, htend⟩

end Papers.arxiv_2512_18179
end
