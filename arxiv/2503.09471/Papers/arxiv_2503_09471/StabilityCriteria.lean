module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.MainTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stability, Asymptotic Stability, Uniform Asymptotic Stability, and Corollary 1

Formalizes the qualitative stability criteria of Theorem 1 (`\label{th:main-result}`, `main.tex`
lines 283–291) and Corollary 1 (`\label{sledstvie}`, `\eqref{divergence}`, `main.tex` lines
517–553) of Atamas, Dashkovskiy, and Slynko (`arXiv:2503.09471v1`):
* `mainTheorem_stable`: whole-space stability (`IsStableSystem`) when
  `inf_{t ≥ t₀} min(φ₁(t), φ₂(t)) > 0`.
* `mainTheorem_asymptoticallyStable`: whole-space asymptotic stability
  (`IsAsymptoticallyStableSystem`) when additionally `min(φ₁(t), φ₂(t)) → ∞` or
  `∫_{t₀}^{t} q(s) / h(s, t₀) ds → ∞` (`\eqref{stabC}`).
* `mainTheorem_uniformlyAsymptoticallyStable`: whole-space uniform asymptotic stability
  (`IsUniformlyAsymptoticallyStableSystem`) under uniform coercivity `inf_{t ≥ τ} φ(t) > 0`,
  uniform initial bound `sup_{t₀ ≥ τ} h(t₀, t₀) < ∞`, and uniform integral divergence over
  `[t₀, t₀ + T]`.
* `corollaryWeight`, `corollary_tail_asymptotic_stability`, `corollary_stable_of_tendsto`,
  and `corollary_asymptotic_stability_of_tendsto`: asymptotic small-gain criteria
  (`Corollary \ref{sledstvie}`, `\eqref{divergence}`).
* `overshoot_gain_stability_witness`: non-degenerate unconditional coupled system with
  `1 < α₁(t) β₁(t)` (`α₁(t) β₁(t) = 2`) and `perronRoot (Π(0)) = 3 / 4 < 1`.

## Main declarations

* `Papers.arxiv_2503_09471.mainTheorem_stable`,
  `Papers.arxiv_2503_09471.mainTheorem_asymptoticallyStable`,
  `Papers.arxiv_2503_09471.mainTheorem_uniformlyAsymptoticallyStable`.
* `Papers.arxiv_2503_09471.corollaryWeight`,
  `Papers.arxiv_2503_09471.corollary_tail_asymptotic_stability`,
  `Papers.arxiv_2503_09471.corollary_stable_of_tendsto`,
  `Papers.arxiv_2503_09471.corollary_asymptotic_stability_of_tendsto`.
* `Papers.arxiv_2503_09471.overshoot_gain_stability_witness`.

## Source correspondence

* `main.tex` lines 283–291 (`Theorem \ref{th:main-result}`, `\eqref{stabC}`):
  `mainTheorem_stable`, `mainTheorem_asymptoticallyStable`,
  `mainTheorem_uniformlyAsymptoticallyStable`.
* `main.tex` lines 517–553 (`Corollary \ref{sledstvie}`, `\eqref{divergence}`):
  `corollaryWeight`, `corollary_tail_asymptotic_stability`, `corollary_stable_of_tendsto`,
  `corollary_asymptotic_stability_of_tendsto`.

## Formalization notes

* In `main.tex` lines 186 and 289 (Definition 2 and Theorem 1), uniform asymptotic stability is
  stated with a `t₀`-independent initial ball and pointwise convergence `x(t) → 0` under
  fixed-`t₀` coercivity/divergence (`inf_{t ≥ t₀} φ(t) > 0`, `∫_{t₀}^∞ q(s)/h(s, t₀) ds = ∞`)
  and `sup_{t₀ ≥ τ} h(t₀, t₀) < ∞`; `mainTheorem_uniformlyAsymptoticallyStable` formalizes
  standard uniform asymptotic stability (with uniform attractivity time `T(ε)` independent of
  `(t₀, x₀)`) under uniform coercivity `inf_{t ≥ τ} φ(t) > 0` and either `Tendsto φ atTop
  atTop` or uniform window divergence (see `CounterexamplesExtended.lean` for the separation
  example).
* In `main.tex` lines 525, 530, and 550–552 (Corollary 1), the displayed divergence integral
  places `w(t)` outside the inner integral whereas the proof uses `w(s)` inside the integrand
  bounding `h₁₂(t, t₀)`, and writes the running norm `‖gᵢ‖_{ωᵢ,t}` in place of the
  `t₀*`-indexed supremum `weightedSup ωᵢ (gWeight qᵢ αᵢ βᵢ) t₀*` used in `hᵢᵢ(t, t₀*)`;
  `corollaryWeight` uses the `t₀`-indexed supremum and `corollary_tail_asymptotic_stability`
  matches the proof integrand.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

section Helpers

private lemma hBound_pos_of_admissible {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {τ t₀ s : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
    (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
    (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (hs : t₀ ≤ s) :
    0 < hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s :=
  hBound_pos (hq₁.1.mono fun _ hr ↦ ht₀.trans hr) (fun r hr ↦ hq₁.2 r (ht₀.trans hr))
    (fun r hr ↦ (hq₂.2 r (ht₀.trans hr)).le)
    (fun r hr ↦ hω₁.2 r (ht₀.trans hr)) (fun r hr ↦ hω₂.2 r (ht₀.trans hr))
    (hB₁.1.mono fun _ hr ↦ ht₀.trans hr) (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).1)
    (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).2.1)
    (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).1.le)
    (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).2.1.le)
    (hadm.2.2.1 t₀ le_rfl) hadm.2.2.2.2.1 hρ hs

end Helpers

section FixedT0Stability

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {τ t₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
  (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
  (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂) (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁)
  (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
  (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (ht₀ : τ ≤ t₀)
  (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
  (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
private lemma uniform_bound_from_t₀ {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, t₀ ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) :
    let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
    let qMin := fun s ↦ min (q₁ s) (q₂ s)
    let h := hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
    ∀ (x₀ : WithLp 2 (H₁ × H₂)) {t : ℝ}, t₀ ≤ t →
      ‖trajFrom A t₀ x₀ t‖ ≤
        (2 * Real.sqrt (h t₀ / cφ) + 1) *
          Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖x₀‖ := by
  intro A qMin h x₀ t ht
  let phiMin := fun s ↦ min (phiWeight q₁ γ₁ δ₁ s) (phiWeight q₂ γ₂ δ₂ s)
  have haK : IsNonflatCone (K₁.prodLp K₂) 1 :=
    isNonflatCone_one_of_isSelfDual
      (ProperCone.isSelfDual_prodLp_iff.mpr ⟨hW₁.isSelfDual, hW₂.isSelfDual⟩)
  have hest := mainTheorem_estimate hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ haK x₀ ht
  have hh₀_nn : 0 ≤ h t₀ :=
    hBound_nonneg (fun r hr ↦ (hq₁.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ (hq₂.2 r (ht₀.trans hr)).le)
      (fun r hr ↦ hω₁.2 r (ht₀.trans hr)) (fun r hr ↦ hω₂.2 r (ht₀.trans hr))
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).2.1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).1.le)
      (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).2.1.le) hρ le_rfl
  have hsqrt : Real.sqrt (h t₀ / phiMin t) ≤ Real.sqrt (h t₀ / cφ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hh₀_nn hcφ (hφ_ge t ht))
  have hexp_nn : 0 ≤ Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) := (Real.exp_pos _).le
  refine hest.trans ?_
  have h1 : 2 * (1 : ℝ) * Real.sqrt (h t₀ / phiMin t) ≤ 2 * Real.sqrt (h t₀ / cφ) + 1 := by
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hexp_nn) (norm_nonneg _)

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- **Theorem 1, Stability**: if `inf_{t ≥ t₀} min(φ₁(t), φ₂(t)) > 0`,
then the coupled system is stable on `[τ, ∞)`. -/
theorem mainTheorem_stable {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, t₀ ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) :
    IsStableSystem τ (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  intro ε hε t₁ ht₁
  let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
  have hA : IsLocBochnerIntegrableFrom τ A :=
    isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨hW₁.locIntegrable, h₁₂, h₂₁, hW₂.locIntegrable⟩
  let qMin := fun s ↦ min (q₁ s) (q₂ s)
  let h := hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
  let C₀ : ℝ := 2 * Real.sqrt (h t₀ / cφ) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hh_pos : ∀ s : ℝ, t₀ ≤ s → 0 < h s := fun s hs ↦
    hBound_pos_of_admissible hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ hs
  have hexp_le_one : ∀ t : ℝ, t₀ ≤ t → Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) ≤ 1 := by
    intro t ht
    rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦
      div_nonneg (le_min (hq₁.2 s (ht₀.trans hs.1)).le (hq₂.2 s (ht₀.trans hs.1)).le)
        (by linarith [hh_pos s hs.1])
  let M₁ : ℝ := ‖evolutionOp A t₀ t₁‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hcont : ContinuousOn (fun r ↦ ‖evolutionOp A r t₁‖) (Icc t₁ (max t₀ t₁)) :=
    ((continuousOn_evolutionOp_fst hA ht₁).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁))).norm
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C₁ : ℝ := max B₀ 0 + C₀ * M₁ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨ε / C₁, div_pos hε hC₁_pos, fun x₀ hx₀ t ht ↦ ?_⟩
  by_cases ht_le : t ≤ t₀
  · have hnt : ‖evolutionOp A t t₁‖ ≤ B₀ := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hB₀ t ⟨ht, ht_le.trans (le_max_left _ _)⟩
    calc ‖trajFrom A t₁ x₀ t‖
      _ ≤ ‖evolutionOp A t t₁‖ * ‖x₀‖ := (evolutionOp A t t₁).le_opNorm x₀
      _ ≤ C₁ * ‖x₀‖ := by
          have hle : ‖evolutionOp A t t₁‖ ≤ C₁ := by
            dsimp [C₁]; linarith [le_max_left B₀ 0, mul_pos hC₀_pos hM₁_pos]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hx₀ hC₁_pos
      _ = ε := mul_div_cancel₀ _ hC₁_pos.ne'
  · push Not at ht_le
    have hsplit : trajFrom A t₁ x₀ t = trajFrom A t₀ (evolutionOp A t₀ t₁ x₀) t := by
      simp only [trajFrom_apply]
      rw [← evolutionOp_comp hA (ht₀.trans ht_le.le) ht₀ ht₁, ContinuousLinearMap.comp_apply]
    have hstep := uniform_bound_from_t₀ hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ hadm hρ hcφ hφ_ge (evolutionOp A t₀ t₁ x₀) ht_le.le
    have hinit : ‖evolutionOp A t₀ t₁ x₀‖ ≤ M₁ * ‖x₀‖ :=
      ((evolutionOp A t₀ t₁).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (norm_nonneg _))
    calc ‖trajFrom A t₁ x₀ t‖
      _ = ‖trajFrom A t₀ (evolutionOp A t₀ t₁ x₀) t‖ := by rw [hsplit]
      _ ≤ C₀ * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖evolutionOp A t₀ t₁ x₀‖ := hstep
      _ ≤ C₀ * 1 * (M₁ * ‖x₀‖) := by gcongr; exact hexp_le_one t ht_le.le
      _ = (C₀ * 1 * M₁) * ‖x₀‖ := by ring
      _ ≤ C₁ * ‖x₀‖ := by
          have hle : C₀ * 1 * M₁ ≤ C₁ := by
            dsimp [C₁]; linarith [le_max_right B₀ 0]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hx₀ hC₁_pos
      _ = ε := mul_div_cancel₀ _ hC₁_pos.ne'

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ in
/-- **Theorem 1, Asymptotic Stability (`\label{th:main-result}`, `\eqref{stabC}`)**: if
`inf_{t ≥ t₀} min(φ₁(t), φ₂(t)) > 0` and either `min(φ₁(t), φ₂(t)) → ∞` or
`∫_{t₀}^{t} q(s) / h(s, t₀) ds → ∞` as `t → ∞`, then the coupled system is asymptotically
stable on `[τ, ∞)`. -/
theorem mainTheorem_asymptoticallyStable {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, t₀ ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t))
    (hconv :
      Tendsto (fun t ↦ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) atTop atTop ∨
      Tendsto (fun t ↦ ∫ s in t₀..t,
        min (q₁ s) (q₂ s) / hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s) atTop atTop) :
    IsAsymptoticallyStableSystem τ (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  refine ⟨mainTheorem_stable hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    ht₀ hadm hρ hcφ hφ_ge, fun t₁ ht₁ ↦ ⟨1, zero_lt_one, fun x₀ _ ↦ ?_⟩⟩
  let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
  have hA : IsLocBochnerIntegrableFrom τ A :=
    isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨hW₁.locIntegrable, h₁₂, h₂₁, hW₂.locIntegrable⟩
  let qMin := fun s ↦ min (q₁ s) (q₂ s)
  let phiMin := fun s ↦ min (phiWeight q₁ γ₁ δ₁ s) (phiWeight q₂ γ₂ δ₂ s)
  let h := hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
  let y₀ := evolutionOp A t₀ t₁ x₀
  have haK : IsNonflatCone (K₁.prodLp K₂) 1 :=
    isNonflatCone_one_of_isSelfDual
      (ProperCone.isSelfDual_prodLp_iff.mpr ⟨hW₁.isSelfDual, hW₂.isSelfDual⟩)
  have hh_pos : ∀ s : ℝ, t₀ ≤ s → 0 < h s := fun s hs ↦
    hBound_pos_of_admissible hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀ hadm hρ hs
  have hexp_le_one : ∀ t : ℝ, t₀ ≤ t → Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) ≤ 1 := by
    intro t ht
    rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦
      div_nonneg (le_min (hq₁.2 s (ht₀.trans hs.1)).le (hq₂.2 s (ht₀.trans hs.1)).le)
        (by linarith [hh_pos s hs.1])
  have hfac_zero : Tendsto (fun t ↦
      2 * (1 : ℝ) * Real.sqrt (h t₀ / phiMin t) *
        Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖y₀‖) atTop (𝓝 0) := by
    rcases hconv with hφ_top | hint_top
    · have hdiv_zero : Tendsto (fun t ↦ h t₀ / phiMin t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hφ_top
      have hsqrt_zero : Tendsto (fun t ↦ Real.sqrt (h t₀ / phiMin t)) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_zero
      have hprod_zero : Tendsto (fun t ↦
          Real.sqrt (h t₀ / phiMin t) * Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)))
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_zero ?_ ?_
        · filter_upwards with t; exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
        · filter_upwards [eventually_ge_atTop t₀] with t ht
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hexp_le_one t ht)
      have hmul := (tendsto_const_nhds (x := (2 * (1 : ℝ))).mul hprod_zero).mul
        (tendsto_const_nhds (x := ‖y₀‖))
      simpa only [mul_zero, zero_mul, mul_assoc] using hmul
    · have hhalf_top : Tendsto (fun t ↦ ∫ s in t₀..t, qMin s / (2 * h s)) atTop atTop := by
        have heq : (fun t ↦ ∫ s in t₀..t, qMin s / (2 * h s)) =
            fun t ↦ (2⁻¹ : ℝ) * ∫ s in t₀..t, qMin s / h s := by
          ext t
          have hfn : (fun s ↦ qMin s / (2 * h s)) = fun s ↦ (2⁻¹ : ℝ) * (qMin s / h s) := by
            ext s; ring
          rw [hfn, intervalIntegral.integral_const_mul]
        rw [heq]
        exact Tendsto.const_mul_atTop (by norm_num) hint_top
      have hexp_zero : Tendsto (fun t ↦ Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf_top)
      have hh₀_nn : 0 ≤ h t₀ :=
        hBound_nonneg (fun r hr ↦ (hq₁.2 r (ht₀.trans hr)).le)
          (fun r hr ↦ (hq₂.2 r (ht₀.trans hr)).le)
          (fun r hr ↦ hω₁.2 r (ht₀.trans hr)) (fun r hr ↦ hω₂.2 r (ht₀.trans hr))
          (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).1.le)
          (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀.trans hr)).2.1.le)
          (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).1.le)
          (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀.trans hr)).2.1.le) hρ le_rfl
      have hbound_zero : Tendsto (fun t ↦
          2 * (1 : ℝ) * Real.sqrt (h t₀ / cφ) *
            Real.exp (-∫ s in t₀..t, qMin s / (2 * h s)) * ‖y₀‖) atTop (𝓝 0) := by
        have hmul := (tendsto_const_nhds (x := 2 * (1 : ℝ) * Real.sqrt (h t₀ / cφ)).mul
          hexp_zero).mul (tendsto_const_nhds (x := ‖y₀‖))
        simpa only [mul_zero, zero_mul] using hmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero ?_ ?_
      · filter_upwards with t; positivity
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        have hsqrt : Real.sqrt (h t₀ / phiMin t) ≤ Real.sqrt (h t₀ / cφ) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hh₀_nn hcφ (hφ_ge t ht))
        gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfac_zero ?_ ?_
  · filter_upwards with t; exact norm_nonneg _
  · filter_upwards [eventually_ge_atTop (max t₀ t₁)] with t ht
    have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht
    have hsplit : trajFrom A t₁ x₀ t = trajFrom A t₀ y₀ t := by
      simp only [trajFrom_apply, y₀]
      rw [← evolutionOp_comp hA (ht₀.trans ht_t₀) ht₀ ht₁, ContinuousLinearMap.comp_apply]
    rw [hsplit]
    exact mainTheorem_estimate hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ hadm hρ haK y₀ ht_t₀

end FixedT0Stability

section UniformAndCorollary

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {τ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ → ℝ}
  {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
  {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
  {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
  (hW₁ : IsWazewskiSystem τ A₁₁ K₁) (hW₂ : IsWazewskiSystem τ A₂₂ K₂)
  (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂) (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁)
  (hpos₁₂ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s))
  (hpos₂₁ : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s))
  (hB₁ : IsDecoupledEvolutionBound τ A₁₁ α₁ β₁ γ₁ δ₁)
  (hB₂ : IsDecoupledEvolutionBound τ A₂₂ α₂ β₂ γ₂ δ₂)
  (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
  (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂)

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ in
/-- **Theorem 1, Uniform Asymptotic Stability**: when the integral-gain
small-gain condition holds across `[τ, ∞)` with uniform coercivity `inf_{t ≥ τ} φ(t) > 0`,
uniform initial bound `sup_{t₀ ≥ τ} h(t₀, t₀) < ∞`, and either `φ(t) → ∞` or uniform integral
divergence of `q(s) / (2 h(s, t₀))` over windows `[t₀, t₀ + T]`, the coupled system is uniformly
asymptotically stable (with uniform attractivity) on `[τ, ∞)`. -/
theorem mainTheorem_uniformlyAsymptoticallyStable
    (hadm_unif : ∀ t₀ : ℝ, τ ≤ t₀ →
      IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    (hρ_unif : ∀ t₀ : ℝ, τ ≤ t₀ →
      Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, τ ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t))
    {Ch : ℝ} (hh_le : ∀ t₀ : ℝ, τ ≤ t₀ →
      hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ ≤ Ch)
    (hunif_decay :
      Tendsto (fun t ↦ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) atTop atTop ∨
      ∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t₀ : ℝ, τ ≤ t₀ →
        M ≤ ∫ s in t₀..(t₀ + T),
          min (q₁ s) (q₂ s) / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) :
    IsUniformlyAsymptoticallyStableSystem τ
      (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  let A := fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)
  let qMin := fun s ↦ min (q₁ s) (q₂ s)
  let C₀ : ℝ := 2 * Real.sqrt (max Ch 0 / cφ) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hh_pos : ∀ t₀ s : ℝ, τ ≤ t₀ → t₀ ≤ s →
      0 < hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s := fun t₀ s ht₀ hs ↦
    hBound_pos_of_admissible hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀
      (hadm_unif t₀ ht₀) (hρ_unif t₀ ht₀) hs
  have h_unif_exp : ∀ (t₀ : ℝ) (ht₀ : τ ≤ t₀) (x₀ : WithLp 2 (H₁ × H₂)) {t : ℝ} (ht : t₀ ≤ t),
      ‖trajFrom A t₀ x₀ t‖ ≤
        C₀ * Real.exp (-∫ s in t₀..t,
          qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) * ‖x₀‖ := by
    intro t₀ ht₀ x₀ t ht
    have h1 := uniform_bound_from_t₀ hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
      ht₀ (hadm_unif t₀ ht₀) (hρ_unif t₀ ht₀) hcφ (fun r hr ↦ hφ_ge r (ht₀.trans hr)) x₀ ht
    have hsqrt : Real.sqrt (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ / cφ) ≤
        Real.sqrt (max Ch 0 / cφ) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        ((hh_le t₀ ht₀).trans (le_max_left Ch 0)) hcφ.le)
    have hexp_nn : 0 ≤ Real.exp (-∫ s in t₀..t,
        qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) := (Real.exp_pos _).le
    refine h1.trans ?_
    have hc : 2 * Real.sqrt (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ / cφ) + 1 ≤ C₀ := by
      dsimp [C₀]; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hexp_nn) (norm_nonneg _)
  refine ⟨fun ε hε ↦ ⟨ε / C₀, div_pos hε hC₀_pos, fun t₀ ht₀ x₀ hx₀ t ht ↦ ?_⟩,
    ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩⟩
  · have hexp_le : Real.exp (-∫ s in t₀..t,
        qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) ≤ 1 := by
      rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
      exact intervalIntegral.integral_nonneg ht fun s hs ↦
        div_nonneg (le_min (hq₁.2 s (ht₀.trans hs.1)).le (hq₂.2 s (ht₀.trans hs.1)).le)
          (by linarith [hh_pos t₀ s ht₀ hs.1])
    calc ‖trajFrom A t₀ x₀ t‖
      _ ≤ C₀ * Real.exp (-∫ s in t₀..t,
            qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) * ‖x₀‖ :=
          h_unif_exp t₀ ht₀ x₀ ht
      _ ≤ C₀ * 1 * ‖x₀‖ := by gcongr
      _ = C₀ * ‖x₀‖ := by ring
      _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hx₀ hC₀_pos
      _ = ε := mul_div_cancel₀ _ hC₀_pos.ne'
  · rcases hunif_decay with hφ_top | hunif_int
    · let phiMin := fun s ↦ min (phiWeight q₁ γ₁ δ₁ s) (phiWeight q₂ γ₂ δ₂ s)
      have haK : IsNonflatCone (K₁.prodLp K₂) 1 :=
        isNonflatCone_one_of_isSelfDual
          (ProperCone.isSelfDual_prodLp_iff.mpr ⟨hW₁.isSelfDual, hW₂.isSelfDual⟩)
      have hdiv_zero : Tendsto (fun t ↦ max Ch 0 / phiMin t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hφ_top
      have hsqrt_zero : Tendsto (fun t ↦ 2 * Real.sqrt (max Ch 0 / phiMin t)) atTop (𝓝 0) := by
        simpa [Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_zero).const_mul (2 : ℝ)
      obtain ⟨T₁, hT₁⟩ :=
        (hsqrt_zero.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      let T : ℝ := max 1 (T₁ - τ)
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨T, hT_pos, fun t₀ ht₀ x₀ hx₀ t ht ↦ ?_⟩
      have ht₀_le : t₀ ≤ t := by linarith
      have hT₁_le : T₁ ≤ t := by linarith [le_max_right (1 : ℝ) (T₁ - τ)]
      have hτ_le : τ ≤ t := ht₀.trans ht₀_le
      have hest := mainTheorem_estimate hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
        ht₀ (hadm_unif t₀ ht₀) (hρ_unif t₀ ht₀) haK x₀ ht₀_le
      have hh_nn : 0 ≤ hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ :=
        (hh_pos t₀ t₀ ht₀ le_rfl).le
      have hφ_pos : 0 < phiMin t := lt_of_lt_of_le hcφ (hφ_ge t hτ_le)
      have hsqrt_le : Real.sqrt (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ / phiMin t) ≤
          Real.sqrt (max Ch 0 / phiMin t) :=
        Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right ((hh_le t₀ ht₀).trans (le_max_left Ch 0)) hφ_pos.le)
      have hexp_le : Real.exp (-∫ s in t₀..t,
          qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) ≤ 1 := by
        rw [Real.exp_le_one_iff, Right.neg_nonpos_iff]
        exact intervalIntegral.integral_nonneg ht₀_le fun s hs ↦
          div_nonneg (le_min (hq₁.2 s (ht₀.trans hs.1)).le (hq₂.2 s (ht₀.trans hs.1)).le)
            (by linarith [hh_pos t₀ s ht₀ hs.1])
      calc ‖trajFrom A t₀ x₀ t‖
        _ ≤ 2 * (1 : ℝ) *
              Real.sqrt (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ / phiMin t) *
              Real.exp (-∫ s in t₀..t,
                qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) * ‖x₀‖ := hest
        _ ≤ 2 * Real.sqrt (max Ch 0 / phiMin t) * 1 * 1 := by
            have he0 : 0 ≤ Real.exp (-∫ s in t₀..t,
                qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) :=
              (Real.exp_pos _).le
            have h1 : 2 * (1 : ℝ) *
                Real.sqrt (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t₀ / phiMin t) ≤
                2 * Real.sqrt (max Ch 0 / phiMin t) := by linarith
            exact mul_le_mul (mul_le_mul h1 hexp_le he0 (by positivity)) hx₀.le
              (norm_nonneg _) (by positivity)
        _ = 2 * Real.sqrt (max Ch 0 / phiMin t) := by ring
        _ < ε := hT₁ t hT₁_le
    · let M : ℝ := max 0 (-Real.log (ε / C₀) + 1)
      obtain ⟨T_raw, hT_nn, hT⟩ := hunif_int M
      refine ⟨max 1 T_raw, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun t₀ ht₀ x₀ hx₀ t ht ↦ ?_⟩
      have hT_raw : t₀ + T_raw ≤ t := by linarith [le_max_right (1 : ℝ) T_raw]
      have ht₀_le : t₀ ≤ t := by linarith
      have hint_ge_M : M ≤ ∫ s in t₀..t,
          qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s) := by
        let f := fun s ↦ qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)
        have hf_cont : ContinuousOn f (Icc t₀ t) := by
          have hh_c := continuousOn_hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁
            (isAdmissibleWeight_mono ht₀ hω₁) (isAdmissibleWeight_mono ht₀ hω₂)
            (hB₁.2.1.mono (Ici_subset_Ici.mpr ht₀)) (hB₂.2.1.mono (Ici_subset_Ici.mpr ht₀))
            ((hadm_unif t₀ ht₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t₀ le_rfl)
          exact ((hq₁.1.inf hq₂.1).mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀))).div
            (continuousOn_const.mul (hh_c.mono Icc_subset_Ici_self))
            fun s hs ↦ by linarith [hh_pos t₀ s ht₀ hs.1]
        have hf_iv : IntervalIntegrable f volume t₀ t :=
          hf_cont.intervalIntegrable_of_Icc ht₀_le
        have hsub₁ : uIcc t₀ (t₀ + T_raw) ⊆ uIcc t₀ t := by
          rw [uIcc_of_le (by linarith : t₀ ≤ t₀ + T_raw), uIcc_of_le ht₀_le]
          exact Icc_subset_Icc_right hT_raw
        have hsub₂ : uIcc (t₀ + T_raw) t ⊆ uIcc t₀ t := by
          rw [uIcc_of_le hT_raw, uIcc_of_le ht₀_le]
          exact Icc_subset_Icc_left (by linarith : t₀ ≤ t₀ + T_raw)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hf_iv.mono_set hsub₁) (hf_iv.mono_set hsub₂)
        have htail_nn : 0 ≤ ∫ s in (t₀ + T_raw)..t, f s :=
          intervalIntegral.integral_nonneg hT_raw fun s hs ↦
            div_nonneg (le_min (hq₁.2 s (ht₀.trans (by linarith [hs.1]))).le
              (hq₂.2 s (ht₀.trans (by linarith [hs.1]))).le)
              (by linarith [hh_pos t₀ s ht₀ (by linarith [hs.1])])
        have hhead : M ≤ ∫ s in t₀..(t₀ + T_raw), f s := hT t₀ ht₀
        linarith
      have hexp_lt : Real.exp (-∫ s in t₀..t,
          qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) < ε / C₀ := by
        have hlog : -M < Real.log (ε / C₀) := by
          have hM_ge : -Real.log (ε / C₀) + 1 ≤ M := le_max_right _ _
          linarith
        calc Real.exp (-∫ s in t₀..t,
              qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s))
          _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (neg_le_neg hint_ge_M)
          _ < Real.exp (Real.log (ε / C₀)) := Real.exp_lt_exp.mpr hlog
          _ = ε / C₀ := Real.exp_log (div_pos hε hC₀_pos)
      calc ‖trajFrom A t₀ x₀ t‖
        _ ≤ C₀ * Real.exp (-∫ s in t₀..t,
              qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) * ‖x₀‖ :=
            h_unif_exp t₀ ht₀ x₀ ht₀_le
        _ ≤ C₀ * Real.exp (-∫ s in t₀..t,
              qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) * 1 :=
            mul_le_mul_of_nonneg_left hx₀.le (by positivity)
        _ = C₀ * Real.exp (-∫ s in t₀..t,
              qMin s / (2 * hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) := by ring
        _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hexp_lt hC₀_pos
        _ = ε := mul_div_cancel₀ _ hC₀_pos.ne'

/-- Auxiliary weight `w(t₀, t)` from Corollary 1 (`\label{sledstvie}`, `main.tex` line 530):
`w(t₀, t) = g₁*/ω₁(t) + g₂*/ω₂(t) + g₁*/ω₂(t) + g₂*/ω₁(t)`, where `gᵢ* = weightedSup ωᵢ gᵢ t₀`. -/
@[expose] noncomputable def corollaryWeight (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ / ω₁ t +
    weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ / ω₂ t +
    weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ / ω₂ t +
    weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ / ω₁ t

theorem corollaryWeight_def (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (t₀ t : ℝ) :
    corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀ t =
      weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ / ω₁ t +
        weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ / ω₂ t +
        weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ / ω₂ t +
        weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ / ω₁ t := rfl

private lemma corollaryWeight_nonneg {τ t₀ t : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hq₁ : IsAdmissibleWeight τ q₁) (hq₂ : IsAdmissibleWeight τ q₂)
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂)
    (ht₀ : τ ≤ t₀) (ht : τ ≤ t) :
    0 ≤ corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀ t := by
  have hg₁ : 0 ≤ weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ :=
    weightedSup_nonneg fun r hr ↦ mul_nonneg (hω₁.2 r (ht₀.trans hr)).le
      (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (hq₁.2 s (ht₀.trans (hr.trans hs.le))).le (sq_nonneg _)))
  have hg₂ : 0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ :=
    weightedSup_nonneg fun r hr ↦ mul_nonneg (hω₂.2 r (ht₀.trans hr)).le
      (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (hq₂.2 s (ht₀.trans (hr.trans hs.le))).le (sq_nonneg _)))
  dsimp [corollaryWeight]
  exact add_nonneg
    (add_nonneg
      (add_nonneg (div_nonneg hg₁ (hω₁.2 t ht).le) (div_nonneg hg₂ (hω₂.2 t ht).le))
      (div_nonneg hg₁ (hω₂.2 t ht).le))
    (div_nonneg hg₂ (hω₁.2 t ht).le)

private lemma continuousOn_corollaryWeight {τ t₀ s₀ : ℝ} {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ}
    (hω₁ : IsAdmissibleWeight τ ω₁) (hω₂ : IsAdmissibleWeight τ ω₂) (hs₀ : τ ≤ s₀) :
    ContinuousOn (corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀) (Ici s₀) := by
  have hw₁ := (isAdmissibleWeight_mono hs₀ hω₁).1
  have hw₂ := (isAdmissibleWeight_mono hs₀ hω₂).1
  have h11 : ContinuousOn (fun t ↦ weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ / ω₁ t) (Ici s₀) :=
    continuousOn_const.div hw₁ fun r hr ↦ (hω₁.2 r (hs₀.trans hr)).ne'
  have h22 : ContinuousOn (fun t ↦ weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ / ω₂ t) (Ici s₀) :=
    continuousOn_const.div hw₂ fun r hr ↦ (hω₂.2 r (hs₀.trans hr)).ne'
  have h12 : ContinuousOn (fun t ↦ weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀ / ω₂ t) (Ici s₀) :=
    continuousOn_const.div hw₂ fun r hr ↦ (hω₂.2 r (hs₀.trans hr)).ne'
  have h21 : ContinuousOn (fun t ↦ weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀ / ω₁ t) (Ici s₀) :=
    continuousOn_const.div hw₁ fun r hr ↦ (hω₁.2 r (hs₀.trans hr)).ne'
  exact ((h11.add h22).add h12).add h21

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ in
/-- **Corollary 1 (`\label{sledstvie}`, `\eqref{divergence}`)**: if for some threshold `t₀* ≥ τ`
(such as provided by `eventually_perronRoot_fin_two_lt_one` when `lim_{t₀ → ∞} Π(t₀) = Π` has
`r_σ(Π) < 1`) the integral-gain matrix satisfies `r_σ(Π(t₀*)) < 1`, `inf_{t ≥ t₀*} φ(t) > 0`,
`α₁(s) α₂(s) w(t₀*, s) (‖A₁₂(s)‖ + ‖A₂₁(s)‖)` is integrable on `(t, ∞)` for `t ≥ t₀*`, and either
`φ(t) → ∞` or the tail-weight integral (`main.tex` lines 525 & 551) diverges as `t → ∞`, then the
coupled system is asymptotically stable on `[τ, ∞)`. -/
theorem corollary_tail_asymptotic_stability
    {t₀Star : ℝ} (ht₀Star : τ ≤ t₀Star)
    (hadm : IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀Star)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star) < 1)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, t₀Star ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t))
    (htail_int : ∀ t : ℝ, t₀Star ≤ t →
      IntegrableOn (fun s ↦ α₁ s * α₂ s * corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀Star s *
        (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Ioi t) volume)
    (hconv :
      Tendsto (fun t ↦ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) atTop atTop ∨
      Tendsto (fun t ↦ ∫ r in t₀Star..t,
        min (q₁ r) (q₂ r) / (corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀Star r +
          β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s *
            corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀Star s * (‖A₁₂ s‖ + ‖A₂₁ s‖)))
        atTop atTop) :
    IsAsymptoticallyStableSystem τ (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  refine mainTheorem_asymptoticallyStable hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂
    hq₁ hq₂ hω₁ hω₂ ht₀Star hadm hρ hcφ hφ_ge (hconv.imp_right fun hdiv ↦ ?_)
  let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star
  have hP := integralGainMatrix_nonneg (A₁₂ := A₁₂) (A₂₁ := A₂₁)
    (fun r hr ↦ (hω₁.2 r (ht₀Star.trans hr)).le) (fun r hr ↦ (hω₂.2 r (ht₀Star.trans hr)).le)
    (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀Star.trans hr)).1.le)
    (fun r hr ↦ (hB₁.2.2.2.2.1 r (ht₀Star.trans hr)).2.1.le)
    (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀Star.trans hr)).1.le)
    (fun r hr ↦ (hB₂.2.2.2.2.1 r (ht₀Star.trans hr)).2.1.le)
  have hd : 0 < 1 - P.trace + P.det := one_sub_trace_add_det_pos hP hρ
  have h11_nn : 0 ≤ 1 - P 1 1 :=
    sub_nonneg.mpr (diag_lt_one_of_perronRoot_lt_one hP hρ).2.2.le
  have h00_nn : 0 ≤ 1 - P 0 0 :=
    sub_nonneg.mpr (diag_lt_one_of_perronRoot_lt_one hP hρ).1.2.le
  have h01_nn : 0 ≤ P 0 1 := hP 0 1
  have h10_nn : 0 ≤ P 1 0 := hP 1 0
  let C : ℝ := ((1 - P 1 1 + P 0 1) + (P 1 0 + (1 - P 0 0))) / (1 - P.trace + P.det) + 1
  have hC_pos : 0 < C := by positivity
  let w := corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀Star
  let D : ℝ → ℝ :=
    fun r ↦ w r + β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)
  have hg_nn : 0 ≤ weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star ∧
      0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star :=
    ⟨weightedSup_nonneg fun r hr ↦ mul_nonneg (hω₁.2 r (ht₀Star.trans hr)).le
        (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
          mul_nonneg (hq₁.2 s (ht₀Star.trans (hr.trans hs.le))).le (sq_nonneg _))),
      weightedSup_nonneg fun r hr ↦ mul_nonneg (hω₂.2 r (ht₀Star.trans hr)).le
        (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
          mul_nonneg (hq₂.2 s (ht₀Star.trans (hr.trans hs.le))).le (sq_nonneg _)))⟩
  have hw_terms_nn : ∀ t : ℝ, t₀Star ≤ t →
      0 ≤ weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star / ω₁ t ∧
      0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star / ω₂ t ∧
      0 ≤ weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star / ω₂ t ∧
      0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star / ω₁ t := fun t ht ↦
    ⟨div_nonneg hg_nn.1 (hω₁.2 t (ht₀Star.trans ht)).le,
      div_nonneg hg_nn.2 (hω₂.2 t (ht₀Star.trans ht)).le,
      div_nonneg hg_nn.1 (hω₂.2 t (ht₀Star.trans ht)).le,
      div_nonneg hg_nn.2 (hω₁.2 t (ht₀Star.trans ht)).le⟩
  have hh₁_le : ∀ t : ℝ, t₀Star ≤ t →
      hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t ≤ C * w t := by
    intro t ht
    obtain ⟨ht₁, ht₂, ht₃, ht₄⟩ := hw_terms_nn t ht
    have hw_nn : 0 ≤ w t := by dsimp [w, corollaryWeight]; linarith
    have hg₁_t : weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star / ω₁ t ≤ w t := by
      dsimp [w, corollaryWeight]; linarith
    have hg₂_t : weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star / ω₁ t ≤ w t := by
      dsimp [w, corollaryWeight]; linarith
    rw [hDiag₁_def]; dsimp only
    calc ((1 - P 1 1) * (weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star / ω₁ t) +
            P 0 1 * (weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star / ω₁ t)) / (1 - P.trace + P.det)
      _ ≤ ((1 - P 1 1) * w t + P 0 1 * w t) / (1 - P.trace + P.det) :=
          div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hg₁_t h11_nn)
            (mul_le_mul_of_nonneg_left hg₂_t h01_nn)) hd.le
      _ = ((1 - P 1 1 + P 0 1) / (1 - P.trace + P.det)) * w t := by ring
      _ ≤ C * w t := by
          apply mul_le_mul_of_nonneg_right _ hw_nn
          have hnn : 0 ≤ (P 1 0 + (1 - P 0 0)) / (1 - P.trace + P.det) :=
            div_nonneg (add_nonneg h10_nn h00_nn) hd.le
          have hsplit : ((1 - P 1 1 + P 0 1) + (P 1 0 + (1 - P 0 0))) / (1 - P.trace + P.det) =
              (1 - P 1 1 + P 0 1) / (1 - P.trace + P.det) +
                (P 1 0 + (1 - P 0 0)) / (1 - P.trace + P.det) := add_div _ _ _
          dsimp [C]; linarith
  have hh₂_le : ∀ t : ℝ, t₀Star ≤ t →
      hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t ≤ C * w t := by
    intro t ht
    obtain ⟨ht₁, ht₂, ht₃, ht₄⟩ := hw_terms_nn t ht
    have hw_nn : 0 ≤ w t := by dsimp [w, corollaryWeight]; linarith
    have hg₁_t : weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star / ω₂ t ≤ w t := by
      dsimp [w, corollaryWeight]; linarith
    have hg₂_t : weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star / ω₂ t ≤ w t := by
      dsimp [w, corollaryWeight]; linarith
    rw [hDiag₂_def]; dsimp only
    calc (P 1 0 * (weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀Star / ω₂ t) +
            (1 - P 0 0) * (weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀Star / ω₂ t)) /
            (1 - P.trace + P.det)
      _ ≤ (P 1 0 * w t + (1 - P 0 0) * w t) / (1 - P.trace + P.det) :=
          div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hg₁_t h10_nn)
            (mul_le_mul_of_nonneg_left hg₂_t h00_nn)) hd.le
      _ = ((P 1 0 + (1 - P 0 0)) / (1 - P.trace + P.det)) * w t := by ring
      _ ≤ C * w t := by
          apply mul_le_mul_of_nonneg_right _ hw_nn
          have hnn : 0 ≤ (1 - P 1 1 + P 0 1) / (1 - P.trace + P.det) :=
            div_nonneg (add_nonneg h11_nn h01_nn) hd.le
          have hsplit : ((1 - P 1 1 + P 0 1) + (P 1 0 + (1 - P 0 0))) / (1 - P.trace + P.det) =
              (1 - P 1 1 + P 0 1) / (1 - P.trace + P.det) +
                (P 1 0 + (1 - P 0 0)) / (1 - P.trace + P.det) := add_div _ _ _
          dsimp [C]; linarith
  have hh₁₂_le : ∀ t : ℝ, t₀Star ≤ t →
      hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t ≤
        C * (β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) := by
    intro t ht
    rw [hOff_def]
    have hβ_nn : 0 ≤ β₁ t * β₂ t :=
      mul_nonneg (hB₁.2.2.2.2.1 t (ht₀Star.trans ht)).2.1.le
        (hB₂.2.2.2.2.1 t (ht₀Star.trans ht)).2.1.le
    have hpt : ∀ᵐ s ∂volume.restrict (Ioi t),
        α₁ s * α₂ s *
          (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s +
           ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s) ≤
        C * (α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
      have hts := ht.trans hs.le
      have hα_nn : 0 ≤ α₁ s * α₂ s :=
        mul_nonneg (hB₁.2.2.2.2.1 s (ht₀Star.trans hts)).1.le
          (hB₂.2.2.2.2.1 s (ht₀Star.trans hts)).1.le
      have h1 := hh₁_le s hts
      have h2 := hh₂_le s hts
      calc α₁ s * α₂ s *
            (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s +
             ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s)
        _ ≤ α₁ s * α₂ s * (‖A₁₂ s‖ * (C * w s) + ‖A₂₁ s‖ * (C * w s)) := by gcongr
        _ = C * (α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) := by ring
    have hint_lhs := hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht
    have hint_rhs := (htail_int t ht).const_mul C
    calc β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s *
          (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s +
           ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s)
      _ ≤ β₁ t * β₂ t * ∫ s in Ioi t, C * (α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) :=
          mul_le_mul_of_nonneg_left (integral_mono_ae hint_lhs hint_rhs hpt) hβ_nn
      _ = C * (β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) := by
          rw [integral_const_mul]; ring
  have hh_le_CD : ∀ t : ℝ, t₀Star ≤ t →
      hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t ≤ 2 * C * D t := by
    intro t ht
    have hD_nn : 0 ≤ D t := by
      have hw_nn : 0 ≤ w t := corollaryWeight_nonneg hq₁ hq₂ hω₁ hω₂ ht₀Star (ht₀Star.trans ht)
      have hβ_nn : 0 ≤ β₁ t * β₂ t :=
        mul_nonneg (hB₁.2.2.2.2.1 t (ht₀Star.trans ht)).2.1.le
          (hB₂.2.2.2.2.1 t (ht₀Star.trans ht)).2.1.le
      have hint_nn : 0 ≤ ∫ s in Ioi t, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖) :=
        setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
          have hws : 0 ≤ w s :=
            corollaryWeight_nonneg hq₁ hq₂ hω₁ hω₂ ht₀Star (ht₀Star.trans (ht.trans hs.le))
          exact mul_nonneg (mul_nonneg (mul_nonneg
            (hB₁.2.2.2.2.1 s (ht₀Star.trans (ht.trans hs.le))).1.le
            (hB₂.2.2.2.2.1 s (ht₀Star.trans (ht.trans hs.le))).1.le) hws) (by positivity)
      dsimp [D]; positivity
    rw [hBound_def]
    refine max_le ?_ ?_
    · calc hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t +
            hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t
        _ ≤ C * w t + C * (β₁ t * β₂ t *
              ∫ s in Ioi t, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) :=
            add_le_add (hh₁_le t ht) (hh₁₂_le t ht)
        _ = C * D t := by dsimp [D]; ring
        _ ≤ 2 * C * D t := by nlinarith
    · calc hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t +
            hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star t
        _ ≤ C * w t + C * (β₁ t * β₂ t *
              ∫ s in Ioi t, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) :=
            add_le_add (hh₂_le t ht) (hh₁₂_le t ht)
        _ = C * D t := by dsimp [D]; ring
        _ ≤ 2 * C * D t := by nlinarith
  have hh_pos : ∀ s : ℝ, t₀Star ≤ s → 0 < hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star s :=
    fun s hs ↦ hBound_pos_of_admissible hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ ht₀Star hadm hρ hs
  have hD_pos : ∀ s : ℝ, t₀Star ≤ s → 0 < D s := fun s hs ↦
    pos_of_mul_pos_right (lt_of_lt_of_le (hh_pos s hs) (hh_le_CD s hs)) (by positivity)
  have hscale_top : Tendsto (fun t ↦ (2 * C)⁻¹ * ∫ r in t₀Star..t, min (q₁ r) (q₂ r) / D r)
      atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr (by positivity)) hdiv
  refine tendsto_atTop_mono' atTop ?_ hscale_top
  filter_upwards [eventually_ge_atTop t₀Star] with t ht
  rw [← intervalIntegral.integral_const_mul]
  have hq_cont : ContinuousOn (fun r ↦ min (q₁ r) (q₂ r)) (Icc t₀Star t) :=
    (hq₁.1.inf hq₂.1).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀Star))
  have hh_cont : ContinuousOn (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star) (Icc t₀Star t) :=
    (continuousOn_hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁
      (isAdmissibleWeight_mono ht₀Star hω₁) (isAdmissibleWeight_mono ht₀Star hω₂)
      (hB₁.2.1.mono (Ici_subset_Ici.mpr ht₀Star)) (hB₂.2.1.mono (Ici_subset_Ici.mpr ht₀Star))
      (hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t₀Star le_rfl)).mono Icc_subset_Ici_self
  have hD_cont : ContinuousOn D (Icc t₀Star t) := by
    have hw_cont : ContinuousOn w (Icc t₀Star t) :=
      (continuousOn_corollaryWeight hω₁ hω₂ ht₀Star).mono Icc_subset_Ici_self
    have hint_c : ContinuousOn
        (fun r ↦ ∫ s in Ioi r, α₁ s * α₂ s * w s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Icc t₀Star t) :=
      (continuousOn_setIntegral_Ioi (htail_int t₀Star le_rfl)).mono Icc_subset_Ici_self
    exact hw_cont.add
      (((hB₁.2.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀Star))).mul
        (hB₂.2.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀Star)))).mul hint_c)
  have h_iv1 : IntervalIntegrable
      (fun r ↦ (2 * C)⁻¹ * (min (q₁ r) (q₂ r) / D r)) volume t₀Star t :=
    ((hq_cont.div hD_cont fun r hr ↦ (hD_pos r hr.1).ne').const_mul _).intervalIntegrable_of_Icc ht
  have h_iv2 : IntervalIntegrable
      (fun r ↦ min (q₁ r) (q₂ r) / hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star r)
      volume t₀Star t :=
    (hq_cont.div hh_cont fun r hr ↦ (hh_pos r hr.1).ne').intervalIntegrable_of_Icc ht
  refine intervalIntegral.integral_mono_on ht h_iv1 h_iv2 fun r hr ↦ ?_
  have hq_nn : 0 ≤ min (q₁ r) (q₂ r) :=
    le_min (hq₁.2 r (ht₀Star.trans hr.1)).le (hq₂.2 r (ht₀Star.trans hr.1)).le
  calc (2 * C)⁻¹ * (min (q₁ r) (q₂ r) / D r)
    _ = min (q₁ r) (q₂ r) / (2 * C * D r) := by simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ min (q₁ r) (q₂ r) / hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀Star r :=
        div_le_div_of_nonneg_left hq_nn (hh_pos r hr.1) (hh_le_CD r hr.1)

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ in
/-- **Corollary 1, Stability**: if `lim_{t₀ → ∞} Π(t₀) = Π_lim` with
`r_σ(Π_lim) < 1`, admissibility holds eventually, and `inf_{t ≥ tAdm} min(φ₁(t), φ₂(t)) > 0`,
then the coupled system is stable on `[τ, ∞)`. -/
theorem corollary_stable_of_tendsto
    {tAdm : ℝ} (htAdm : τ ≤ tAdm)
    (hadm_ge : ∀ t₀ : ℝ, tAdm ≤ t₀ →
      IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    {P_lim : Matrix (Fin 2) (Fin 2) ℝ}
    (htend : Tendsto (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁) atTop (𝓝 P_lim))
    (hρ_lim : Matrix.perronRoot P_lim < 1)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, tAdm ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) :
    IsStableSystem τ (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  obtain ⟨t₁, ht₁⟩ := eventually_perronRoot_fin_two_lt_one htend hρ_lim
  let t₀Star : ℝ := max tAdm t₁
  exact mainTheorem_stable hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂
    (htAdm.trans (le_max_left _ _)) (hadm_ge t₀Star (le_max_left _ _))
    (ht₁ t₀Star (le_max_right _ _)) hcφ fun t ht ↦ hφ_ge t ((le_max_left _ _).trans ht)

include hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ in
/-- **Corollary 1, Asymptotic Stability (`\label{sledstvie}`, `\eqref{divergence}`)**: if
`lim_{t₀ → ∞} Π(t₀) = Π_lim` with `r_σ(Π_lim) < 1`, admissibility and tail-weight integrability
hold for `t ≥ tAdm`, `inf_{t ≥ tAdm} φ(t) > 0`, and either `φ(t) → ∞` or the tail-weight integral
diverges from `tAdm`, then the coupled system is asymptotically stable on `[τ, ∞)`. -/
theorem corollary_asymptotic_stability_of_tendsto
    {tAdm : ℝ} (htAdm : τ ≤ tAdm)
    (hadm_ge : ∀ t₀ : ℝ, tAdm ≤ t₀ →
      IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀)
    {P_lim : Matrix (Fin 2) (Fin 2) ℝ}
    (htend : Tendsto (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁) atTop (𝓝 P_lim))
    (hρ_lim : Matrix.perronRoot P_lim < 1)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφ_ge : ∀ t : ℝ, tAdm ≤ t → cφ ≤ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t))
    (htail_int : ∀ t : ℝ, tAdm ≤ t →
      IntegrableOn (fun s ↦ α₁ s * α₂ s * corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ tAdm s *
        (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Ioi t) volume)
    (hconv :
      Tendsto (fun t ↦ min (phiWeight q₁ γ₁ δ₁ t) (phiWeight q₂ γ₂ δ₂ t)) atTop atTop ∨
      Tendsto (fun t ↦ ∫ r in tAdm..t,
        min (q₁ r) (q₂ r) / (corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ tAdm r +
          β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s *
            corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ tAdm s * (‖A₁₂ s‖ + ‖A₂₁ s‖)))
        atTop atTop) :
    IsAsymptoticallyStableSystem τ (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  obtain ⟨t₁, ht₁⟩ := eventually_perronRoot_fin_two_lt_one htend hρ_lim
  let t₀Star : ℝ := max tAdm t₁
  have htAdm_star : tAdm ≤ t₀Star := le_max_left _ _
  have hadmAdm := hadm_ge tAdm le_rfl
  have hadmStar := hadm_ge t₀Star htAdm_star
  have hρStar := ht₁ t₀Star (le_max_right _ _)
  let wAdm := corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ tAdm
  let wStar := corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ t₀Star
  have hw_le : ∀ s : ℝ, tAdm ≤ s → 0 ≤ wStar s ∧ wStar s ≤ wAdm s := fun s hs ↦ by
    have hsτ := htAdm.trans hs
    have hws_nn : 0 ≤ wStar s := corollaryWeight_nonneg hq₁ hq₂ hω₁ hω₂ (htAdm.trans htAdm_star) hsτ
    have hg1_le := weightedSup_antitone (f := gWeight q₁ α₁ β₁) (ω := ω₁) htAdm_star
      hadmAdm.2.2.2.2.1
    have hg2_le := weightedSup_antitone (f := gWeight q₂ α₂ β₂) (ω := ω₂) htAdm_star
      hadmAdm.2.2.2.2.2.1
    refine ⟨hws_nn, ?_⟩
    dsimp [wStar, wAdm, corollaryWeight]
    have h1 := div_le_div_of_nonneg_right hg1_le (hω₁.2 s hsτ).le
    have h2 := div_le_div_of_nonneg_right hg2_le (hω₂.2 s hsτ).le
    have h3 := div_le_div_of_nonneg_right hg1_le (hω₂.2 s hsτ).le
    have h4 := div_le_div_of_nonneg_right hg2_le (hω₁.2 s hsτ).le
    linarith
  have htail_star : ∀ t : ℝ, t₀Star ≤ t →
      IntegrableOn (fun s ↦ α₁ s * α₂ s * wStar s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Ioi t) volume := by
    intro t ht
    have hmeas_ops : AEStronglyMeasurable (fun s ↦ ‖A₁₂ s‖ + ‖A₂₁ s‖)
        (volume.restrict (Ioi t)) := by
      have hunion : (⋃ n : ℕ, Ioc t (t + n + 1)) = Ioi t := by
        ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
        exact ⟨fun ⟨_, h, _⟩ ↦ h,
          fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt (s - t); ⟨n, hs, by linarith⟩⟩
      rw [← hunion, aestronglyMeasurable_iUnion_iff]
      intro n
      have hτt : τ ≤ t := htAdm.trans (htAdm_star.trans ht)
      have hle : t ≤ t + n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ((h₁₂.aestronglyMeasurable hτt hle).norm.add
        (h₂₁.aestronglyMeasurable hτt hle).norm).mono_set Ioc_subset_Icc_self
    have hmeas_pre : AEStronglyMeasurable (fun s ↦ α₁ s * α₂ s * wStar s)
        (volume.restrict (Ioi t)) := by
      have hτt : τ ≤ t := htAdm.trans (htAdm_star.trans ht)
      have hcont : ContinuousOn (fun s ↦ α₁ s * α₂ s * wStar s) (Ioi t) :=
        (((hB₁.1.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hτt))).mul
          (hB₂.1.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hτt)))).mul
          ((continuousOn_corollaryWeight hω₁ hω₂ (htAdm.trans htAdm_star)).mono
            (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine (htail_int t (htAdm_star.trans ht)).mono' (hmeas_pre.mul hmeas_ops) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
    have hts := htAdm_star.trans (ht.trans hs.le)
    have hτs := htAdm.trans hts
    obtain ⟨hws_nn, hws_le⟩ := hw_le s hts
    have hα_nn : 0 ≤ α₁ s * α₂ s :=
      mul_nonneg (hB₁.2.2.2.2.1 s hτs).1.le (hB₂.2.2.2.2.1 s hτs).1.le
    have hprod_nn : 0 ≤ α₁ s * α₂ s * wStar s * (‖A₁₂ s‖ + ‖A₂₁ s‖) := by positivity
    rw [Real.norm_of_nonneg hprod_nn]
    gcongr
  refine corollary_tail_asymptotic_stability hW₁ hW₂ h₁₂ h₂₁ hpos₁₂ hpos₂₁ hB₁ hB₂
    hq₁ hq₂ hω₁ hω₂ (htAdm.trans htAdm_star) hadmStar hρStar hcφ
    (fun t ht ↦ hφ_ge t (htAdm_star.trans ht)) htail_star (hconv.imp_right fun hdiv ↦ ?_)
  let DAdm : ℝ → ℝ :=
    fun r ↦ wAdm r + β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s * wAdm s * (‖A₁₂ s‖ + ‖A₂₁ s‖)
  let DStar : ℝ → ℝ :=
    fun r ↦ wStar r + β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s * wStar s * (‖A₁₂ s‖ + ‖A₂₁ s‖)
  let fAdm : ℝ → ℝ := fun r ↦ min (q₁ r) (q₂ r) / DAdm r
  let fStar : ℝ → ℝ := fun r ↦ min (q₁ r) (q₂ r) / DStar r
  have hw_pos_of : ∀ {s₀ r : ℝ}, τ ≤ s₀ → s₀ ≤ r →
      IntegrableOn (fun s ↦ q₁ s * α₁ s ^ 2) (Ioi s₀) volume →
      BddAbove ((fun p ↦ ω₁ p * gWeight q₁ α₁ β₁ p) '' Ici s₀) →
      0 < corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ r := by
    intro s₀ r hs₀ hsr hint₁ hbdd₁
    have hτr := hs₀.trans hsr
    have hg₁_pos : 0 < weightedSup ω₁ (gWeight q₁ α₁ β₁) s₀ := by
      refine lt_of_lt_of_le ?_ (mul_apply_le_weightedSup hbdd₁ le_rfl)
      rw [gWeight_def]
      refine mul_pos (hω₁.2 s₀ hs₀) (mul_pos (sq_pos_of_pos (hB₁.2.2.2.2.1 s₀ hs₀).2.1) ?_)
      have hnn : ∀ᵐ s ∂volume.restrict (Ioi s₀), 0 ≤ q₁ s * α₁ s ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : s₀ < s)
        exact mul_nonneg (hq₁.2 s (hs₀.trans hs.le)).le (sq_nonneg _)
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint₁]
      have hsub : Ioi s₀ ⊆ (Function.support fun x ↦ q₁ x * α₁ x ^ 2) ∩ Ioi s₀ :=
        fun s (hs : s₀ < s) ↦
          ⟨(mul_pos (hq₁.2 s (hs₀.trans hs.le))
            (sq_pos_of_pos (hB₁.2.2.2.2.1 s (hs₀.trans hs.le)).1)).ne', hs⟩
      exact lt_of_lt_of_le (by simp only [Real.volume_Ioi, ENNReal.zero_lt_top]) (measure_mono hsub)
    have hg₂_nn : 0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) s₀ :=
      weightedSup_nonneg fun p hp ↦ mul_nonneg (hω₂.2 p (hs₀.trans hp)).le
        (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
          mul_nonneg (hq₂.2 u (hs₀.trans (hp.trans hu.le))).le (sq_nonneg _)))
    dsimp [corollaryWeight]
    have t1 : 0 < weightedSup ω₁ (gWeight q₁ α₁ β₁) s₀ / ω₁ r := div_pos hg₁_pos (hω₁.2 r hτr)
    have t2 : 0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) s₀ / ω₂ r := div_nonneg hg₂_nn (hω₂.2 r hτr).le
    have t3 : 0 ≤ weightedSup ω₁ (gWeight q₁ α₁ β₁) s₀ / ω₂ r :=
      div_nonneg hg₁_pos.le (hω₂.2 r hτr).le
    have t4 : 0 ≤ weightedSup ω₂ (gWeight q₂ α₂ β₂) s₀ / ω₁ r := div_nonneg hg₂_nn (hω₁.2 r hτr).le
    linarith
  have hD_pos_of : ∀ {s₀ r : ℝ}, τ ≤ s₀ → s₀ ≤ r →
      0 < corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ r →
      0 < corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ r +
        β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s *
          corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ s * (‖A₁₂ s‖ + ‖A₂₁ s‖) := by
    intro s₀ r hs₀ hsr hwr
    have hτr := hs₀.trans hsr
    have hint_nn : 0 ≤ β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s *
        corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ s * (‖A₁₂ s‖ + ‖A₂₁ s‖) :=
      mul_nonneg (mul_nonneg (hB₁.2.2.2.2.1 r hτr).2.1.le (hB₂.2.2.2.2.1 r hτr).2.1.le)
        (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
          have hτs := hτr.trans hs.le
          have hws : 0 ≤ corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ s :=
            corollaryWeight_nonneg hq₁ hq₂ hω₁ hω₂ hs₀ hτs
          exact mul_nonneg (mul_nonneg (mul_nonneg
            (hB₁.2.2.2.2.1 s hτs).1.le (hB₂.2.2.2.2.1 s hτs).1.le) hws) (by positivity))
    linarith
  have hcont_D_of : ∀ {s₀ : ℝ} (hs₀ : τ ≤ s₀),
      IntegrableOn (fun s ↦ α₁ s * α₂ s * corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ s *
        (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Ioi s₀) volume →
      ContinuousOn (fun r ↦ corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ r +
        β₁ r * β₂ r * ∫ s in Ioi r, α₁ s * α₂ s *
          corollaryWeight q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ s₀ s * (‖A₁₂ s‖ + ‖A₂₁ s‖)) (Ici s₀) := by
    intro s₀ hs₀ htail
    exact (continuousOn_corollaryWeight hω₁ hω₂ hs₀).add
      (((hB₁.2.1.mono (Ici_subset_Ici.mpr hs₀)).mul
        (hB₂.2.1.mono (Ici_subset_Ici.mpr hs₀))).mul (continuousOn_setIntegral_Ioi htail))
  have hDAdm_pos : ∀ r : ℝ, tAdm ≤ r → 0 < DAdm r := fun r hr ↦
    hD_pos_of htAdm hr (hw_pos_of htAdm hr (hadmAdm.2.2.1 tAdm le_rfl) hadmAdm.2.2.2.2.1)
  have hDStar_pos : ∀ r : ℝ, t₀Star ≤ r → 0 < DStar r := fun r hr ↦
    hD_pos_of (htAdm.trans htAdm_star) hr
      (hw_pos_of (htAdm.trans htAdm_star) hr (hadmStar.2.2.1 t₀Star le_rfl) hadmStar.2.2.2.2.1)
  have hcont_DAdm : ContinuousOn DAdm (Ici tAdm) := hcont_D_of htAdm (htail_int tAdm le_rfl)
  have hcont_DStar : ContinuousOn DStar (Ici t₀Star) :=
    hcont_D_of (htAdm.trans htAdm_star) (htail_star t₀Star le_rfl)
  have hf_iv_init : IntervalIntegrable fAdm volume tAdm t₀Star :=
    (((hq₁.1.inf hq₂.1).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htAdm))).div
      (hcont_DAdm.mono Icc_subset_Ici_self)
      fun r hr ↦ (hDAdm_pos r hr.1).ne').intervalIntegrable_of_Icc htAdm_star
  have hf_adm_tail : ∀ t : ℝ, t₀Star ≤ t → IntervalIntegrable fAdm volume t₀Star t := fun t ht ↦
    (((hq₁.1.inf hq₂.1).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (htAdm.trans htAdm_star)))).div
      (hcont_DAdm.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htAdm_star)))
      fun r hr ↦ (hDAdm_pos r (htAdm_star.trans hr.1)).ne').intervalIntegrable_of_Icc ht
  have hdiv_shift : Tendsto (fun t ↦ ∫ r in t₀Star..t, fAdm r) atTop atTop := by
    have hev : (fun t ↦ ∫ r in t₀Star..t, fAdm r) =ᶠ[atTop]
        fun t ↦ (∫ r in tAdm..t, fAdm r) - ∫ r in tAdm..t₀Star, fAdm r := by
      filter_upwards [eventually_ge_atTop t₀Star] with t ht
      have hadd := intervalIntegral.integral_add_adjacent_intervals hf_iv_init (hf_adm_tail t ht)
      linarith
    rw [tendsto_congr' hev]
    simpa only [sub_eq_add_neg] using hdiv.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hdiv_shift
  filter_upwards [eventually_ge_atTop t₀Star] with t ht
  have hf_star_iv : IntervalIntegrable fStar volume t₀Star t :=
    (((hq₁.1.inf hq₂.1).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (htAdm.trans htAdm_star)))).div
      (hcont_DStar.mono Icc_subset_Ici_self)
      fun r hr ↦ (hDStar_pos r hr.1).ne').intervalIntegrable_of_Icc ht
  refine intervalIntegral.integral_mono_on ht (hf_adm_tail t ht) hf_star_iv fun r hr ↦ ?_
  have hD_le : DStar r ≤ DAdm r := by
    have hτr := htAdm.trans (htAdm_star.trans hr.1)
    have hβ_nn : 0 ≤ β₁ r * β₂ r :=
      mul_nonneg (hB₁.2.2.2.2.1 r hτr).2.1.le (hB₂.2.2.2.2.1 r hτr).2.1.le
    have hint_le :
        ∫ s in Ioi r, α₁ s * α₂ s * wStar s * (‖A₁₂ s‖ + ‖A₂₁ s‖) ≤
          ∫ s in Ioi r, α₁ s * α₂ s * wAdm s * (‖A₁₂ s‖ + ‖A₂₁ s‖) := by
      refine integral_mono_ae (htail_star r hr.1) (htail_int r (htAdm_star.trans hr.1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : r < s)
      have hα_nn : 0 ≤ α₁ s * α₂ s :=
        mul_nonneg (hB₁.2.2.2.2.1 s (hτr.trans hs.le)).1.le
          (hB₂.2.2.2.2.1 s (hτr.trans hs.le)).1.le
      have hws := (hw_le s (htAdm_star.trans (hr.1.trans hs.le))).2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hws hα_nn) (by positivity)
    have h1 := (hw_le r (htAdm_star.trans hr.1)).2
    have h2 := mul_le_mul_of_nonneg_left hint_le hβ_nn
    dsimp [DStar, DAdm]; linarith
  have hq_nn : 0 ≤ min (q₁ r) (q₂ r) :=
    le_min (hq₁.2 r (htAdm.trans (htAdm_star.trans hr.1))).le
      (hq₂.2 r (htAdm.trans (htAdm_star.trans hr.1))).le
  exact div_le_div_of_nonneg_left hq_nn (hDStar_pos r hr.1) hD_le

end UniformAndCorollary

section OvershootWitness

private lemma evolutionOp_neg_id (t s : ℝ) :
    evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s =
      Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ := by
  let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.ext; intro x
  let z : ℝ → ℝ := fun r ↦ Real.exp (-(r - s)) * x
  have hzd : ∀ r : ℝ, HasDerivAt z (A r (z r)) r := fun r ↦ by
    refine (((((hasDerivAt_id r).sub_const s).neg).exp).mul_const x).congr_deriv ?_
    dsimp only [z, A]
    simp only [Pi.neg_apply, id_eq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun r ↦ (hzd r).continuousAt
  have hA_cont : Continuous A := continuous_const
  have hint : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A τ (z τ) := fun r _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hzd τ)
      ((hA_cont.clm_apply hz_cont).intervalIntegrable s r), add_sub_cancel]
  have hprop := ODE.eq_l1LinearPropagator_apply hA_cont.aestronglyMeasurable
    hA_cont.norm.continuousOn.integrableOn_uIcc hz_cont.continuousOn hint
  have hzs : z s = x := by
    dsimp only [z]
    rw [sub_self, neg_zero, Real.exp_zero, one_mul]
  rw [hzs] at hprop
  rw [evolutionOp_def]
  change ODE.l1LinearPropagator A t s x = z t
  exact hprop.symm

private lemma norm_smul_id_real (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

private lemma hasDerivAt_neg_half_exp_neg_two (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -Real.exp (-2 * r) / 2) (Real.exp (-2 * s)) s := by
  refine ((((hasDerivAt_id s).const_mul (-2 : ℝ)).exp.neg).div_const 2).congr_deriv ?_
  simp only [id_eq]
  ring

private lemma tendsto_neg_half_exp_neg_two_atTop :
    Tendsto (fun s : ℝ ↦ -Real.exp (-2 * s) / 2) atTop (𝓝 0) := by
  have hpos : Tendsto (fun s : ℝ ↦ (2 : ℝ) * s) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have h2 : Tendsto (fun s : ℝ ↦ -2 * s) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hpos).congr fun s ↦ (neg_mul 2 s).symm
  have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have hdiv := (hlim.neg).div_const 2
  rwa [neg_zero, zero_div] at hdiv

private lemma integrableOn_Ioi_exp_neg_two (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-2 * s)) (Ioi t) volume :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := fun s ↦ -Real.exp (-2 * s) / 2) (g' := fun s ↦ Real.exp (-2 * s)) (a := t) (l := 0)
    (fun s _ ↦ hasDerivAt_neg_half_exp_neg_two s)
    (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_half_exp_neg_two_atTop

private lemma integral_Ioi_exp_neg_two (t : ℝ) :
    ∫ s in Ioi t, Real.exp (-2 * s) = Real.exp (-2 * t) / 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun s ↦ -Real.exp (-2 * s) / 2) (g' := fun s ↦ Real.exp (-2 * s)) (a := t) (l := 0)
    (fun s _ ↦ hasDerivAt_neg_half_exp_neg_two s)
    (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_half_exp_neg_two_atTop
  exact h.trans (by ring)

/-- Non-degenerate unconditional witness illustrating `mainTheorem_asymptoticallyStable` when
`1 < α₁(t) β₁(t)` (`α₁(t) β₁(t) = 2`): on `H₁ = H₂ = ℝ` with `K₁ = K₂ = ProperCone.positive ℝ ℝ`,
`A₁₁ = A₂₂ = -id`, `A₁₂ = A₂₁ = (1 / 2) • id`, `α₁(t) = 2 e^{-t}`, `β₁(s) = e^s`,
`α₂(t) = e^{-t}`, `β₂(s) = e^s`, `γᵢ(t) = e^t`, `δᵢ(s) = e^{-s}`, and `qᵢ = ωᵢ = 1`, we have
`Π(t₀) = [[1/2, 1/2], [1/4, 1/4]]` with `perronRoot (Π(0)) = 3 / 4 < 1`, `φᵢ(t) = 1 / 2`,
`h₁₁ = 7`, `h₂₂ = 3`, `h₁₂ = 5`, `h = 12`, and `IsAsymptoticallyStableSystem 0`. -/
theorem overshoot_gain_stability_witness :
    let K₁ : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let K₂ : ProperCone ℝ ℝ := ProperCone.positive ℝ ℝ
    let A₁₁ : ℝ → ℝ →L[ℝ] ℝ := fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let A₂₂ : ℝ → ℝ →L[ℝ] ℝ := fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let A₁₂ : ℝ → ℝ →L[ℝ] ℝ := fun _ : ℝ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let A₂₁ : ℝ → ℝ →L[ℝ] ℝ := fun _ : ℝ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let α₁ : ℝ → ℝ := fun t : ℝ ↦ 2 * Real.exp (-t)
    let β₁ : ℝ → ℝ := fun s : ℝ ↦ Real.exp s
    let γ₁ : ℝ → ℝ := fun t : ℝ ↦ Real.exp t
    let δ₁ : ℝ → ℝ := fun s : ℝ ↦ Real.exp (-s)
    let α₂ : ℝ → ℝ := fun t : ℝ ↦ Real.exp (-t)
    let β₂ : ℝ → ℝ := fun s : ℝ ↦ Real.exp s
    let γ₂ : ℝ → ℝ := fun t : ℝ ↦ Real.exp t
    let δ₂ : ℝ → ℝ := fun s : ℝ ↦ Real.exp (-s)
    let q₁ : ℝ → ℝ := fun _ : ℝ ↦ (1 : ℝ)
    let q₂ : ℝ → ℝ := fun _ : ℝ ↦ (1 : ℝ)
    let ω₁ : ℝ → ℝ := fun _ : ℝ ↦ (1 : ℝ)
    let ω₂ : ℝ → ℝ := fun _ : ℝ ↦ (1 : ℝ)
    (∀ t : ℝ, 1 < α₁ t * β₁ t) ∧
    (IsWazewskiSystem 0 A₁₁ K₁ ∧ IsWazewskiSystem 0 A₂₂ K₂) ∧
    (IsLocBochnerIntegrableFrom 0 A₁₂ ∧ IsLocBochnerIntegrableFrom 0 A₂₁) ∧
    ((∀ s : ℝ, 0 ≤ s → IsConePositiveOp K₂ K₁ (A₁₂ s)) ∧
      (∀ s : ℝ, 0 ≤ s → IsConePositiveOp K₁ K₂ (A₂₁ s))) ∧
    (IsDecoupledEvolutionBound 0 A₁₁ α₁ β₁ γ₁ δ₁ ∧
      IsDecoupledEvolutionBound 0 A₂₂ α₂ β₂ γ₂ δ₂) ∧
    (IsAdmissibleWeight 0 q₁ ∧ IsAdmissibleWeight 0 q₂ ∧
      IsAdmissibleWeight 0 ω₁ ∧ IsAdmissibleWeight 0 ω₂) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ →
      IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ →
      integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ =
        mat2x2 (1 / 2) (1 / 2) (1 / 4) (1 / 4)) ∧
    (Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ 0) = 3 / 4 ∧
      Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ 0) < 1) ∧
    IsAsymptoticallyStableSystem 0 (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
  intro K₁ K₂ A₁₁ A₂₂ A₁₂ A₂₁ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ q₁ q₂ ω₁ ω₂
  have hexp_cancel (r : ℝ) : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_neg_sq (s : ℝ) : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp_sq_cancel (r : ℝ) : Real.exp r ^ 2 * Real.exp (-2 * r) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show r + r + -2 * r = 0 by ring, Real.exp_zero]
  have hnorm_half : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 1 / 2 := by
    rw [norm_smul_id_real, abs_of_pos (by norm_num)]
  have hover : ∀ t : ℝ, 1 < α₁ t * β₁ t := fun t ↦ by
    dsimp only [α₁, β₁]
    rw [mul_assoc, hexp_cancel t, mul_one]
    norm_num
  have hW₁ : IsWazewskiSystem 0 A₁₁ K₁ :=
    ⟨ContinuousOn.isLocBochnerIntegrableFrom (continuousOn_const : ContinuousOn A₁₁ (Ici 0)),
      isGeneratingProperCone_positive_real, isSelfDual_positive_real,
      fun t s _ _ x hx ↦ by
        rw [ProperCone.mem_positive] at hx ⊢
        change 0 ≤ evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s x
        rw [evolutionOp_neg_id]
        exact mul_nonneg (Real.exp_pos _).le hx⟩
  have hW₂ : IsWazewskiSystem 0 A₂₂ K₂ := hW₁
  have h12_loc : IsLocBochnerIntegrableFrom 0 A₁₂ :=
    ContinuousOn.isLocBochnerIntegrableFrom (continuousOn_const : ContinuousOn A₁₂ (Ici 0))
  have h21_loc : IsLocBochnerIntegrableFrom 0 A₂₁ := h12_loc
  have hpos₁₂ : ∀ s : ℝ, 0 ≤ s → IsConePositiveOp K₂ K₁ (A₁₂ s) := fun _ _ x hx ↦ by
    rw [ProperCone.mem_positive] at hx ⊢
    change 0 ≤ (1 / 2 : ℝ) * x
    exact mul_nonneg (by norm_num) hx
  have hpos₂₁ : ∀ s : ℝ, 0 ≤ s → IsConePositiveOp K₁ K₂ (A₂₁ s) := hpos₁₂
  have hB₁ : IsDecoupledEvolutionBound 0 A₁₁ α₁ β₁ γ₁ δ₁ := by
    refine ⟨(continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn,
      Real.continuous_exp.continuousOn, Real.continuous_exp.continuousOn,
      (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun t _ ↦ ⟨mul_pos (by norm_num) (Real.exp_pos _), Real.exp_pos _,
        Real.exp_pos _, Real.exp_pos _⟩, ?_, ?_⟩
    · intro t s _ _
      change ‖evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s‖ ≤ α₁ t * β₁ s
      rw [evolutionOp_neg_id, norm_smul_id_real, abs_of_pos (Real.exp_pos _)]
      have hexp : α₁ t * β₁ s = 2 * Real.exp (-(t - s)) := by
        dsimp only [α₁, β₁]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hexp]
      linarith [Real.exp_pos (-(t - s))]
    · intro t s _ _
      change ‖evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s‖ ≤
        (γ₁ t)⁻¹ * (δ₁ s)⁻¹
      rw [evolutionOp_neg_id, norm_smul_id_real, abs_of_pos (Real.exp_pos _)]
      dsimp only [γ₁, δ₁]
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
  have hB₂ : IsDecoupledEvolutionBound 0 A₂₂ α₂ β₂ γ₂ δ₂ := by
    refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn,
      Real.continuous_exp.continuousOn, Real.continuous_exp.continuousOn,
      (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun t _ ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩, ?_, ?_⟩
    · intro t s _ _
      change ‖evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s‖ ≤ α₂ t * β₂ s
      rw [evolutionOp_neg_id, norm_smul_id_real, abs_of_pos (Real.exp_pos _)]
      dsimp only [α₂, β₂]
      rw [← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
    · intro t s _ _
      change ‖evolutionOp (fun _ : ℝ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t s‖ ≤
        (γ₂ t)⁻¹ * (δ₂ s)⁻¹
      rw [evolutionOp_neg_id, norm_smul_id_real, abs_of_pos (Real.exp_pos _)]
      dsimp only [γ₂, δ₂]
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
  have hq₁ : IsAdmissibleWeight 0 q₁ := ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩
  have hq₂ : IsAdmissibleWeight 0 q₂ := hq₁
  have hω₁ : IsAdmissibleWeight 0 ω₁ := hq₁
  have hω₂ : IsAdmissibleWeight 0 ω₂ := hq₁
  have hphi₁_eq (t : ℝ) : phiWeight q₁ γ₁ δ₁ t = 1 / 2 := by
    rw [phiWeight_def,
      show (fun s ↦ q₁ s * δ₁ s ^ 2) = fun s ↦ Real.exp (-2 * s) from funext fun s ↦ by
        dsimp only [q₁, δ₁]; rw [one_mul, hexp_neg_sq],
      integral_Ioi_exp_neg_two]
    dsimp only [γ₁]
    rw [← mul_div_assoc, hexp_sq_cancel t]
  have hphi₂_eq (t : ℝ) : phiWeight q₂ γ₂ δ₂ t = 1 / 2 := hphi₁_eq t
  have hg₁_eq (t : ℝ) : gWeight q₁ α₁ β₁ t = 2 := by
    rw [gWeight_def,
      show (fun s ↦ q₁ s * α₁ s ^ 2) = fun s ↦ (4 : ℝ) * Real.exp (-2 * s) from
        funext fun s ↦ by dsimp only [q₁, α₁]; rw [one_mul, mul_pow, hexp_neg_sq]; norm_num,
      integral_const_mul, integral_Ioi_exp_neg_two]
    dsimp only [β₁]
    rw [show Real.exp t ^ 2 * ((4 : ℝ) * (Real.exp (-2 * t) / 2)) =
        2 * (Real.exp t ^ 2 * Real.exp (-2 * t)) by ring,
      hexp_sq_cancel t, mul_one]
  have hg₂_eq (t : ℝ) : gWeight q₂ α₂ β₂ t = 1 / 2 := by
    rw [gWeight_def]
    change γ₂ t ^ 2 * ∫ s in Ioi t, q₂ s * δ₂ s ^ 2 = 1 / 2
    rw [← phiWeight_def]
    exact hphi₂_eq t
  have hws_const {ω f : ℝ → ℝ} (c t₀ : ℝ) (h : ∀ t : ℝ, ω t * f t = c) :
      BddAbove ((fun t ↦ ω t * f t) '' Ici t₀) ∧ weightedSup ω f t₀ = c := by
    have himg : (fun t ↦ ω t * f t) '' Ici t₀ = {c} := by
      rw [show (fun t ↦ ω t * f t) = fun _ ↦ c from funext h]
      exact nonempty_Ici.image_const c
    exact ⟨by rw [himg]; exact bddAbove_singleton, by rw [weightedSup_def, himg, csSup_singleton]⟩
  have hg₁_props (t₀ : ℝ) := hws_const (ω := ω₁) (f := gWeight q₁ α₁ β₁) 2 t₀
    fun t ↦ by dsimp only [ω₁]; rw [one_mul, hg₁_eq t]
  have hg₂_props (t₀ : ℝ) := hws_const (ω := ω₂) (f := gWeight q₂ α₂ β₂) (1 / 2) t₀
    fun t ↦ by dsimp only [ω₂]; rw [one_mul, hg₂_eq t]
  have hinner_00 (p : ℝ) : α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p = Real.exp (-2 * p) := by
    dsimp only [α₁, α₂, A₁₂, ω₁]
    rw [hnorm_half, div_one,
      show 2 * Real.exp (-p) * Real.exp (-p) * (1 / 2) = Real.exp (-p) * Real.exp (-p) by ring,
      ← Real.exp_add]
    congr 1
    ring
  have hinner_01 (p : ℝ) : α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p = Real.exp (-2 * p) := hinner_00 p
  have hinner_10 (p : ℝ) : α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p = Real.exp (-2 * p) := by
    rw [mul_comm (α₂ p) (α₁ p)]
    exact hinner_00 p
  have hinner_11 (p : ℝ) : α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p = Real.exp (-2 * p) := hinner_10 p
  have houter_00_fn (s : ℝ) :
      α₁ s * ‖A₂₁ s‖ * β₂ s * ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p =
        (1 / 2 : ℝ) * Real.exp (-2 * s) := by
    simp_rw [hinner_00, integral_Ioi_exp_neg_two]
    dsimp only [α₁, A₂₁, β₂]
    rw [hnorm_half,
      show 2 * Real.exp (-s) * (1 / 2) * Real.exp s * (Real.exp (-2 * s) / 2) =
        (1 / 2 : ℝ) * (Real.exp (-s) * Real.exp s) * Real.exp (-2 * s) by ring,
      hexp_cancel s, mul_one]
  have houter_01_fn (s : ℝ) :
      α₁ s * ‖A₂₁ s‖ * β₂ s * ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p =
        (1 / 2 : ℝ) * Real.exp (-2 * s) := houter_00_fn s
  have houter_10_fn (s : ℝ) :
      α₂ s * ‖A₁₂ s‖ * β₁ s * ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p =
        (1 / 4 : ℝ) * Real.exp (-2 * s) := by
    simp_rw [hinner_10, integral_Ioi_exp_neg_two]
    dsimp only [α₂, A₁₂, β₁]
    rw [hnorm_half,
      show Real.exp (-s) * (1 / 2) * Real.exp s * (Real.exp (-2 * s) / 2) =
        (1 / 4 : ℝ) * (Real.exp (-s) * Real.exp s) * Real.exp (-2 * s) by ring,
      hexp_cancel s, mul_one]
  have houter_11_fn (s : ℝ) :
      α₂ s * ‖A₁₂ s‖ * β₁ s * ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p =
        (1 / 4 : ℝ) * Real.exp (-2 * s) := houter_10_fn s
  have hcore_00 (t : ℝ) :
      ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
        ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) = 1 / 4 := by
    simp_rw [houter_00_fn, integral_const_mul, integral_Ioi_exp_neg_two]
    dsimp only [ω₁, β₁]
    rw [one_mul,
      show Real.exp t ^ 2 * ((1 / 2 : ℝ) * (Real.exp (-2 * t) / 2)) =
        (1 / 4 : ℝ) * (Real.exp t ^ 2 * Real.exp (-2 * t)) by ring,
      hexp_sq_cancel t, mul_one]
  have hcore_01 (t : ℝ) :
      ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
        ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) = 1 / 4 := hcore_00 t
  have hcore_10 (t : ℝ) :
      ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
        ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p) = 1 / 8 := by
    simp_rw [houter_10_fn, integral_const_mul, integral_Ioi_exp_neg_two]
    dsimp only [ω₂, β₂]
    rw [one_mul,
      show Real.exp t ^ 2 * ((1 / 4 : ℝ) * (Real.exp (-2 * t) / 2)) =
        (1 / 8 : ℝ) * (Real.exp t ^ 2 * Real.exp (-2 * t)) by ring,
      hexp_sq_cancel t, mul_one]
  have hcore_11 (t : ℝ) :
      ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
        ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p) = 1 / 8 := hcore_10 t
  have hg00_props (t₀ : ℝ) := hws_const (ω := ω₁)
    (f := fun t ↦ β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
      ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) (1 / 4) t₀ hcore_00
  have hg01_props (t₀ : ℝ) := hws_const (ω := ω₁)
    (f := fun t ↦ β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
      ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) (1 / 4) t₀ hcore_01
  have hg10_props (t₀ : ℝ) := hws_const (ω := ω₂)
    (f := fun t ↦ β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
      ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p) (1 / 8) t₀ hcore_10
  have hg11_props (t₀ : ℝ) := hws_const (ω := ω₂)
    (f := fun t ↦ β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
      ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p) (1 / 8) t₀ hcore_11
  have hP00 (t₀ : ℝ) : integralGainDiag ω₁ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ = 1 / 2 := by
    rw [integralGainDiag_def, (hg00_props t₀).2]
    norm_num
  have hP01 (t₀ : ℝ) : integralGainOff ω₁ ω₂ α₁ β₁ α₂ β₂ A₂₁ t₀ = 1 / 2 := by
    rw [integralGainOff_def, (hg01_props t₀).2]
    norm_num
  have hP10 (t₀ : ℝ) : integralGainOff ω₂ ω₁ α₂ β₂ α₁ β₁ A₁₂ t₀ = 1 / 4 := by
    rw [integralGainOff_def, (hg10_props t₀).2]
    norm_num
  have hP11 (t₀ : ℝ) : integralGainDiag ω₂ α₂ β₂ α₁ β₁ A₂₁ A₁₂ t₀ = 1 / 4 := by
    rw [integralGainDiag_def, (hg11_props t₀).2]
    norm_num
  have hmat {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (hc : c₁ = c₂) (hd : d₁ = d₂) : mat2x2 a₁ b₁ c₁ d₁ = mat2x2 a₂ b₂ c₂ d₂ := by
    subst ha hb hc hd
    rfl
  have hP_eq (t₀ : ℝ) :
      integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ =
        mat2x2 (1 / 2) (1 / 2) (1 / 4) (1 / 4) := by
    rw [integralGainMatrix_def]
    exact hmat (hP00 t₀) (hP01 t₀) (hP10 t₀) (hP11 t₀)
  have hρ0_eq :
      Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ 0) = 3 / 4 := by
    rw [hP_eq 0]
    have hnn : ∀ i j, 0 ≤ mat2x2 (1 / 2 : ℝ) (1 / 2) (1 / 4) (1 / 4) i j := by
      rw [mat2x2_nonneg_iff]
      norm_num
    have hdet : (mat2x2 (1 / 2 : ℝ) (1 / 2) (1 / 4) (1 / 4)).det = 0 := by
      rw [mat2x2_det]
      norm_num
    rw [perronRoot_fin_two_eq_trace_of_det_eq_zero hnn hdet, mat2x2_trace]
    norm_num
  have hρ0_lt :
      Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ 0) < 1 := by
    rw [hρ0_eq]
    norm_num
  have hhDiag₁_eq (t₀ s : ℝ) :
      hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s = 7 := by
    rw [hDiag₁_def, hP_eq t₀, (hg₁_props t₀).2, (hg₂_props t₀).2]
    dsimp only [ω₁]
    simp only [mat2x2_apply_one_one, mat2x2_apply_zero_one, mat2x2_trace, mat2x2_det]
    norm_num
  have hhDiag₂_eq (t₀ s : ℝ) :
      hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s = 3 := by
    rw [hDiag₂_def, hP_eq t₀, (hg₁_props t₀).2, (hg₂_props t₀).2]
    dsimp only [ω₂]
    simp only [mat2x2_apply_one_zero, mat2x2_apply_zero_zero, mat2x2_trace, mat2x2_det]
    norm_num
  have htail_fn (t₀ s : ℝ) :
      α₁ s * α₂ s * (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
        ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s) =
        (10 : ℝ) * Real.exp (-2 * s) := by
    rw [hhDiag₁_eq t₀ s, hhDiag₂_eq t₀ s]
    dsimp only [α₁, α₂, A₁₂, A₂₁]
    rw [hnorm_half,
      show 2 * Real.exp (-s) * Real.exp (-s) * (1 / 2 * 7 + 1 / 2 * 3) =
        (10 : ℝ) * (Real.exp (-s) * Real.exp (-s)) by ring,
      ← Real.exp_add]
    congr 2
    ring
  have hhOff_eq (t₀ s : ℝ) : hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s = 5 := by
    rw [hOff_def,
      show (fun r ↦ α₁ r * α₂ r *
          (‖A₁₂ r‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ r +
           ‖A₂₁ r‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ r)) =
        fun r ↦ (10 : ℝ) * Real.exp (-2 * r) from funext (htail_fn t₀),
      integral_const_mul, integral_Ioi_exp_neg_two]
    dsimp only [β₁, β₂]
    rw [show Real.exp s * Real.exp s * ((10 : ℝ) * (Real.exp (-2 * s) / 2)) =
        5 * (Real.exp s ^ 2 * Real.exp (-2 * s)) by ring,
      hexp_sq_cancel s, mul_one]
  have hhBound_eq (t₀ s : ℝ) : hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s = 12 := by
    rw [hBound_def, hhDiag₁_eq t₀ s, hhDiag₂_eq t₀ s, hhOff_eq t₀ s]
    norm_num
  have hq_exp₁ (t : ℝ) : IntegrableOn (fun s ↦ q₁ s * α₁ s ^ 2) (Ioi t) volume := by
    rw [show (fun s ↦ q₁ s * α₁ s ^ 2) = fun s ↦ (4 : ℝ) * Real.exp (-2 * s) from
      funext fun s ↦ by dsimp only [q₁, α₁]; rw [one_mul, mul_pow, hexp_neg_sq]; norm_num]
    exact (integrableOn_Ioi_exp_neg_two t).const_mul 4
  have hq_exp₂ (t : ℝ) : IntegrableOn (fun s ↦ q₂ s * δ₂ s ^ 2) (Ioi t) volume := by
    rw [show (fun s ↦ q₂ s * δ₂ s ^ 2) = fun s ↦ Real.exp (-2 * s) from
      funext fun s ↦ by dsimp only [q₂, δ₂]; rw [one_mul, hexp_neg_sq]]
    exact integrableOn_Ioi_exp_neg_two t
  have hadm (t₀ : ℝ) :
      IsIntegralGainAdmissible q₁ q₂ ω₁ ω₂ α₁ β₁ δ₁ α₂ β₂ δ₂ A₁₂ A₂₁ t₀ := by
    rw [isIntegralGainAdmissible_def]
    refine ⟨fun t _ ↦ hq_exp₂ t, fun t _ ↦ hq_exp₂ t, fun t _ ↦ hq_exp₁ t,
      fun t _ ↦ hq_exp₂ t, (hg₁_props t₀).1, (hg₂_props t₀).1,
      ?_, ?_, ?_, ?_, ?_, ?_,
      (hg00_props t₀).1, (hg01_props t₀).1, (hg10_props t₀).1, (hg11_props t₀).1, ?_⟩
    · intro s _
      rw [show (fun p ↦ α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) = fun p ↦ Real.exp (-2 * p) from
        funext hinner_00]
      exact integrableOn_Ioi_exp_neg_two s
    · intro s _
      rw [show (fun p ↦ α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) = fun p ↦ Real.exp (-2 * p) from
        funext hinner_01]
      exact integrableOn_Ioi_exp_neg_two s
    · intro t _
      rw [show (fun s ↦ α₁ s * ‖A₂₁ s‖ * β₂ s *
          ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (-2 * s) from funext houter_00_fn]
      exact (integrableOn_Ioi_exp_neg_two t).const_mul _
    · intro t _
      rw [show (fun s ↦ α₁ s * ‖A₂₁ s‖ * β₂ s *
          ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (-2 * s) from funext houter_01_fn]
      exact (integrableOn_Ioi_exp_neg_two t).const_mul _
    · intro t _
      rw [show (fun s ↦ α₂ s * ‖A₁₂ s‖ * β₁ s *
          ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p) =
        fun s ↦ (1 / 4 : ℝ) * Real.exp (-2 * s) from funext houter_10_fn]
      exact (integrableOn_Ioi_exp_neg_two t).const_mul _
    · intro t _
      rw [show (fun s ↦ α₂ s * ‖A₁₂ s‖ * β₁ s *
          ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p) =
        fun s ↦ (1 / 4 : ℝ) * Real.exp (-2 * s) from funext houter_11_fn]
      exact (integrableOn_Ioi_exp_neg_two t).const_mul _
    · intro t _
      rw [show (fun s ↦ α₁ s * α₂ s * (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
          ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) =
        fun s ↦ (10 : ℝ) * Real.exp (-2 * s) from funext (htail_fn t₀)]
      exact (integrableOn_Ioi_exp_neg_two t).const_mul 10
  have hAsymp :
      IsAsymptoticallyStableSystem 0 (fun s ↦ blockOp (A₁₁ s) (A₁₂ s) (A₂₁ s) (A₂₂ s)) := by
    refine mainTheorem_asymptoticallyStable hW₁ hW₂ h12_loc h21_loc
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ hpos₁₂ s hs))
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ hpos₂₁ s hs))
      hB₁ hB₂ hq₁ hq₂ hω₁ hω₂ le_rfl (hadm 0) hρ0_lt (by norm_num : (0 : ℝ) < 1 / 2)
      (fun t _ ↦ by rw [hphi₁_eq t, min_self]) (Or.inr ?_)
    have heq_int : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t,
        min (q₁ s) (q₂ s) / hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ 0 s) =
        fun t : ℝ ↦ t / 12 := by
      ext t
      rw [show (fun s ↦ min (q₁ s) (q₂ s) /
          hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ 0 s) = fun _ ↦ (1 / 12 : ℝ) from
        funext fun s ↦ by rw [hhBound_eq 0 s]; dsimp only [q₁, q₂]; rw [min_self],
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [heq_int]
    exact tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 12)
  exact ⟨hover, ⟨hW₁, hW₂⟩, ⟨h12_loc, h21_loc⟩, ⟨hpos₁₂, hpos₂₁⟩, ⟨hB₁, hB₂⟩,
    ⟨hq₁, hq₂, hω₁, hω₂⟩, fun t₀ _ ↦ hadm t₀, fun t₀ _ ↦ hP_eq t₀, ⟨hρ0_eq, hρ0_lt⟩, hAsymp⟩

end OvershootWitness

end Papers.arxiv_2503_09471
