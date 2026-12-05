module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Papers.arxiv_2503_16039.MultiAgentPeerLevy

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Agent HJB Equation, Value Function, Concavity, and Best Responses

Section 2.3 of arXiv:2503.16039v4 (Bank & Sedrakjan), part 2:

* Multi-agent HJB targets (`multiAgentHJBZeroTarget`, `multiAgentHJBJumpTarget`), finite
  exponent constant `multiAgentMConst` (`\eqref{eq:M_investor}`, `main.tex` L439–447), and
  value function `multiAgentValueFn` (`Theorem 2.9`,
  `\eqref{eq:value_function_n_investor}`, `main.tex` L431–459, eq. at L436), including
  boundary condition `multiAgentValueFn_zero_horizon` and right limit `x ↓ 0`
  (`tendsto_multiAgentValueFn_zero_right`, `main.tex` L471).
* Joint continuity and dominating `L¹` bounds (`continuousOn_multiAgentHJBZeroTarget`,
  `continuousOn_multiAgentHJBJumpTarget`).
* Exact partial derivatives and HJB PDE satisfaction (`multiAgentHJB_eq_zero`,
  `\eqref{eq:investor_HJB}`, `main.tex` L391–401).
* Strict concavity and quadratic optimality gap (`strictConcaveOn_multiAgentHJBZeroTarget`,
  `multiAgentHJBZeroTarget_quad_gap`, `strictConcaveOn_multiAgentHJBJumpTarget`).
* Unique best response maps (`multiAgentBestResponseZero`, `multiAgentBestResponseNonzero`,
  `multiAgentBestResponse`) and Berge argmax characterizations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Multi-Agent HJB Targets, Exponent Constant `M`, and Value Function -/

section MultiAgentHJBDefs

/-- Zero-signal HJB optimization target for investor `i` (`main.tex` L442–444). -/
def multiAgentHJBZeroTarget {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (φ : ℝ) : ℝ :=
  ((ty i).κ - (ty i).r) * φ - (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 -
    (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i +
    ∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
      (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν

theorem multiAgentHJBZeroTarget_def {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentHJBZeroTarget ν ty π i = fun φ ↦
      ((ty i).κ - (ty i).r) * φ -
        (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i +
        ∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
          (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν := by
  rfl

@[simp]
theorem multiAgentHJBZeroTarget_apply {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (φ : ℝ) : multiAgentHJBZeroTarget ν ty π i φ =
      ((ty i).κ - (ty i).r) * φ -
        (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i +
        ∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
          (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν := by
  rfl

/-- Nonzero-signal HJB optimization target for investor `i` (`main.tex` L445, L457). -/
def multiAgentHJBJumpTarget {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (z φ : ℝ) : ℝ :=
  ∫ e, (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e) (peerMeanJumpFactor ty π i e) -
      relUtilityReal (ty i).α (ty i).θ 1 1)
    ∂(signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z)

theorem multiAgentHJBJumpTarget_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (z : ℝ) :
    multiAgentHJBJumpTarget ν ty π i z = fun φ ↦
      ∫ e, (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e) (peerMeanJumpFactor ty π i e) -
          relUtilityReal (ty i).α (ty i).θ 1 1)
        ∂(signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z) := by
  rfl

@[simp]
theorem multiAgentHJBJumpTarget_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (z φ : ℝ) : multiAgentHJBJumpTarget ν ty π i z φ =
      ∫ e, (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e) (peerMeanJumpFactor ty π i e) -
          relUtilityReal (ty i).α (ty i).θ 1 1)
        ∂(signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z) := by
  rfl

/-- Investor `i`'s finite HJB constant `M^i_{\pi^{-i}}` (`\eqref{eq:M_investor}`,
`main.tex` L439–447). -/
def multiAgentMConst {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  -(ty i).θ * peerMeanDrift ty π i + (1 / 2 : ℝ) * (ty i).θ ^ 2 * (1 - (ty i).α) *
      (peerMeanCommonVol ty π i ^ 2 + peerMeanIdioVolSq ty π i) +
    sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) + ∫ z in ({0}ᶜ : Set ℝ),
      sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) ∂(signalMeasure ν (ty i).ζ)

theorem multiAgentMConst_def {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentMConst ν ty barPhi π i =
      -(ty i).θ * peerMeanDrift ty π i + (1 / 2 : ℝ) * (ty i).θ ^ 2 * (1 - (ty i).α) *
          (peerMeanCommonVol ty π i ^ 2 + peerMeanIdioVolSq ty π i) +
        sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) + ∫ z in ({0}ᶜ : Set ℝ),
          sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) ∂(signalMeasure ν (ty i).ζ) := by
  rfl

/-- Value function `v^i(x, \bar{x}, T) = u_i(x, \bar{x}) e^{T(1-\alpha^i)(r^i + M^i_{\pi^{-i}})}`
(`Theorem 2.9`, `\eqref{eq:value_function_n_investor}`, `main.tex`
L431–459, eq. at L436). -/
def multiAgentValueFn {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (x xbar : ℝ) (T : ℝ≥0) : ℝ :=
  relUtilityReal (ty i).α (ty i).θ x xbar *
    Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))

theorem multiAgentValueFn_def {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentValueFn ν ty barPhi π i = fun x xbar (T : ℝ≥0) ↦
      relUtilityReal (ty i).α (ty i).θ x xbar *
        Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) := by
  rfl

@[simp]
theorem multiAgentValueFn_apply {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (x xbar : ℝ) (T : ℝ≥0) :
    multiAgentValueFn ν ty barPhi π i x xbar T = relUtilityReal (ty i).α (ty i).θ x xbar *
      Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) := by
  rfl

theorem multiAgentValueFn_zero_horizon {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (x xbar : ℝ) :
    multiAgentValueFn ν ty barPhi π i x xbar 0 = relUtilityReal (ty i).α (ty i).θ x xbar := by
  simp [multiAgentValueFn_apply]

/-- Boundary convention `lim_{ε ↓ 0} v^i(ε, \bar{x}, T) = u_i(0, \bar{x})` (`main.tex` L471). -/
theorem tendsto_multiAgentValueFn_zero_right {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {xbar : ℝ} (hxbar : 0 < xbar) (T : ℝ≥0) :
    Tendsto (fun eps : ℝ ↦ (multiAgentValueFn ν ty barPhi π i eps xbar T : EReal))
      (𝓝[>] 0) (𝓝 (relUtility (ty i).α (ty i).θ 0 xbar)) := by
  let α := (ty i).α; let θ := (ty i).θ
  let C : ℝ := xbar ^ (-θ * (1 - α)) * Real.exp ((T : ℝ) * (1 - α) *
    ((ty i).r + multiAgentMConst ν ty barPhi π i))
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hxbar _) (Real.exp_pos _)
  have heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (multiAgentValueFn ν ty barPhi π i eps xbar T : EReal) =
        ((C / (1 - α)) * eps ^ (1 - α) : ℝ) := by
    refine eventually_mem_nhdsWithin.mono fun eps heps ↦ ?_
    have heps0 : 0 < eps := heps
    rw [multiAgentValueFn_apply, relUtilityReal_apply,
      Real.mul_rpow heps0.le (Real.rpow_pos_of_pos hxbar _).le, ← Real.rpow_mul hxbar.le]
    dsimp only [C, α, θ]; congr 1; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rcases lt_or_gt_of_ne (ty i).α_ne_one with hα | hα
  · rw [relUtility_zero_pos_of_lt_one hxbar hα]
    have hr : Tendsto (fun eps : ℝ ↦ eps ^ (1 - α)) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuous_rpow_const (sub_pos.mpr hα).le).tendsto' 0 0
        (Real.zero_rpow (sub_pos.mpr hα).ne')).mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun eps : ℝ ↦ (C / (1 - α)) * eps ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hr
    exact EReal.tendsto_coe.mpr h0
  · rw [relUtility_zero_pos_of_one_lt hxbar hα, EReal.tendsto_nhds_bot_iff_real]
    intro M
    have h1α : 1 - α < 0 := sub_neg.mpr hα
    have hneg : C / (1 - α) < 0 := div_neg_of_pos_of_neg hC h1α
    have hlim_inv : Tendsto (fun eps : ℝ ↦ (eps⁻¹) ^ (α - 1)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_inv_nhdsGT_zero
    have hlim : Tendsto (fun eps : ℝ ↦ eps ^ (1 - α)) (𝓝[>] 0) atTop :=
      hlim_inv.congr' (eventually_mem_nhdsWithin.mono fun eps (heps : 0 < eps) ↦ by
        rw [Real.inv_rpow heps.le, ← Real.rpow_neg heps.le, neg_sub])
    have hlim' : Tendsto (fun eps : ℝ ↦ (C / (1 - α)) * eps ^ (1 - α)) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg hneg hlim
    exact (tendsto_atBot.mp hlim' (M - 1)).mono fun eps heps ↦
      EReal.coe_lt_coe_iff.mpr (by linarith)

end MultiAgentHJBDefs

/-! ### 2. Integrability and Joint Continuity of Multi-Agent HJB Targets -/

section ContinuityAndIntegrability

theorem zero_restrict_null {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {S A : Set E} (hA : ν A = 0) : ν.restrict S A = 0 :=
  le_antisymm ((Measure.restrict_le_self A).trans_eq hA) bot_le

theorem zero_signalKernel_null {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] {η ζ : E → ℝ} (hη : Measurable η)
    (hζ : Measurable ζ) {z : ℝ} (hz0 : z ≠ 0) (hzpos : 0 < ν {e | ζ e = z})
    {A : Set E} (hA : ν A = 0) : signalKernel ν η ζ hη hζ z A = 0 := by
  rw [signalKernel_eq_atom_of_pos ν η ζ hη hζ hz0 hzpos, smul_apply, smul_eq_mul,
    zero_restrict_null ν hA, mul_zero]

theorem zero_signalKernel_int {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] {η ζ : E → ℝ} (hη : Measurable η)
    (hζ : Measurable ζ) {z : ℝ} (hz0 : z ≠ 0) (hzpos : 0 < ν {e | ζ e = z})
    {g : E → ℝ} (hg : Integrable g ν) : Integrable g (signalKernel ν η ζ hη hζ z) := by
  rw [signalKernel_eq_atom_of_pos ν η ζ hη hζ hz0 hzpos]
  exact hg.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hzpos.ne')

theorem relUtilityReal_sub_integrable_and_bound {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z₀ : ℝ} (hz₀ : z₀ ∈ insert 0 (Set.range (ty i).ζ))
    {μ : Measure E} [IsFiniteMeasure μ] (hμ_null : ∀ {A : Set E}, ν A = 0 → μ A = 0)
    (hμ_int : ∀ {g : E → ℝ}, Integrable g ν → Integrable g μ)
    (hμ_low : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ e ∂μ, ∀ φ ∈ barPhi i z₀, δ₀ ≤ 1 + φ * (ty i).η e) :
    ∃ (δ_lo : ℝ) (bound : E → ℝ), 0 < δ_lo ∧ Integrable bound μ ∧
      (∀ π : Fin (n + 1) → ℝ → ℝ,
        (∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) →
        ∀ᵐ e ∂μ, 0 < peerMeanJumpFactor ty π i e ∧ δ_lo ≤ peerMeanJumpFactor ty π i e ∧
          ∀ φ ∈ barPhi i z₀, 0 < 1 + φ * (ty i).η e ∧
            ‖relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
              (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1‖ ≤ bound e) := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ae⟩ := hμ_low
  obtain ⟨δ_peer, hδp_pos, hδp_le1, hδp_ae⟩ := jump_lower_bound_all_types hTy hPhi
  obtain ⟨f_maj, _, hf1, hf_int, h1_maj, h2_maj⟩ := exists_uniform_jump_majorant hTy hPhi
  have h1_ae_μ : ∀ᵐ e ∂μ, ∀ φ ∈ barPhi i z₀, 1 + φ * (ty i).η e ≤ f_maj e := ae_iff.mpr
    (hμ_null (ae_iff.mp (h1_maj.mono fun e he φ hφ ↦ he i z₀ hz₀ φ hφ)))
  have hδp_μ (j : Fin (n + 1)) := ae_iff.mpr (hμ_null (ae_iff.mp (hδp_ae j)))
  let α := (ty i).α; let θ := (ty i).θ; have hα_ne : α ≠ 1 := (ty i).α_ne_one
  let C₀ : ℝ := max (δ_peer ^ (-θ * (1 - α))) (δ₀ ^ (1 - α)) / |1 - α|
  let bound (e : E) : ℝ := C₀ * (f_maj e) ^ |1 - α| + |1 - α|⁻¹
  have hbound_int : Integrable bound μ :=
    ((hμ_int (hf_int |1 - α| (abs_pos.mpr (sub_ne_zero.mpr hα_ne.symm)))).const_mul C₀).add
      (integrable_const _)
  refine ⟨δ_peer, bound, hδp_pos, hbound_int, fun π hπ ↦ ?_⟩
  have h2_μ := ae_iff.mpr (hμ_null (ae_iff.mp (h2_maj i π hπ)))
  have hpeer_pos_μ : ∀ᵐ e ∂μ, ∀ j ∈ Finset.univ.erase i,
      δ_peer ≤ 1 + π j ((ty j).ζ e) * (ty j).η e :=
    (ae_all_iff.mpr hδp_μ).mono fun e he j hj ↦
      he j _ (hπ j (Finset.ne_of_mem_erase hj) _ (Set.mem_insert_of_mem _ (Set.mem_range_self e)))
  filter_upwards [hδ₀_ae, h1_ae_μ, h2_μ, hpeer_pos_μ] with e heδ₀ he1 he2 hepeer
  have hpeer_pos : 0 < peerMeanJumpFactor ty π i e := peerMeanJumpFactor_pos_of_pos fun j hj ↦
    hδp_pos.trans_le (hepeer j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  have hpeer_ge : δ_peer ≤ peerMeanJumpFactor ty π i e := by
    rw [peerMeanJumpFactor_apply]
    by_cases hn0 : n = 0
    · subst hn0; have hemp : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
        ext j; simp [Subsingleton.elim j i]
      rw [hemp, Finset.prod_empty]; exact hδp_le1
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      refine le_trans ?_ (Finset.prod_le_prod₀ (s := Finset.univ.erase i)
        (fun _ _ ↦ Real.rpow_nonneg hδp_pos.le ((n : ℝ)⁻¹)) fun j hj ↦
          Real.rpow_le_rpow hδp_pos.le (hepeer j hj) (by positivity))
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hδp_pos.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
  refine ⟨hpeer_pos, hpeer_ge, fun φ hφ ↦ ⟨hδ₀_pos.trans_le (heδ₀ φ hφ), ?_⟩⟩
  let a := 1 + φ * (ty i).η e; let b := peerMeanJumpFactor ty π i e
  have ha_pos : 0 < a := hδ₀_pos.trans_le (heδ₀ φ hφ)
  have hnorm_u : ‖relUtilityReal α θ a b‖ ≤ C₀ * (f_maj e) ^ |1 - α| := by
    rw [Real.norm_eq_abs, relUtilityReal_apply, abs_div,
      Real.mul_rpow ha_pos.le (Real.rpow_pos_of_pos hpeer_pos _).le, ← Real.rpow_mul hpeer_pos.le,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hpeer_pos _)),
      show C₀ * (f_maj e) ^ |1 - α| =
        (max (δ_peer ^ (-θ * (1 - α))) (δ₀ ^ (1 - α)) * (f_maj e) ^ |1 - α|) / |1 - α| from
        div_mul_eq_mul_div _ _ _]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg (1 - α))
    have hf_nn : 0 ≤ (f_maj e) ^ |1 - α| := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
    rcases lt_or_gt_of_ne hα_ne with hlt | hgt
    · have h1α : 0 < 1 - α := sub_pos.mpr hlt
      have h_a : a ^ (1 - α) ≤ (f_maj e) ^ |1 - α| :=
        (abs_of_pos h1α).symm ▸ Real.rpow_le_rpow ha_pos.le (he1 φ hφ) h1α.le
      have h_b := Real.rpow_le_rpow_of_nonpos hδp_pos hpeer_ge
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)
      have hmul := mul_le_mul h_a h_b (Real.rpow_pos_of_pos hpeer_pos _).le hf_nn
      exact (hmul.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_right
        (le_max_left (δ_peer ^ (-θ * (1 - α))) (δ₀ ^ (1 - α))) hf_nn)
    · have h1α : 1 - α < 0 := sub_neg.mpr hgt
      have h_a := Real.rpow_le_rpow_of_nonpos hδ₀_pos (heδ₀ φ hφ) h1α.le
      have hexp_le : -θ * (1 - α) ≤ |1 - α| := by
        rw [abs_of_neg h1α]; nlinarith [(ty i).θ_nonneg, (ty i).θ_le_one]
      have h_b := (Real.rpow_le_rpow hpeer_pos.le he2 (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)).trans
        (Real.rpow_le_rpow_of_exponent_le (hf1 e) hexp_le)
      exact (mul_le_mul h_a h_b (Real.rpow_pos_of_pos hpeer_pos _).le
        (Real.rpow_pos_of_pos hδ₀_pos _).le).trans
        (mul_le_mul_of_nonneg_right
          (le_max_right (δ_peer ^ (-θ * (1 - α))) (δ₀ ^ (1 - α))) hf_nn)
  exact (norm_sub_le _ _).trans (add_le_add hnorm_u
    (by rw [relUtilityReal_one_one, Real.norm_eq_abs, abs_inv]))

theorem integrable_relUtility_sub {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z₀ : ℝ} (hz₀ : z₀ ∈ insert 0 (Set.range (ty i).ζ))
    {μ : Measure E} [IsFiniteMeasure μ] (hμ_null : ∀ {A : Set E}, ν A = 0 → μ A = 0)
    (hμ_int : ∀ {g : E → ℝ}, Integrable g ν → Integrable g μ)
    (hμ_low : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ e ∂μ, ∀ φ ∈ barPhi i z₀, δ₀ ≤ 1 + φ * (ty i).η e)
    {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {φ : ℝ} (hφ : φ ∈ barPhi i z₀) :
    Integrable (fun e ↦ relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
      (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1) μ ∧
      ∀ᵐ e ∂μ, 0 < 1 + φ * (ty i).η e ∧ 0 < peerMeanJumpFactor ty π i e := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  obtain ⟨_, bound, _, hbound_int, hbd⟩ :=
    relUtilityReal_sub_integrable_and_bound hTy hPhi i hz₀ hμ_null hμ_int hμ_low
  have hm_peer := measurable_peerMeanJumpFactor_of_finite hTy'.2.2.2.1 π i
  have hm_sub : StronglyMeasurable fun e ↦ relUtilityReal (ty i).α (ty i).θ
      (1 + φ * (ty i).η e) (peerMeanJumpFactor ty π i e) -
      relUtilityReal (ty i).α (ty i).θ 1 1 := by
    simp only [relUtilityReal_apply]
    exact (((((measurable_const.add (measurable_const.mul (ty i).η_meas)).mul
      (hm_peer.pow_const _)).pow_const _).div_const _).sub measurable_const).stronglyMeasurable
  exact ⟨hbound_int.mono' hm_sub.aestronglyMeasurable
    ((hbd π hπ).mono fun e he ↦ (he.2.2 φ hφ).2),
    (hbd π hπ).mono fun e he ↦ ⟨(he.2.2 φ hφ).1, he.1⟩⟩

private lemma continuousOn_relUtility_jump_integral {n : ℕ} {E X : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [TopologicalSpace X]
    {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z₀ : ℝ} (hz₀ : z₀ ∈ insert 0 (Set.range (ty i).ζ))
    {μ : Measure E} [IsFiniteMeasure μ] (hμ_null : ∀ {A : Set E}, ν A = 0 → μ A = 0)
    (hμ_int : ∀ {g : E → ℝ}, Integrable g ν → Integrable g μ)
    (hμ_low : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ e ∂μ, ∀ φ ∈ barPhi i z₀, δ₀ ≤ 1 + φ * (ty i).η e)
    {S_X : Set X} {π_fn : X → Fin (n + 1) → ℝ → ℝ}
    (hπ_cont : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), ContinuousOn (fun x ↦ π_fn x j z) S_X)
    (hπ_mem : ∀ x ∈ S_X, ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π_fn x j z ∈ barPhi j z) :
    ContinuousOn (fun p : X × ℝ ↦ ∫ e, (relUtilityReal (ty i).α (ty i).θ (1 + p.2 * (ty i).η e)
        (peerMeanJumpFactor ty (π_fn p.1) i e) - relUtilityReal (ty i).α (ty i).θ 1 1) ∂μ)
      (S_X ×ˢ barPhi i z₀) := by
  classical
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  let S_dom (j : Fin (n + 1)) : Set ℝ := insert 0 (Set.range (ty j).ζ)
  let _ (j : Fin (n + 1)) : Finite ↥(S_dom j) := (Set.Finite.insert 0 (hTy'.2.2.2.1 j)).to_subtype
  let Y := (j : {j : Fin (n + 1) // j ≠ i}) → ↥(S_dom j.1) → ℝ
  let K_Y : Set Y := {y : Y | ∀ j z, y j z ∈ barPhi j.1 z.1}
  let liftY (y : Y) (j : Fin (n + 1)) (z : ℝ) : ℝ :=
    if hji : j = i then 0 else if hz : z ∈ S_dom j then y ⟨j, hji⟩ ⟨z, hz⟩ else 0
  let F_Y (q : Y × ℝ) (e : E) : ℝ := relUtilityReal (ty i).α (ty i).θ (1 + q.2 * (ty i).η e)
    (peerMeanJumpFactor ty (liftY q.1) i e) - relUtilityReal (ty i).α (ty i).θ 1 1
  obtain ⟨_, bound, _, hbound_int, hbd_all⟩ :=
    relUtilityReal_sub_integrable_and_bound hTy hPhi i hz₀ hμ_null hμ_int hμ_low
  have hlift_eq (y : Y) {j : Fin (n + 1)} (hj : j ≠ i) {z : ℝ} (hz : z ∈ S_dom j) :
      liftY y j z = y ⟨j, hj⟩ ⟨z, hz⟩ := by simp only [liftY, hj, hz, ↓reduceDIte]
  have hF_Y_cont : ContinuousOn (fun q : Y × ℝ ↦ ∫ e, F_Y q e ∂μ) (K_Y ×ˢ barPhi i z₀) := by
    refine continuousOn_of_dominated (μ := μ) ?_ ?_ hbound_int ?_
    · rintro ⟨y, φ⟩ _
      have hm_peer := measurable_peerMeanJumpFactor_of_finite hTy'.2.2.2.1 (liftY y) i
      simp only [F_Y, relUtilityReal_apply]
      exact (((((measurable_const.add (measurable_const.mul (ty i).η_meas)).mul
        (hm_peer.pow_const _)).pow_const _).div_const _).sub measurable_const).stronglyMeasurable
        |>.aestronglyMeasurable
    · rintro ⟨y, φ⟩ ⟨hy, hφ⟩
      exact (hbd_all (liftY y) fun j hj z hz ↦
        (hlift_eq y hj hz).symm ▸ hy ⟨j, hj⟩ ⟨z, hz⟩).mono fun e he ↦ (he.2.2 φ hφ).2
    · obtain ⟨δ_p, hδp_pos, _, hδp_ae⟩ := jump_lower_bound_all_types hTy hPhi
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ae⟩ := hμ_low
      have hδp_μ (j : Fin (n + 1)) := ae_iff.mpr (hμ_null (ae_iff.mp (hδp_ae j)))
      filter_upwards [hδ₀_ae, ae_all_iff.mpr hδp_μ] with e heδ₀ heδp
      have h_b_cont : ContinuousOn (fun q : Y × ℝ ↦ peerMeanJumpFactor ty (liftY q.1) i e)
          (K_Y ×ˢ barPhi i z₀) := by
        simp_rw [peerMeanJumpFactor_apply]
        refine continuousOn_finsetProd _ fun j hj ↦ ?_
        have hjne := Finset.ne_of_mem_erase hj
        have hz_mem : (ty j).ζ e ∈ S_dom j := Or.inr ⟨e, rfl⟩
        have hlc : ContinuousOn (fun q : Y × ℝ ↦ liftY q.1 j ((ty j).ζ e))
            (K_Y ×ˢ barPhi i z₀) := by
          have hc : Continuous fun q : Y × ℝ ↦ q.1 ⟨j, hjne⟩ ⟨(ty j).ζ e, hz_mem⟩ :=
            (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
          exact hc.continuousOn.congr fun q _ ↦ hlift_eq q.1 hjne hz_mem
        refine (continuousOn_const.add (hlc.mul continuousOn_const)).rpow_const fun q hq ↦ Or.inl ?_
        exact (hδp_pos.trans_le (heδp j _ (by
          dsimp only; rw [hlift_eq q.1 hjne hz_mem]; exact hq.1 ⟨j, hjne⟩ ⟨_, hz_mem⟩))).ne'
      have h_b_pos {q : Y × ℝ} (hq : q ∈ K_Y ×ˢ barPhi i z₀) :
          0 < peerMeanJumpFactor ty (liftY q.1) i e :=
        peerMeanJumpFactor_pos_of_pos fun j hjne ↦ hδp_pos.trans_le (heδp j _ (by
          rw [hlift_eq q.1 hjne (Or.inr ⟨e, rfl⟩)]; exact hq.1 ⟨j, hjne⟩ ⟨_, Or.inr ⟨e, rfl⟩⟩))
      simp_rw [F_Y, relUtilityReal_apply]
      refine (ContinuousOn.div_const (ContinuousOn.rpow_const
        ((continuousOn_const.add (continuousOn_snd.mul continuousOn_const)).mul
          (h_b_cont.rpow_const fun q hq ↦ Or.inl (h_b_pos hq).ne'))
        fun q hq ↦ Or.inl (mul_pos (hδ₀_pos.trans_le (heδ₀ q.2 hq.2))
          (Real.rpow_pos_of_pos (h_b_pos hq) _)).ne') _).sub continuousOn_const
  let proj : X × ℝ → Y × ℝ := fun p ↦ (fun j z ↦ π_fn p.1 j.1 z.1, p.2)
  have hproj_cont : ContinuousOn proj (S_X ×ˢ barPhi i z₀) :=
    ContinuousOn.prodMk (continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun z ↦
      (hπ_cont j.1 j.2 z.1 z.2).comp continuousOn_fst (fun _ hp ↦ hp.1)) continuousOn_snd
  refine (hF_Y_cont.comp hproj_cont fun p hp ↦
    ⟨fun j z ↦ hπ_mem p.1 hp.1 j.1 j.2 z.1 z.2, hp.2⟩).congr fun p _ ↦ ?_
  dsimp only [Function.comp_apply, F_Y, proj]; congr 1; funext e; congr 2
  rw [peerMeanJumpFactor_apply, peerMeanJumpFactor_apply]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [(hlift_eq (fun (j : {j // j ≠ i}) (z : ↥(S_dom j.1)) ↦ π_fn p.1 j.1 z.1)
    (Finset.ne_of_mem_erase hj) (Or.inr ⟨e, rfl⟩)).symm]

/-- Joint continuity of the zero-signal HJB target on `S_X ×ˢ barPhi i 0`. -/
theorem continuousOn_multiAgentHJBZeroTarget {n : ℕ} {E X : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] [TopologicalSpace X] {ν : Measure E}
    [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {S_X : Set X} {π_fn : X → Fin (n + 1) → ℝ → ℝ}
    (hπ_cont : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ),
      ContinuousOn (fun x ↦ π_fn x j z) S_X)
    (hπ_mem : ∀ x ∈ S_X, ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ),
      π_fn x j z ∈ barPhi j z) :
    ContinuousOn (fun p : X × ℝ ↦ multiAgentHJBZeroTarget ν ty (π_fn p.1) i p.2)
      (S_X ×ˢ barPhi i 0) := by
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  obtain ⟨δ₀, hδ₀_pos, _, _, hδ₀_zero, _⟩ :=
    signal_jump_factor_lower_bound ν (ty i).ζ (ty i).η_meas K (hPhi i) (Set.mem_insert 0 _)
  have h_int := continuousOn_relUtility_jump_integral hTy hPhi i (Set.mem_insert 0 _)
    (μ := ν.restrict {e | (ty i).ζ e = 0}) (fun hA ↦ zero_restrict_null ν hA)
    (fun hg ↦ hg.integrableOn) ⟨δ₀, hδ₀_pos, hδ₀_zero rfl⟩ hπ_cont hπ_mem
  have h_vol : ContinuousOn (fun p : X × ℝ ↦ peerMeanCommonVol ty (π_fn p.1) i)
      (S_X ×ˢ barPhi i 0) := by
    simp_rw [peerMeanCommonVol_def]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun j hj ↦ continuousOn_const.mul
      ((hπ_cont j (Finset.ne_of_mem_erase hj) 0 (Set.mem_insert 0 _)).comp
        continuousOn_fst fun _ hp ↦ hp.1))
  have h_poly : ContinuousOn (fun p : X × ℝ ↦ ((ty i).κ - (ty i).r) * p.2 -
      (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * p.2 ^ 2 -
      (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * p.2 * peerMeanCommonVol ty (π_fn p.1) i)
      (S_X ×ˢ barPhi i 0) :=
    ((continuousOn_const.mul continuousOn_snd).sub
      (continuousOn_const.mul (continuousOn_snd.pow 2))).sub
      ((continuousOn_const.mul continuousOn_snd).mul h_vol)
  exact (h_poly.add h_int).congr fun p _ ↦ by
    simp only [multiAgentHJBZeroTarget_apply, Pi.add_apply]

/-- Slice continuity of the zero-signal HJB target on `barPhi i 0`. -/
theorem continuousOn_multiAgentHJBZeroTarget_slice {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ_mem : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    ContinuousOn (multiAgentHJBZeroTarget ν ty π i) (barPhi i 0) :=
  (continuousOn_multiAgentHJBZeroTarget hTy hPhi i (X := Unit) (S_X := Set.univ)
    (π_fn := fun _ ↦ π) (fun _ _ _ _ ↦ continuousOn_const) (fun _ _ ↦ hπ_mem)).comp
    ((continuous_const (y := ())).prodMk continuous_id).continuousOn fun _ hφ ↦ ⟨trivial, hφ⟩

/-- Joint continuity of the nonzero-signal HJB target at an active signal atom `z`. -/
theorem continuousOn_multiAgentHJBJumpTarget {n : ℕ} {E X : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] [TopologicalSpace X] {ν : Measure E}
    [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {S_X : Set X} {π_fn : X → Fin (n + 1) → ℝ → ℝ}
    (hπ_cont : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), ContinuousOn (fun x ↦ π_fn x j w) S_X)
    (hπ_mem : ∀ x ∈ S_X, ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ),
      π_fn x j w ∈ barPhi j w) :
    ContinuousOn (fun p : X × ℝ ↦ multiAgentHJBJumpTarget ν ty (π_fn p.1) i z p.2)
      (S_X ×ˢ barPhi i z) := by
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  obtain ⟨δ₀, hδ₀_pos, _, _, _, hδ₀_nz⟩ :=
    signal_jump_factor_lower_bound ν (ty i).ζ (ty i).η_meas K (hPhi i) (Set.mem_insert_of_mem _ hz)
  simpa only [multiAgentHJBJumpTarget_def] using continuousOn_relUtility_jump_integral hTy hPhi i
    (Set.mem_insert_of_mem _ hz) (μ := K z)
    (fun hA ↦ zero_signalKernel_null ν (ty i).η_meas (ty i).ζ_meas hz0 hzpos hA)
    (fun hg ↦ zero_signalKernel_int ν (ty i).η_meas (ty i).ζ_meas hz0 hzpos hg)
    ⟨δ₀, hδ₀_pos, hδ₀_nz hz0⟩ hπ_cont hπ_mem

/-- Slice continuity of the nonzero-signal HJB target at an active signal atom `z`. -/
theorem continuousOn_multiAgentHJBJumpTarget_slice {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ_mem : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π j w ∈ barPhi j w) :
    ContinuousOn (multiAgentHJBJumpTarget ν ty π i z) (barPhi i z) :=
  (continuousOn_multiAgentHJBJumpTarget hTy hPhi i hz hz0 hzpos (X := Unit) (S_X := Set.univ)
    (π_fn := fun _ ↦ π) (fun _ _ _ _ ↦ continuousOn_const) (fun _ _ ↦ hπ_mem)).comp
    ((continuous_const (y := ())).prodMk continuous_id).continuousOn fun _ hφ ↦ ⟨trivial, hφ⟩

theorem bddAbove_multiAgentHJBZeroTarget {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ_mem : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    BddAbove (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) := by
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
  rw [hbar]; exact isCompact_Icc.bddAbove_image
    (hbar ▸ continuousOn_multiAgentHJBZeroTarget_slice hTy hPhi i hπ_mem)

theorem bddAbove_multiAgentHJBJumpTarget {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ_mem : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π j w ∈ barPhi j w) :
    BddAbove (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) := by
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert_of_mem _ hz)
  rw [hbar]; exact isCompact_Icc.bddAbove_image
    (hbar ▸ continuousOn_multiAgentHJBJumpTarget_slice hTy hPhi i hz hz0 hzpos hπ_mem)

end ContinuityAndIntegrability

/-! ### 3. Partial Derivatives and Multi-Agent HJB Equation (`\eqref{eq:investor_HJB}`) -/

section HJBPDE

private lemma hasDerivAt_const_mul_rpow_eval {C p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ C * y ^ p) (p * (C * x ^ p) / x) x := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul C) using 1
  rw [show x ^ p = x ^ (p - 1) * x from by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]]
  field_simp [hx.ne']

theorem hasDerivAt_multiAgentValueFn_T {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (x xbar : ℝ) (T : ℝ≥0) :
    HasDerivAt (fun t : ℝ ↦ relUtilityReal (ty i).α (ty i).θ x xbar *
        Real.exp (t * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)))
      ((1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i) *
        multiAgentValueFn ν ty barPhi π i x xbar T) (T : ℝ) := by
  have hd := ((hasDerivAt_id' (T : ℝ)).mul_const
    ((1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))).exp.const_mul
    (relUtilityReal (ty i).α (ty i).θ x xbar)
  convert hd using 1
  · ext t; simp only [mul_assoc]
  · rw [multiAgentValueFn_apply]; ring

private lemma multiAgentValueFn_eq_mul_rpow_x {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {y xbar : ℝ} (hy : 0 < y) (hxbar : 0 < xbar)
    (T : ℝ≥0) : multiAgentValueFn ν ty barPhi π i y xbar T =
      (xbar ^ (-(ty i).θ * (1 - (ty i).α)) *
        Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) /
        (1 - (ty i).α)) * y ^ (1 - (ty i).α) := by
  rw [multiAgentValueFn_apply, relUtilityReal_apply,
    Real.mul_rpow hy.le (Real.rpow_pos_of_pos hxbar _).le, ← Real.rpow_mul hxbar.le]; ring

theorem hasDerivAt_multiAgentValueFn_x {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar)
    (T : ℝ≥0) :
    HasDerivAt (fun y ↦ multiAgentValueFn ν ty barPhi π i y xbar T)
      ((1 - (ty i).α) * multiAgentValueFn ν ty barPhi π i x xbar T / x) x := by
  let B := xbar ^ (-(ty i).θ * (1 - (ty i).α)) *
    Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) /
    (1 - (ty i).α)
  have hev : (fun y ↦ multiAgentValueFn ν ty barPhi π i y xbar T) =ᶠ[𝓝 x]
      fun y ↦ B * y ^ (1 - (ty i).α) :=
    (eventually_gt_nhds hx).mono fun y hy ↦
      multiAgentValueFn_eq_mul_rpow_x ν ty barPhi π i hy hxbar T
  rw [multiAgentValueFn_eq_mul_rpow_x ν ty barPhi π i hx hxbar T]
  exact (hasDerivAt_const_mul_rpow_eval hx).congr_of_eventuallyEq hev

theorem hasDerivAt_multiAgentValueFn_xx {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar)
    (T : ℝ≥0) :
    HasDerivAt (fun y ↦ deriv (fun u ↦ multiAgentValueFn ν ty barPhi π i u xbar T) y)
      (-(ty i).α * (1 - (ty i).α) * multiAgentValueFn ν ty barPhi π i x xbar T / x ^ 2) x := by
  let C := xbar ^ (-(ty i).θ * (1 - (ty i).α)) *
    Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))
  have h1α : 1 - (ty i).α ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
  have heq_y {y : ℝ} (hy : 0 < y) :
      deriv (fun u ↦ multiAgentValueFn ν ty barPhi π i u xbar T) y = C * y ^ (-(ty i).α) := by
    rw [(hasDerivAt_multiAgentValueFn_x ν ty barPhi π i hy hxbar T).deriv,
      multiAgentValueFn_eq_mul_rpow_x ν ty barPhi π i hy hxbar T,
      show (1 - (ty i).α) * (C / (1 - (ty i).α) * y ^ (1 - (ty i).α)) / y =
        C * (y ^ (1 - (ty i).α) / y) by field_simp [h1α],
      ← Real.rpow_sub_one hy.ne', show (1 - (ty i).α) - 1 = -(ty i).α by ring]
  have hev : (fun y ↦ deriv (fun u ↦ multiAgentValueFn ν ty barPhi π i u xbar T) y) =ᶠ[𝓝 x]
      fun y ↦ C * y ^ (-(ty i).α) := (eventually_gt_nhds hx).mono fun _ hy ↦ heq_y hy
  have heqx : C * x ^ (-(ty i).α) =
      (1 - (ty i).α) * multiAgentValueFn ν ty barPhi π i x xbar T / x := by
    rw [← heq_y hx, (hasDerivAt_multiAgentValueFn_x ν ty barPhi π i hx hxbar T).deriv]
  convert (hasDerivAt_const_mul_rpow_eval (C := C) (p := -(ty i).α) hx).congr_of_eventuallyEq
    hev using 1
  rw [heqx]; ring

private lemma multiAgentValueFn_eq_mul_rpow_xbar {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {x yb : ℝ} (hx : 0 < x) (hyb : 0 < yb)
    (T : ℝ≥0) : multiAgentValueFn ν ty barPhi π i x yb T =
      (x ^ (1 - (ty i).α) *
        Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) /
        (1 - (ty i).α)) * yb ^ (-(ty i).θ * (1 - (ty i).α)) := by
  rw [multiAgentValueFn_apply, relUtilityReal_apply,
    Real.mul_rpow hx.le (Real.rpow_pos_of_pos hyb _).le, ← Real.rpow_mul hyb.le]; ring

theorem hasDerivAt_multiAgentValueFn_xbar {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar)
    (T : ℝ≥0) :
    HasDerivAt (fun yb ↦ multiAgentValueFn ν ty barPhi π i x yb T)
      (-(ty i).θ * (1 - (ty i).α) * multiAgentValueFn ν ty barPhi π i x xbar T / xbar) xbar := by
  let D := x ^ (1 - (ty i).α) *
    Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) /
    (1 - (ty i).α)
  have hev : (fun yb ↦ multiAgentValueFn ν ty barPhi π i x yb T) =ᶠ[𝓝 xbar]
      fun yb ↦ D * yb ^ (-(ty i).θ * (1 - (ty i).α)) :=
    (eventually_gt_nhds hxbar).mono fun yb hyb ↦
      multiAgentValueFn_eq_mul_rpow_xbar ν ty barPhi π i hx hyb T
  rw [multiAgentValueFn_eq_mul_rpow_xbar ν ty barPhi π i hx hxbar T]
  exact (hasDerivAt_const_mul_rpow_eval hxbar).congr_of_eventuallyEq hev

theorem hasDerivAt_multiAgentValueFn_xbarxbar {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar)
    (T : ℝ≥0) :
    HasDerivAt (fun yb ↦ deriv (fun ub ↦ multiAgentValueFn ν ty barPhi π i x ub T) yb)
      ((-(ty i).θ * (1 - (ty i).α)) * (-(ty i).θ * (1 - (ty i).α) - 1) *
        multiAgentValueFn ν ty barPhi π i x xbar T / xbar ^ 2) xbar := by
  let c := -(ty i).θ * (x ^ (1 - (ty i).α) *
    Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)))
  have h1α : 1 - (ty i).α ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
  have heq_yb {yb : ℝ} (hyb : 0 < yb) :
      deriv (fun ub ↦ multiAgentValueFn ν ty barPhi π i x ub T) yb =
        c * yb ^ (-(ty i).θ * (1 - (ty i).α) - 1) := by
    rw [(hasDerivAt_multiAgentValueFn_xbar ν ty barPhi π i hx hyb T).deriv,
      multiAgentValueFn_eq_mul_rpow_xbar ν ty barPhi π i hx hyb T,
      show -(ty i).θ * (1 - (ty i).α) * (x ^ (1 - (ty i).α) *
          Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) /
          (1 - (ty i).α) * yb ^ (-(ty i).θ * (1 - (ty i).α))) / yb =
        c * (yb ^ (-(ty i).θ * (1 - (ty i).α)) / yb) by dsimp only [c]; field_simp [h1α],
      ← Real.rpow_sub_one hyb.ne']
  have hev : (fun yb ↦ deriv (fun ub ↦ multiAgentValueFn ν ty barPhi π i x ub T) yb) =ᶠ[𝓝 xbar]
      fun yb ↦ c * yb ^ (-(ty i).θ * (1 - (ty i).α) - 1) :=
    (eventually_gt_nhds hxbar).mono fun _ hyb ↦ heq_yb hyb
  have heqx : c * xbar ^ (-(ty i).θ * (1 - (ty i).α) - 1) =
      -(ty i).θ * (1 - (ty i).α) * multiAgentValueFn ν ty barPhi π i x xbar T / xbar := by
    rw [← heq_yb hxbar, (hasDerivAt_multiAgentValueFn_xbar ν ty barPhi π i hx hxbar T).deriv]
  convert (hasDerivAt_const_mul_rpow_eval (C := c) (p := -(ty i).θ * (1 - (ty i).α) - 1)
    hxbar).congr_of_eventuallyEq hev using 1
  rw [heqx]; ring

theorem hasDerivAt_multiAgentValueFn_xxbar {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar)
    (T : ℝ≥0) :
    HasDerivAt (fun yb ↦ deriv (fun y ↦ multiAgentValueFn ν ty barPhi π i y yb T) x)
      (-(ty i).θ * (1 - (ty i).α) ^ 2 * multiAgentValueFn ν ty barPhi π i x xbar T /
        (x * xbar)) xbar := by
  let F₀ := x ^ (-(ty i).α) *
    Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))
  have h1α : 1 - (ty i).α ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
  have heq_yb {yb : ℝ} (hyb : 0 < yb) :
      deriv (fun y ↦ multiAgentValueFn ν ty barPhi π i y yb T) x =
        F₀ * yb ^ (-(ty i).θ * (1 - (ty i).α)) := by
    rw [(hasDerivAt_multiAgentValueFn_x ν ty barPhi π i hx hyb T).deriv,
      multiAgentValueFn_eq_mul_rpow_xbar ν ty barPhi π i hx hyb T,
      show 1 - (ty i).α = -(ty i).α + 1 by ring, Real.rpow_add_one hx.ne']
    dsimp only [F₀]
    rw [show -(ty i).α + 1 = 1 - (ty i).α by ring]
    field_simp [hx.ne', h1α]
  have hev : (fun yb ↦ deriv (fun y ↦ multiAgentValueFn ν ty barPhi π i y yb T) x) =ᶠ[𝓝 xbar]
      fun yb ↦ F₀ * yb ^ (-(ty i).θ * (1 - (ty i).α)) :=
    (eventually_gt_nhds hxbar).mono fun _ hyb ↦ heq_yb hyb
  have heqx : F₀ * xbar ^ (-(ty i).θ * (1 - (ty i).α)) =
      (1 - (ty i).α) * multiAgentValueFn ν ty barPhi π i x xbar T / x := by
    rw [← heq_yb hxbar, (hasDerivAt_multiAgentValueFn_x ν ty barPhi π i hx hxbar T).deriv]
  convert (hasDerivAt_const_mul_rpow_eval (C := F₀) (p := -(ty i).θ * (1 - (ty i).α))
    hxbar).congr_of_eventuallyEq hev using 1
  rw [heqx]; ring

/-- Exact HJB equation `\eqref{eq:investor_HJB}` (`main.tex` L391–401) satisfied by the value
function `multiAgentValueFn` (`Theorem 2.9`, `main.tex` L431–459)
for all `0 < x`, `0 < xbar`, `T ≥ 0`. -/
theorem multiAgentHJB_eq_zero {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T : ℝ≥0) :
    let v := multiAgentValueFn ν ty barPhi π i
    let vT := deriv (fun t : ℝ ↦ relUtilityReal (ty i).α (ty i).θ x xbar *
      Real.exp (t * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))) (T : ℝ)
    let vx := deriv (fun y ↦ v y xbar T) x
    let vxx := deriv (fun y ↦ deriv (fun u ↦ v u xbar T) y) x
    let vxbar := deriv (fun yb ↦ v x yb T) xbar
    let vxbarxbar := deriv (fun yb ↦ deriv (fun ub ↦ v x ub T) yb) xbar
    let vxxbar := deriv (fun yb ↦ deriv (fun y ↦ v y yb T) x) xbar
    (-vT) + vx * x * (ty i).r + vxbar * xbar * (peerMeanDrift ty π i +
        (1 / 2 : ℝ) * (peerMeanCommonVol ty π i ^ 2 + peerMeanIdioVolSq ty π i)) +
      (1 / 2 : ℝ) * vxbarxbar * xbar ^ 2 *
        (peerMeanCommonVol ty π i ^ 2 + peerMeanIdioVolSq ty π i) +
      sSup ((fun φ ↦ vx * x * φ * ((ty i).κ - (ty i).r) +
          vxxbar * x * xbar * (ty i).σ₀ * φ * peerMeanCommonVol ty π i +
          (1 / 2 : ℝ) * vxx * x ^ 2 * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 +
          ∫ e in {e | (ty i).ζ e = 0}, (v (x * (1 + φ * (ty i).η e))
            (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂ν) '' barPhi i 0) +
      ∫ z in ({0}ᶜ : Set ℝ), sSup ((fun φ ↦ ∫ e in {e | (ty i).ζ e = z},
          (v (x * (1 + φ * (ty i).η e)) (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T)
            ∂(signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z)) '' barPhi i z)
        ∂(signalMeasure ν (ty i).ζ) = 0 := by
  dsimp only
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  let α := (ty i).α; let θ := (ty i).θ
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  let v := multiAgentValueFn ν ty barPhi π i
  let C : ℝ := (1 - α) * v x xbar T
  have hC_pos : 0 < C := by
    dsimp only [C, v]; rw [multiAgentValueFn_apply, ← mul_assoc,
      one_sub_mul_relUtilityReal _ _ _ _ (ty i).α_ne_one]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos hx (Real.rpow_pos_of_pos hxbar _)) _)
      (Real.exp_pos _)
  have hjump_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      v (x * a) (xbar * b) T - v x xbar T =
        C * (relUtilityReal α θ a b - relUtilityReal α θ 1 1) := by
    dsimp only [C, v]; simp only [multiAgentValueFn_apply]
    rw [mul_comm x a, mul_comm xbar b, relUtilityReal_mul_of_pos ha hb hx hxbar,
      relUtilityReal_eq_rpow_mul_one_sub]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
    field_simp [h1α]; ring
  have h0_sSup : sSup ((fun φ ↦
      deriv (fun y ↦ v y xbar T) x * x * φ * ((ty i).κ - (ty i).r) +
      deriv (fun yb ↦ deriv (fun y ↦ v y yb T) x) xbar * x * xbar * (ty i).σ₀ * φ *
        peerMeanCommonVol ty π i +
      (1 / 2 : ℝ) * deriv (fun y ↦ deriv (fun u ↦ v u xbar T) y) x * x ^ 2 *
        ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 +
      ∫ e in {e | (ty i).ζ e = 0}, (v (x * (1 + φ * (ty i).η e))
        (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂ν) '' barPhi i 0) =
      C * sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) := by
    obtain ⟨δ₀, hδ₀_pos, _, _, hδ₀_zero, _⟩ :=
      signal_jump_factor_lower_bound ν (ty i).ζ (ty i).η_meas K (hPhi i) (Set.mem_insert 0 _)
    obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
    have heq : Set.EqOn (fun φ ↦
        deriv (fun y ↦ v y xbar T) x * x * φ * ((ty i).κ - (ty i).r) +
        deriv (fun yb ↦ deriv (fun y ↦ v y yb T) x) xbar * x * xbar * (ty i).σ₀ * φ *
          peerMeanCommonVol ty π i +
        (1 / 2 : ℝ) * deriv (fun y ↦ deriv (fun u ↦ v u xbar T) y) x * x ^ 2 *
          ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 +
        ∫ e in {e | (ty i).ζ e = 0}, (v (x * (1 + φ * (ty i).η e))
          (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂ν)
        (fun φ ↦ C * multiAgentHJBZeroTarget ν ty π i φ) (barPhi i 0) := by
      intro φ hφ; dsimp only
      obtain ⟨_, hae⟩ := integrable_relUtility_sub hTy hPhi i (Set.mem_insert 0 _)
        (μ := ν.restrict {e | (ty i).ζ e = 0}) (fun hA ↦ zero_restrict_null ν hA)
        (fun hg ↦ hg.integrableOn) ⟨δ₀, hδ₀_pos, hδ₀_zero rfl⟩ hπ hφ
      have hint_eq : ∫ e in {e | (ty i).ζ e = 0}, (v (x * (1 + φ * (ty i).η e))
            (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂ν =
          C * ∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal α θ (1 + φ * (ty i).η e)
            (peerMeanJumpFactor ty π i e) - relUtilityReal α θ 1 1) ∂ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae (hae.mono fun e ⟨ha, hb⟩ ↦ hjump_eq ha hb)
      rw [hint_eq, (hasDerivAt_multiAgentValueFn_x ν ty barPhi π i hx hxbar T).deriv,
        (hasDerivAt_multiAgentValueFn_xxbar ν ty barPhi π i hx hxbar T).deriv,
        (hasDerivAt_multiAgentValueFn_xx ν ty barPhi π i hx hxbar T).deriv,
        multiAgentHJBZeroTarget_apply]
      dsimp only [C, α, θ]; field_simp [hx.ne', hxbar.ne']; ring
    rw [Set.image_congr heq]
    exact csSup_image_const_mul_of_pos hC_pos (hbar ▸ nonempty_Icc.mpr hlu)
      (bddAbove_multiAgentHJBZeroTarget hTy hPhi i hπ)
  have hz_sSup : ∫ z in ({0}ᶜ : Set ℝ), sSup ((fun φ ↦ ∫ e in {e | (ty i).ζ e = z},
        (v (x * (1 + φ * (ty i).η e)) (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂K z) ''
        barPhi i z) ∂(signalMeasure ν (ty i).ζ) =
      C * ∫ z in ({0}ᶜ : Set ℝ), sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)
        ∂(signalMeasure ν (ty i).ζ) := by
    rw [setIntegral_compl_zero_signalMeasure_eq_sum ν (ty i).ζ_meas (hTy'.2.2.2.1 i),
      setIntegral_compl_zero_signalMeasure_eq_sum ν (ty i).ζ_meas (hTy'.2.2.2.1 i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    obtain ⟨δ₀, hδ₀_pos, _, _, _, hδ₀_nz⟩ := signal_jump_factor_lower_bound ν (ty i).ζ
      (ty i).η_meas K (hPhi i) (Set.mem_insert_of_mem _ hz_rg)
    obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert_of_mem _ hz_rg)
    have hfib : MeasurableSet {e : E | (ty i).ζ e = z} := (ty i).ζ_meas (measurableSet_singleton z)
    have hc : K z {e | (ty i).ζ e = z}ᶜ = 0 := by
      have hu : K z Set.univ = 1 := measure_univ
      rw [← Set.union_compl_self {e | (ty i).ζ e = z},
        measure_union disjoint_compl_right hfib.compl,
        signalKernel_fiber_eq_one_of_pos ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
          hz0 hzpos] at hu
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (by simpa using hu.le))
    have hae_set : ({e | (ty i).ζ e = z} : Set E) =ᵐ[K z] Set.univ :=
      (ae_iff.mpr hc).mono fun e he ↦ by simp [he]
    have heq : Set.EqOn (fun φ ↦ ∫ e in {e | (ty i).ζ e = z},
        (v (x * (1 + φ * (ty i).η e)) (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂K z)
        (fun φ ↦ C * multiAgentHJBJumpTarget ν ty π i z φ) (barPhi i z) := by
      intro φ hφ; dsimp only
      obtain ⟨_, hae⟩ := integrable_relUtility_sub hTy hPhi i (Set.mem_insert_of_mem _ hz_rg)
        (μ := K z) (fun hA ↦ zero_signalKernel_null ν (ty i).η_meas (ty i).ζ_meas hz0 hzpos hA)
        (fun hg ↦ zero_signalKernel_int ν (ty i).η_meas (ty i).ζ_meas hz0 hzpos hg)
        ⟨δ₀, hδ₀_pos, hδ₀_nz hz0⟩ hπ hφ
      rw [setIntegral_congr_set hae_set, setIntegral_univ, multiAgentHJBJumpTarget_apply,
        ← integral_const_mul]
      exact integral_congr_ae (hae.mono fun e ⟨ha, hb⟩ ↦ hjump_eq ha hb)
    rw [Set.image_congr heq, csSup_image_const_mul_of_pos hC_pos (hbar ▸ nonempty_Icc.mpr hlu)
      (bddAbove_multiAgentHJBJumpTarget hTy hPhi i hz_rg hz0 hzpos hπ)]; ring
  rw [h0_sSup, hz_sSup, (hasDerivAt_multiAgentValueFn_T ν ty barPhi π i x xbar T).deriv,
    (hasDerivAt_multiAgentValueFn_x ν ty barPhi π i hx hxbar T).deriv,
    (hasDerivAt_multiAgentValueFn_xbar ν ty barPhi π i hx hxbar T).deriv,
    (hasDerivAt_multiAgentValueFn_xbarxbar ν ty barPhi π i hx hxbar T).deriv, multiAgentMConst_def]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
  dsimp only [C, α, θ]; field_simp [hx.ne', hxbar.ne', h1α]; ring

end HJBPDE

/-! ### 4. Strict Concavity of HJB Target Functions -/

section StrictConcavity

theorem strictConcaveOn_multiAgentHJBZeroTarget {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    StrictConcaveOn ℝ (barPhi i 0) (multiAgentHJBZeroTarget ν ty π i) := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
  refine ⟨hbar ▸ convex_Icc l u, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hφ_mem : a • x + b • y ∈ barPhi i 0 := (hbar ▸ convex_Icc l u) hx hy ha.le hb.le hab
  let c₂ := (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2)
  have hc₂ : 0 < c₂ := mul_pos (mul_pos (by norm_num) (ty i).α_pos)
    (by nlinarith [hTy'.1 i, sq_nonneg ((ty i).σ - (ty i).σ₀)])
  have hquad : a * (((ty i).κ - (ty i).r) * x - c₂ * x ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * x * peerMeanCommonVol ty π i) +
      b * (((ty i).κ - (ty i).r) * y - c₂ * y ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * y * peerMeanCommonVol ty π i) <
      ((ty i).κ - (ty i).r) * (a • x + b • y) - c₂ * (a • x + b • y) ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * (a • x + b • y) * peerMeanCommonVol ty π i := by
    rw [← sub_pos]
    have hid : ((ty i).κ - (ty i).r) * (a • x + b • y) - c₂ * (a • x + b • y) ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * (a • x + b • y) * peerMeanCommonVol ty π i -
        (a * (((ty i).κ - (ty i).r) * x - c₂ * x ^ 2 -
          (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * x * peerMeanCommonVol ty π i) +
        b * (((ty i).κ - (ty i).r) * y - c₂ * y ^ 2 -
          (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * y * peerMeanCommonVol ty π i)) =
        c₂ * a * b * (x - y) ^ 2 := by
      simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]; ring
    rw [hid]; exact mul_pos (mul_pos (mul_pos hc₂ ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  obtain ⟨δ₀, hδ₀_pos, _, _, hδ₀_zero, _⟩ :=
    signal_jump_factor_lower_bound ν (ty i).ζ (ty i).η_meas K (hPhi i) (Set.mem_insert 0 _)
  have hint_fn {φ} (hφ : φ ∈ barPhi i 0) :=
    integrable_relUtility_sub hTy hPhi i (Set.mem_insert 0 _) (μ := ν.restrict {e | (ty i).ζ e = 0})
      (fun hA ↦ zero_restrict_null ν hA) (fun hg ↦ hg.integrableOn) ⟨δ₀, hδ₀_pos, hδ₀_zero rfl⟩
      hπ hφ
  obtain ⟨hx_int, hx_pos⟩ := hint_fn hx
  obtain ⟨hy_int, hy_pos⟩ := hint_fn hy
  obtain ⟨hm_int, _⟩ := hint_fn hφ_mem
  have hj_le : a * (∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ
        (1 + x * (ty i).η e) (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1)
        ∂ν) +
      b * (∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ
        (1 + y * (ty i).η e) (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1)
        ∂ν) ≤
      ∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ
        (1 + (a • x + b • y) * (ty i).η e) (peerMeanJumpFactor ty π i e) -
        relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hx_int.const_mul a)
      (hy_int.const_mul b)]
    refine integral_mono_ae ((hx_int.const_mul a).add (hy_int.const_mul b)) hm_int ?_
    filter_upwards [hx_pos, hy_pos] with e ⟨hax, hbx⟩ ⟨hay, _⟩
    have hconc := (concaveOn_relUtilityReal (θ := (ty i).θ) (ty i).α_pos (ty i).α_ne_one hbx).2
      hax hay ha.le hb.le hab
    simp only [smul_eq_mul] at hconc ⊢
    rw [show a * (1 + x * (ty i).η e) + b * (1 + y * (ty i).η e) =
        1 + (a * x + b * y) * (ty i).η e by rw [show b = 1 - a by linarith]; ring] at hconc
    have hcc : a * relUtilityReal (ty i).α (ty i).θ 1 1 + b * relUtilityReal (ty i).α (ty i).θ 1 1 =
        relUtilityReal (ty i).α (ty i).θ 1 1 := by rw [← add_mul, hab, one_mul]
    linarith
  simp only [multiAgentHJBZeroTarget_apply, smul_eq_mul, mul_add] at hquad hj_le ⊢
  dsimp only [c₂] at hquad; linarith

/-- Strong quadratic optimality gap for `multiAgentHJBZeroTarget` around a maximizer `φ_star` on
`barPhi i 0`. -/
theorem multiAgentHJBZeroTarget_quad_gap {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {φ_star φ : ℝ} (hmax : IsMaxOn (multiAgentHJBZeroTarget ν ty π i) (barPhi i 0) φ_star)
    (hφ_star : φ_star ∈ barPhi i 0) (hφ : φ ∈ barPhi i 0) :
    ((1 / 4 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2)) * (φ - φ_star) ^ 2 ≤
      multiAgentHJBZeroTarget ν ty π i φ_star - multiAgentHJBZeroTarget ν ty π i φ := by
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
  let a : ℝ := 1 / 2
  let b : ℝ := 1 / 2
  have ha : 0 ≤ a := by norm_num
  have hb : 0 ≤ b := by norm_num
  have hab : a + b = 1 := by norm_num
  let m : ℝ := a • φ + b • φ_star
  have hm_mem : m ∈ barPhi i 0 := (hbar ▸ convex_Icc l u) hφ hφ_star ha hb hab
  let c₂ := (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2)
  have hquad : a * (((ty i).κ - (ty i).r) * φ - c₂ * φ ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i) +
      b * (((ty i).κ - (ty i).r) * φ_star - c₂ * φ_star ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ_star * peerMeanCommonVol ty π i) +
      (c₂ / 4) * (φ - φ_star) ^ 2 =
      ((ty i).κ - (ty i).r) * m - c₂ * m ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * m * peerMeanCommonVol ty π i := by
    simp only [m, smul_eq_mul, a, b]; ring
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  obtain ⟨δ₀, hδ₀_pos, _, _, hδ₀_zero, _⟩ :=
    signal_jump_factor_lower_bound ν (ty i).ζ (ty i).η_meas K (hPhi i) (Set.mem_insert 0 _)
  have hint_fn {x} (hx : x ∈ barPhi i 0) :=
    integrable_relUtility_sub hTy hPhi i (Set.mem_insert 0 _) (μ := ν.restrict {e | (ty i).ζ e = 0})
      (fun hA ↦ zero_restrict_null ν hA) (fun hg ↦ hg.integrableOn) ⟨δ₀, hδ₀_pos, hδ₀_zero rfl⟩
      hπ hx
  obtain ⟨hx_int, hx_pos⟩ := hint_fn hφ
  obtain ⟨hy_int, hy_pos⟩ := hint_fn hφ_star
  obtain ⟨hm_int, _⟩ := hint_fn hm_mem
  have hj_le : a * (∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ
        (1 + φ * (ty i).η e) (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1)
        ∂ν) +
      b * (∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ
        (1 + φ_star * (ty i).η e) (peerMeanJumpFactor ty π i e) -
        relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν) ≤
      ∫ e in {e | (ty i).ζ e = 0}, (relUtilityReal (ty i).α (ty i).θ
        (1 + m * (ty i).η e) (peerMeanJumpFactor ty π i e) -
        relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hx_int.const_mul a)
      (hy_int.const_mul b)]
    refine integral_mono_ae ((hx_int.const_mul a).add (hy_int.const_mul b)) hm_int ?_
    filter_upwards [hx_pos, hy_pos] with e ⟨hax, hbx⟩ ⟨hay, _⟩
    have hconc := (concaveOn_relUtilityReal (θ := (ty i).θ) (ty i).α_pos (ty i).α_ne_one hbx).2
      hax hay ha hb hab
    simp only [smul_eq_mul] at hconc ⊢
    rw [show a * (1 + φ * (ty i).η e) + b * (1 + φ_star * (ty i).η e) =
        1 + m * (ty i).η e by simp only [m, smul_eq_mul, a, b]; ring] at hconc
    have hcc : a * relUtilityReal (ty i).α (ty i).θ 1 1 +
        b * relUtilityReal (ty i).α (ty i).θ 1 1 = relUtilityReal (ty i).α (ty i).θ 1 1 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hmid : multiAgentHJBZeroTarget ν ty π i m ≤ multiAgentHJBZeroTarget ν ty π i φ_star :=
    hmax hm_mem
  simp only [multiAgentHJBZeroTarget_apply] at hmid hj_le ⊢
  dsimp only [c₂, a, b] at hquad hj_le
  linarith

theorem strictConcaveOn_multiAgentHJBJumpTarget {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π j w ∈ barPhi j w) :
    StrictConcaveOn ℝ (barPhi i z) (multiAgentHJBJumpTarget ν ty π i z) := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert_of_mem _ hz)
  have hK_nz : 0 < K z {e | (ty i).η e ≠ 0} := by
    have hμz : 0 < ((signalMeasure ν (ty i).ζ).restrict {0}ᶜ) {z} := by
      rw [Measure.restrict_apply (measurableSet_singleton z), Set.inter_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr hz0), signalMeasure_apply ν (ty i).ζ_meas.aemeasurable
        (measurableSet_singleton z)]; exact hzpos
    have hna : etaUnder ν (ty i).η (ty i).ζ K z < 0 ∧ 0 < etaOver ν (ty i).η (ty i).ζ K z := by
      by_contra hnot
      exact hμz.ne' (le_antisymm ((measure_mono fun w hw ↦
        (Set.mem_singleton_iff.mp hw) ▸ hnot).trans_eq
        (ae_iff.mp ((noArbitrageJumpCond_iff _ _ _ _).mp (hTy'.2.2.1 i)))) bot_le)
    rw [pos_iff_ne_zero]; intro h0
    have hae_not : ∀ᵐ e ∂(K z), e ∉ {e | (ty i).η e ≠ 0} := ae_iff.mpr (by simpa using h0)
    have hae0 : ∀ᵐ e ∂(K z), ((ty i).η e : EReal) ≤ (0 : EReal) :=
      hae_not.mono fun e he ↦ by simp [not_not.mp he]
    have hle0 : etaOver ν (ty i).η (ty i).ζ K z ≤ 0 := by
      rw [etaOver_of_ne_zero _ _ _ _ hz0, jumpEssSup_def]
      exact essSup_le_of_ae_le (0 : EReal) hae0
    exact absurd hna.2 hle0.not_gt
  refine ⟨hbar ▸ convex_Icc l u, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hφ_mem : a • x + b • y ∈ barPhi i z := (hbar ▸ convex_Icc l u) hx hy ha.le hb.le hab
  obtain ⟨δ₀, hδ₀_pos, _, _, _, hδ₀_nz⟩ :=
    signal_jump_factor_lower_bound ν (ty i).ζ (ty i).η_meas K (hPhi i) (Set.mem_insert_of_mem _ hz)
  have hint_fn {φ} (hφ : φ ∈ barPhi i z) := integrable_relUtility_sub hTy hPhi i
    (Set.mem_insert_of_mem _ hz) (μ := K z)
    (fun hA ↦ zero_signalKernel_null ν (ty i).η_meas (ty i).ζ_meas hz0 hzpos hA)
    (fun hg ↦ zero_signalKernel_int ν (ty i).η_meas (ty i).ζ_meas hz0 hzpos hg)
    ⟨δ₀, hδ₀_pos, hδ₀_nz hz0⟩ hπ hφ
  obtain ⟨hx_int, hx_pos⟩ := hint_fn hx
  obtain ⟨hy_int, hy_pos⟩ := hint_fn hy
  obtain ⟨hm_int, _⟩ := hint_fn hφ_mem
  let g_u (φ : ℝ) (e : E) : ℝ := relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
    (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1
  let diff (e : E) : ℝ := g_u (a • x + b • y) e - (a * g_u x e + b * g_u y e)
  have hdiff_int : Integrable diff (K z) :=
    hm_int.sub ((hx_int.const_mul a).add (hy_int.const_mul b))
  have hcc : a * relUtilityReal (ty i).α (ty i).θ 1 1 + b * relUtilityReal (ty i).α (ty i).θ 1 1 =
      relUtilityReal (ty i).α (ty i).θ 1 1 := by rw [← add_mul, hab, one_mul]
  have hdiff_nn : ∀ᵐ e ∂(K z), 0 ≤ diff e := by
    filter_upwards [hx_pos, hy_pos] with e ⟨hax, hbx⟩ ⟨hay, _⟩
    have hconc := (concaveOn_relUtilityReal (θ := (ty i).θ) (ty i).α_pos (ty i).α_ne_one hbx).2
      hax hay ha.le hb.le hab
    simp only [smul_eq_mul] at hconc ⊢
    rw [show a * (1 + x * (ty i).η e) + b * (1 + y * (ty i).η e) =
        1 + (a * x + b * y) * (ty i).η e by rw [show b = 1 - a by linarith]; ring] at hconc
    dsimp only [diff, g_u]; simp only [smul_eq_mul]; linarith
  have hae_pos : ∀ᵐ e ∂(K z), (ty i).η e ≠ 0 → 0 < diff e := by
    filter_upwards [hx_pos, hy_pos] with e ⟨hax, hbx⟩ ⟨hay, _⟩ hη0
    have hne : 1 + x * (ty i).η e ≠ 1 + y * (ty i).η e := fun heq ↦
      hxy (mul_right_cancel₀ hη0 (by linarith))
    have hsc := (strictConcaveOn_relUtilityReal (θ := (ty i).θ) (ty i).α_pos (ty i).α_ne_one hbx).2
      hax hay hne ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    rw [show a * (1 + x * (ty i).η e) + b * (1 + y * (ty i).η e) =
        1 + (a * x + b * y) * (ty i).η e by rw [show b = 1 - a by linarith]; ring] at hsc
    dsimp only [diff, g_u]; simp only [smul_eq_mul]; linarith
  have hsupp_pos : 0 < K z (Function.support diff) := by
    rw [pos_iff_ne_zero]; intro h0
    have hae0 : ∀ᵐ e ∂(K z), diff e = 0 := ae_iff.mpr h0
    exact hK_nz.ne' (measure_mono_null (t := {e | ¬(diff e = 0 ∧
      ((ty i).η e ≠ 0 → 0 < diff e))}) (fun e he ⟨h1, h2⟩ ↦ (h2 he).ne' h1)
      (ae_iff.mp (hae0.and hae_pos)))
  have hint_pos := (integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int).mpr hsupp_pos
  have hdiff_eq : ∫ e, diff e ∂(K z) = multiAgentHJBJumpTarget ν ty π i z (a • x + b • y) -
      (a • multiAgentHJBJumpTarget ν ty π i z x + b • multiAgentHJBJumpTarget ν ty π i z y) := by
    change ∫ e, (g_u (a • x + b • y) e - ((fun e ↦ a * g_u x e) + fun e ↦ b * g_u y e) e) ∂K z = _
    rw [integral_sub hm_int ((hx_int.const_mul a).add (hy_int.const_mul b))]
    simp only [Pi.add_apply]
    rw [integral_add (hx_int.const_mul a) (hy_int.const_mul b), integral_const_mul,
      integral_const_mul]
    simp only [multiAgentHJBJumpTarget_apply, smul_eq_mul, K]
  linarith

end StrictConcavity

/-! ### 5. Best Response Maps and Berge Argmax Characterization -/

section BestResponses

/-- Zero-signal best response `\phi^{i,\star}_{\pi^{-i}}(0)` (`\eqref{eq:optimal_strategy_zero}`,
`main.tex` L449–454). -/
def multiAgentBestResponseZero {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi i 0)
    (fun _ ↦ multiAgentHJBZeroTarget ν ty π i) ())

theorem multiAgentBestResponseZero_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentBestResponseZero ν ty barPhi π i = sSup (argmaxCorrespondence (fun _ : Unit ↦
      barPhi i 0) (fun _ ↦ multiAgentHJBZeroTarget ν ty π i) ()) := by
  rfl

/-- Nonzero-signal best response `\phi^{i,\star}_{\pi^{-i}}(z)`
(`\eqref{eq:optimal_strategy_nonzero}`, `main.tex` L456–458), defaulting to `sInf (barPhi i z)` at
inactive/null signal atoms so it stays continuous in `π`. -/
def multiAgentBestResponseNonzero {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (z : ℝ) : ℝ := by
  classical
  exact if z ≠ 0 ∧ 0 < ν {e | (ty i).ζ e = z} then
    sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi i z)
      (fun _ ↦ multiAgentHJBJumpTarget ν ty π i z) ())
  else sInf (barPhi i z)

theorem multiAgentBestResponseNonzero_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (z : ℝ) :
    multiAgentBestResponseNonzero ν ty barPhi π i z = by
      classical
      exact if z ≠ 0 ∧ 0 < ν {e | (ty i).ζ e = z} then
        sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi i z)
          (fun _ ↦ multiAgentHJBJumpTarget ν ty π i z) ())
      else sInf (barPhi i z) := by
  rfl

/-- Full Borel-measurable signal-driven best response `\phi^{i,\star}_{\pi^{-i}} : ℝ → ℝ`
(`Theorem 2.9`, `main.tex` L448–458), falling back to a measurable off-range selector `f_off`
outside `insert 0 (Set.range (ty i).ζ)`. -/
def multiAgentBestResponse {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (f_off : ℝ → ℝ) (π : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (z : ℝ) : ℝ := by
  classical
  exact if z = 0 then multiAgentBestResponseZero ν ty barPhi π i
  else if z ∈ Set.range (ty i).ζ then multiAgentBestResponseNonzero ν ty barPhi π i z
  else f_off z

theorem multiAgentBestResponse_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (f_off : ℝ → ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentBestResponse ν ty barPhi f_off π i = by
      classical
      exact fun z ↦
        if z = 0 then multiAgentBestResponseZero ν ty barPhi π i
        else if z ∈ Set.range (ty i).ζ then multiAgentBestResponseNonzero ν ty barPhi π i z
        else f_off z := by
  rfl

@[simp]
theorem multiAgentBestResponse_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (f_off : ℝ → ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (z : ℝ) :
    multiAgentBestResponse ν ty barPhi f_off π i z = by
      classical
      exact if z = 0 then multiAgentBestResponseZero ν ty barPhi π i
      else if z ∈ Set.range (ty i).ζ then multiAgentBestResponseNonzero ν ty barPhi π i z
      else f_off z := by
  rfl

theorem multiAgentBestResponse_zero_eq {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (f_off : ℝ → ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentBestResponse ν ty barPhi f_off π i 0 =
      multiAgentBestResponseZero ν ty barPhi π i := by
  classical simp

theorem multiAgentBestResponse_nonzero_eq {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (f_off : ℝ → ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    {z : ℝ} (hz0 : z ≠ 0) (hz : z ∈ Set.range (ty i).ζ) :
    multiAgentBestResponse ν ty barPhi f_off π i z =
      multiAgentBestResponseNonzero ν ty barPhi π i z := by
  classical simp [hz0, hz]

private lemma argmax_eq_singleton_of_compact_strictConcave {S : Set ℝ} {f : ℝ → ℝ}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hcont : ContinuousOn f S)
    (hsc : StrictConcaveOn ℝ S f) :
    argmaxCorrespondence (fun _ : Unit ↦ S) (fun _ ↦ f) () =
      {sSup (argmaxCorrespondence (fun _ : Unit ↦ S) (fun _ ↦ f) ())} := by
  obtain ⟨φ₀, hφ₀S, hφ₀max⟩ := hcomp.exists_isMaxOn hne hcont
  have hsub := StrictConcaveOn.subsingleton_isMaxOn hsc
  have heq : argmaxCorrespondence (fun _ : Unit ↦ S) (fun _ ↦ f) () = {φ₀} := by
    ext φ; simp only [mem_argmaxCorrespondence_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hsub h ⟨hφ₀S, hφ₀max⟩, fun h ↦ h ▸ ⟨hφ₀S, hφ₀max⟩⟩
  rw [heq, csSup_singleton]

theorem multiAgentHJBZero_argmax_eq_singleton {n : ℕ} {E X : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π_fn : X → Fin (n + 1) → ℝ → ℝ} (x : X)
    (hx : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π_fn x j z ∈ barPhi j z) :
    argmaxCorrespondence (fun _ : X ↦ barPhi i 0)
      (fun x' ↦ multiAgentHJBZeroTarget ν ty (π_fn x') i) x =
      {multiAgentBestResponseZero ν ty barPhi (π_fn x) i} := by
  obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
  exact argmax_eq_singleton_of_compact_strictConcave (hbar ▸ nonempty_Icc.mpr hlu)
    (hbar ▸ isCompact_Icc) (continuousOn_multiAgentHJBZeroTarget_slice hTy hPhi i hx)
    (strictConcaveOn_multiAgentHJBZeroTarget hTy hPhi i hx)

theorem multiAgentHJBZero_argmax_eq_singleton_at {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    argmaxCorrespondence (fun _ : Unit ↦ barPhi i 0) (fun _ ↦ multiAgentHJBZeroTarget ν ty π i) () =
      {multiAgentBestResponseZero ν ty barPhi π i} :=
  multiAgentHJBZero_argmax_eq_singleton hTy hPhi i (π_fn := fun _ : Unit ↦ π) () hπ

theorem multiAgentHJBJump_argmax_eq_singleton {n : ℕ} {E X : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {π_fn : X → Fin (n + 1) → ℝ → ℝ} (x : X)
    (hx : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π_fn x j w ∈ barPhi j w) :
    argmaxCorrespondence (fun _ : X ↦ barPhi i z)
      (fun x' ↦ multiAgentHJBJumpTarget ν ty (π_fn x') i z) x =
      {multiAgentBestResponseNonzero ν ty barPhi (π_fn x) i z} := by
  classical
  obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert_of_mem _ hz)
  rw [multiAgentBestResponseNonzero_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz0, hzpos⟩ h]
  exact argmax_eq_singleton_of_compact_strictConcave (hbar ▸ nonempty_Icc.mpr hlu)
    (hbar ▸ isCompact_Icc) (continuousOn_multiAgentHJBJumpTarget_slice hTy hPhi i hz hz0 hzpos hx)
    (strictConcaveOn_multiAgentHJBJumpTarget hTy hPhi i hz hz0 hzpos hx)

theorem multiAgentHJBJump_argmax_eq_singleton_at {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π j w ∈ barPhi j w) :
    argmaxCorrespondence (fun _ : Unit ↦ barPhi i z)
      (fun _ ↦ multiAgentHJBJumpTarget ν ty π i z) () =
      {multiAgentBestResponseNonzero ν ty barPhi π i z} :=
  multiAgentHJBJump_argmax_eq_singleton hTy hPhi i hz hz0 hzpos (π_fn := fun _ : Unit ↦ π) () hπ

theorem multiAgentBestResponseZero_mem {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    multiAgentBestResponseZero ν ty barPhi π i ∈ barPhi i 0 :=
  ((multiAgentHJBZero_argmax_eq_singleton_at hTy hPhi i hπ).symm ▸ rfl :
    multiAgentBestResponseZero ν ty barPhi π i ∈
      argmaxCorrespondence (fun _ : Unit ↦ barPhi i 0)
        (fun _ ↦ multiAgentHJBZeroTarget ν ty π i) ()).1

theorem isMaxOn_multiAgentBestResponseZero {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    IsMaxOn (multiAgentHJBZeroTarget ν ty π i) (barPhi i 0)
      (multiAgentBestResponseZero ν ty barPhi π i) :=
  ((multiAgentHJBZero_argmax_eq_singleton_at hTy hPhi i hπ).symm ▸ rfl :
    multiAgentBestResponseZero ν ty barPhi π i ∈
      argmaxCorrespondence (fun _ : Unit ↦ barPhi i 0)
        (fun _ ↦ multiAgentHJBZeroTarget ν ty π i) ()).2

theorem multiAgentBestResponseNonzero_mem {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π j w ∈ barPhi j w) :
    multiAgentBestResponseNonzero ν ty barPhi π i z ∈ barPhi i z := by
  classical
  by_cases hact : z ≠ 0 ∧ 0 < ν {e | (ty i).ζ e = z}
  · exact ((multiAgentHJBJump_argmax_eq_singleton_at hTy hPhi i hz hact.1 hact.2 hπ).symm ▸ rfl :
      multiAgentBestResponseNonzero ν ty barPhi π i z ∈
        argmaxCorrespondence (fun _ : Unit ↦ barPhi i z)
          (fun _ ↦ multiAgentHJBJumpTarget ν ty π i z) ()).1
  · obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert_of_mem _ hz)
    rw [multiAgentBestResponseNonzero_def, ite_eq_right_iff.mpr fun h ↦ absurd h hact,
      hbar, csInf_Icc hlu]
    exact ⟨le_rfl, hlu⟩

theorem isMaxOn_multiAgentBestResponseNonzero {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {z : ℝ} (hz : z ∈ Set.range (ty i).ζ) (hz0 : z ≠ 0)
    (hzpos : 0 < ν {e | (ty i).ζ e = z}) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ), π j w ∈ barPhi j w) :
    IsMaxOn (multiAgentHJBJumpTarget ν ty π i z) (barPhi i z)
      (multiAgentBestResponseNonzero ν ty barPhi π i z) :=
  ((multiAgentHJBJump_argmax_eq_singleton_at hTy hPhi i hz hz0 hzpos hπ).symm ▸ rfl :
    multiAgentBestResponseNonzero ν ty barPhi π i z ∈
      argmaxCorrespondence (fun _ : Unit ↦ barPhi i z)
        (fun _ ↦ multiAgentHJBJumpTarget ν ty π i z) ()).2

theorem multiAgentBestResponse_mem {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {f_off : ℝ → ℝ}
    (hf_off : ∀ z ∉ insert 0 (Set.range (ty i).ζ), f_off z ∈ barPhi i z)
    {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) (z : ℝ) :
    multiAgentBestResponse ν ty barPhi f_off π i z ∈ barPhi i z := by
  rw [multiAgentBestResponse_apply]
  split_ifs with hz0 hz_rg
  · exact hz0 ▸ multiAgentBestResponseZero_mem hTy hPhi i hπ
  · exact multiAgentBestResponseNonzero_mem hTy hPhi i hz_rg hπ
  · exact hf_off z fun h ↦ h.elim hz0 hz_rg

theorem measurable_multiAgentBestResponse {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) {f_off : ℝ → ℝ} (hf_off : Measurable f_off)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    Measurable (multiAgentBestResponse ν ty barPhi f_off π i) := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  rw [multiAgentBestResponse_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_override_finite (hTy'.2.2.2.1 i) hf_off)

end BestResponses

end Papers.arxiv_2503_16039

end
