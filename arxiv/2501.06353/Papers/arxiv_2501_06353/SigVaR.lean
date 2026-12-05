module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06353.EventFeasibility
public import PaperLib.Probability.Decision.RiskMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sigmoidal Value-at-Risk Approximation, Calibration, and Sequential Algorithm

Formalization of the modified sigmoidal indicator upper bound (`phiSig`), smooth core
(`rawSigmoid`) derivative scaling, conservative chance/event reformulations, sigmoidal
value-at-risk (`sigVaR`), asymptotic exactness as `β → ∞`, calibration (`betaBar`) dominating CVaR
and Bernstein bounds, and sequential SigVaR refinement from *Event Constrained Programming*
(`arXiv:2501.06353v1`), proved under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2501.06353v1`)
- Lines 225--234 (`\eqref{eq:sig_chance_constr}`) & 760: `rawSigmoid`, `phiSig`,
  `ite_pos_le_phiSig`, `contDiff_rawSigmoid`, `abs_deriv_rawSigmoid_le`,
  `abs_deriv_deriv_rawSigmoid_le`, `measureReal_le_zero_of_integral_phiSig_le`,
  `antitoneOn_phiSig_scaled`, `tendsto_phiSig_scaled_of_neg`, `tendsto_phiSig_scaled_of_pos`,
  `tendsto_integral_phiSig_scaled`.
- Lines 235--242 (`\eqref{eq:sigvar}`): `sigVaR`, `integral_phiSig_sub_sigVaR_le`,
  `sigVaR_le_zero_iff`, `sigVaR_add_const`, `sigVaR_mono`, `isMonetaryRiskMeasure_bcf_sigVaR`.
- Lines 243--244: `existsUnique_betaBar`, `betaBar`, `log_two_add_le_of_betaBar_le`,
  `phiSig_calibrated_le_hinge`, `phiSig_calibrated_le_exp`, `phiSig_cvarScaled_le_hinge`,
  `phiSig_cvarScaled_le_exp`, `integral_phiSig_le_of_cvar_bound`,
  `sigVaR_le_zero_of_rvExpectedShortfall_le_zero`.
- Lines 747--789 (`\label{sec:SigVaR}`, `\eqref{eq:infinite_sigvar}`):
  `IsPrintedInfiniteSigVaR`, `IsRepairedInfiniteSigVaR`, `exists_isRepairedInfiniteSigVaR_iff`,
  `seqSigVaRBeta`, `seqSigVaRGamma`, `exists_seqSigVaRBeta_ge`,
  `IsRepairedInfiniteSigVaR.seqSigVaR_succ`, `isRepairedInfiniteSigVaR_seqSigVaR_of_cvar`,
  `isEventProgramFeasible_of_seqSigVaR`, `tendsto_integral_seqSigVaR`.

## Formalization Notes
- **Omitted nonnegativity `0 ≤ φ(d)` in `\eqref{eq:infinite_sigvar}` (`main.tex:753--758`)**:
  Display `\eqref{eq:infinite_sigvar}` omits `φ(d) ∈ ℝ_+` (unlike lines 1181, 1408, and 227). On
  `volume.restrict (Icc 0 1)` with `β = 10`, `γ = 8`, `α = 19 / 20`, and `h(d) = 8 d - 7`,
  `IsPrintedInfiniteSigVaR` holds while `P.real {d | h d ≤ 0} = 7 / 8 < 19 / 20`
  (`exists_isPrintedInfiniteSigVaR_not_feasible`); `IsRepairedInfiniteSigVaR` restores it. -/

public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2501_06353

/-! ### 1. Modified sigmoidal generator and smooth core -/

section SigmoidalGenerator

/-- Smooth sigmoidal core `τ ↦ 2 * (1 + β) / (β + exp (-γ * τ)) - 1` prior to truncation. -/
noncomputable def rawSigmoid (β γ τ : ℝ) : ℝ := 2 * (1 + β) / (β + Real.exp (-γ * τ)) - 1
lemma rawSigmoid_def (β γ : ℝ) :
    rawSigmoid β γ = fun τ ↦ 2 * (1 + β) / (β + Real.exp (-γ * τ)) - 1 := by rfl
@[simp, grind =] lemma rawSigmoid_apply (β γ τ : ℝ) :
    rawSigmoid β γ τ = 2 * (1 + β) / (β + Real.exp (-γ * τ)) - 1 := by rfl
/-- Modified sigmoidal indicator upper bound `τ ↦ max 0 (rawSigmoid β γ τ)`. -/
noncomputable def phiSig (β γ τ : ℝ) : ℝ := max 0 (rawSigmoid β γ τ)
lemma phiSig_def (β γ : ℝ) : phiSig β γ = fun τ ↦ max 0 (rawSigmoid β γ τ) := by rfl
@[simp, grind =] lemma phiSig_apply (β γ τ : ℝ) :
    phiSig β γ τ = max 0 (rawSigmoid β γ τ) := by rfl

private lemma rawSigmoid_denom_pos {β : ℝ} (hβ : 0 ≤ β) (γ τ : ℝ) :
    0 < β + Real.exp (-γ * τ) := add_pos_of_nonneg_of_pos hβ (Real.exp_pos _)
theorem rawSigmoid_zero {β : ℝ} (hβ : -1 < β) (γ : ℝ) : rawSigmoid β γ 0 = 1 := by
  have hd : β + 1 ≠ 0 := by linarith
  rw [rawSigmoid_apply, mul_zero, Real.exp_zero]; field_simp [hd]; ring
theorem phiSig_zero {β : ℝ} (hβ : -1 < β) (γ : ℝ) : phiSig β γ 0 = 1 := by
  rw [phiSig_apply, rawSigmoid_zero hβ, max_eq_right zero_le_one]
theorem phiSig_nonneg (β γ τ : ℝ) : 0 ≤ phiSig β γ τ := le_max_left 0 _
theorem rawSigmoid_le_phiSig (β γ τ : ℝ) : rawSigmoid β γ τ ≤ phiSig β γ τ := le_max_right 0 _
theorem rawSigmoid_lt_one_add_two_div {β : ℝ} (hβ : 0 < β) (γ τ : ℝ) :
    rawSigmoid β γ τ < 1 + 2 / β := by
  have hdiv : 2 * (1 + β) / (β + Real.exp (-γ * τ)) < 2 * (1 + β) / β :=
    div_lt_div_of_pos_left (by positivity) hβ (lt_add_of_pos_right β (Real.exp_pos _))
  have heq : 2 * (1 + β) / β - 1 = 1 + 2 / β := by field_simp [hβ.ne']; ring
  linarith [rawSigmoid_apply β γ τ]
theorem phiSig_le_one_add_two_div {β : ℝ} (hβ : 0 < β) (γ τ : ℝ) : phiSig β γ τ ≤ 1 + 2 / β :=
  max_le (by positivity) (rawSigmoid_lt_one_add_two_div hβ γ τ).le
theorem monotone_rawSigmoid {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) : Monotone (rawSigmoid β γ) := by
  intro τ₁ τ₂ hle
  have hexp : Real.exp (-γ * τ₂) ≤ Real.exp (-γ * τ₁) := Real.exp_le_exp.mpr (by nlinarith)
  have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (1 + β))
    (rawSigmoid_denom_pos hβ γ τ₂) (by linarith : β + Real.exp (-γ * τ₂) ≤ β + Real.exp (-γ * τ₁))
  linarith [rawSigmoid_apply β γ τ₁, rawSigmoid_apply β γ τ₂]
theorem monotone_phiSig {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) : Monotone (phiSig β γ) :=
  fun _ _ hle ↦ max_le_max_left 0 (monotone_rawSigmoid hβ hγ hle)

/-- Pointwise dominance of `phiSig β γ` over the strict-violation indicator on `(0, ∞)`. -/
theorem ite_pos_le_phiSig {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (τ : ℝ) :
    (if 0 < τ then (1 : ℝ) else 0) ≤ phiSig β γ τ := by
  split_ifs with hτ
  · exact (phiSig_zero (by linarith) γ).symm.trans_le (monotone_phiSig hβ hγ hτ.le)
  · exact phiSig_nonneg β γ τ

/-- Smoothness (`ContDiff ℝ n` for arbitrary `n : WithTop ℕ∞`) of `rawSigmoid β γ` for `0 ≤ β`. -/
theorem contDiff_rawSigmoid {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (rawSigmoid β γ) := by
  rw [rawSigmoid_def]; exact (contDiff_const.div
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    fun τ ↦ (rawSigmoid_denom_pos hβ γ τ).ne').sub contDiff_const
theorem continuous_rawSigmoid {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) : Continuous (rawSigmoid β γ) :=
  (contDiff_rawSigmoid hβ γ 0).continuous
theorem continuous_phiSig {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) : Continuous (phiSig β γ) :=
  continuous_const.max (continuous_rawSigmoid hβ γ)
theorem integrable_phiSig_comp {D : Type*} [MeasurableSpace D] {P : Measure D} [IsFiniteMeasure P]
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) {h : D → ℝ} (hh : AEMeasurable h P) :
    Integrable (fun d ↦ phiSig β γ (h d)) P := (integrable_const (1 + 2 / β)).mono'
  ((continuous_phiSig hβ.le γ).measurable.comp_aemeasurable hh).aestronglyMeasurable
  (Filter.Eventually.of_forall fun d ↦ (Real.norm_of_nonneg (phiSig_nonneg β γ (h d))).trans_le
    (phiSig_le_one_add_two_div hβ γ (h d)))
theorem hasDerivAt_rawSigmoid {β : ℝ} (hβ : 0 ≤ β) (γ τ : ℝ) : HasDerivAt (rawSigmoid β γ)
    (2 * (1 + β) * γ * Real.exp (-γ * τ) / (β + Real.exp (-γ * τ)) ^ 2) τ := by
  have hd : β + Real.exp (-γ * τ) ≠ 0 := (rawSigmoid_denom_pos hβ γ τ).ne'
  have hraw := ((hasDerivAt_const τ (2 * (1 + β))).div
    ((((hasDerivAt_id τ).const_mul (-γ)).exp).const_add β) hd).sub_const 1
  exact (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp only [id_eq]; field_simp [hd]; ring)
theorem deriv_rawSigmoid {β : ℝ} (hβ : 0 ≤ β) (γ τ : ℝ) : deriv (rawSigmoid β γ) τ =
    2 * (1 + β) * γ * Real.exp (-γ * τ) / (β + Real.exp (-γ * τ)) ^ 2 :=
  (hasDerivAt_rawSigmoid hβ γ τ).deriv
private lemma four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Sharp uniform `O(γ)` bound on `|deriv (rawSigmoid β γ) τ|` for `0 < β` and `0 ≤ γ`. -/
theorem abs_deriv_rawSigmoid_le {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (τ : ℝ) :
    |deriv (rawSigmoid β γ) τ| ≤ (1 + β) / (2 * β) * γ := by
  rw [deriv_rawSigmoid hβ.le γ τ]; set e := Real.exp (-γ * τ)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos (add_pos hβ (Real.exp_pos _)) 2)]
  have h1 : (1 + β) / (2 * β) * γ * (4 * β * e) = 2 * (1 + β) * γ * e := by
    field_simp [hβ.ne']; ring
  exact h1.symm.trans_le (mul_le_mul_of_nonneg_left (four_mul_le_sq_add β e) (by positivity))
private lemma hasDerivAt_deriv_rawSigmoid {β : ℝ} (hβ : 0 ≤ β) (γ τ : ℝ) :
    HasDerivAt (deriv (rawSigmoid β γ)) (2 * (1 + β) * γ ^ 2 * Real.exp (-γ * τ) *
      (Real.exp (-γ * τ) - β) / (β + Real.exp (-γ * τ)) ^ 3) τ := by
  have hd : β + Real.exp (-γ * τ) ≠ 0 := (rawSigmoid_denom_pos hβ γ τ).ne'
  have hexp := ((hasDerivAt_id τ).const_mul (-γ)).exp
  have hq := (hexp.const_mul (2 * (1 + β) * γ)).div ((hexp.const_add β).pow 2) (pow_ne_zero 2 hd)
  exact (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
    deriv_rawSigmoid hβ γ x)).congr_deriv
      (by simp only [id_eq, Pi.pow_apply]; field_simp [hd]; ring)
theorem deriv_deriv_rawSigmoid {β : ℝ} (hβ : 0 ≤ β) (γ τ : ℝ) :
    deriv (deriv (rawSigmoid β γ)) τ = 2 * (1 + β) * γ ^ 2 * Real.exp (-γ * τ) *
      (Real.exp (-γ * τ) - β) / (β + Real.exp (-γ * τ)) ^ 3 :=
  (hasDerivAt_deriv_rawSigmoid hβ γ τ).deriv

/-- Global uniform `O(γ²)` bound on `|deriv (deriv (rawSigmoid β γ)) τ|` for `0 < β`. -/
theorem abs_deriv_deriv_rawSigmoid_le {β : ℝ} (hβ : 0 < β) (γ τ : ℝ) :
    |deriv (deriv (rawSigmoid β γ)) τ| ≤ (1 + β) / (2 * β) * γ ^ 2 := by
  rw [deriv_deriv_rawSigmoid hβ.le γ τ]; set e := Real.exp (-γ * τ)
  have he : 0 < e := Real.exp_pos _; have hd : 0 < β + e := add_pos hβ he
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + β) * γ ^ 2 * e),
    abs_of_pos (pow_pos hd 3), div_le_iff₀ (pow_pos hd 3)]
  have h1 : 2 * (1 + β) * γ ^ 2 * e * |e - β| ≤ 2 * (1 + β) * γ ^ 2 * (e * (β + e)) := by
    rw [mul_assoc (2 * (1 + β) * γ ^ 2)]; exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) he.le) (by positivity)
  have h2 : 4 * β * (e * (β + e)) ≤ (β + e) ^ 3 := by
    nlinarith [four_mul_le_sq_add β e, pow_pos hd 2]
  have h3 : 2 * (1 + β) * γ ^ 2 * (e * (β + e)) =
      (1 + β) / (2 * β) * γ ^ 2 * (4 * β * (e * (β + e))) := by field_simp [hβ.ne']; ring
  exact h1.trans (h3.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity)))
end SigmoidalGenerator

/-! ### 2. Conservative reformulations, infinite-domain discrepancy, and asymptotic exactness -/

section ConservativeAndAsymptotic
variable {D : Type*} [MeasurableSpace D] {P : Measure D}

/-- Conservative chance bound `∫ d, phiSig β γ (h d) ∂P ≤ 1 - α → α ≤ P.real {d | h d ≤ 0}`. -/
theorem measureReal_le_zero_of_integral_phiSig_le [IsProbabilityMeasure P] {β γ α : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) {h : D → ℝ} (hh : Measurable h)
    (hint : ∫ d, phiSig β γ (h d) ∂P ≤ 1 - α) : α ≤ P.real {d | h d ≤ 0} := by
  have hm_le : MeasurableSet {d | h d ≤ 0} := measurableSet_le hh measurable_const
  have hcompl : ({d | h d ≤ 0} : Set D)ᶜ = {d | 0 < h d} := by ext d; simp
  have hprob : P.real {d | h d ≤ 0} + P.real {d | 0 < h d} = 1 :=
    hcompl ▸ probReal_add_probReal_compl hm_le
  have hm_gt : MeasurableSet {d | 0 < h d} := hcompl ▸ hm_le.compl
  have hle_int : P.real {d | 0 < h d} ≤ ∫ d, phiSig β γ (h d) ∂P := by
    rw [← integral_indicator_one hm_gt]; exact integral_mono
      ((integrable_const (1 : ℝ)).indicator hm_gt) (integrable_phiSig_comp hβ γ hh.aemeasurable)
      fun d ↦ by simpa [Set.indicator_apply] using ite_pos_le_phiSig hβ.le hγ (h d)
  linarith
theorem isMeasureEventFeasible_of_integral_phiSig_le [IsProbabilityMeasure P] {β γ α : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) {h : D → ℝ} (hh : Measurable h)
    (hint : ∫ d, phiSig β γ (h d) ∂P ≤ 1 - α) : IsMeasureEventFeasible P logicAll ![h] α := by
  rw [isMeasureEventFeasible_iff, show eventSatisfiedSet logicAll (![h] : Fin 1 → D → ℝ) =
    {d | h d ≤ 0} by ext d; simp]; exact measureReal_le_zero_of_integral_phiSig_le hβ hγ hh hint

/-- Printed infinite-domain epigraph SigVaR relaxation omitting pointwise nonnegativity of `φ`. -/
def IsPrintedInfiniteSigVaR (P : Measure D) (β γ α : ℝ) (h φ : D → ℝ) : Prop :=
  (∀ d, rawSigmoid β γ (h d) ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ 1 - α
lemma isPrintedInfiniteSigVaR_def (P : Measure D) (β γ α : ℝ) (h φ : D → ℝ) :
    IsPrintedInfiniteSigVaR P β γ α h φ =
      ((∀ d, rawSigmoid β γ (h d) ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ 1 - α) := by rfl
@[simp, grind =] theorem isPrintedInfiniteSigVaR_iff {β γ α : ℝ} {h φ : D → ℝ} :
    IsPrintedInfiniteSigVaR P β γ α h φ ↔
      (∀ d, rawSigmoid β γ (h d) ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ 1 - α := by exact Iff.rfl
/-- Repaired infinite-domain epigraph SigVaR relaxation enforcing `0 ≤ φ d` pointwise. -/
def IsRepairedInfiniteSigVaR (P : Measure D) (β γ α : ℝ) (h φ : D → ℝ) : Prop :=
  (∀ d, 0 ≤ φ d) ∧ (∀ d, rawSigmoid β γ (h d) ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ 1 - α
lemma isRepairedInfiniteSigVaR_def (P : Measure D) (β γ α : ℝ) (h φ : D → ℝ) :
    IsRepairedInfiniteSigVaR P β γ α h φ = ((∀ d, 0 ≤ φ d) ∧
      (∀ d, rawSigmoid β γ (h d) ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ 1 - α) := by rfl
@[simp, grind =] theorem isRepairedInfiniteSigVaR_iff {β γ α : ℝ} {h φ : D → ℝ} :
    IsRepairedInfiniteSigVaR P β γ α h φ ↔ (∀ d, 0 ≤ φ d) ∧
      (∀ d, rawSigmoid β γ (h d) ≤ φ d) ∧ Integrable φ P ∧ ∫ d, φ d ∂P ≤ 1 - α := by exact Iff.rfl
/-- Equivalence between `IsRepairedInfiniteSigVaR` and `∫ d, phiSig β γ (h d) ∂P ≤ 1 - α`. -/
theorem exists_isRepairedInfiniteSigVaR_iff [IsFiniteMeasure P] {β γ α : ℝ} (hβ : 0 < β)
    {h : D → ℝ} (hh : Measurable h) :
    (∃ φ, IsRepairedInfiniteSigVaR P β γ α h φ) ↔ ∫ d, phiSig β γ (h d) ∂P ≤ 1 - α :=
  ⟨fun ⟨_, h0, hraw, hint_φ, hle⟩ ↦ (integral_mono (integrable_phiSig_comp hβ γ hh.aemeasurable)
      hint_φ fun d ↦ max_le (h0 d) (hraw d)).trans hle,
   fun hle ↦ ⟨fun d ↦ phiSig β γ (h d), fun d ↦ phiSig_nonneg β γ (h d),
    fun d ↦ rawSigmoid_le_phiSig β γ (h d), integrable_phiSig_comp hβ γ hh.aemeasurable, hle⟩⟩
theorem IsRepairedInfiniteSigVaR.isMeasureEventFeasible [IsProbabilityMeasure P] {β γ α : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) {h φ : D → ℝ} (hh : Measurable h)
    (hrep : IsRepairedInfiniteSigVaR P β γ α h φ) : IsMeasureEventFeasible P logicAll ![h] α :=
  isMeasureEventFeasible_of_integral_phiSig_le hβ hγ hh
    ((exists_isRepairedInfiniteSigVaR_iff hβ hh).mp ⟨φ, hrep⟩)

/-- Counterexample on `volume.restrict (Icc 0 1)`: without `0 ≤ φ d`, `IsPrintedInfiniteSigVaR`
holds while `P.real {d | h d ≤ 0} < α`. -/
theorem exists_isPrintedInfiniteSigVaR_not_feasible :
    let P₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsProbabilityMeasure P₀ ∧ ∃ (β γ α : ℝ) (h φ : ℝ → ℝ),
      0 < β ∧ 0 < γ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ Measurable h ∧
        IsPrintedInfiniteSigVaR P₀ β γ α h φ ∧ P₀.real {d | h d ≤ 0} < α ∧
        ¬ IsMeasureEventFeasible P₀ logicAll ![h] α := by
  intro P₀; have hP₀ : IsProbabilityMeasure P₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  set φ : ℝ → ℝ := fun d ↦ (6 / 5 : ℝ) + (Iic (3 / 4 : ℝ)).indicator (fun _ ↦ (-21 / 10 : ℝ)) d
  have hprob : P₀.real {d : ℝ | 8 * d - 7 ≤ 0} = 7 / 8 := by
    have hset : {d : ℝ | 8 * d - 7 ≤ 0} ∩ Icc 0 1 = Icc 0 (7 / 8) := by
      ext d; simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, h0, by linarith⟩⟩
    rw [Measure.real, Measure.restrict_apply (measurableSet_le (by fun_prop) measurable_const),
      hset, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hP₀, 10, 8, 19 / 20, fun d ↦ 8 * d - 7, φ, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by fun_prop, ⟨fun d ↦ ?_, ?_, ?_⟩, by linarith, ?_⟩
  · by_cases hd3 : d ≤ 3 / 4
    · simp only [φ, Set.indicator_of_mem (mem_Iic.mpr hd3)]
      have hexp8 : (256 : ℝ) < Real.exp 8 := by
        have hp := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
          (by norm_num) (by decide : 8 ≠ 0)
        have he8 : (Real.exp 1) ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      have hexpd : (256 : ℝ) < Real.exp (-8 * (8 * d - 7)) :=
        hexp8.trans_le (Real.exp_le_exp.mpr (by linarith))
      have hdiv : 2 * (1 + (10 : ℝ)) / (10 + Real.exp (-8 * (8 * d - 7))) ≤ 1 / 10 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith [rawSigmoid_apply 10 8 (8 * d - 7)]
    · simp only [φ, Set.indicator_of_notMem (fun h : d ∈ Iic (3 / 4) ↦ hd3 (mem_Iic.mp h))]
      linarith [rawSigmoid_lt_one_add_two_div (by norm_num : (0 : ℝ) < 10) 8 (8 * d - 7)]
  · exact (integrable_const _).add ((integrable_const _).indicator measurableSet_Iic)
  · have hi : Iic (3 / 4 : ℝ) ∩ Icc 0 1 = Icc 0 (3 / 4) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, by linarith⟩⟩
    have hval : ∫ d, φ d ∂P₀ = -3 / 8 := by
      simp only [φ]; rw [integral_add (integrable_const _)
        ((integrable_const _).indicator measurableSet_Iic), integral_const,
        integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, smul_eq_mul,
        probReal_univ, Measure.real, Measure.restrict_restrict measurableSet_Iic,
        Measure.restrict_apply_univ, hi, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    linarith
  · rw [isMeasureEventFeasible_iff, show eventSatisfiedSet logicAll
      (![fun d : ℝ ↦ 8 * d - 7] : Fin 1 → ℝ → ℝ) = {d | 8 * d - 7 ≤ 0} by ext d; simp, hprob]
    norm_num

/-- Pointwise tightening: `b ↦ rawSigmoid b ((1 + b) * θ) τ` is antitone on `[0, ∞)`. -/
theorem antitoneOn_rawSigmoid_scaled (θ τ : ℝ) :
    AntitoneOn (fun b : ℝ ↦ rawSigmoid b ((1 + b) * θ) τ) (Set.Ici 0) := by
  set c := θ * τ
  have hder : ∀ b : ℝ, 0 ≤ b → HasDerivAt (fun x : ℝ ↦ rawSigmoid x ((1 + x) * θ) τ)
      (2 * (Real.exp (-((1 + b) * c)) * (1 + (1 + b) * c) - 1) /
        (b + Real.exp (-((1 + b) * c))) ^ 2) b := fun b hb ↦ by
    have hd : b + Real.exp (-((1 + b) * c)) ≠ 0 :=
      (add_pos_of_nonneg_of_pos hb (Real.exp_pos _)).ne'
    have hexp := ((((hasDerivAt_id b).const_add 1).mul_const c).neg).exp
    have hq := ((((hasDerivAt_id b).const_add 1).const_mul 2).div
      ((hasDerivAt_id b).add hexp) hd).sub_const 1
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [rawSigmoid_apply, Pi.div_apply, Pi.add_apply, Pi.neg_apply, id_eq]
      congr 3; dsimp [c]; ring
    · simp only [Pi.add_apply, Pi.neg_apply, id_eq]; field_simp [hd]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun b hb ↦ (hder b hb).continuousAt.continuousWithinAt)
    (fun b hb ↦ (hder b (interior_subset hb)).differentiableAt.differentiableWithinAt)
    fun b hb ↦ ?_
  rw [(hder b (interior_subset hb)).deriv]; set v := (1 + b) * c
  have hv : Real.exp (-v) * (1 + v) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp v] : 1 + v ≤ Real.exp v)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
theorem antitoneOn_phiSig_scaled (θ τ : ℝ) :
    AntitoneOn (fun b : ℝ ↦ phiSig b ((1 + b) * θ) τ) (Set.Ici 0) :=
  fun _ hb₁ _ hb₂ hle ↦ max_le_max_left 0 (antitoneOn_rawSigmoid_scaled θ τ hb₁ hb₂ hle)
theorem eventually_phiSig_scaled_eq_zero_of_neg {θ τ : ℝ} (hθ : 0 < θ) (hτ : τ < 0) :
    ∀ᶠ β : ℝ in Filter.atTop, phiSig β ((1 + β) * θ) τ = 0 := by
  set c := -θ * τ; have hc : 0 < c := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hθ) hτ
  refine Filter.eventually_atTop.mpr ⟨max 1 (8 / c ^ 2), fun β hβ ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβc : 8 ≤ β * c ^ 2 := (div_le_iff₀ (pow_pos hc 2)).mp ((le_max_right _ _).trans hβ)
  set u := (1 + β) * c; have hu : 0 < u := by positivity
  have h2 : 1 + u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hexp_sq : (u / 2) ^ 2 ≤ Real.exp u :=
    (show (u / 2) ^ 2 ≤ (1 + u / 2) * (1 + u / 2) by nlinarith).trans
      ((mul_le_mul h2 h2 (by positivity) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_halves]))
  have hquad : 2 * (1 + β) ≤ (u / 2) ^ 2 := by
    rw [show (u / 2) ^ 2 = (1 + β) * ((1 + β) * c ^ 2 / 4) by dsimp [u]; ring]; nlinarith
  rw [phiSig_apply, max_eq_left_iff, rawSigmoid_apply,
    show -((1 + β) * θ) * τ = u by dsimp [u, c]; ring]
  linarith [(div_le_one (add_pos_of_pos_of_nonneg (by linarith) (Real.exp_pos u).le)).mpr
    (by linarith : 2 * (1 + β) ≤ β + Real.exp u)]
theorem tendsto_phiSig_scaled_of_neg {θ τ : ℝ} (hθ : 0 < θ) (hτ : τ < 0) :
    Tendsto (fun β : ℝ ↦ phiSig β ((1 + β) * θ) τ) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.congr'
    ((eventually_phiSig_scaled_eq_zero_of_neg hθ hτ).mono fun _ h ↦ h.symm)
theorem tendsto_phiSig_scaled_of_pos {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) :
    Tendsto (fun β : ℝ ↦ phiSig β ((1 + β) * θ) τ) Filter.atTop (nhds 1) := by
  have hup : Tendsto (fun β : ℝ ↦ 1 + 2 / β) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.eventually_atTop.mpr ⟨1, fun β hβ ↦ ?_⟩) (Filter.eventually_atTop.mpr ⟨1,
      fun β hβ ↦ phiSig_le_one_add_two_div (by linarith) ((1 + β) * θ) τ⟩)
  simpa [hτ] using ite_pos_le_phiSig (by linarith) (by positivity : 0 ≤ (1 + β) * θ) τ

/-- Asymptotic exactness as `β → ∞`: when `P {d | h d = 0} = 0` and `0 < θ`,
`∫ d, phiSig β ((1 + β) * θ) (h d) ∂P → P.real {d | 0 < h d}`. -/
theorem tendsto_integral_phiSig_scaled [IsProbabilityMeasure P] {θ : ℝ} (hθ : 0 < θ)
    {h : D → ℝ} (hh : Measurable h) (hzero : P {d | h d = 0} = 0) :
    Tendsto (fun β : ℝ ↦ ∫ d, phiSig β ((1 + β) * θ) (h d) ∂P)
      Filter.atTop (nhds (P.real {d | 0 < h d})) := by
  rw [← integral_indicator_one (measurableSet_lt measurable_const hh)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : D ↦ (3 : ℝ))
    (Filter.eventually_atTop.mpr ⟨1, fun β hβ ↦
      ((continuous_phiSig (by linarith) ((1 + β) * θ)).measurable.comp hh).aestronglyMeasurable⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun β hβ ↦ Filter.Eventually.of_forall fun d ↦ ?_⟩)
    (integrable_const 3) ?_
  · rw [Real.norm_of_nonneg (phiSig_nonneg β ((1 + β) * θ) (h d))]
    have hle := phiSig_le_one_add_two_div (by linarith : 0 < β) ((1 + β) * θ) (h d)
    linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < β)).mpr (by linarith : (2 : ℝ) ≤ 2 * β)]
  · have hae : ∀ᵐ d ∂P, h d ≠ 0 := by rw [ae_iff]; convert hzero using 2; ext d; simp
    refine hae.mono fun d hd ↦ ?_; rcases lt_trichotomy (h d) 0 with hlt | heq | hgt
    · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le : d ∉ {x | 0 < h x})]
      exact tendsto_phiSig_scaled_of_neg hθ hlt
    · exact absurd heq hd
    · rw [Set.indicator_of_mem (hgt : d ∈ {x | 0 < h x}), Pi.one_apply]
      exact tendsto_phiSig_scaled_of_pos hθ hgt
end ConservativeAndAsymptotic

/-! ### 3. Sigmoidal Value-at-Risk (`sigVaR`) -/

section SigVaR
variable {D : Type*} [MeasurableSpace D] {P : Measure D}

/-- Sigmoidal Value-at-Risk `inf {λ : ℝ | ∫ d, phiSig β γ (T d - λ) ∂P ≤ 1 - α}`. -/
noncomputable def sigVaR (P : Measure D) (α β γ : ℝ) (T : D → ℝ) : ℝ :=
  sInf {lam : ℝ | ∫ d, phiSig β γ (T d - lam) ∂P ≤ 1 - α}
lemma sigVaR_def (P : Measure D) (α β γ : ℝ) :
    sigVaR P α β γ = fun T ↦ sInf {lam : ℝ | ∫ d, phiSig β γ (T d - lam) ∂P ≤ 1 - α} := by rfl
@[simp, grind =] lemma sigVaR_apply (P : Measure D) (α β γ : ℝ) (T : D → ℝ) :
    sigVaR P α β γ T = sInf {lam : ℝ | ∫ d, phiSig β γ (T d - lam) ∂P ≤ 1 - α} := by rfl
theorem antitone_integral_phiSig_sub [IsFiniteMeasure P] {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    {T : D → ℝ} (hT : Measurable T) : Antitone (fun lam : ℝ ↦ ∫ d, phiSig β γ (T d - lam) ∂P) :=
  fun _ _ hle ↦ integral_mono (integrable_phiSig_comp hβ γ (hT.sub measurable_const).aemeasurable)
    (integrable_phiSig_comp hβ γ (hT.sub measurable_const).aemeasurable)
    fun d ↦ monotone_phiSig hβ.le hγ (sub_le_sub_left hle (T d))
theorem continuous_integral_phiSig_sub [IsFiniteMeasure P] {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {T : D → ℝ} (hT : Measurable T) : Continuous (fun lam : ℝ ↦ ∫ d, phiSig β γ (T d - lam) ∂P) :=
  continuous_of_dominated (fun _ ↦ ((continuous_phiSig hβ.le γ).measurable.comp
      (hT.sub measurable_const)).aestronglyMeasurable)
    (fun lam ↦ Filter.Eventually.of_forall fun d ↦
      (Real.norm_of_nonneg (phiSig_nonneg β γ (T d - lam))).trans_le
        (phiSig_le_one_add_two_div hβ γ (T d - lam))) (integrable_const (1 + 2 / β))
    (Filter.Eventually.of_forall fun _ ↦
      (continuous_phiSig hβ.le γ).comp (continuous_const.sub continuous_id))
private lemma tendsto_integral_phiSig_sub_of_pointwise (P : Measure D) [IsFiniteMeasure P]
    (l : Filter ℝ) [l.IsCountablyGenerated] {β γ : ℝ} (hβ : 0 < β) {T f : D → ℝ}
    (hT : Measurable T) (hpt : ∀ d, Tendsto (fun lam ↦ phiSig β γ (T d - lam)) l (nhds (f d))) :
    Tendsto (fun lam : ℝ ↦ ∫ d, phiSig β γ (T d - lam) ∂P) l (nhds (∫ d, f d ∂P)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ : D ↦ 1 + 2 / β)
    (Filter.Eventually.of_forall fun _ ↦ ((continuous_phiSig hβ.le γ).measurable.comp
      (hT.sub measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun lam ↦ Filter.Eventually.of_forall fun d ↦
      (Real.norm_of_nonneg (phiSig_nonneg β γ (T d - lam))).trans_le
        (phiSig_le_one_add_two_div hβ γ (T d - lam)))
    (integrable_const (1 + 2 / β)) (Filter.Eventually.of_forall hpt)
private lemma tendsto_integral_phiSig_sub_atTop (P : Measure D) [IsFiniteMeasure P] {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) :
    Tendsto (fun lam : ℝ ↦ ∫ d, phiSig β γ (T d - lam) ∂P) Filter.atTop (nhds 0) := by
  rw [← integral_zero D ℝ (μ := P)]
  refine tendsto_integral_phiSig_sub_of_pointwise P Filter.atTop hβ hT fun d ↦
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨T d + Real.log (2 + β) / γ, fun lam hlam ↦ ?_⟩)
  have harg : Real.log (2 + β) ≤ -γ * (T d - lam) := by
    have := (div_le_iff₀ hγ).mp (by linarith : Real.log (2 + β) / γ ≤ lam - T d); linarith
  have hexp : 2 + β ≤ Real.exp (-γ * (T d - lam)) :=
    (Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr harg)
  have hdiv : 2 * (1 + β) / (β + Real.exp (-γ * (T d - lam))) ≤ 1 :=
    (div_le_one (rawSigmoid_denom_pos hβ.le γ (T d - lam))).mpr (by linarith)
  exact (max_eq_left (by linarith [rawSigmoid_apply β γ (T d - lam)])).symm
private lemma tendsto_integral_phiSig_sub_atBot (P : Measure D) [IsProbabilityMeasure P] {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) :
    Tendsto (fun lam : ℝ ↦ ∫ d, phiSig β γ (T d - lam) ∂P) Filter.atBot (nhds (1 + 2 / β)) := by
  rw [← (by simp : ∫ _ : D, (1 + 2 / β : ℝ) ∂P = 1 + 2 / β)]
  refine tendsto_integral_phiSig_sub_of_pointwise P Filter.atBot hβ hT fun d ↦ ?_
  have hexp0 : Tendsto (fun lam : ℝ ↦ Real.exp (-γ * (T d - lam))) Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (((tendsto_const_nhds (x := -γ * T d)).add_atBot (tendsto_id.const_mul_atBot hγ)).congr
        fun lam ↦ by dsimp; ring)
  have hlim : 2 * (1 + β) / (β + 0) - 1 = 1 + 2 / β := by field_simp [hβ.ne']; ring
  have hraw : Tendsto (fun lam : ℝ ↦ rawSigmoid β γ (T d - lam))
      Filter.atBot (nhds (1 + 2 / β)) := hlim ▸
    (tendsto_const_nhds.div (tendsto_const_nhds.add hexp0) (by linarith)).sub tendsto_const_nhds
  exact max_eq_right (by positivity : 0 ≤ 1 + 2 / β) ▸ tendsto_const_nhds.max hraw
theorem nonempty_sigVaR_set [IsFiniteMeasure P] {α β γ : ℝ} (hα1 : α < 1) (hβ : 0 < β)
    (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) :
    {lam : ℝ | ∫ d, phiSig β γ (T d - lam) ∂P ≤ 1 - α}.Nonempty :=
  let ⟨lam, hlam⟩ := ((tendsto_integral_phiSig_sub_atTop P hβ hγ hT).eventually
    (gt_mem_nhds (sub_pos.mpr hα1))).exists; ⟨lam, hlam.le⟩
theorem bddBelow_sigVaR_set [IsProbabilityMeasure P] {α β γ : ℝ} (hα0 : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) :
    BddBelow {lam : ℝ | ∫ d, phiSig β γ (T d - lam) ∂P ≤ 1 - α} := by
  rcases Filter.eventually_atBot.mp ((tendsto_integral_phiSig_sub_atBot P hβ hγ hT).eventually
    (lt_mem_nhds (by linarith [div_pos zero_lt_two hβ] : 1 - α < 1 + 2 / β))) with ⟨B, hB⟩
  exact ⟨B, fun lam hlam ↦ by
    by_contra hltB; exact not_lt_of_ge hlam (hB lam (le_of_not_ge hltB))⟩

/-- Attainment of the infimum in `sigVaR` for `0 ≤ α < 1`, `0 < β`, and `0 < γ`. -/
theorem integral_phiSig_sub_sigVaR_le [IsProbabilityMeasure P] {α β γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hβ : 0 < β) (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) :
    ∫ d, phiSig β γ (T d - sigVaR P α β γ T) ∂P ≤ 1 - α :=
  (isClosed_le (continuous_integral_phiSig_sub hβ γ hT) continuous_const).csInf_mem
    (nonempty_sigVaR_set hα1 hβ hγ hT) (bddBelow_sigVaR_set hα0 hβ hγ hT)

/-- Exact sublevel reformulation `sigVaR P α β γ T ≤ 0 ↔ ∫ d, phiSig β γ (T d) ∂P ≤ 1 - α`. -/
theorem sigVaR_le_zero_iff [IsProbabilityMeasure P] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) :
    sigVaR P α β γ T ≤ 0 ↔ ∫ d, phiSig β γ (T d) ∂P ≤ 1 - α := by
  refine ⟨fun hle ↦ ?_,
    fun hle ↦ csInf_le (bddBelow_sigVaR_set hα0 hβ hγ hT) (by simpa using hle)⟩
  simpa using (antitone_integral_phiSig_sub (P := P) hβ hγ.le hT hle).trans
    (integral_phiSig_sub_sigVaR_le (P := P) hα0 hα1 hβ hγ hT)
theorem sigVaR_add_const [IsProbabilityMeasure P] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hγ : 0 < γ) {T : D → ℝ} (hT : Measurable T) (c : ℝ) :
    sigVaR P α β γ (fun d ↦ T d + c) = sigVaR P α β γ T + c := by
  have hTc : Measurable (fun d ↦ T d + c) := hT.add measurable_const
  refine le_antisymm (csInf_le (bddBelow_sigVaR_set hα0 hβ hγ hTc) ?_)
    (le_csInf (nonempty_sigVaR_set hα1 hβ hγ hTc) fun lam hlam ↦ ?_)
  · simpa [add_sub_add_right_eq_sub] using integral_phiSig_sub_sigVaR_le (P := P) hα0 hα1 hβ hγ hT
  · have hmem : lam - c ∈ {u : ℝ | ∫ d, phiSig β γ (T d - u) ∂P ≤ 1 - α} := by
      dsimp only [mem_ofPred_eq] at hlam ⊢; convert hlam using 3; ring
    have hle := csInf_le (bddBelow_sigVaR_set hα0 hβ hγ hT) hmem
    rw [← sigVaR_apply] at hle; linarith
theorem sigVaR_mono [IsProbabilityMeasure P] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 < β) (hγ : 0 < γ) {T₁ T₂ : D → ℝ} (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    (hle : ∀ d, T₁ d ≤ T₂ d) : sigVaR P α β γ T₁ ≤ sigVaR P α β γ T₂ :=
  le_csInf (nonempty_sigVaR_set hα1 hβ hγ hT₂) fun lam hlam ↦
    csInf_le (bddBelow_sigVaR_set hα0 hβ hγ hT₁) ((integral_mono
      (integrable_phiSig_comp hβ γ (hT₁.sub measurable_const).aemeasurable)
      (integrable_phiSig_comp hβ γ (hT₂.sub measurable_const).aemeasurable)
      fun d ↦ monotone_phiSig hβ.le hγ.le (sub_le_sub_right (hle d) lam)).trans hlam)

/-- On bounded continuous functions, `sigVaR` is a monetary risk measure. -/
theorem isMonetaryRiskMeasure_bcf_sigVaR [TopologicalSpace D] [OpensMeasurableSpace D]
    [IsProbabilityMeasure P] {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 < β) (hγ : 0 < γ) :
    IsMonetaryRiskMeasure (1 : BoundedContinuousFunction D ℝ)
      (fun T : BoundedContinuousFunction D ℝ ↦ sigVaR P α β γ T) := by
  rw [isMonetaryRiskMeasure_iff]
  refine ⟨fun T₁ T₂ hle ↦ sigVaR_mono hα0 hα1 hβ hγ T₁.continuous.measurable
    T₂.continuous.measurable hle, fun T c ↦ ?_⟩
  rw [show (⇑(T + c • (1 : BoundedContinuousFunction D ℝ)) : D → ℝ) = fun d ↦ T d + c
    by ext d; simp]; exact sigVaR_add_const hα0 hα1 hβ hγ T.continuous.measurable c
end SigVaR

/-! ### 4. Calibration `betaBar`, CVaR/Bernstein dominance, and sequential SigVaR -/

section CalibrationAndSequential
variable {D : Type*} [MeasurableSpace D] {P : Measure D}

private noncomputable def betaCalibFn (b : ℝ) : ℝ := b - Real.log (2 + b)
private lemma strictMonoOn_betaCalibFn : StrictMonoOn betaCalibFn (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_id.sub (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
      fun b hb ↦ by change (2 + b : ℝ) ≠ 0; linarith [show 0 ≤ b from hb])) fun b hb ↦ ?_
  rw [interior_Ici, mem_Ioi] at hb
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (2 + x)) (2 + b)⁻¹ b := by
    simpa using ((hasDerivAt_id' b).const_add 2).log (by linarith)
  have hder : HasDerivAt betaCalibFn (1 - (2 + b)⁻¹) b :=
    ((hasDerivAt_id' b).sub hlog).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hder.deriv]; linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < 2 + b)]
private lemma betaCalibFn_two_lt_one : betaCalibFn 2 < 1 := by
  rw [betaCalibFn, show (2 + 2 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num; linarith [Real.log_two_gt_d9]
private lemma one_lt_betaCalibFn_three : 1 < betaCalibFn 3 := by
  rw [betaCalibFn, show (2 + 3 : ℝ) = 5 by norm_num]; have hexp2 : (5 : ℝ) < Real.exp 2 := by
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 5) hexp2, Real.log_exp 2]

/-- Existence and uniqueness of a positive real root of `b - log (2 + b) = 1`. -/
theorem existsUnique_betaBar : ∃! b : ℝ, 0 < b ∧ b - Real.log (2 + b) = 1 := by
  have hcont : ContinuousOn betaCalibFn (Set.Icc 2 3) :=
    continuousOn_id.sub (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
      fun b hb ↦ by change (2 + b : ℝ) ≠ 0; linarith [hb.1])
  rcases intermediate_value_Icc (by norm_num) hcont
    ⟨betaCalibFn_two_lt_one.le, one_lt_betaCalibFn_three.le⟩ with ⟨b, hb_mem, hb_eq⟩
  exact ⟨b, ⟨by linarith [hb_mem.1], hb_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦
    strictMonoOn_betaCalibFn.injOn hy_pos.le (by linarith [hb_mem.1] : 0 ≤ b)
      (hy_eq.trans hb_eq.symm)⟩

/-- Canonical positive calibration root `betaBar > 0` of `betaBar - log (2 + betaBar) = 1`. -/
noncomputable def betaBar : ℝ := Classical.choose existsUnique_betaBar.exists
theorem betaBar_pos : 0 < betaBar := (Classical.choose_spec existsUnique_betaBar.exists).1
theorem betaBar_sub_log_eq_one : betaBar - Real.log (2 + betaBar) = 1 :=
  (Classical.choose_spec existsUnique_betaBar.exists).2
theorem eq_betaBar_of_pos_of_sub_log_eq_one {b : ℝ} (hb : 0 < b)
    (heq : b - Real.log (2 + b) = 1) : b = betaBar :=
  existsUnique_betaBar.unique ⟨hb, heq⟩ ⟨betaBar_pos, betaBar_sub_log_eq_one⟩
theorem two_lt_betaBar : 2 < betaBar := by
  by_contra hle; push Not at hle
  have h1 := strictMonoOn_betaCalibFn.monotoneOn betaBar_pos.le (by norm_num : (0 : ℝ) ≤ 2) hle
  linarith [betaCalibFn_two_lt_one, show betaCalibFn betaBar = 1 from betaBar_sub_log_eq_one]
theorem betaBar_lt_three : betaBar < 3 := by
  by_contra hge; push Not at hge
  have h1 := strictMonoOn_betaCalibFn.monotoneOn (by norm_num : (0 : ℝ) ≤ 3) betaBar_pos.le hge
  linarith [one_lt_betaCalibFn_three, show betaCalibFn betaBar = 1 from betaBar_sub_log_eq_one]

/-- Every `β ≥ betaBar` satisfies `1 ≤ β` and `Real.log (2 + β) ≤ (β + 1) / 2`. -/
theorem log_two_add_le_of_betaBar_le {β : ℝ} (hβ : betaBar ≤ β) :
    1 ≤ β ∧ Real.log (2 + β) ≤ (β + 1) / 2 := by
  refine ⟨by linarith [two_lt_betaBar], ?_⟩
  set g : ℝ → ℝ := fun b ↦ (b + 1) / 2 - Real.log (2 + b)
  have hg_der : ∀ b, 0 < b → HasDerivAt g (1 / 2 - (2 + b)⁻¹) b := fun b hb ↦ by
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (2 + x)) (2 + b)⁻¹ b := by
      simpa using ((hasDerivAt_id' b).const_add 2).log (by linarith)
    exact ((((hasDerivAt_id' b).add_const 1).div_const 2).sub hlog).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg_mono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (((continuousOn_id.add continuousOn_const).div_const 2).sub
      (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun b hb ↦ by change (2 + b : ℝ) ≠ 0; linarith [show 0 ≤ b from hb]))
    (fun b hb ↦
      (hg_der b (by rwa [interior_Ici] at hb)).differentiableAt.differentiableWithinAt)
    fun b hb ↦ by
      rw [interior_Ici, mem_Ioi] at hb; rw [(hg_der b hb).deriv]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 + b)]
  have hle_g := hg_mono betaBar_pos.le (betaBar_pos.le.trans hβ) hβ
  dsimp only [g] at hle_g; linarith [betaBar_sub_log_eq_one, betaBar_lt_three]

/-- Pointwise CVaR hinge dominance: whenever `1 ≤ β` and `Real.log (2 + β) ≤ (β + 1) / 2`,
`phiSig β ((β + 1) / 2) x ≤ max 0 (1 + x)` for all `x : ℝ`. -/
theorem phiSig_calibrated_le_hinge {β : ℝ} (hβ1 : 1 ≤ β)
    (hlog : Real.log (2 + β) ≤ (β + 1) / 2) (x : ℝ) :
    phiSig β ((β + 1) / 2) x ≤ max 0 (1 + x) := by
  set c := (β + 1) / 2; have hβ0 : 0 < β := by linarith
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hf_neg_one : rawSigmoid β c (-1) ≤ 0 := by
    have hexp : 2 + β ≤ Real.exp (-c * (-1)) :=
      (Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have hdiv : 2 * (1 + β) / (β + Real.exp (-c * (-1))) ≤ 1 :=
      (div_le_one (rawSigmoid_denom_pos hβ0.le c (-1))).mpr (by linarith)
    linarith [rawSigmoid_apply β c (-1)]
  by_cases hx_neg1 : x ≤ -1
  · rw [phiSig_apply, max_eq_left ((monotone_rawSigmoid hβ0.le hc0.le hx_neg1).trans hf_neg_one)]
    exact le_max_left 0 (1 + x)
  push Not at hx_neg1; rw [phiSig_apply, max_eq_right (by linarith : 0 ≤ 1 + x)]
  refine max_le (by linarith) ?_; set t₀ := -2 * Real.log β / c
  have ht₀_le : t₀ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_nonneg hβ1]) hc0.le
  have hexp_t₀ : Real.exp (-c * t₀) = β ^ 2 := by
    have harg : -c * t₀ = (2 : ℕ) * Real.log β := by dsimp [t₀]; field_simp [hc0.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log hβ0]
  set g : ℝ → ℝ := fun t ↦ rawSigmoid β c t - (1 + t)
  have hg0 : g 0 = 0 := by dsimp [g]; rw [rawSigmoid_zero (by linarith) c]; ring
  have hg_der : ∀ t : ℝ, HasDerivAt g
      ((1 - Real.exp (-c * t)) * (Real.exp (-c * t) - β ^ 2) / (β + Real.exp (-c * t)) ^ 2) t :=
    fun t ↦ by
      have hd : β + Real.exp (-c * t) ≠ 0 := (rawSigmoid_denom_pos hβ0.le c t).ne'
      have hsub := (hasDerivAt_rawSigmoid hβ0.le c t).sub ((hasDerivAt_id' t).const_add 1)
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp [c]; field_simp [hd]; ring)
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_der s).differentiableAt
  suffices hg_le : g x ≤ 0 by dsimp [g] at hg_le; linarith
  by_cases hx0 : 0 ≤ x
  · refine (antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn (fun s hs ↦ ?_) (le_rfl : (0 : ℝ) ∈ Ici 0) hx0 hx0).trans_eq hg0
    rw [interior_Ici, mem_Ioi] at hs; rw [(hg_der s).deriv]
    have he1 : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)) (sq_nonneg _)
  push Not at hx0; by_cases hxt₀ : t₀ ≤ x
  · refine (monotoneOn_of_deriv_nonneg (convex_Icc t₀ 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn (fun s hs ↦ ?_)
      ⟨hxt₀, hx0.le⟩ ⟨ht₀_le, le_rfl⟩ hx0.le).trans_eq hg0
    rw [interior_Icc] at hs; rw [(hg_der s).deriv]
    have he1 : 1 ≤ Real.exp (-c * s) := Real.one_le_exp (by nlinarith [hs.2])
    have heβ : Real.exp (-c * s) ≤ β ^ 2 := hexp_t₀ ▸ Real.exp_le_exp.mpr (by nlinarith [hs.1])
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)
  push Not at hxt₀
  have hle_neg1 := antitoneOn_of_deriv_nonpos (convex_Iic t₀) hg_diff.continuous.continuousOn
    hg_diff.differentiableOn (fun s hs ↦ by
      rw [interior_Iic, mem_Iio] at hs; rw [(hg_der s).deriv]
      have heβ : β ^ 2 ≤ Real.exp (-c * s) := hexp_t₀ ▸ Real.exp_le_exp.mpr (by nlinarith)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)) (sq_nonneg _))
    (hx_neg1.trans hxt₀).le hxt₀.le hx_neg1.le
  dsimp [g] at hle_neg1 ⊢; linarith
theorem phiSig_calibrated_le_exp {β : ℝ} (hβ1 : 1 ≤ β)
    (hlog : Real.log (2 + β) ≤ (β + 1) / 2) (x : ℝ) : phiSig β ((β + 1) / 2) x ≤ Real.exp x :=
  (phiSig_calibrated_le_hinge hβ1 hlog x).trans
    (max_le (Real.exp_pos x).le (by linarith [Real.add_one_le_exp x]))
theorem phiSig_cvarScaled_le_hinge {β : ℝ} (hβ : betaBar ≤ β) (lam τ : ℝ) :
    phiSig β ((-1 / lam) * (β + 1) / 2) τ ≤ max 0 (1 - τ / lam) := by
  rcases log_two_add_le_of_betaBar_le hβ with ⟨hβ1, hlog⟩
  have heq : phiSig β ((-1 / lam) * (β + 1) / 2) τ = phiSig β ((β + 1) / 2) (-τ / lam) := by
    simp only [phiSig_apply, rawSigmoid_apply]; congr 3; ring
  rw [heq, show 1 - τ / lam = 1 + (-τ / lam) by ring]
  exact phiSig_calibrated_le_hinge hβ1 hlog (-τ / lam)
theorem phiSig_cvarScaled_le_exp {β : ℝ} (hβ : betaBar ≤ β) (lam τ : ℝ) :
    phiSig β ((-1 / lam) * (β + 1) / 2) τ ≤ Real.exp (-τ / lam) :=
  (phiSig_cvarScaled_le_hinge hβ lam τ).trans (max_le (Real.exp_pos _).le
    (by linarith [Real.add_one_le_exp (-τ / lam), show -τ / lam + 1 = 1 - τ / lam by ring]))

/-- Any CVaR auxiliary threshold `lam < 0` with `∫ d, max 0 (h d - lam) ∂P ≤ -lam * (1 - α)`
renders `h` SigVaR-feasible for every `β ≥ betaBar` at `γ = (-1 / lam) * (β + 1) / 2`. -/
theorem integral_phiSig_le_of_cvar_bound [IsProbabilityMeasure P] {β lam α : ℝ}
    (hβ : betaBar ≤ β) (hlam : lam < 0) {h : D → ℝ} (hh : Measurable h)
    (hint_h : Integrable (fun d ↦ max 0 (h d - lam)) P)
    (hcvar : ∫ d, max 0 (h d - lam) ∂P ≤ -lam * (1 - α)) :
    ∫ d, phiSig β ((-1 / lam) * (β + 1) / 2) (h d) ∂P ≤ 1 - α := by
  have hpos : 0 ≤ -1 / lam := div_nonneg_of_nonpos (by norm_num) hlam.le
  have hpt : ∀ d, phiSig β ((-1 / lam) * (β + 1) / 2) (h d) ≤ (-1 / lam) * max 0 (h d - lam) :=
    fun d ↦ (phiSig_cvarScaled_le_hinge hβ lam (h d)).trans_eq (by
      rw [mul_max_of_nonneg 0 (h d - lam) hpos, mul_zero]; congr 1; field_simp [hlam.ne]; ring)
  have hle := integral_mono (integrable_phiSig_comp (betaBar_pos.trans_le hβ) _ hh.aemeasurable)
    (hint_h.const_mul (-1 / lam)) hpt; rw [integral_const_mul] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left hcvar hpos).trans_eq (by field_simp [hlam.ne]))

/-- Bridge from `rvExpectedShortfall P α h ≤ 0` (`rvValueAtRisk P α h < 0`) to `sigVaR ≤ 0`. -/
theorem sigVaR_le_zero_of_rvExpectedShortfall_le_zero [IsProbabilityMeasure P] {β α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : betaBar ≤ β) {h : D → ℝ} (hh : Measurable h)
    (hint : Integrable h P) (hes : rvExpectedShortfall P α h ≤ 0)
    (hvar : rvValueAtRisk P α h < 0) :
    sigVaR P α β ((-1 / rvValueAtRisk P α h) * (β + 1) / 2) h ≤ 0 := by
  set lam := rvValueAtRisk P α h; have : IsProbabilityMeasure (P.map h) :=
    isProbabilityMeasure_iff.mpr (by rw [Measure.map_apply hh MeasurableSet.univ]; simp)
  have hru : rockafellarUryasevObj (P.map h) α lam ≤ 0 := by
    rw [show lam = valueAtRisk (P.map h) α from rvValueAtRisk_apply P α h,
      rockafellarUryasevObj_valueAtRisk
        ((integrable_map_measure aestronglyMeasurable_id hh.aemeasurable).mpr hint) hα]
    simpa [rvExpectedShortfall_apply] using hes
  rw [rockafellarUryasevObj_apply, integral_map (f := fun x : ℝ ↦ max (x - lam) 0) hh.aemeasurable
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable,
    integral_congr_ae (Filter.Eventually.of_forall fun d ↦ max_comm (h d - lam) 0)] at hru
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hcvar : ∫ d, max 0 (h d - lam) ∂P ≤ -lam * (1 - α) := by
    have := mul_le_mul_of_nonneg_left hru h1α.le
    have hmul : (1 - α) * (lam + (1 - α)⁻¹ * ∫ d, max 0 (h d - lam) ∂P) =
        (1 - α) * lam + ∫ d, max 0 (h d - lam) ∂P := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h1α.ne', one_mul]
    linarith
  have hβ0 : 0 < β := betaBar_pos.trans_le hβ; have hγ0 : 0 < (-1 / lam) * (β + 1) / 2 :=
    div_pos (mul_pos (div_pos_of_neg_of_neg (by norm_num) hvar) (by linarith)) (by norm_num)
  exact (sigVaR_le_zero_iff hα.1.le hα.2 hβ0 hγ0 hh).mpr (integral_phiSig_le_of_cvar_bound
    hβ hvar hh ((integrable_const (0 : ℝ)).sup (hint.sub (integrable_const lam))) hcvar)

/-- Sequential SigVaR parameter schedule `β_k = η ^ k * betaBar` (`k : ℕ`). -/
noncomputable def seqSigVaRBeta (η : ℝ) (k : ℕ) : ℝ := η ^ k * betaBar
lemma seqSigVaRBeta_def (η : ℝ) : seqSigVaRBeta η = fun k ↦ η ^ k * betaBar := by rfl
@[simp, grind =] lemma seqSigVaRBeta_apply (η : ℝ) (k : ℕ) :
    seqSigVaRBeta η k = η ^ k * betaBar := by rfl
theorem seqSigVaRBeta_zero (η : ℝ) : seqSigVaRBeta η 0 = betaBar := by simp
theorem seqSigVaRBeta_succ (η : ℝ) (k : ℕ) : seqSigVaRBeta η (k + 1) = η * seqSigVaRBeta η k := by
  simp [seqSigVaRBeta_apply, pow_succ, mul_assoc, mul_left_comm]
/-- Sequential SigVaR steepness schedule `γ_k = (-1 / lam) * (seqSigVaRBeta η k + 1) / 2`. -/
noncomputable def seqSigVaRGamma (lam η : ℝ) (k : ℕ) : ℝ :=
  (-1 / lam) * (seqSigVaRBeta η k + 1) / 2
lemma seqSigVaRGamma_def (lam η : ℝ) :
    seqSigVaRGamma lam η = fun k ↦ (-1 / lam) * (seqSigVaRBeta η k + 1) / 2 := by rfl
@[simp, grind =] lemma seqSigVaRGamma_apply (lam η : ℝ) (k : ℕ) :
    seqSigVaRGamma lam η k = (-1 / lam) * (seqSigVaRBeta η k + 1) / 2 := by rfl
theorem strictMono_seqSigVaRBeta {η : ℝ} (hη : 1 < η) : StrictMono (seqSigVaRBeta η) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hη hlt) betaBar_pos
theorem betaBar_le_seqSigVaRBeta {η : ℝ} (hη : 1 ≤ η) (k : ℕ) : betaBar ≤ seqSigVaRBeta η k := by
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hη) betaBar_pos.le
theorem seqSigVaRGamma_pos {lam η : ℝ} (hlam : lam < 0) (hη : 1 ≤ η) (k : ℕ) :
    0 < seqSigVaRGamma lam η k := by
  have hβ : 0 < seqSigVaRBeta η k := betaBar_pos.trans_le (betaBar_le_seqSigVaRBeta hη k)
  rw [seqSigVaRGamma_apply]
  exact div_pos (mul_pos (div_pos_of_neg_of_neg (by norm_num) hlam) (by linarith)) (by norm_num)
/-- Finite termination of the sequential SigVaR parameter update for `1 < η`. -/
theorem exists_seqSigVaRBeta_ge {η : ℝ} (hη : 1 < η) (betaStar : ℝ) :
    ∃ K : ℕ, betaStar ≤ seqSigVaRBeta η K :=
  (((tendsto_pow_atTop_atTop_of_one_lt hη).atTop_mul_const betaBar_pos).eventually
    (Filter.eventually_ge_atTop betaStar)).exists
/-- Step-to-step warm-start feasibility: any feasible epigraph pair `(h, φ)` at step `k` remains
feasible at step `k + 1` for `1 ≤ η`. -/
theorem IsRepairedInfiniteSigVaR.seqSigVaR_succ {lam η α : ℝ} (hη : 1 ≤ η) {k : ℕ} {h φ : D → ℝ}
    (hfeas : IsRepairedInfiniteSigVaR P (seqSigVaRBeta η k) (seqSigVaRGamma lam η k) α h φ) :
    IsRepairedInfiniteSigVaR P (seqSigVaRBeta η (k + 1))
      (seqSigVaRGamma lam η (k + 1)) α h φ := by
  rcases hfeas with ⟨h0, hraw, hint, hle⟩; refine ⟨h0, fun d ↦ ?_, hint, hle⟩
  have hβ0 : 0 ≤ seqSigVaRBeta η k := betaBar_pos.le.trans (betaBar_le_seqSigVaRBeta hη k)
  have hβ_le : seqSigVaRBeta η k ≤ seqSigVaRBeta η (k + 1) := by
    rw [seqSigVaRBeta_succ]; exact le_mul_of_one_le_left hβ0 hη
  have hγ : ∀ j, seqSigVaRGamma lam η j = (1 + seqSigVaRBeta η j) * (-1 / lam / 2) :=
    fun j ↦ by rw [seqSigVaRGamma_apply]; ring
  rw [hγ (k + 1)]; rw [hγ k] at hraw
  exact (antitoneOn_rawSigmoid_scaled (-1 / lam / 2) (h d) hβ0 (hβ0.trans hβ_le) hβ_le).trans
    (hraw d)
/-- Warm-start feasibility across all sequential iterations from any `lam < 0` CVaR solution. -/
theorem isRepairedInfiniteSigVaR_seqSigVaR_of_cvar {Z Q : Type*} [IsProbabilityMeasure P]
    {h : Z → (D → Q) → D → ℝ} {α lam η : ℝ} (hlam : lam < 0) (hη : 1 ≤ η) {z₀ : Z}
    {q₀ : D → Q} (hh : Measurable (h z₀ q₀))
    (hint : Integrable (fun d ↦ max 0 (h z₀ q₀ d - lam)) P)
    (hcvar : ∫ d, max 0 (h z₀ q₀ d - lam) ∂P ≤ -lam * (1 - α)) (k : ℕ) :
    IsRepairedInfiniteSigVaR P (seqSigVaRBeta η k) (seqSigVaRGamma lam η k) α (h z₀ q₀)
      (fun d ↦ phiSig (seqSigVaRBeta η k) (seqSigVaRGamma lam η k) (h z₀ q₀ d)) := by
  have hβk : betaBar ≤ seqSigVaRBeta η k := betaBar_le_seqSigVaRBeta hη k
  refine ⟨fun _ ↦ phiSig_nonneg _ _ _, fun _ ↦ rawSigmoid_le_phiSig _ _ _,
    integrable_phiSig_comp (betaBar_pos.trans_le hβk) _ hh.aemeasurable, ?_⟩
  simpa [seqSigVaRGamma_apply] using integral_phiSig_le_of_cvar_bound hβk hlam hh hint hcvar
/-- Every SigVaR-feasible iterate `(z_k, q_k)` satisfies the exact event-constrained program
`IsEventProgramFeasible` and `IsMeasureEventFeasible P logicAll ![h z_k q_k] α`. -/
theorem isEventProgramFeasible_of_seqSigVaR {Z Q : Type*} {m : ℕ} [IsProbabilityMeasure P]
    {Zset : Set Z} {Qset : Set (D → Q)} {g : Fin m → Z → (D → Q) → D → ℝ}
    {h : Z → (D → Q) → D → ℝ} {α lam η : ℝ} (hlam : lam < 0) (hη : 1 ≤ η) (k : ℕ)
    {z : Z} {q : D → Q} {φ : D → ℝ} (hz : z ∈ Zset) (hq : q ∈ Qset) (hg : ∀ j d, g j z q d ≤ 0)
    (hh : Measurable (h z q))
    (hfeas : IsRepairedInfiniteSigVaR P (seqSigVaRBeta η k) (seqSigVaRGamma lam η k) α
      (h z q) φ) :
    IsMeasureEventFeasible P logicAll ![h z q] α ∧
      IsEventProgramFeasible P Zset Qset g logicAll (fun z' q' ↦ ![h z' q']) α z q := by
  have hev := hfeas.isMeasureEventFeasible
    (betaBar_pos.trans_le (betaBar_le_seqSigVaRBeta hη k)) (seqSigVaRGamma_pos hlam hη k).le hh
  exact ⟨hev, isEventProgramFeasible_iff.mpr ⟨hz, hq, hg, hev⟩⟩
/-- Asymptotic indicator exactness along `(seqSigVaRBeta η k, seqSigVaRGamma lam η k)` as
`k → ∞` whenever `lam < 0`, `1 < η`, and `P {d | h d = 0} = 0`. -/
theorem tendsto_integral_seqSigVaR [IsProbabilityMeasure P] {lam η : ℝ} (hlam : lam < 0)
    (hη : 1 < η) {h : D → ℝ} (hh : Measurable h) (hzero : P {d | h d = 0} = 0) :
    Tendsto (fun k : ℕ ↦ ∫ d, phiSig (seqSigVaRBeta η k) (seqSigVaRGamma lam η k) (h d) ∂P)
      Filter.atTop (nhds (P.real {d | 0 < h d})) := by
  have hθ : 0 < -1 / (2 * lam) :=
    div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by norm_num) hlam)
  have hγ_eq : ∀ k : ℕ, seqSigVaRGamma lam η k =
      (1 + seqSigVaRBeta η k) * (-1 / (2 * lam)) := fun k ↦ by
    rw [seqSigVaRGamma_apply]; field_simp [hlam.ne]; ring
  simp_rw [hγ_eq]; exact (tendsto_integral_phiSig_scaled hθ hh hzero).comp
    ((tendsto_pow_atTop_atTop_of_one_lt hη).atTop_mul_const betaBar_pos)
end CalibrationAndSequential

end Papers.arxiv_2501_06353
