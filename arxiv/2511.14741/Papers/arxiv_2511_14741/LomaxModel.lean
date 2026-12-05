module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.PseudoPoisson
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Lomax Pseudo-Poisson Model

Formalizes Sections 3.1–3.2 and Figure 2 of `arXiv:2511.14741`: conditional rates, parameter
admissibility, Figure 2 sub-models, joint PMFs, exponential–Lomax limits, hypergeometric
identities, and closed-form moments.

## Main declarations
* `Papers.arxiv_2511_14741.lomaxCondRate`, `lomaxCondRateNN`: conditional rate.
* `Papers.arxiv_2511_14741.IsLomaxParams`, `IsLomaxUnitEta`, `IsLomaxCaseI`–`IsLomaxCaseV`.
* `Papers.arxiv_2511_14741.lomaxMeasure`, `IsLomaxPseudoPoisson`: measure and law predicate.
* `Papers.arxiv_2511_14741.lomaxHypergeom`, `lomaxSeries`: moment series carriers.
* `Papers.arxiv_2511_14741.lomaxMeanSnd`, `lomaxVarSnd`, `lomaxCov`, `lomaxRho`.

## Source correspondence
* Section 3 & Figure 2 (`main.tex:624-664`): `lomaxCondRate`, `IsLomaxParams`,
  `lomaxRatio_mem_Ioc`, `IsLomaxUnitEta`, `IsLomaxCaseI`–`V`.
* Exponential–Lomax limits (`main.tex:666-684`): `tendsto_expCondRate_atTop_of_pos`,
  `tendsto_lomaxCondRate_nhdsGT_of_pos`, `tendsto_expCondRate_nhdsGT_zero`,
  `tendsto_lomaxCondRate_atTop`, and joint PMF limits.
* Sections 3.1–3.2 (`main.tex:685-760`, `774`): `lomaxMeasure_real_singleton`,
  `ascPochhammer_eval_div_succ`, `lomaxHypergeom_eq_lomaxSeries`, and closed-form moments.

## Formalization Notes
* `main.tex:667-684`: `γ → ∞` and `γ' → 0⁺` give `δ + β` only for `x₁ > 0`; at `x₁ = 0` both
  rates equal `δ` (`tendsto_expCondRate_zero_atTop`, `tendsto_lomaxCondRate_zero_nhdsGT`).
* `main.tex:756` (`774`): displayed series start at `i = 1` (not `0`) and omit the exponent `i`
  on `α'`; at `η' = γ' = α' = 1`, the `i ≥ 1` sum equals `exp 1 - 2 ≠ exp 1 - 1`.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Conditional rate, parameter space, and Figure 2 sub-models -/

/-- The Lomax conditional Poisson rate `δ' + β' * (1 - (γ' / (x₁ + γ')) ^ η')`. -/
noncomputable def lomaxCondRate (β' γ' δ' η' : ℝ) (x₁ : ℕ) : ℝ :=
  δ' + β' * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η')
/-- Definitional unfolding of `lomaxCondRate`. -/
theorem lomaxCondRate_def (β' γ' δ' η' : ℝ) :
    lomaxCondRate β' γ' δ' η' = fun x₁ : ℕ ↦ δ' + β' * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η') := by
  rfl
/-- Applying `lomaxCondRate` at `x₁ : ℕ`. -/
@[simp] theorem lomaxCondRate_apply (β' γ' δ' η' : ℝ) (x₁ : ℕ) :
    lomaxCondRate β' γ' δ' η' x₁ = δ' + β' * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η') := by rfl
/-- The `ℝ≥0`-valued Lomax conditional Poisson rate. -/
noncomputable def lomaxCondRateNN (β' γ' δ' η' : ℝ) (x₁ : ℕ) : ℝ≥0 :=
  (lomaxCondRate β' γ' δ' η' x₁).toNNReal
/-- Definitional unfolding of `lomaxCondRateNN`. -/
theorem lomaxCondRateNN_def (β' γ' δ' η' : ℝ) :
    lomaxCondRateNN β' γ' δ' η' = fun x₁ : ℕ ↦ (lomaxCondRate β' γ' δ' η' x₁).toNNReal := by rfl
/-- Applying `lomaxCondRateNN` at `x₁ : ℕ`. -/
@[simp] theorem lomaxCondRateNN_apply (β' γ' δ' η' : ℝ) (x₁ : ℕ) :
    lomaxCondRateNN β' γ' δ' η' x₁ =
      (δ' + β' * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η')).toNNReal := by rfl
/-- Parameter admissibility for the Lomax model (`main.tex:630`, `693`). -/
def IsLomaxParams (α' β' γ' δ' η' : ℝ) : Prop :=
  0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ max (-β') 0 ≤ δ'
/-- Definitional unfolding of `IsLomaxParams`. -/
theorem isLomaxParams_def (α' β' γ' δ' η' : ℝ) : IsLomaxParams α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ max (-β') 0 ≤ δ' := by rfl
/-- Normalized characterization of `IsLomaxParams`. -/
@[simp] theorem isLomaxParams_iff (α' β' γ' δ' η' : ℝ) : IsLomaxParams α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' := by
  rw [isLomaxParams_def, max_le_iff]
private lemma lomaxRatio_pos {γ' : ℝ} (hγ : 0 < γ') (η' : ℝ) (x₁ : ℕ) :
    0 < (γ' / ((x₁ : ℝ) + γ')) ^ η' := Real.rpow_pos_of_pos (div_pos hγ (by positivity)) η'
private lemma lomaxRatio_le_one {γ' η' : ℝ} (hγ : 0 < γ') (hη : 0 ≤ η') (x₁ : ℕ) :
    (γ' / ((x₁ : ℝ) + γ')) ^ η' ≤ 1 :=
  Real.rpow_le_one (by positivity) ((div_le_one (by positivity : (0 : ℝ) < (x₁ : ℝ) + γ')).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) x₁])) hη
private lemma lomaxRatio_lt_one {γ' η' : ℝ} (hγ : 0 < γ') (hη : 0 < η') {x₁ : ℕ} (hx : 0 < x₁) :
    (γ' / ((x₁ : ℝ) + γ')) ^ η' < 1 :=
  Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity : (0 : ℝ) < (x₁ : ℝ) + γ')).mpr
    (lt_add_of_pos_left γ' (by exact_mod_cast hx))) hη
/-- Membership `(γ' / (x₁ + γ')) ^ η' ∈ (0, 1]` for `γ' > 0` and `η' > 0`. -/
theorem lomaxRatio_mem_Ioc {γ' η' : ℝ} (hγ : 0 < γ') (hη : 0 < η') (x₁ : ℕ) :
    (γ' / ((x₁ : ℝ) + γ')) ^ η' ∈ Set.Ioc 0 1 :=
  ⟨lomaxRatio_pos hγ η' x₁, lomaxRatio_le_one hγ hη.le x₁⟩
/-- At `x₁ = 0`, `lomaxCondRate β' γ' δ' η' 0 = δ'` whenever `γ' ≠ 0`. -/
theorem lomaxCondRate_zero (β' : ℝ) {γ' : ℝ} (hγ : γ' ≠ 0) (δ' η' : ℝ) :
    lomaxCondRate β' γ' δ' η' 0 = δ' := by simp [div_self hγ]
private lemma lomaxCondRate_convex (β' γ' δ' η' : ℝ) (x₁ : ℕ) :
    lomaxCondRate β' γ' δ' η' x₁ =
      δ' * (γ' / ((x₁ : ℝ) + γ')) ^ η' + (δ' + β') * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η') := by
  rw [lomaxCondRate_apply]; ring
/-- Nonnegativity of `lomaxCondRate` under `IsLomaxParams`. -/
theorem lomaxCondRate_nonneg {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') (x₁ : ℕ) : 0 ≤ lomaxCondRate β' γ' δ' η' x₁ := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨_, hγ, hη, _, hβδ, hδ⟩
  have hr := lomaxRatio_mem_Ioc hγ hη x₁; rw [lomaxCondRate_convex]
  exact add_nonneg (mul_nonneg hδ hr.1.le) (mul_nonneg (by linarith) (sub_nonneg.mpr hr.2))
/-- Strict positivity of `lomaxCondRate` for `x₁ > 0` under `IsLomaxParams` (`main.tex:630`). -/
theorem lomaxCondRate_pos_of_pos {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') {x₁ : ℕ} (hx : 0 < x₁) :
    0 < lomaxCondRate β' γ' δ' η' x₁ := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨_, hγ, hη, hβ, hβδ, hδ⟩
  have hr := lomaxRatio_mem_Ioc hγ hη x₁
  have h1 : 0 < 1 - (γ' / ((x₁ : ℝ) + γ')) ^ η' := sub_pos.mpr (lomaxRatio_lt_one hγ hη hx)
  rw [lomaxCondRate_convex]
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · linarith [mul_pos (lt_of_le_of_ne (by linarith) (by simpa using hβ.symm)) h1]
  · linarith [mul_pos hδ_pos hr.1, mul_nonneg (by linarith : 0 ≤ δ' + β') h1.le]
/-- At `x₁ = 0`, `lomaxCondRate` is strictly positive iff `0 < δ'`. -/
theorem lomaxCondRate_zero_pos_iff {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < lomaxCondRate β' γ' δ' η' 0 ↔ 0 < δ' := by
  rw [lomaxCondRate_zero β' ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1.ne' δ' η']
/-- Upper bound `lomaxCondRate β' γ' δ' η' x₁ ≤ δ' + max β' 0` under `IsLomaxParams`. -/
theorem lomaxCondRate_le {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') (x₁ : ℕ) :
    lomaxCondRate β' γ' δ' η' x₁ ≤ δ' + max β' 0 := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨_, hγ, hη, _, _, _⟩
  have hr := lomaxRatio_mem_Ioc hγ hη x₁; rw [lomaxCondRate_apply]
  linarith [(mul_le_mul_of_nonneg_right (le_max_left β' 0) (sub_nonneg.mpr hr.2)).trans
    ((mul_le_mul_of_nonneg_left (by linarith [hr.1]) (le_max_right β' 0)).trans (mul_one _).le)]
/-- Coercing `lomaxCondRateNN` to `ℝ` recovers `lomaxCondRate` under `IsLomaxParams`. -/
theorem coe_lomaxCondRateNN {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') (x₁ : ℕ) :
    (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ) = lomaxCondRate β' γ' δ' η' x₁ :=
  Real.coe_toNNReal _ (lomaxCondRate_nonneg hp x₁)
private lemma lomaxRatio_strictAnti {γ' η' : ℝ} (hγ : 0 < γ') (hη : 0 < η') :
    StrictAnti (fun x₁ : ℕ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ η') := fun _ _ hab ↦
  Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left hγ (by positivity) (by gcongr)) hη
/-- `lomaxCondRate` is strictly increasing when `γ' > 0`, `η' > 0`, and `β' > 0`. -/
theorem lomaxCondRate_strictMono {β' γ' δ' η' : ℝ} (hγ : 0 < γ') (hη : 0 < η') (hβ : 0 < β') :
    StrictMono (lomaxCondRate β' γ' δ' η') := fun _ _ hab ↦ by
  simp only [lomaxCondRate_apply]; nlinarith [lomaxRatio_strictAnti hγ hη hab]
/-- `lomaxCondRate` is strictly decreasing when `γ' > 0`, `η' > 0`, and `β' < 0`. -/
theorem lomaxCondRate_strictAnti {β' γ' δ' η' : ℝ} (hγ : 0 < γ') (hη : 0 < η') (hβ : β' < 0) :
    StrictAnti (lomaxCondRate β' γ' δ' η') := fun _ _ hab ↦ by
  simp only [lomaxCondRate_apply]; nlinarith [lomaxRatio_strictAnti hγ hη hab]
/-- Base Lomax(`η' = 1`, `γ'`) model predicate (`main.tex:632`, Figure 2). -/
def IsLomaxUnitEta (α' β' γ' δ' η' : ℝ) : Prop := IsLomaxParams α' β' γ' δ' η' ∧ η' = 1
/-- Definitional unfolding of `IsLomaxUnitEta`. -/
theorem isLomaxUnitEta_def (α' β' γ' δ' η' : ℝ) :
    IsLomaxUnitEta α' β' γ' δ' η' ↔ IsLomaxParams α' β' γ' δ' η' ∧ η' = 1 := by rfl
/-- Normalized characterization of `IsLomaxUnitEta`. -/
@[simp] theorem isLomaxUnitEta_iff (α' β' γ' δ' η' : ℝ) : IsLomaxUnitEta α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' ∧ η' = 1 := by
  rw [isLomaxUnitEta_def, isLomaxParams_iff]; tauto
/-- Figure 2 Case I (`β' ∈ {1, -1}`) inside `Lomax(η' = 1, γ')`. -/
def IsLomaxCaseI (α' β' γ' δ' η' : ℝ) : Prop :=
  IsLomaxUnitEta α' β' γ' δ' η' ∧ (β' = 1 ∨ β' = -1)
/-- Definitional unfolding of `IsLomaxCaseI`. -/
theorem isLomaxCaseI_def (α' β' γ' δ' η' : ℝ) :
    IsLomaxCaseI α' β' γ' δ' η' ↔ IsLomaxUnitEta α' β' γ' δ' η' ∧ (β' = 1 ∨ β' = -1) := by rfl
/-- Normalized characterization of `IsLomaxCaseI`. -/
@[simp] theorem isLomaxCaseI_iff (α' β' γ' δ' η' : ℝ) : IsLomaxCaseI α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' ∧ η' = 1 ∧ (β' = 1 ∨ β' = -1) := by
  rw [isLomaxCaseI_def, isLomaxUnitEta_iff]; tauto
/-- Figure 2 Case II (`γ' = 1`) inside `Lomax(η' = 1, γ')`. -/
def IsLomaxCaseII (α' β' γ' δ' η' : ℝ) : Prop := IsLomaxUnitEta α' β' γ' δ' η' ∧ γ' = 1
/-- Definitional unfolding of `IsLomaxCaseII`. -/
theorem isLomaxCaseII_def (α' β' γ' δ' η' : ℝ) :
    IsLomaxCaseII α' β' γ' δ' η' ↔ IsLomaxUnitEta α' β' γ' δ' η' ∧ γ' = 1 := by rfl
/-- Normalized characterization of `IsLomaxCaseII`. -/
@[simp] theorem isLomaxCaseII_iff (α' β' γ' δ' η' : ℝ) : IsLomaxCaseII α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' ∧ η' = 1 ∧ γ' = 1 := by
  rw [isLomaxCaseII_def, isLomaxUnitEta_iff]; tauto
/-- Figure 2 Case III (`δ' = 0`) inside `Lomax(η' = 1, γ')`. -/
def IsLomaxCaseIII (α' β' γ' δ' η' : ℝ) : Prop := IsLomaxUnitEta α' β' γ' δ' η' ∧ δ' = 0
/-- Definitional unfolding of `IsLomaxCaseIII`. -/
theorem isLomaxCaseIII_def (α' β' γ' δ' η' : ℝ) :
    IsLomaxCaseIII α' β' γ' δ' η' ↔ IsLomaxUnitEta α' β' γ' δ' η' ∧ δ' = 0 := by rfl
/-- Normalized characterization of `IsLomaxCaseIII`. -/
@[simp] theorem isLomaxCaseIII_iff (α' β' γ' δ' η' : ℝ) : IsLomaxCaseIII α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' ∧ η' = 1 ∧ δ' = 0 := by
  rw [isLomaxCaseIII_def, isLomaxUnitEta_iff]; tauto
/-- Figure 2 Case IV (`β' ∈ {1, -1}` and `γ' = 1`) inside `Lomax(η' = 1, γ')`. -/
def IsLomaxCaseIV (α' β' γ' δ' η' : ℝ) : Prop :=
  IsLomaxUnitEta α' β' γ' δ' η' ∧ (β' = 1 ∨ β' = -1) ∧ γ' = 1
/-- Definitional unfolding of `IsLomaxCaseIV`. -/
theorem isLomaxCaseIV_def (α' β' γ' δ' η' : ℝ) :
    IsLomaxCaseIV α' β' γ' δ' η' ↔
      IsLomaxUnitEta α' β' γ' δ' η' ∧ (β' = 1 ∨ β' = -1) ∧ γ' = 1 := by rfl
/-- Normalized characterization of `IsLomaxCaseIV`. -/
@[simp] theorem isLomaxCaseIV_iff (α' β' γ' δ' η' : ℝ) : IsLomaxCaseIV α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' ∧ η' = 1 ∧
      (β' = 1 ∨ β' = -1) ∧ γ' = 1 := by
  rw [isLomaxCaseIV_def, isLomaxUnitEta_iff]; tauto
/-- Figure 2 Case V (`γ' = 1` and `δ' = 0`) inside `Lomax(η' = 1, γ')`. -/
def IsLomaxCaseV (α' β' γ' δ' η' : ℝ) : Prop :=
  IsLomaxUnitEta α' β' γ' δ' η' ∧ γ' = 1 ∧ δ' = 0
/-- Definitional unfolding of `IsLomaxCaseV`. -/
theorem isLomaxCaseV_def (α' β' γ' δ' η' : ℝ) :
    IsLomaxCaseV α' β' γ' δ' η' ↔ IsLomaxUnitEta α' β' γ' δ' η' ∧ γ' = 1 ∧ δ' = 0 := by rfl
/-- Normalized characterization of `IsLomaxCaseV`. -/
@[simp] theorem isLomaxCaseV_iff (α' β' γ' δ' η' : ℝ) : IsLomaxCaseV α' β' γ' δ' η' ↔
    0 < α' ∧ 0 < γ' ∧ 0 < η' ∧ β' ≠ 0 ∧ -β' ≤ δ' ∧ 0 ≤ δ' ∧ η' = 1 ∧ γ' = 1 ∧ δ' = 0 := by
  rw [isLomaxCaseV_def, isLomaxUnitEta_iff]; tauto
/-- `Lomax(η' = 1, γ')` parameters are admissible. -/
theorem IsLomaxUnitEta.isLomaxParams {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxUnitEta α' β' γ' δ' η') : IsLomaxParams α' β' γ' δ' η' := h.1
/-- Figure 2 arrow: `Case I` specializes `Lomax(η' = 1, γ')`. -/
theorem IsLomaxCaseI.isLomaxUnitEta {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseI α' β' γ' δ' η') : IsLomaxUnitEta α' β' γ' δ' η' := h.1
/-- Figure 2 arrow: `Case II` specializes `Lomax(η' = 1, γ')`. -/
theorem IsLomaxCaseII.isLomaxUnitEta {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseII α' β' γ' δ' η') : IsLomaxUnitEta α' β' γ' δ' η' := h.1
/-- Figure 2 arrow: `Case III` specializes `Lomax(η' = 1, γ')`. -/
theorem IsLomaxCaseIII.isLomaxUnitEta {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIII α' β' γ' δ' η') : IsLomaxUnitEta α' β' γ' δ' η' := h.1
/-- Figure 2 arrow: `Case IV` specializes `Case I`. -/
theorem IsLomaxCaseIV.isLomaxCaseI {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIV α' β' γ' δ' η') : IsLomaxCaseI α' β' γ' δ' η' := ⟨h.1, h.2.1⟩
/-- Figure 2 arrow: `Case IV` specializes `Case II`. -/
theorem IsLomaxCaseIV.isLomaxCaseII {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIV α' β' γ' δ' η') : IsLomaxCaseII α' β' γ' δ' η' := ⟨h.1, h.2.2⟩
/-- Figure 2 arrow: `Case V` specializes `Case II`. -/
theorem IsLomaxCaseV.isLomaxCaseII {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseV α' β' γ' δ' η') : IsLomaxCaseII α' β' γ' δ' η' := ⟨h.1, h.2.1⟩
/-- Figure 2 arrow: `Case V` specializes `Case III`. -/
theorem IsLomaxCaseV.isLomaxCaseIII {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseV α' β' γ' δ' η') : IsLomaxCaseIII α' β' γ' δ' η' := ⟨h.1, h.2.2⟩
/-- `Case IV` is the intersection of `Case I` and `Case II` (`main.tex:632`, Figure 2). -/
theorem isLomaxCaseIV_iff_caseI_and_caseII (α' β' γ' δ' η' : ℝ) : IsLomaxCaseIV α' β' γ' δ' η' ↔
    IsLomaxCaseI α' β' γ' δ' η' ∧ IsLomaxCaseII α' β' γ' δ' η' := by
  rw [isLomaxCaseIV_def, isLomaxCaseI_def, isLomaxCaseII_def]; tauto
/-- `Case V` is the intersection of `Case II` and `Case III` (`main.tex:632`, Figure 2). -/
theorem isLomaxCaseV_iff_caseII_and_caseIII (α' β' γ' δ' η' : ℝ) : IsLomaxCaseV α' β' γ' δ' η' ↔
    IsLomaxCaseII α' β' γ' δ' η' ∧ IsLomaxCaseIII α' β' γ' δ' η' := by
  rw [isLomaxCaseV_def, isLomaxCaseII_def, isLomaxCaseIII_def]; tauto
/-- Setting `δ' = 0` (`Case III`) forces `β' > 0` (`main.tex:632`). -/
theorem IsLomaxCaseIII.beta_pos {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIII α' β' γ' δ' η') : 0 < β' := by
  rcases (isLomaxCaseIII_iff _ _ _ _ _).mp h with ⟨_, _, _, hβ, hβδ, _, _, hδ⟩
  exact lt_of_le_of_ne (by linarith) hβ.symm

/-! ### 2. Measure, law predicate, and probability mass functions (`eq:P(X1, X2) lomax`) -/

/-- Canonical joint measure of the bivariate Lomax pseudo-Poisson model on `ℕ × ℕ`. -/
noncomputable def lomaxMeasure (α' β' γ' δ' η' : ℝ) : Measure (ℕ × ℕ) :=
  pseudoPoissonMeasure α'.toNNReal (lomaxCondRateNN β' γ' δ' η')
/-- Definitional unfolding of `lomaxMeasure`. -/
theorem lomaxMeasure_def (α' β' γ' δ' η' : ℝ) : lomaxMeasure α' β' γ' δ' η' =
    pseudoPoissonMeasure α'.toNNReal (lomaxCondRateNN β' γ' δ' η') := by rfl
instance instIsProbabilityMeasureLomaxMeasure (α' β' γ' δ' η' : ℝ) :
    IsProbabilityMeasure (lomaxMeasure α' β' γ' δ' η') := by rw [lomaxMeasure_def]; infer_instance
/-- Law predicate stating `(X₁, X₂)` on `(Ω, P)` follows the Lomax pseudo-Poisson law. -/
def IsLomaxPseudoPoisson {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (α' β' γ' δ' η' : ℝ) : Prop :=
  IsBivariatePseudoPoisson P X₁ X₂ α'.toNNReal (lomaxCondRateNN β' γ' δ' η')
/-- Definitional unfolding of `IsLomaxPseudoPoisson`. -/
theorem isLomaxPseudoPoisson_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (α' β' γ' δ' η' : ℝ) : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η' ↔
    IsBivariatePseudoPoisson P X₁ X₂ α'.toNNReal (lomaxCondRateNN β' γ' δ' η') := by rfl
/-- Characterization of `IsLomaxPseudoPoisson` via `HasLaw`. -/
@[simp] theorem isLomaxPseudoPoisson_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (α' β' γ' δ' η' : ℝ) : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η' ↔
    HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (lomaxMeasure α' β' γ' δ' η') P := by
  rw [isLomaxPseudoPoisson_def, isBivariatePseudoPoisson_iff, lomaxMeasure_def]
/-- Coordinate projections on `ℕ × ℕ` satisfy `IsLomaxPseudoPoisson` under `lomaxMeasure`. -/
theorem isLomaxPseudoPoisson_prod (α' β' γ' δ' η' : ℝ) :
    IsLomaxPseudoPoisson (lomaxMeasure α' β' γ' δ' η') Prod.fst Prod.snd α' β' γ' δ' η' := by
  rw [isLomaxPseudoPoisson_def, lomaxMeasure_def]; exact isBivariatePseudoPoisson_prod _ _
/-- First marginal of `lomaxMeasure` is `poissonMeasure α'.toNNReal`. -/
@[simp] theorem fst_lomaxMeasure (α' β' γ' δ' η' : ℝ) :
    (lomaxMeasure α' β' γ' δ' η').fst = poissonMeasure α'.toNNReal := by
  rw [lomaxMeasure_def, fst_pseudoPoissonMeasure]
/-- Joint PMF `P(X₁ = x₁, X₂ = x₂)` (`eq:P(X1, X2) lomax`, `main.tex:691`). -/
theorem lomaxMeasure_real_singleton {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') (x₁ x₂ : ℕ) :
    (lomaxMeasure α' β' γ' δ' η').real {(x₁, x₂)} =
      (Real.exp (-α') * α' ^ x₁ / (x₁ ! : ℝ)) *
        (Real.exp (-(δ' + β' * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η'))) *
          (δ' + β' * (1 - (γ' / ((x₁ : ℝ) + γ')) ^ η')) ^ x₂ / (x₂ ! : ℝ)) := by
  rw [lomaxMeasure_def, pseudoPoissonMeasure_real_singleton,
    Real.coe_toNNReal _ ((isLomaxParams_iff _ _ _ _ _).mp hp).1.le,
    coe_lomaxCondRateNN hp, lomaxCondRate_apply]
/-- Case III degeneracy at `x₁ = 0` (`main.tex:632`): `P(X₁ = 0, X₂ = x₂) = 0` for `x₂ > 0`. -/
theorem lomaxMeasure_real_singleton_caseIII_zero_pos {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIII α' β' γ' δ' η') {x₂ : ℕ} (hx₂ : 0 < x₂) :
    (lomaxMeasure α' β' γ' δ' η').real {(0, x₂)} = 0 := by
  have hrate : lomaxCondRateNN β' γ' δ' η' 0 = 0 := by
    rw [lomaxCondRateNN_apply]; simp [div_self ((isLomaxCaseIII_iff _ _ _ _ _).mp h).2.1.ne', h.2]
  rw [lomaxMeasure_def]
  exact pseudoPoissonMeasure_real_singleton_eq_zero_of_rate_zero _ _ hrate hx₂
/-- Case III mass at `(0, 0)` equals `exp (-α')`. -/
theorem lomaxMeasure_real_singleton_caseIII_zero_zero {α' β' γ' δ' η' : ℝ}
    (h : IsLomaxCaseIII α' β' γ' δ' η') :
    (lomaxMeasure α' β' γ' δ' η').real {(0, 0)} = Real.exp (-α') := by
  have hp := h.isLomaxUnitEta.isLomaxParams
  rw [lomaxMeasure_real_singleton hp, h.2]
  simp [div_self ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1.ne']
/-- Lifted Case III degeneracy under `IsLomaxPseudoPoisson` (`x₂ > 0`). -/
theorem IsLomaxPseudoPoisson.measureReal_preimage_caseIII_zero_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {α' β' γ' δ' η' : ℝ}
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (h : IsLomaxCaseIII α' β' γ' δ' η')
    {x₂ : ℕ} (hx₂ : 0 < x₂) : P.real ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' {(0, x₂)}) = 0 := by
  rw [isLomaxPseudoPoisson_iff] at hlaw
  rw [measureReal_def, show P ((fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' {(0, x₂)}) =
      (lomaxMeasure α' β' γ' δ' η') {(0, x₂)} by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_singleton _)], ← measureReal_def]
  exact lomaxMeasure_real_singleton_caseIII_zero_pos h hx₂

/-! ### 3. Exponential–Lomax limiting equivalences and `x₁ = 0` erratum (`main.tex:666-684`) -/

private lemma tendsto_aff_sub {ι : Type*} {F : Filter ι} {r : ι → ℝ} {L : ℝ} (δ β : ℝ)
    (hr : Tendsto r F (𝓝 L)) : Tendsto (fun t ↦ δ + β * (1 - r t)) F (𝓝 (δ + β * (1 - L))) :=
  tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hr))
private lemma tendsto_pseudoPoissonMeasure_real_singleton {ι : Type*} {F : Filter ι}
    (α : ℝ) (r : ι → ℕ → ℝ) (x₁ x₂ : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hr : Tendsto (fun t ↦ r t x₁) F (𝓝 L)) :
    Tendsto (fun t ↦ (pseudoPoissonMeasure α.toNNReal (fun x ↦ (r t x).toNNReal)).real {(x₁, x₂)})
      F (𝓝 ((poissonMeasure α.toNNReal).real {x₁} * (poissonMeasure L.toNNReal).real {x₂})) := by
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-y) * y ^ x₂ / (x₂ ! : ℝ)) :=
    ((Real.continuous_exp.comp continuous_neg).mul (continuous_pow x₂)).div_const _
  have hmax : Tendsto (fun t ↦ ((r t x₁).toNNReal : ℝ)) F (𝓝 (L.toNNReal : ℝ)) := by
    simp_rw [Real.coe_toNNReal']
    simpa [Real.coe_toNNReal _ hL, max_eq_left hL] using
      hr.max (tendsto_const_nhds (x := (0 : ℝ)))
  simp_rw [pseudoPoissonMeasure_real_singleton, poissonMeasure_real_singleton]
  exact tendsto_const_nhds.mul ((hcont.tendsto _).comp hmax)
private lemma tendsto_pseudoPoisson_prod_singleton {ι : Type*} {F : Filter ι}
    (α : ℝ) (r : ι → ℕ → ℝ) (x₁ x₂ : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hr : Tendsto (fun t ↦ r t x₁) F (𝓝 L)) :
    Tendsto (fun t ↦ (pseudoPoissonMeasure α.toNNReal (fun x ↦ (r t x).toNNReal)).real {(x₁, x₂)})
      F (𝓝 (((poissonMeasure α.toNNReal).prod (poissonMeasure L.toNNReal)).real {(x₁, x₂)})) := by
  rw [show ((poissonMeasure α.toNNReal).prod (poissonMeasure L.toNNReal)).real {(x₁, x₂)} =
      (poissonMeasure α.toNNReal).real {x₁} * (poissonMeasure L.toNNReal).real {x₂} by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]]
  exact tendsto_pseudoPoissonMeasure_real_singleton α r x₁ x₂ hL hr
private lemma not_tendsto_zero_zero_of_eq {ι : Type*} {F : Filter ι} [NeBot F] {f : ι → ℝ}
    (α : ℝ) {β δ : ℝ} (hδ : 0 ≤ δ) (hδβ : 0 ≤ δ + β) (hβ : β ≠ 0)
    (h0 : Tendsto f F (𝓝 ((poissonMeasure α.toNNReal).real {0} *
      (poissonMeasure δ.toNNReal).real {0})))
    (hlim : Tendsto f F (𝓝 ((poissonMeasure α.toNNReal).real {0} *
      (poissonMeasure (δ + β).toNNReal).real {0}))) : False := by
  have heq := tendsto_nhds_unique h0 hlim
  simp only [poissonMeasure_real_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, Real.coe_toNNReal _ hδ, Real.coe_toNNReal _ hδβ] at heq
  exact hβ (by linarith [Real.exp_injective (mul_left_cancel₀ (Real.exp_pos _).ne' heq)])

/-- Erratum (`main.tex:668` at `x₁ = 0`): exponential rate at `x₁ = 0` converges to `δ`. -/
theorem tendsto_expCondRate_zero_atTop (β δ : ℝ) :
    Tendsto (fun γ : ℝ ↦ δ + β * (1 - Real.exp (-γ * (0 : ℕ)))) atTop (𝓝 δ) := by simp
/-- Erratum (`main.tex:668` at `x₁ = 0`): for `β ≠ 0`, exponential rate does not tend to `δ+β`. -/
theorem not_tendsto_expCondRate_zero_atTop_add {β : ℝ} (δ : ℝ) (hβ : β ≠ 0) :
    ¬ Tendsto (fun γ : ℝ ↦ δ + β * (1 - Real.exp (-γ * (0 : ℕ)))) atTop (𝓝 (δ + β)) := fun h ↦
  hβ (by linarith [tendsto_nhds_unique (tendsto_expCondRate_zero_atTop β δ) h])
/-- Erratum (`main.tex:669` at `x₁ = 0`): Lomax rate at `x₁ = 0` tends to `δ'` as `γ' → 0⁺`. -/
theorem tendsto_lomaxCondRate_zero_nhdsGT (β' δ' η' : ℝ) :
    Tendsto (fun γ' : ℝ ↦ δ' + β' * (1 - (γ' / ((0 : ℕ) + γ')) ^ η')) (𝓝[>] 0) (𝓝 δ') :=
  (tendsto_congr' (by
    filter_upwards [self_mem_nhdsWithin] with γ' hγ'; simp [div_self (ne_of_gt hγ')])).mpr
    tendsto_const_nhds
/-- Erratum (`main.tex:669` at `x₁ = 0`): for `β' ≠ 0`, Lomax rate does not tend to `δ'+β'`. -/
theorem not_tendsto_lomaxCondRate_zero_nhdsGT_add {β' : ℝ} (δ' η' : ℝ) (hβ : β' ≠ 0) :
    ¬ Tendsto (fun γ' : ℝ ↦ δ' + β' * (1 - (γ' / ((0 : ℕ) + γ')) ^ η')) (𝓝[>] 0) (𝓝 (δ' + β')) :=
  fun h ↦ hβ (by linarith [tendsto_nhds_unique (tendsto_lomaxCondRate_zero_nhdsGT β' δ' η') h])
/-- Erratum (`main.tex:678` at `(0, x₂)`): as `γ → ∞`, exp PMF tends to `Po(α){0} * Po(δ)`. -/
theorem tendsto_expPseudoPoisson_real_singleton_zero_atTop (α β δ : ℝ) (hδ : 0 ≤ δ) (x₂ : ℕ) :
    Tendsto (fun γ : ℝ ↦ (pseudoPoissonMeasure α.toNNReal
        (fun x ↦ (δ + β * (1 - Real.exp (-γ * (x : ℝ)))).toNNReal)).real {(0, x₂)})
      atTop (𝓝 ((poissonMeasure α.toNNReal).real {0} * (poissonMeasure δ.toNNReal).real {x₂})) :=
  tendsto_pseudoPoissonMeasure_real_singleton α _ 0 x₂ hδ (tendsto_expCondRate_zero_atTop β δ)
/-- Erratum (`main.tex:678` at `(0, 0)`): exp PMF does not tend to `Po(α){0} * Po(δ+β){0}`. -/
theorem not_tendsto_expPseudoPoisson_real_singleton_zero_zero_atTop
    (α : ℝ) {β δ : ℝ} (hδ : 0 ≤ δ) (hδβ : 0 ≤ δ + β) (hβ : β ≠ 0) :
    ¬ Tendsto (fun γ : ℝ ↦ (pseudoPoissonMeasure α.toNNReal
        (fun x ↦ (δ + β * (1 - Real.exp (-γ * (x : ℝ)))).toNNReal)).real {(0, 0)}) atTop
      (𝓝 ((poissonMeasure α.toNNReal).real {0} * (poissonMeasure (δ + β).toNNReal).real {0})) :=
  fun h ↦ not_tendsto_zero_zero_of_eq α hδ hδβ hβ
    (tendsto_expPseudoPoisson_real_singleton_zero_atTop α β δ hδ 0) h
/-- Erratum (`main.tex:678` at `(0, x₂)`): as `γ' → 0⁺`, Lomax PMF tends to `Po(α'){0}Po(δ')`. -/
theorem tendsto_lomaxMeasure_real_singleton_zero_nhdsGT
    (α' β' δ' η' : ℝ) (hδ : 0 ≤ δ') (x₂ : ℕ) :
    Tendsto (fun γ' : ℝ ↦ (lomaxMeasure α' β' γ' δ' η').real {(0, x₂)}) (𝓝[>] 0)
      (𝓝 ((poissonMeasure α'.toNNReal).real {0} * (poissonMeasure δ'.toNNReal).real {x₂})) := by
  simp_rw [lomaxMeasure_def, lomaxCondRateNN_def]
  exact tendsto_pseudoPoissonMeasure_real_singleton α'
    (fun γ' x ↦ lomaxCondRate β' γ' δ' η' x) 0 x₂ hδ (tendsto_lomaxCondRate_zero_nhdsGT β' δ' η')
/-- Erratum (`main.tex:678` at `(0, 0)`): Lomax PMF does not tend to `Po(α'){0}Po(δ'+β'){0}`. -/
theorem not_tendsto_lomaxMeasure_real_singleton_zero_zero_nhdsGT
    (α' : ℝ) {β' δ' : ℝ} (η' : ℝ) (hδ : 0 ≤ δ') (hδβ : 0 ≤ δ' + β') (hβ : β' ≠ 0) :
    ¬ Tendsto (fun γ' : ℝ ↦ (lomaxMeasure α' β' γ' δ' η').real {(0, 0)}) (𝓝[>] 0)
      (𝓝 ((poissonMeasure α'.toNNReal).real {0} *
        (poissonMeasure (δ' + β').toNNReal).real {0})) :=
  fun h ↦ not_tendsto_zero_zero_of_eq α' hδ hδβ hβ
    (tendsto_lomaxMeasure_real_singleton_zero_nhdsGT α' β' δ' η' hδ 0) h
/-- Sharp limit (`main.tex:668`): for `x₁ > 0`, exponential rate tends to `δ + β` as `γ → ∞`. -/
theorem tendsto_expCondRate_atTop_of_pos (β δ : ℝ) {x₁ : ℕ} (hx : 0 < x₁) :
    Tendsto (fun γ : ℝ ↦ δ + β * (1 - Real.exp (-γ * (x₁ : ℝ)))) atTop (𝓝 (δ + β)) := by
  simpa using tendsto_aff_sub δ β
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const (by exact_mod_cast hx)))
/-- Sharp limit (`main.tex:669`): for `x₁ > 0`, `η' > 0`, Lomax rate tends to `δ' + β'`. -/
theorem tendsto_lomaxCondRate_nhdsGT_of_pos (β' δ' : ℝ) {η' : ℝ} (hη : 0 < η')
    {x₁ : ℕ} (hx : 0 < x₁) :
    Tendsto (fun γ' : ℝ ↦ lomaxCondRate β' γ' δ' η' x₁) (𝓝[>] 0) (𝓝 (δ' + β')) := by
  have hdiv_at : ContinuousAt (fun γ' : ℝ ↦ γ' / ((x₁ : ℝ) + γ')) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by positivity)
  have hdiv : Tendsto (fun γ' : ℝ ↦ γ' / ((x₁ : ℝ) + γ')) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hdiv_at.tendsto)
  have hrpow : Tendsto (fun γ' : ℝ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ η') (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hη.ne'] using
      (Real.continuousAt_rpow_const 0 η' (Or.inr hη.le)).tendsto.comp hdiv
  simp_rw [lomaxCondRate_apply]; simpa using tendsto_aff_sub δ' β' hrpow
/-- Sharp limit (`main.tex:678` for `x₁ > 0`): exponential PMF tends to `Po(α) ⊗ Po(δ + β)`. -/
theorem tendsto_expPseudoPoisson_real_singleton_atTop_of_pos
    (α β δ : ℝ) (hδβ : 0 ≤ δ + β) {x₁ : ℕ} (hx : 0 < x₁) (x₂ : ℕ) :
    Tendsto (fun γ : ℝ ↦ (pseudoPoissonMeasure α.toNNReal
        (fun x ↦ (δ + β * (1 - Real.exp (-γ * (x : ℝ)))).toNNReal)).real {(x₁, x₂)}) atTop
      (𝓝 (((poissonMeasure α.toNNReal).prod
        (poissonMeasure (δ + β).toNNReal)).real {(x₁, x₂)})) :=
  tendsto_pseudoPoisson_prod_singleton α _ x₁ x₂ hδβ (tendsto_expCondRate_atTop_of_pos β δ hx)
/-- Sharp limit (`main.tex:678` for `x₁ > 0`): Lomax PMF tends to `Po(α') ⊗ Po(δ' + β')`. -/
theorem tendsto_lomaxMeasure_real_singleton_nhdsGT_of_pos
    (α' β' δ' : ℝ) {η' : ℝ} (hη : 0 < η') (hδβ : 0 ≤ δ' + β') {x₁ : ℕ} (hx : 0 < x₁) (x₂ : ℕ) :
    Tendsto (fun γ' : ℝ ↦ (lomaxMeasure α' β' γ' δ' η').real {(x₁, x₂)}) (𝓝[>] 0)
      (𝓝 (((poissonMeasure α'.toNNReal).prod (poissonMeasure (δ' + β').toNNReal)).real
        {(x₁, x₂)})) := by
  simp_rw [lomaxMeasure_def, lomaxCondRateNN_def]
  exact tendsto_pseudoPoisson_prod_singleton α' (fun γ' x ↦ lomaxCondRate β' γ' δ' η' x)
    x₁ x₂ hδβ (tendsto_lomaxCondRate_nhdsGT_of_pos β' δ' hη hx)
/-- Limit as `γ → 0⁺` (`main.tex:673`): for all `x₁ : ℕ`, exponential rate converges to `δ`. -/
theorem tendsto_expCondRate_nhdsGT_zero (β δ : ℝ) (x₁ : ℕ) :
    Tendsto (fun γ : ℝ ↦ δ + β * (1 - Real.exp (-γ * (x₁ : ℝ)))) (𝓝[>] 0) (𝓝 δ) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hid : Tendsto (fun γ : ℝ ↦ γ) (𝓝 0) (𝓝 0) := tendsto_id
  have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (-γ * (x₁ : ℝ))) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (by simpa using hid.neg.mul (tendsto_const_nhds (x := (x₁ : ℝ))))
  simpa using tendsto_aff_sub δ β hexp
/-- Limit as `γ' → ∞` (`main.tex:674`): for all `x₁ : ℕ`, Lomax rate converges to `δ'`. -/
theorem tendsto_lomaxCondRate_atTop (β' δ' η' : ℝ) (x₁ : ℕ) :
    Tendsto (fun γ' : ℝ ↦ lomaxCondRate β' γ' δ' η' x₁) atTop (𝓝 δ') := by
  have hden : Tendsto (fun γ' : ℝ ↦ (1 : ℝ) + (x₁ : ℝ) / γ') atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (x₁ : ℝ))).div_atTop tendsto_id)
  have hratio_eq : ∀ᶠ γ' in atTop, γ' / ((x₁ : ℝ) + γ') = (1 + (x₁ : ℝ) / γ')⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ' hγ'
    have h1 : (x₁ : ℝ) + γ' ≠ 0 := by positivity
    field_simp [hγ'.ne', h1]; ring
  have hratio : Tendsto (fun γ' : ℝ ↦ γ' / ((x₁ : ℝ) + γ')) atTop (𝓝 1) :=
    (tendsto_congr' hratio_eq).mpr (by simpa using hden.inv₀ one_ne_zero)
  have hrpow : Tendsto (fun γ' : ℝ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ η') atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 η' (Or.inl one_ne_zero)).tendsto.comp hratio
  simp_rw [lomaxCondRate_apply]; simpa using tendsto_aff_sub δ' β' hrpow
/-- Joint PMF limit as `γ → 0⁺` (`main.tex:682`): converges to `(Po(α) ⊗ Po(δ)){(x₁, x₂)}`. -/
theorem tendsto_expPseudoPoisson_real_singleton_nhdsGT_zero
    (α β δ : ℝ) (hδ : 0 ≤ δ) (x₁ x₂ : ℕ) :
    Tendsto (fun γ : ℝ ↦ (pseudoPoissonMeasure α.toNNReal
        (fun x ↦ (δ + β * (1 - Real.exp (-γ * (x : ℝ)))).toNNReal)).real {(x₁, x₂)}) (𝓝[>] 0)
      (𝓝 (((poissonMeasure α.toNNReal).prod (poissonMeasure δ.toNNReal)).real {(x₁, x₂)})) :=
  tendsto_pseudoPoisson_prod_singleton α _ x₁ x₂ hδ (tendsto_expCondRate_nhdsGT_zero β δ x₁)
/-- Joint PMF limit as `γ' → ∞` (`main.tex:682`): converges to `(Po(α') ⊗ Po(δ')){(x₁, x₂)}`. -/
theorem tendsto_lomaxMeasure_real_singleton_atTop
    (α' β' δ' η' : ℝ) (hδ : 0 ≤ δ') (x₁ x₂ : ℕ) :
    Tendsto (fun γ' : ℝ ↦ (lomaxMeasure α' β' γ' δ' η').real {(x₁, x₂)}) atTop
      (𝓝 (((poissonMeasure α'.toNNReal).prod (poissonMeasure δ'.toNNReal)).real {(x₁, x₂)})) := by
  simp_rw [lomaxMeasure_def, lomaxCondRateNN_def]
  exact tendsto_pseudoPoisson_prod_singleton α' (fun γ' x ↦ lomaxCondRate β' γ' δ' η' x)
    x₁ x₂ hδ (tendsto_lomaxCondRate_atTop β' δ' η' x₁)

/-! ### 4. Generalized hypergeometric carriers and Pochhammer identities (`main.tex:694-760`) -/

/-- Generalized hypergeometric carrier `{}_{ψ}F_{ψ}(γ, …, γ; γ + 1, …, γ + 1; α)`. -/
noncomputable def lomaxHypergeom (ψ : ℕ) (γ α : ℝ) : ℝ :=
  Hypergeometric.generalized (fun _ : Fin ψ ↦ γ) (fun _ : Fin ψ ↦ γ + 1) α
/-- Definitional unfolding of `lomaxHypergeom`. -/
theorem lomaxHypergeom_def (ψ : ℕ) (γ α : ℝ) : lomaxHypergeom ψ γ α =
    Hypergeometric.generalized (fun _ : Fin ψ ↦ γ) (fun _ : Fin ψ ↦ γ + 1) α := by rfl
/-- Infinite-series carrier `∑' i, (γ / (i + γ)) ^ η * (α ^ i / i!)` for real `η > 0`. -/
noncomputable def lomaxSeries (η γ α : ℝ) : ℝ :=
  ∑' i : ℕ, (γ / ((i : ℝ) + γ)) ^ η * (α ^ i / (i ! : ℝ))
/-- Definitional unfolding of `lomaxSeries`. -/
theorem lomaxSeries_def (η γ α : ℝ) :
    lomaxSeries η γ α = ∑' i : ℕ, (γ / ((i : ℝ) + γ)) ^ η * (α ^ i / (i ! : ℝ)) := by rfl
private lemma ascPochhammer_eval_pos (i : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 < (ascPochhammer ℝ i).eval γ := by
  induction i with
  | zero => simp
  | succ i ih => rw [ascPochhammer_succ_eval]; positivity
private lemma ascPochhammer_eval_succ_mul (i : ℕ) (γ : ℝ) :
    (ascPochhammer ℝ i).eval (γ + 1) * γ = (ascPochhammer ℝ i).eval γ * (γ + (i : ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast
    calc (ascPochhammer ℝ i).eval (γ + 1) * (γ + 1 + (i : ℝ)) * γ
        = (ascPochhammer ℝ i).eval (γ + 1) * γ * (γ + 1 + (i : ℝ)) := by ring
      _ = (ascPochhammer ℝ i).eval γ * (γ + (i : ℝ)) * (γ + ((i : ℝ) + 1)) := by rw [ih]; ring
/-- Pochhammer ratio identity (`main.tex:714-717`): `(γ)_i / (γ + 1)_i = γ / (γ + i)`. -/
theorem ascPochhammer_eval_div_succ (i : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (ascPochhammer ℝ i).eval γ / (ascPochhammer ℝ i).eval (γ + 1) = γ / (γ + (i : ℝ)) := by
  rw [div_eq_div_iff (ascPochhammer_eval_pos i (by positivity)).ne'
    (by positivity : (0 : ℝ) < γ + i).ne', mul_comm γ, ascPochhammer_eval_succ_mul]
/-- Equivalence `lomaxHypergeom ψ γ α = lomaxSeries (ψ : ℝ) γ α` for `γ > 0`. -/
theorem lomaxHypergeom_eq_lomaxSeries (ψ : ℕ) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    lomaxHypergeom ψ γ α = lomaxSeries (ψ : ℝ) γ α := by
  rw [lomaxHypergeom_def, Hypergeometric.generalized_def, lomaxSeries_def]
  refine tsum_congr fun i ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_natCast]
  rw [add_comm (i : ℝ) γ, ← ascPochhammer_eval_div_succ i hγ, div_pow]; ring
/-- Summability of the defining series of `lomaxSeries η γ α` for `η ≥ 0`, `γ > 0`. -/
theorem summable_lomaxSeries {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (α : ℝ) :
    Summable (fun i : ℕ ↦ (γ / ((i : ℝ) + γ)) ^ η * (α ^ i / (i ! : ℝ))) := by
  refine (Real.summable_pow_div_factorial α).norm.of_norm_bounded fun i ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (lomaxRatio_pos hγ η i).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (lomaxRatio_le_one hγ hη i)
/-- Lower bound `1 ≤ lomaxSeries η γ α` for `η ≥ 0`, `γ > 0`, `α ≥ 0`. -/
theorem one_le_lomaxSeries {η γ α : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (hα : 0 ≤ α) :
    1 ≤ lomaxSeries η γ α := by
  rw [lomaxSeries_def, ← show (γ / ((0 : ℕ) + γ)) ^ η * (α ^ 0 / ((0 : ℕ)! : ℝ)) = 1 by
    simp [div_self hγ.ne']]
  exact (summable_lomaxSeries hη hγ α).le_tsum 0
    fun i _ ↦ mul_nonneg (lomaxRatio_pos hγ η i).le (by positivity)
/-- Positivity of `lomaxSeries η γ α` for `η ≥ 0`, `γ > 0`, `α ≥ 0`. -/
theorem lomaxSeries_pos {η γ α : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < lomaxSeries η γ α := lt_of_lt_of_le zero_lt_one (one_le_lomaxSeries hη hγ hα)
/-- Positivity of `lomaxHypergeom ψ γ α` for `γ > 0`, `α ≥ 0`. -/
theorem lomaxHypergeom_pos (ψ : ℕ) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < lomaxHypergeom ψ γ α := by
  rw [lomaxHypergeom_eq_lomaxSeries ψ hγ α]; exact lomaxSeries_pos (Nat.cast_nonneg _) hγ hα
/-- Strict bound `lomaxSeries η γ α < Real.exp α` for `α > 0`, `γ > 0`, `η > 0`. -/
theorem lomaxSeries_lt_exp {η γ α : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hη : 0 < η) :
    lomaxSeries η γ α < Real.exp α := by
  rw [lomaxSeries_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only
  refine (summable_lomaxSeries hη.le hγ α).tsum_lt_tsum (i := 1)
    (fun i ↦ mul_le_of_le_one_left (by positivity) (lomaxRatio_le_one hγ hη.le i)) ?_
    (Real.summable_pow_div_factorial α)
  simpa using mul_lt_of_lt_one_left (by positivity : 0 < α ^ 1 / ((1 : ℕ)! : ℝ))
    (lomaxRatio_lt_one hγ hη Nat.zero_lt_one)
private lemma lomaxRatio_shift_mul (η : ℝ) {γ : ℝ} (hγ : 0 < γ) (i : ℕ) :
    (γ / (γ + 1)) ^ η * ((γ + 1) / ((i : ℝ) + (γ + 1))) ^ η =
      (γ / (γ + 1 + (i : ℝ))) ^ η := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hγ1 : γ + 1 ≠ 0 := by positivity
  rw [show (γ / (γ + 1)) * ((γ + 1) / ((i : ℝ) + (γ + 1))) = γ / (γ + 1 + (i : ℝ)) by
    field_simp [hγ1]; ring]
/-- Shifted hypergeometric series identity (`main.tex:742-745`). -/
theorem lomaxSeries_shift_eq_tsum {η γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    (γ / (γ + 1)) ^ η * lomaxSeries η (γ + 1) α =
      ∑' i : ℕ, (γ / (γ + 1 + (i : ℝ))) ^ η * (α ^ i / (i ! : ℝ)) := by
  rw [lomaxSeries_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [← mul_assoc, lomaxRatio_shift_mul η hγ i]
/-- Positivity of `lomaxSeries η γ α - (γ / (γ + 1)) ^ η * lomaxSeries η (γ + 1) α`
(`main.tex:756`). -/
theorem lomaxSeries_diff_shift_pos {η γ α : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < lomaxSeries η γ α - (γ / (γ + 1)) ^ η * lomaxSeries η (γ + 1) α := by
  have hs1 := summable_lomaxSeries hη.le hγ α
  have hs2 : Summable (fun i : ℕ ↦ (γ / (γ + 1 + (i : ℝ))) ^ η * (α ^ i / (i ! : ℝ))) :=
    ((summable_lomaxSeries hη.le (by positivity : 0 < γ + 1) α).mul_left _).congr
      fun i ↦ by rw [← mul_assoc, lomaxRatio_shift_mul η hγ i]
  rw [lomaxSeries_shift_eq_tsum hγ α, lomaxSeries_def, ← hs1.tsum_sub hs2]
  refine (hs1.sub hs2).tsum_pos (fun i ↦ ?_) 0 ?_
  · have hdiv : γ / (γ + 1 + (i : ℝ)) < γ / ((i : ℝ) + γ) :=
      div_lt_div_of_pos_left hγ (by positivity) (by linarith)
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (Real.rpow_lt_rpow (by positivity) hdiv hη).le)
      (by positivity)
  · simpa [div_self hγ.ne'] using sub_pos.mpr
      (Real.rpow_lt_rpow (by positivity) ((div_lt_one (by positivity)).mpr (lt_add_one γ)) hη)
/-- Hypergeometric counterpart of `lomaxSeries_diff_shift_pos` for `ψ > 0` (`main.tex:756`). -/
theorem lomaxHypergeom_diff_shift_pos {ψ : ℕ} (hψ : 0 < ψ) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) :
    0 < lomaxHypergeom ψ γ α - (γ / (γ + 1)) ^ ψ * lomaxHypergeom ψ (γ + 1) α := by
  rw [lomaxHypergeom_eq_lomaxSeries ψ hγ α,
    lomaxHypergeom_eq_lomaxSeries ψ (by positivity : 0 < γ + 1) α, ← Real.rpow_natCast]
  exact lomaxSeries_diff_shift_pos (by exact_mod_cast hψ) hγ hα
/-- Splitting off the `i = 0` term `1` in `lomaxSeries` (sharp repair of `main.tex:756`). -/
theorem lomaxSeries_eq_one_add_tsum {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ) (α : ℝ) :
    lomaxSeries η γ α =
      1 + ∑' i : ℕ, (γ / (γ + (i + 1 : ℕ))) ^ η * (α ^ (i + 1) / ((i + 1).factorial : ℝ)) := by
  rw [lomaxSeries_def, (summable_lomaxSeries hη hγ α).tsum_eq_zero_add,
    show (γ / ((0 : ℕ) + γ)) ^ η * (α ^ 0 / ((0 : ℕ)! : ℝ)) = 1 by simp [div_self hγ.ne']]
  congr 1; exact tsum_congr fun i ↦ by simp only [add_comm ((i + 1 : ℕ) : ℝ) γ]
private lemma hasSum_inv_factorial_exp_one :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (k ! : ℝ)) (Real.exp 1) := by
  have hsum := (Real.summable_pow_div_factorial 1).hasSum
  simp only [one_pow] at hsum
  rwa [show (∑' n : ℕ, (1 : ℝ) / (n ! : ℝ)) = Real.exp 1 by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]; simp only [one_pow]] at hsum
/-- Exact value `lomaxHypergeom 1 1 1 = exp 1 - 1`. -/
theorem lomaxHypergeom_one_one_one_eq : lomaxHypergeom 1 1 1 = Real.exp 1 - 1 := by
  rw [lomaxHypergeom_eq_lomaxSeries 1 one_pos 1, lomaxSeries_def]
  have hsum := (hasSum_nat_add_iff' 1).mpr hasSum_inv_factorial_exp_one
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  rw [show (fun i : ℕ ↦ (1 / ((i : ℝ) + 1)) ^ ((1 : ℕ) : ℝ) * ((1 : ℝ) ^ i / (i ! : ℝ))) =
      fun i : ℕ ↦ (1 : ℝ) / (((i + 1).factorial : ℝ)) from funext fun i ↦ by
    rw [Nat.cast_one, Real.rpow_one, one_pow, Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
      (by positivity : (i : ℝ) + 1 ≠ 0)]]
  exact hsum.tsum_eq
/-- Value of the `i ≥ 1` series printed at `main.tex:756` with `η' = γ' = α' = 1`. -/
theorem tsum_main_tex_756_typo_eq :
    (∑' i : ℕ, (1 / ((1 : ℝ) + (i + 1 : ℕ))) ^ (1 : ℝ) * (1 / ((i + 1).factorial : ℝ))) =
      Real.exp 1 - 2 := by
  have hsum := (hasSum_nat_add_iff' 2).mpr hasSum_inv_factorial_exp_one
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one] at hsum
  rw [show (fun i : ℕ ↦ (1 / ((1 : ℝ) + (i + 1 : ℕ))) ^ (1 : ℝ) * (1 / ((i + 1).factorial : ℝ))) =
      fun i : ℕ ↦ (1 : ℝ) / (((i + 2).factorial : ℝ)) from funext fun i ↦ by
    rw [Real.rpow_one, Nat.factorial_succ (i + 1)]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1)),
      (by positivity : (i : ℝ) + 2 ≠ 0)]; ring]
  convert hsum.tsum_eq using 2; norm_num
/-- Erratum (`main.tex:756`, `774`): `i ≥ 1` series gives `exp 1 - 2 ≠ lomaxHypergeom 1 1 1`. -/
theorem tsum_main_tex_756_typo_ne_lomaxHypergeom :
    (∑' i : ℕ, (1 / ((1 : ℝ) + (i + 1 : ℕ))) ^ (1 : ℝ) * (1 / ((i + 1).factorial : ℝ))) ≠
      lomaxHypergeom 1 1 1 := by
  rw [tsum_main_tex_756_typo_eq, lomaxHypergeom_one_one_one_eq]; linarith

/-! ### 5. Closed-form moments (`eq: E(X1) lomax` – `eq: rho lomax`, `main.tex:695-760`, `774`) -/

/-- Closed-form second marginal mean `E[X₂]` (`eq: E(X2) lomax`, `main.tex:699`, `774`). -/
noncomputable def lomaxMeanSnd (α' β' γ' δ' η' : ℝ) : ℝ :=
  δ' + β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α')
/-- Definitional unfolding of `lomaxMeanSnd`. -/
theorem lomaxMeanSnd_def (α' β' γ' δ' η' : ℝ) :
    lomaxMeanSnd α' β' γ' δ' η' = δ' + β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') := by rfl
/-- Closed-form second marginal variance `Var(X₂)` (`eq: Var(X2) lomax`, `main.tex:729`). -/
noncomputable def lomaxVarSnd (α' β' γ' δ' η' : ℝ) : ℝ :=
  δ' + β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') +
    β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
      (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2)
/-- Definitional unfolding of `lomaxVarSnd`. -/
theorem lomaxVarSnd_def (α' β' γ' δ' η' : ℝ) : lomaxVarSnd α' β' γ' δ' η' =
    δ' + β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + β' ^ 2 * (Real.exp (-α') *
      lomaxSeries (2 * η') γ' α' - (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) := by rfl
/-- Closed-form covariance `Cov(X₁, X₂)` (`eq: Cov(X1X2) lomax`, `main.tex:754`, `774`). -/
noncomputable def lomaxCov (α' β' γ' η' : ℝ) : ℝ :=
  (α' * β' / Real.exp α') *
    (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α')
/-- Definitional unfolding of `lomaxCov`. -/
theorem lomaxCov_def (α' β' γ' η' : ℝ) : lomaxCov α' β' γ' η' = (α' * β' / Real.exp α') *
    (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α') := by rfl
/-- Closed-form Pearson correlation `ρ(α', β', γ', δ', η')` (`eq: rho lomax`, `main.tex:759`). -/
noncomputable def lomaxRho (α' β' γ' δ' η' : ℝ) : ℝ :=
  ((Real.sqrt α' * β' / Real.exp α') *
      (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α')) /
    Real.sqrt (β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
      β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + δ')
/-- Definitional unfolding of `lomaxRho`. -/
theorem lomaxRho_def (α' β' γ' δ' η' : ℝ) : lomaxRho α' β' γ' δ' η' =
    ((Real.sqrt α' * β' / Real.exp α') *
        (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α')) /
      Real.sqrt (β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
          (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
        β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + δ') := by rfl
private lemma measurable_fst_coe : Measurable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) :=
  measurable_from_nat.comp measurable_fst
private lemma measurable_snd_coe : Measurable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) :=
  measurable_from_nat.comp measurable_snd
private lemma measurable_fst_mul_snd : Measurable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) :=
  measurable_fst_coe.mul measurable_snd_coe
private lemma memLp_lomaxRatio_poissonMeasure (α' γ' η' : ℝ) (hγ : 0 < γ') (hη : 0 ≤ η') :
    MemLp (fun x₁ : ℕ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ η') 2 (poissonMeasure α'.toNNReal) :=
  MemLp.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x₁ ↦ by
      rw [Real.norm_of_nonneg (lomaxRatio_pos hγ η' x₁).le]; exact lomaxRatio_le_one hγ hη x₁)
private lemma integrable_mul_lomaxRatio_poissonMeasure (α' γ' η' : ℝ) (hγ : 0 < γ')
    (hη : 0 ≤ η') :
    Integrable (fun x₁ : ℕ ↦ (x₁ : ℝ) * (γ' / ((x₁ : ℝ) + γ')) ^ η')
      (poissonMeasure α'.toNNReal) := by
  have hint1 : Integrable (fun x₁ : ℕ ↦ (x₁ : ℝ)) (poissonMeasure α'.toNNReal) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α'.toNNReal zero_le_one
  refine hint1.mono' measurable_from_nat.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (lomaxRatio_pos hγ η' x₁).le)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (lomaxRatio_le_one hγ hη x₁)
/-- `MemLp` of `lomaxCondRateNN` under `poissonMeasure α'.toNNReal` for `IsLomaxParams`. -/
theorem memLp_lomaxCondRateNN {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    MemLp (fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ)) 2 (poissonMeasure α'.toNNReal) :=
  MemLp.of_bound measurable_from_nat.aestronglyMeasurable (max (δ' + max β' 0) 0)
    (Filter.Eventually.of_forall fun x₁ ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), coe_lomaxCondRateNN hp]
      exact (lomaxCondRate_le hp x₁).trans (le_max_left _ _))
/-- `MemLp` of the second coordinate under `lomaxMeasure` for `IsLomaxParams`. -/
theorem memLp_snd_lomaxMeasure {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (lomaxMeasure α' β' γ' δ' η') := by
  rw [lomaxMeasure_def, memLp_snd_pseudoPoissonMeasure_iff]; exact memLp_lomaxCondRateNN hp
/-- Expectation of `(γ' / (X₁ + γ')) ^ η'` (`eq: E(e) lomax`, `main.tex:705`, `774`). -/
theorem integral_lomaxRatio_poissonMeasure {α' γ' η' : ℝ}
    (hα : 0 ≤ α') (hγ : 0 < γ') (hη : 0 ≤ η') :
    ∫ x₁ : ℕ, (γ' / ((x₁ : ℝ) + γ')) ^ η' ∂poissonMeasure α'.toNNReal =
      Real.exp (-α') * lomaxSeries η' γ' α' := by
  rw [integral_poissonMeasure' ((memLp_lomaxRatio_poissonMeasure α' γ' η' hγ hη).integrable
    one_le_two), lomaxSeries_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [smul_eq_mul, Real.coe_toNNReal _ hα]; ring
/-- Hypergeometric form of `integral_lomaxRatio_poissonMeasure` (`eq: E(e) lomax`). -/
theorem integral_lomaxRatio_poissonMeasure_natCast {α' γ' : ℝ} (ψ : ℕ)
    (hα : 0 ≤ α') (hγ : 0 < γ') :
    ∫ x₁ : ℕ, (γ' / ((x₁ : ℝ) + γ')) ^ (ψ : ℝ) ∂poissonMeasure α'.toNNReal =
      Real.exp (-α') * lomaxHypergeom ψ γ' α' := by
  rw [integral_lomaxRatio_poissonMeasure hα hγ (Nat.cast_nonneg _),
    lomaxHypergeom_eq_lomaxSeries ψ hγ α']
/-- Expectation of `X₁ * (γ' / (X₁ + γ')) ^ η'` (`main.tex:740-744`). -/
theorem integral_mul_lomaxRatio_poissonMeasure {α' γ' η' : ℝ}
    (hα : 0 ≤ α') (hγ : 0 < γ') (hη : 0 ≤ η') :
    ∫ x₁ : ℕ, (x₁ : ℝ) * (γ' / ((x₁ : ℝ) + γ')) ^ η' ∂poissonMeasure α'.toNNReal =
      α' * Real.exp (-α') * (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α' := by
  have hsum := hasSum_integral_poissonMeasure
    (integrable_mul_lomaxRatio_poissonMeasure α' γ' η' hγ hη)
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, smul_zero, sub_zero] at hsum
  rw [mul_assoc (α' * Real.exp (-α')), lomaxSeries_shift_eq_tsum hγ α', ← tsum_mul_left]
  have hcongr : (fun i : ℕ ↦ (Real.exp (-(α'.toNNReal : ℝ)) * (α'.toNNReal : ℝ) ^ (i + 1) /
        ((i + 1).factorial : ℝ)) • (((i + 1 : ℕ) : ℝ) * (γ' / (((i + 1 : ℕ) : ℝ) + γ')) ^ η')) =
      fun i : ℕ ↦ α' * Real.exp (-α') *
        ((γ' / (γ' + 1 + (i : ℝ))) ^ η' * (α' ^ i / (i ! : ℝ))) := funext fun i ↦ by
    simp only [smul_eq_mul, Real.coe_toNNReal _ hα]; rw [Nat.factorial_succ, pow_succ]; push_cast
    rw [show (i : ℝ) + 1 + γ' = γ' + 1 + (i : ℝ) by ring]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
      (by positivity : (i : ℝ) + 1 ≠ 0)]
  rw [hcongr] at hsum; exact hsum.tsum_eq.symm
/-- First marginal mean `E[X₁] = α'` (`eq: E(X1) lomax`, `main.tex:697`). -/
theorem integral_fst_lomaxMeasure {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂lomaxMeasure α' β' γ' δ' η' = α' := by
  rw [lomaxMeasure_def, integral_fst_pseudoPoissonMeasure,
    Real.coe_toNNReal _ ((isLomaxParams_iff _ _ _ _ _).mp hp).1.le]
/-- First marginal variance `Var(X₁) = α'` (`eq: Var(X1) lomax`, `main.tex:720`). -/
theorem variance_fst_lomaxMeasure {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); lomaxMeasure α' β' γ' δ' η'] = α' := by
  rw [lomaxMeasure_def, variance_fst_pseudoPoissonMeasure,
    Real.coe_toNNReal _ ((isLomaxParams_iff _ _ _ _ _).mp hp).1.le]
/-- Second marginal mean `E[X₂] = lomaxMeanSnd α' β' γ' δ' η'` (`eq: E(X2) lomax`). -/
theorem integral_snd_lomaxMeasure {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' η' = lomaxMeanSnd α' β' γ' δ' η' := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨hα, hγ, hη, _, _, _⟩
  rw [lomaxMeasure_def, integral_snd_pseudoPoissonMeasure _ _
      ((memLp_lomaxCondRateNN hp).integrable one_le_two), lomaxMeanSnd_def,
    show (fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ)) =
      fun x₁ : ℕ ↦ (δ' + β') - β' * (γ' / ((x₁ : ℝ) + γ')) ^ η' from funext fun x₁ ↦ by
        rw [coe_lomaxCondRateNN hp, lomaxCondRate_apply]; ring,
    integral_sub (integrable_const _) (((memLp_lomaxRatio_poissonMeasure α' γ' η' hγ
      hη.le).integrable one_le_two).const_mul _), integral_const, integral_const_mul,
    integral_lomaxRatio_poissonMeasure hα.le hγ hη.le]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]; ring
/-- Hypergeometric form of `integral_snd_lomaxMeasure` (`eq: E(X2) lomax`). -/
theorem integral_snd_lomaxMeasure_natCast {α' β' γ' δ' : ℝ} {ψ : ℕ}
    (hp : IsLomaxParams α' β' γ' δ' (ψ : ℝ)) :
    ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' (ψ : ℝ) =
      δ' + β' * (1 - Real.exp (-α') * lomaxHypergeom ψ γ' α') := by
  rw [integral_snd_lomaxMeasure hp, lomaxMeanSnd_def,
    lomaxHypergeom_eq_lomaxSeries ψ ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1 α']
private lemma variance_lomaxCondRateNN {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    Var[fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ); poissonMeasure α'.toNNReal] =
      β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨hα, hγ, hη, _, _, _⟩
  rw [show (fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ)) =
      fun x₁ : ℕ ↦ (δ' + β') + (-β') * (γ' / ((x₁ : ℝ) + γ')) ^ η' from funext fun x₁ ↦ by
        rw [coe_lomaxCondRateNN hp, lomaxCondRate_apply]; ring,
    variance_const_add measurable_from_nat.aestronglyMeasurable, variance_const_mul,
    variance_eq_sub (memLp_lomaxRatio_poissonMeasure α' γ' η' hγ hη.le)]
  simp only [Pi.pow_apply]
  rw [show (fun x₁ : ℕ ↦ ((γ' / ((x₁ : ℝ) + γ')) ^ η') ^ 2) =
      fun x₁ : ℕ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ (2 * η') from funext fun x₁ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm],
    integral_lomaxRatio_poissonMeasure hα.le hγ (by positivity),
    integral_lomaxRatio_poissonMeasure hα.le hγ hη.le]; ring
private lemma variance_lomaxCondRateNN_pos {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < Var[fun x₁ : ℕ ↦ (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ); poissonMeasure α'.toNNReal] := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨hα, hγ, hη, hβ, _, _⟩
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 ↦ ?_
  have hz := ae_eq_integral_of_variance_eq_zero (memLp_lomaxCondRateNN hp) h0.symm
  have hpt : ∀ k : ℕ, (lomaxCondRateNN β' γ' δ' η' k : ℝ) =
      ∫ y : ℕ, (lomaxCondRateNN β' γ' δ' η' y : ℝ) ∂poissonMeasure α'.toNNReal := fun k ↦ by
    by_contra hne_pt
    have hne : poissonMeasure α'.toNNReal {k} ≠ 0 := by
      rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
      exact Or.inl (Real.toNNReal_pos.mpr hα).ne'
    exact hne (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne_pt)).trans
      (ae_iff.mp hz).le) bot_le)
  have heq : lomaxCondRate β' γ' δ' η' 0 = lomaxCondRate β' γ' δ' η' 1 := by
    rw [← coe_lomaxCondRateNN hp 0, ← coe_lomaxCondRateNN hp 1, hpt 0, hpt 1]
  rcases lt_or_gt_of_ne hβ with hβn | hβp
  · exact (lomaxCondRate_strictAnti hγ hη hβn Nat.zero_lt_one).ne' heq
  · exact (lomaxCondRate_strictMono hγ hη hβp Nat.zero_lt_one).ne heq
/-- Second marginal variance `Var(X₂) = lomaxVarSnd α' β' γ' δ' η'` (`eq: Var(X2) lomax`). -/
theorem variance_snd_lomaxMeasure {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' η'] = lomaxVarSnd α' β' γ' δ' η' := by
  rw [lomaxMeasure_def, variance_snd_pseudoPoissonMeasure _ _ (memLp_lomaxCondRateNN hp),
    show (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂pseudoPoissonMeasure α'.toNNReal
      (lomaxCondRateNN β' γ' δ' η')) = lomaxMeanSnd α' β' γ' δ' η' from
      by rw [← lomaxMeasure_def]; exact integral_snd_lomaxMeasure hp,
    lomaxMeanSnd_def, variance_lomaxCondRateNN hp, lomaxVarSnd_def]
/-- Hypergeometric form of `variance_snd_lomaxMeasure` (`eq: Var(X2) lomax`). -/
theorem variance_snd_lomaxMeasure_natCast {α' β' γ' δ' : ℝ} {ψ : ℕ}
    (hp : IsLomaxParams α' β' γ' δ' (ψ : ℝ)) :
    Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' (ψ : ℝ)] =
      δ' + β' * (1 - Real.exp (-α') * lomaxHypergeom ψ γ' α') +
        β' ^ 2 * (Real.exp (-α') * lomaxHypergeom (2 * ψ) γ' α' -
          (Real.exp (-α') * lomaxHypergeom ψ γ' α') ^ 2) := by
  have hγ : 0 < γ' := ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1
  rw [variance_snd_lomaxMeasure hp, lomaxVarSnd_def, lomaxHypergeom_eq_lomaxSeries ψ hγ α',
    lomaxHypergeom_eq_lomaxSeries (2 * ψ) hγ α']; push_cast; rfl
/-- Strict overdispersion on `lomaxMeasure`: `E[X₂] < Var(X₂)`. -/
theorem mean_lt_var_snd_lomaxMeasure {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' η') <
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' η'] := by
  rw [lomaxMeasure_def, variance_snd_pseudoPoissonMeasure _ _ (memLp_lomaxCondRateNN hp)]
  exact lt_add_of_pos_right _ (variance_lomaxCondRateNN_pos hp)
/-- Strict positivity of `Var(X₂)` under `IsLomaxParams`. -/
theorem variance_snd_lomaxMeasure_pos {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' η'] :=
  lt_of_le_of_lt (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (mean_lt_var_snd_lomaxMeasure hp)
/-- Strict positivity of `lomaxVarSnd α' β' γ' δ' η'` under `IsLomaxParams`. -/
theorem lomaxVarSnd_pos {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < lomaxVarSnd α' β' γ' δ' η' := by
  rw [← variance_snd_lomaxMeasure hp]; exact variance_snd_lomaxMeasure_pos hp
/-- Cross-moment `E[X₁ X₂]` (`eq: E(X1X2) lomax`, `main.tex:736`, `774`). -/
theorem integral_fst_mul_snd_lomaxMeasure {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) * (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' η' =
      α' * (δ' + β' * (1 - Real.exp (-α') * (γ' / (γ' + 1)) ^ η' *
        lomaxSeries η' (γ' + 1) α')) := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨hα, hγ, hη, _, _, _⟩
  have hx1 : Integrable (fun x₁ : ℕ ↦ (x₁ : ℝ)) (poissonMeasure α'.toNNReal) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α'.toNNReal zero_le_one
  rw [lomaxMeasure_def, integral_fst_mul_snd_pseudoPoissonMeasure _ _ (memLp_lomaxCondRateNN hp),
    show (fun x₁ : ℕ ↦ (x₁ : ℝ) * (lomaxCondRateNN β' γ' δ' η' x₁ : ℝ)) =
      fun x₁ : ℕ ↦ (δ' + β') * (x₁ : ℝ) - β' * ((x₁ : ℝ) * (γ' / ((x₁ : ℝ) + γ')) ^ η') from
        funext fun x₁ ↦ by rw [coe_lomaxCondRateNN hp, lomaxCondRate_apply]; ring,
    integral_sub (hx1.const_mul _) ((integrable_mul_lomaxRatio_poissonMeasure α' γ' η' hγ
      hη.le).const_mul β'), integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_natCast_poissonMeasure, Real.coe_toNNReal _ hα.le,
    integral_mul_lomaxRatio_poissonMeasure hα.le hγ hη.le]; ring
/-- Hypergeometric form of `integral_fst_mul_snd_lomaxMeasure` (`eq: E(X1X2) lomax`). -/
theorem integral_fst_mul_snd_lomaxMeasure_natCast {α' β' γ' δ' : ℝ} {ψ : ℕ}
    (hp : IsLomaxParams α' β' γ' δ' (ψ : ℝ)) :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) * (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' (ψ : ℝ) =
      α' * (δ' + β' * (1 - Real.exp (-α') * (γ' / (γ' + 1)) ^ ψ *
        lomaxHypergeom ψ (γ' + 1) α')) := by
  have hγ : 0 < γ' := ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1
  rw [integral_fst_mul_snd_lomaxMeasure hp,
    lomaxHypergeom_eq_lomaxSeries ψ (by positivity : 0 < γ' + 1) α', Real.rpow_natCast]
/-- Covariance `Cov(X₁, X₂) = lomaxCov α' β' γ' η'` (`eq: Cov(X1X2) lomax`). -/
theorem covariance_lomaxMeasure {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' η'] =
      lomaxCov α' β' γ' η' := by
  have h1 : MemLp (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) 2 (lomaxMeasure α' β' γ' δ' η') := by
    rw [lomaxMeasure_def]; exact memLp_fst_pseudoPoissonMeasure _ _
  rw [covariance_eq_sub h1 (memLp_snd_lomaxMeasure hp)]
  simp only [Pi.mul_apply]
  rw [integral_fst_mul_snd_lomaxMeasure hp, integral_fst_lomaxMeasure hp,
    integral_snd_lomaxMeasure hp, lomaxMeanSnd_def, lomaxCov_def, Real.exp_neg]; ring
/-- Hypergeometric form of `covariance_lomaxMeasure` (`eq: Cov(X1X2) lomax`). -/
theorem covariance_lomaxMeasure_natCast {α' β' γ' δ' : ℝ} {ψ : ℕ}
    (hp : IsLomaxParams α' β' γ' δ' (ψ : ℝ)) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        lomaxMeasure α' β' γ' δ' (ψ : ℝ)] =
      (α' * β' / Real.exp α') *
        (lomaxHypergeom ψ γ' α' - (γ' / (γ' + 1)) ^ ψ * lomaxHypergeom ψ (γ' + 1) α') := by
  have hγ : 0 < γ' := ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1
  rw [covariance_lomaxMeasure hp, lomaxCov_def, lomaxHypergeom_eq_lomaxSeries ψ hγ α',
    lomaxHypergeom_eq_lomaxSeries ψ (by positivity : 0 < γ' + 1) α', Real.rpow_natCast]
/-- Sign equivalence (`main.tex:756`): `Cov(X₁, X₂) > 0 ↔ β' > 0`. -/
theorem covariance_lomaxMeasure_pos_iff {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        lomaxMeasure α' β' γ' δ' η'] ↔ 0 < β' := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨hα, hγ, hη, _, _, _⟩
  rw [covariance_lomaxMeasure hp, lomaxCov_def,
    mul_pos_iff_of_pos_right (lomaxSeries_diff_shift_pos hη hγ hα.le),
    div_pos_iff_of_pos_right (Real.exp_pos α'), mul_pos_iff_of_pos_left hα]
/-- Sign equivalence (`main.tex:756`): `Cov(X₁, X₂) < 0 ↔ β' < 0`. -/
theorem covariance_lomaxMeasure_neg_iff {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        lomaxMeasure α' β' γ' δ' η'] < 0 ↔ β' < 0 := by
  rcases (isLomaxParams_iff _ _ _ _ _).mp hp with ⟨hα, hγ, hη, _, _, _⟩
  rw [covariance_lomaxMeasure hp, lomaxCov_def]
  have hdiff := lomaxSeries_diff_shift_pos hη hγ hα.le
  exact ⟨fun h ↦ lt_of_not_ge fun hge ↦
      h.not_ge (mul_nonneg (div_nonneg (mul_nonneg hα.le hge) (Real.exp_pos α').le) hdiff.le),
    fun hβ ↦ mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hβ)
      (Real.exp_pos α')) hdiff⟩
/-- Exact Pearson correlation formula (`eq: rho lomax`, `main.tex:759`, `774`). -/
theorem pearsonCorr_lomaxMeasure {α' β' γ' δ' η' : ℝ} (hp : IsLomaxParams α' β' γ' δ' η') :
    pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (lomaxMeasure α' β' γ' δ' η') = lomaxRho α' β' γ' δ' η' := by
  have hα : 0 < α' := ((isLomaxParams_iff _ _ _ _ _).mp hp).1
  rw [pearsonCorr_def, covariance_lomaxMeasure hp, variance_fst_lomaxMeasure hp,
    variance_snd_lomaxMeasure hp, lomaxCov_def, lomaxRho_def,
    show β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
      β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + δ' = lomaxVarSnd α' β' γ' δ' η' by
      rw [lomaxVarSnd_def]; ring,
    show α' * β' / Real.exp α' = (Real.sqrt α' * Real.sqrt α') * β' / Real.exp α' by
      rw [Real.mul_self_sqrt hα.le]]
  field_simp [(Real.sqrt_pos.mpr hα).ne', (Real.sqrt_pos.mpr (lomaxVarSnd_pos hp)).ne']
/-- Hypergeometric form of `pearsonCorr_lomaxMeasure` (`eq: rho lomax`, `main.tex:759`). -/
theorem pearsonCorr_lomaxMeasure_natCast {α' β' γ' δ' : ℝ} {ψ : ℕ}
    (hp : IsLomaxParams α' β' γ' δ' (ψ : ℝ)) :
    pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (lomaxMeasure α' β' γ' δ' (ψ : ℝ)) =
      ((Real.sqrt α' * β' / Real.exp α') *
          (lomaxHypergeom ψ γ' α' - (γ' / (γ' + 1)) ^ ψ * lomaxHypergeom ψ (γ' + 1) α')) /
        Real.sqrt (β' ^ 2 * (Real.exp (-α') * lomaxHypergeom (2 * ψ) γ' α' -
            (Real.exp (-α') * lomaxHypergeom ψ γ' α') ^ 2) +
          β' * (1 - Real.exp (-α') * lomaxHypergeom ψ γ' α') + δ') := by
  have hγ : 0 < γ' := ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1
  rw [pearsonCorr_lomaxMeasure hp, lomaxRho_def, lomaxHypergeom_eq_lomaxSeries ψ hγ α',
    lomaxHypergeom_eq_lomaxSeries ψ (by positivity : 0 < γ' + 1) α',
    lomaxHypergeom_eq_lomaxSeries (2 * ψ) hγ α', Real.rpow_natCast]; push_cast; rfl
private lemma pearsonCorr_lomaxMeasure_den_pos {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < Real.sqrt Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); lomaxMeasure α' β' γ' δ' η'] *
      Real.sqrt Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' η'] := by
  have hv1 : 0 < Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); lomaxMeasure α' β' γ' δ' η'] := by
    rw [variance_fst_lomaxMeasure hp]; exact ((isLomaxParams_iff _ _ _ _ _).mp hp).1
  exact mul_pos (Real.sqrt_pos.mpr hv1) (Real.sqrt_pos.mpr (variance_snd_lomaxMeasure_pos hp))
/-- Correlation sign equivalence (`main.tex:756`): `pearsonCorr > 0 ↔ β' > 0`. -/
theorem pearsonCorr_lomaxMeasure_pos_iff {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (lomaxMeasure α' β' γ' δ' η') ↔ 0 < β' := by
  rw [pearsonCorr_def, div_pos_iff_of_pos_right (pearsonCorr_lomaxMeasure_den_pos hp),
    covariance_lomaxMeasure_pos_iff hp]
/-- Correlation sign equivalence (`main.tex:756`): `pearsonCorr < 0 ↔ β' < 0`. -/
theorem pearsonCorr_lomaxMeasure_neg_iff {α' β' γ' δ' η' : ℝ}
    (hp : IsLomaxParams α' β' γ' δ' η') :
    pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (lomaxMeasure α' β' γ' δ' η') < 0 ↔ β' < 0 := by
  have hden := pearsonCorr_lomaxMeasure_den_pos hp
  rw [pearsonCorr_def, ← covariance_lomaxMeasure_neg_iff hp]
  exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ h.not_ge (div_nonneg hge hden.le),
    fun h ↦ div_neg_of_neg_of_pos h hden⟩

/-! ### Lifted `IsLomaxPseudoPoisson` moment and correlation identities -/

section Lifted
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {α' β' γ' δ' η' : ℝ}
private lemma lpp_int (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    {g : ℕ × ℕ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X₁ ω, X₂ ω) ∂P = ∫ p : ℕ × ℕ, g p ∂lomaxMeasure α' β' γ' δ' η' := by
  rw [isLomaxPseudoPoisson_iff] at h
  rw [← h.map_eq, integral_map h.aemeasurable hg.aestronglyMeasurable]
private lemma lpp_var (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    {g : ℕ × ℕ → ℝ} (hg : Measurable g) :
    Var[fun ω ↦ g (X₁ ω, X₂ ω); P] = Var[g; lomaxMeasure α' β' γ' δ' η'] := by
  rw [isLomaxPseudoPoisson_iff] at h
  rw [← h.map_eq, variance_map hg.aemeasurable h.aemeasurable]; rfl
private lemma lpp_cov (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        lomaxMeasure α' β' γ' δ' η'] := by
  rw [isLomaxPseudoPoisson_iff] at h
  rw [← h.map_eq, covariance_map measurable_fst_coe.aestronglyMeasurable
    measurable_snd_coe.aestronglyMeasurable h.aemeasurable]; rfl
private lemma lpp_corr (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') :
    ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P =
      ProbabilityTheory.pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (lomaxMeasure α' β' γ' δ' η') := by
  rw [pearsonCorr_def, pearsonCorr_def, lpp_cov h, lpp_var h measurable_fst_coe,
    lpp_var h measurable_snd_coe]
/-- Lifted first marginal mean `E[X₁] = α'` (`eq: E(X1) lomax`). -/
theorem IsLomaxPseudoPoisson.integral_fst_eq (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') : ∫ ω, (X₁ ω : ℝ) ∂P = α' :=
  (lpp_int h measurable_fst_coe).trans (integral_fst_lomaxMeasure hp)
/-- Lifted first marginal variance `Var(X₁) = α'` (`eq: Var(X1) lomax`). -/
theorem IsLomaxPseudoPoisson.variance_fst_eq (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') : Var[fun ω ↦ (X₁ ω : ℝ); P] = α' :=
  (lpp_var h measurable_fst_coe).trans (variance_fst_lomaxMeasure hp)
/-- Lifted second marginal mean `E[X₂] = lomaxMeanSnd α' β' γ' δ' η'` (`eq: E(X2) lomax`). -/
theorem IsLomaxPseudoPoisson.integral_snd_eq (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') :
    ∫ ω, (X₂ ω : ℝ) ∂P = lomaxMeanSnd α' β' γ' δ' η' :=
  (lpp_int h measurable_snd_coe).trans (integral_snd_lomaxMeasure hp)
/-- Lifted second marginal variance `Var(X₂) = lomaxVarSnd α' β' γ' δ' η'`
(`eq: Var(X2) lomax`). -/
theorem IsLomaxPseudoPoisson.variance_snd_eq (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') :
    Var[fun ω ↦ (X₂ ω : ℝ); P] = lomaxVarSnd α' β' γ' δ' η' :=
  (lpp_var h measurable_snd_coe).trans (variance_snd_lomaxMeasure hp)
/-- Lifted strict overdispersion: `E[X₂] < Var(X₂)`. -/
theorem IsLomaxPseudoPoisson.mean_lt_var_snd (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') :
    ∫ ω, (X₂ ω : ℝ) ∂P < Var[fun ω ↦ (X₂ ω : ℝ); P] := by
  rw [lpp_int h measurable_snd_coe, lpp_var h measurable_snd_coe]
  exact mean_lt_var_snd_lomaxMeasure hp
/-- Lifted cross-moment `E[X₁ X₂]` (`eq: E(X1X2) lomax`). -/
theorem IsLomaxPseudoPoisson.integral_fst_mul_snd_eq
    (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (hp : IsLomaxParams α' β' γ' δ' η') :
    ∫ ω, (X₁ ω : ℝ) * (X₂ ω : ℝ) ∂P =
      α' * (δ' + β' * (1 - Real.exp (-α') * (γ' / (γ' + 1)) ^ η' *
        lomaxSeries η' (γ' + 1) α')) :=
  (lpp_int h measurable_fst_mul_snd).trans (integral_fst_mul_snd_lomaxMeasure hp)
/-- Lifted covariance `Cov(X₁, X₂) = lomaxCov α' β' γ' η'` (`eq: Cov(X1X2) lomax`). -/
theorem IsLomaxPseudoPoisson.covariance_eq (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] = lomaxCov α' β' γ' η' :=
  (lpp_cov h).trans (covariance_lomaxMeasure hp)
/-- Lifted Pearson correlation `pearsonCorr = lomaxRho α' β' γ' δ' η'` (`eq: rho lomax`). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_eq (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η')
    (hp : IsLomaxParams α' β' γ' δ' η') :
    ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P =
      lomaxRho α' β' γ' δ' η' :=
  (lpp_corr h).trans (pearsonCorr_lomaxMeasure hp)
/-- Lifted positive correlation equivalence: `0 < pearsonCorr ↔ 0 < β'`. -/
theorem IsLomaxPseudoPoisson.pearsonCorr_pos_iff
    (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (hp : IsLomaxParams α' β' γ' δ' η') :
    0 < ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ↔ 0 < β' := by
  rw [lpp_corr h]; exact pearsonCorr_lomaxMeasure_pos_iff hp
/-- Lifted negative correlation equivalence: `pearsonCorr < 0 ↔ β' < 0`. -/
theorem IsLomaxPseudoPoisson.pearsonCorr_neg_iff
    (h : IsLomaxPseudoPoisson P X₁ X₂ α' β' γ' δ' η') (hp : IsLomaxParams α' β' γ' δ' η') :
    ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 0 ↔ β' < 0 := by
  rw [lpp_corr h]; exact pearsonCorr_lomaxMeasure_neg_iff hp
end Lifted

/-- Table 3 non-vacuity witness (`α' = 5, β' = -20, γ' = 0.5, δ' = 25, η' = 1`). -/
theorem lomax_table3_nonvacuity_witness :
    IsLomaxUnitEta 5 (-20) (1 / 2) 25 1 ∧
      (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure 5 (-20) (1 / 2) 25 1) <
        Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure 5 (-20) (1 / 2) 25 1] ∧
      pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (lomaxMeasure 5 (-20) (1 / 2) 25 1) < 0 ∧
      0 < (lomaxMeasure 5 (-20) (1 / 2) 25 1).real {(0, 0)} := by
  have hp : IsLomaxUnitEta 5 (-20) (1 / 2) 25 1 := by simp [isLomaxUnitEta_iff]; norm_num
  have hparams := hp.isLomaxParams
  refine ⟨hp, mean_lt_var_snd_lomaxMeasure hparams,
    (pearsonCorr_lomaxMeasure_neg_iff hparams).mpr (by norm_num), ?_⟩
  rw [lomaxMeasure_real_singleton hparams]; norm_num; positivity

end Papers.arxiv_2511_14741
