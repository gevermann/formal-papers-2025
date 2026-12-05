module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Giuliano
   Rosella, "Conditionals Based on Selection Functions, Modal Operators and Probabilities",
   arXiv:2511.22377 (v1), https://arxiv.org/abs/2511.22377, DOI:
   https://doi.org/10.4204/EPTCS.437.14. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22377.SelectionConditional
public import Papers.arxiv_2511_22377.BooleanProb

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General Probabilistic Updates, Distribution Functions, and Uniqueness

This module formalizes the $\lambda$-updating framework for probabilities on finite Boolean algebras
and its comparison with probabilities of selection function-based conditionals in Lean with standard
axioms: distribution functions, Gärdenfors uniform imaging, Bayesian conditionalization as a
$\lambda$-update, imaged atomic/event probabilities, the lower bound
$P(a \triangleright_f b) \le P^\lambda_a(b)$, uniqueness characterizations of
$P(a \triangleright_f b) = P^\lambda_a(b)$, and three-atom examples and boundary counterexamples.

## Main declarations

- `Papers.arxiv_2511_22377.DistributionFunction`,
  `Papers.arxiv_2511_22377.IsDistributionFunction`,
  `Papers.arxiv_2511_22377.IsTotalDistributionFunction`, `Papers.arxiv_2511_22377.uniformDist`,
  `Papers.arxiv_2511_22377.exists_isDistributionFunction_iff_isNormalSelection`,
  `Papers.arxiv_2511_22377.not_exists_totalDistributionFunction_stalnakerWitnessBool`:
  distribution functions on `a ≠ ⊥` vs all `a : A`, Gärdenfors uniform weights, normality criterion,
  and `a = ⊥` obstruction under emptiness/identity.
- `Papers.arxiv_2511_22377.imagedAtomProb`, `Papers.arxiv_2511_22377.imagedProb`,
  `Papers.arxiv_2511_22377.imagedProb_eq_double_sum`,
  `Papers.arxiv_2511_22377.imagedProb_eq_sum_source_atoms`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_imagedProb`,
  `Papers.arxiv_2511_22377.bayesDist`, `Papers.arxiv_2511_22377.imagedProb_bayesDist_eq_div`:
  $\lambda$-updated atomic/event probabilities, probability law for `a ≠ ⊥`, and Bayesian
  conditionalization `P(a ⊓ b) / P(a)`.
- `Papers.arxiv_2511_22377.imagedProb_sub_prob_selCond`,
  `Papers.arxiv_2511_22377.prob_selCond_le_imagedProb`,
  `Papers.arxiv_2511_22377.IsUniqueOnNonbotSelection`,
  `Papers.arxiv_2511_22377.exists_prob_selCond_lt_imagedProb_of_not_isUniqueOnNonbotSelection`,
  `Papers.arxiv_2511_22377.prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection`,
  `Papers.arxiv_2511_22377.prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection`,
  `Papers.arxiv_2511_22377.thm1_unconstrained_bot_counterexample`: exact excess formula, lower
  bound, uniqueness characterizations of `P(a ⊳_f b) = P^λ_a(b)`, and `Set Bool` counterexample.
- `Papers.arxiv_2511_22377.example1_lambda_strict_lt_fin3`,
  `Papers.arxiv_2511_22377.example1_uniform_fin3_values`,
  `Papers.arxiv_2511_22377.joint_stalnaker_lambda_witness_fin3`: three-atom counterfactual strict
  inequality (`1 / 3 < 1 / 2`) and joint Stalnaker non-vacuity witness on `Set (Fin 3)`.

## Source correspondence

Section 4 ("Dealing with General Updates", lines 343–455) of `arXiv:2511.22377v1` (`tark25.tex`):
- Lines 347–356 (`λ`): `DistributionFunction`, `IsDistributionFunction`,
  `IsTotalDistributionFunction`, `uniformDist`,
  `exists_isDistributionFunction_iff_isNormalSelection`.
- Equations `\eqref{def:im}`–`\eqref{def:improb}` & Fact 6 (`\label{fac:imisprob}`, lines 359–390):
  `imagedAtomProb`, `imagedProb`, `imagedProb_eq_double_sum`, `isBooleanProbMeasure_imagedProb`,
  `bayesDist`, `imagedProb_bayesDist_eq_div`.
- Fact 7 (`\label{dc:lessorequal}`, lines 396–402): `imagedProb_sub_prob_selCond`,
  `prob_selCond_le_imagedProb`, `prob_selCond_le_imagedProb_uniformDist`.
- Theorem 1 (`\label{thmMain1}`, lines 410–428): `IsUniqueOnNonbotSelection`,
  `imagedAtomProb_eq_sum_unique`, `prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection`,
  `prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection`.
- Example 1 (lines 432–452): `example1_selCond_fin3`, `example1_lambda_strict_lt_fin3`,
  `example1_uniform_fin3_values`, `joint_stalnaker_lambda_witness_fin3`.

## Formalization Notes

Two `a = ⊥` boundary points arise in Section 4 of `arXiv:2511.22377v1` (`tark25.tex`):
1. **Normalization of `λ` at `a = ⊥` (lines 347–355)**: Requiring `∑_{β ∈ f(a, α)} λ(a, α)(β) = 1`
   at `a = ⊥` conflicts with emptiness `f(⊥, α) = ⊥` on any nontrivial Boolean algebra (`0 ≠ 1`),
   whereas all updates in lines 359–416 restrict to `a ∈ A \ {⊥}`; see
   `not_exists_isTotalDistributionFunction_of_isEmptySelection` and
   `not_exists_totalDistributionFunction_stalnakerWitnessBool`. Restricting to `a ≠ ⊥`
   (`IsDistributionFunction`) is satisfiable iff `IsNormalSelection f`.
2. **Unconstrained `f(⊥, α)` in Theorem 1 (`\label{thmMain1}`, lines 410–416)**: Neither normality
   nor `∀ a ∈ A \ {⊥}, ∀ b, P(a ⊳_f b) = P^λ_a(b)` constrains `f(⊥, α)`, whereas uniqueness
   (`|f(a, α)| ≤ 1`, line 195) quantifies over all `a ∈ A`. On `Set Bool`,
   `thm1_unconstrained_bot_counterexample` satisfies `IsNormalSelection`,
   `IsTotalDistributionFunction`, `IsPositiveBooleanProb`, and `P(a ⊳_f b) = P^λ_a(b)` for all
   `a ≠ ⊥`, while `|f(⊥, α)| = 2`. Equality on `a ≠ ⊥` is equivalent in general to
   `IsUniqueOnNonbotSelection f`, and to `IsUniqueSelection f` under `IsEmptySelection f`.
-/

public section

namespace Papers.arxiv_2511_22377

/-! ### Distribution functions, existence characterization, and Gärdenfors uniform weights -/

section DistributionFunctions

/-- A mass redistribution map `λ : A → Atom A → Atom A → ℝ` on a Boolean algebra `A`. -/
abbrev DistributionFunction (A : Type*) [BooleanAlgebra A] : Type _ := A → Atom A → Atom A → ℝ

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- Unquantified total distribution function condition on all antecedents `a : A` (including
`a = ⊥`): values lie in `[0, 1]`, vanish iff `¬ β.1 ≤ f a α`, and sum to `1` over `f a α`. -/
def IsTotalDistributionFunction (f : SelectionFunction A) (lam : DistributionFunction A) : Prop :=
  (∀ (a : A) (α β : Atom A), lam a α β ∈ Set.Icc 0 1) ∧
  (∀ (a : A) (α β : Atom A), lam a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
  (∀ (a : A) (α : Atom A), ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1)
lemma isTotalDistributionFunction_def (f : SelectionFunction A) (lam : DistributionFunction A) :
    IsTotalDistributionFunction f lam =
      ((∀ (a : A) (α β : Atom A), lam a α β ∈ Set.Icc 0 1) ∧
        (∀ (a : A) (α β : Atom A), lam a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
        (∀ (a : A) (α : Atom A),
          ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1)) := by rfl
@[simp, grind =] theorem isTotalDistributionFunction_iff {f : SelectionFunction A}
    {lam : DistributionFunction A} :
    IsTotalDistributionFunction f lam ↔
      (∀ (a : A) (α β : Atom A), lam a α β ∈ Set.Icc 0 1) ∧
        (∀ (a : A) (α β : Atom A), lam a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
        (∀ (a : A) (α : Atom A),
          ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1) := by rfl

/-- Domain-consistent distribution function `lam` for `f` over nonzero antecedents `a ≠ ⊥`: values
lie in `[0, 1]`, and for `a ≠ ⊥` vanish iff `¬ β.1 ≤ f a α` and sum to `1` over `f a α`. -/
def IsDistributionFunction (f : SelectionFunction A) (lam : DistributionFunction A) : Prop :=
  (∀ (a : A) (α β : Atom A), lam a α β ∈ Set.Icc 0 1) ∧
  (∀ a : A, a ≠ ⊥ → ∀ α β : Atom A, lam a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
  (∀ a : A, a ≠ ⊥ → ∀ α : Atom A, ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1)
lemma isDistributionFunction_def (f : SelectionFunction A) (lam : DistributionFunction A) :
    IsDistributionFunction f lam =
      ((∀ (a : A) (α β : Atom A), lam a α β ∈ Set.Icc 0 1) ∧
        (∀ a : A, a ≠ ⊥ → ∀ α β : Atom A, lam a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
        (∀ a : A, a ≠ ⊥ → ∀ α : Atom A,
          ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1)) := by rfl
@[simp, grind =] theorem isDistributionFunction_iff {f : SelectionFunction A}
    {lam : DistributionFunction A} :
    IsDistributionFunction f lam ↔
      (∀ (a : A) (α β : Atom A), lam a α β ∈ Set.Icc 0 1) ∧
        (∀ a : A, a ≠ ⊥ → ∀ α β : Atom A, lam a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
        (∀ a : A, a ≠ ⊥ → ∀ α : Atom A,
          ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1) := by rfl

/-- Every total distribution function is a distribution function on `a ≠ ⊥`. -/
theorem IsTotalDistributionFunction.isDistributionFunction {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsTotalDistributionFunction f lam) :
    IsDistributionFunction f lam := ⟨h.1, fun a _ ↦ h.2.1 a, fun a _ ↦ h.2.2 a⟩

/-- Any selection function admitting a total distribution function is everywhere non-bottom. -/
theorem IsTotalDistributionFunction.forall_ne_bot {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsTotalDistributionFunction f lam)
    (a : A) (α : Atom A) : f a α ≠ ⊥ := by
  intro hbot; have hsum := h.2.2 a α
  rw [hbot, BooleanAlgebra.atomsBelow_bot, Finset.sum_empty] at hsum; exact zero_ne_one hsum

theorem IsDistributionFunction.nonneg {f : SelectionFunction A} {lam : DistributionFunction A}
    (h : IsDistributionFunction f lam) (a : A) (α β : Atom A) : 0 ≤ lam a α β := (h.1 a α β).1
theorem IsDistributionFunction.eq_zero_iff {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam)
    {a : A} (ha : a ≠ ⊥) (α β : Atom A) : lam a α β = 0 ↔ ¬ β.1 ≤ f a α := h.2.1 a ha α β
theorem IsDistributionFunction.eq_zero_of_not_le {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam)
    {a : A} (ha : a ≠ ⊥) {α β : Atom A} (hβ : ¬ β.1 ≤ f a α) : lam a α β = 0 :=
  (h.eq_zero_iff ha α β).mpr hβ
theorem IsDistributionFunction.sum_atomsBelow_eq_one {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam)
    {a : A} (ha : a ≠ ⊥) (α : Atom A) :
    ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1 := h.2.2 a ha α

/-- For `a ≠ ⊥`, `0 < lam a α β` holds iff `β.1 ≤ f a α`. -/
theorem IsDistributionFunction.pos_iff_le {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam)
    {a : A} (ha : a ≠ ⊥) (α β : Atom A) : 0 < lam a α β ↔ β.1 ≤ f a α := by
  rw [lt_iff_le_and_ne, and_iff_right (h.nonneg a α β), ne_comm, Ne, h.eq_zero_iff ha α β, not_not]

/-- For `a ≠ ⊥`, summing `lam a α β` across all atoms of `A` equals `1`. -/
theorem IsDistributionFunction.sum_all_atoms_eq_one {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam)
    {a : A} (ha : a ≠ ⊥) (α : Atom A) : ∑ β ∈ BooleanAlgebra.atomsBelow (⊤ : A), lam a α β = 1 := by
  rw [← Finset.sum_subset (BooleanAlgebra.atomsBelow_le_atomsBelow_iff.mpr le_top) (fun β _ hnot ↦
    h.eq_zero_of_not_le ha (BooleanAlgebra.mem_atomsBelow.not.mp hnot))]
  exact h.sum_atomsBelow_eq_one ha α

/-- When `f a α = β.1` for `a ≠ ⊥`, any distribution function `lam` for `f` assigns `1` to `β`. -/
theorem IsDistributionFunction.eq_one_of_eq_atom {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam)
    {a : A} (ha : a ≠ ⊥) {α β : Atom A} (hf : f a α = β.1) : lam a α β = 1 := by
  have hsum := h.sum_atomsBelow_eq_one ha α
  rwa [hf, atomsBelow_coe_atom, Finset.sum_singleton] at hsum

/-- Any selection function admitting a distribution function satisfies `IsNormalSelection`. -/
theorem IsDistributionFunction.isNormalSelection {f : SelectionFunction A}
    {lam : DistributionFunction A} (h : IsDistributionFunction f lam) : IsNormalSelection f := by
  rw [isNormalSelection_iff]; intro a ha α hbot
  have hsum := h.sum_atomsBelow_eq_one ha α
  rw [hbot, BooleanAlgebra.atomsBelow_bot, Finset.sum_empty] at hsum; exact zero_ne_one hsum

/-- Obstructions to `IsTotalDistributionFunction` when `f a α = ⊥` (in particular under emptiness
or identity on any nontrivial finite Boolean algebra). -/
theorem not_exists_isTotalDistributionFunction_of_exists_eq_bot {f : SelectionFunction A}
    (hbot : ∃ (a : A) (α : Atom A), f a α = ⊥) :
    ¬ ∃ lam : DistributionFunction A, IsTotalDistributionFunction f lam := by
  rintro ⟨lam, hlam⟩; obtain ⟨a, α, haα⟩ := hbot; exact hlam.forall_ne_bot a α haα
theorem not_exists_isTotalDistributionFunction_of_isEmptySelection [Nontrivial A]
    {f : SelectionFunction A} (hf : IsEmptySelection f) :
    ¬ ∃ lam : DistributionFunction A, IsTotalDistributionFunction f lam := by
  obtain ⟨α, -⟩ := ne_bot_iff_exists_atom_le.mp (top_ne_bot (α := A))
  exact not_exists_isTotalDistributionFunction_of_exists_eq_bot ⟨⊥, α, isEmptySelection_iff.mp hf α⟩
theorem not_exists_isTotalDistributionFunction_of_isIdentitySelection [Nontrivial A]
    {f : SelectionFunction A} (hf : IsIdentitySelection f) :
    ¬ ∃ lam : DistributionFunction A, IsTotalDistributionFunction f lam :=
  not_exists_isTotalDistributionFunction_of_isEmptySelection hf.isEmptySelection

/-- Concrete witness on `Set Bool`: `stalnakerWitnessBool` satisfies Stalnaker's axioms, normality,
and emptiness alongside `uniformBooleanProb (Set Bool)`, yet admits no
`IsTotalDistributionFunction`. -/
theorem not_exists_totalDistributionFunction_stalnakerWitnessBool :
    IsStalnakerSelection stalnakerWitnessBool ∧ IsNormalSelection stalnakerWitnessBool ∧
      IsEmptySelection stalnakerWitnessBool ∧
      IsPositiveBooleanProb (uniformBooleanProb (Set Bool)) ∧
      ¬ ∃ lam : DistributionFunction (Set Bool),
        IsTotalDistributionFunction stalnakerWitnessBool lam := by
  obtain ⟨hstal, hnorm, hemp⟩ := stalnakerWitnessBool_isStalnakerSelection
  exact ⟨hstal, hnorm, hemp, isPositiveBooleanProb_uniformBooleanProb,
    not_exists_isTotalDistributionFunction_of_isEmptySelection hemp⟩

/-- Gärdenfors's canonical uniform distribution function for `f`, dividing unit mass equally among
atoms below `f a α` (and `0` outside `f a α`, avoiding division by zero when `f a α = ⊥`). -/
noncomputable def uniformDist (f : SelectionFunction A) (a : A) (α β : Atom A) : ℝ := by
  classical exact if β.1 ≤ f a α then 1 / ((BooleanAlgebra.atomsBelow (f a α)).card : ℝ) else 0
theorem uniformDist_def (f : SelectionFunction A) (a : A) (α β : Atom A)
    [Decidable (β.1 ≤ f a α)] :
    uniformDist f a α β =
      if β.1 ≤ f a α then 1 / ((BooleanAlgebra.atomsBelow (f a α)).card : ℝ) else 0 := by
  have h : uniformDist f a α β =
      @ite ℝ (β.1 ≤ f a α) (Classical.propDecidable _)
        (1 / ((BooleanAlgebra.atomsBelow (f a α)).card : ℝ)) 0 := by rfl
  rw [h]; congr 1
theorem uniformDist_of_le {f : SelectionFunction A} {a : A} {α β : Atom A} (h : β.1 ≤ f a α) :
    uniformDist f a α β = 1 / ((BooleanAlgebra.atomsBelow (f a α)).card : ℝ) := by
  classical rw [uniformDist_def, ite_eq_left_iff]; exact fun hn ↦ False.elim (hn h)
theorem uniformDist_of_not_le {f : SelectionFunction A} {a : A} {α β : Atom A}
    (h : ¬ β.1 ≤ f a α) : uniformDist f a α β = 0 := by
  classical rw [uniformDist_def, ite_eq_right_iff]; exact fun hle ↦ False.elim (h hle)
theorem uniformDist_mem_Icc (f : SelectionFunction A) (a : A) (α β : Atom A) :
    uniformDist f a α β ∈ Set.Icc 0 1 := by
  classical
  by_cases h : β.1 ≤ f a α
  · rw [uniformDist_of_le h]
    have hcard : (1 : ℝ) ≤ ((BooleanAlgebra.atomsBelow (f a α)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨β, BooleanAlgebra.mem_atomsBelow.mpr h⟩
    exact ⟨by positivity, div_le_one_of_le₀ hcard (by positivity)⟩
  · rw [uniformDist_of_not_le h]; exact ⟨le_rfl, zero_le_one⟩

private lemma uniformDist_support_and_sum {f : SelectionFunction A} {a : A} {α : Atom A}
    (hne : f a α ≠ ⊥) :
    (∀ β : Atom A, uniformDist f a α β = 0 ↔ ¬ β.1 ≤ f a α) ∧
      ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), uniformDist f a α β = 1 := by
  have hpos : (0 : ℝ) < ((BooleanAlgebra.atomsBelow (f a α)).card : ℝ) :=
    Nat.cast_pos.mpr (card_atomsBelow_pos_iff.mpr hne)
  refine ⟨fun β ↦ ?_, ?_⟩
  · classical
    by_cases h : β.1 ≤ f a α
    · rw [uniformDist_of_le h]
      exact ⟨fun hz ↦ False.elim ((one_div_ne_zero hpos.ne') hz), fun hn ↦ False.elim (hn h)⟩
    · rw [uniformDist_of_not_le h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [Finset.sum_congr rfl fun β hβ ↦ uniformDist_of_le (BooleanAlgebra.mem_atomsBelow.mp hβ),
      Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hpos.ne']

/-- `uniformDist f` satisfies `IsDistributionFunction` under normality (and
`IsTotalDistributionFunction` when `f` is everywhere non-bottom), yielding exact existence criteria
for both classes of distribution functions. -/
theorem isDistributionFunction_uniformDist {f : SelectionFunction A} (hf : IsNormalSelection f) :
    IsDistributionFunction f (uniformDist f) :=
  ⟨uniformDist_mem_Icc f,
    fun a ha α ↦ (uniformDist_support_and_sum (isNormalSelection_iff.mp hf a ha α)).1,
    fun a ha α ↦ (uniformDist_support_and_sum (isNormalSelection_iff.mp hf a ha α)).2⟩
theorem isTotalDistributionFunction_uniformDist {f : SelectionFunction A}
    (hf : ∀ (a : A) (α : Atom A), f a α ≠ ⊥) :
    IsTotalDistributionFunction f (uniformDist f) :=
  ⟨uniformDist_mem_Icc f, fun a α ↦ (uniformDist_support_and_sum (hf a α)).1,
    fun a α ↦ (uniformDist_support_and_sum (hf a α)).2⟩
theorem exists_isDistributionFunction_iff_isNormalSelection {f : SelectionFunction A} :
    (∃ lam : DistributionFunction A, IsDistributionFunction f lam) ↔ IsNormalSelection f :=
  ⟨fun ⟨_, hlam⟩ ↦ hlam.isNormalSelection,
    fun hf ↦ ⟨uniformDist f, isDistributionFunction_uniformDist hf⟩⟩
theorem exists_isTotalDistributionFunction_iff_forall_ne_bot {f : SelectionFunction A} :
    (∃ lam : DistributionFunction A, IsTotalDistributionFunction f lam) ↔
      ∀ (a : A) (α : Atom A), f a α ≠ ⊥ :=
  ⟨fun ⟨_, hlam⟩ ↦ hlam.forall_ne_bot,
    fun hf ↦ ⟨uniformDist f, isTotalDistributionFunction_uniformDist hf⟩⟩

end DistributionFunctions

/-! ### Imaged atomic distributions, imaged probabilities, and conditionalization -/

section ImagedProbability

section GeneralBayesDist
variable {A : Type*} [BooleanAlgebra A]

/-- The full-antecedent selection function `(a, α) ↦ a` selecting all `a`-worlds. -/
def allWorldsSelection : SelectionFunction A := fun a _ ↦ a
@[simp, grind =]
theorem allWorldsSelection_apply (a : A) (α : Atom A) : allWorldsSelection a α = a := by rfl
theorem isVariablyStrictSelection_allWorldsSelection :
    IsVariablyStrictSelection (allWorldsSelection : SelectionFunction A) :=
  isVariablyStrictSelection_iff.mpr
    ⟨isIdentitySelection_iff.mpr fun _ _ ↦ le_rfl,
      isWellOrderedSelection_iff.mpr fun _ _ _ hab hba ↦ le_antisymm hab hba,
      isNestedSelection_iff.mpr fun _ _ _ ↦ Or.inr (Or.inr rfl)⟩

/-- Proportional distribution function `bayesDist P`, assigning weight `P β.1 / P a` to atoms `β`
below `a` and `0` otherwise (in particular `0` when `a = ⊥`, guarding division by `P ⊥ = 0`). -/
noncomputable def bayesDist (P : A → ℝ) (a : A) (_α β : Atom A) : ℝ := by
  classical exact if β.1 ≤ a then P β.1 / P a else 0
theorem bayesDist_def (P : A → ℝ) (a : A) (α β : Atom A) [Decidable (β.1 ≤ a)] :
    bayesDist P a α β = if β.1 ≤ a then P β.1 / P a else 0 := by
  have h : bayesDist P a α β =
      @ite ℝ (β.1 ≤ a) (Classical.propDecidable _) (P β.1 / P a) 0 := by rfl
  rw [h]; congr 1
theorem bayesDist_of_le (P : A → ℝ) {a : A} (α : Atom A) {β : Atom A} (h : β.1 ≤ a) :
    bayesDist P a α β = P β.1 / P a := by
  classical rw [bayesDist_def, ite_eq_left_iff]; exact fun hn ↦ False.elim (hn h)
theorem bayesDist_of_not_le (P : A → ℝ) {a : A} (α : Atom A) {β : Atom A} (h : ¬ β.1 ≤ a) :
    bayesDist P a α β = 0 := by
  classical rw [bayesDist_def, ite_eq_right_iff]; exact fun hle ↦ False.elim (h hle)
end GeneralBayesDist

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- The $\lambda$-imaged atomic probability `P^λ_a(β)` of `β : Atom A` upon updating `P` by `a`
along `f` and `lam`, summing `lam a α β * P α.1` over source atoms `α` with `β.1 ≤ f a α`. -/
noncomputable def imagedAtomProb (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a : A) (β : Atom A) : ℝ := by
  classical
  exact ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ β.1 ≤ f a α), lam a α β * P α.1
theorem imagedAtomProb_def (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a : A) (β : Atom A) [DecidablePred fun α : Atom A ↦ β.1 ≤ f a α] :
    imagedAtomProb f lam P a β =
      ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ β.1 ≤ f a α),
        lam a α β * P α.1 := by
  have h : imagedAtomProb f lam P a β =
      ∑ α ∈ @Finset.filter (Atom A) (fun α ↦ β.1 ≤ f a α) (Classical.decPred _)
        (BooleanAlgebra.atomsBelow (⊤ : A)), lam a α β * P α.1 := by rfl
  rw [h]; congr 1
  exact @Finset.filter_congr_decidable (Atom A) (BooleanAlgebra.atomsBelow (⊤ : A))
    (fun α ↦ β.1 ≤ f a α) (Classical.decPred _) _
theorem imagedAtomProb_nonneg {f : SelectionFunction A} {lam : DistributionFunction A}
    {a : A} {β : Atom A} (hlam : ∀ α : Atom A, 0 ≤ lam a α β)
    {P : A → ℝ} (hP : ∀ α : Atom A, 0 ≤ P α.1) : 0 ≤ imagedAtomProb f lam P a β := by
  classical rw [imagedAtomProb_def]; exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (hlam α) (hP α)

/-- When `IsDistributionFunction f lam` and `a ≠ ⊥`, the filter in `imagedAtomProb` drops. -/
theorem imagedAtomProb_eq_sum_all_atoms {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) (P : A → ℝ) {a : A} (ha : a ≠ ⊥) (β : Atom A) :
    imagedAtomProb f lam P a β =
      ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), lam a α β * P α.1 := by
  classical
  rw [imagedAtomProb_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_
  rw [hlam.eq_zero_of_not_le ha (fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hα, hle⟩)), zero_mul]

/-- The $\lambda$-updated probability valuation `P^λ_a(b)` on events `b : A`. -/
noncomputable def imagedProb (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a b : A) : ℝ :=
  ∑ β ∈ BooleanAlgebra.atomsBelow b, imagedAtomProb f lam P a β
lemma imagedProb_def (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a b : A) :
    imagedProb f lam P a b =
      ∑ β ∈ BooleanAlgebra.atomsBelow b, imagedAtomProb f lam P a β := by rfl
theorem imagedProb_eq_probOfAtomWeights (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a : A) :
    imagedProb f lam P a = probOfAtomWeights (imagedAtomProb f lam P a) := by
  ext b; rw [imagedProb_def, probOfAtomWeights_def]
@[simp, grind =] theorem imagedProb_bot (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a : A) : imagedProb f lam P a ⊥ = 0 := by
  rw [imagedProb_eq_probOfAtomWeights, probOfAtomWeights_bot]
@[simp, grind =] theorem imagedProb_atom (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a : A) (β : Atom A) :
    imagedProb f lam P a β.1 = imagedAtomProb f lam P a β := by
  rw [imagedProb_eq_probOfAtomWeights, probOfAtomWeights_atom]
theorem imagedProb_sup_disjoint (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a : A) {b c : A} (hbc : Disjoint b c) :
    imagedProb f lam P a (b ⊔ c) = imagedProb f lam P a b + imagedProb f lam P a c := by
  simp_rw [imagedProb_eq_probOfAtomWeights]; exact probOfAtomWeights_sup_disjoint _ hbc

/-- Explicit double-sum formula `\eqref{def:improb}` for `imagedProb f lam P a b`. -/
theorem imagedProb_eq_double_sum (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a b : A) [∀ β : Atom A, DecidablePred fun α : Atom A ↦ β.1 ≤ f a α] :
    imagedProb f lam P a b =
      ∑ β ∈ BooleanAlgebra.atomsBelow b,
        ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ β.1 ≤ f a α),
          lam a α β * P α.1 := by
  rw [imagedProb_def]
  exact Finset.sum_congr rfl fun β _ ↦ imagedAtomProb_def f lam P a β

/-- Fubini swap identity: `imagedProb f lam P a b` sums `(∑ β ∈ atomsBelow (f a α ⊓ b), lam a α β)
* P α.1` across all source atoms `α`. -/
theorem imagedProb_eq_sum_source_atoms (f : SelectionFunction A) (lam : DistributionFunction A)
    (P : A → ℝ) (a b : A) :
    imagedProb f lam P a b =
      ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A),
        (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ b), lam a α β) * P α.1 := by
  classical
  calc
    imagedProb f lam P a b
      = ∑ β ∈ BooleanAlgebra.atomsBelow b, ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A),
          if β.1 ≤ f a α then lam a α β * P α.1 else 0 := by
        rw [imagedProb_eq_double_sum]
        exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_filter _ _
    _ = ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), ∑ β ∈ BooleanAlgebra.atomsBelow b,
          if β.1 ≤ f a α then lam a α β * P α.1 else 0 := Finset.sum_comm
    _ = ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A),
          (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ b), lam a α β) * P α.1 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hfilt : (BooleanAlgebra.atomsBelow b).filter (fun β ↦ β.1 ≤ f a α) =
            BooleanAlgebra.atomsBelow (f a α ⊓ b) := by ext β; simp [and_comm]
        rw [← Finset.sum_filter, hfilt, Finset.sum_mul]

/-- Normalization `imagedProb f lam P a ⊤ = 1` for `a ≠ ⊥`. -/
theorem imagedProb_top {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) :
    imagedProb f lam P a ⊤ = 1 := by
  rw [imagedProb_eq_sum_source_atoms, Finset.sum_congr rfl fun α _ ↦ by
    rw [inf_top_eq, hlam.sum_atomsBelow_eq_one ha α, one_mul],
    isBooleanProbMeasure_sum_atoms_eq_one hP]

/-- Under `IsIdentitySelection f`, all probability mass shifts into `a`, so `P^λ_a(a) = 1`. -/
theorem imagedProb_self_eq_one {f : SelectionFunction A} (hid : IsIdentitySelection f)
    {lam : DistributionFunction A} (hlam : IsDistributionFunction f lam)
    {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) :
    imagedProb f lam P a a = 1 := by
  rw [imagedProb_eq_sum_source_atoms, Finset.sum_congr rfl fun α _ ↦ by
    rw [inf_eq_left.mpr (isIdentitySelection_iff.mp hid a α),
      hlam.sum_atomsBelow_eq_one ha α, one_mul], isBooleanProbMeasure_sum_atoms_eq_one hP]

/-- For any Boolean probability measure `P`, distribution function `lam` for `f`, and `a ≠ ⊥`,
`imagedProb f lam P a` is a Boolean probability measure. -/
theorem isBooleanProbMeasure_imagedProb {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) :
    MeasureTheory.IsBooleanProbMeasure (imagedProb f lam P a) := by
  rw [imagedProb_eq_probOfAtomWeights]
  refine isBooleanProbMeasure_probOfAtomWeights
    (fun β ↦ imagedAtomProb_nonneg (fun α ↦ hlam.nonneg a α β) (fun α ↦ hP.nonneg α.1)) ?_
  rw [← probOfAtomWeights_top, ← imagedProb_eq_probOfAtomWeights]; exact imagedProb_top hlam hP ha

/-- Under `IsTotalDistributionFunction f lam`, `imagedProb f lam P a` is a Boolean probability
measure for every `a : A` (including `a = ⊥`). -/
theorem isBooleanProbMeasure_imagedProb_of_isTotalDistributionFunction {f : SelectionFunction A}
    {lam : DistributionFunction A} (hlam : IsTotalDistributionFunction f lam)
    {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    MeasureTheory.IsBooleanProbMeasure (imagedProb f lam P a) := by
  rw [imagedProb_eq_probOfAtomWeights]
  refine isBooleanProbMeasure_probOfAtomWeights
    (fun β ↦ imagedAtomProb_nonneg (fun α ↦ (hlam.1 a α β).1) (fun α ↦ hP.nonneg α.1)) ?_
  rw [← probOfAtomWeights_top, ← imagedProb_eq_probOfAtomWeights, imagedProb_eq_sum_source_atoms,
    Finset.sum_congr rfl fun α _ ↦ by rw [inf_top_eq, hlam.2.2 a α, one_mul],
    isBooleanProbMeasure_sum_atoms_eq_one hP]

/-- Gärdenfors general imaging `imagedProb f (uniformDist f) P a` is a Boolean probability measure
for any normal selection function `f` and `a ≠ ⊥`. -/
theorem isBooleanProbMeasure_imagedProb_uniformDist {f : SelectionFunction A}
    (hf : IsNormalSelection f) {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P)
    {a : A} (ha : a ≠ ⊥) :
    MeasureTheory.IsBooleanProbMeasure (imagedProb f (uniformDist f) P a) :=
  isBooleanProbMeasure_imagedProb (isDistributionFunction_uniformDist hf) hP ha

/-- For any positive probability `P`, `bayesDist P` is a distribution function for
`allWorldsSelection`. -/
theorem isDistributionFunction_bayesDist {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    IsDistributionFunction allWorldsSelection (bayesDist P) := by
  refine ⟨fun a α β ↦ ?_, fun a ha α β ↦ ?_, fun a ha α ↦ ?_⟩
  · classical
    by_cases h : β.1 ≤ a
    · rw [bayesDist_of_le P α h]
      have hPa : 0 < P a := hP.pos_of_ne_bot fun hbot ↦ atom_not_le_bot β (hbot ▸ h)
      exact ⟨div_nonneg (hP.isBooleanProbMeasure.nonneg β.1) hPa.le,
        div_le_one_of_le₀ (hP.isBooleanProbMeasure.mono h) hPa.le⟩
    · rw [bayesDist_of_not_le P α h]; exact ⟨le_rfl, zero_le_one⟩
  · simp only [allWorldsSelection_apply]; classical
    by_cases h : β.1 ≤ a
    · rw [bayesDist_of_le P α h]
      have hne : P β.1 / P a ≠ 0 := div_ne_zero (hP.atom_pos β).ne' (hP.pos_of_ne_bot ha).ne'
      exact ⟨fun hz ↦ False.elim (hne hz), fun hn ↦ False.elim (hn h)⟩
    · rw [bayesDist_of_not_le P α h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · simp only [allWorldsSelection_apply]
    rw [Finset.sum_congr rfl fun β hβ ↦
        (bayesDist_of_le P α (BooleanAlgebra.mem_atomsBelow.mp hβ)).trans (div_eq_mul_inv _ _),
      ← Finset.sum_mul, ← isBooleanProbMeasure_eq_sum_atomsBelow hP.isBooleanProbMeasure a,
      mul_inv_cancel₀ (hP.pos_of_ne_bot ha).ne']

/-- Bayesian conditionalization `P (a ⊓ b) / P a` is realized as the $\lambda$-updated probability
`imagedProb allWorldsSelection (bayesDist P) P a b` for every `a ≠ ⊥`. -/
theorem imagedProb_bayesDist_eq_div {P : A → ℝ} (hP : IsPositiveBooleanProb P)
    {a : A} (ha : a ≠ ⊥) (b : A) :
    imagedProb allWorldsSelection (bayesDist P) P a b = P (a ⊓ b) / P a := by
  have hPa : P a ≠ 0 := (hP.pos_of_ne_bot ha).ne'
  rw [eq_div_iff hPa, imagedProb_eq_sum_source_atoms, Finset.sum_mul]
  have hterm : ∀ α : Atom A,
      (∑ β ∈ BooleanAlgebra.atomsBelow (allWorldsSelection a α ⊓ b), bayesDist P a α β) *
          P α.1 * P a = P (a ⊓ b) * P α.1 := by
    intro α; simp only [allWorldsSelection_apply]
    have hmul : (∑ β ∈ BooleanAlgebra.atomsBelow (a ⊓ b), bayesDist P a α β) * P α.1 * P a =
        (∑ β ∈ BooleanAlgebra.atomsBelow (a ⊓ b), bayesDist P a α β * P a) * P α.1 := by
      rw [← Finset.sum_mul]; ring
    rw [hmul, Finset.sum_congr rfl fun β hβ ↦ by
      rw [bayesDist_of_le P α ((BooleanAlgebra.mem_atomsBelow.mp hβ).trans inf_le_left),
        div_mul_cancel₀ _ hPa],
      ← isBooleanProbMeasure_eq_sum_atomsBelow hP.isBooleanProbMeasure (a ⊓ b)]
  simp_rw [hterm, ← Finset.mul_sum,
    isBooleanProbMeasure_sum_atoms_eq_one hP.isBooleanProbMeasure, mul_one]

end ImagedProbability

/-! ### Exact excess formula and lower bound `P(a ⊳_f b) ≤ P^λ_a(b)` -/

section ConditionalLowerBound

variable {A : Type*} [BooleanAlgebra A] [Finite A]

private lemma imagedProb_sub_prob_selCond_of_sum {f : SelectionFunction A}
    {lam : DistributionFunction A} {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P)
    {a : A} (hsum : ∀ α : Atom A, ∑ β ∈ BooleanAlgebra.atomsBelow (f a α), lam a α β = 1)
    (b : A) :
    imagedProb f lam P a b - P (selCond f a b) =
      ∑ α ∈ BooleanAlgebra.atomsBelow (selCond f a b)ᶜ,
        (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ b), lam a α β) * P α.1 := by
  classical
  have hpart : BooleanAlgebra.atomsBelow (⊤ : A) =
      BooleanAlgebra.atomsBelow (selCond f a b) ∪
        BooleanAlgebra.atomsBelow (selCond f a b)ᶜ := by
    rw [← BooleanAlgebra.atomsBelow_sup, sup_compl_eq_top]
  have hdisj : Disjoint (BooleanAlgebra.atomsBelow (selCond f a b))
      (BooleanAlgebra.atomsBelow (selCond f a b)ᶜ) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← BooleanAlgebra.atomsBelow_inf, inf_compl_eq_bot,
      BooleanAlgebra.atomsBelow_bot]
  have hleft : ∑ α ∈ BooleanAlgebra.atomsBelow (selCond f a b),
      (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ b), lam a α β) * P α.1 = P (selCond f a b) := by
    rw [isBooleanProbMeasure_eq_sum_atomsBelow hP (selCond f a b)]
    exact Finset.sum_congr rfl fun α hα ↦ by
      rw [inf_eq_left.mpr ((mem_atomsBelow_selCond_iff f a b α).mp hα), hsum α, one_mul]
  rw [imagedProb_eq_sum_source_atoms, hpart, Finset.sum_union hdisj, hleft, add_sub_cancel_left]

/-- Exact excess formula: for `a ≠ ⊥`, `imagedProb f lam P a b - P (selCond f a b)` equals the mass
transferred into `f a α ⊓ b` from worlds `α` below `(selCond f a b)ᶜ` (`¬ f a α ≤ b`). -/
theorem imagedProb_sub_prob_selCond {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) (b : A) :
    imagedProb f lam P a b - P (selCond f a b) =
      ∑ α ∈ BooleanAlgebra.atomsBelow (selCond f a b)ᶜ,
        (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ b), lam a α β) * P α.1 :=
  imagedProb_sub_prob_selCond_of_sum hP (hlam.sum_atomsBelow_eq_one ha) b

/-- Conditional probability lower bound: `P (selCond f a b) ≤ imagedProb f lam P a b` for
`a ≠ ⊥`. -/
theorem prob_selCond_le_imagedProb {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) (b : A) :
    P (selCond f a b) ≤ imagedProb f lam P a b := by
  have hdiff := imagedProb_sub_prob_selCond hlam hP ha b
  have hnn := Finset.sum_nonneg (s := BooleanAlgebra.atomsBelow (selCond f a b)ᶜ) fun α _ ↦
    mul_nonneg (Finset.sum_nonneg (s := BooleanAlgebra.atomsBelow (f a α ⊓ b))
      fun β _ ↦ hlam.nonneg a α β) (hP.nonneg α.1)
  linarith

/-- Under `IsTotalDistributionFunction f lam`, `P (selCond f a b) ≤ imagedProb f lam P a b` holds
for all `a, b : A` (including `a = ⊥`). -/
theorem prob_selCond_le_imagedProb_of_isTotalDistributionFunction {f : SelectionFunction A}
    {lam : DistributionFunction A} (hlam : IsTotalDistributionFunction f lam)
    {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (selCond f a b) ≤ imagedProb f lam P a b := by
  have hdiff := imagedProb_sub_prob_selCond_of_sum hP (hlam.2.2 a) b
  have hnn := Finset.sum_nonneg (s := BooleanAlgebra.atomsBelow (selCond f a b)ᶜ) fun α _ ↦
    mul_nonneg (Finset.sum_nonneg (s := BooleanAlgebra.atomsBelow (f a α ⊓ b))
      fun β _ ↦ (hlam.1 a α β).1) (hP.nonneg α.1)
  linarith

/-- Specialization of the conditional lower bound to Gärdenfors general imaging `uniformDist f`. -/
theorem prob_selCond_le_imagedProb_uniformDist {f : SelectionFunction A} (hf : IsNormalSelection f)
    {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) (b : A) :
    P (selCond f a b) ≤ imagedProb f (uniformDist f) P a b :=
  prob_selCond_le_imagedProb (isDistributionFunction_uniformDist hf) hP ha b

end ConditionalLowerBound

/-! ### Uniqueness characterizations of `P(a ⊳_f b) = P^λ_a(b)` and `a = ⊥` counterexample -/

section MainUniquenessTheorem

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- Uniqueness constraint restricted to nonzero antecedents `a ≠ ⊥`. -/
def IsUniqueOnNonbotSelection (f : SelectionFunction A) : Prop :=
  ∀ a : A, a ≠ ⊥ → ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card ≤ 1
lemma isUniqueOnNonbotSelection_def (f : SelectionFunction A) :
    IsUniqueOnNonbotSelection f =
      (∀ a : A, a ≠ ⊥ → ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card ≤ 1) := by rfl
@[simp, grind =] theorem isUniqueOnNonbotSelection_iff {f : SelectionFunction A} :
    IsUniqueOnNonbotSelection f ↔
      ∀ a : A, a ≠ ⊥ → ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card ≤ 1 := by rfl

theorem IsUniqueSelection.isUniqueOnNonbotSelection {f : SelectionFunction A}
    (hf : IsUniqueSelection f) : IsUniqueOnNonbotSelection f :=
  fun a _ α ↦ isUniqueSelection_iff.mp hf a α

/-- Equivalences relating `IsUniqueOnNonbotSelection` to `IsUniqueSelection` and atomicity. -/
theorem isUniqueSelection_iff_isUniqueOnNonbotSelection_and_bot {f : SelectionFunction A} :
    IsUniqueSelection f ↔ IsUniqueOnNonbotSelection f ∧
      ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f ⊥ α)).card ≤ 1 := by
  refine ⟨fun hu ↦ ⟨hu.isUniqueOnNonbotSelection, isUniqueSelection_iff.mp hu ⊥⟩,
    fun ⟨hnb, hbot⟩ ↦ isUniqueSelection_iff.mpr fun a α ↦ ?_⟩
  by_cases ha : a = ⊥; exacts [ha ▸ hbot α, hnb a ha α]
theorem isUniqueOnNonbotSelection_iff_isUniqueSelection_of_isEmptySelection
    {f : SelectionFunction A} (hemp : IsEmptySelection f) :
    IsUniqueOnNonbotSelection f ↔ IsUniqueSelection f := by
  rw [isUniqueSelection_iff_isUniqueOnNonbotSelection_and_bot]
  refine ⟨fun hnb ↦ ⟨hnb, fun α ↦ ?_⟩, fun h ↦ h.1⟩
  rw [isEmptySelection_iff.mp hemp α, BooleanAlgebra.atomsBelow_bot, Finset.card_empty]
  exact Nat.zero_le 1
theorem isUniqueOnNonbotSelection_iff_isUniqueSelection_of_isIdentitySelection
    {f : SelectionFunction A} (hid : IsIdentitySelection f) :
    IsUniqueOnNonbotSelection f ↔ IsUniqueSelection f :=
  isUniqueOnNonbotSelection_iff_isUniqueSelection_of_isEmptySelection hid.isEmptySelection
theorem isUniqueOnNonbotSelection_iff_isAtom_of_isNormalSelection {f : SelectionFunction A}
    (hn : IsNormalSelection f) :
    IsUniqueOnNonbotSelection f ↔ ∀ a : A, a ≠ ⊥ → ∀ α : Atom A, IsAtom (f a α) := by
  simp_rw [isUniqueOnNonbotSelection_iff, card_atomsBelow_le_one_iff_eq_bot_or_isAtom]
  exact ⟨fun h a ha α ↦ (h a ha α).resolve_left (isNormalSelection_iff.mp hn a ha α),
    fun h a ha α ↦ Or.inr (h a ha α)⟩
theorem isUniqueOnNonbotSelection_iff_card_eq_one_of_isNormalSelection {f : SelectionFunction A}
    (hn : IsNormalSelection f) :
    IsUniqueOnNonbotSelection f ↔
      ∀ a : A, a ≠ ⊥ → ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1 := by
  rw [isUniqueOnNonbotSelection_iff_isAtom_of_isNormalSelection hn]
  simp_rw [card_atomsBelow_eq_one_iff_isAtom]

/-- Under uniqueness on `a ≠ ⊥`, any distribution function for `f` is uniquely `{0, 1}`-valued on
`a ≠ ⊥`. -/
theorem IsDistributionFunction.eq_of_isUniqueOnNonbotSelection {f : SelectionFunction A}
    (hu : IsUniqueOnNonbotSelection f) {lam₁ lam₂ : DistributionFunction A}
    (h₁ : IsDistributionFunction f lam₁) (h₂ : IsDistributionFunction f lam₂)
    {a : A} (ha : a ≠ ⊥) (α β : Atom A) : lam₁ a α β = lam₂ a α β := by
  have hatom : IsAtom (f a α) :=
    (isUniqueOnNonbotSelection_iff_isAtom_of_isNormalSelection h₁.isNormalSelection).mp hu a ha α
  classical
  by_cases hle : β.1 ≤ f a α
  · have heq : f a α = β.1 := ((hatom.le_iff_eq β.2.ne_bot).mp hle).symm
    rw [h₁.eq_one_of_eq_atom ha heq, h₂.eq_one_of_eq_atom ha heq]
  · rw [h₁.eq_zero_of_not_le ha hle, h₂.eq_zero_of_not_le ha hle]

/-- Under uniqueness on `a ≠ ⊥`, `imagedAtomProb f lam P a β` reduces to Lewis's standard imaging
sum over source atoms `α` with `f a α = β.1`. -/
theorem imagedAtomProb_eq_sum_unique {f : SelectionFunction A} (hu : IsUniqueOnNonbotSelection f)
    {lam : DistributionFunction A} (hlam : IsDistributionFunction f lam) (P : A → ℝ)
    {a : A} (ha : a ≠ ⊥) (β : Atom A) [DecidablePred fun α : Atom A ↦ f a α = β.1] :
    imagedAtomProb f lam P a β =
      ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ f a α = β.1), P α.1 := by
  let _ : DecidablePred (fun α : Atom A ↦ β.1 ≤ f a α) := Classical.decPred _
  rw [imagedAtomProb_def, Finset.filter_congr (q := fun α ↦ f a α = β.1) fun α _ ↦ by
    have hatom : IsAtom (f a α) :=
      (isUniqueOnNonbotSelection_iff_isAtom_of_isNormalSelection hlam.isNormalSelection).mp
        hu a ha α
    exact ⟨fun hle ↦ ((hatom.le_iff_eq β.2.ne_bot).mp hle).symm, fun heq ↦ heq.ge⟩]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [hlam.eq_one_of_eq_atom ha (Finset.mem_filter.mp hα).2, one_mul]

/-- Under uniqueness on `a ≠ ⊥`, `imagedProb f lam P a` is independent of `lam`. -/
theorem imagedProb_congr_of_isUniqueOnNonbotSelection {f : SelectionFunction A}
    (hu : IsUniqueOnNonbotSelection f) {lam₁ lam₂ : DistributionFunction A}
    (h₁ : IsDistributionFunction f lam₁) (h₂ : IsDistributionFunction f lam₂)
    (P : A → ℝ) {a : A} (ha : a ≠ ⊥) (b : A) :
    imagedProb f lam₁ P a b = imagedProb f lam₂ P a b := by
  simp only [imagedProb_eq_sum_source_atoms]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun β _ ↦ h₁.eq_of_isUniqueOnNonbotSelection hu h₂ ha α β

/-- Sufficiency of uniqueness on `a ≠ ⊥` for `P (selCond f a b) = imagedProb f lam P a b`. -/
theorem prob_selCond_eq_imagedProb_of_isUniqueOnNonbotSelection {f : SelectionFunction A}
    (hu : IsUniqueOnNonbotSelection f) {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) (b : A) :
    P (selCond f a b) = imagedProb f lam P a b := by
  have hdiff := imagedProb_sub_prob_selCond hlam hP ha b
  have hzero : ∑ α ∈ BooleanAlgebra.atomsBelow (selCond f a b)ᶜ,
      (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ b), lam a α β) * P α.1 = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hnle : ¬ f a α ≤ b := by
      rw [BooleanAlgebra.mem_atomsBelow, atom_le_compl_iff, atom_le_selCond_iff] at hα; exact hα
    have hatom : IsAtom (f a α) :=
      (isUniqueOnNonbotSelection_iff_isAtom_of_isNormalSelection hlam.isNormalSelection).mp
        hu a ha α
    rw [(hatom.not_le_iff_disjoint.mp hnle).eq_bot, BooleanAlgebra.atomsBelow_bot,
      Finset.sum_empty, zero_mul]
  linarith

/-- Sufficiency of full uniqueness `IsUniqueSelection f` for `P (selCond f a b) = imagedProb`. -/
theorem prob_selCond_eq_imagedProb_of_isUniqueSelection {f : SelectionFunction A}
    (hu : IsUniqueSelection f) {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) (b : A) :
    P (selCond f a b) = imagedProb f lam P a b :=
  prob_selCond_eq_imagedProb_of_isUniqueOnNonbotSelection hu.isUniqueOnNonbotSelection hlam hP ha b

/-- Constructive strict inequality under non-uniqueness: whenever `¬ IsUniqueOnNonbotSelection f`,
there exist `a ≠ ⊥` and `b : A` with `P (selCond f a b) < imagedProb f lam P a b`. -/
theorem exists_prob_selCond_lt_imagedProb_of_not_isUniqueOnNonbotSelection
    {f : SelectionFunction A} (hnu : ¬ IsUniqueOnNonbotSelection f)
    {lam : DistributionFunction A} (hlam : IsDistributionFunction f lam)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    ∃ a : A, a ≠ ⊥ ∧ ∃ b : A, P (selCond f a b) < imagedProb f lam P a b := by
  rw [isUniqueOnNonbotSelection_iff] at hnu; push Not at hnu
  obtain ⟨a, ha, α₀, hcard⟩ := hnu
  obtain ⟨β₀, hβ₀_mem⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hβ₀ : β₀.1 ≤ f a α₀ := BooleanAlgebra.mem_atomsBelow.mp hβ₀_mem
  have hnle : ¬ f a α₀ ≤ β₀.1 := fun hle ↦ by
    have hc1 := card_atomsBelow_eq_one_iff_isAtom.mpr (le_antisymm hle hβ₀ ▸ β₀.2); omega
  refine ⟨a, ha, β₀.1, ?_⟩
  have hα₀_mem : α₀ ∈ BooleanAlgebra.atomsBelow (selCond f a β₀.1)ᶜ := by
    rw [BooleanAlgebra.mem_atomsBelow, atom_le_compl_iff, atom_le_selCond_iff]; exact hnle
  have hdiff := imagedProb_sub_prob_selCond hlam hP.isBooleanProbMeasure ha β₀.1
  have hsingle := Finset.single_le_sum
    (f := fun α : Atom A ↦ (∑ β ∈ BooleanAlgebra.atomsBelow (f a α ⊓ β₀.1), lam a α β) * P α.1)
    (fun α _ ↦ mul_nonneg (Finset.sum_nonneg fun β _ ↦ hlam.nonneg a α β)
      (hP.isBooleanProbMeasure.nonneg α.1)) hα₀_mem
  rw [inf_eq_right.mpr hβ₀, atomsBelow_coe_atom, Finset.sum_singleton] at hsingle
  linarith [mul_pos ((hlam.pos_iff_le ha α₀ β₀).mpr hβ₀) (hP.atom_pos α₀)]

/-- **Sharp characterization of conditional/imaging coincidence on nonzero antecedents**:
`P (selCond f a b) = imagedProb f lam P a b` holds for all `a ≠ ⊥` and `b : A` iff
`IsUniqueOnNonbotSelection f`. -/
theorem prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection
    {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsDistributionFunction f lam) {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    (∀ a : A, a ≠ ⊥ → ∀ b : A, P (selCond f a b) = imagedProb f lam P a b) ↔
      IsUniqueOnNonbotSelection f := by
  refine ⟨fun heq ↦ ?_, fun hu a ha b ↦
    prob_selCond_eq_imagedProb_of_isUniqueOnNonbotSelection hu hlam hP.isBooleanProbMeasure ha b⟩
  by_contra hnu
  obtain ⟨a, ha, b, hlt⟩ :=
    exists_prob_selCond_lt_imagedProb_of_not_isUniqueOnNonbotSelection hnu hlam hP
  exact hlt.ne (heq a ha b)

theorem prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection_of_isTotalDistributionFunction
    {f : SelectionFunction A} {lam : DistributionFunction A}
    (hlam : IsTotalDistributionFunction f lam) {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    (∀ a : A, a ≠ ⊥ → ∀ b : A, P (selCond f a b) = imagedProb f lam P a b) ↔
      IsUniqueOnNonbotSelection f :=
  prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection hlam.isDistributionFunction hP

/-- **Full uniqueness equivalence under emptiness or identity**: when `IsEmptySelection f` (in
particular when `IsIdentitySelection f`), `P (selCond f a b) = imagedProb f lam P a b` for all
`a ≠ ⊥` and `b : A` holds iff `IsUniqueSelection f`. -/
theorem prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection
    {f : SelectionFunction A} (hemp : IsEmptySelection f)
    {lam : DistributionFunction A} (hlam : IsDistributionFunction f lam)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    (∀ a : A, a ≠ ⊥ → ∀ b : A, P (selCond f a b) = imagedProb f lam P a b) ↔
      IsUniqueSelection f := by
  rw [prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection hlam hP,
    isUniqueOnNonbotSelection_iff_isUniqueSelection_of_isEmptySelection hemp]
theorem prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isIdentitySelection
    {f : SelectionFunction A} (hid : IsIdentitySelection f)
    {lam : DistributionFunction A} (hlam : IsDistributionFunction f lam)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    (∀ a : A, a ≠ ⊥ → ∀ b : A, P (selCond f a b) = imagedProb f lam P a b) ↔
      IsUniqueSelection f :=
  prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection hid.isEmptySelection hlam hP

/-- Existential $\lambda$-representation equivalences under normality (and emptiness). -/
theorem exists_distributionFunction_prob_selCond_eq_imagedProb_iff
    {f : SelectionFunction A} (hf : IsNormalSelection f)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    (∃ lam : DistributionFunction A, IsDistributionFunction f lam ∧
        ∀ a : A, a ≠ ⊥ → ∀ b : A, P (selCond f a b) = imagedProb f lam P a b) ↔
      IsUniqueOnNonbotSelection f :=
  ⟨fun ⟨_, hlam, heq⟩ ↦ (prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection hlam hP).mp heq,
    fun hu ↦ ⟨uniformDist f, isDistributionFunction_uniformDist hf, fun _ ha b ↦
      prob_selCond_eq_imagedProb_of_isUniqueOnNonbotSelection hu
        (isDistributionFunction_uniformDist hf) hP.isBooleanProbMeasure ha b⟩⟩
theorem exists_distributionFunction_prob_selCond_eq_imagedProb_iff_of_isEmptySelection
    {f : SelectionFunction A} (hf : IsNormalSelection f) (hemp : IsEmptySelection f)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) :
    (∃ lam : DistributionFunction A, IsDistributionFunction f lam ∧
        ∀ a : A, a ≠ ⊥ → ∀ b : A, P (selCond f a b) = imagedProb f lam P a b) ↔
      IsUniqueSelection f := by
  rw [exists_distributionFunction_prob_selCond_eq_imagedProb_iff hf hP,
    isUniqueOnNonbotSelection_iff_isUniqueSelection_of_isEmptySelection hemp]

/-- Selection function on `Set Bool` sending `⊥` to `Set.univ` and every `a ≠ ⊥` to `{true}`. -/
noncomputable def nonEmptyBotUniqueNonbotWitnessBool : SelectionFunction (Set Bool) :=
  fun a _ ↦ by classical exact if a = ⊥ then Set.univ else {true}

/-- Definitional evaluation of `nonEmptyBotUniqueNonbotWitnessBool`. -/
theorem nonEmptyBotUniqueNonbotWitnessBool_apply (a : Set Bool) (α : Atom (Set Bool))
    [Decidable (a = ⊥)] :
    nonEmptyBotUniqueNonbotWitnessBool a α = if a = ⊥ then Set.univ else {true} := by
  have h : nonEmptyBotUniqueNonbotWitnessBool a α =
      @ite (Set Bool) (a = ⊥) (Classical.propDecidable _) Set.univ {true} := by rfl
  rw [h]; congr 1

/-- Boundary counterexample on `Set Bool` when `f ⊥` is unconstrained:
`nonEmptyBotUniqueNonbotWitnessBool` satisfies `IsNormalSelection`, `IsTotalDistributionFunction`,
`IsDistributionFunction`, and `P (selCond f a b) = imagedProb f lam P a b` for all `a ≠ ⊥` under
`uniformBooleanProb (Set Bool)`, yet fails `IsUniqueSelection` at `⊥`. -/
theorem thm1_unconstrained_bot_counterexample :
    let f := nonEmptyBotUniqueNonbotWitnessBool
    let lam := uniformDist f; let P := uniformBooleanProb (Set Bool)
    IsNormalSelection f ∧ IsTotalDistributionFunction f lam ∧ IsDistributionFunction f lam ∧
      IsPositiveBooleanProb P ∧
      (∀ a : Set Bool, a ≠ ⊥ → ∀ b : Set Bool, P (selCond f a b) = imagedProb f lam P a b) ∧
      ¬ IsUniqueSelection f := by
  dsimp only
  have hne_bot_all : ∀ (a : Set Bool) (α : Atom (Set Bool)),
      nonEmptyBotUniqueNonbotWitnessBool a α ≠ ⊥ := by
    intro a α; classical rw [nonEmptyBotUniqueNonbotWitnessBool_apply]
    change (if a = ⊥ then (Set.univ : Set Bool) else {true}) ≠ ∅
    split_ifs; exacts [Set.univ_nonempty.ne_empty, Set.singleton_ne_empty true]
  have htot := isTotalDistributionFunction_uniformDist hne_bot_all
  have hdist := htot.isDistributionFunction
  have hnorm := hdist.isNormalSelection
  have hP : IsPositiveBooleanProb (uniformBooleanProb (Set Bool)) :=
    isPositiveBooleanProb_uniformBooleanProb
  have hunb : IsUniqueOnNonbotSelection nonEmptyBotUniqueNonbotWitnessBool := by
    rw [isUniqueOnNonbotSelection_iff_isAtom_of_isNormalSelection hnorm]; intro a ha α
    have heq : nonEmptyBotUniqueNonbotWitnessBool a α = {true} := by
      classical rw [nonEmptyBotUniqueNonbotWitnessBool_apply]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)
    exact heq ▸ isAtom_set_iff.mpr ⟨true, rfl⟩
  have hnot_uniq : ¬ IsUniqueSelection nonEmptyBotUniqueNonbotWitnessBool := by
    rw [isUniqueSelection_iff_eq_bot_or_isAtom]; intro hu
    have hbot_val : nonEmptyBotUniqueNonbotWitnessBool ⊥ (setSingletonAtomEquiv Bool true) =
        Set.univ := by
      classical rw [nonEmptyBotUniqueNonbotWitnessBool_apply]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    rcases hu ⊥ (setSingletonAtomEquiv Bool true) with hemp | hatom
    · exact Set.univ_nonempty.ne_empty (hbot_val ▸ hemp)
    · rw [hbot_val, isAtom_set_iff] at hatom; obtain ⟨z, hz⟩ := hatom
      have ht : true = z := Set.mem_singleton_iff.mp (hz ▸ Set.mem_univ true)
      have hf : false = z := Set.mem_singleton_iff.mp (hz ▸ Set.mem_univ false)
      exact absurd (ht.trans hf.symm) (by decide)
  exact ⟨hnorm, htot, hdist, hP,
    fun a ha b ↦ prob_selCond_eq_imagedProb_of_isUniqueOnNonbotSelection hunb hdist
      hP.isBooleanProbMeasure ha b, hnot_uniq⟩

end MainUniquenessTheorem

/-! ### Three-atom counterfactual example and joint Stalnaker non-vacuity witness -/

section Fin3ExamplesAndWitnesses

private lemma sum_atomsBelow_top_set {X : Type*} [Fintype X] (g : Atom (Set X) → ℝ) :
    ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : Set X), g α =
      ∑ x : X, g (setSingletonAtomEquiv X x) := by
  have hmap : Finset.univ.map (setSingletonAtomEquiv X).toEmbedding =
      BooleanAlgebra.atomsBelow (⊤ : Set X) := by
    ext α; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      BooleanAlgebra.mem_atomsBelow, le_top, iff_true]
    exact ⟨(setSingletonAtomEquiv X).symm α, (setSingletonAtomEquiv X).apply_symm_apply α⟩
  rw [← hmap, Finset.sum_map]; rfl

/-- On `Set (Fin 3)`, `selCond counterfactualNotUniqueWitnessFin3 {1, 2} {1} = {1}`. -/
theorem example1_selCond_fin3 :
    selCond counterfactualNotUniqueWitnessFin3 ({1, 2} : Set (Fin 3)) {1} = {1} := by
  obtain ⟨h0, h1, h2⟩ := counterfactualNotUniqueWitnessFin3_apply_pair
  rw [eq_iff_forall_atom_le]; intro α
  obtain ⟨i, rfl⟩ := (setSingletonAtomEquiv (Fin 3)).surjective α
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rw [atom_le_selCond_iff, coe_setSingletonAtomEquiv_apply]
  rcases hi with rfl | rfl | rfl
  · rw [h0]; refine ⟨fun hsub ↦ False.elim ?_, fun hsub ↦ False.elim ?_⟩
    · exact absurd (Set.mem_singleton_iff.mp
        (hsub (Set.mem_insert_of_mem 1 (Set.mem_singleton (2 : Fin 3))))) (by decide)
    · exact absurd (Set.mem_singleton_iff.mp (hsub (Set.mem_singleton (0 : Fin 3)))) (by decide)
  · rw [h1]
  · rw [h2]

/-- Three-atom counterfactual strict-inequality example on `Set (Fin 3)` for **every** positive
probability `P` and **every** distribution function `lam` for `counterfactualNotUniqueWitnessFin3`:
`P (selCond f {1, 2} {1}) = P {1} < lam {1, 2} α₁ α₂ * P {0} + P {1} =
imagedProb f lam P {1, 2} {1}`. -/
theorem example1_lambda_strict_lt_fin3 {P : Set (Fin 3) → ℝ} (hP : IsPositiveBooleanProb P)
    {lam : DistributionFunction (Set (Fin 3))}
    (hlam : IsDistributionFunction counterfactualNotUniqueWitnessFin3 lam) :
    let α₁ := setSingletonAtomEquiv (Fin 3) 0; let α₂ := setSingletonAtomEquiv (Fin 3) 1
    let α₃ := setSingletonAtomEquiv (Fin 3) 2
    0 < lam {1, 2} α₁ α₂ ∧ 0 < lam {1, 2} α₁ α₃ ∧ lam {1, 2} α₂ α₂ = 1 ∧
      P (selCond counterfactualNotUniqueWitnessFin3 {1, 2} {1}) = P {1} ∧
      imagedProb counterfactualNotUniqueWitnessFin3 lam P {1, 2} {1} =
        lam {1, 2} α₁ α₂ * P {0} + P {1} ∧
      P (selCond counterfactualNotUniqueWitnessFin3 {1, 2} {1}) <
        imagedProb counterfactualNotUniqueWitnessFin3 lam P {1, 2} {1} := by
  dsimp only
  set α₁ := setSingletonAtomEquiv (Fin 3) 0; set α₂ := setSingletonAtomEquiv (Fin 3) 1
  set α₃ := setSingletonAtomEquiv (Fin 3) 2
  obtain ⟨h0, h1, h2⟩ := counterfactualNotUniqueWitnessFin3_apply_pair
  have ha : ({1, 2} : Set (Fin 3)) ≠ ⊥ := (Set.insert_nonempty 1 {2}).ne_empty
  have hpos12 : 0 < lam {1, 2} α₁ α₂ := by
    refine (hlam.pos_iff_le ha α₁ α₂).mpr ?_
    rw [coe_setSingletonAtomEquiv_apply]
    exact (Set.singleton_subset_iff.mpr (Set.mem_insert 1 {2})).trans h0.symm.subset
  have hpos13 : 0 < lam {1, 2} α₁ α₃ := by
    refine (hlam.pos_iff_le ha α₁ α₃).mpr ?_
    rw [coe_setSingletonAtomEquiv_apply]
    exact (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem 1 (Set.mem_singleton 2))).trans
      h0.symm.subset
  have hlam22 : lam {1, 2} α₂ α₂ = 1 :=
    hlam.eq_one_of_eq_atom ha (h1.trans (@coe_setSingletonAtomEquiv_apply (Fin 3) 1).symm)
  have hlam32 : lam {1, 2} α₃ α₂ = 0 := by
    refine hlam.eq_zero_of_not_le ha fun hsub ↦ ?_
    rw [coe_setSingletonAtomEquiv_apply] at hsub
    exact absurd (Set.mem_singleton_iff.mp ((hsub.trans h2.subset) (Set.mem_singleton (1 : Fin 3))))
      (by decide)
  have hPsel : P (selCond counterfactualNotUniqueWitnessFin3 {1, 2} {1}) = P {1} := by
    rw [example1_selCond_fin3]
  have himg : imagedProb counterfactualNotUniqueWitnessFin3 lam P {1, 2} {1} =
      lam {1, 2} α₁ α₂ * P {0} + P {1} := by
    conv_lhs => rw [← @coe_setSingletonAtomEquiv_apply (Fin 3) 1, imagedProb_atom]
    rw [imagedAtomProb_eq_sum_all_atoms hlam P ha α₂, sum_atomsBelow_top_set, Fin.sum_univ_three]
    simp only [coe_setSingletonAtomEquiv_apply]
    change lam {1, 2} α₁ α₂ * P {0} + lam {1, 2} α₂ α₂ * P {1} + lam {1, 2} α₃ α₂ * P {2} = _
    rw [hlam22, hlam32, one_mul, zero_mul, add_zero]
  have hP0 : 0 < P {0} := @coe_setSingletonAtomEquiv_apply (Fin 3) 0 ▸ hP.atom_pos α₁
  exact ⟨hpos12, hpos13, hlam22, hPsel, himg, by rw [hPsel, himg]; linarith [mul_pos hpos12 hP0]⟩

/-- Concrete rational evaluation on `Set (Fin 3)` under `uniformDist` and `uniformBooleanProb`:
`P (selCond f {1, 2} {1}) = 1 / 3 < 1 / 2 = imagedProb f (uniformDist f) P {1, 2} {1}`. -/
theorem example1_uniform_fin3_values :
    let f := counterfactualNotUniqueWitnessFin3
    let lam := uniformDist f; let P := uniformBooleanProb (Set (Fin 3))
    IsCounterfactualSelection f ∧ IsNormalSelection f ∧ IsEmptySelection f ∧
      ¬ IsUniqueSelection f ∧ IsDistributionFunction f lam ∧ IsPositiveBooleanProb P ∧
      P (selCond f {1, 2} {1}) = 1 / 3 ∧ imagedProb f lam P {1, 2} {1} = 1 / 2 ∧
      P (selCond f {1, 2} {1}) < imagedProb f lam P {1, 2} {1} := by
  dsimp only
  obtain ⟨hcf, hnorm, hemp, hnu, -⟩ :=
    counterfactualNotUniqueWitnessFin3_isCounterfactual_not_unique
  have hlam := isDistributionFunction_uniformDist hnorm
  have hP : IsPositiveBooleanProb (uniformBooleanProb (Set (Fin 3))) :=
    isPositiveBooleanProb_uniformBooleanProb
  obtain ⟨-, -, -, hPsel, himg, hlt⟩ := example1_lambda_strict_lt_fin3 hP hlam
  have hcard_top : (BooleanAlgebra.atomsBelow (⊤ : Set (Fin 3))).card = 3 := by
    rw [show (⊤ : Set (Fin 3)) = Set.univ from rfl, card_atomsBelow_set, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hP0 : uniformBooleanProb (Set (Fin 3)) {0} = 1 / 3 := by
    rw [← @coe_setSingletonAtomEquiv_apply (Fin 3) 0, uniformBooleanProb_atom, hcard_top]
    norm_num
  have hP1 : uniformBooleanProb (Set (Fin 3)) {1} = 1 / 3 := by
    rw [← @coe_setSingletonAtomEquiv_apply (Fin 3) 1, uniformBooleanProb_atom, hcard_top]
    norm_num
  have hcard_pair : (BooleanAlgebra.atomsBelow ({1, 2} : Set (Fin 3))).card = 2 := by
    rw [card_atomsBelow_set, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hlam01 : uniformDist counterfactualNotUniqueWitnessFin3 {1, 2}
      (setSingletonAtomEquiv (Fin 3) 0) (setSingletonAtomEquiv (Fin 3) 1) = 1 / 2 := by
    have h0 := counterfactualNotUniqueWitnessFin3_apply_pair.1
    have hle : (setSingletonAtomEquiv (Fin 3) 1).1 ≤
        counterfactualNotUniqueWitnessFin3 {1, 2} (setSingletonAtomEquiv (Fin 3) 0) := by
      rw [coe_setSingletonAtomEquiv_apply]
      exact (Set.singleton_subset_iff.mpr (Set.mem_insert 1 {2})).trans h0.symm.subset
    rw [uniformDist_of_le hle, h0, hcard_pair]; norm_num
  have himg_val : imagedProb counterfactualNotUniqueWitnessFin3
      (uniformDist counterfactualNotUniqueWitnessFin3)
      (uniformBooleanProb (Set (Fin 3))) {1, 2} {1} = 1 / 2 := by
    rw [himg, hlam01, hP0, hP1]; norm_num
  exact ⟨hcf, hnorm, hemp, hnu, hlam, hP, hPsel.trans hP1, himg_val, hlt⟩

/-- Joint intended-domain non-vacuity witness on `Set (Fin 3)`: `stalnakerWitnessFin3`,
`uniformDist stalnakerWitnessFin3`, and `uniformBooleanProb (Set (Fin 3))` simultaneously satisfy
all Stalnaker, normality, emptiness, distribution-function, and positive-probability axioms and
realize `P (selCond f a b) = imagedProb f lam P a b` across all `a ≠ ⊥` and `b`. -/
theorem joint_stalnaker_lambda_witness_fin3 :
    let f := stalnakerWitnessFin3
    let lam := uniformDist f; let P := uniformBooleanProb (Set (Fin 3))
    IsStalnakerSelection f ∧ IsNormalSelection f ∧ IsEmptySelection f ∧
      IsDistributionFunction f lam ∧ IsPositiveBooleanProb P ∧
      (∀ a : Set (Fin 3), a ≠ ⊥ → MeasureTheory.IsBooleanProbMeasure (imagedProb f lam P a)) ∧
      (∀ a : Set (Fin 3), a ≠ ⊥ →
        ∀ b : Set (Fin 3), P (selCond f a b) = imagedProb f lam P a b) := by
  dsimp only
  obtain ⟨hstal, hnorm, hemp⟩ := stalnakerWitnessFin3_isStalnakerSelection
  have hlam := isDistributionFunction_uniformDist hnorm
  have hP : IsPositiveBooleanProb (uniformBooleanProb (Set (Fin 3))) :=
    isPositiveBooleanProb_uniformBooleanProb
  exact ⟨hstal, hnorm, hemp, hlam, hP,
    fun a ha ↦ isBooleanProbMeasure_imagedProb hlam hP.isBooleanProbMeasure ha,
    (prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection hemp hlam hP).mpr
      hstal.isUniqueSelection⟩

end Fin3ExamplesAndWitnesses

end Papers.arxiv_2511_22377
