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

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boolean Event Logic, Constraint-Programming Operators, and CNF-to-MIP Translation

Formalization of the Boolean event-logic algebra, generalized constraint-programming cardinality
operators (`ATLEAST`, `ATMOST`, `EXACTLY`), conjunctive-normal-form mixed-integer linear
reformulation, coupled `W ↔ Ω(Y)` CNF translation, and 2-disjunct `ATLEAST` GDP encoding from
Ovalle, Mazzadi, Laird, Grossmann, and Pulsipher, *Event Constrained Programming*
(`arXiv:2501.06353v1`), proved under standard Lean axioms.

## Main declarations

- **Boolean event logic & constraint-programming operators**:
  `Papers.arxiv_2501_06353.EventLogic`, `Papers.arxiv_2501_06353.logicVar`,
  `Papers.arxiv_2501_06353.logicAnd`, `Papers.arxiv_2501_06353.logicOr`,
  `Papers.arxiv_2501_06353.logicXor`, `Papers.arxiv_2501_06353.logicNot`,
  `Papers.arxiv_2501_06353.logicImp`, `Papers.arxiv_2501_06353.logicIff`,
  `Papers.arxiv_2501_06353.logicAll`, `Papers.arxiv_2501_06353.logicAny`,
  `Papers.arxiv_2501_06353.logicAtLeast`, `Papers.arxiv_2501_06353.logicAtMost`,
  `Papers.arxiv_2501_06353.logicExactly`, `Papers.arxiv_2501_06353.logicAndOr`,
  `Papers.arxiv_2501_06353.IsMonotoneLogic`.
- **CNF-to-MIP translation and `ATLEAST` disjunction**:
  `Papers.arxiv_2501_06353.literalMIPEval`, `Papers.arxiv_2501_06353.clauseMIPEval`,
  `Papers.arxiv_2501_06353.IsMIPClauseSatisfied`,
  `Papers.arxiv_2501_06353.IsEventLogicMIP`,
  `Papers.arxiv_2501_06353.isEventLogicMIP_iff_eq_true`,
  `Papers.arxiv_2501_06353.IsEventLogicCoupledMIP`,
  `Papers.arxiv_2501_06353.isEventLogicCoupledMIP_iff`,
  `Papers.arxiv_2501_06353.IsAtLeastDisjunct`,
  `Papers.arxiv_2501_06353.isAtLeastDisjunct_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2501.06353v1`):

- `\label{sec:gdp}`,
  `\label{eq:general_event_constr}`: `EventLogic`, `logicVar`, `logicAnd`, `logicOr`, `logicXor`,
  `logicNot`, `logicImp`, `logicIff`, `logicAll`, `logicAny`, `logicAtLeast`, `logicAtMost`,
  `logicExactly`, `logicAndOr`, `IsMonotoneLogic`, `isMonotoneLogic_logicAll`,
  `isMonotoneLogic_logicAny`, `isMonotoneLogic_logicAtLeast`, `isMonotoneLogic_logicAndOr`,
  `logicAll_le_logicAndOr`, `logicAll_le_logicAtLeast`, `logicAtLeast_anti_threshold`,
  `logicAtLeast_one_eq_logicAny`, `logicAtLeast_card_eq_logicAll`, `logicAll_le_logicAny`.
- `\label{sec:gdp-representation}`, `\label{eq:case_atleast_logic}`: `literalMIPEval`,
  `clauseMIPEval`, `IsMIPClauseSatisfied`, `IsEventLogicMIP`, `isEventLogicMIP_iff_eq_true`,
  `IsEventLogicCoupledMIP`, `isEventLogicCoupledMIP_iff`, `IsAtLeastDisjunct`,
  `isAtLeastDisjunct_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_06353

/-! ### 1. Boolean event logic and constraint-programming operators -/

section BooleanEventLogic

/-- An `n`-ary Boolean event-logic aggregation operator `(Fin n → Bool) → Bool`. -/
abbrev EventLogic (n : ℕ) : Type := (Fin n → Bool) → Bool

section Combinators
variable {n : ℕ}

/-- Coordinate projection `b ↦ b i` selecting the `i`-th Boolean literal. -/
def logicVar (i : Fin n) : EventLogic n := fun b ↦ b i
lemma logicVar_def (i : Fin n) : logicVar i = fun b ↦ b i := by rfl
@[simp, grind =] lemma logicVar_apply (i : Fin n) (b : Fin n → Bool) : logicVar i b = b i := by rfl

/-- Pointwise conjunction (`AND`) of two event-logic operators. -/
def logicAnd (Ω₁ Ω₂ : EventLogic n) : EventLogic n := fun b ↦ Ω₁ b && Ω₂ b
lemma logicAnd_def (Ω₁ Ω₂ : EventLogic n) : logicAnd Ω₁ Ω₂ = fun b ↦ Ω₁ b && Ω₂ b := by rfl
@[simp, grind =] lemma logicAnd_apply (Ω₁ Ω₂ : EventLogic n) (b : Fin n → Bool) :
    logicAnd Ω₁ Ω₂ b = (Ω₁ b && Ω₂ b) := by rfl
lemma logicAnd_eq_true_iff {Ω₁ Ω₂ : EventLogic n} {b : Fin n → Bool} :
    logicAnd Ω₁ Ω₂ b = true ↔ Ω₁ b = true ∧ Ω₂ b = true := by simp

/-- Pointwise disjunction (`OR`) of two event-logic operators. -/
def logicOr (Ω₁ Ω₂ : EventLogic n) : EventLogic n := fun b ↦ Ω₁ b || Ω₂ b
lemma logicOr_def (Ω₁ Ω₂ : EventLogic n) : logicOr Ω₁ Ω₂ = fun b ↦ Ω₁ b || Ω₂ b := by rfl
@[simp, grind =] lemma logicOr_apply (Ω₁ Ω₂ : EventLogic n) (b : Fin n → Bool) :
    logicOr Ω₁ Ω₂ b = (Ω₁ b || Ω₂ b) := by rfl
lemma logicOr_eq_true_iff {Ω₁ Ω₂ : EventLogic n} {b : Fin n → Bool} :
    logicOr Ω₁ Ω₂ b = true ↔ Ω₁ b = true ∨ Ω₂ b = true := by simp

/-- Pointwise exclusive disjunction (`XOR`) of two event-logic operators. -/
def logicXor (Ω₁ Ω₂ : EventLogic n) : EventLogic n := fun b ↦ bne (Ω₁ b) (Ω₂ b)
lemma logicXor_def (Ω₁ Ω₂ : EventLogic n) : logicXor Ω₁ Ω₂ = fun b ↦ bne (Ω₁ b) (Ω₂ b) := by rfl
@[simp, grind =] lemma logicXor_apply (Ω₁ Ω₂ : EventLogic n) (b : Fin n → Bool) :
    logicXor Ω₁ Ω₂ b = bne (Ω₁ b) (Ω₂ b) := by rfl
lemma logicXor_eq_true_iff {Ω₁ Ω₂ : EventLogic n} {b : Fin n → Bool} :
    logicXor Ω₁ Ω₂ b = true ↔ Ω₁ b ≠ Ω₂ b := by simp

/-- Pointwise negation (`NOT`) of an event-logic operator. -/
def logicNot (Ω : EventLogic n) : EventLogic n := fun b ↦ !(Ω b)
lemma logicNot_def (Ω : EventLogic n) : logicNot Ω = fun b ↦ !(Ω b) := by rfl
@[simp, grind =] lemma logicNot_apply (Ω : EventLogic n) (b : Fin n → Bool) :
    logicNot Ω b = !(Ω b) := by rfl
lemma logicNot_eq_true_iff {Ω : EventLogic n} {b : Fin n → Bool} :
    logicNot Ω b = true ↔ Ω b = false := by simp
@[simp, grind =] lemma logicNot_logicNot (Ω : EventLogic n) : logicNot (logicNot Ω) = Ω := by
  ext b; simp

/-- Pointwise Boolean implication (`IMP`) between two event-logic operators. -/
def logicImp (Ω₁ Ω₂ : EventLogic n) : EventLogic n := fun b ↦ !(Ω₁ b) || Ω₂ b
lemma logicImp_def (Ω₁ Ω₂ : EventLogic n) : logicImp Ω₁ Ω₂ = fun b ↦ !(Ω₁ b) || Ω₂ b := by rfl
@[simp, grind =] lemma logicImp_apply (Ω₁ Ω₂ : EventLogic n) (b : Fin n → Bool) :
    logicImp Ω₁ Ω₂ b = (!(Ω₁ b) || Ω₂ b) := by rfl
lemma logicImp_eq_true_iff {Ω₁ Ω₂ : EventLogic n} {b : Fin n → Bool} :
    logicImp Ω₁ Ω₂ b = true ↔ (Ω₁ b = true → Ω₂ b = true) := by
  cases h₁ : Ω₁ b <;> cases h₂ : Ω₂ b <;> simp [h₁, h₂]

/-- Pointwise Boolean equivalence (`IFF`) between two event-logic operators. -/
def logicIff (Ω₁ Ω₂ : EventLogic n) : EventLogic n := fun b ↦ Ω₁ b == Ω₂ b
lemma logicIff_def (Ω₁ Ω₂ : EventLogic n) : logicIff Ω₁ Ω₂ = fun b ↦ Ω₁ b == Ω₂ b := by rfl
@[simp, grind =] lemma logicIff_apply (Ω₁ Ω₂ : EventLogic n) (b : Fin n → Bool) :
    logicIff Ω₁ Ω₂ b = (Ω₁ b == Ω₂ b) := by rfl
lemma logicIff_eq_true_iff {Ω₁ Ω₂ : EventLogic n} {b : Fin n → Bool} :
    logicIff Ω₁ Ω₂ b = true ↔ (Ω₁ b = true ↔ Ω₂ b = true) := by
  cases h₁ : Ω₁ b <;> cases h₂ : Ω₂ b <;> simp [h₁, h₂]

/-- Intersection (`AND`-over-all) event logic requiring `b i = true` for every `i : Fin n`. -/
def logicAll : EventLogic n := fun b ↦ decide (∀ i, b i = true)
lemma logicAll_def : (logicAll : EventLogic n) = fun b ↦ decide (∀ i, b i = true) := by rfl
lemma logicAll_apply (b : Fin n → Bool) : logicAll b = decide (∀ i, b i = true) := by rfl
@[simp, grind =] theorem logicAll_eq_true_iff {b : Fin n → Bool} :
    logicAll b = true ↔ ∀ i, b i = true := by exact decide_eq_true_iff
@[simp, grind =] theorem logicAll_eq_false_iff {b : Fin n → Bool} :
    logicAll b = false ↔ ∃ i, b i = false := by simp [logicAll_apply]

/-- Union (`OR`-over-all) event logic requiring `b i = true` for at least one `i : Fin n`. -/
def logicAny : EventLogic n := fun b ↦ decide (∃ i, b i = true)
lemma logicAny_def : (logicAny : EventLogic n) = fun b ↦ decide (∃ i, b i = true) := by rfl
lemma logicAny_apply (b : Fin n → Bool) : logicAny b = decide (∃ i, b i = true) := by rfl
@[simp, grind =] theorem logicAny_eq_true_iff {b : Fin n → Bool} :
    logicAny b = true ↔ ∃ i, b i = true := by exact decide_eq_true_iff
@[simp, grind =] theorem logicAny_eq_false_iff {b : Fin n → Bool} :
    logicAny b = false ↔ ∀ i, b i = false := by simp [logicAny_apply]

/-- Constraint-programming `ATLEAST(m, b)` operator: at least `m` coordinates equal `true`. -/
def logicAtLeast (m : ℕ) : EventLogic n :=
  fun b ↦ decide (m ≤ (Finset.univ.filter fun i ↦ b i = true).card)
lemma logicAtLeast_def (m : ℕ) : (logicAtLeast m : EventLogic n) =
    fun b ↦ decide (m ≤ (Finset.univ.filter fun i ↦ b i = true).card) := by rfl
lemma logicAtLeast_apply (m : ℕ) (b : Fin n → Bool) :
    logicAtLeast m b = decide (m ≤ (Finset.univ.filter fun i ↦ b i = true).card) := by rfl
@[simp, grind =] theorem logicAtLeast_eq_true_iff {m : ℕ} {b : Fin n → Bool} :
    logicAtLeast m b = true ↔ m ≤ (Finset.univ.filter fun i ↦ b i = true).card := by
  exact decide_eq_true_iff
@[simp, grind =] theorem logicAtLeast_eq_false_iff {m : ℕ} {b : Fin n → Bool} :
    logicAtLeast m b = false ↔ (Finset.univ.filter fun i ↦ b i = true).card < m := by
  simp [logicAtLeast_apply]

/-- Constraint-programming `ATMOST(m, b)` operator: at most `m` coordinates equal `true`. -/
def logicAtMost (m : ℕ) : EventLogic n :=
  fun b ↦ decide ((Finset.univ.filter fun i ↦ b i = true).card ≤ m)
lemma logicAtMost_def (m : ℕ) : (logicAtMost m : EventLogic n) =
    fun b ↦ decide ((Finset.univ.filter fun i ↦ b i = true).card ≤ m) := by rfl
lemma logicAtMost_apply (m : ℕ) (b : Fin n → Bool) :
    logicAtMost m b = decide ((Finset.univ.filter fun i ↦ b i = true).card ≤ m) := by rfl
@[simp, grind =] theorem logicAtMost_eq_true_iff {m : ℕ} {b : Fin n → Bool} :
    logicAtMost m b = true ↔ (Finset.univ.filter fun i ↦ b i = true).card ≤ m := by
  exact decide_eq_true_iff
@[simp, grind =] theorem logicAtMost_eq_false_iff {m : ℕ} {b : Fin n → Bool} :
    logicAtMost m b = false ↔ m < (Finset.univ.filter fun i ↦ b i = true).card := by
  simp [logicAtMost_apply]

/-- Constraint-programming `EXACTLY(m, b)` operator: exactly `m` coordinates equal `true`. -/
def logicExactly (m : ℕ) : EventLogic n :=
  fun b ↦ decide ((Finset.univ.filter fun i ↦ b i = true).card = m)
lemma logicExactly_def (m : ℕ) : (logicExactly m : EventLogic n) =
    fun b ↦ decide ((Finset.univ.filter fun i ↦ b i = true).card = m) := by rfl
lemma logicExactly_apply (m : ℕ) (b : Fin n → Bool) :
    logicExactly m b = decide ((Finset.univ.filter fun i ↦ b i = true).card = m) := by rfl
@[simp, grind =] theorem logicExactly_eq_true_iff {m : ℕ} {b : Fin n → Bool} :
    logicExactly m b = true ↔ (Finset.univ.filter fun i ↦ b i = true).card = m := by
  exact decide_eq_true_iff
@[simp, grind =] theorem logicExactly_eq_false_iff {m : ℕ} {b : Fin n → Bool} :
    logicExactly m b = false ↔ (Finset.univ.filter fun i ↦ b i = true).card ≠ m := by
  simp [logicExactly_apply]

/-- `EXACTLY(m, ·)` decomposes as the conjunction of `ATLEAST(m, ·)` and `ATMOST(m, ·)`. -/
theorem logicExactly_eq_logicAnd (m : ℕ) :
    (logicExactly m : EventLogic n) = logicAnd (logicAtLeast m) (logicAtMost m) := by
  ext b; apply Bool.eq_iff_iff.mpr
  simp only [logicExactly_eq_true_iff, logicAnd_apply, Bool.and_eq_true,
    logicAtLeast_eq_true_iff, logicAtMost_eq_true_iff]; omega

/-- Pointwise dominance `logicAll ≤ logicAtLeast m` whenever `m ≤ n`. -/
theorem logicAll_le_logicAtLeast {m : ℕ} (hm : m ≤ n) :
    (logicAll : EventLogic n) ≤ logicAtLeast m := by
  intro b; rw [Bool.le_iff_imp, logicAll_eq_true_iff, logicAtLeast_eq_true_iff]; intro hall
  have hcard : (Finset.univ.filter fun i : Fin n ↦ b i = true).card = n := by
    rw [Finset.filter_eq_self.mpr fun i _ ↦ hall i, Finset.card_fin]
  omega

/-- Increasing the cardinality threshold `m` makes `logicAtLeast m` pointwise more restrictive. -/
theorem logicAtLeast_anti_threshold : Antitone (logicAtLeast (n := n)) := by
  intro m₁ m₂ hm b; rw [Bool.le_iff_imp, logicAtLeast_eq_true_iff, logicAtLeast_eq_true_iff]
  exact hm.trans

/-- Requiring at least `1` satisfied constraint coincides with `logicAny`. -/
theorem logicAtLeast_one_eq_logicAny : (logicAtLeast 1 : EventLogic n) = logicAny := by
  ext b; apply Bool.eq_iff_iff.mpr
  rw [logicAtLeast_eq_true_iff, Finset.one_le_card, logicAny_eq_true_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

/-- Requiring at least `n` of `n` constraints coincides with intersection logic `logicAll`. -/
theorem logicAtLeast_card_eq_logicAll : (logicAtLeast n : EventLogic n) = logicAll := by
  ext b; apply Bool.eq_iff_iff.mpr
  refine ⟨fun hat ↦ ?_, fun hall ↦ Bool.le_iff_imp.mp (logicAll_le_logicAtLeast le_rfl b) hall⟩
  rw [logicAll_eq_true_iff]; by_contra hnot; push Not at hnot; rcases hnot with ⟨i, hi⟩
  have hlt : (Finset.univ.filter fun j : Fin n ↦ b j = true).card < n := by
    have hss : (Finset.univ.filter fun j : Fin n ↦ b j = true) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, hi⟩
    simpa [Finset.card_fin] using Finset.card_lt_card hss
  exact Nat.not_le_of_lt hlt (logicAtLeast_eq_true_iff.mp hat)

/-- For a nonempty constraint set (`0 < n`), `logicAll` pointwise implies `logicAny`. -/
theorem logicAll_le_logicAny (hn : 0 < n) : (logicAll : EventLogic n) ≤ logicAny := by
  rw [← logicAtLeast_card_eq_logicAll, ← logicAtLeast_one_eq_logicAny]
  exact logicAtLeast_anti_threshold hn

/-- Sharpness of `0 < n` in `logicAll_le_logicAny`: at `n = 0`, `logicAll` is `true` while
`logicAny` is `false`. -/
theorem not_logicAll_le_logicAny_zero : ¬ ((logicAll : EventLogic 0) ≤ logicAny) := by
  intro h; have h0 := Bool.le_iff_imp.mp (h Fin.elim0); simp [logicAll_apply, logicAny_apply] at h0

/-- Tertiary compound event-logic operator `Y₀ ∧ (Y₁ ∨ Y₂)`. -/
def logicAndOr : EventLogic 3 := logicAnd (logicVar 0) (logicOr (logicVar 1) (logicVar 2))
lemma logicAndOr_def :
    logicAndOr = logicAnd (logicVar 0) (logicOr (logicVar 1) (logicVar 2)) := by rfl
@[simp, grind =] lemma logicAndOr_apply (b : Fin 3 → Bool) :
    logicAndOr b = (b 0 && (b 1 || b 2)) := by rfl

/-- The intersection logic `logicAll : EventLogic 3` is strictly stronger than `logicAndOr`. -/
theorem logicAll_le_logicAndOr : (logicAll : EventLogic 3) ≤ logicAndOr := by
  intro b; rw [Bool.le_iff_imp, logicAll_eq_true_iff, logicAndOr_apply, Bool.and_eq_true,
    Bool.or_eq_true]
  exact fun h ↦ ⟨h 0, Or.inl (h 1)⟩

/-- Strictness of `logicAll ≤ logicAndOr`: `![true, true, false]` satisfies `logicAndOr` while
failing `logicAll`. -/
theorem not_logicAndOr_le_logicAll : ¬ (logicAndOr ≤ (logicAll : EventLogic 3)) := by
  intro h; have := Bool.le_iff_imp.mp (h ![true, true, false]); revert this; decide

end Combinators

section Monotonicity

/-- An event-logic operator `Ω` is monotone if satisfying additional individual constraints
preserves event satisfaction (`Monotone Ω` with respect to the coordinatewise order on `Bool`). -/
def IsMonotoneLogic {n : ℕ} (Ω : EventLogic n) : Prop := Monotone Ω
lemma isMonotoneLogic_def {n : ℕ} (Ω : EventLogic n) : IsMonotoneLogic Ω = Monotone Ω := by rfl
@[simp, grind =] lemma isMonotoneLogic_iff {n : ℕ} {Ω : EventLogic n} :
    IsMonotoneLogic Ω ↔ Monotone Ω := by exact Iff.rfl

/-- Coordinate projection `logicVar i` is monotone. -/
theorem isMonotoneLogic_logicVar {n : ℕ} (i : Fin n) : IsMonotoneLogic (logicVar i) :=
  fun _ _ hab ↦ hab i

/-- Classical joint intersection logic `logicAll` is monotone. -/
theorem isMonotoneLogic_logicAll {n : ℕ} : IsMonotoneLogic (logicAll : EventLogic n) := by
  intro b₁ b₂ hle; rw [Bool.le_iff_imp, logicAll_eq_true_iff, logicAll_eq_true_iff]
  exact fun h₁ i ↦ Bool.le_iff_imp.mp (hle i) (h₁ i)

/-- Union logic `logicAny` is monotone. -/
theorem isMonotoneLogic_logicAny {n : ℕ} : IsMonotoneLogic (logicAny : EventLogic n) := by
  intro b₁ b₂ hle; rw [Bool.le_iff_imp, logicAny_eq_true_iff, logicAny_eq_true_iff]
  exact fun ⟨i, hi⟩ ↦ ⟨i, Bool.le_iff_imp.mp (hle i) hi⟩

/-- Threshold logic `logicAtLeast m` is monotone for every `m : ℕ`. -/
theorem isMonotoneLogic_logicAtLeast {n : ℕ} (m : ℕ) :
    IsMonotoneLogic (logicAtLeast m : EventLogic n) := by
  intro b₁ b₂ hle; rw [Bool.le_iff_imp, logicAtLeast_eq_true_iff, logicAtLeast_eq_true_iff]
  refine fun hm ↦ hm.trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, Bool.le_iff_imp.mp (hle i) hi.2⟩

/-- Monotone event-logic operators are closed under `logicAnd`. -/
theorem IsMonotoneLogic.logicAnd {n : ℕ} {Ω₁ Ω₂ : EventLogic n}
    (h₁ : IsMonotoneLogic Ω₁) (h₂ : IsMonotoneLogic Ω₂) :
    IsMonotoneLogic (Papers.arxiv_2501_06353.logicAnd Ω₁ Ω₂) := by
  intro b₁ b₂ hle; rw [Bool.le_iff_imp]; simp only [logicAnd_apply, Bool.and_eq_true, and_imp]
  exact fun ha hb ↦ ⟨Bool.le_iff_imp.mp (h₁ hle) ha, Bool.le_iff_imp.mp (h₂ hle) hb⟩

/-- Monotone event-logic operators are closed under `logicOr`. -/
theorem IsMonotoneLogic.logicOr {n : ℕ} {Ω₁ Ω₂ : EventLogic n}
    (h₁ : IsMonotoneLogic Ω₁) (h₂ : IsMonotoneLogic Ω₂) :
    IsMonotoneLogic (Papers.arxiv_2501_06353.logicOr Ω₁ Ω₂) := by
  intro b₁ b₂ hle; rw [Bool.le_iff_imp]; simp only [logicOr_apply, Bool.or_eq_true]
  exact Or.imp (Bool.le_iff_imp.mp (h₁ hle)) (Bool.le_iff_imp.mp (h₂ hle))

/-- The tertiary compound logic `logicAndOr` (`Y₀ ∧ (Y₁ ∨ Y₂)`) is monotone. -/
theorem isMonotoneLogic_logicAndOr : IsMonotoneLogic logicAndOr :=
  (isMonotoneLogic_logicVar 0).logicAnd
    ((isMonotoneLogic_logicVar 1).logicOr (isMonotoneLogic_logicVar 2))

/-- Counterexample (`n = 1`): negation `logicNot logicAll` is not monotone. -/
theorem not_isMonotoneLogic_logicNot : ¬ IsMonotoneLogic (logicNot (logicAll : EventLogic 1)) := by
  intro hmono; have hval := Bool.le_iff_imp.mp (hmono (fun _ : Fin 1 ↦ Bool.false_le true))
  simp [logicNot_apply, logicAll_apply] at hval

/-- Counterexample (`n = 2`): `logicXor (logicVar 0) (logicVar 1)` is not monotone. -/
theorem not_isMonotoneLogic_logicXor :
    ¬ IsMonotoneLogic (logicXor (logicVar (0 : Fin 2)) (logicVar (1 : Fin 2))) := by
  intro hmono
  have hle : ![true, false] ≤ (![true, true] : Fin 2 → Bool) := by intro i; fin_cases i <;> simp
  have hval := Bool.le_iff_imp.mp (hmono hle); simp at hval

/-- Counterexample (`n = 1`): upper-cardinality logic `logicAtMost 0` is not monotone. -/
theorem not_isMonotoneLogic_logicAtMost_zero :
    ¬ IsMonotoneLogic (logicAtMost 0 : EventLogic 1) := by
  intro hmono; have hval := Bool.le_iff_imp.mp (hmono (fun _ : Fin 1 ↦ Bool.false_le true))
  simp [logicAtMost_apply] at hval

/-- Counterexample (`n = 2`): exact-cardinality logic `logicExactly 1` is not monotone. -/
theorem not_isMonotoneLogic_logicExactly_one :
    ¬ IsMonotoneLogic (logicExactly 1 : EventLogic 2) := by
  intro hmono
  have hle : ![true, false] ≤ (![true, true] : Fin 2 → Bool) := by intro i; fin_cases i <;> simp
  have hval := Bool.le_iff_imp.mp (hmono hle)
  have h1 : logicExactly 1 (![true, false] : Fin 2 → Bool) = true := by decide
  have h2 : logicExactly 1 (![true, true] : Fin 2 → Bool) = false := by decide
  rw [h1, h2] at hval; exact Bool.false_ne_true (hval rfl)

end Monotonicity
end BooleanEventLogic

/-! ### 2. CNF-to-MIP translation and `ATLEAST` disjunction -/

section CNFToMIP

/-- Affine mixed-integer evaluation of a Boolean literal `lit = (idx, pol)` on `y : Fin n → ℝ`:
evaluates to `y ⟨idx, h⟩` when `pol = true`, `1 - y ⟨idx, h⟩` when `pol = false`, and defaults to
`0` (for `pol = true`) or `1` (for `pol = false`) when `idx ≥ n`. -/
def literalMIPEval (n : ℕ) (y : Fin n → ℝ) (lit : Computability.Literal) : ℝ :=
  if h : lit.1 < n then (if lit.2 then y ⟨lit.1, h⟩ else 1 - y ⟨lit.1, h⟩)
  else (if lit.2 then 0 else 1)
lemma literalMIPEval_def (n : ℕ) (y : Fin n → ℝ) (lit : Computability.Literal) :
    literalMIPEval n y lit =
      if h : lit.1 < n then (if lit.2 then y ⟨lit.1, h⟩ else 1 - y ⟨lit.1, h⟩)
      else (if lit.2 then 0 else 1) := by rfl
@[simp, grind =] lemma literalMIPEval_fin_true (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    literalMIPEval n y (i.1, true) = y i := by simp [literalMIPEval_def, i.2]
@[simp, grind =] lemma literalMIPEval_fin_false (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    literalMIPEval n y (i.1, false) = 1 - y i := by simp [literalMIPEval_def, i.2]

/-- Affine mixed-integer sum of a CNF clause `c : Computability.Clause` over `y : Fin n → ℝ`,
summing `y_i` on positive literals and `1 - y_i` on negated literals (with `0`/`1` out of range). -/
def clauseMIPEval (n : ℕ) (y : Fin n → ℝ) (c : Computability.Clause) : ℝ :=
  (c.map (literalMIPEval n y)).sum
lemma clauseMIPEval_def (n : ℕ) (y : Fin n → ℝ) (c : Computability.Clause) :
    clauseMIPEval n y c = (c.map (literalMIPEval n y)).sum := by rfl
@[simp, grind =] lemma clauseMIPEval_nil (n : ℕ) (y : Fin n → ℝ) :
    clauseMIPEval n y [] = 0 := by rfl
@[simp, grind =] lemma clauseMIPEval_cons (n : ℕ) (y : Fin n → ℝ) (lit : Computability.Literal)
    (c : Computability.Clause) :
    clauseMIPEval n y (lit :: c) = literalMIPEval n y lit + clauseMIPEval n y c := by
  simp [clauseMIPEval_def]

/-- Linear MIP inequality `1 ≤ clauseMIPEval n y c` encoding satisfaction of a disjunctive clause
`c` by `y : Fin n → ℝ`. -/
def IsMIPClauseSatisfied {n : ℕ} (y : Fin n → ℝ) (c : Computability.Clause) : Prop :=
  1 ≤ clauseMIPEval n y c
lemma isMIPClauseSatisfied_def {n : ℕ} (y : Fin n → ℝ) (c : Computability.Clause) :
    IsMIPClauseSatisfied y c = (1 ≤ clauseMIPEval n y c) := by rfl
@[simp, grind =] lemma isMIPClauseSatisfied_iff {n : ℕ} {y : Fin n → ℝ} {c : Computability.Clause} :
    IsMIPClauseSatisfied y c ↔ 1 ≤ clauseMIPEval n y c := by exact Iff.rfl

/-- Canonical MIP system `Ω_MIP(y)` requiring `1 ≤ clauseMIPEval n y c` for every clause `c` in
`Computability.boolPredToCNF Ω`. -/
def IsEventLogicMIP {n : ℕ} (Ω : EventLogic n) (y : Fin n → ℝ) : Prop :=
  ∀ c ∈ Computability.boolPredToCNF Ω, IsMIPClauseSatisfied y c
lemma isEventLogicMIP_def {n : ℕ} (Ω : EventLogic n) (y : Fin n → ℝ) :
    IsEventLogicMIP Ω y = (∀ c ∈ Computability.boolPredToCNF Ω, IsMIPClauseSatisfied y c) := by rfl
@[simp, grind =] lemma isEventLogicMIP_iff {n : ℕ} {Ω : EventLogic n} {y : Fin n → ℝ} :
    IsEventLogicMIP Ω y ↔ ∀ c ∈ Computability.boolPredToCNF Ω, IsMIPClauseSatisfied y c := by
  exact Iff.rfl

private lemma literalMIPEval_eq_ite_satisfies {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) (lit : Computability.Literal) :
    literalMIPEval n y lit =
      if (if hk : lit.1 < n then decide (y ⟨lit.1, hk⟩ = 1) else false) = lit.2
      then 1 else 0 := by
  rw [literalMIPEval_def]
  by_cases hk : lit.1 < n
  · simp only [hk, ↓reduceDIte]
    rcases (Optimization.isBinary_iff _).mp (hy ⟨lit.1, hk⟩) with h0 | h1
    · cases lit.2 <;> simp [h0]
    · cases lit.2 <;> simp [h1]
  · simp only [hk, ↓reduceDIte]; cases lit.2 <;> simp

private lemma clauseMIPEval_nonneg {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) (c : Computability.Clause) :
    0 ≤ clauseMIPEval n y c := by
  induction c with
  | nil => simp
  | cons lit tail ih =>
    rw [clauseMIPEval_cons, literalMIPEval_eq_ite_satisfies hy lit]
    split_ifs <;> linarith

private lemma isMIPClauseSatisfied_iff_clause_satisfies {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) (c : Computability.Clause) :
    IsMIPClauseSatisfied y c ↔
      Computability.Clause.Satisfies
        (fun k ↦ if hk : k < n then decide (y ⟨k, hk⟩ = 1) else false) c := by
  let σ : ℕ → Bool := fun k ↦ if hk : k < n then decide (y ⟨k, hk⟩ = 1) else false
  rw [isMIPClauseSatisfied_iff, Computability.Clause.satisfies_iff]
  induction c with
  | nil => simp
  | cons lit tail ih =>
    rw [clauseMIPEval_cons, literalMIPEval_eq_ite_satisfies hy lit]
    have hnonneg : 0 ≤ clauseMIPEval n y tail := clauseMIPEval_nonneg hy tail
    by_cases hlit : σ lit.1 = lit.2
    · simp only [σ] at hlit; simp only [hlit, ↓reduceIte]
      exact ⟨fun _ ↦ ⟨lit, List.mem_cons_self, Computability.Literal.satisfies_iff.mpr hlit⟩,
        fun _ ↦ by linarith⟩
    · simp only [σ] at hlit; simp only [hlit, ↓reduceIte, zero_add]
      refine ⟨fun h1 ↦ ?_, fun ⟨l, hl, hsl⟩ ↦ ?_⟩
      · rcases ih.mp h1 with ⟨l, hl, hsl⟩; exact ⟨l, List.mem_cons_of_mem lit hl, hsl⟩
      · rcases List.mem_cons.mp hl with rfl | hmem
        · exact (hlit (Computability.Literal.satisfies_iff.mp hsl)).elim
        · exact ih.mpr ⟨l, hmem, hsl⟩

/-- Exactness of the CNF-to-MIP translation on binary vectors: for any `y : Fin n → ℝ` with
`∀ i, Optimization.IsBinary (y i)`, `IsEventLogicMIP Ω y` holds if and only if
`Ω (fun i ↦ decide (y i = 1)) = true`. -/
theorem isEventLogicMIP_iff_eq_true {n : ℕ} {Ω : EventLogic n} {y : Fin n → ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) :
    IsEventLogicMIP Ω y ↔ Ω (fun i ↦ decide (y i = 1)) = true := by
  let σ : ℕ → Bool := fun k ↦ if hk : k < n then decide (y ⟨k, hk⟩ = 1) else false
  have hclause : IsEventLogicMIP Ω y ↔
      Computability.CNFFormula.Satisfies σ (Computability.boolPredToCNF Ω) := by
    rw [isEventLogicMIP_iff, Computability.CNFFormula.satisfies_iff]
    exact forall₂_congr fun c _ ↦ isMIPClauseSatisfied_iff_clause_satisfies hy c
  rw [hclause, Computability.satisfies_boolPredToCNF_iff]
  have hfun : (fun i : Fin n ↦ σ i.1) = fun i ↦ decide (y i = 1) := by ext i; simp [σ, i.2]
  rw [hfun]

/-- CNF-to-MIP linear encoding of the GDP event coupling proposition `W ↔ Ω(Y)` on `(w, y)` via
`Fin.cons w y : Fin (n + 1) → ℝ`. -/
def IsEventLogicCoupledMIP {n : ℕ} (Ω : EventLogic n) (y : Fin n → ℝ) (w : ℝ) : Prop :=
  IsEventLogicMIP (logicIff (logicVar 0) fun b ↦ Ω (fun i ↦ b i.succ)) (Fin.cons w y)
lemma isEventLogicCoupledMIP_def {n : ℕ} (Ω : EventLogic n) (y : Fin n → ℝ) (w : ℝ) :
    IsEventLogicCoupledMIP Ω y w =
      IsEventLogicMIP (logicIff (logicVar 0) fun b ↦ Ω (fun i ↦ b i.succ)) (Fin.cons w y) := by rfl

/-- Exactness of `IsEventLogicCoupledMIP`: for binary `(y, w)`, the CNF linear clauses force
`w = 1 ↔ Ω (fun i ↦ decide (y i = 1)) = true`. -/
theorem isEventLogicCoupledMIP_iff {n : ℕ} {Ω : EventLogic n} {y : Fin n → ℝ} {w : ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) (hw : Optimization.IsBinary w) :
    IsEventLogicCoupledMIP Ω y w ↔ (w = 1 ↔ Ω (fun i ↦ decide (y i = 1)) = true) := by
  have hbin : ∀ i : Fin (n + 1), Optimization.IsBinary ((Fin.cons w y : Fin (n + 1) → ℝ) i) := by
    intro i; cases i using Fin.cases with
    | zero => exact hw
    | succ j => exact hy j
  rw [isEventLogicCoupledMIP_def, isEventLogicMIP_iff_eq_true hbin, logicIff_eq_true_iff]
  simp only [logicVar_apply, Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]

/-- Two-disjunct GDP encoding of `ATLEAST(m, Y) ↔ w` over `y : Fin n → ℝ`:
when `w = true`, `m ≤ ∑ i, y i`, and when `w = false`, `∑ i, y i ≤ m - 1`. -/
def IsAtLeastDisjunct {n : ℕ} (m : ℕ) (y : Fin n → ℝ) (w : Bool) : Prop :=
  (w = true → (m : ℝ) ≤ ∑ i, y i) ∧ (w = false → ∑ i, y i ≤ (m : ℝ) - 1)
lemma isAtLeastDisjunct_def {n : ℕ} (m : ℕ) (y : Fin n → ℝ) (w : Bool) :
    IsAtLeastDisjunct m y w =
      ((w = true → (m : ℝ) ≤ ∑ i, y i) ∧ (w = false → ∑ i, y i ≤ (m : ℝ) - 1)) := by rfl
@[simp, grind =] theorem isAtLeastDisjunct_true_iff {n : ℕ} {m : ℕ} {y : Fin n → ℝ} :
    IsAtLeastDisjunct m y true ↔ (m : ℝ) ≤ ∑ i, y i := by simp [isAtLeastDisjunct_def]
@[simp, grind =] theorem isAtLeastDisjunct_false_iff {n : ℕ} {m : ℕ} {y : Fin n → ℝ} :
    IsAtLeastDisjunct m y false ↔ ∑ i, y i ≤ (m : ℝ) - 1 := by simp [isAtLeastDisjunct_def]

/-- Properness (mutual exclusivity) of the two `ATLEAST` disjuncts for any `y : Fin n → ℝ`. -/
theorem not_isAtLeastDisjunct_true_and_false {n : ℕ} (m : ℕ) (y : Fin n → ℝ) :
    ¬ (IsAtLeastDisjunct m y true ∧ IsAtLeastDisjunct m y false) := by
  rintro ⟨ht, hf⟩
  rw [isAtLeastDisjunct_true_iff] at ht; rw [isAtLeastDisjunct_false_iff] at hf; linarith

/-- For a binary vector `y : Fin n → ℝ`, `∑ i, y i` equals the cardinality of `{i | y i = 1}`. -/
theorem sum_eq_card_filter_of_isBinary {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, Optimization.IsBinary (y i)) :
    ∑ i, y i = ((Finset.univ.filter fun i : Fin n ↦ decide (y i = 1) = true).card : ℝ) := by
  have hy_ite : ∀ i : Fin n, y i = if decide (y i = 1) = true then (1 : ℝ) else 0 := by
    intro i; rcases (Optimization.isBinary_iff _).mp (hy i) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Finset.sum_congr rfl fun i _ ↦ hy_ite i]; simp [Finset.sum_boole]

/-- Exactness of the 2-disjunct `ATLEAST` GDP formulation on binary vectors: for any
`y : Fin n → ℝ` with `∀ i, Optimization.IsBinary (y i)`, `IsAtLeastDisjunct m y w` holds if and
only if `logicAtLeast m (fun i ↦ decide (y i = 1)) = w`. -/
theorem isAtLeastDisjunct_iff {n m : ℕ} {y : Fin n → ℝ} {w : Bool}
    (hy : ∀ i, Optimization.IsBinary (y i)) :
    IsAtLeastDisjunct m y w ↔ logicAtLeast m (fun i ↦ decide (y i = 1)) = w := by
  set c := (Finset.univ.filter fun i : Fin n ↦ decide (y i = 1) = true).card
  have hsum : ∑ i, y i = (c : ℝ) := sum_eq_card_filter_of_isBinary hy
  cases w
  · rw [isAtLeastDisjunct_false_iff, hsum, logicAtLeast_eq_false_iff]
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hnot
      have hmle : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.le_of_not_lt hnot
      linarith
    · have hc1 : ((c + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      push_cast at hc1; linarith
  · rw [isAtLeastDisjunct_true_iff, hsum, logicAtLeast_eq_true_iff]; exact_mod_cast Iff.rfl

/-- Sharpness of `Optimization.IsBinary` in `isAtLeastDisjunct_iff`: at fractional `y = 1 / 2`
(`n = 1, m = 1`), neither disjunct of `IsAtLeastDisjunct 1 y w` holds. -/
theorem not_isAtLeastDisjunct_half (w : Bool) :
    ¬ IsAtLeastDisjunct 1 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) w := by cases w <;> simp; norm_num

end CNFToMIP

end Papers.arxiv_2501_06353
