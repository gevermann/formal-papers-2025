module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bártek, Ahmed Bhayat, Robin
   Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath,
   Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov, "The Vampire
   Diary", arXiv:2506.03030, https://arxiv.org/abs/2506.03030. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# New Capabilities: Arithmetic Reasoning, FOOL Boolean Sort, and Synthesis

This module formalizes the logical and arithmetic inference-rule properties presented in
Section 4 of *The Vampire Diary* (`arXiv:2506.03030`):

* Section 4.1 (`main.tex:476-498`): ALASCA linear arithmetic rewriting (`main.tex:480`),
  arithmetic subterm generalization (`main.tex:492`), and theory instantiation via SMT models
  (`main.tex:495-496`).
* Section 4.4 (`main.tex:531-545`): The FOOL Boolean sort two-element domain axiom and case-split
  inference rule (`main.tex:536-538`).
* Section 4.5 (`main.tex:546-552`): Relational input-output specification satisfaction and program
  synthesis via Skolemization (`main.tex:548-550`).

## Main results

* `alasca_rewrite_equiv` and `alasca_superposition_step`: Linear arithmetic superposition rewrite
  modulo real linear arithmetic (`main.tex:480`).
* `arith_subterm_generalization`, `arith_linear_generalization`, and
  `not_arith_linear_generalization_zero`: Equivalence `(∀ x y : ℝ, P (3 * x + y)) ↔ ∀ x : ℝ, P x`,
  its general nonzero-coefficient version, and sharpness at zero coefficients (`main.tex:492`).
* `theory_instantiation_example_model`, `theory_instantiation_example`,
  `theory_instantiation_example_iff`, `theory_instantiation_sound`, and
  `theory_instantiation_unique_model_iff`: Soundness and unique-model characterization of theory
  instantiation, instantiated on `∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1` (`main.tex:495-496`).
* `fool_boolean_domain_axiom`, `fool_boolean_case_split_iff`, and `fool_boolean_refutation_rule`:
  Two-element domain axiom and inference rule for the Boolean sort (`main.tex:536-538`).
* `synthesis_skolem_equiv`: Equivalence between `∀ x, ∃ y, R x y` and existence of a realizing
  function `f : α → β` (`main.tex:548-550`).
-/

public section

namespace Papers.arxiv_2506_03030

section ArithmeticReasoning

/-- Equivalence behind ALASCA linear arithmetic rewriting (`main.tex:480`): a zero-normalized
equation `0 = x + a - b` is logically equivalent to the oriented rewrite rule `b = x + a`. -/
theorem alasca_rewrite_equiv (x a b : ℝ) : (0 = x + a - b) ↔ (b = x + a) := by
  constructor <;> intro h <;> linarith

/-- Soundness of an ALASCA superposition rewrite modulo linear real arithmetic (`main.tex:480`):
a linear equation `0 = s - t` rewrites any occurrence of `t` inside a predicate `P` to `s`. -/
theorem alasca_superposition_step (P : ℝ → Prop) {s t : ℝ} (hEq : 0 = s - t) (ht : P t) :
    P s := by
  have hst : s = t := by linarith
  rwa [hst]

/-- Arithmetic subterm generalization example from Section 4.1 (`main.tex:492`):
`∀ x y : ℝ, P (3 * x + y)` is logically equivalent to `∀ x : ℝ, P x`. -/
theorem arith_subterm_generalization (P : ℝ → Prop) :
    (∀ x y : ℝ, P (3 * x + y)) ↔ (∀ x : ℝ, P x) := by
  constructor
  · intro h x
    simpa using h 0 x
  · intro h x y
    exact h (3 * x + y)

/-- General nonzero linear subterm generalization over `ℝ` (`main.tex:492`): whenever at least one
coefficient `a, b : ℝ` is nonzero, `∀ x y : ℝ, P (a * x + b * y)` is equivalent to
`∀ z : ℝ, P z`. -/
theorem arith_linear_generalization {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (P : ℝ → Prop) :
    (∀ x y : ℝ, P (a * x + b * y)) ↔ (∀ z : ℝ, P z) := by
  constructor
  · intro h z
    rcases hab with ha | hb
    · have h' := h (z / a) 0
      simpa [mul_div_cancel₀ _ ha] using h'
    · have h' := h 0 (z / b)
      simpa [mul_div_cancel₀ _ hb] using h'
  · intro h x y
    exact h (a * x + b * y)

/-- Sharpness of the nonzero-coefficient condition in `arith_linear_generalization`: when both
coefficients are `0`, `∀ x y : ℝ, P (0 * x + 0 * y)` does not imply `∀ z : ℝ, P z`. -/
theorem not_arith_linear_generalization_zero :
    ∃ P : ℝ → Prop, (∀ x y : ℝ, P (0 * x + 0 * y)) ∧ ¬ (∀ z : ℝ, P z) := by
  refine ⟨fun z ↦ z = 0, ?_, ?_⟩
  · intro x y
    simp
  · intro h
    have h1 : (1 : ℝ) = 0 := h 1
    norm_num at h1

/-- Unique integer model characterization for the theory instantiation example in Section 4.1
(`main.tex:496`): over `ℤ`, `¬ (0 > 3 * x ∨ x ≥ 1)` holds if and only if `x = 0`. -/
theorem theory_instantiation_example_model (x : ℤ) :
    ¬ (0 > 3 * x ∨ x ≥ 1) ↔ x = 0 := by
  constructor <;> intro h <;> omega

/-- General soundness of theory instantiation (`main.tex:495-496`): if a clause `∀ x, P x ∨ A x`
holds and an SMT solver returns a model `c` satisfying `¬ A c`, then `P c` follows. -/
theorem theory_instantiation_sound {α : Type*} (P A : α → Prop) {c : α}
    (hModel : ¬ A c) (hClause : ∀ x : α, P x ∨ A x) : P c :=
  (hClause c).resolve_right hModel

/-- Unique-model equivalence for theory instantiation (`main.tex:496`): when `c` is the unique
element satisfying `¬ A x`, the quantified clause `∀ x, P x ∨ A x` is logically equivalent to its
instance `P c`. -/
theorem theory_instantiation_unique_model_iff {α : Type*} (P A : α → Prop) {c : α}
    (hUnique : ∀ x : α, ¬ A x ↔ x = c) :
    (∀ x : α, P x ∨ A x) ↔ P c := by
  constructor
  · exact theory_instantiation_sound P A ((hUnique c).mpr rfl)
  · intro hc x
    classical
    by_cases hA : A x
    · exact Or.inr hA
    · left
      exact ((hUnique x).mp hA) ▸ hc

/-- Theory instantiation example from Section 4.1 (`main.tex:496`): instantiating
`∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1` with the unique SMT model `{x ↦ 0}` simplifies it to `P 0`. -/
theorem theory_instantiation_example (P : ℤ → Prop) :
    (∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1) → P 0 :=
  theory_instantiation_sound P (fun x ↦ 0 > 3 * x ∨ x ≥ 1)
    ((theory_instantiation_example_model 0).mpr rfl)

/-- Full logical equivalence of the Section 4.1 theory instantiation example (`main.tex:496`):
because `x = 0` is the unique integer model of `¬ (0 > 3 * x ∨ x ≥ 1)`, the clause
`∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1` is equivalent to `P 0`. -/
theorem theory_instantiation_example_iff (P : ℤ → Prop) :
    (∀ x : ℤ, P x ∨ 0 > 3 * x ∨ x ≥ 1) ↔ P 0 :=
  theory_instantiation_unique_model_iff P (fun x ↦ 0 > 3 * x ∨ x ≥ 1)
    theory_instantiation_example_model

/-- Joint non-vacuity witness for the Section 4.1 arithmetic reasoning rules on non-trivial
predicates over `ℝ` and `ℤ`. -/
theorem arithmetic_rules_nonvacuity :
    (∀ x y : ℝ, (3 * x + y) ^ 2 ≥ 0) ∧
    (∀ x : ℤ, (x % 2 = 0) ∨ 0 > 3 * x ∨ x ≥ 1) ∧
    ((0 : ℤ) % 2 = 0) := by
  refine ⟨?_, ?_, by norm_num⟩
  · exact (arith_subterm_generalization (fun z ↦ z ^ 2 ≥ 0)).mpr (fun x ↦ sq_nonneg x)
  · exact (theory_instantiation_example_iff (fun x : ℤ ↦ x % 2 = 0)).mpr (by norm_num)

end ArithmeticReasoning

section BeyondFirstOrderAndSynthesis

/-- FOOL Boolean sort two-element domain axiom (`main.tex:536`): `∀ x : o, x = 0 ∨ x = 1`,
formalized on canonical `Bool`. -/
theorem fool_boolean_domain_axiom (x : Bool) : x = false ∨ x = true := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- FOOL Boolean sort case-splitting equivalence (`main.tex:536-538`): universal quantification
over the two-element Boolean sort is equivalent to checking both truth values. -/
theorem fool_boolean_case_split_iff (P : Bool → Prop) :
    (∀ x : Bool, P x) ↔ P false ∧ P true := by
  constructor
  · intro h
    exact ⟨h false, h true⟩
  · rintro ⟨hf, ht⟩ x
    rcases fool_boolean_domain_axiom x with rfl | rfl
    · exact hf
    · exact ht

/-- FOOL Boolean sort refutation rule (`main.tex:536-538`): refuting both truth-value instances
`false` and `true` refutes `∃ x : Bool, P x`. -/
theorem fool_boolean_refutation_rule (P : Bool → Prop)
    (hf : ¬ P false) (ht : ¬ P true) : ¬ ∃ x : Bool, P x := by
  rintro ⟨x, hx⟩
  rcases fool_boolean_domain_axiom x with rfl | rfl
  · exact hf hx
  · exact ht hx

/-- Relational specification and program synthesis equivalence (`main.tex:548-550`):
a specification `∀ x, ∃ y, R x y` holds if and only if there exists a function `f : α → β`
computing a valid output `f x` for every input `x`. -/
theorem synthesis_skolem_equiv {α β : Type*} (R : α → β → Prop) :
    (∀ x : α, ∃ y : β, R x y) ↔ ∃ f : α → β, ∀ x : α, R x (f x) :=
  ⟨fun h ↦ ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec⟩,
   fun ⟨f, hf⟩ x ↦ ⟨f x, hf x⟩⟩

/-- Concrete non-degenerate synthesis witness (`main.tex:548-550`): for the relational
specification `R x y := y > x` on `ℤ`, the successor function `fun x ↦ x + 1` realizes
`∀ x : ℤ, ∃ y : ℤ, y > x`. -/
theorem synthesis_witness_int_gt :
    ∃ f : ℤ → ℤ, ∀ x : ℤ, f x > x :=
  (synthesis_skolem_equiv (fun x y : ℤ ↦ y > x)).mp (fun x ↦ ⟨x + 1, by omega⟩)

end BeyondFirstOrderAndSynthesis

end Papers.arxiv_2506_03030

end
