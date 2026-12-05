module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chih-Cheng Rex Yuan, Bow-Yaw Wang,
   "SAT-Solving the Poset Cover Problem", arXiv:2505.04013, https://arxiv.org/abs/2505.04013.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04013/README.md.
-/

public import Papers.arxiv_2505_04013.Connectivity
public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF

import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Prod

/-!
# SAT Reduction for the Poset Cover Problem

This module formalizes Section 3 (Reduction to SAT) of Chih-Cheng Rex Yuan and Bow-Yaw Wang,
*"SAT-Solving the Poset Cover Problem"* (`arXiv:2505.04013`), directly on the canonical
propositional formula carrier `Cslib.Logic.PL.Proposition` (evaluated via
`Cslib.Logic.PL.Proposition.eval` and bridged to 3-CNF `Cslib.Logic.PL.CNF.Satisfiable` via
`Cslib.Logic.PL.Proposition.tseitinCNF`).

## Main definitions

- `Papers.arxiv_2505_04013.SatAtom`, `Papers.arxiv_2505_04013.PosetAtom`: propositional
  variables `X_{x,y}^P` and `X_{x,y}^L` (`main.tex:288, 413-421`).
- `Papers.arxiv_2505_04013.posetAxiomsFormula`, `Papers.arxiv_2505_04013.linearFormula`,
  `Papers.arxiv_2505_04013.linExtFormula`: Section 3.1 basic constraints (`main.tex:290-310`).
- `Papers.arxiv_2505_04013.naiveFormula`, `Papers.arxiv_2505_04013.swapGraphFormula`:
  Section 3.2 naive and swap-graph SAT encodings (`main.tex:313-388`).
- `Papers.arxiv_2505_04013.xorLinearFormula`,
  `Papers.arxiv_2505_04013.linExtContrapositiveFormula`,
  `Papers.arxiv_2505_04013.skipLLinExtFormula`,
  `Papers.arxiv_2505_04013.skipLNaiveFormula`,
  `Papers.arxiv_2505_04013.skipLSwapGraphFormula`: Section 3.3 improvements (`main.tex:403-421`).

## Main results

- `Papers.arxiv_2505_04013.naiveFormula_satisfiable_iff_indexed_cover`,
  `Papers.arxiv_2505_04013.naiveFormula_satisfiable_iff_exists_cover_le`,
  `Papers.arxiv_2505_04013.naiveFormula_satisfiable_iff_minCoverCard_le`, and
  `Papers.arxiv_2505_04013.naiveFormula_tseitinCNF_satisfiable_iff`: Section 3.2.1 Theorem 1
  (`main.tex:332-334`).
- `Papers.arxiv_2505_04013.swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable`,
  `Papers.arxiv_2505_04013.swapGraphFormula_eval_iff_naiveFormula_eval_of_active`,
  `Papers.arxiv_2505_04013.swapGraphFormula_eval_iff_naiveFormula_eval_of_min`,
  `Papers.arxiv_2505_04013.counterexample_proposition1_model_level`, and
  `Papers.arxiv_2505_04013.counterexample_proposition1_empty`: Section 3.2.2 Proposition 1
  (`main.tex:392-397`) equisatisfiability, active/minimal model equivalence, and counterexamples
  clarifying non-minimal and empty-input cases.
- `Papers.arxiv_2505_04013.xorEncoding_eval`: Section 3.3.2 XOR encoding (`main.tex:403-411`).
- `Papers.arxiv_2505_04013.linExtFormula_contrapositive_eval`,
  `Papers.arxiv_2505_04013.linExtFormula_skipL_eval`,
  `Papers.arxiv_2505_04013.skipLNaiveFormula_satisfiable_iff`, and
  `Papers.arxiv_2505_04013.skipLSwapGraphFormula_satisfiable_iff`: Section 3.3.3 skipping `L`
  (`main.tex:413-421`).
-/

public section

universe u

namespace Papers.arxiv_2505_04013

open Cslib.Logic.PL

/-! ### Propositional Combinators on `Cslib.Logic.PL.Proposition` -/

section PropCombinators

variable {Atom : Type*}

/-- Finite conjunction `⋀_{φ ∈ fs} φ` of a list of propositional formulas. -/
def bigAnd : List (Proposition Atom) → Proposition Atom
  | [] => Proposition.verum
  | φ :: fs => Proposition.and φ (bigAnd fs)

/-- Finite disjunction `⋁_{φ ∈ fs} φ` of a list of propositional formulas. -/
def bigOr : List (Proposition Atom) → Proposition Atom
  | [] => Proposition.falsum
  | φ :: fs => Proposition.or φ (bigOr fs)

/-- Propositional exclusive-or `A ⊕ B := (A ∧ ¬B) ∨ (¬A ∧ B)`. -/
def propXor (A B : Proposition Atom) : Proposition Atom :=
  Proposition.or (Proposition.and A (Proposition.neg B)) (Proposition.and (Proposition.neg A) B)

/-- Classical Boolean satisfiability of a propositional formula `φ : Proposition Atom`. -/
def PropSat (φ : Proposition Atom) : Prop :=
  ∃ v : Atom → Bool, φ.eval v = true

/-- Characterization of `PropSat φ`. -/
theorem propSat_iff (φ : Proposition Atom) : PropSat φ ↔ ∃ v : Atom → Bool, φ.eval v = true :=
  Iff.rfl

/-- Bridge to 3-CNF satisfiability in `CslibFrontier.Logics.Propositional.CNF`:
`PropSat φ` iff `φ.tseitinCNF.Satisfiable`. -/
theorem propSat_iff_tseitinCNF_satisfiable (φ : Proposition Atom) :
    PropSat φ ↔ φ.tseitinCNF.Satisfiable :=
  (Proposition.satisfiable_tseitinCNF_iff φ).symm

/-- Boolean evaluation of `Proposition.verum`. -/
theorem eval_verum_bool (v : Atom → Bool) :
    (Proposition.verum : Proposition Atom).eval v = true := by
  simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.not_false, Bool.true_or]

/-- Boolean evaluation of `Proposition.neg`. -/
theorem eval_neg_bool (v : Atom → Bool) (A : Proposition Atom) :
    (Proposition.neg A).eval v = !A.eval v := by
  simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.or_false]

/-- Evaluation of `bigAnd` under a Boolean valuation. -/
theorem eval_bigAnd_bool (v : Atom → Bool) (fs : List (Proposition Atom)) :
    (bigAnd fs).eval v = true ↔ ∀ f ∈ fs, f.eval v = true := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ fs ih =>
    simp only [bigAnd, Proposition.eval_and_bool, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp, ih]

/-- Evaluation of `bigOr` under a Boolean valuation. -/
theorem eval_bigOr_bool (v : Atom → Bool) (fs : List (Proposition Atom)) :
    (bigOr fs).eval v = true ↔ ∃ f ∈ fs, f.eval v = true := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ fs ih =>
    simp only [bigOr, Proposition.eval_or_bool, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp, ih]

/-- Evaluation of `propXor` under a Boolean valuation. -/
theorem eval_propXor_bool (v : Atom → Bool) (A B : Proposition Atom) :
    (propXor A B).eval v = xor (A.eval v) (B.eval v) := by
  simp only [propXor, Proposition.eval_or_bool, Proposition.eval_and_bool, eval_neg_bool]
  cases A.eval v <;> cases B.eval v <;> rfl

/-- Boolean evaluation of `bigAnd` over a `Finset.toList` map. -/
theorem eval_bigAnd_toList_map {α : Type*} (v : Atom → Bool) (s : Finset α)
    (f : α → Proposition Atom) :
    (bigAnd (s.toList.map f)).eval v = true ↔ ∀ a ∈ s, (f a).eval v = true := by
  rw [eval_bigAnd_bool]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Boolean evaluation of `bigOr` over a `Finset.toList` map. -/
theorem eval_bigOr_toList_map {α : Type*} (v : Atom → Bool) (s : Finset α)
    (f : α → Proposition Atom) :
    (bigOr (s.toList.map f)).eval v = true ↔ ∃ a ∈ s, (f a).eval v = true := by
  rw [eval_bigOr_bool]
  simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and]

end PropCombinators

/-! ### Section 3.1: Variable Semantics, Poset Axioms, and Linearization Constraints -/

section BasicConstraints

variable {Ω : Type u} {Atom : Type*}

/-- Finite set of all distinct ordered pairs `(x, y)` with `x ≠ y` in `Ω`. -/
noncomputable def distinctPairs [Fintype Ω] : Finset (Ω × Ω) := by
  classical
  exact Finset.univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2)

/-- Membership in `distinctPairs`. -/
theorem mem_distinctPairs_iff [Fintype Ω] (p : Ω × Ω) :
    p ∈ (distinctPairs (Ω := Ω)) ↔ p.1 ≠ p.2 := by
  classical
  simp only [distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finite set of all pairwise distinct triples `(x, y, z)` in `Ω`. -/
noncomputable def distinctTriples [Fintype Ω] : Finset (Ω × Ω × Ω) := by
  classical
  exact Finset.univ.filter (fun t : Ω × Ω × Ω ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)

/-- Membership in `distinctTriples`. -/
theorem mem_distinctTriples_iff [Fintype Ω] (t : Ω × Ω × Ω) :
    t ∈ (distinctTriples (Ω := Ω)) ↔ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  classical
  simp only [distinctTriples, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Antisymmetry constraint (Section 3.1.2, `main.tex:293`):
`⋀_{x ≠ y ∈ Ω} ¬ (X_{x,y} ∧ X_{y,x})`. -/
noncomputable def antisymmFormula [Fintype Ω] (var : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  bigAnd ((distinctPairs (Ω := Ω)).toList.map fun p ↦
    Proposition.neg (Proposition.and (var p.1 p.2) (var p.2 p.1)))

/-- Transitivity constraint (Section 3.1.2, `main.tex:297-298`):
`⋀_{x ≠ y ≠ z ∈ Ω} (X_{x,y} ∧ X_{y,z} → X_{x,z})`. -/
noncomputable def transFormula [Fintype Ω] (var : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  bigAnd ((distinctTriples (Ω := Ω)).toList.map fun t ↦
    Proposition.imp (Proposition.and (var t.1 t.2.1) (var t.2.1 t.2.2)) (var t.1 t.2.2))

/-- Combined poset axioms constraint (Section 3.1.2, `main.tex:290-299`). -/
noncomputable def posetAxiomsFormula [Fintype Ω] (var : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  Proposition.and (antisymmFormula var) (transFormula var)

/-- Linearity (totality) constraint (Section 3.1.2, `main.tex:302`):
`⋀_{x ≠ y ∈ Ω} (X_{x,y} ∨ X_{y,x})`. -/
noncomputable def linearFormula [Fintype Ω] (var : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  bigAnd ((distinctPairs (Ω := Ω)).toList.map fun p ↦
    Proposition.or (var p.1 p.2) (var p.2 p.1))

/-- Linear poset axioms constraint (Section 3.1.2, `main.tex:290-303`). -/
noncomputable def linearPosetAxiomsFormula [Fintype Ω] (var : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  Proposition.and (posetAxiomsFormula var) (linearFormula var)

/-- XOR linearity constraint (Section 3.3.2, `main.tex:410`):
`⋀_{x ≠ y ∈ Ω} (X_{x,y} ⊕ X_{y,x})`. -/
noncomputable def xorLinearFormula [Fintype Ω] (var : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  bigAnd ((distinctPairs (Ω := Ω)).toList.map fun p ↦ propXor (var p.1 p.2) (var p.2 p.1))

/-- Linearization constraint `P ⊑ L` (Section 3.1.3, `main.tex:308`):
`⋀_{x ≠ y ∈ Ω} (X_{x,y}^P → X_{x,y}^L)`. -/
noncomputable def linExtFormula [Fintype Ω] (varP varL : Ω → Ω → Proposition Atom) :
    Proposition Atom :=
  bigAnd ((distinctPairs (Ω := Ω)).toList.map fun p ↦
    Proposition.imp (varP p.1 p.2) (varL p.1 p.2))

/-- Contrapositive linearization constraint (Section 3.3.3, `main.tex:418`):
`⋀_{x ≠ y ∈ Ω} (¬ X_{x,y}^L → ¬ X_{x,y}^P)`. -/
noncomputable def linExtContrapositiveFormula [Fintype Ω]
    (varP varL : Ω → Ω → Proposition Atom) : Proposition Atom :=
  bigAnd ((distinctPairs (Ω := Ω)).toList.map fun p ↦
    Proposition.imp (Proposition.neg (varL p.1 p.2)) (Proposition.neg (varP p.1 p.2)))

/-- Skipping-`L` linearization constraint (Section 3.3.3, `main.tex:420`):
`⋀_{(x, y) ∈ (≤_L)ᶜ} ¬ X_{x,y}^P`. -/
noncomputable def skipLLinExtFormula [Fintype Ω] (varP : Ω → Ω → Proposition Atom)
    (L : LinearPoset Ω) : Proposition Atom := by
  classical
  exact bigAnd ((Finset.univ.filter fun p : Ω × Ω ↦ ¬ L.le p.1 p.2).toList.map fun p ↦
    Proposition.neg (varP p.1 p.2))

/-- Evaluation of `antisymmFormula`. -/
theorem eval_antisymmFormula_iff [Fintype Ω] (var : Ω → Ω → Proposition Atom)
    (v : Atom → Bool) :
    (antisymmFormula var).eval v = true ↔
      ∀ x y : Ω, x ≠ y → ¬ ((var x y).eval v = true ∧ (var y x).eval v = true) := by
  rw [antisymmFormula, eval_bigAnd_toList_map]
  simp only [mem_distinctPairs_iff, eval_neg_bool, Proposition.eval_and_bool, Bool.not_eq_true',
    Bool.and_eq_false_iff, Prod.forall]
  constructor
  · intro h x y hne ⟨h1, h2⟩
    rcases h x y hne with h' | h'
    · rw [h1] at h'; cases h'
    · rw [h2] at h'; cases h'
  · intro h x y hne
    cases hx : (var x y).eval v <;> cases hy : (var y x).eval v
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h x y hne ⟨hx, hy⟩).elim

/-- Evaluation of `transFormula`. -/
theorem eval_transFormula_iff [Fintype Ω] (var : Ω → Ω → Proposition Atom) (v : Atom → Bool) :
    (transFormula var).eval v = true ↔
      ∀ x y z : Ω, x ≠ y → y ≠ z → x ≠ z →
        (var x y).eval v = true → (var y z).eval v = true → (var x z).eval v = true := by
  rw [transFormula, eval_bigAnd_toList_map]
  simp only [mem_distinctTriples_iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Prod.forall]
  constructor
  · intro h x y z hxy hyz hxz h1 h2
    rcases h x y z ⟨hxy, hyz, hxz⟩ with (h' | h') | h'
    · rw [h1] at h'; cases h'
    · rw [h2] at h'; cases h'
    · exact h'
  · intro h x y z ⟨hxy, hyz, hxz⟩
    cases h1 : (var x y).eval v <;> cases h2 : (var y z).eval v
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (h x y z hxy hyz hxz h1 h2)

/-- Evaluation of `linearFormula`. -/
theorem eval_linearFormula_iff [Fintype Ω] (var : Ω → Ω → Proposition Atom) (v : Atom → Bool) :
    (linearFormula var).eval v = true ↔
      ∀ x y : Ω, x ≠ y → (var x y).eval v = true ∨ (var y x).eval v = true := by
  rw [linearFormula, eval_bigAnd_toList_map]
  simp only [mem_distinctPairs_iff, Proposition.eval_or_bool, Bool.or_eq_true, Prod.forall]

/-- **Section 3.3.2 XOR Encoding Equivalence** (`main.tex:403-411`):
`(antisymmFormula var ∧ linearFormula var)` evaluates identically to `xorLinearFormula var`
under every Boolean valuation `v`. -/
theorem xorEncoding_eval [Fintype Ω] (var : Ω → Ω → Proposition Atom) (v : Atom → Bool) :
    (Proposition.and (antisymmFormula var) (linearFormula var)).eval v =
      (xorLinearFormula var).eval v := by
  apply Bool.eq_iff_iff.mpr
  rw [Proposition.eval_and_bool, Bool.and_eq_true, eval_antisymmFormula_iff,
    eval_linearFormula_iff, xorLinearFormula, eval_bigAnd_toList_map]
  simp only [mem_distinctPairs_iff, eval_propXor_bool, Prod.forall]
  constructor
  · rintro ⟨hanti, hlin⟩ x y hne
    have hna := hanti x y hne
    have hlo := hlin x y hne
    cases hx : (var x y).eval v <;> cases hy : (var y x).eval v
    · simp only [hx, hy, Bool.false_eq_true, or_self] at hlo
    · rfl
    · rfl
    · exact (hna ⟨hx, hy⟩).elim
  · intro hxor
    refine ⟨fun x y hne ⟨h1, h2⟩ ↦ ?_, fun x y hne ↦ ?_⟩
    · have h := hxor x y hne
      rw [h1, h2] at h
      cases h
    · have h := hxor x y hne
      cases hx : (var x y).eval v <;> cases hy : (var y x).eval v
      · rw [hx, hy] at h; cases h
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl

/-- Evaluation of `linExtFormula`. -/
theorem eval_linExtFormula_iff [Fintype Ω] (varP varL : Ω → Ω → Proposition Atom)
    (v : Atom → Bool) :
    (linExtFormula varP varL).eval v = true ↔
      ∀ x y : Ω, x ≠ y → (varP x y).eval v = true → (varL x y).eval v = true := by
  rw [linExtFormula, eval_bigAnd_toList_map]
  simp only [mem_distinctPairs_iff, Proposition.eval_imp_bool, Bool.or_eq_true,
    Bool.not_eq_true', Prod.forall]
  constructor
  · intro h x y hne hP
    rcases h x y hne with h' | h'
    · rw [hP] at h'; cases h'
    · exact h'
  · intro h x y hne
    cases hP : (varP x y).eval v
    · exact Or.inl rfl
    · exact Or.inr (h x y hne hP)

/-- **Section 3.3.3 Skipping `L`, Step 1 (Contrapositive)** (`main.tex:416-418`):
`linExtFormula varP varL` and `linExtContrapositiveFormula varP varL` evaluate identically under
every Boolean valuation `v`. -/
theorem linExtFormula_contrapositive_eval [Fintype Ω] (varP varL : Ω → Ω → Proposition Atom)
    (v : Atom → Bool) :
    (linExtFormula varP varL).eval v = (linExtContrapositiveFormula varP varL).eval v := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_linExtFormula_iff, linExtContrapositiveFormula, eval_bigAnd_toList_map]
  simp only [mem_distinctPairs_iff, Prod.forall]
  have hstep : ∀ x y : Ω,
      (Proposition.imp (Proposition.neg (varL x y)) (Proposition.neg (varP x y))).eval v = true ↔
        ((varP x y).eval v = true → (varL x y).eval v = true) := by
    intro x y
    rw [Proposition.eval_imp_bool, eval_neg_bool, eval_neg_bool]
    cases (varP x y).eval v <;> cases (varL x y).eval v <;> decide
  simp only [hstep]

/-- **Section 3.3.3 Skipping `L`, Step 2 (Substituting `L`)** (`main.tex:418-420`):
Whenever `varL` evaluates according to the given order relation `L.le` on distinct pairs,
`linExtFormula varP varL` evaluates identically to `skipLLinExtFormula varP L`. -/
theorem linExtFormula_skipL_eval [Fintype Ω] (varP varL : Ω → Ω → Proposition Atom)
    (L : LinearPoset Ω) (v : Atom → Bool)
    (hL : ∀ x y : Ω, x ≠ y → ((varL x y).eval v = true ↔ L.le x y)) :
    (linExtFormula varP varL).eval v = (skipLLinExtFormula varP L).eval v := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [eval_linExtFormula_iff, skipLLinExtFormula, eval_bigAnd_toList_map]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_neg_bool, Bool.not_eq_true',
    Prod.forall]
  constructor
  · intro h x y hnle
    have hne : x ≠ y := fun heq ↦ hnle (heq ▸ L.le_refl x)
    cases hP : (varP x y).eval v
    · rfl
    · exact (hnle ((hL x y hne).mp (h x y hne hP))).elim
  · intro h x y hne hP
    rw [hL x y hne]
    by_contra hnle
    have hfalse := h x y hnle
    rw [hP] at hfalse
    cases hfalse

/-- Evaluation of `skipLLinExtFormula` directly in terms of `L.le`. -/
theorem eval_skipLLinExtFormula_iff [Fintype Ω] (varP : Ω → Ω → Proposition Atom)
    (L : LinearPoset Ω) (v : Atom → Bool) :
    (skipLLinExtFormula varP L).eval v = true ↔
      ∀ x y : Ω, x ≠ y → (varP x y).eval v = true → L.le x y := by
  classical
  rw [skipLLinExtFormula, eval_bigAnd_toList_map]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_neg_bool, Bool.not_eq_true',
    Prod.forall]
  constructor
  · intro h x y _ hP
    by_contra hnle
    have hfalse := h x y hnle
    rw [hP] at hfalse
    cases hfalse
  · intro h x y hnle
    have hne : x ≠ y := fun heq ↦ hnle (heq ▸ L.le_refl x)
    cases hP : (varP x y).eval v
    · rfl
    · exact (hnle (h x y hne hP)).elim

/-- Decode a `Poset Ω` from a Boolean valuation satisfying `posetAxiomsFormula`. -/
def decodePosetOfVar [Fintype Ω] (var : Ω → Ω → Proposition Atom) (v : Atom → Bool)
    (hax : (posetAxiomsFormula var).eval v = true) : Poset Ω where
  le x y := x = y ∨ (x ≠ y ∧ (var x y).eval v = true)
  le_refl x := Or.inl rfl
  le_trans := by
    rw [posetAxiomsFormula, Proposition.eval_and_bool, Bool.and_eq_true,
      eval_antisymmFormula_iff, eval_transFormula_iff] at hax
    rintro x y z (rfl | ⟨hxy, h1⟩) (rfl | ⟨hyz, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hyz, h2⟩
    · exact Or.inr ⟨hxy, h1⟩
    · by_cases hxz : x = z
      · subst hxz
        exact (hax.1 x y hxy ⟨h1, h2⟩).elim
      · exact Or.inr ⟨hxz, hax.2 x y z hxy hyz hxz h1 h2⟩
  le_antisymm := by
    rw [posetAxiomsFormula, Proposition.eval_and_bool, Bool.and_eq_true,
      eval_antisymmFormula_iff] at hax
    rintro x y (rfl | ⟨hxy, h1⟩) (h | ⟨hyx, h2⟩)
    · rfl
    · exact (hyx rfl).elim
    · exact h.symm
    · exact (hax.1 x y hxy ⟨h1, h2⟩).elim

/-- On distinct pairs, `decodePosetOfVar` recovers the exact Boolean value of `var x y`. -/
theorem decodePosetOfVar_le_iff_of_ne [Fintype Ω] (var : Ω → Ω → Proposition Atom)
    (v : Atom → Bool) (hax : (posetAxiomsFormula var).eval v = true) {x y : Ω} (hne : x ≠ y) :
    (decodePosetOfVar var v hax).le x y ↔ (var x y).eval v = true := by
  simp only [decodePosetOfVar, hne, false_or, ne_eq, not_false_eq_true, true_and]

/-- Any `Poset Ω` satisfies `posetAxiomsFormula` when `var x y` evaluates to `decide (P.le x y)`. -/
theorem eval_posetAxiomsFormula_of_poset [Fintype Ω] (var : Ω → Ω → Proposition Atom)
    (v : Atom → Bool) (P : Poset Ω)
    (hP : ∀ x y : Ω, x ≠ y → ((var x y).eval v = true ↔ P.le x y)) :
    (posetAxiomsFormula var).eval v = true := by
  rw [posetAxiomsFormula, Proposition.eval_and_bool, Bool.and_eq_true,
    eval_antisymmFormula_iff, eval_transFormula_iff]
  refine ⟨fun x y hne ⟨h1, h2⟩ ↦ ?_, fun x y z hxy hyz hxz h1 h2 ↦ ?_⟩
  · exact hne (P.le_antisymm ((hP x y hne).mp h1) ((hP y x hne.symm).mp h2))
  · exact (hP x z hxz).mpr (P.le_trans ((hP x y hxy).mp h1) ((hP y z hyz).mp h2))

/-- Any `LinearPoset Ω` satisfies `linearPosetAxiomsFormula`. -/
theorem eval_linearPosetAxiomsFormula_of_linearPoset [Fintype Ω]
    (var : Ω → Ω → Proposition Atom) (v : Atom → Bool) (L : LinearPoset Ω)
    (hL : ∀ x y : Ω, x ≠ y → ((var x y).eval v = true ↔ L.le x y)) :
    (linearPosetAxiomsFormula var).eval v = true := by
  rw [linearPosetAxiomsFormula, Proposition.eval_and_bool, Bool.and_eq_true, eval_linearFormula_iff]
  refine ⟨eval_posetAxiomsFormula_of_poset var v L.toPoset hL, fun x y hne ↦ ?_⟩
  rcases L.le_total x y with hxy | hyx
  · exact Or.inl ((hL x y hne).mpr hxy)
  · exact Or.inr ((hL y x hne.symm).mpr hyx)

end BasicConstraints

/-! ### Section 3.2: Naive Method, Swap Graph Method, Theorem 1, and Proposition 1 -/

section ProblemEncodings

variable {Ω : Type u}

/-- Propositional atoms for the full Section 3.1–3.2 SAT encoding (`main.tex:288, 316`):
- `poset i x y` encodes `X_{x,y}^{P_i}` for the `i`-th cover poset (`i : Fin k`),
- `lin L x y` encodes `X_{x,y}^L` for each linear poset `L`. -/
inductive SatAtom (Ω : Type u) (k : ℕ) : Type u where
  /-- Order variable `X_{x,y}^{P_i}` for the `i`-th poset in the cover. -/
  | poset (i : Fin k) (x y : Ω)
  /-- Order variable `X_{x,y}^L` for a linear poset `L`. -/
  | lin (L : LinearPoset Ω) (x y : Ω)

/-- Variable formula `X_{x,y}^{P_i}` in `Proposition (SatAtom Ω k)`. -/
def varPoset (k : ℕ) (i : Fin k) (x y : Ω) : Proposition (SatAtom Ω k) :=
  Proposition.atom (SatAtom.poset i x y)

/-- Variable formula `X_{x,y}^L` in `Proposition (SatAtom Ω k)`. -/
def varLin (k : ℕ) (L : LinearPoset Ω) (x y : Ω) : Proposition (SatAtom Ω k) :=
  Proposition.atom (SatAtom.lin L x y)

/-- Constraint specifying the given order relation of a linear poset `L` together with its linear
poset axioms (Section 3.2, `main.tex:316`). -/
noncomputable def fixedLinearFormula [Fintype Ω] (k : ℕ) (L : LinearPoset Ω) :
    Proposition (SatAtom Ω k) := by
  classical
  exact Proposition.and (linearPosetAxiomsFormula (varLin k L))
    (bigAnd ((distinctPairs (Ω := Ω)).toList.map fun p ↦
      if L.le p.1 p.2 then varLin k L p.1 p.2 else Proposition.neg (varLin k L p.1 p.2)))

/-- Basic constraints for `k` unknown posets `P_0, ..., P_{k-1}` and all linear posets over `Ω`
(Section 3.1–3.2, `main.tex:290-316`). -/
noncomputable def basicConstraints [Fintype Ω] (k : ℕ) : Proposition (SatAtom Ω k) :=
  Proposition.and
    (bigAnd ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      posetAxiomsFormula (varPoset k i)))
    (bigAnd ((Finset.univ : Finset (LinearPoset Ω)).toList.map fun L ↦
      fixedLinearFormula k L))

/-- Coverage constraint `Υ ⊆ ⋃_{P ∈ C} L(P)` (Section 3.2.1, `main.tex:324`):
`⋀_{L ∈ Υ} ⋁_{i < k} (P_i ⊑ L)`. -/
noncomputable def coverInclusionFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (SatAtom Ω k) := by
  classical
  exact bigAnd ((Finset.univ.filter fun L : LinearPoset Ω ↦ L ∈ Υ).toList.map fun L ↦
    bigOr ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      linExtFormula (varPoset k i) (varLin k L)))

/-- Naive exclusion constraint `⋃_{P ∈ C} L(P) ⊆ Υ` (Section 3.2.1, `main.tex:329`):
`⋀_{L ∈ Υᶜ} ⋀_{i < k} ¬(P_i ⊑ L)`. -/
noncomputable def naiveExclusionFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (SatAtom Ω k) := by
  classical
  exact bigAnd ((Finset.univ.filter fun L : LinearPoset Ω ↦ L ∉ Υ).toList.map fun L ↦
    bigAnd ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      Proposition.neg (linExtFormula (varPoset k i) (varLin k L))))

/-- Swap-graph moat exclusion constraint (Section 3.2.2, `main.tex:387`):
`⋀_{L ∈ moat(Υ)} ⋀_{i < k} ¬(P_i ⊑ L)`. -/
noncomputable def moatExclusionFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (SatAtom Ω k) := by
  classical
  exact bigAnd ((Finset.univ.filter fun L : LinearPoset Ω ↦ L ∈ moat Υ).toList.map fun L ↦
    bigAnd ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      Proposition.neg (linExtFormula (varPoset k i) (varLin k L))))

/-- Full SAT formula for the **Naive Method** (Section 3.2.1, `main.tex:316-334`). -/
noncomputable def naiveFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (SatAtom Ω k) :=
  Proposition.and (basicConstraints k)
    (Proposition.and (coverInclusionFormula Υ k) (naiveExclusionFormula Υ k))

/-- Full SAT formula for the **Swap Graph Method** (Section 3.2.2, `main.tex:385-397`). -/
noncomputable def swapGraphFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (SatAtom Ω k) :=
  Proposition.and (basicConstraints k)
    (Proposition.and (coverInclusionFormula Υ k) (moatExclusionFormula Υ k))

/-- Evaluation of `fixedLinearFormula`. -/
theorem eval_fixedLinearFormula_iff [Fintype Ω] (k : ℕ) (L : LinearPoset Ω)
    (v : SatAtom Ω k → Bool) :
    (fixedLinearFormula k L).eval v = true ↔
      ∀ x y : Ω, x ≠ y → (v (SatAtom.lin L x y) = true ↔ L.le x y) := by
  classical
  rw [fixedLinearFormula, Proposition.eval_and_bool, Bool.and_eq_true, eval_bigAnd_toList_map]
  simp only [mem_distinctPairs_iff, Prod.forall]
  constructor
  · rintro ⟨_, hfix⟩ x y hne
    have h := hfix x y hne
    split_ifs at h with hle
    · exact ⟨fun _ ↦ hle, fun _ ↦ h⟩
    · simp only [eval_neg_bool, varLin, Proposition.eval_atom_bool, Bool.not_eq_true'] at h
      exact ⟨fun ht ↦ by rw [h] at ht; exact Bool.noConfusion ht, fun hle' ↦ (hle hle').elim⟩
  · intro hfix
    refine ⟨eval_linearPosetAxiomsFormula_of_linearPoset (varLin k L) v L hfix, fun x y hne ↦ ?_⟩
    split_ifs with hle
    · exact (hfix x y hne).mpr hle
    · simp only [eval_neg_bool, varLin, Proposition.eval_atom_bool, Bool.not_eq_true']
      cases hv : v (SatAtom.lin L x y)
      · rfl
      · exact (hle ((hfix x y hne).mp hv)).elim

/-- Evaluation of `basicConstraints k`. -/
theorem eval_basicConstraints_iff [Fintype Ω] (k : ℕ) (v : SatAtom Ω k → Bool) :
    (basicConstraints k).eval v = true ↔
      (∀ i : Fin k, (posetAxiomsFormula (varPoset k i)).eval v = true) ∧
      (∀ L : LinearPoset Ω, ∀ x y : Ω, x ≠ y → (v (SatAtom.lin L x y) = true ↔ L.le x y)) := by
  rw [basicConstraints, Proposition.eval_and_bool, Bool.and_eq_true, eval_bigAnd_toList_map,
    eval_bigAnd_toList_map]
  simp only [Finset.mem_univ, true_implies, eval_fixedLinearFormula_iff]

/-- Under `basicConstraints k`, `linExtFormula` for `(i, L)` holds iff `decodePosetOfVar` extends
to `L`. -/
theorem eval_linExtFormula_iff_linearExt [Fintype Ω] {k : ℕ} {v : SatAtom Ω k → Bool}
    (hbasic : (basicConstraints k).eval v = true) (i : Fin k) (L : LinearPoset Ω) :
    (linExtFormula (varPoset k i) (varLin k L)).eval v = true ↔
      LinearExt (decodePosetOfVar (varPoset k i) v
        (((eval_basicConstraints_iff k v).mp hbasic).1 i)) L := by
  have hb := (eval_basicConstraints_iff k v).mp hbasic
  have hax := hb.1 i
  have hL := hb.2 L
  rw [eval_linExtFormula_iff, linearExt_iff]
  constructor
  · intro h x y hxy
    by_cases hne : x = y
    · subst hne; exact L.le_refl x
    · rw [decodePosetOfVar_le_iff_of_ne (varPoset k i) v hax hne] at hxy
      exact (hL x y hne).mp (h x y hne hxy)
  · intro h x y hne hP
    simp only [varLin, Proposition.eval_atom_bool]
    rw [hL x y hne]
    exact h x y ((decodePosetOfVar_le_iff_of_ne (varPoset k i) v hax hne).mpr hP)

/-- Canonical Boolean valuation encoding an indexed family `f : Fin k → Poset Ω` of posets. -/
noncomputable def encodeValuation {k : ℕ} (f : Fin k → Poset Ω) : SatAtom Ω k → Bool := by
  classical
  exact fun
    | SatAtom.poset i x y => decide ((f i).le x y)
    | SatAtom.lin L x y => decide (L.le x y)

/-- `encodeValuation f` always satisfies `basicConstraints k`. -/
theorem eval_basicConstraints_encodeValuation [Fintype Ω] {k : ℕ} (f : Fin k → Poset Ω) :
    (basicConstraints k).eval (encodeValuation f) = true := by
  classical
  rw [eval_basicConstraints_iff]
  refine ⟨fun i ↦ eval_posetAxiomsFormula_of_poset (varPoset k i) (encodeValuation f) (f i)
    (fun x y _ ↦ by simp [varPoset, encodeValuation]),
    fun L x y _ ↦ by simp [encodeValuation]⟩

/-- Decoding `encodeValuation f` recovers `f i` identically. -/
theorem decodePosetOfVar_encodeValuation [Fintype Ω] {k : ℕ} (f : Fin k → Poset Ω) (i : Fin k) :
    decodePosetOfVar (varPoset k i) (encodeValuation f)
      (((eval_basicConstraints_iff k _).mp (eval_basicConstraints_encodeValuation f)).1 i) =
      f i := by
  classical
  apply Poset.ext
  funext x y
  apply propext
  by_cases hne : x = y
  · subst hne
    simp only [Poset.le_refl]
  · rw [decodePosetOfVar_le_iff_of_ne _ _ _ hne]
    simp only [varPoset, Proposition.eval_atom_bool, encodeValuation, decide_eq_true_eq]

/-- Semantic characterization of models of `naiveFormula Υ k`: a valuation `v` satisfies
`naiveFormula Υ k` iff `basicConstraints k` holds and the decoded posets `P_0, ..., P_{k-1}`
satisfy `⋃ i, L(P_i) = Υ`. -/
theorem eval_naiveFormula_iff [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ)
    (v : SatAtom Ω k → Bool) :
    (naiveFormula Υ k).eval v = true ↔
      ∃ hbasic : (basicConstraints k).eval v = true,
        (⋃ i : Fin k,
          lang (decodePosetOfVar (varPoset k i) v
            (((eval_basicConstraints_iff k v).mp hbasic).1 i))) = Υ := by
  classical
  rw [naiveFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hbasic, hcov, hexcl⟩
    refine ⟨hbasic, ?_⟩
    rw [coverInclusionFormula, eval_bigAnd_toList_map] at hcov
    rw [naiveExclusionFormula, eval_bigAnd_toList_map] at hexcl
    ext L
    simp only [Set.mem_iUnion, mem_lang_iff]
    constructor
    · rintro ⟨i, hi⟩
      by_contra hnot
      have hL := hexcl L (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot)
      rw [eval_bigAnd_toList_map] at hL
      have hLi := hL i (Finset.mem_univ i)
      simp only [eval_neg_bool, Bool.not_eq_true'] at hLi
      have ht : (linExtFormula (varPoset k i) (varLin k L)).eval v = true :=
        (eval_linExtFormula_iff_linearExt hbasic i L).mpr hi
      rw [ht] at hLi
      cases hLi
    · intro hLΥ
      have hL := hcov L (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hLΥ)
      rw [eval_bigOr_toList_map] at hL
      obtain ⟨i, _, hi⟩ := hL
      exact ⟨i, (eval_linExtFormula_iff_linearExt hbasic i L).mp hi⟩
  · rintro ⟨hbasic, hunion⟩
    refine ⟨hbasic, ?_, ?_⟩
    · rw [coverInclusionFormula, eval_bigAnd_toList_map]
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      rw [eval_bigOr_toList_map]
      have hmem : L ∈ ⋃ i : Fin k, lang (decodePosetOfVar (varPoset k i) v
          (((eval_basicConstraints_iff k v).mp hbasic).1 i)) := hunion.symm ▸ hL
      simp only [Set.mem_iUnion, mem_lang_iff] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, (eval_linExtFormula_iff_linearExt hbasic i L).mpr hi⟩
    · rw [naiveExclusionFormula, eval_bigAnd_toList_map]
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      rw [eval_bigAnd_toList_map]
      intro i _
      simp only [eval_neg_bool, Bool.not_eq_true']
      cases ht : (linExtFormula (varPoset k i) (varLin k L)).eval v
      · rfl
      · exfalso
        have hmem : L ∈ ⋃ j : Fin k, lang (decodePosetOfVar (varPoset k j) v
            (((eval_basicConstraints_iff k v).mp hbasic).1 j)) := by
          simp only [Set.mem_iUnion, mem_lang_iff]
          exact ⟨i, (eval_linExtFormula_iff_linearExt hbasic i L).mp ht⟩
        rw [hunion] at hmem
        exact hL hmem

/-- Semantic characterization of models of `swapGraphFormula Υ k`: `basicConstraints k` holds,
every `L ∈ Υ` is covered by some decoded `P_i`, and no `P_i` extends any `L ∈ moat Υ`. -/
theorem eval_swapGraphFormula_iff [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ)
    (v : SatAtom Ω k → Bool) :
    (swapGraphFormula Υ k).eval v = true ↔
      ∃ hbasic : (basicConstraints k).eval v = true,
        let f : Fin k → Poset Ω := fun i ↦
          decodePosetOfVar (varPoset k i) v (((eval_basicConstraints_iff k v).mp hbasic).1 i)
        (Υ ⊆ ⋃ i : Fin k, lang (f i)) ∧ (∀ L ∈ moat Υ, ∀ i : Fin k, ¬ LinearExt (f i) L) := by
  classical
  rw [swapGraphFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
    Bool.and_eq_true]
  constructor
  · rintro ⟨hbasic, hcov, hmoat⟩
    refine ⟨hbasic, ?_, ?_⟩
    · rw [coverInclusionFormula, eval_bigAnd_toList_map] at hcov
      intro L hLΥ
      have hL := hcov L (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hLΥ)
      rw [eval_bigOr_toList_map] at hL
      obtain ⟨i, _, hi⟩ := hL
      exact Set.mem_iUnion.mpr ⟨i, (mem_lang_iff _ L).mpr
        ((eval_linExtFormula_iff_linearExt hbasic i L).mp hi)⟩
    · rw [moatExclusionFormula, eval_bigAnd_toList_map] at hmoat
      intro L hLm i hPL
      have hL := hmoat L (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hLm)
      rw [eval_bigAnd_toList_map] at hL
      have hLi := hL i (Finset.mem_univ i)
      simp only [eval_neg_bool, Bool.not_eq_true'] at hLi
      have ht := (eval_linExtFormula_iff_linearExt hbasic i L).mpr hPL
      rw [ht] at hLi
      cases hLi
  · rintro ⟨hbasic, hsub, hmoat⟩
    refine ⟨hbasic, ?_, ?_⟩
    · rw [coverInclusionFormula, eval_bigAnd_toList_map]
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      rw [eval_bigOr_toList_map]
      have hmem := hsub hL
      simp only [Set.mem_iUnion, mem_lang_iff] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, (eval_linExtFormula_iff_linearExt hbasic i L).mpr hi⟩
    · rw [moatExclusionFormula, eval_bigAnd_toList_map]
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      rw [eval_bigAnd_toList_map]
      intro i _
      simp only [eval_neg_bool, Bool.not_eq_true']
      cases ht : (linExtFormula (varPoset k i) (varLin k L)).eval v
      · rfl
      · exact (hmoat L hL i ((eval_linExtFormula_iff_linearExt hbasic i L).mp ht)).elim

/-- **Section 3.2.1 Theorem 1 (indexed cover form)** (`main.tex:332-334`):
The naive SAT formula `naiveFormula Υ k` is satisfiable if and only if there exists a family
`f : Fin k → Poset Ω` of `k` posets whose languages cover `Υ` (`⋃ i, L(f i) = Υ`). -/
theorem naiveFormula_satisfiable_iff_indexed_cover [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    PropSat (naiveFormula Υ k) ↔ ∃ f : Fin k → Poset Ω, (⋃ i : Fin k, lang (f i)) = Υ := by
  rw [propSat_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hbasic, hunion⟩ := (eval_naiveFormula_iff Υ k v).mp hv
    exact ⟨fun i ↦ decodePosetOfVar (varPoset k i) v
      (((eval_basicConstraints_iff k v).mp hbasic).1 i), hunion⟩
  · rintro ⟨f, hf⟩
    refine ⟨encodeValuation f,
      (eval_naiveFormula_iff Υ k _).mpr ⟨eval_basicConstraints_encodeValuation f, ?_⟩⟩
    simpa only [decodePosetOfVar_encodeValuation] using hf

/-- **Section 3.2.1 Theorem 1 (3-CNF form via Tseitin transformation)** (`main.tex:332-334`):
The Tseitin 3-CNF of `naiveFormula Υ k` is satisfiable in `Cslib.Logic.PL.CNF` iff there exists
an indexed `k`-poset cover of `Υ`. -/
theorem naiveFormula_tseitinCNF_satisfiable_iff [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    (naiveFormula Υ k).tseitinCNF.Satisfiable ↔
      ∃ f : Fin k → Poset Ω, (⋃ i : Fin k, lang (f i)) = Υ :=
  (propSat_iff_tseitinCNF_satisfiable _).symm.trans
    (naiveFormula_satisfiable_iff_indexed_cover Υ k)

/-- **Section 3.2.1 Theorem 1 (set-cover form)** (`main.tex:314, 332-334`):
For nonempty `Υ`, `naiveFormula Υ k` is satisfiable iff `Υ` admits a finite poset cover of
cardinality at most `k`. -/
theorem naiveFormula_satisfiable_iff_exists_cover_le [Fintype Ω] {Υ : Set (LinearPoset Ω)}
    (hΥ : Υ.Nonempty) (k : ℕ) :
    PropSat (naiveFormula Υ k) ↔
      ∃ C : Finset (Poset Ω), C.card ≤ k ∧ IsPosetCover Υ (C : Set (Poset Ω)) := by
  classical
  rw [naiveFormula_satisfiable_iff_indexed_cover]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · calc
        (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp only [Finset.card_univ, Fintype.card_fin]
    · rw [isPosetCover_iff]
      rw [← hf]
      ext L
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
        exists_prop]
      exact ⟨fun ⟨P, ⟨i, hi⟩, hLP⟩ ↦ ⟨i, hi ▸ hLP⟩, fun ⟨i, hLP⟩ ↦ ⟨f i, ⟨i, rfl⟩, hLP⟩⟩
  · rintro ⟨C, hcard, hcov⟩
    rw [isPosetCover_iff] at hcov
    have hCne : C.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      obtain ⟨L, hL⟩ := hΥ
      have hmem : L ∈ ⋃ P ∈ ((∅ : Finset (Poset Ω)) : Set (Poset Ω)), lang P := hcov.symm ▸ hL
      simp at hmem
    obtain ⟨P₀, hP₀⟩ := hCne
    -- Enumerate `C` by `Fin C.card` and pad remaining slots up to `k` with `P₀ ∈ C`.
    let e : Fin C.card ≃ { P // P ∈ C } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let f : Fin k → Poset Ω := fun i ↦
      if h : i.1 < C.card then (e ⟨i.1, h⟩).1 else P₀
    have hf_mem : ∀ i : Fin k, f i ∈ C := by
      intro i
      simp only [f]
      split_ifs with h
      · exact (e ⟨i.1, h⟩).2
      · exact hP₀
    have hf_surj : ∀ P ∈ C, ∃ i : Fin k, f i = P := by
      intro P hP
      let j : Fin C.card := e.symm ⟨P, hP⟩
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩, ?_⟩
      simp only [f, j.2, ↓reduceDIte, Fin.eta]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨P, hP⟩)
    refine ⟨f, ?_⟩
    rw [← hcov]
    ext L
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    exact ⟨fun ⟨i, hLP⟩ ↦ ⟨f i, hf_mem i, hLP⟩,
      fun ⟨P, hPC, hLP⟩ ↦ let ⟨i, hi⟩ := hf_surj P hPC; ⟨i, hi.symm ▸ hLP⟩⟩

/-- **Section 3.2.1 Incremental Search Correctness** (`main.tex:314, 332-334`):
For nonempty `Υ`, `naiveFormula Υ k` is satisfiable iff `minCoverCard Υ ≤ k`; hence incremental
search starting from `k = 1` terminates at the exact minimum poset cover size `minCoverCard Υ`. -/
theorem naiveFormula_satisfiable_iff_minCoverCard_le [Fintype Ω] {Υ : Set (LinearPoset Ω)}
    (hΥ : Υ.Nonempty) (k : ℕ) :
    PropSat (naiveFormula Υ k) ↔ minCoverCard Υ ≤ k := by
  rw [naiveFormula_satisfiable_iff_exists_cover_le hΥ]
  constructor
  · rintro ⟨C, hcard, hcov⟩
    exact le_trans (minCoverCard_le_card hcov) hcard
  · intro hle
    obtain ⟨C, hcard, hcov⟩ := exists_posetCover_card_eq_minCoverCard Υ
    exact ⟨C, hcard ▸ hle, hcov⟩

/-- Converse direction of Proposition 1 (`main.tex:396`): every satisfying valuation of the naive
formula satisfies the swap-graph formula, because `moat(Υ) ⊆ Υᶜ`. -/
theorem naiveFormula_implies_swapGraphFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ)
    (v : SatAtom Ω k → Bool) (hv : (naiveFormula Υ k).eval v = true) :
    (swapGraphFormula Υ k).eval v = true := by
  obtain ⟨hbasic, hunion⟩ := (eval_naiveFormula_iff Υ k v).mp hv
  rw [eval_swapGraphFormula_iff]
  refine ⟨hbasic, fun L hL ↦ hunion.symm ▸ hL, fun L hLm i hPL ↦ ?_⟩
  have hnot : L ∉ Υ := moat_subset_compl Υ hLm
  have hmem : L ∈ ⋃ j : Fin k, lang (decodePosetOfVar (varPoset k j) v
      (((eval_basicConstraints_iff k v).mp hbasic).1 j)) :=
    Set.mem_iUnion.mpr ⟨i, (mem_lang_iff _ L).mpr hPL⟩
  rw [hunion] at hmem
  exact hnot hmem

/-- **Proposition 1 (model-level equivalence under active covers)** (`main.tex:392-397`):
For any valuation `v` satisfying `basicConstraints k` in which every encoded poset `P_i` covers
at least one linear poset in `Υ`, `swapGraphFormula Υ k` and `naiveFormula Υ k` have identical
truth values. -/
theorem swapGraphFormula_eval_iff_naiveFormula_eval_of_active [Fintype Ω]
    (Υ : Set (LinearPoset Ω)) (k : ℕ) (v : SatAtom Ω k → Bool)
    (hactive : ∀ hbasic : (basicConstraints k).eval v = true, ∀ i : Fin k,
      (lang (decodePosetOfVar (varPoset k i) v
        (((eval_basicConstraints_iff k v).mp hbasic).1 i)) ∩ Υ).Nonempty) :
    (swapGraphFormula Υ k).eval v = true ↔ (naiveFormula Υ k).eval v = true := by
  refine ⟨fun hv ↦ ?_, naiveFormula_implies_swapGraphFormula Υ k v⟩
  obtain ⟨hbasic, hsub, hmoat⟩ := (eval_swapGraphFormula_iff Υ k v).mp hv
  rw [eval_naiveFormula_iff]
  refine ⟨hbasic, Set.Subset.antisymm ?_ hsub⟩
  intro L hmem
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨i, hLP⟩ := hmem
  have hsub_i := lang_subset_of_moat_disjoint_of_inter_nonempty (hactive hbasic i)
    (fun L' hL' ↦ hmoat L' hL' i)
  exact hsub_i hLP

/-- **Proposition 1 (automatic model-level equivalence at minimal cover size)** (`main.tex:314,
392-397`): At `k = minCoverCard Υ` (where the paper's incremental search from `k = 1` terminates),
every satisfying valuation of `swapGraphFormula Υ k` is automatically active and hence satisfies
`naiveFormula Υ k`. -/
theorem swapGraphFormula_eval_iff_naiveFormula_eval_of_min [Fintype Ω]
    (Υ : Set (LinearPoset Ω)) {k : ℕ} (v : SatAtom Ω k → Bool)
    (hk : k = minCoverCard Υ) :
    (swapGraphFormula Υ k).eval v = true ↔ (naiveFormula Υ k).eval v = true := by
  classical
  subst hk
  refine ⟨fun hv ↦ ?_, naiveFormula_implies_swapGraphFormula Υ _ v⟩
  obtain ⟨hbasic, hsub, hmoat⟩ := (eval_swapGraphFormula_iff Υ _ v).mp hv
  let f : Fin (minCoverCard Υ) → Poset Ω := fun i ↦
    decodePosetOfVar (varPoset (minCoverCard Υ) i) v
      (((eval_basicConstraints_iff _ v).mp hbasic).1 i)
  -- Every `i` must be active; otherwise the active subset covers `Υ` with `< minCoverCard Υ`.
  have hact : ∀ i : Fin (minCoverCard Υ), (lang (f i) ∩ Υ).Nonempty := by
    intro i₀
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    let activeIdx : Finset (Fin (minCoverCard Υ)) :=
      Finset.univ.filter fun i ↦ (lang (f i) ∩ Υ).Nonempty
    have hi₀_notin : i₀ ∉ activeIdx := by
      simp only [activeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hne
      rw [hnot] at hne
      exact Set.not_nonempty_empty hne
    let C : Finset (Poset Ω) := activeIdx.image f
    have hCcov : IsPosetCover Υ (C : Set (Poset Ω)) := by
      rw [isPosetCover_iff]
      ext L
      simp only [C, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, exists_prop]
      constructor
      · rintro ⟨P, ⟨i, hi, rfl⟩, hLP⟩
        simp only [activeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact lang_subset_of_moat_disjoint_of_inter_nonempty hi (fun L' hL' ↦ hmoat L' hL' i) hLP
      · intro hLΥ
        have hmem := hsub hLΥ
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨i, hLP⟩ := hmem
        have hi : i ∈ activeIdx := by
          simp only [activeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨L, hLP, hLΥ⟩
        exact ⟨f i, ⟨i, hi, rfl⟩, hLP⟩
    have hcard_lt : C.card < minCoverCard Υ := by
      calc
        C.card ≤ activeIdx.card := Finset.card_image_le
        _ < (Finset.univ : Finset (Fin (minCoverCard Υ))).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun heq ↦
            hi₀_notin (heq.symm ▸ Finset.mem_univ i₀)))
        _ = minCoverCard Υ := by simp only [Finset.card_univ, Fintype.card_fin]
    have hle := minCoverCard_le_card hCcov
    omega
  exact (swapGraphFormula_eval_iff_naiveFormula_eval_of_active Υ _ v (fun hb i ↦ by
    have : hb = hbasic := rfl
    exact hact i)).mp hv

/-- **Section 3.2.2 Proposition 1 (equisatisfiability)** (`main.tex:392-397`):
For every nonempty set `Υ` of linear posets on a finite universe `Ω` and every `k : ℕ`, the swap
graph SAT encoding and the naive SAT encoding are equisatisfiable. -/
theorem swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable [Fintype Ω]
    {Υ : Set (LinearPoset Ω)} (hΥ : Υ.Nonempty) (k : ℕ) :
    PropSat (swapGraphFormula Υ k) ↔ PropSat (naiveFormula Υ k) := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hbasic, hsub, hmoat⟩ := (eval_swapGraphFormula_iff Υ k v).mp hv
    let f : Fin k → Poset Ω := fun i ↦
      decodePosetOfVar (varPoset k i) v (((eval_basicConstraints_iff k v).mp hbasic).1 i)
    -- Pick an active index `i₀` covering some `L₀ ∈ Υ`, and replace any inactive slot by `f i₀`.
    obtain ⟨L₀, hL₀Υ⟩ := hΥ
    have hL₀mem := hsub hL₀Υ
    simp only [Set.mem_iUnion] at hL₀mem
    obtain ⟨i₀, hi₀⟩ := hL₀mem
    let g : Fin k → Poset Ω := fun i ↦ if (lang (f i) ∩ Υ).Nonempty then f i else f i₀
    have hg_sub : ∀ i : Fin k, lang (g i) ⊆ Υ := by
      intro i
      simp only [g]
      split_ifs with hact
      · exact lang_subset_of_moat_disjoint_of_inter_nonempty hact (fun L' hL' ↦ hmoat L' hL' i)
      · exact lang_subset_of_moat_disjoint_of_inter_nonempty ⟨L₀, hi₀, hL₀Υ⟩
          (fun L' hL' ↦ hmoat L' hL' i₀)
    have hg_cov : (⋃ i : Fin k, lang (g i)) = Υ := by
      apply Set.Subset.antisymm
      · intro L hL
        simp only [Set.mem_iUnion] at hL
        obtain ⟨i, hi⟩ := hL
        exact hg_sub i hi
      · intro L hLΥ
        have hmem := hsub hLΥ
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨i, hi⟩ := hmem
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have hact : (lang (f i) ∩ Υ).Nonempty := ⟨L, hi, hLΥ⟩
        simp only [g, hact, ↓reduceIte]
        exact hi
    exact (naiveFormula_satisfiable_iff_indexed_cover Υ k).mpr ⟨g, hg_cov⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, naiveFormula_implies_swapGraphFormula Υ k v hv⟩

/-- **Proposition 1 (minimum cover size characterization)** (`main.tex:392-397`):
For nonempty `Υ`, `swapGraphFormula Υ k` is satisfiable iff `minCoverCard Υ ≤ k`. -/
theorem swapGraphFormula_satisfiable_iff_minCoverCard_le [Fintype Ω] {Υ : Set (LinearPoset Ω)}
    (hΥ : Υ.Nonempty) (k : ℕ) :
    PropSat (swapGraphFormula Υ k) ↔ minCoverCard Υ ≤ k :=
  (swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable hΥ k).trans
    (naiveFormula_satisfiable_iff_minCoverCard_le hΥ k)

/-- **Proposition 1 (3-CNF equisatisfiability via Tseitin transformation)**:
For nonempty `Υ`, `(swapGraphFormula Υ k).tseitinCNF` and `(naiveFormula Υ k).tseitinCNF` are
equisatisfiable in `Cslib.Logic.PL.CNF`. -/
theorem swapGraphFormula_tseitinCNF_satisfiable_iff [Fintype Ω] {Υ : Set (LinearPoset Ω)}
    (hΥ : Υ.Nonempty) (k : ℕ) :
    (swapGraphFormula Υ k).tseitinCNF.Satisfiable ↔
      (naiveFormula Υ k).tseitinCNF.Satisfiable :=
  (propSat_iff_tseitinCNF_satisfiable _).symm.trans <|
    (swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable hΥ k).trans
      (propSat_iff_tseitinCNF_satisfiable _)

/-- Concrete counterexample showing that at non-minimal cover size (`k > minCoverCard Υ`),
`swapGraphFormula` and `naiveFormula` are NOT model-by-model equivalent (`main.tex:392-397`):
on `Ω = Fin 3`, `Υ = {012}`, `k = 2`, the pair `(P₀ = 012, P₁ = 210)` satisfies all moat
constraints (since `210 ∉ moat {012}` has inversion distance `3` from `012`) yet violates the
naive constraint `P₁ ⋢ 210`. -/
theorem counterexample_proposition1_model_level :
    let L012 : LinearPoset (Fin 3) := LinearPoset.ofLinearOrder inferInstance
    let Υ : Set (LinearPoset (Fin 3)) := {L012}
    Υ.Nonempty ∧
    ∃ v : SatAtom (Fin 3) 2 → Bool,
      (swapGraphFormula Υ 2).eval v = true ∧ (naiveFormula Υ 2).eval v = false := by
  let L012 : LinearPoset (Fin 3) := LinearPoset.ofLinearOrder inferInstance
  let revEquiv : Fin 3 ≃ Fin 3 := Equiv.swap (0 : Fin 3) (2 : Fin 3)
  let L210 : LinearPoset (Fin 3) := LinearPoset.ofEquiv revEquiv
  let Υ : Set (LinearPoset (Fin 3)) := {L012}
  refine ⟨⟨L012, Set.mem_singleton L012⟩, ?_⟩
  let f : Fin 2 → Poset (Fin 3) := fun i ↦ if i = 0 then L012.toPoset else L210.toPoset
  let v : SatAtom (Fin 3) 2 → Bool := encodeValuation f
  have hne : L210 ≠ L012 := by
    intro heq
    have h02 : L012.le (0 : Fin 3) (2 : Fin 3) :=
      (LinearPoset.ofLinearOrder_le inferInstance 0 2).mpr (by decide)
    have h20 : L210.le (2 : Fin 3) (0 : Fin 3) := by
      rw [LinearPoset.ofEquiv_le]
      decide
    rw [heq] at h20
    have heq02 : (0 : Fin 3) = 2 := L012.le_antisymm h02 h20
    exact (by decide : (0 : Fin 3) ≠ 2) heq02
  have hnot_adj : ¬ SwapAdj L012 L210 := by
    intro hadj
    have hinv : invCount L012 L210 = 3 := by
      have hdir : dirInversions L012 L210 = {(0, 1), (0, 2), (1, 2)} := by
        ext ⟨a, b⟩
        rw [mem_dirInversions_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Poset.lt_iff,
          L012, L210, LinearPoset.ofLinearOrder_le, LinearPoset.ofEquiv_le, revEquiv]
        revert a b
        decide
      rw [← card_dirInversions_eq_invCount, hdir]
      decide
    rcases invCount_swapAdj_cases (L' := L210) hadj with hdec | hinc
    · rw [invCount_self] at hdec; omega
    · rw [invCount_self] at hinc; omega
  have hswap_true : (swapGraphFormula Υ 2).eval v = true := by
    rw [eval_swapGraphFormula_iff]
    refine ⟨eval_basicConstraints_encodeValuation f, ?_, ?_⟩
    · intro L hL
      rw [Set.mem_singleton_iff] at hL
      subst hL
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      dsimp only [v]
      rw [decodePosetOfVar_encodeValuation]
      exact (mem_lang_iff _ _).mpr (linearExt_self L012)
    · intro L hLm i hPL
      dsimp only [v] at hPL
      rw [decodePosetOfVar_encodeValuation] at hPL
      obtain ⟨hnotΥ, L', hL'Υ, hadj⟩ := (mem_moat_iff Υ L).mp hLm
      rw [Set.mem_singleton_iff] at hL'Υ
      subst hL'Υ
      by_cases hi : i = 0
      · simp only [f, hi, ↓reduceIte, linearExt_linearPoset_iff] at hPL
        exact hnotΥ (Set.mem_singleton_iff.mpr hPL.symm)
      · simp only [f, hi, ↓reduceIte, linearExt_linearPoset_iff] at hPL
        subst hPL
        exact hnot_adj hadj
  have hnaive_false : (naiveFormula Υ 2).eval v = false := by
    cases h : (naiveFormula Υ 2).eval v
    · rfl
    · exfalso
      obtain ⟨hb, hunion⟩ := (eval_naiveFormula_iff Υ 2 v).mp h
      have hmem : L210 ∈ ⋃ i : Fin 2, lang (decodePosetOfVar (varPoset 2 i) v
          (((eval_basicConstraints_iff 2 v).mp hb).1 i)) := by
        refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        dsimp only [v]
        rw [decodePosetOfVar_encodeValuation]
        simp only [f, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mem_lang_iff]
        exact linearExt_self L210
      rw [hunion, Set.mem_singleton_iff] at hmem
      exact hne hmem
  exact ⟨v, hswap_true, hnaive_false⟩

/-- Concrete counterexample showing that nonemptiness `Υ.Nonempty` is necessary even for
equisatisfiability in Proposition 1: for `Υ = ∅` and `k = 1`, `swapGraphFormula ∅ 1` is
satisfiable while `naiveFormula ∅ 1` is unsatisfiable. -/
theorem counterexample_proposition1_empty :
    PropSat (swapGraphFormula (∅ : Set (LinearPoset (Fin 2))) 1) ∧
    ¬ PropSat (naiveFormula (∅ : Set (LinearPoset (Fin 2))) 1) := by
  constructor
  · let L0 : LinearPoset (Fin 2) := LinearPoset.ofLinearOrder inferInstance
    let f : Fin 1 → Poset (Fin 2) := fun _ ↦ L0.toPoset
    refine ⟨encodeValuation f, (eval_swapGraphFormula_iff ∅ 1 _).mpr
      ⟨eval_basicConstraints_encodeValuation f, Set.empty_subset _, fun L hLm _ _ ↦ ?_⟩⟩
    obtain ⟨_, _, hL'empty, _⟩ := (mem_moat_iff ∅ L).mp hLm
    exact hL'empty
  · intro hsat
    obtain ⟨f, hf⟩ := (naiveFormula_satisfiable_iff_indexed_cover ∅ 1).mp hsat
    obtain ⟨L, hL⟩ := lang_nonempty (f 0)
    have hmem : L ∈ ⋃ i : Fin 1, lang (f i) := Set.mem_iUnion.mpr ⟨0, hL⟩
    rw [hf] at hmem
    exact hmem

end ProblemEncodings

/-! ### Section 3.3.3: Skipping `L` Encodings and Equisatisfiability -/

section SkippingL

variable {Ω : Type u}

/-- Propositional atoms for the Section 3.3.3 "Skipping `L`" encoding (`main.tex:413-421`):
only the poset variables `X_{x,y}^{P_i}` remain (all `L`-variables are eliminated). -/
abbrev PosetAtom (Ω : Type u) (k : ℕ) : Type u :=
  Fin k × Ω × Ω

/-- Variable formula `X_{x,y}^{P_i}` in `Proposition (PosetAtom Ω k)`. -/
def varPosetOnly (k : ℕ) (i : Fin k) (x y : Ω) : Proposition (PosetAtom Ω k) :=
  Proposition.atom (i, x, y)

/-- Basic constraints for the skipping-`L` encoding (only poset axioms for `P_0, ..., P_{k-1}`). -/
noncomputable def skipLBasicConstraints [Fintype Ω] (k : ℕ) : Proposition (PosetAtom Ω k) :=
  bigAnd ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
    posetAxiomsFormula (varPosetOnly k i))

/-- Skipping-`L` coverage constraint (`main.tex:324, 420`). -/
noncomputable def skipLCoverInclusionFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (PosetAtom Ω k) := by
  classical
  exact bigAnd ((Finset.univ.filter fun L : LinearPoset Ω ↦ L ∈ Υ).toList.map fun L ↦
    bigOr ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      skipLLinExtFormula (varPosetOnly k i) L))

/-- Skipping-`L` naive exclusion constraint (`main.tex:329, 420`). -/
noncomputable def skipLNaiveExclusionFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (PosetAtom Ω k) := by
  classical
  exact bigAnd ((Finset.univ.filter fun L : LinearPoset Ω ↦ L ∉ Υ).toList.map fun L ↦
    bigAnd ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      Proposition.neg (skipLLinExtFormula (varPosetOnly k i) L)))

/-- Skipping-`L` moat exclusion constraint (`main.tex:387, 420`). -/
noncomputable def skipLMoatExclusionFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (PosetAtom Ω k) := by
  classical
  exact bigAnd ((Finset.univ.filter fun L : LinearPoset Ω ↦ L ∈ moat Υ).toList.map fun L ↦
    bigAnd ((Finset.univ : Finset (Fin k)).toList.map fun i ↦
      Proposition.neg (skipLLinExtFormula (varPosetOnly k i) L)))

/-- Full skipping-`L` naive SAT formula (Section 3.3.3, `main.tex:413-421`). -/
noncomputable def skipLNaiveFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (PosetAtom Ω k) :=
  Proposition.and (skipLBasicConstraints k)
    (Proposition.and (skipLCoverInclusionFormula Υ k) (skipLNaiveExclusionFormula Υ k))

/-- Full skipping-`L` swap-graph SAT formula (Section 3.3.3, `main.tex:413-421`). -/
noncomputable def skipLSwapGraphFormula [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    Proposition (PosetAtom Ω k) :=
  Proposition.and (skipLBasicConstraints k)
    (Proposition.and (skipLCoverInclusionFormula Υ k) (skipLMoatExclusionFormula Υ k))

/-- Restrict a `SatAtom Ω k` valuation to `PosetAtom Ω k`. -/
def restrictValuation {k : ℕ} (v : SatAtom Ω k → Bool) : PosetAtom Ω k → Bool :=
  fun p ↦ v (SatAtom.poset p.1 p.2.1 p.2.2)

/-- Extend a `PosetAtom Ω k` valuation to `SatAtom Ω k` by assigning each linear poset variable
its exact order truth value. -/
noncomputable def extendValuation {k : ℕ} (w : PosetAtom Ω k → Bool) : SatAtom Ω k → Bool := by
  classical
  exact fun
    | SatAtom.poset i x y => w (i, x, y)
    | SatAtom.lin L x y => decide (L.le x y)

private theorem eval_posetAxioms_restrict [Fintype Ω] (k : ℕ) (i : Fin k)
    (v : SatAtom Ω k → Bool) :
    (posetAxiomsFormula (varPosetOnly k i)).eval (restrictValuation v) =
      (posetAxiomsFormula (varPoset k i)).eval v := by
  apply Bool.eq_iff_iff.mpr
  simp only [posetAxiomsFormula, Proposition.eval_and_bool, Bool.and_eq_true,
    eval_antisymmFormula_iff, eval_transFormula_iff, varPosetOnly, varPoset,
    Proposition.eval_atom_bool, restrictValuation]

private theorem eval_skipLLinExt_restrict [Fintype Ω] {k : ℕ} {v : SatAtom Ω k → Bool}
    (hbasic : (basicConstraints k).eval v = true) (i : Fin k) (L : LinearPoset Ω) :
    (skipLLinExtFormula (varPosetOnly k i) L).eval (restrictValuation v) =
      (linExtFormula (varPoset k i) (varLin k L)).eval v := by
  have hb := (eval_basicConstraints_iff k v).mp hbasic
  have h1 := linExtFormula_skipL_eval (varPoset k i) (varLin k L) L v (hb.2 L)
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  simp only [eval_skipLLinExtFormula_iff, varPosetOnly, varPoset, Proposition.eval_atom_bool,
    restrictValuation]

private theorem eval_basicConstraints_extend [Fintype Ω] {k : ℕ} (w : PosetAtom Ω k → Bool) :
    (basicConstraints k).eval (extendValuation w) = true ↔
      (skipLBasicConstraints k).eval w = true := by
  classical
  rw [eval_basicConstraints_iff, skipLBasicConstraints, eval_bigAnd_toList_map]
  simp only [Finset.mem_univ, true_implies]
  have hlin : ∀ L : LinearPoset Ω, ∀ x y : Ω, x ≠ y →
      (extendValuation w (SatAtom.lin L x y) = true ↔ L.le x y) := by
    intro L x y _
    simp only [extendValuation, decide_eq_true_eq]
  have hrestrict : restrictValuation (extendValuation w) = w := rfl
  constructor
  · intro h i
    rw [← hrestrict, eval_posetAxioms_restrict]
    exact h.1 i
  · intro h
    refine ⟨fun i ↦ ?_, hlin⟩
    rw [← eval_posetAxioms_restrict, hrestrict]
    exact h i

/-- **Section 3.3.3 Skipping `L` (Naive Method Equisatisfiability)** (`main.tex:413-421`):
Eliminating all `L`-variables preserves satisfiability of the naive encoding. -/
theorem skipLNaiveFormula_satisfiable_iff [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    PropSat (skipLNaiveFormula Υ k) ↔ PropSat (naiveFormula Υ k) := by
  classical
  rw [propSat_iff, propSat_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [skipLNaiveFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
      Bool.and_eq_true] at hw
    rcases hw with ⟨hbw, hcovw, hexclw⟩
    have hbv : (basicConstraints k).eval (extendValuation w) = true :=
      (eval_basicConstraints_extend w).mpr hbw
    have hrestrict : restrictValuation (extendValuation w) = w := rfl
    refine ⟨extendValuation w, ?_⟩
    rw [naiveFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
      Bool.and_eq_true]
    refine ⟨hbv, ?_, ?_⟩
    · rw [coverInclusionFormula, eval_bigAnd_toList_map]
      rw [skipLCoverInclusionFormula, eval_bigAnd_toList_map] at hcovw
      intro L hL
      have hLw := hcovw L hL
      rw [eval_bigOr_toList_map] at hLw ⊢
      obtain ⟨i, hi, hskip⟩ := hLw
      refine ⟨i, hi, ?_⟩
      rw [← eval_skipLLinExt_restrict hbv i L, hrestrict]
      exact hskip
    · rw [naiveExclusionFormula, eval_bigAnd_toList_map]
      rw [skipLNaiveExclusionFormula, eval_bigAnd_toList_map] at hexclw
      intro L hL
      have hLw := hexclw L hL
      rw [eval_bigAnd_toList_map] at hLw ⊢
      intro i hi
      have hskip := hLw i hi
      simp only [eval_neg_bool] at hskip ⊢
      rw [← eval_skipLLinExt_restrict hbv i L, hrestrict]
      exact hskip
  · rintro ⟨v, hv⟩
    rw [naiveFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
      Bool.and_eq_true] at hv
    rcases hv with ⟨hbv, hcovv, hexclv⟩
    refine ⟨restrictValuation v, ?_⟩
    rw [skipLNaiveFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
      Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [skipLBasicConstraints, eval_bigAnd_toList_map]
      intro i _
      rw [eval_posetAxioms_restrict]
      exact ((eval_basicConstraints_iff k v).mp hbv).1 i
    · rw [skipLCoverInclusionFormula, eval_bigAnd_toList_map]
      rw [coverInclusionFormula, eval_bigAnd_toList_map] at hcovv
      intro L hL
      have hLv := hcovv L hL
      rw [eval_bigOr_toList_map] at hLv ⊢
      obtain ⟨i, hi, hlin⟩ := hLv
      refine ⟨i, hi, ?_⟩
      rw [eval_skipLLinExt_restrict hbv i L]
      exact hlin
    · rw [skipLNaiveExclusionFormula, eval_bigAnd_toList_map]
      rw [naiveExclusionFormula, eval_bigAnd_toList_map] at hexclv
      intro L hL
      have hLv := hexclv L hL
      rw [eval_bigAnd_toList_map] at hLv ⊢
      intro i hi
      have hlin := hLv i hi
      simp only [eval_neg_bool] at hlin ⊢
      rw [eval_skipLLinExt_restrict hbv i L]
      exact hlin

/-- **Section 3.3.3 Skipping `L` (Swap Graph Method Equisatisfiability)** (`main.tex:413-421`):
Eliminating all `L`-variables preserves satisfiability of the swap-graph encoding. -/
theorem skipLSwapGraphFormula_satisfiable_iff [Fintype Ω] (Υ : Set (LinearPoset Ω)) (k : ℕ) :
    PropSat (skipLSwapGraphFormula Υ k) ↔ PropSat (swapGraphFormula Υ k) := by
  classical
  rw [propSat_iff, propSat_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [skipLSwapGraphFormula, Proposition.eval_and_bool, Bool.and_eq_true,
      Proposition.eval_and_bool, Bool.and_eq_true] at hw
    rcases hw with ⟨hbw, hcovw, hmoatw⟩
    have hbv : (basicConstraints k).eval (extendValuation w) = true :=
      (eval_basicConstraints_extend w).mpr hbw
    have hrestrict : restrictValuation (extendValuation w) = w := rfl
    refine ⟨extendValuation w, ?_⟩
    rw [swapGraphFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
      Bool.and_eq_true]
    refine ⟨hbv, ?_, ?_⟩
    · rw [coverInclusionFormula, eval_bigAnd_toList_map]
      rw [skipLCoverInclusionFormula, eval_bigAnd_toList_map] at hcovw
      intro L hL
      have hLw := hcovw L hL
      rw [eval_bigOr_toList_map] at hLw ⊢
      obtain ⟨i, hi, hskip⟩ := hLw
      refine ⟨i, hi, ?_⟩
      rw [← eval_skipLLinExt_restrict hbv i L, hrestrict]
      exact hskip
    · rw [moatExclusionFormula, eval_bigAnd_toList_map]
      rw [skipLMoatExclusionFormula, eval_bigAnd_toList_map] at hmoatw
      intro L hL
      have hLw := hmoatw L hL
      rw [eval_bigAnd_toList_map] at hLw ⊢
      intro i hi
      have hskip := hLw i hi
      simp only [eval_neg_bool] at hskip ⊢
      rw [← eval_skipLLinExt_restrict hbv i L, hrestrict]
      exact hskip
  · rintro ⟨v, hv⟩
    rw [swapGraphFormula, Proposition.eval_and_bool, Bool.and_eq_true, Proposition.eval_and_bool,
      Bool.and_eq_true] at hv
    rcases hv with ⟨hbv, hcovv, hmoatv⟩
    refine ⟨restrictValuation v, ?_⟩
    rw [skipLSwapGraphFormula, Proposition.eval_and_bool, Bool.and_eq_true,
      Proposition.eval_and_bool, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [skipLBasicConstraints, eval_bigAnd_toList_map]
      intro i _
      rw [eval_posetAxioms_restrict]
      exact ((eval_basicConstraints_iff k v).mp hbv).1 i
    · rw [skipLCoverInclusionFormula, eval_bigAnd_toList_map]
      rw [coverInclusionFormula, eval_bigAnd_toList_map] at hcovv
      intro L hL
      have hLv := hcovv L hL
      rw [eval_bigOr_toList_map] at hLv ⊢
      obtain ⟨i, hi, hlin⟩ := hLv
      refine ⟨i, hi, ?_⟩
      rw [eval_skipLLinExt_restrict hbv i L]
      exact hlin
    · rw [skipLMoatExclusionFormula, eval_bigAnd_toList_map]
      rw [moatExclusionFormula, eval_bigAnd_toList_map] at hmoatv
      intro L hL
      have hLv := hmoatv L hL
      rw [eval_bigAnd_toList_map] at hLv ⊢
      intro i hi
      have hlin := hLv i hi
      simp only [eval_neg_bool] at hlin ⊢
      rw [eval_skipLLinExt_restrict hbv i L]
      exact hlin

end SkippingL

end Papers.arxiv_2505_04013
