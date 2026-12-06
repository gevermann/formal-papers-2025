module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Derived
   operators on skew orthomodular and strong skew orthomodular posets", arXiv:2502.01266 (v1),
   https://arxiv.org/abs/2502.01266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01266.SkewOrthomodular

/-!
# Sharp, Flat, Commutator, Compatibility, and Pixley Operators in Orthoposets

This module formalizes under standard Lean axioms Section 4 of Ivan Chajda and Helmut Länger,
*Derived operators on skew orthomodular and strong skew orthomodular posets*
(`arXiv:2502.01266v1`, lines 318–562, excluding the Figure 3 poset construction in
`Papers.arxiv_2502_01266.PosetExamples`): the sharp (`sharpOp`), flat (`flatOp`), and
commutator (`commutatorOp`) operators, the binary compatibility relation (`Compat`), their
properties in Boolean posets, arbitrary orthoposets, skew orthomodular posets, and strong skew
orthomodular posets, and the ternary Pixley operator (`pixleyOp`) on Boolean posets.

## Main declarations

- Operators (`main.tex` lines 320–327): `sharpOp`, `sharpOp_def`, `sharpOp_eq_inter`,
  `mem_sharpOp_iff`, `flatOp`, `flatOp_def`, `flatOp_eq_inter`, `mem_flatOp_iff`,
  `commutatorOp`, `commutatorOp_def`, `commutatorOp_eq_inter`, `mem_commutatorOp_iff`,
  `Compat`, `compat_def`, `compat_iff`.
- Boolean posets (`Lemma 4.1`, lines 338–356): `instIsSkewOrthomodularPosetOfBooleanPoset`,
  `isSkewOrthomodularPoset_of_booleanPoset`, `compat_of_booleanPoset`,
  `booleanPoset_skewOrthomodular_and_compat`.
- Orthoposet calculus (`Proposition 4.2`, lines 415–451):
  `commutatorOp_compl_right`, `commutatorOp_comm`, `commutatorOp_symmetries`,
  `compat_compl_right_iff`, `sharpOp_comm`, `flatOp_comm`, `flatOp_eq_image_compl_sharpOp`,
  `sharpOp_eq_image_compl_flatOp`, `sharpOp_bot_left`, `sharpOp_bot_right`, `sharpOp_self`,
  `sharpOp_compl_right`, `sharpOp_top_right`, `sharpOp_top_left`, `flatOp_bot_left`,
  `flatOp_bot_right`, `flatOp_compl_right`, `flatOp_self`, `flatOp_top_right`, `flatOp_top_left`,
  `upperBounds_pair_subset_sharpOp`, `lowerBounds_pair_subset_flatOp`,
  `commutatorOp_eq_sharpOp_inter`, `image_compl_commutatorOp`, `compat_of_le`,
  `compat_compl_of_le`, `commutatorOp_eq_of_le`, `image_compl_commutatorOp_eq_of_le`,
  `orthoposet_le_properties`, `sharpOp_eq_upperBounds_of_orthogonal`,
  `flatOp_eq_lowerBounds_of_orthogonal_compl`, `sharpOp_eq_upperBounds_of_compat`,
  `flatOp_eq_lowerBounds_of_compat_compl`, `commutatorOp_eq_top_of_compat`.
- Skew and strong skew orthomodular posets (`Propositions 4.3, 4.5` and `Theorem 4.4`, lines
  455–524): `sharpOp_eq_of_le_of_skewOrthomodular`, `flatOp_eq_of_le_of_skewOrthomodular`,
  `commutatorOp_eq_top_of_le_of_skewOrthomodular`, `skewOrthomodular_sharpFlat_of_le`,
  `Compat.symm_of_strongSkewOrthomodular`, `compat_comm_of_strongSkewOrthomodular`,
  `compat_iff_commutatorOp_eq_top`, `strongSkewOrthomodular_compat_tfae`,
  `isSkewOrthomodularPoset_of_symmetric_compat`.
- Pixley operator (`Proposition 4.6`, and `Corollary 4.7`, lines 528–561):
  `pixleyOp`, `pixleyOp_def`, `mem_pixleyOp_iff`, `pixleyOp_self_left`, `pixleyOp_self_right`,
  `pixleyOp_outer_eq`, `minimalElements_upperBounds_lowerBounds_compl_pair`,
  `pixleyOp_identities_iff`, `bool_pixleyOp_identities`,
  `not_pixleyOp_identities_iff_unrepaired_bool`, `booleanPoset_pixleyOp`.

## Formalization Notes

- **Proposition 4.6(ii) (`main.tex` line 536)**: The compiled source states condition (ii)
  as $\mathrm{Min}\, UL(U(x, x'), y) \approx U(L(x, y), L(x', y))$, omitting $\mathrm{Min}$ on the
  right-hand side (which appears in the paper's own proof on line 544). On `Bool` (a Boolean
  poset), condition (i) holds (`bool_pixleyOp_identities`) whereas at $x = \mathrm{false},
  y = \mathrm{false}$ the un-repaired right-hand side evaluates to $\{\mathrm{false}\} \ne
  \{\mathrm{false}, \mathrm{true}\}$ (`not_pixleyOp_identities_iff_unrepaired_bool`). Restoring
  `Order.minimalElements` on the right-hand side makes the equivalence hold in every orthoposet
  (`pixleyOp_identities_iff`).
-/

public section

open PaperLib

namespace Papers.arxiv_2502_01266

/-! ### Sharp, flat, commutator, and compatibility operators -/

section Operators

variable {P : Type*} [PartialOrder P] [Compl P]

/-- The *sharp operator* `S(x, y) := U(L(x, y), L(x, yᶜ), L(xᶜ, y))`. -/
@[expose] def sharpOp (x y : P) : Set P :=
  upperBounds (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ} ∪ lowerBounds {xᶜ, y})

/-- Definitional unfolding of `sharpOp`. -/
theorem sharpOp_def (x y : P) :
    sharpOp x y = upperBounds (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ} ∪ lowerBounds {xᶜ, y}) :=
  rfl

/-- Intersection decomposition of `sharpOp`. -/
theorem sharpOp_eq_inter (x y : P) :
    sharpOp x y =
      upperBounds (lowerBounds {x, y}) ∩ upperBounds (lowerBounds {x, yᶜ}) ∩
        upperBounds (lowerBounds {xᶜ, y}) := by
  rw [sharpOp_def, upperBounds_union, upperBounds_union]

/-- Elementwise characterization of `sharpOp`. -/
theorem mem_sharpOp_iff {x y u : P} :
    u ∈ sharpOp x y ↔
      ∀ z : P, (z ≤ x ∧ z ≤ y) ∨ (z ≤ x ∧ z ≤ yᶜ) ∨ (z ≤ xᶜ ∧ z ≤ y) → z ≤ u := by
  simp only [sharpOp_def, mem_upperBounds, Set.mem_union, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, or_assoc]

/-- The *flat operator* `F(x, y) := L(U(x, y), U(x, yᶜ), U(xᶜ, y))`. -/
@[expose] def flatOp (x y : P) : Set P :=
  lowerBounds (upperBounds {x, y} ∪ upperBounds {x, yᶜ} ∪ upperBounds {xᶜ, y})

/-- Definitional unfolding of `flatOp`. -/
theorem flatOp_def (x y : P) :
    flatOp x y = lowerBounds (upperBounds {x, y} ∪ upperBounds {x, yᶜ} ∪ upperBounds {xᶜ, y}) :=
  rfl

/-- Intersection decomposition of `flatOp`. -/
theorem flatOp_eq_inter (x y : P) :
    flatOp x y =
      lowerBounds (upperBounds {x, y}) ∩ lowerBounds (upperBounds {x, yᶜ}) ∩
        lowerBounds (upperBounds {xᶜ, y}) := by
  rw [flatOp_def, lowerBounds_union, lowerBounds_union]

/-- Elementwise characterization of `flatOp`. -/
theorem mem_flatOp_iff {x y l : P} :
    l ∈ flatOp x y ↔
      ∀ z : P, (x ≤ z ∧ y ≤ z) ∨ (x ≤ z ∧ yᶜ ≤ z) ∨ (xᶜ ≤ z ∧ y ≤ z) → l ≤ z := by
  simp only [flatOp_def, mem_lowerBounds, Set.mem_union, mem_upperBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, or_assoc]

/-- The *commutator operator* `c(x, y) := U(L(x, y), L(x, yᶜ), L(xᶜ, y), L(xᶜ, yᶜ))`. -/
@[expose] def commutatorOp (x y : P) : Set P :=
  upperBounds
    (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ} ∪ lowerBounds {xᶜ, y} ∪ lowerBounds {xᶜ, yᶜ})

/-- Definitional unfolding of `commutatorOp`. -/
theorem commutatorOp_def (x y : P) :
    commutatorOp x y =
      upperBounds
        (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ} ∪ lowerBounds {xᶜ, y} ∪ lowerBounds {xᶜ, yᶜ}) :=
  rfl

/-- Intersection decomposition of `commutatorOp`. -/
theorem commutatorOp_eq_inter (x y : P) :
    commutatorOp x y =
      upperBounds (lowerBounds {x, y}) ∩ upperBounds (lowerBounds {x, yᶜ}) ∩
        upperBounds (lowerBounds {xᶜ, y}) ∩ upperBounds (lowerBounds {xᶜ, yᶜ}) := by
  rw [commutatorOp_def, upperBounds_union, upperBounds_union, upperBounds_union]

/-- Elementwise characterization of `commutatorOp`. -/
theorem mem_commutatorOp_iff {x y u : P} :
    u ∈ commutatorOp x y ↔
      ∀ z : P,
        (z ≤ x ∧ z ≤ y) ∨ (z ≤ x ∧ z ≤ yᶜ) ∨ (z ≤ xᶜ ∧ z ≤ y) ∨ (z ≤ xᶜ ∧ z ≤ yᶜ) → z ≤ u := by
  simp only [commutatorOp_def, mem_upperBounds, Set.mem_union, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, or_assoc]

/-- The *compatibility relation* `x C y` defined by `U(x) = U(L(x, y), L(x, yᶜ))`. -/
@[expose] def Compat (x y : P) : Prop :=
  upperBounds {x} = upperBounds (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ})

/-- Definitional unfolding of `Compat`. -/
theorem compat_def (x y : P) :
    Compat x y ↔ upperBounds {x} = upperBounds (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ}) :=
  Iff.rfl

/-- Characterization of `Compat`. -/
@[simp]
theorem compat_iff (x y : P) :
    Compat x y ↔ upperBounds {x} = upperBounds (lowerBounds {x, y} ∪ lowerBounds {x, yᶜ}) :=
  Iff.rfl

end Operators

/-! ### Boolean posets (Lemma 4.1) -/

section BooleanPosetLemma

/-- **Lemma 4.1(i)**: Every Boolean poset is a skew orthomodular poset. -/
instance (priority := 100) instIsSkewOrthomodularPosetOfBooleanPoset {P : Type*} [Orthoposet P]
    [IsBooleanPoset P] : IsSkewOrthomodularPoset P where
  upperBounds_eq_of_le {a b} hab := by
    have hUb : upperBounds {b} = upperBounds {b, a} := by
      ext u
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨fun hbu ↦ ⟨hbu, hab.trans hbu⟩, fun h ↦ h.1⟩
    have hUa : upperBounds {aᶜ, a} = {⊤} := by
      rw [Set.pair_comm, upperBounds_pair_compl]
    have hdist :
        lowerBounds (upperBounds (lowerBounds {b, aᶜ} ∪ {a})) =
          lowerBounds (upperBounds {b} ∪ {⊤}) := by
      rw [distributive_lowerBounds_upperBounds_lowerBounds_union_singleton b aᶜ a, ← hUb, hUa]
    calc upperBounds {b}
      _ = upperBounds (lowerBounds (upperBounds {b})) :=
          (Order.upperBounds_lowerBounds_upperBounds {b}).symm
      _ = upperBounds (lowerBounds (upperBounds {b} ∪ {⊤})) := by rw [lowerBounds_union_top]
      _ = upperBounds (lowerBounds (upperBounds (lowerBounds {b, aᶜ} ∪ {a}))) := by
          rw [hdist]
      _ = upperBounds (lowerBounds {b, aᶜ} ∪ {a}) :=
          Order.upperBounds_lowerBounds_upperBounds _
      _ = upperBounds ({a} ∪ lowerBounds {b, aᶜ}) := by rw [Set.union_comm]

/-- **Lemma 4.1(i)** (explicit theorem form): every Boolean poset is skew orthomodular. -/
theorem isSkewOrthomodularPoset_of_booleanPoset (P : Type*) [Orthoposet P] [IsBooleanPoset P] :
    IsSkewOrthomodularPoset P :=
  inferInstance

/-- **Lemma 4.1(ii)**: In a Boolean poset, every pair of elements is compatible. -/
theorem compat_of_booleanPoset {P : Type*} [Orthoposet P] [IsBooleanPoset P] (x y : P) :
    Compat x y := by
  rw [compat_iff]
  have hdist := distributive_upperBounds_lowerBounds_upperBounds_union_singleton y yᶜ x
  rw [upperBounds_pair_compl, Set.union_comm, lowerBounds_union_top,
    upperBounds_lowerBounds_singleton] at hdist
  simpa only [Set.pair_comm] using hdist

/-- **Lemma 4.1**: Every Boolean poset is a skew orthomodular poset in which all pairs of elements
are compatible. -/
theorem booleanPoset_skewOrthomodular_and_compat (P : Type*) [Orthoposet P] [IsBooleanPoset P] :
    IsSkewOrthomodularPoset P ∧ ∀ x y : P, Compat x y :=
  ⟨inferInstance, compat_of_booleanPoset⟩

end BooleanPosetLemma

/-! ### Operator calculus in orthoposets (Proposition 4.2) -/

section OrthoposetCalculus

variable {P : Type*} [Orthoposet P]

/-- **Proposition 4.2(i)** (right complementation): `c(a, bᶜ) = c(a, b)`. -/
theorem commutatorOp_compl_right (a b : P) : commutatorOp a bᶜ = commutatorOp a b := by
  simp only [commutatorOp_eq_inter, Orthoposet.compl_compl]
  ac_rfl

/-- **Proposition 4.2(i)** (symmetry): `c(a, b) = c(b, a)`. -/
theorem commutatorOp_comm (a b : P) : commutatorOp a b = commutatorOp b a := by
  simp only [commutatorOp_eq_inter, Set.pair_comm]
  ac_rfl

/-- **Proposition 4.2(i)**: All eight complementation and swap symmetries of `c(a, b)`. -/
theorem commutatorOp_symmetries (a b : P) :
    commutatorOp a b = commutatorOp a bᶜ ∧
      commutatorOp a bᶜ = commutatorOp aᶜ b ∧
      commutatorOp aᶜ b = commutatorOp aᶜ bᶜ ∧
      commutatorOp aᶜ bᶜ = commutatorOp b a ∧
      commutatorOp b a = commutatorOp b aᶜ ∧
      commutatorOp b aᶜ = commutatorOp bᶜ a ∧
      commutatorOp bᶜ a = commutatorOp bᶜ aᶜ := by
  have h1 : commutatorOp a b = commutatorOp a bᶜ := (commutatorOp_compl_right a b).symm
  have h2 : commutatorOp a bᶜ = commutatorOp aᶜ b := by
    rw [commutatorOp_compl_right, commutatorOp_comm, ← commutatorOp_compl_right, commutatorOp_comm]
  have h3 : commutatorOp aᶜ b = commutatorOp aᶜ bᶜ := (commutatorOp_compl_right aᶜ b).symm
  have h4 : commutatorOp aᶜ bᶜ = commutatorOp b a := by
    rw [← h3, ← h2, ← h1, commutatorOp_comm]
  have h5 : commutatorOp b a = commutatorOp b aᶜ := (commutatorOp_compl_right b a).symm
  have h6 : commutatorOp b aᶜ = commutatorOp bᶜ a := by
    rw [commutatorOp_compl_right, commutatorOp_comm, ← commutatorOp_compl_right, commutatorOp_comm]
  have h7 : commutatorOp bᶜ a = commutatorOp bᶜ aᶜ := (commutatorOp_compl_right bᶜ a).symm
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **Proposition 4.2(ii)**: Compatibility is invariant under right complementation:
`a C b ↔ a C bᶜ`. -/
theorem compat_compl_right_iff (a b : P) : Compat a b ↔ Compat a bᶜ := by
  simp only [compat_iff, Orthoposet.compl_compl, Set.union_comm]

/-- **Proposition 4.2(iii)** (sharp symmetry): `S(a, b) = S(b, a)`. -/
theorem sharpOp_comm (a b : P) : sharpOp a b = sharpOp b a := by
  simp only [sharpOp_eq_inter, Set.pair_comm]
  ac_rfl

/-- **Proposition 4.2(iii)** (flat symmetry): `F(a, b) = F(b, a)`. -/
theorem flatOp_comm (a b : P) : flatOp a b = flatOp b a := by
  simp only [flatOp_eq_inter, Set.pair_comm]
  ac_rfl

/-- **Proposition 4.2(iv)** (De Morgan duality for `F`): `F(a, b) = (S(aᶜ, bᶜ))ᶜ`. -/
theorem flatOp_eq_image_compl_sharpOp (a b : P) :
    flatOp a b = Compl.compl '' sharpOp aᶜ bᶜ := by
  rw [sharpOp_def, image_compl_upperBounds, Set.image_union, Set.image_union,
    image_compl_lowerBounds, image_compl_lowerBounds, image_compl_lowerBounds,
    Set.image_pair, Set.image_pair, Set.image_pair, Orthoposet.compl_compl,
    Orthoposet.compl_compl, flatOp_def]

/-- **Proposition 4.2(iv)** (De Morgan duality for `S`): `S(a, b) = (F(aᶜ, bᶜ))ᶜ`. -/
theorem sharpOp_eq_image_compl_flatOp (a b : P) :
    sharpOp a b = Compl.compl '' flatOp aᶜ bᶜ := by
  have h := congrArg (Compl.compl '' ·) (flatOp_eq_image_compl_sharpOp aᶜ bᶜ)
  simpa only [image_compl_image_compl, Orthoposet.compl_compl] using h.symm

private lemma lowerBounds_bot_pair (x : P) : lowerBounds ({⊥, x} : Set P) = {⊥} := by
  ext z
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, le_bot_iff]
  exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hz ▸ bot_le⟩⟩

private lemma lowerBounds_top_pair (x : P) : lowerBounds ({⊤, x} : Set P) = lowerBounds {x} := by
  rw [Set.pair_comm, ← Set.singleton_union, lowerBounds_union_top]

/-- **Proposition 4.2(v)** (`S(⊥, a) = U(a)`). -/
theorem sharpOp_bot_left (a : P) : sharpOp ⊥ a = upperBounds {a} := by
  rw [sharpOp_def, lowerBounds_bot_pair, lowerBounds_bot_pair, Orthoposet.compl_bot,
    lowerBounds_top_pair, Set.union_self, Set.union_comm, upperBounds_union_bot,
    upperBounds_lowerBounds_singleton]

/-- **Proposition 4.2(v)** (`S(a, ⊥) = U(a)`). -/
theorem sharpOp_bot_right (a : P) : sharpOp a ⊥ = upperBounds {a} :=
  (sharpOp_comm a ⊥).trans (sharpOp_bot_left a)

/-- **Proposition 4.2(v)** (`S(a, a) = U(a)`). -/
theorem sharpOp_self (a : P) : sharpOp a a = upperBounds {a} := by
  rw [sharpOp_def, Set.pair_eq_singleton, Set.pair_comm aᶜ a, lowerBounds_pair_compl,
    upperBounds_union_bot, upperBounds_union_bot, upperBounds_lowerBounds_singleton]

/-- **Proposition 4.2(v)** (`S(a, aᶜ) = {⊤}`). -/
theorem sharpOp_compl_right (a : P) : sharpOp a aᶜ = {⊤} := by
  rw [sharpOp_eq_inter, lowerBounds_pair_compl, Orthoposet.compl_compl, Set.pair_eq_singleton,
    Set.pair_eq_singleton, upperBounds_lowerBounds_singleton, upperBounds_lowerBounds_singleton]
  have hbot : upperBounds ({⊥} : Set P) = Set.univ := by ext u; simp
  rw [hbot, Set.univ_inter, ← upperBounds_union, Set.singleton_union, upperBounds_pair_compl]

/-- **Proposition 4.2(v)** (`S(a, ⊤) = {⊤}`). -/
theorem sharpOp_top_right (a : P) : sharpOp a ⊤ = {⊤} := by
  rw [sharpOp_eq_inter, Set.pair_comm a ⊤, lowerBounds_top_pair, Orthoposet.compl_top,
    Set.pair_comm a ⊥, lowerBounds_bot_pair, Set.pair_comm aᶜ ⊤, lowerBounds_top_pair,
    upperBounds_lowerBounds_singleton, upperBounds_lowerBounds_singleton]
  have hbot : upperBounds ({⊥} : Set P) = Set.univ := by ext u; simp
  rw [hbot, Set.inter_univ, ← upperBounds_union, Set.singleton_union, upperBounds_pair_compl]

/-- **Proposition 4.2(v)** (`S(⊤, a) = {⊤}`). -/
theorem sharpOp_top_left (a : P) : sharpOp ⊤ a = {⊤} :=
  (sharpOp_comm ⊤ a).trans (sharpOp_top_right a)

private lemma image_compl_singleton_top : (Compl.compl '' ({⊤} : Set P)) = {⊥} := by
  rw [Set.image_singleton, Orthoposet.compl_top]

private lemma image_compl_upperBounds_singleton (x : P) :
    Compl.compl '' upperBounds ({x} : Set P) = lowerBounds {xᶜ} := by
  rw [image_compl_upperBounds, Set.image_singleton]

/-- **Proposition 4.2(vi)** (`F(⊥, a) = {⊥}`). -/
theorem flatOp_bot_left (a : P) : flatOp ⊥ a = {⊥} := by
  rw [flatOp_eq_image_compl_sharpOp, Orthoposet.compl_bot, sharpOp_top_left,
    image_compl_singleton_top]

/-- **Proposition 4.2(vi)** (`F(a, ⊥) = {⊥}`). -/
theorem flatOp_bot_right (a : P) : flatOp a ⊥ = {⊥} :=
  (flatOp_comm a ⊥).trans (flatOp_bot_left a)

/-- **Proposition 4.2(vi)** (`F(a, aᶜ) = {⊥}`). -/
theorem flatOp_compl_right (a : P) : flatOp a aᶜ = {⊥} := by
  rw [flatOp_eq_image_compl_sharpOp, Orthoposet.compl_compl, sharpOp_comm, sharpOp_compl_right,
    image_compl_singleton_top]

/-- **Proposition 4.2(vi)** (`F(a, a) = L(a)`). -/
theorem flatOp_self (a : P) : flatOp a a = lowerBounds {a} := by
  rw [flatOp_eq_image_compl_sharpOp, sharpOp_self, image_compl_upperBounds_singleton,
    Orthoposet.compl_compl]

/-- **Proposition 4.2(vi)** (`F(a, ⊤) = L(a)`). -/
theorem flatOp_top_right (a : P) : flatOp a ⊤ = lowerBounds {a} := by
  rw [flatOp_eq_image_compl_sharpOp, Orthoposet.compl_top, sharpOp_bot_right,
    image_compl_upperBounds_singleton, Orthoposet.compl_compl]

/-- **Proposition 4.2(vi)** (`F(⊤, a) = L(a)`). -/
theorem flatOp_top_left (a : P) : flatOp ⊤ a = lowerBounds {a} :=
  (flatOp_comm ⊤ a).trans (flatOp_top_right a)

/-- **Proposition 4.2(vii)** (`U(a, b) ⊆ S(a, b)`). -/
theorem upperBounds_pair_subset_sharpOp (a b : P) : upperBounds {a, b} ⊆ sharpOp a b := by
  intro u hu
  rw [mem_upperBounds] at hu
  rw [mem_sharpOp_iff]
  rintro z (⟨hza, _⟩ | ⟨hza, _⟩ | ⟨_, hzb⟩)
  · exact hza.trans (hu a (Set.mem_insert a {b}))
  · exact hza.trans (hu a (Set.mem_insert a {b}))
  · exact hzb.trans (hu b (Set.mem_insert_of_mem a rfl))

/-- **Proposition 4.2(vii)** (`L(a, b) ⊆ F(a, b)`). -/
theorem lowerBounds_pair_subset_flatOp (a b : P) : lowerBounds {a, b} ⊆ flatOp a b := by
  intro l hl
  rw [mem_lowerBounds] at hl
  rw [mem_flatOp_iff]
  rintro z (⟨haz, _⟩ | ⟨haz, _⟩ | ⟨_, hbz⟩)
  · exact (hl a (Set.mem_insert a {b})).trans haz
  · exact (hl a (Set.mem_insert a {b})).trans haz
  · exact (hl b (Set.mem_insert_of_mem a rfl)).trans hbz

/-- **Proposition 4.2(viii)** (commutator via `S`): `c(a, b) = S(a, b) ∩ U(L(aᶜ, bᶜ))`. -/
theorem commutatorOp_eq_sharpOp_inter (a b : P) :
    commutatorOp a b = sharpOp a b ∩ upperBounds (lowerBounds {aᶜ, bᶜ}) := by
  rw [commutatorOp_def, sharpOp_def, upperBounds_union]

/-- **Proposition 4.2(viii)** (complemented commutator via `F`):
`(c(a, b))ᶜ = F(a, b) ∩ L(U(aᶜ, bᶜ))`. -/
theorem image_compl_commutatorOp (a b : P) :
    Compl.compl '' commutatorOp a b = flatOp a b ∩ lowerBounds (upperBounds {aᶜ, bᶜ}) := by
  have hc : commutatorOp a b = commutatorOp aᶜ bᶜ :=
    (commutatorOp_symmetries a b).1.trans ((commutatorOp_symmetries a b).2.1.trans
      (commutatorOp_symmetries a b).2.2.1)
  rw [hc, commutatorOp_eq_sharpOp_inter, Set.image_inter Orthoposet.compl_injective,
    image_compl_upperBounds, image_compl_lowerBounds, Set.image_pair, Orthoposet.compl_compl,
    Orthoposet.compl_compl, ← flatOp_eq_image_compl_sharpOp]

private lemma lowerBounds_pair_of_le {a b : P} (hab : a ≤ b) :
    lowerBounds ({a, b} : Set P) = lowerBounds {a} := by
  ext z
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun h ↦ h.1, fun hza ↦ ⟨hza, hza.trans hab⟩⟩

private lemma upperBounds_pair_of_le {a b : P} (hab : a ≤ b) :
    upperBounds ({a, b} : Set P) = upperBounds {b} := by
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun h ↦ h.2, fun hbu ↦ ⟨hab.trans hbu, hbu⟩⟩

/-- **Proposition 4.2(ix)** (`a ≤ b → a C b`). -/
theorem compat_of_le {a b : P} (hab : a ≤ b) : Compat a b := by
  rw [compat_iff, lowerBounds_pair_of_le hab, upperBounds_union, upperBounds_lowerBounds_singleton]
  refine Set.Subset.antisymm (fun u hu ↦ ⟨hu, fun z hz ↦ ?_⟩) (fun _ hu ↦ hu.1)
  exact (hz (Set.mem_insert a {bᶜ})).trans (hu (Set.mem_singleton a))

/-- **Proposition 4.2(ix)** (`a ≤ b → bᶜ C aᶜ`). -/
theorem compat_compl_of_le {a b : P} (hab : a ≤ b) : Compat bᶜ aᶜ :=
  compat_of_le (Orthoposet.compl_anti hab)

/-- **Proposition 4.2(ix)** (`a ≤ b → c(a, b) = S(a, b) ∩ U(bᶜ)`). -/
theorem commutatorOp_eq_of_le {a b : P} (hab : a ≤ b) :
    commutatorOp a b = sharpOp a b ∩ upperBounds {bᶜ} := by
  rw [commutatorOp_eq_sharpOp_inter, Set.pair_comm aᶜ bᶜ,
    lowerBounds_pair_of_le (Orthoposet.compl_anti hab), upperBounds_lowerBounds_singleton]

/-- **Proposition 4.2(ix)** (`a ≤ b → (c(a, b))ᶜ = F(a, b) ∩ L(aᶜ)`). -/
theorem image_compl_commutatorOp_eq_of_le {a b : P} (hab : a ≤ b) :
    Compl.compl '' commutatorOp a b = flatOp a b ∩ lowerBounds {aᶜ} := by
  rw [image_compl_commutatorOp, Set.pair_comm aᶜ bᶜ,
    upperBounds_pair_of_le (Orthoposet.compl_anti hab), lowerBounds_upperBounds_singleton]

/-- **Proposition 4.2(ix)**: All four consequences of `a ≤ b`. -/
theorem orthoposet_le_properties {a b : P} (hab : a ≤ b) :
    Compat a b ∧ Compat bᶜ aᶜ ∧
      commutatorOp a b = sharpOp a b ∩ upperBounds {bᶜ} ∧
      Compl.compl '' commutatorOp a b = flatOp a b ∩ lowerBounds {aᶜ} :=
  ⟨compat_of_le hab, compat_compl_of_le hab, commutatorOp_eq_of_le hab,
    image_compl_commutatorOp_eq_of_le hab⟩

/-- **Proposition 4.2(x)** (sharp of orthogonal elements): `a ⊥ b → S(a, b) = U(a, b)`. -/
theorem sharpOp_eq_upperBounds_of_orthogonal {a b : P} (hab : Orthoposet.Orthogonal a b) :
    sharpOp a b = upperBounds {a, b} := by
  have hab' : a ≤ bᶜ := hab
  have hba' : b ≤ aᶜ := hab.symm
  rw [sharpOp_eq_inter, lowerBounds_pair_of_le hab', Set.pair_comm aᶜ b,
    lowerBounds_pair_of_le hba', upperBounds_lowerBounds_singleton,
    upperBounds_lowerBounds_singleton, Set.inter_assoc, ← upperBounds_union, Set.singleton_union]
  refine Set.Subset.antisymm (fun _ hu ↦ hu.2) (fun u hu ↦ ⟨fun z hz ↦ ?_, hu⟩)
  exact (hz (Set.mem_insert a {b})).trans (hu (Set.mem_insert a {b}))

/-- **Proposition 4.2(x)** (flat of orthogonal complements): `aᶜ ⊥ bᶜ → F(a, b) = L(a, b)`. -/
theorem flatOp_eq_lowerBounds_of_orthogonal_compl {a b : P} (hab : Orthoposet.Orthogonal aᶜ bᶜ) :
    flatOp a b = lowerBounds {a, b} := by
  rw [flatOp_eq_image_compl_sharpOp, sharpOp_eq_upperBounds_of_orthogonal hab,
    image_compl_upperBounds, Set.image_pair, Orthoposet.compl_compl, Orthoposet.compl_compl]

/-- **Proposition 4.2(xi)**: If `a C b` and `b C a`, then `S(a, b) = U(a, b)`. -/
theorem sharpOp_eq_upperBounds_of_compat {a b : P} (hab : Compat a b) (hba : Compat b a) :
    sharpOp a b = upperBounds {a, b} := by
  calc sharpOp a b
    _ = upperBounds (lowerBounds {a, b} ∪ lowerBounds {a, bᶜ}) ∩
          upperBounds (lowerBounds {b, a} ∪ lowerBounds {b, aᶜ}) := by
        rw [sharpOp_eq_inter, upperBounds_union, upperBounds_union, Set.pair_comm aᶜ b,
          Set.pair_comm a b]
        ac_rfl
    _ = upperBounds {a} ∩ upperBounds {b} := by rw [← hab, ← hba]
    _ = upperBounds {a, b} := by rw [← upperBounds_union, Set.singleton_union]

/-- **Proposition 4.2(xii)**: If `aᶜ C bᶜ` and `bᶜ C aᶜ`, then `F(a, b) = L(a, b)`. -/
theorem flatOp_eq_lowerBounds_of_compat_compl {a b : P} (hab : Compat aᶜ bᶜ)
    (hba : Compat bᶜ aᶜ) :
    flatOp a b = lowerBounds {a, b} := by
  rw [flatOp_eq_image_compl_sharpOp, sharpOp_eq_upperBounds_of_compat hab hba,
    image_compl_upperBounds, Set.image_pair, Orthoposet.compl_compl, Orthoposet.compl_compl]

/-- **Proposition 4.2(xiii)**: If `a C b` and `aᶜ C bᶜ`, then `c(a, b) = {⊤}`. -/
theorem commutatorOp_eq_top_of_compat {a b : P} (hab : Compat a b) (hac : Compat aᶜ bᶜ) :
    commutatorOp a b = {⊤} := by
  have hac' : upperBounds {aᶜ} = upperBounds (lowerBounds {aᶜ, bᶜ} ∪ lowerBounds {aᶜ, b}) := by
    simpa only [compat_iff, Orthoposet.compl_compl] using hac
  calc commutatorOp a b
    _ = upperBounds (lowerBounds {a, b} ∪ lowerBounds {a, bᶜ}) ∩
          upperBounds (lowerBounds {aᶜ, bᶜ} ∪ lowerBounds {aᶜ, b}) := by
        rw [commutatorOp_eq_inter, upperBounds_union, upperBounds_union]
        ac_rfl
    _ = upperBounds {a} ∩ upperBounds {aᶜ} := by rw [← hab, ← hac']
    _ = upperBounds {a, aᶜ} := by rw [← upperBounds_union, Set.singleton_union]
    _ = {⊤} := upperBounds_pair_compl a

end OrthoposetCalculus

/-! ### Skew and strong skew orthomodular posets (Propositions 4.3, 4.5 & Theorem 4.4) -/

section SkewAndStrongSkewCalculus

/-- **Proposition 4.3(i)** (sharp): In a skew orthomodular poset, `a ≤ b → S(a, b) = U(b)`. -/
theorem sharpOp_eq_of_le_of_skewOrthomodular {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] {a b : P} (hab : a ≤ b) :
    sharpOp a b = upperBounds {b} := by
  have hba : Compat b a := by
    rw [compat_iff, Set.pair_comm b a, lowerBounds_pair_of_le hab, upperBounds_union,
      upperBounds_lowerBounds_singleton, ← upperBounds_union, Set.singleton_union]
    exact IsSkewOrthomodularPoset.upperBounds_eq_of_le hab
  rw [sharpOp_eq_upperBounds_of_compat (compat_of_le hab) hba, upperBounds_pair_of_le hab]

/-- **Proposition 4.3(i)** (flat): In a skew orthomodular poset, `a ≤ b → F(a, b) = L(a)`. -/
theorem flatOp_eq_of_le_of_skewOrthomodular {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] {a b : P} (hab : a ≤ b) :
    flatOp a b = lowerBounds {a} := by
  rw [flatOp_eq_image_compl_sharpOp, sharpOp_comm,
    sharpOp_eq_of_le_of_skewOrthomodular (Orthoposet.compl_anti hab),
    image_compl_upperBounds_singleton, Orthoposet.compl_compl]

/-- **Proposition 4.3(ii)**: In a skew orthomodular poset, `a ≤ b → c(a, b) = {⊤}`. -/
theorem commutatorOp_eq_top_of_le_of_skewOrthomodular {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] {a b : P} (hab : a ≤ b) :
    commutatorOp a b = {⊤} := by
  rw [commutatorOp_eq_of_le hab, sharpOp_eq_of_le_of_skewOrthomodular hab, ← upperBounds_union,
    Set.singleton_union, upperBounds_pair_compl]

/-- **Proposition 4.3**: In a skew orthomodular poset, `a ≤ b` implies `S(a, b) = U(b)`,
`F(a, b) = L(a)`, and `c(a, b) = {⊤}`. -/
theorem skewOrthomodular_sharpFlat_of_le {P : Type*} [Orthoposet P] [IsSkewOrthomodularPoset P]
    {a b : P} (hab : a ≤ b) :
    (sharpOp a b = upperBounds {b} ∧ flatOp a b = lowerBounds {a}) ∧ commutatorOp a b = {⊤} :=
  ⟨⟨sharpOp_eq_of_le_of_skewOrthomodular hab, flatOp_eq_of_le_of_skewOrthomodular hab⟩,
    commutatorOp_eq_top_of_le_of_skewOrthomodular hab⟩

/-- **Theorem 4.4** (`(i) → (ii)`): In a strong skew orthomodular poset, compatibility is
symmetric. -/
theorem Compat.symm_of_strongSkewOrthomodular {P : Type*} [Orthoposet P]
    [IsStrongSkewOrthomodularPoset P] {a b : P} (hab : Compat a b) :
    Compat b a := by
  have hUab' : upperBounds {a, bᶜ} = upperBounds (lowerBounds {a, b} ∪ {bᶜ}) := by
    calc upperBounds {a, bᶜ}
      _ = upperBounds {a} ∩ upperBounds {bᶜ} := by
          rw [← upperBounds_union, Set.singleton_union]
      _ = upperBounds (lowerBounds {a, b}) ∩ upperBounds (lowerBounds {a, bᶜ}) ∩
            upperBounds {bᶜ} := by rw [hab, upperBounds_union]
      _ = upperBounds (lowerBounds {a, b}) ∩ upperBounds {bᶜ} := by
          rw [Set.inter_assoc]
          congr 1
          refine Set.Subset.antisymm (fun _ hu ↦ hu.2) (fun u hu ↦ ⟨fun z hz ↦ ?_, hu⟩)
          exact (hz (Set.mem_insert_of_mem a rfl)).trans (hu (Set.mem_singleton bᶜ))
      _ = upperBounds (lowerBounds {a, b} ∪ {bᶜ}) := upperBounds_union.symm
  have hLa'b : lowerBounds {aᶜ, b} = lowerBounds ({b} ∪ upperBounds {aᶜ, bᶜ}) := by
    have hc := congrArg (Compl.compl '' ·) hUab'
    simpa only [image_compl_upperBounds, image_compl_lowerBounds, Set.image_pair,
      Set.image_union, Set.image_singleton, Orthoposet.compl_compl, Set.union_comm] using hc
  have hmem : b ∈ upperBounds (lowerBounds {a, b}) :=
    fun z hz ↦ hz (Set.mem_insert_of_mem a rfl)
  rw [compat_iff]
  calc upperBounds {b}
    _ = upperBounds (lowerBounds {a, b} ∪
          lowerBounds ({b} ∪ (Compl.compl '' lowerBounds {a, b}))) :=
        IsStrongSkewOrthomodularPoset.upperBounds_eq_of_mem_upperBounds hmem
    _ = upperBounds (lowerBounds {a, b} ∪ lowerBounds {aᶜ, b}) := by
        rw [image_compl_lowerBounds, Set.image_pair, ← hLa'b]
    _ = upperBounds (lowerBounds {b, a} ∪ lowerBounds {b, aᶜ}) := by
        rw [Set.pair_comm a b, Set.pair_comm aᶜ b]

/-- **Theorem 4.4** (`(i) ↔ (ii)`): In a strong skew orthomodular poset, `a C b ↔ b C a`. -/
theorem compat_comm_of_strongSkewOrthomodular {P : Type*} [Orthoposet P]
    [IsStrongSkewOrthomodularPoset P] (a b : P) :
    Compat a b ↔ Compat b a :=
  ⟨Compat.symm_of_strongSkewOrthomodular, Compat.symm_of_strongSkewOrthomodular⟩

/-- **Theorem 4.4** (`(i) ↔ (iii)`): In a strong skew orthomodular poset,
`a C b ↔ c(a, b) = {⊤}`. -/
theorem compat_iff_commutatorOp_eq_top {P : Type*} [Orthoposet P]
    [IsStrongSkewOrthomodularPoset P] (a b : P) :
    Compat a b ↔ commutatorOp a b = {⊤} := by
  refine ⟨fun hab ↦ ?_, fun hc ↦ ?_⟩
  · have h1 : Compat bᶜ a :=
      Compat.symm_of_strongSkewOrthomodular ((compat_compl_right_iff a b).mp hab)
    have h2 : Compat aᶜ bᶜ :=
      Compat.symm_of_strongSkewOrthomodular ((compat_compl_right_iff bᶜ a).mp h1)
    exact commutatorOp_eq_top_of_compat hab h2
  · let A : Set P := lowerBounds {a, b} ∪ lowerBounds {a, bᶜ}
    have haA : a ∈ upperBounds A := by
      rintro z (hz | hz)
      · exact hz (Set.mem_insert a {b})
      · exact hz (Set.mem_insert a {bᶜ})
    have hLbot : lowerBounds ({a} ∪ (Compl.compl '' A)) = {⊥} := by
      ext z
      rw [Set.mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ bot_mem_lowerBounds _⟩
      have hza : z ≤ a := hz (Or.inl (Set.mem_singleton a))
      have hcomplA : Compl.compl '' A = upperBounds {aᶜ, bᶜ} ∪ upperBounds {aᶜ, b} := by
        simp only [A, Set.image_union, image_compl_lowerBounds, Set.image_pair,
          Orthoposet.compl_compl]
      rw [hcomplA] at hz
      have hzc : z ∈ Compl.compl '' commutatorOp a b := by
        rw [image_compl_commutatorOp, flatOp_eq_inter]
        refine ⟨⟨⟨fun u hu ↦ hza.trans (hu (Set.mem_insert a {b})),
          fun u hu ↦ hza.trans (hu (Set.mem_insert a {bᶜ}))⟩,
          fun u hu ↦ hz (Or.inr (Or.inr hu))⟩,
          fun u hu ↦ hz (Or.inr (Or.inl hu))⟩
      rw [hc, image_compl_singleton_top, Set.mem_singleton_iff] at hzc
      exact hzc
    rw [compat_iff]
    calc upperBounds {a}
      _ = upperBounds (A ∪ lowerBounds ({a} ∪ (Compl.compl '' A))) :=
          IsStrongSkewOrthomodularPoset.upperBounds_eq_of_mem_upperBounds haA
      _ = upperBounds (A ∪ {⊥}) := by rw [hLbot]
      _ = upperBounds A := upperBounds_union_bot A

/-- **Theorem 4.4**: In a strong skew orthomodular poset, `a C b`, `b C a`, and `c(a, b) = {⊤}`
are equivalent. -/
theorem strongSkewOrthomodular_compat_tfae {P : Type*} [Orthoposet P]
    [IsStrongSkewOrthomodularPoset P] (a b : P) :
    List.TFAE [Compat a b, Compat b a, commutatorOp a b = {⊤}] := by
  tfae_have 1 ↔ 2 := compat_comm_of_strongSkewOrthomodular a b
  tfae_have 1 ↔ 3 := compat_iff_commutatorOp_eq_top a b
  tfae_finish

/-- **Proposition 4.5**: An orthoposet whose compatibility relation is symmetric is a skew
orthomodular poset. -/
theorem isSkewOrthomodularPoset_of_symmetric_compat {P : Type*} [Orthoposet P]
    (hsym : Std.Symm (Compat (P := P))) :
    IsSkewOrthomodularPoset P where
  upperBounds_eq_of_le {a b} hab := by
    have hba : Compat b a := hsym.symm _ _ (compat_of_le hab)
    rw [compat_iff, Set.pair_comm b a, lowerBounds_pair_of_le hab, upperBounds_union,
      upperBounds_lowerBounds_singleton, ← upperBounds_union, Set.singleton_union] at hba
    exact hba

end SkewAndStrongSkewCalculus

/-! ### Ternary Pixley operator and Boolean posets (Proposition 4.6 & Corollary 4.7) -/

section PixleyOperator

/-- The ternary *Pixley operator* `T(x, y, z) := Min U(L(x, z), L(x, yᶜ, zᶜ), L(xᶜ, yᶜ, z))`. -/
@[expose] def pixleyOp {P : Type*} [PartialOrder P] [Compl P] (x y z : P) : Set P :=
  Order.minimalElements
    (upperBounds (lowerBounds {x, z} ∪ lowerBounds {x, yᶜ, zᶜ} ∪ lowerBounds {xᶜ, yᶜ, z}))

/-- Definitional unfolding of `pixleyOp`. -/
theorem pixleyOp_def {P : Type*} [PartialOrder P] [Compl P] (x y z : P) :
    pixleyOp x y z =
      Order.minimalElements
        (upperBounds (lowerBounds {x, z} ∪ lowerBounds {x, yᶜ, zᶜ} ∪ lowerBounds {xᶜ, yᶜ, z})) :=
  rfl

/-- Elementwise characterization of `pixleyOp`. -/
theorem mem_pixleyOp_iff {P : Type*} [PartialOrder P] [Compl P] {x y z u : P} :
    u ∈ pixleyOp x y z ↔
      u ∈ upperBounds (lowerBounds {x, z} ∪ lowerBounds {x, yᶜ, zᶜ} ∪ lowerBounds {xᶜ, yᶜ, z}) ∧
        ∀ v ∈ upperBounds (lowerBounds {x, z} ∪ lowerBounds {x, yᶜ, zᶜ} ∪ lowerBounds {xᶜ, yᶜ, z}),
          v ≤ u → v = u :=
  Iff.rfl

private lemma lowerBounds_insert_compl_pair {P : Type*} [Orthoposet P] (x w : P) :
    lowerBounds ({x, xᶜ, w} : Set P) = {⊥} := by
  ext z
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hzx, hzxc, _⟩ ↦ ?_, fun hz ↦ ⟨hz ▸ bot_le, hz ▸ bot_le, hz ▸ bot_le⟩⟩
  have hzmem : z ∈ lowerBounds ({x, xᶜ} : Set P) := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨hzx, hzxc⟩
  rwa [lowerBounds_pair_compl, Set.mem_singleton_iff] at hzmem

private lemma lowerBounds_compl_insert_pair {P : Type*} [Orthoposet P] (x w : P) :
    lowerBounds ({xᶜ, x, w} : Set P) = {⊥} := by
  have hset : ({xᶜ, x, w} : Set P) = {x, xᶜ, w} := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset, lowerBounds_insert_compl_pair]

private lemma lowerBounds_triple_compl_right {P : Type*} [Orthoposet P] (x y : P) :
    lowerBounds ({x, y, xᶜ} : Set P) = {⊥} := by
  have hset : ({x, y, xᶜ} : Set P) = {x, xᶜ, y} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset, lowerBounds_insert_compl_pair]

/-- Simplification of `pixleyOp x x z` in any orthoposet:
`T(x, x, z) = Min U(L(x, z) ∪ L(xᶜ, z))`. -/
theorem pixleyOp_self_left {P : Type*} [Orthoposet P] (x z : P) :
    pixleyOp x x z =
      Order.minimalElements (upperBounds (lowerBounds {x, z} ∪ lowerBounds {xᶜ, z})) := by
  have hset : ({xᶜ, xᶜ, z} : Set P) = {xᶜ, z} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self_left]
  rw [pixleyOp_def, lowerBounds_insert_compl_pair, hset, upperBounds_union, upperBounds_union,
    upperBounds_union, Set.inter_assoc, ← upperBounds_union, Set.union_comm {⊥},
    upperBounds_union_bot, ← upperBounds_union]

/-- Symmetry between `T(x, z, z)` and `T(z, z, x)` in any orthoposet. -/
theorem pixleyOp_self_right {P : Type*} [Orthoposet P] (x z : P) :
    pixleyOp x z z = pixleyOp z z x := by
  have hmid : ({x, zᶜ, zᶜ} : Set P) = {zᶜ, x} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hright : ({xᶜ, zᶜ, z} : Set P) = {zᶜ, z, xᶜ} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [pixleyOp_def, hmid, hright, lowerBounds_compl_insert_pair, Set.pair_comm x z,
    upperBounds_union_bot, pixleyOp_self_left]

/-- Minority identity `T(x, y, x) = {x}` holds unconditionally in every orthoposet. -/
theorem pixleyOp_outer_eq {P : Type*} [Orthoposet P] (x y : P) :
    pixleyOp x y x = {x} := by
  have hright : ({xᶜ, yᶜ, x} : Set P) = {xᶜ, x, yᶜ} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [pixleyOp_def, Set.pair_eq_singleton, lowerBounds_triple_compl_right, hright,
    lowerBounds_compl_insert_pair, upperBounds_union_bot, upperBounds_union_bot,
    upperBounds_lowerBounds_singleton, Order.minimalElements_upperBounds_singleton]

/-- Evaluation of `Min UL(U(x, xᶜ) ∪ {z}) = {z}` in any orthoposet. -/
theorem minimalElements_upperBounds_lowerBounds_compl_pair {P : Type*} [Orthoposet P] (x z : P) :
    Order.minimalElements (upperBounds (lowerBounds (upperBounds {x, xᶜ} ∪ {z}))) = {z} := by
  rw [upperBounds_pair_compl, Set.union_comm, lowerBounds_union_top,
    upperBounds_lowerBounds_singleton, Order.minimalElements_upperBounds_singleton]

/-- **Proposition 4.6** (`main.tex` lines 528–549, repaired right-hand side with
`Order.minimalElements`): in any orthoposet `P`, `pixleyOp` satisfies the three Pixley identities
if and only if `Min UL(U(x, xᶜ) ∪ {y}) = Min U(L(x, y) ∪ L(xᶜ, y))` for all `x, y : P`. -/
theorem pixleyOp_identities_iff {P : Type*} [Orthoposet P] :
    (∀ x y z : P, pixleyOp x x z = {z} ∧ pixleyOp x z z = {x} ∧ pixleyOp x y x = {x}) ↔
      (∀ x y : P,
        Order.minimalElements (upperBounds (lowerBounds (upperBounds {x, xᶜ} ∪ {y}))) =
          Order.minimalElements (upperBounds (lowerBounds {x, y} ∪ lowerBounds {xᶜ, y}))) := by
  refine ⟨fun h x y ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [minimalElements_upperBounds_lowerBounds_compl_pair, ← pixleyOp_self_left]
    exact (h x x y).1.symm
  · refine ⟨?_, ?_, pixleyOp_outer_eq x y⟩
    · rw [pixleyOp_self_left, ← h x z, minimalElements_upperBounds_lowerBounds_compl_pair]
    · rw [pixleyOp_self_right, pixleyOp_self_left, ← h z x,
        minimalElements_upperBounds_lowerBounds_compl_pair]

/-- On `Bool`, the ternary Pixley operator satisfies all three Pixley identities. -/
theorem bool_pixleyOp_identities :
    ∀ x y z : Bool, pixleyOp x x z = {z} ∧ pixleyOp x z z = {x} ∧ pixleyOp x y x = {x} := by
  have : IsBooleanPoset Bool := isBooleanPoset_of_booleanAlgebra Bool
  rw [pixleyOp_identities_iff]
  intro x y
  exact congrArg Order.minimalElements
    (distributive_upperBounds_lowerBounds_upperBounds_union_singleton x xᶜ y)

/-- **Source erratum witness for Proposition 4.6(ii)**: Without `Order.minimalElements` on the
right-hand side of Proposition 4.6(ii), the equivalence fails on the Boolean poset `Bool` at
`x = false, y = false`, where the left-hand side is `{false}` while the un-repaired right-hand
side is `upperBounds {false} = {false, true}`. -/
theorem not_pixleyOp_identities_iff_unrepaired_bool :
    ¬ ((∀ x y z : Bool, pixleyOp x x z = {z} ∧ pixleyOp x z z = {x} ∧ pixleyOp x y x = {x}) ↔
      (∀ x y : Bool,
        Order.minimalElements (upperBounds (lowerBounds (upperBounds {x, xᶜ} ∪ {y}))) =
          upperBounds (lowerBounds {x, y} ∪ lowerBounds {xᶜ, y}))) := by
  rintro ⟨himp, _⟩
  have h00 := himp bool_pixleyOp_identities false false
  rw [minimalElements_upperBounds_lowerBounds_compl_pair] at h00
  have htrue : true ∈ upperBounds (lowerBounds ({false, false} : Set Bool) ∪
      lowerBounds ({falseᶜ, false} : Set Bool)) := by
    rw [mem_upperBounds]
    intro z _
    exact le_top
  rw [← h00, Set.mem_singleton_iff] at htrue
  exact Bool.noConfusion htrue

/-- **Corollary 4.7**: In a Boolean poset, `pixleyOp` satisfies all three Pixley identities:
`T(x, x, z) = {z}`, `T(x, z, z) = {x}`, and `T(x, y, x) = {x}`. -/
theorem booleanPoset_pixleyOp {P : Type*} [Orthoposet P] [IsBooleanPoset P] (x y z : P) :
    pixleyOp x x z = {z} ∧ pixleyOp x z z = {x} ∧ pixleyOp x y x = {x} := by
  refine (pixleyOp_identities_iff.mpr fun a b ↦ ?_) x y z
  exact congrArg Order.minimalElements
    (distributive_upperBounds_lowerBounds_upperBounds_union_singleton a aᶜ b)

end PixleyOperator

end Papers.arxiv_2502_01266
