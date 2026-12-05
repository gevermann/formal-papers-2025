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
# Concrete Poset Constructions: Example 3.8, Figure 2, and Figure 3

This module formalizes under standard Lean axioms the concrete orthoposet constructions from
Ivan Chajda and Helmut Länger, *Derived operators on skew orthomodular and strong skew
orthomodular posets* (`arXiv:2502.01266v1`):

1. **The Chajda–Länger atom–coatom family `ChajdaPoset α`**: for an arbitrary type
   `α : Type*`, the bounded orthoposet `α ⊕ α ⊕ {⊥, ⊤}` with `atom a ≤ coatom b ↔ a ≠ b`,
   satisfying both ascending and descending chain conditions (`WellFoundedGT` and `WellFoundedLT`)
   without any finiteness assumption. We establish the exact characterization
   `IsStrongSkewOrthomodularPoset (ChajdaPoset α) ↔ ¬ Nonempty (α ≃ Fin 2)`, showing that
   `ChajdaPoset (Fin 2)` is order-isomorphic to the six-element benzene ortholattice `BenzeneO6`
   (a lattice that fails skew orthomodularity), whereas for every other cardinality `ChajdaPoset α`
   is a strong skew orthomodular and Boolean poset (`IsBooleanPoset (ChajdaPoset α)`). We further
   characterize when `ChajdaPoset α` carries a compatible `BooleanAlgebra` structure (`IsEmpty α`,
   `Nonempty (α ≃ Fin 1)`, or `Nonempty (α ≃ Fin 3)`) and prove that whenever `α` contains four
   pairwise distinct elements, `ChajdaPoset α` is neither an orthomodular poset nor a lattice.
2. **The ten-element Figure 2 poset `Fig2Poset`** (`ChajdaPoset (Fin 4)`): a finite strong skew
   orthomodular poset of cardinality `10` that is neither an orthomodular poset nor a lattice.
3. **The twelve-element Figure 3 poset `Fig3Poset` and repaired `BooleanPoset12`**: we formalize
   the exact 12-element Hasse diagram drawn in Figure 3 (`Fig3Poset`), showing that it is a
   non-lattice orthoposet of cardinality `12` that fails skew orthomodularity (and hence fails to
   be a Boolean poset) because `a < d'` with `IsGLB {d', a'} ⊥`, and we also construct the
   12-element non-lattice Boolean poset `BooleanPoset12` obtained by pasting two 8-element
   Boolean algebras along `{0, e, e', 1}`.

## Main declarations

- `ChajdaPoset`, `ChajdaPoset.instPartialOrder`, `ChajdaPoset.instBoundedOrder`,
  `ChajdaPoset.instCompl`, `ChajdaPoset.instOrthoposet`, `ChajdaPoset.instFintype`,
  `ChajdaPoset.card`, `ChajdaPoset.instWellFoundedLT`, `ChajdaPoset.instWellFoundedGT`:
  universe-polymorphic atom–coatom orthoposet construction, finite cardinality `2 * |α| + 2`,
  and chain conditions for arbitrary `α`.
- `isStrongSkewOrthomodularPoset_chajdaPoset_iff`, `chajdaPosetFin2OrderIso`,
  `chajdaPosetOrderIsoBenzeneO6`, `not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2`,
  `not_isStrongSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2`,
  `exists_lattice_chajdaPoset_of_equiv_fin2`,
  `not_exists_orthomodularPoset_chajdaPoset_of_equiv_fin2`: sharp `|α| ≠ 2` characterization of
  strong skew orthomodularity and the `|α| = 2` benzene lattice counterexample.
- `chajdaPosetEmptyOrderIso`, `chajdaPosetFin1OrderIso`, `chajdaPosetFin3OrderIso`,
  `exists_booleanAlgebra_chajdaPoset_iff`, `isBooleanPoset_chajdaPoset_iff`,
  `chajdaPoset_properties_of_four_distinct`: `BooleanAlgebra` classification for `|α| ∈ {0, 1, 3}`,
  Boolean poset characterization, and non-orthomodular / non-lattice properties for `|α| ≥ 4`.
- `Fig2Poset`, `fig2Poset_card`, `fig2Poset_isStrongSkewOrthomodularPoset`,
  `fig2Poset_isBooleanPoset`, `fig2Poset_not_orthomodularPoset`, `fig2Poset_not_lattice`,
  `fig2Poset_not_booleanAlgebra`: the 10-element Figure 2 strong skew orthomodular poset.
- `IsBooleanPoset.toIsSkewOrthomodularPoset`, `Fig3Poset`, `fig3Poset_card`,
  `fig3Poset_not_isSkewOrthomodularPoset`, `fig3Poset_not_isBooleanPoset`,
  `fig3Poset_upperBounds_a_c`, `fig3Poset_minimalElements_upperBounds_a_c`,
  `fig3Poset_not_exists_isLUB_a_c`, `fig3Poset_not_lattice`: the 12-element Figure 3 poset.
- `BooleanPoset12`, `booleanPoset12_card`, `booleanPoset12_isBooleanPoset`,
  `booleanPoset12_isSkewOrthomodularPoset`, `booleanPoset12_not_lattice`: the repaired
  12-element non-lattice Boolean poset.

## Source correspondence

- Section 3 (`main.tex` lines 248–317):
  - Example 3.8 (`\label{ex1}`, lines 248–263): `ChajdaPoset`,
    `isStrongSkewOrthomodularPoset_chajdaPoset_iff`, `chajdaPosetFin2OrderIso`,
    `not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2`,
    `exists_booleanAlgebra_chajdaPoset_iff`, `isBooleanPoset_chajdaPoset_iff`,
    `chajdaPoset_properties_of_four_distinct`.
  - Figure 2 (`main.tex` lines 265–317): `Fig2Poset`, `fig2Poset_card`,
    `fig2Poset_isStrongSkewOrthomodularPoset`, `fig2Poset_not_orthomodularPoset`,
    `fig2Poset_not_lattice`, `fig2Poset_not_booleanAlgebra`.
- Section 4 (`main.tex` lines 338–412):
  - Lemma 4.1(i) (`main.tex` lines 338–356): `IsBooleanPoset.toIsSkewOrthomodularPoset`.
  - Figure 3 (`main.tex` lines 358–412): `Fig3Poset`, `fig3Poset_card`,
    `fig3Poset_not_isSkewOrthomodularPoset`, `fig3Poset_not_isBooleanPoset`,
    `fig3Poset_not_lattice`, `BooleanPoset12`, `booleanPoset12_isBooleanPoset`,
    `booleanPoset12_not_lattice`.

## Formalization Notes

- **Example 3.8 (`\label{ex1}`, `main.tex` lines 248–263)**: The preprint states that
  `ChajdaPoset α` is a strong skew orthomodular poset for an arbitrary index set `A`, and later
  notes on line 262 that when `|A| = 2` it is a non-orthomodular lattice. In fact, when `|A| = 2`
  (`Nonempty (α ≃ Fin 2)`), `ChajdaPoset α` is order-isomorphic to the six-element benzene
  ortholattice `BenzeneO6` (`chajdaPosetOrderIsoBenzeneO6`), which is neither skew orthomodular
  (`not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2`) nor strong skew orthomodular
  (`not_isStrongSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2`); the step `U(A \setminus {c}) =
  U(c')` on line 253 fails when `|A| = 2`. The exact necessary and sufficient condition is
  `¬ Nonempty (α ≃ Fin 2)` (`isStrongSkewOrthomodularPoset_chajdaPoset_iff`).
- **Figure 3 (`main.tex` lines 358–412)**: The Hasse diagram drawn in Figure 3 connects `a` to
  `d'` (rather than `e`) and `d` to `a'` (rather than `e'`), with `e < c'` and `e' < b'`. In that
  12-element orthoposet (`Fig3Poset`), `a < d'` and `IsGLB {d', a'} ⊥`, so `Fig3Poset` fails even
  skew orthomodularity (`fig3Poset_not_isSkewOrthomodularPoset`) and hence is not a Boolean poset
  (`fig3Poset_not_isBooleanPoset`). Pasting two 8-element Boolean algebras `{0, a, b, e', e, a', b',
  1}` and `{0, c, d, e, e', c', d', 1}` along `{0, e, e', 1}` (`BooleanPoset12`) yields the
  intended 12-element non-lattice Boolean poset (`booleanPoset12_isBooleanPoset`,
  `booleanPoset12_not_lattice`).
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2502_01266

/-! ### Example 3.8: The Chajda–Länger atom–coatom family `ChajdaPoset α` -/

/-- The Chajda–Länger atom–coatom orthoposet over an index type `α : Type*`, consisting of a
bottom element `bot`, a top element `top`, an antichain of atoms `atom a`, and an antichain of
coatoms `coatom a` (`a : α`) with `atom a ≤ coatom b` if and only if `a ≠ b`. -/
inductive ChajdaPoset (α : Type*) : Type _
  /-- Bottom element `0` (`⊥`). -/ | bot
  /-- Top element `1` (`⊤`). -/ | top
  /-- Atom indexed by `a : α`. -/ | atom (a : α)
  /-- Coatom `a'` indexed by `a : α`. -/ | coatom (a : α)
  deriving DecidableEq

namespace ChajdaPoset

section OrderAndOrthoposet

variable {α : Type*}

/-- Underlying order relation on `ChajdaPoset α`: `bot` is least, `top` is greatest, atoms and
coatoms form antichains, and `atom a ≤ coatom b ↔ a ≠ b`. -/
def le : ChajdaPoset α → ChajdaPoset α → Prop
  | .bot, _ => True
  | _, .top => True
  | .atom a, .atom b => a = b
  | .coatom a, .coatom b => a = b
  | .atom a, .coatom b => a ≠ b
  | _, _ => False

/-- Partial order structure on `ChajdaPoset α`. -/
instance instPartialOrder : PartialOrder (ChajdaPoset α) where
  le := ChajdaPoset.le
  le_refl x := by cases x <;> simp [ChajdaPoset.le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z
    all_goals
      try exact fun _ _ ↦ trivial
      try exact False.elim
      try exact fun _ h ↦ False.elim h
    · exact Eq.trans
    · rintro rfl h; exact h
    · rintro h rfl; exact h
    · exact Eq.trans
  le_antisymm x y := by
    cases x <;> cases y <;> simp_all [ChajdaPoset.le]

/-- Definitional unfolding of `(· ≤ ·)` on `ChajdaPoset α`. -/
theorem le_def (x y : ChajdaPoset α) : (x ≤ y) = ChajdaPoset.le x y := rfl

/-- Disjunctive characterization of `x ≤ y` in `ChajdaPoset α`. -/
theorem le_iff {x y : ChajdaPoset α} :
    x ≤ y ↔ x = y ∨ x = bot ∨ y = top ∨ ∃ a b : α, x = atom a ∧ y = coatom b ∧ a ≠ b := by
  cases x <;> cases y <;> simp [le_def, ChajdaPoset.le]

@[simp, grind =] theorem atom_le_atom_iff {a b : α} : atom a ≤ atom b ↔ a = b := Iff.rfl
@[simp, grind =] theorem coatom_le_coatom_iff {a b : α} : coatom a ≤ coatom b ↔ a = b := Iff.rfl
@[simp, grind =] theorem atom_le_coatom_iff {a b : α} : atom a ≤ coatom b ↔ a ≠ b := Iff.rfl
@[simp] theorem not_coatom_le_atom (a b : α) : ¬ coatom a ≤ atom b := not_false
@[simp] theorem not_atom_le_bot (a : α) : ¬ atom a ≤ bot := not_false
@[simp] theorem not_coatom_le_bot (a : α) : ¬ coatom a ≤ bot := not_false
@[simp] theorem not_top_le_atom (a : α) : ¬ top ≤ atom a := not_false
@[simp] theorem not_top_le_coatom (a : α) : ¬ top ≤ coatom a := not_false
@[simp] theorem not_top_le_bot : ¬ (top : ChajdaPoset α) ≤ bot := not_false

/-- Bounded order on `ChajdaPoset α` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder (ChajdaPoset α) where
  top := .top
  le_top x := by cases x <;> trivial
  bot := .bot
  bot_le _ := trivial

/-- Definitional equality `ChajdaPoset.bot = ⊥`. -/
theorem bot_eq_bot : (bot : ChajdaPoset α) = ⊥ := rfl

/-- Definitional equality `ChajdaPoset.top = ⊤`. -/
theorem top_eq_top : (top : ChajdaPoset α) = ⊤ := rfl

/-- `ChajdaPoset α` is nontrivial (`⊥ ≠ ⊤`) for every `α`. -/
instance instNontrivial : Nontrivial (ChajdaPoset α) where
  exists_pair_ne := ⟨.bot, .top, fun h ↦ nomatch h⟩

/-- Decidability of `(· ≤ ·)` on `ChajdaPoset α` whenever `α` has decidable equality. -/
instance instDecidableRelLE [DecidableEq α] :
    DecidableRel (· ≤ · : ChajdaPoset α → ChajdaPoset α → Prop)
  | .bot, _ => isTrue trivial
  | .top, .top => isTrue trivial
  | .top, .bot | .top, .atom _ | .top, .coatom _ => isFalse not_false
  | .atom _, .bot | .coatom _, .bot | .coatom _, .atom _ => isFalse not_false
  | .atom _, .top | .coatom _, .top => isTrue trivial
  | .atom a, .atom b => inferInstanceAs (Decidable (a = b))
  | .coatom a, .coatom b => inferInstanceAs (Decidable (a = b))
  | .atom a, .coatom b => inferInstanceAs (Decidable (a ≠ b))

/-- Orthocomplementation on `ChajdaPoset α` swapping `bot ↔ top` and `atom a ↔ coatom a`. -/
instance instCompl : Compl (ChajdaPoset α) where
  compl
    | .bot => .top
    | .top => .bot
    | .atom a => .coatom a
    | .coatom a => .atom a

@[simp, grind =] theorem compl_bot : (bot : ChajdaPoset α)ᶜ = top := rfl
@[simp, grind =] theorem compl_top : (top : ChajdaPoset α)ᶜ = bot := rfl
@[simp, grind =] theorem compl_atom (a : α) : (atom a)ᶜ = coatom a := rfl
@[simp, grind =] theorem compl_coatom (a : α) : (coatom a)ᶜ = atom a := rfl

/-- `ChajdaPoset α` forms an orthoposet for every index type `α`. -/
instance instOrthoposet : Orthoposet (ChajdaPoset α) where
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} h := by
    cases x <;> cases y <;> simp_all only [le_iff, compl_bot, compl_top, compl_atom, compl_coatom,
      reduceCtorEq, false_or, or_false, false_and, and_false, exists_false, or_true,
      atom.injEq, coatom.injEq]
    rcases h with ⟨_, _, rfl, rfl, hab⟩
    exact ⟨_, _, rfl, rfl, hab.symm⟩
  isLUB_compl x := by
    refine ⟨top_mem_upperBounds _, fun u hu ↦ ?_⟩
    have hx : x ≤ u := hu (Set.mem_insert x {xᶜ})
    have hxc : xᶜ ≤ u := hu (Set.mem_insert_of_mem x rfl)
    cases x <;> cases u <;> simp_all [compl, bot_eq_bot, top_eq_top]
  isGLB_compl x := by
    refine ⟨bot_mem_lowerBounds _, fun l hl ↦ ?_⟩
    have hx : l ≤ x := hl (Set.mem_insert x {xᶜ})
    have hxc : l ≤ xᶜ := hl (Set.mem_insert_of_mem x rfl)
    cases x <;> cases l <;> simp_all [compl, bot_eq_bot, top_eq_top]

/-- Explicit bijection between `ChajdaPoset α` and `Unit ⊕ Unit ⊕ α ⊕ α`. -/
def equivSum : ChajdaPoset α ≃ Unit ⊕ Unit ⊕ α ⊕ α where
  toFun
    | .bot => Sum.inl ()
    | .top => Sum.inr (Sum.inl ())
    | .atom a => Sum.inr (Sum.inr (Sum.inl a))
    | .coatom a => Sum.inr (Sum.inr (Sum.inr a))
  invFun
    | Sum.inl () => .bot
    | Sum.inr (Sum.inl ()) => .top
    | Sum.inr (Sum.inr (Sum.inl a)) => .atom a
    | Sum.inr (Sum.inr (Sum.inr a)) => .coatom a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | a | a <;> rfl

/-- Finite enumeration of `ChajdaPoset α` whenever `α` is a `Fintype`. -/
instance instFintype [Fintype α] : Fintype (ChajdaPoset α) :=
  Fintype.ofEquiv _ equivSum.symm

/-- `ChajdaPoset α` has cardinality `2 * Fintype.card α + 2`. -/
theorem card [Fintype α] : Fintype.card (ChajdaPoset α) = 2 * Fintype.card α + 2 := by
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

private def rank : ChajdaPoset α → ℕ
  | .bot => 0
  | .atom _ => 1
  | .coatom _ => 2
  | .top => 3

private lemma rank_lt_of_lt {x y : ChajdaPoset α} (h : x < y) : rank x < rank y := by
  rcases lt_iff_le_and_ne.mp h with ⟨hle, hne⟩
  cases x <;> cases y <;> simp_all [rank]

/-- `ChajdaPoset α` satisfies the descending chain condition (`WellFoundedLT`) for arbitrary `α`.
-/
instance instWellFoundedLT : WellFoundedLT (ChajdaPoset α) :=
  Subrelation.wf rank_lt_of_lt (InvImage.wf rank wellFounded_lt)

/-- `ChajdaPoset α` satisfies the ascending chain condition (`WellFoundedGT`) for arbitrary `α`.
-/
instance instWellFoundedGT : WellFoundedGT (ChajdaPoset α) :=
  wellFoundedGT_of_wellFoundedLT

end OrderAndOrthoposet

end ChajdaPoset

/-! ### Strong skew orthomodular characterization and `|α| = 2` counterexample -/

section ChajdaPosetStrongSkew

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Order isomorphism `ChajdaPoset α ≃o ChajdaPoset β` induced by an equivalence `e : α ≃ β`. -/
def chajdaPosetEquivIso {α β : Type*} (e : α ≃ β) :
    ChajdaPoset α ≃o ChajdaPoset β where
  toFun
    | .bot => .bot
    | .top => .top
    | .atom a => .atom (e a)
    | .coatom a => .coatom (e a)
  invFun
    | .bot => .bot
    | .top => .top
    | .atom b => .atom (e.symm b)
    | .coatom b => .coatom (e.symm b)
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  map_rel_iff' {x y} := by
    cases x <;> cases y <;>
      simp [e.injective.eq_iff, ChajdaPoset.bot_eq_bot, ChajdaPoset.top_eq_top]

private lemma chajdaPosetEquivIso_compl {α β : Type*} (e : α ≃ β) (x : ChajdaPoset α) :
    chajdaPosetEquivIso e xᶜ = (chajdaPosetEquivIso e x)ᶜ := by
  cases x <;> rfl

/-- Order isomorphism `ChajdaPoset (Fin 2) ≃o BenzeneO6` identifying the 6-element instance of
`ChajdaPoset` with the benzene ortholattice `BenzeneO6`. -/
def chajdaPosetFin2OrderIso : ChajdaPoset (Fin 2) ≃o BenzeneO6 where
  toFun
    | .bot => .bot
    | .atom 0 => .a
    | .atom 1 => .b
    | .coatom 1 => .bCompl
    | .coatom 0 => .aCompl
    | .top => .top
  invFun
    | .bot => .bot
    | .a => .atom 0
    | .b => .atom 1
    | .bCompl => .coatom 1
    | .aCompl => .coatom 0
    | .top => .top
  left_inv x := by
    cases x with
    | bot | top => rfl
    | atom i | coatom i => fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, BenzeneO6.le_iff_leBool_eq_true]
    cases x with
    | bot | top =>
        cases y with
        | bot | top => decide
        | atom j | coatom j => fin_cases j <;> decide
    | atom i | coatom i =>
        fin_cases i <;> cases y with
        | bot | top => decide
        | atom j | coatom j => fin_cases j <;> decide

/-- `chajdaPosetFin2OrderIso` commutes with orthocomplementation. -/
@[simp]
theorem chajdaPosetFin2OrderIso_compl (x : ChajdaPoset (Fin 2)) :
    chajdaPosetFin2OrderIso xᶜ = (chajdaPosetFin2OrderIso x)ᶜ := by
  cases x with
  | bot | top => decide
  | atom i | coatom i => fin_cases i <;> decide

/-- Any two-element index type `e : α ≃ Fin 2` induces an order isomorphism
`ChajdaPoset α ≃o BenzeneO6`. -/
def chajdaPosetOrderIsoBenzeneO6 {α : Type*} (e : α ≃ Fin 2) :
    ChajdaPoset α ≃o BenzeneO6 :=
  (chajdaPosetEquivIso e).trans chajdaPosetFin2OrderIso

/-- When `α ≃ Fin 2`, `ChajdaPoset α` is not a skew orthomodular poset. -/
theorem not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2 {α : Type*} (e : α ≃ Fin 2) :
    ¬ IsSkewOrthomodularPoset (ChajdaPoset α) := by
  intro hskew
  let a₀ : α := e.symm 0
  let a₁ : α := e.symm 1
  have hne : a₀ ≠ a₁ := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := by simpa [a₀, a₁] using congrArg e h
    nomatch h01
  have hle : (ChajdaPoset.atom a₀ : ChajdaPoset α) ≤ ChajdaPoset.coatom a₁ := hne
  have hU := hskew.upperBounds_eq_of_le hle
  have hL : lowerBounds ({ChajdaPoset.coatom a₁, (ChajdaPoset.atom a₀)ᶜ} : Set (ChajdaPoset α)) =
      {⊥} := by
    ext l
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, ChajdaPoset.compl_atom]
    cases l with
    | bot => simp [ChajdaPoset.bot_eq_bot]
    | top => simp [ChajdaPoset.top_eq_top]
    | coatom b =>
        refine ⟨fun ⟨hb1, hb0⟩ ↦ absurd (hb0.symm.trans hb1) hne, fun h ↦ nomatch h⟩
    | atom b =>
        refine ⟨fun ⟨hb1, hb0⟩ ↦ ?_, fun h ↦ nomatch h⟩
        rcases fin2_eq (e b) with h0 | h1
        · exact absurd (e.injective (h0.trans (e.apply_symm_apply 0).symm)) hb0
        · exact absurd (e.injective (h1.trans (e.apply_symm_apply 1).symm)) hb1
  rw [hL, upperBounds_union_bot] at hU
  have heq := (upperBounds_singleton_eq_upperBounds_iff.mp hU).symm
  nomatch heq

/-- When `α ≃ Fin 2`, `ChajdaPoset α` is not a strong skew orthomodular poset. -/
theorem not_isStrongSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2 {α : Type*} (e : α ≃ Fin 2) :
    ¬ IsStrongSkewOrthomodularPoset (ChajdaPoset α) :=
  fun _ ↦ not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2 e inferInstance

/-- When `α ≃ Fin 2`, `ChajdaPoset α` admits a `Lattice` structure extending its canonical
partial order. -/
theorem exists_lattice_chajdaPoset_of_equiv_fin2 {α : Type*} (e : α ≃ Fin 2) :
    ∃ lat : Lattice (ChajdaPoset α),
      lat.toPartialOrder = (inferInstance : PartialOrder (ChajdaPoset α)) := by
  let iso := chajdaPosetOrderIsoBenzeneO6 e
  refine ⟨{
    sup := fun x y ↦ iso.symm (iso x ⊔ iso y)
    le_sup_left := fun x y ↦ iso.le_iff_le.mp (by simp)
    le_sup_right := fun x y ↦ iso.le_iff_le.mp (by simp)
    sup_le := fun x y z hxz hyz ↦ iso.le_iff_le.mp (by
      rw [iso.apply_symm_apply]
      exact sup_le (iso.monotone hxz) (iso.monotone hyz))
    inf := fun x y ↦ iso.symm (iso x ⊓ iso y)
    inf_le_left := fun x y ↦ iso.le_iff_le.mp (by simp)
    inf_le_right := fun x y ↦ iso.le_iff_le.mp (by simp)
    le_inf := fun x y z hxy hxz ↦ iso.le_iff_le.mp (by
      rw [iso.apply_symm_apply]
      exact le_inf (iso.monotone hxy) (iso.monotone hxz))
  }, rfl⟩

/-- When `α ≃ Fin 2`, `ChajdaPoset α` admits no `OrthomodularPoset` structure extending its
canonical `Orthoposet` structure. -/
theorem not_exists_orthomodularPoset_chajdaPoset_of_equiv_fin2 {α : Type*} (e : α ≃ Fin 2) :
    ¬ ∃ omp : OrthomodularPoset (ChajdaPoset α),
      omp.toOrthoposet = (inferInstance : Orthoposet (ChajdaPoset α)) := by
  rintro ⟨omp, homp⟩
  let iso := chajdaPosetOrderIsoBenzeneO6 e
  have horth : ∀ ⦃x y : ChajdaPoset α⦄,
      Orthoposet.Orthogonal x y → ∃ z : ChajdaPoset α, IsLUB {x, y} z := by
    intro x y _
    refine ⟨iso.symm (iso x ⊔ iso y), ?_, fun u hu ↦ iso.le_iff_le.mp ?_⟩
    · rintro z (rfl | rfl) <;> exact iso.le_iff_le.mp (by simp)
    · rw [iso.apply_symm_apply]
      exact sup_le (iso.monotone (hu (Set.mem_insert x {y})))
        (iso.monotone (hu (Set.mem_insert_of_mem x rfl)))
  exact not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2 e
    ((nonempty_orthomodularPoset_iff_isSkewOrthomodularPoset horth).mp ⟨omp, homp⟩)

private lemma upperBounds_singleton_subset_strongSkew {P : Type*} [Preorder P] [Compl P]
    {B : Set P} {y : P} (hy : y ∈ upperBounds B) :
    upperBounds {y} ⊆ upperBounds (B ∪ lowerBounds ({y} ∪ (Compl.compl '' B))) := by
  intro u hu z hz
  have hyu : y ≤ u := hu (Set.mem_singleton y)
  rcases hz with hzB | hzL
  · exact (hy hzB).trans hyu
  · exact (hzL (Or.inl (Set.mem_singleton y))).trans hyu

private noncomputable def fin2EquivOfTwoDistinct {α : Type*} {a b : α} (hab : a ≠ b)
    (hall : ∀ x : α, x = a ∨ x = b) : α ≃ Fin 2 := by
  classical
  exact {
    toFun := fun x ↦ if x = a then 0 else 1
    invFun := fun i ↦ if i = 0 then a else b
    left_inv := fun x ↦ by rcases hall x with rfl | rfl <;> simp [hab.symm]
    right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
  }

/-- `ChajdaPoset α` is a strong skew orthomodular poset if and only if `α` is not of cardinality `2`
(`¬ Nonempty (α ≃ Fin 2)`). -/
theorem isStrongSkewOrthomodularPoset_chajdaPoset_iff {α : Type*} :
    IsStrongSkewOrthomodularPoset (ChajdaPoset α) ↔ ¬ Nonempty (α ≃ Fin 2) := by
  classical
  refine ⟨fun h ⟨e⟩ ↦ not_isStrongSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2 e h, fun hne ↦ ?_⟩
  rw [isStrongSkewOrthomodularPoset_iff_antichain]
  intro B hB y hy
  refine Set.Subset.antisymm (upperBounds_singleton_subset_strongSkew hy) fun u hu z hz ↦ ?_
  rw [Set.mem_singleton_iff.mp hz]
  by_cases hBempty : B = ∅
  · subst hBempty
    exact hu (Or.inr fun w hw ↦ by
      simp only [Set.image_empty, Set.union_empty, Set.mem_singleton_iff] at hw
      rw [hw])
  have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBempty
  by_cases hbotB : ChajdaPoset.bot ∈ B
  · have hyL : y ∈ lowerBounds ({y} ∪ (Compl.compl '' B)) := by
      rintro w (rfl | ⟨b, hb, rfl⟩)
      · exact le_rfl
      · cases b with
        | bot => exact le_top
        | top | atom _ | coatom _ => exact absurd bot_le (hB hbotB hb (by simp))
    exact hu (Or.inr hyL)
  cases y with
  | bot => exact bot_le
  | top =>
      by_contra hutop
      obtain ⟨z₀, hz₀⟩ := hBne
      have hz₀u : z₀ ≤ u := hu (Or.inl hz₀)
      cases u with
      | top => exact hutop le_rfl
      | bot => cases z₀ <;> simp_all
      | atom d =>
          have hcdL : ChajdaPoset.coatom d ∈
              lowerBounds ({ChajdaPoset.top} ∪ (Compl.compl '' B)) := by
            rintro w (rfl | ⟨b, hb, rfl⟩)
            · exact le_top
            · have hbu : b ≤ ChajdaPoset.atom d := hu (Or.inl hb)
              cases b <;> simp_all
          exact absurd (hu (Or.inr hcdL)) (ChajdaPoset.not_coatom_le_atom d d)
      | coatom d =>
          have hadL : ChajdaPoset.atom d ∈
              lowerBounds ({ChajdaPoset.top} ∪ (Compl.compl '' B)) := by
            rintro w (rfl | ⟨b, hb, rfl⟩)
            · exact le_top
            · have hbu : b ≤ ChajdaPoset.coatom d := hu (Or.inl hb)
              cases b <;> simp_all [Ne.symm]
          exact absurd (hu (Or.inr hadL)) (by simp)
  | atom b =>
      obtain ⟨z₀, hz₀⟩ := hBne
      have hz₀b : z₀ ≤ ChajdaPoset.atom b := hy hz₀
      cases z₀ with
      | bot => exact absurd hz₀ hbotB
      | top => exact absurd hz₀b (ChajdaPoset.not_top_le_atom b)
      | coatom a => exact absurd hz₀b (ChajdaPoset.not_coatom_le_atom a b)
      | atom a =>
          exact (ChajdaPoset.atom_le_atom_iff.mp hz₀b) ▸ hu (Or.inl hz₀)
  | coatom c =>
      by_cases hcc : ChajdaPoset.coatom c ∈ B
      · exact hu (Or.inl hcc)
      obtain ⟨z₀, hz₀⟩ := hBne
      have hz₀c : z₀ ≤ ChajdaPoset.coatom c := hy hz₀
      have hz₀atom : ∃ b₀ : α, z₀ = ChajdaPoset.atom b₀ ∧ b₀ ≠ c := by
        cases z₀ <;> simp_all
      rcases hz₀atom with ⟨b₀, rfl, hb₀c⟩
      have hatom_mem_L : ∀ a : α, a ≠ c → ChajdaPoset.atom a ∉ B →
          ChajdaPoset.atom a ∈ lowerBounds ({ChajdaPoset.coatom c} ∪ (Compl.compl '' B)) := by
        intro a hac haB
        rintro w (rfl | ⟨b, hb, rfl⟩)
        · exact ChajdaPoset.atom_le_coatom_iff.mpr hac
        · have hbc : b ≤ ChajdaPoset.coatom c := hy hb
          cases b with
          | bot => exact absurd hb hbotB
          | top => exact absurd hbc (ChajdaPoset.not_top_le_coatom c)
          | coatom d =>
              rw [ChajdaPoset.coatom_le_coatom_iff.mp hbc] at hb
              exact absurd hb hcc
          | atom d =>
              exact ChajdaPoset.atom_le_coatom_iff.mpr fun had ↦ haB (had ▸ hb)
      have hb₀u : ChajdaPoset.atom b₀ ≤ u := hu (Or.inl hz₀)
      cases u with
      | top => exact le_top
      | bot => exact absurd hb₀u (ChajdaPoset.not_atom_le_bot b₀)
      | coatom d =>
          by_cases hdc : d = c
          · rw [hdc]
          · have hdB : ChajdaPoset.atom d ∉ B := fun hd ↦ absurd (hu (Or.inl hd)) (by simp)
            exact absurd (hu (Or.inr (hatom_mem_L d hdc hdB))) (by simp)
      | atom d =>
          rw [ChajdaPoset.atom_le_atom_iff.mp hb₀u] at hz₀ hb₀c
          have hall : ∀ x : α, x = d ∨ x = c := fun x ↦
            if hxc : x = c then Or.inr hxc
            else if hxB : ChajdaPoset.atom x ∈ B then
              Or.inl (ChajdaPoset.atom_le_atom_iff.mp (hu (Or.inl hxB)))
            else Or.inl (ChajdaPoset.atom_le_atom_iff.mp (hu (Or.inr (hatom_mem_L x hxc hxB))))
          exact absurd ⟨fin2EquivOfTwoDistinct hb₀c hall⟩ hne

end ChajdaPosetStrongSkew

/-! ### Special cases of Example 3.8: `|α| ∈ {0, 1, 3}` Boolean algebras and `|α| ≥ 4` -/

section ChajdaPosetSpecialCases

@[instance_reducible]
private def booleanAlgebraOfOrderIsoCompl {P B : Type*} [Orthoposet P] [BooleanAlgebra B]
    (iso : P ≃o B) (hcompl : ∀ x : P, iso xᶜ = (iso x)ᶜ) : BooleanAlgebra P where
  le_top _ := le_top
  bot_le _ := bot_le
  sup x y := iso.symm (iso x ⊔ iso y)
  le_sup_left x y := (iso.le_iff_le).mp (by rw [iso.apply_symm_apply]; exact le_sup_left)
  le_sup_right x y := (iso.le_iff_le).mp (by rw [iso.apply_symm_apply]; exact le_sup_right)
  sup_le x y z hxz hyz := (iso.le_iff_le).mp (by
    rw [iso.apply_symm_apply]
    exact sup_le (iso.monotone hxz) (iso.monotone hyz))
  inf x y := iso.symm (iso x ⊓ iso y)
  inf_le_left x y := (iso.le_iff_le).mp (by rw [iso.apply_symm_apply]; exact inf_le_left)
  inf_le_right x y := (iso.le_iff_le).mp (by rw [iso.apply_symm_apply]; exact inf_le_right)
  le_inf x y z hxy hxz := (iso.le_iff_le).mp (by
    rw [iso.apply_symm_apply]
    exact le_inf (iso.monotone hxy) (iso.monotone hxz))
  le_sup_inf x y z := by
    change iso.symm (iso (iso.symm (iso x ⊔ iso y)) ⊓ iso (iso.symm (iso x ⊔ iso z))) ≤
      iso.symm (iso x ⊔ iso (iso.symm (iso y ⊓ iso z)))
    rw [← iso.le_iff_le]
    simp only [iso.apply_symm_apply]
    exact _root_.le_sup_inf
  inf_compl_le_bot x := by
    change iso.symm (iso x ⊓ iso xᶜ) ≤ ⊥
    rw [← iso.le_iff_le]
    simp only [iso.apply_symm_apply, hcompl, inf_compl_eq_bot]
    exact bot_le
  top_le_sup_compl x := by
    change ⊤ ≤ iso.symm (iso x ⊔ iso xᶜ)
    rw [← iso.le_iff_le]
    simp only [iso.apply_symm_apply, hcompl, sup_compl_eq_top]
    exact le_top
  sdiff x y := iso.symm (iso x \ iso y)
  sdiff_eq x y := by
    change iso.symm (iso x \ iso y) = iso.symm (iso x ⊓ iso yᶜ)
    rw [_root_.sdiff_eq, hcompl]
  himp x y := iso.symm (iso x ⇨ iso y)
  himp_eq x y := by
    change iso.symm (iso x ⇨ iso y) = iso.symm (iso y ⊔ iso xᶜ)
    rw [_root_.himp_eq, hcompl]

private lemma orderTop_eq {P : Type*} [LE P] (t1 t2 : OrderTop P)
    (htop : @Top.top P t1.toTop = @Top.top P t2.toTop) : t1 = t2 := by
  cases t1; cases t2; congr 1; exact congrArg Top.mk htop

private lemma orderBot_eq {P : Type*} [LE P] (b1 b2 : OrderBot P)
    (hbot : @Bot.bot P b1.toBot = @Bot.bot P b2.toBot) : b1 = b2 := by
  cases b1; cases b2; congr 1; exact congrArg Bot.mk hbot

private lemma boundedOrder_eq {P : Type*} [PartialOrder P]
    (bo1 bo2 : BoundedOrder P)
    (htop : @Top.top P bo1.toOrderTop.toTop = @Top.top P bo2.toOrderTop.toTop)
    (hbot : @Bot.bot P bo1.toOrderBot.toBot = @Bot.bot P bo2.toOrderBot.toBot) :
    bo1 = bo2 := by
  cases bo1; cases bo2
  congr 1
  · exact orderTop_eq _ _ htop
  · exact orderBot_eq _ _ hbot

private lemma ortholattice_toOrthoposet_eq {P : Type*} [op : Orthoposet P]
    (ol : Ortholattice P) (hle : ol.toPartialOrder = op.toPartialOrder)
    (htop : @Top.top P ol.toBoundedOrder.toOrderTop.toTop = @Top.top P op.toTop)
    (hbot : @Bot.bot P ol.toBoundedOrder.toOrderBot.toBot = @Bot.bot P op.toBot)
    (hcompl : ol.toCompl = op.toCompl) :
    @Ortholattice.toOrthoposet P ol = op := by
  cases ol
  cases op
  subst hle hcompl
  dsimp only [Ortholattice.toOrthoposet]
  congr 1
  exact boundedOrder_eq _ _ htop hbot

/-- When `α` is empty, `ChajdaPoset α` is order-isomorphic to the 2-element Boolean algebra
`Bool`. -/
def chajdaPosetEmptyOrderIso (α : Type*) [IsEmpty α] : ChajdaPoset α ≃o Bool where
  toFun
    | .bot => false
    | .top => true
    | .atom a | .coatom a => isEmptyElim a
  invFun b := if b then .top else .bot
  left_inv x := by
    cases x with
    | bot | top => rfl
    | atom a | coatom a => exact isEmptyElim a
  right_inv b := by cases b <;> rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    cases x with
    | atom a | coatom a => exact isEmptyElim a
    | bot =>
        cases y with
        | bot | top => simp only [ChajdaPoset.le_def, ChajdaPoset.le]; decide
        | atom a | coatom a => exact isEmptyElim a
    | top =>
        cases y with
        | bot | top => simp only [ChajdaPoset.le_def, ChajdaPoset.le]; decide
        | atom a | coatom a => exact isEmptyElim a

/-- When `α` is empty, `ChajdaPoset α` carries a `BooleanAlgebra` structure extending its
canonical `Orthoposet` structure. -/
theorem exists_booleanAlgebra_chajdaPoset_of_isEmpty (α : Type*) [IsEmpty α] :
    ∃ ba : BooleanAlgebra (ChajdaPoset α),
      @Ortholattice.toOrthoposet (ChajdaPoset α) ba.toOrtholattice =
        (inferInstance : Orthoposet (ChajdaPoset α)) :=
  let ba := booleanAlgebraOfOrderIsoCompl (chajdaPosetEmptyOrderIso α) (fun x ↦ by
    cases x with
    | bot | top => rfl
    | atom a | coatom a => exact isEmptyElim a)
  ⟨ba, ortholattice_toOrthoposet_eq ba.toOrtholattice rfl rfl rfl rfl⟩

/-- Order isomorphism `ChajdaPoset (Fin 1) ≃o Bool × Bool` identifying the 4-element instance of
`ChajdaPoset` with the 4-element Boolean algebra `Bool × Bool`. -/
def chajdaPosetFin1OrderIso : ChajdaPoset (Fin 1) ≃o Bool × Bool where
  toFun
    | .bot => (false, false)
    | .atom 0 => (true, false)
    | .coatom 0 => (false, true)
    | .top => (true, true)
  invFun
    | (false, false) => .bot
    | (true, false) => .atom 0
    | (false, true) => .coatom 0
    | (true, true) => .top
  left_inv x := by
    cases x with
    | bot | top => rfl
    | atom i | coatom i => fin_cases i; rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    cases x with
    | bot | top =>
        cases y with
        | bot | top => decide
        | atom j | coatom j => fin_cases j; decide
    | atom i | coatom i =>
        fin_cases i
        cases y with
        | bot | top => decide
        | atom j | coatom j => fin_cases j; decide

/-- Order isomorphism `ChajdaPoset (Fin 3) ≃o (Fin 3 → Bool)` identifying the 8-element instance of
`ChajdaPoset` with the powerset Boolean algebra `Fin 3 → Bool`. -/
def chajdaPosetFin3OrderIso : ChajdaPoset (Fin 3) ≃o (Fin 3 → Bool) where
  toFun
    | .bot => fun _ ↦ false
    | .atom i => fun k ↦ decide (k = i)
    | .coatom i => fun k ↦ decide (k ≠ i)
    | .top => fun _ ↦ true
  invFun f :=
    if f 0 = false ∧ f 1 = false ∧ f 2 = false then .bot
    else if f 0 = true ∧ f 1 = true ∧ f 2 = true then .top
    else if f 0 = true ∧ f 1 = false ∧ f 2 = false then .atom 0
    else if f 0 = false ∧ f 1 = true ∧ f 2 = false then .atom 1
    else if f 0 = false ∧ f 1 = false ∧ f 2 = true then .atom 2
    else if f 0 = false ∧ f 1 = true ∧ f 2 = true then .coatom 0
    else if f 0 = true ∧ f 1 = false ∧ f 2 = true then .coatom 1
    else .coatom 2
  left_inv x := by
    cases x with
    | bot | top => decide
    | atom i | coatom i => fin_cases i <;> decide
  right_inv f := by
    ext k
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> fin_cases k <;> simp_all
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    cases x with
    | bot | top =>
        cases y with
        | bot | top => decide
        | atom j | coatom j => fin_cases j <;> decide
    | atom i | coatom i =>
        fin_cases i <;> cases y with
        | bot | top => decide
        | atom j | coatom j => fin_cases j <;> decide

private lemma chajdaPosetFin1OrderIso_compl (x : ChajdaPoset (Fin 1)) :
    chajdaPosetFin1OrderIso xᶜ = (chajdaPosetFin1OrderIso x)ᶜ := by
  cases x with
  | bot | top => rfl
  | atom i | coatom i => fin_cases i; rfl

private lemma chajdaPosetFin3OrderIso_compl (x : ChajdaPoset (Fin 3)) :
    chajdaPosetFin3OrderIso xᶜ = (chajdaPosetFin3OrderIso x)ᶜ := by
  cases x with
  | bot | top => decide
  | atom i | coatom i => fin_cases i <;> decide

/-- When `α ≃ Fin 1`, `ChajdaPoset α` carries a `BooleanAlgebra` structure extending its
canonical `Orthoposet` structure. -/
theorem exists_booleanAlgebra_chajdaPoset_of_equiv_fin1 {α : Type*} (e : α ≃ Fin 1) :
    ∃ ba : BooleanAlgebra (ChajdaPoset α),
      @Ortholattice.toOrthoposet (ChajdaPoset α) ba.toOrtholattice =
        (inferInstance : Orthoposet (ChajdaPoset α)) :=
  let ba := booleanAlgebraOfOrderIsoCompl ((chajdaPosetEquivIso e).trans chajdaPosetFin1OrderIso)
    (fun x ↦ by
      simp only [OrderIso.trans_apply, chajdaPosetEquivIso_compl, chajdaPosetFin1OrderIso_compl])
  ⟨ba, ortholattice_toOrthoposet_eq ba.toOrtholattice rfl rfl rfl rfl⟩

/-- When `α ≃ Fin 3`, `ChajdaPoset α` carries a `BooleanAlgebra` structure extending its
canonical `Orthoposet` structure. -/
theorem exists_booleanAlgebra_chajdaPoset_of_equiv_fin3 {α : Type*} (e : α ≃ Fin 3) :
    ∃ ba : BooleanAlgebra (ChajdaPoset α),
      @Ortholattice.toOrthoposet (ChajdaPoset α) ba.toOrtholattice =
        (inferInstance : Orthoposet (ChajdaPoset α)) :=
  let ba := booleanAlgebraOfOrderIsoCompl ((chajdaPosetEquivIso e).trans chajdaPosetFin3OrderIso)
    (fun x ↦ by
      simp only [OrderIso.trans_apply, chajdaPosetEquivIso_compl, chajdaPosetFin3OrderIso_compl])
  ⟨ba, ortholattice_toOrthoposet_eq ba.toOrtholattice rfl rfl rfl rfl⟩

/-- In `ChajdaPoset α`, distinct elements `a ≠ b` give orthogonal atoms `atom a` and `atom b`. -/
theorem chajdaPoset_orthogonal_atom_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    Orthoposet.Orthogonal (ChajdaPoset.atom a) (ChajdaPoset.atom b) :=
  ChajdaPoset.atom_le_coatom_iff.mpr hab

/-- In `ChajdaPoset α`, if `a ≠ b`, `c ≠ a`, and `c ≠ b`, then `coatom c` is a minimal upper
bound of `{atom a, atom b}`. -/
theorem chajdaPoset_coatom_mem_minimalElements_upperBounds {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ChajdaPoset.coatom c ∈
      Order.minimalElements (upperBounds {ChajdaPoset.atom a, ChajdaPoset.atom b}) := by
  refine ⟨?_, fun q hq hqc ↦ ?_⟩
  · intro z hz
    rcases hz with rfl | rfl
    · exact ChajdaPoset.atom_le_coatom_iff.mpr hac
    · exact ChajdaPoset.atom_le_coatom_iff.mpr hbc
  · have haq : ChajdaPoset.atom a ≤ q := hq (Set.mem_insert _ _)
    have hbq : ChajdaPoset.atom b ≤ q := hq (Set.mem_insert_of_mem _ rfl)
    cases q with
    | bot => exact absurd haq (ChajdaPoset.not_atom_le_bot a)
    | top => exact absurd hqc (ChajdaPoset.not_top_le_coatom c)
    | atom d =>
        exact absurd ((ChajdaPoset.atom_le_atom_iff.mp haq).trans
          (ChajdaPoset.atom_le_atom_iff.mp hbq).symm) hab
    | coatom d => rw [ChajdaPoset.coatom_le_coatom_iff.mp hqc]

private lemma not_exists_lattice_of_two_minimal_upperBounds {P : Type*} [PartialOrder P]
    {x y m₁ m₂ : P} (hne : m₁ ≠ m₂)
    (hm₁ : m₁ ∈ Order.minimalElements (upperBounds ({x, y} : Set P)))
    (hm₂ : m₂ ∈ Order.minimalElements (upperBounds ({x, y} : Set P))) :
    ¬ ∃ lat : Lattice P, lat.toPartialOrder = (inferInstance : PartialOrder P) := by
  rintro ⟨lat, hlat⟩
  have hlub : @IsLUB P lat.toPartialOrder.toPreorder.toLE {x, y} (lat.sup x y) :=
    @isLUB_pair P lat.toSemilatticeSup x y
  rw [hlat] at hlub
  have hmin := Order.minimalElements_upperBounds_eq_singleton_of_isLUB hlub
  exact hne ((Set.mem_singleton_iff.mp (hmin ▸ hm₁)).trans
    (Set.mem_singleton_iff.mp (hmin ▸ hm₂)).symm)

/-- Whenever `α` contains four pairwise distinct elements `a, b, c, d`, `ChajdaPoset α` is a
strong skew orthomodular poset in which `atom a` and `atom b` are orthogonal with distinct
minimal upper bounds `coatom c` and `coatom d`, so `ChajdaPoset α` admits neither an
`OrthomodularPoset` nor a `Lattice` structure extending its canonical order. -/
theorem chajdaPoset_properties_of_four_distinct {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsStrongSkewOrthomodularPoset (ChajdaPoset α) ∧
      Orthoposet.Orthogonal (ChajdaPoset.atom a) (ChajdaPoset.atom b) ∧
      ChajdaPoset.coatom c ∈
        Order.minimalElements (upperBounds {ChajdaPoset.atom a, ChajdaPoset.atom b}) ∧
      ChajdaPoset.coatom d ∈
        Order.minimalElements (upperBounds {ChajdaPoset.atom a, ChajdaPoset.atom b}) ∧
      (¬ ∃ omp : OrthomodularPoset (ChajdaPoset α),
        omp.toOrthoposet = (inferInstance : Orthoposet (ChajdaPoset α))) ∧
      (¬ ∃ lat : Lattice (ChajdaPoset α),
        lat.toPartialOrder = (inferInstance : PartialOrder (ChajdaPoset α))) := by
  have hnot2 : ¬ Nonempty (α ≃ Fin 2) := fun ⟨e⟩ ↦ by
    have : ∀ i j k : Fin 2, i = j ∨ i = k ∨ j = k := by decide
    rcases this (e a) (e b) (e c) with h | h | h
    · exact hab (e.injective h)
    · exact hac (e.injective h)
    · exact hbc (e.injective h)
  have hstrong : IsStrongSkewOrthomodularPoset (ChajdaPoset α) :=
    isStrongSkewOrthomodularPoset_chajdaPoset_iff.mpr hnot2
  have hmin_c := chajdaPoset_coatom_mem_minimalElements_upperBounds hab hac hbc
  have hmin_d := chajdaPoset_coatom_mem_minimalElements_upperBounds hab had hbd
  have hnot_lat := not_exists_lattice_of_two_minimal_upperBounds
    (fun h ↦ hcd (ChajdaPoset.coatom.inj h)) hmin_c hmin_d
  refine ⟨hstrong, chajdaPoset_orthogonal_atom_of_ne hab, hmin_c, hmin_d, ?_, hnot_lat⟩
  rintro ⟨omp, homp⟩
  obtain ⟨z, hz⟩ := @OrthomodularPoset.exists_sup_of_le_compl (ChajdaPoset α) omp
    (ChajdaPoset.atom a) (ChajdaPoset.atom b)
    (by rw [homp]; exact chajdaPoset_orthogonal_atom_of_ne hab)
  have hz' : IsLUB {ChajdaPoset.atom a, ChajdaPoset.atom b} z := by
    change @IsLUB (ChajdaPoset α) omp.toOrthoposet.toPartialOrder.toPreorder.toLE _ _ at hz
    rwa [homp] at hz
  have hmin := Order.minimalElements_upperBounds_eq_singleton_of_isLUB hz'
  exact hcd (ChajdaPoset.coatom.inj ((Set.mem_singleton_iff.mp (hmin ▸ hmin_c)).trans
    (Set.mem_singleton_iff.mp (hmin ▸ hmin_d)).symm))

private lemma empty_or_equiv_fin1_fin2_fin3_or_four_distinct (α : Type*) :
    IsEmpty α ∨ Nonempty (α ≃ Fin 1) ∨ Nonempty (α ≃ Fin 2) ∨ Nonempty (α ≃ Fin 3) ∨
      ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  classical
  by_cases h0 : IsEmpty α
  · exact Or.inl h0
  obtain ⟨a⟩ := not_isEmpty_iff.mp h0
  by_cases h1 : ∀ x : α, x = a
  · exact Or.inr (Or.inl ⟨⟨fun _ ↦ 0, fun _ ↦ a, fun x ↦ (h1 x).symm,
      fun i ↦ by fin_cases i; rfl⟩⟩)
  push Not at h1; obtain ⟨b, hba⟩ := h1; have hab : a ≠ b := hba.symm
  by_cases h2 : ∀ x : α, x = a ∨ x = b
  · exact Or.inr (Or.inr (Or.inl ⟨fin2EquivOfTwoDistinct hab h2⟩))
  push Not at h2; obtain ⟨c, hca, hcb⟩ := h2
  have hac : a ≠ c := hca.symm; have hbc : b ≠ c := hcb.symm
  by_cases h3 : ∀ x : α, x = a ∨ x = b ∨ x = c
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨
      fun x ↦ if x = a then 0 else if x = b then 1 else 2,
      fun i ↦ if i = 0 then a else if i = 1 then b else c,
      fun x ↦ by rcases h3 x with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm],
      fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]⟩⟩)))
  push Not at h3; obtain ⟨d, hda, hdb, hdc⟩ := h3
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, d, hab, hac, hda.symm, hbc, hdb.symm, hdc.symm⟩)))

/-- `ChajdaPoset α` carries a `BooleanAlgebra` structure extending its canonical `Orthoposet`
structure if and only if `|α| ∈ {0, 1, 3}`. -/
theorem exists_booleanAlgebra_chajdaPoset_iff {α : Type*} :
    (∃ ba : BooleanAlgebra (ChajdaPoset α),
      @Ortholattice.toOrthoposet (ChajdaPoset α) ba.toOrtholattice =
        (inferInstance : Orthoposet (ChajdaPoset α))) ↔
      IsEmpty α ∨ Nonempty (α ≃ Fin 1) ∨ Nonempty (α ≃ Fin 3) := by
  refine ⟨fun ⟨ba, hba⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases empty_or_equiv_fin1_fin2_fin3_or_four_distinct α with
      h0 | h1 | h2 | h3 | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exfalso
      rcases h2 with ⟨e2⟩
      let omp : OrthomodularPoset (ChajdaPoset α) :=
        @ComplOrthomodularLattice.toOrthomodularPoset (ChajdaPoset α)
          (@BooleanAlgebra.toComplOrthomodularLattice (ChajdaPoset α) ba)
      exact not_exists_orthomodularPoset_chajdaPoset_of_equiv_fin2 e2 ⟨omp, hba⟩
    · exact Or.inr (Or.inr h3)
    · exfalso
      exact (chajdaPoset_properties_of_four_distinct hab hac had hbc hbd hcd).2.2.2.2.2
        ⟨ba.toDistribLattice.toLattice,
          congrArg (@Orthoposet.toPartialOrder (ChajdaPoset α)) hba⟩
  · rcases h with h0 | h1 | h3
    · exact @exists_booleanAlgebra_chajdaPoset_of_isEmpty α h0
    · rcases h1 with ⟨e1⟩; exact exists_booleanAlgebra_chajdaPoset_of_equiv_fin1 e1
    · rcases h3 with ⟨e3⟩; exact exists_booleanAlgebra_chajdaPoset_of_equiv_fin3 e3

private lemma lowerBounds_upperBounds_union_lowerBounds_subset {P : Type*} [Preorder P]
    (x y z : P) :
    lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) ⊆
      lowerBounds (upperBounds {x, y} ∪ {z}) := by
  rintro w hw u (hu | rfl)
  · refine hw fun t ht ↦ ?_
    rcases ht with ht | ht
    · exact (ht (Set.mem_insert x {z})).trans (hu (Set.mem_insert x {y}))
    · exact (ht (Set.mem_insert y {z})).trans (hu (Set.mem_insert_of_mem x rfl))
  · refine hw fun t ht ↦ ?_
    rcases ht with ht | ht
    · exact ht (Set.mem_insert_of_mem x rfl)
    · exact ht (Set.mem_insert_of_mem y rfl)

private lemma chajdaPoset_distrib_coatom_z {α : Type*} (hnot2 : ¬ Nonempty (α ≃ Fin 2))
    {c : α} {x y w u : ChajdaPoset α} (hwne : w ≠ .bot) (hune : u ≠ .top)
    (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x)
    (hwxy : w ∈ lowerBounds (upperBounds {x, y})) (hwz : w ≤ ChajdaPoset.coatom c)
    (hu : u ∈ upperBounds (lowerBounds {x, ChajdaPoset.coatom c} ∪
      lowerBounds {y, ChajdaPoset.coatom c})) :
    w ≤ u := by
  have hstep : ∀ {a : α}, c ≠ a → (∀ d : α, d ≠ c → ChajdaPoset.atom d ≤ u) → w ≤ u := by
    intro a hca hatom_le_u
    have hau : ChajdaPoset.atom a ≤ u := hatom_le_u a hca.symm
    cases w with
    | bot => exact absurd rfl hwne
    | top => exact absurd hwz (ChajdaPoset.not_top_le_coatom c)
    | atom d => exact hatom_le_u d (ChajdaPoset.atom_le_coatom_iff.mp hwz)
    | coatom d =>
        rw [ChajdaPoset.coatom_le_coatom_iff.mp hwz]
        cases u with
        | top => exact absurd rfl hune
        | bot => exact absurd hau (ChajdaPoset.not_atom_le_bot a)
        | coatom e =>
            by_cases hec : e = c
            · rw [hec]
            · exact absurd (hatom_le_u e hec) (by simp)
        | atom e =>
            have hea : a = e := ChajdaPoset.atom_le_atom_iff.mp hau
            subst hea
            classical
            have hall : ∀ q : α, q = a ∨ q = c := fun q ↦
              if hqc : q = c then Or.inr hqc
              else Or.inl (ChajdaPoset.atom_le_atom_iff.mp (hatom_le_u q hqc))
            exact absurd ⟨fin2EquivOfTwoDistinct hca.symm hall⟩ hnot2
  cases x with
  | bot => exact absurd bot_le hnxy
  | top => exact absurd le_top hnyx
  | atom a =>
      cases y with
      | bot => exact absurd bot_le hnyx
      | top => exact absurd le_top hnxy
      | coatom b =>
          have hab : a = b := by by_contra hne; exact hnxy hne
          subst hab
          by_cases hca : c = a
          · subst hca; exact hu (Or.inr fun v hv ↦ by rcases hv with rfl | rfl <;> exact hwz)
          · refine hstep hca fun d hdc ↦ ?_
            by_cases hda : d = a
            · subst hda
              exact hu (Or.inl fun v hv ↦ by
                rcases hv with rfl | rfl <;> [exact le_rfl; exact Ne.symm hca])
            · exact hu (Or.inr fun v hv ↦ by rcases hv with rfl | rfl <;> [exact hda; exact hdc])
      | atom b =>
          have hab : a ≠ b := fun h ↦ hnxy (h ▸ le_rfl)
          cases w with
          | bot => exact absurd rfl hwne
          | top => exact absurd hwz (ChajdaPoset.not_top_le_coatom c)
          | atom d =>
              by_cases hda : d = a
              · subst hda
                exact hu (Or.inl fun v hv ↦ by
                  rcases hv with rfl | rfl <;> [exact le_rfl; exact hwz])
              · by_cases hdb : d = b
                · subst hdb
                  exact hu (Or.inr fun v hv ↦ by
                    rcases hv with rfl | rfl <;> [exact le_rfl; exact hwz])
                · have hdd : ChajdaPoset.atom d ≤ ChajdaPoset.coatom d :=
                    hwxy (a := ChajdaPoset.coatom d) fun v hv ↦ by
                      rcases hv with rfl | rfl <;> [exact Ne.symm hda; exact Ne.symm hdb]
                  exact absurd hdd (by simp)
          | coatom d =>
              have hdc := ChajdaPoset.coatom_le_coatom_iff.mp hwz
              subst d
              have hall : ∀ q : α, q = a ∨ q = b ∨ q = c := by
                intro q; by_contra hqn; push Not at hqn
                have hcq : ChajdaPoset.coatom c ≤ ChajdaPoset.coatom q :=
                  hwxy (a := ChajdaPoset.coatom q) fun v hv ↦ by
                    rcases hv with rfl | rfl <;> [exact Ne.symm hqn.1; exact Ne.symm hqn.2.1]
                exact hqn.2.2 (ChajdaPoset.coatom_le_coatom_iff.mp hcq).symm
              have hca : c ≠ a := fun hca ↦ absurd ⟨fin2EquivOfTwoDistinct hab fun q ↦
                (hall q).elim Or.inl fun h ↦ h.elim Or.inr fun hqc ↦ Or.inl (hqc.trans hca)⟩ hnot2
              have hcb : c ≠ b := fun hcb ↦ absurd ⟨fin2EquivOfTwoDistinct hab fun q ↦
                (hall q).elim Or.inl fun h ↦ h.elim Or.inr fun hqc ↦ Or.inr (hqc.trans hcb)⟩ hnot2
              have hau : ChajdaPoset.atom a ≤ u :=
                hu (Or.inl fun v hv ↦ by
                  rcases hv with rfl | rfl <;> [exact le_rfl; exact Ne.symm hca])
              have hbu : ChajdaPoset.atom b ≤ u :=
                hu (Or.inr fun v hv ↦ by
                  rcases hv with rfl | rfl <;> [exact le_rfl; exact Ne.symm hcb])
              cases u with
              | top => exact absurd rfl hune
              | bot => exact absurd hau (ChajdaPoset.not_atom_le_bot a)
              | atom e =>
                  exact absurd ((ChajdaPoset.atom_le_atom_iff.mp hau).trans
                    (ChajdaPoset.atom_le_atom_iff.mp hbu).symm) hab
              | coatom e =>
                  rcases hall e with rfl | rfl | rfl
                  · exact absurd (ChajdaPoset.atom_le_coatom_iff.mp hau) (by simp)
                  · exact absurd (ChajdaPoset.atom_le_coatom_iff.mp hbu) (by simp)
                  · exact le_rfl
  | coatom a =>
      cases y with
      | bot => exact absurd bot_le hnyx
      | top => exact absurd le_top hnxy
      | atom b =>
          have hba : b = a := by by_contra hne; exact hnyx hne
          subst hba
          by_cases hcb : c = b
          · subst hcb; exact hu (Or.inl fun v hv ↦ by rcases hv with rfl | rfl <;> exact hwz)
          · refine hstep hcb fun d hdc ↦ ?_
            by_cases hdb : d = b
            · subst hdb
              exact hu (Or.inr fun v hv ↦ by
                rcases hv with rfl | rfl <;> [exact le_rfl; exact Ne.symm hcb])
            · exact hu (Or.inl fun v hv ↦ by rcases hv with rfl | rfl <;> [exact hdb; exact hdc])
      | coatom b =>
          have hab : a ≠ b := fun h ↦ hnxy (h ▸ le_rfl)
          by_cases hca : c = a
          · subst hca; exact hu (Or.inl fun v hv ↦ by rcases hv with rfl | rfl <;> exact hwz)
          · by_cases hcb : c = b
            · subst hcb; exact hu (Or.inr fun v hv ↦ by rcases hv with rfl | rfl <;> exact hwz)
            · refine hstep hca fun d hdc ↦ ?_
              by_cases hda : d = a
              · exact hu (Or.inr fun v hv ↦ by
                  rcases hv with rfl | rfl <;> [exact hda ▸ hab; exact hdc])
              · exact hu (Or.inl fun v hv ↦ by rcases hv with rfl | rfl <;> [exact hda; exact hdc])

private lemma chajdaPoset_distributive_of_not_equiv_fin2 {α : Type*}
    (hnot2 : ¬ Nonempty (α ≃ Fin 2)) :
    ∀ x y z : ChajdaPoset α,
      lowerBounds (upperBounds {x, y} ∪ {z}) ⊆
        lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) := by
  suffices hmain : ∀ x y z w u : ChajdaPoset α,
      w ∈ lowerBounds (upperBounds {x, y}) → w ≤ z →
      u ∈ upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) → w ≤ u from
    fun x y z w hw u hu ↦
      hmain x y z w u (fun v hv ↦ hw (Or.inl hv)) (hw (Or.inr (Set.mem_singleton z))) hu
  intro x y z w u hwxy hwz hu
  by_cases hle : x ≤ y ∨ y ≤ x
  · rcases hle with hxy | hyx
    · exact hu (Or.inr fun v hv ↦ by
        rcases hv with rfl | rfl
        · exact hwxy fun q hq ↦ by rcases hq with rfl | rfl <;> [exact hxy; exact le_rfl]
        · exact hwz)
    · exact hu (Or.inl fun v hv ↦ by
        rcases hv with rfl | rfl
        · exact hwxy fun q hq ↦ by rcases hq with rfl | rfl <;> [exact le_rfl; exact hyx]
        · exact hwz)
  push Not at hle; rcases hle with ⟨hnxy, hnyx⟩
  by_cases hwne : w = .bot
  · rw [hwne]; exact bot_le
  by_cases hune : u = .top
  · rw [hune]; exact le_top
  cases z with
  | bot => cases w <;> simp_all
  | top =>
      exact hwxy fun v hv ↦ by
        rcases hv with rfl | rfl
        · exact hu (Or.inl fun q hq ↦ by
            rcases hq with rfl | rfl <;> simp [ChajdaPoset.top_eq_top])
        · exact hu (Or.inr fun q hq ↦ by
            rcases hq with rfl | rfl <;> simp [ChajdaPoset.top_eq_top])
  | atom c =>
      have hwc : w = .atom c := by cases w <;> simp_all
      rw [hwc] at hwxy ⊢
      by_cases hcx : ChajdaPoset.atom c ≤ x
      · exact hu (Or.inl fun v hv ↦ by rcases hv with rfl | rfl <;> [exact hcx; exact le_rfl])
      · by_cases hcy : ChajdaPoset.atom c ≤ y
        · exact hu (Or.inr fun v hv ↦ by rcases hv with rfl | rfl <;> [exact hcy; exact le_rfl])
        · cases x with
          | bot => exact False.elim (hnxy bot_le)
          | top => exact False.elim (hnyx le_top)
          | atom a =>
              cases y with
              | bot => exact False.elim (hnyx bot_le)
              | top => exact False.elim (hnxy le_top)
              | atom b =>
                  have hcc : ChajdaPoset.atom c ≤ ChajdaPoset.coatom c :=
                    hwxy (a := ChajdaPoset.coatom c) fun v hv ↦ by
                      rcases hv with rfl | rfl <;> [exact Ne.symm hcx; exact Ne.symm hcy]
                  exact absurd hcc (by simp)
              | coatom b =>
                  by_cases hab : a = b
                  · subst hab
                    have hca : c ≠ a := fun h ↦ hcx (h ▸ le_rfl)
                    exact hu (a := ChajdaPoset.atom c) (Or.inr fun v hv ↦ by
                      rcases hv with rfl | rfl <;> [exact hca; exact le_rfl])
                  · exact False.elim (hnxy hab)
          | coatom a =>
              cases y with
              | bot => exact False.elim (hnyx bot_le)
              | top => exact False.elim (hnxy le_top)
              | atom b =>
                  by_cases hab : a = b
                  · subst hab
                    have hca : c ≠ a := fun h ↦ hcy (h ▸ le_rfl)
                    exact hu (a := ChajdaPoset.atom c) (Or.inl fun v hv ↦ by
                      rcases hv with rfl | rfl <;> [exact hca; exact le_rfl])
                  · exact False.elim (hnyx (Ne.symm hab))
              | coatom b =>
                  have hab : a ≠ b := fun h ↦ hnxy (h ▸ le_rfl)
                  by_cases hca : c = a
                  · subst hca
                    exact hu (a := ChajdaPoset.atom c) (Or.inr fun v hv ↦ by
                      rcases hv with rfl | rfl <;> [exact hab; exact le_rfl])
                  · exact hu (a := ChajdaPoset.atom c) (Or.inl fun v hv ↦ by
                      rcases hv with rfl | rfl <;> [exact hca; exact le_rfl])
  | coatom c =>
      exact chajdaPoset_distrib_coatom_z hnot2 hwne hune hnxy hnyx hwxy hwz hu

private lemma upperBounds_eq_of_isBooleanPoset_le {P : Type*} [Orthoposet P] [IsBooleanPoset P]
    {a b : P} (hab : a ≤ b) :
    upperBounds {b} = upperBounds ({a} ∪ lowerBounds {b, aᶜ}) := by
  have hdist := Order.IsDistributivePoset.upperBounds_singleton_union_lowerBounds (P := P) a b aᶜ
  have htop : upperBounds {a, aᶜ} = ({⊤} : Set P) := upperBounds_pair_compl a
  have hab_up : upperBounds {a, b} = upperBounds {b} := by
    ext u
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨_, hbu⟩ ↦ hbu, fun hbu ↦ ⟨hab.trans hbu, hbu⟩⟩
  have hulu : upperBounds (lowerBounds (upperBounds ({b} : Set P))) = upperBounds {b} :=
    Set.Subset.antisymm (fun u hu x hx ↦ hu fun l hl ↦ hl hx) (fun u hu l hl ↦ hl hu)
  rw [hdist, hab_up, htop, Set.union_singleton, Set.insert_eq_of_mem (top_mem_upperBounds {b}),
    hulu]

/-- `ChajdaPoset α` is a Boolean poset (`IsBooleanPoset`) if and only if `|α| ≠ 2`
(`¬ Nonempty (α ≃ Fin 2)`). -/
theorem isBooleanPoset_chajdaPoset_iff {α : Type*} :
    IsBooleanPoset (ChajdaPoset α) ↔ ¬ Nonempty (α ≃ Fin 2) := by
  refine ⟨fun hbool ⟨e⟩ ↦ ?_, fun hnot2 ↦ ?_⟩
  · have hskew : IsSkewOrthomodularPoset (ChajdaPoset α) :=
      ⟨fun {_ _} hab ↦ upperBounds_eq_of_isBooleanPoset_le hab⟩
    exact not_isSkewOrthomodularPoset_chajdaPoset_of_equiv_fin2 e hskew
  · rw [isBooleanPoset_iff]
    intro x y z
    exact Set.Subset.antisymm (chajdaPoset_distributive_of_not_equiv_fin2 hnot2 x y z)
      (lowerBounds_upperBounds_union_lowerBounds_subset x y z)

end ChajdaPosetSpecialCases

/-! ### Figure 2: Ten-element strong skew orthomodular poset `Fig2Poset` -/

section Figure2

/-- The ten-element Figure 2 orthoposet `ChajdaPoset (Fin 4)` with elements `0 = bot`,
`a = atom 0`, `b = atom 1`, `c = atom 2`, `d = atom 3`, `d' = coatom 3`, `c' = coatom 2`,
`b' = coatom 1`, `a' = coatom 0`, and `1 = top`. -/
abbrev Fig2Poset : Type := ChajdaPoset (Fin 4)

/-- `Fig2Poset` has cardinality `10`. -/
theorem fig2Poset_card : Fintype.card Fig2Poset = 10 := by
  rw [ChajdaPoset.card, Fintype.card_fin]

/-- `Fig2Poset` is a strong skew orthomodular poset. -/
theorem fig2Poset_isStrongSkewOrthomodularPoset : IsStrongSkewOrthomodularPoset Fig2Poset :=
  (chajdaPoset_properties_of_four_distinct
    (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
    (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (1 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3)).1

/-- `Fig2Poset` is a Boolean poset (`IsBooleanPoset`). -/
theorem fig2Poset_isBooleanPoset : IsBooleanPoset Fig2Poset :=
  isBooleanPoset_chajdaPoset_iff.mpr fun ⟨e⟩ ↦ by
    have hcard := Fintype.card_congr e
    simp at hcard

/-- `Fig2Poset` admits no `OrthomodularPoset` structure extending its canonical `Orthoposet`. -/
theorem fig2Poset_not_orthomodularPoset :
    ¬ ∃ omp : OrthomodularPoset Fig2Poset,
      omp.toOrthoposet = (inferInstance : Orthoposet Fig2Poset) :=
  (chajdaPoset_properties_of_four_distinct
    (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
    (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (1 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3)).2.2.2.2.1

/-- `Fig2Poset` admits no `Lattice` structure extending its canonical `PartialOrder`. -/
theorem fig2Poset_not_lattice :
    ¬ ∃ lat : Lattice Fig2Poset,
      lat.toPartialOrder = (inferInstance : PartialOrder Fig2Poset) :=
  (chajdaPoset_properties_of_four_distinct
    (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
    (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 2)
    (by decide : (1 : Fin 4) ≠ 3) (by decide : (2 : Fin 4) ≠ 3)).2.2.2.2.2

/-- `Fig2Poset` admits no `BooleanAlgebra` structure extending its canonical `Orthoposet`. -/
theorem fig2Poset_not_booleanAlgebra :
    ¬ ∃ ba : BooleanAlgebra Fig2Poset,
      @Ortholattice.toOrthoposet Fig2Poset ba.toOrtholattice =
        (inferInstance : Orthoposet Fig2Poset) := by
  rintro ⟨ba, hba⟩
  exact fig2Poset_not_lattice
    ⟨ba.toDistribLattice.toLattice, congrArg (@Orthoposet.toPartialOrder Fig2Poset) hba⟩

end Figure2

end Papers.arxiv_2502_01266
