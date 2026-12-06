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
# Twelve-Element Figure 3 Non-Lattice Boolean Poset

This module formalizes under standard Lean axioms Lemma 4.1(i) and the twelve-element non-lattice
Boolean poset of Figure 3 from Ivan Chajda and Helmut Länger, *Derived operators on skew
orthomodular and strong skew orthomodular posets* (`arXiv:2502.01266v1`, lines 338–412):

1. **Lemma 4.1(i) (`IsBooleanPoset.toIsSkewOrthomodularPoset`)**: every Boolean poset is a skew
   orthomodular poset.
2. **The twelve-element Figure 3 poset (`BooleanPoset12`)**: the 12-element non-lattice Boolean
   poset depicted in Figure 3 (`main.tex` lines 358–409), obtained by pasting two 8-element
   Boolean algebras `{0, a, b, e', e, a', b', 1}` and `{0, c, d, e, e', c', d', 1}` along
   `{0, e, e', 1}` (in the LaTeX `picture` environment, the vertical segments
   `\put(1,3){\line(0,1)4}` and `\put(7,3){\line(0,1)4}` pass through the collinear middle vertices
   `e = (1, 5)` and `e' = (7, 5)` respectively).
3. **Non-collinear-endpoint contrast poset (`Fig3Poset`)**: the 12-element orthoposet obtained
   by connecting only the explicit `\put` endpoints `(1, 3) → (1, 7)` and `(7, 3) → (7, 7)`
   without the collinear incidences `a ≤ e ≤ d'` and `d ≤ e' ≤ a'`, preserved for API continuity
   and illustrating why those collinear incidences in Figure 3 are essential for `BooleanPoset12`
   to be skew orthomodular and Boolean.

## Main declarations

- `IsBooleanPoset.toIsSkewOrthomodularPoset`: theorem showing every Boolean poset is skew
  orthomodular.
- `BooleanPoset12`, `booleanPoset12_card`, `booleanPoset12_isBooleanPoset`,
  `booleanPoset12_isSkewOrthomodularPoset`, `booleanPoset12_upperBounds_a_c`,
  `booleanPoset12_minimalElements_upperBounds_a_c`, `booleanPoset12_not_exists_isLUB_a_c`,
  `booleanPoset12_not_lattice`: the 12-element non-lattice Boolean poset of Figure 3.
- `Fig3Poset`, `fig3Poset_card`, `fig3Poset_not_isSkewOrthomodularPoset`,
  `fig3Poset_not_isBooleanPoset`, `fig3Poset_upperBounds_a_c`,
  `fig3Poset_minimalElements_upperBounds_a_c`, `fig3Poset_not_exists_isLUB_a_c`,
  `fig3Poset_not_lattice`: non-collinear-endpoint contrast poset and its properties.

## Source correspondence

- Section 4 (`main.tex` lines 338–412):
  - Lemma 4.1(i) (`main.tex` lines 338–356): `IsBooleanPoset.toIsSkewOrthomodularPoset`.
  - Figure 3 (`main.tex` lines 358–412): `BooleanPoset12`, `booleanPoset12_card`,
    `booleanPoset12_isBooleanPoset`, `booleanPoset12_isSkewOrthomodularPoset`,
    `booleanPoset12_upperBounds_a_c`, `booleanPoset12_minimalElements_upperBounds_a_c`,
    `booleanPoset12_not_exists_isLUB_a_c`, `booleanPoset12_not_lattice`.

## Formalization Notes

None in the sections formalized in this module.
-/

public section

open PaperLib

namespace Papers.arxiv_2502_01266

/-! ### Lemma 4.1(i), Figure 3 (`BooleanPoset12`), and contrast poset `Fig3Poset` -/

section Figure3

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

/-- Every Boolean poset is a skew orthomodular poset. -/
theorem IsBooleanPoset.toIsSkewOrthomodularPoset {P : Type*} [Orthoposet P] [IsBooleanPoset P] :
    IsSkewOrthomodularPoset P :=
  ⟨fun {_ _} hab ↦ upperBounds_eq_of_isBooleanPoset_le hab⟩

/-- Twelve-element contrast orthoposet obtained from the `picture` coordinates of Figure 3
(`main.tex` lines 364–408) by connecting only the explicit `\put` endpoints `(1, 3) → (1, 7)` and
`(7, 3) → (7, 7)` without collinear incidence at `e = (1, 5)` and `e' = (7, 5)`. Unlike the
rendered Figure 3 (`BooleanPoset12`), this poset is not skew orthomodular; preserved for API
continuity. -/
inductive Fig3Poset : Type
  /-- Bottom element `0` (`⊥`). -/ | bot
  /-- Lower element `a`. -/ | a
  /-- Lower element `b`. -/ | b
  /-- Lower element `c`. -/ | c
  /-- Lower element `d`. -/ | d
  /-- Middle-left element `e` above `b` and below `c'`. -/ | e
  /-- Middle-right element `e'` above `c` and below `b'`. -/ | eCompl
  /-- Upper element `d'` above `a` and `c`. -/ | dCompl
  /-- Upper element `c'` above `b`, `d`, and `e`. -/ | cCompl
  /-- Upper element `b'` above `a`, `c`, and `e'`. -/ | bCompl
  /-- Upper element `a'` above `b` and `d`. -/ | aCompl
  /-- Top element `1` (`⊤`). -/ | top
  deriving DecidableEq

namespace Fig3Poset

/-- Explicit twelve-element `Fintype` enumeration of `Fig3Poset`. -/
instance instFintype : Fintype Fig3Poset where
  elems := ⟨([bot, a, b, c, d, e, eCompl, dCompl, cCompl, bCompl, aCompl, top] :
    List Fig3Poset), by decide⟩
  complete x := by cases x <;> decide

/-- `Fig3Poset` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial Fig3Poset := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `Fig3Poset` (`0 < {a, b, c, d}`,
`a < {d', b'}`, `b < {e, a'}`, `c < {d', e'}`, `d < {c', a'}`, `e < c'`, `e' < b'`,
`{d', c', b', a'} < 1`). -/
@[expose] def leBool : Fig3Poset → Fig3Poset → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .dCompl | .a, .bCompl => true
  | .b, .b | .b, .e | .b, .cCompl | .b, .aCompl => true
  | .c, .c | .c, .dCompl | .c, .eCompl | .c, .bCompl => true
  | .d, .d | .d, .cCompl | .d, .aCompl => true
  | .e, .e | .e, .cCompl => true
  | .eCompl, .eCompl | .eCompl, .bCompl => true
  | .dCompl, .dCompl | .cCompl, .cCompl | .bCompl, .bCompl | .aCompl, .aCompl => true
  | _, _ => false

/-- Partial order structure on `Fig3Poset`. -/
instance instPartialOrder : PartialOrder Fig3Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Definitional unfolding of `(· ≤ ·)` on `Fig3Poset`. -/
lemma le_def (x y : Fig3Poset) : (x ≤ y) = (leBool x y = true) := rfl

/-- Characterization of `x ≤ y` in `Fig3Poset` via `Fig3Poset.leBool`. -/
@[simp, grind =]
lemma le_iff_leBool_eq_true {x y : Fig3Poset} : x ≤ y ↔ leBool x y = true := Iff.rfl

/-- Decidability of `(· ≤ ·)` on `Fig3Poset`. -/
instance instDecidableRelLE : DecidableRel (· ≤ · : Fig3Poset → Fig3Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order on `Fig3Poset` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder Fig3Poset :=
  { top := .top, le_top := fun x ↦ by cases x <;> rfl,
    bot := .bot, bot_le := fun x ↦ by cases x <;> rfl }

/-- Orthocomplementation on `Fig3Poset`. -/
instance instCompl : Compl Fig3Poset where
  compl
    | .bot => .top | .top => .bot | .a => .aCompl | .aCompl => .a
    | .b => .bCompl | .bCompl => .b | .c => .cCompl | .cCompl => .c
    | .d => .dCompl | .dCompl => .d | .e => .eCompl | .eCompl => .e

@[simp, grind =] theorem compl_bot : (bot : Fig3Poset)ᶜ = top := rfl
@[simp, grind =] theorem compl_a : (a : Fig3Poset)ᶜ = aCompl := rfl
@[simp, grind =] theorem compl_b : (b : Fig3Poset)ᶜ = bCompl := rfl
@[simp, grind =] theorem compl_c : (c : Fig3Poset)ᶜ = cCompl := rfl
@[simp, grind =] theorem compl_d : (d : Fig3Poset)ᶜ = dCompl := rfl
@[simp, grind =] theorem compl_e : (e : Fig3Poset)ᶜ = eCompl := rfl
@[simp, grind =] theorem compl_eCompl : (eCompl : Fig3Poset)ᶜ = e := rfl
@[simp, grind =] theorem compl_dCompl : (dCompl : Fig3Poset)ᶜ = d := rfl
@[simp, grind =] theorem compl_cCompl : (cCompl : Fig3Poset)ᶜ = c := rfl
@[simp, grind =] theorem compl_bCompl : (bCompl : Fig3Poset)ᶜ = b := rfl
@[simp, grind =] theorem compl_aCompl : (aCompl : Fig3Poset)ᶜ = a := rfl
@[simp, grind =] theorem compl_top : (top : Fig3Poset)ᶜ = bot := rfl

/-- `Fig3Poset` forms an orthoposet. -/
instance instOrthoposet : Orthoposet Fig3Poset where
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  isLUB_compl x := by
    refine ⟨top_mem_upperBounds _, fun u hu ↦ ?_⟩
    have hx : x ≤ u := hu (Set.mem_insert x {xᶜ})
    have hxc : xᶜ ≤ u := hu (Set.mem_insert_of_mem x rfl)
    clear hu; revert x u; decide
  isGLB_compl x := by
    refine ⟨bot_mem_lowerBounds _, fun l hl ↦ ?_⟩
    have hx : l ≤ x := hl (Set.mem_insert x {xᶜ})
    have hxc : l ≤ xᶜ := hl (Set.mem_insert_of_mem x rfl)
    clear hl; revert x l; decide

end Fig3Poset

/-- `Fig3Poset` has cardinality `12`. -/
theorem fig3Poset_card : Fintype.card Fig3Poset = 12 := rfl

/-- In the non-collinear-endpoint contrast poset `Fig3Poset`, `a < d'` and `{d', a'}` has
greatest lower bound `⊥`, so `Fig3Poset` is not a skew orthomodular poset (in contrast to the
rendered Figure 3 poset `BooleanPoset12`, where the vertical segment passes through `e`). -/
theorem fig3Poset_not_isSkewOrthomodularPoset : ¬ IsSkewOrthomodularPoset Fig3Poset := by
  intro _
  apply IsSkewOrthomodularPoset.not_exists_lt_and_isGLB_compl_bot (P := Fig3Poset)
  refine ⟨.a, .dCompl, lt_of_le_of_ne (by decide) (by decide),
    ⟨bot_mem_lowerBounds _, fun l hl ↦ ?_⟩⟩
  have h1 : l ≤ Fig3Poset.dCompl := hl (Set.mem_insert _ _)
  have h2 : l ≤ (Fig3Poset.a : Fig3Poset)ᶜ := hl (Set.mem_insert_of_mem _ rfl)
  clear hl; revert l; decide

/-- Because every Boolean poset is a skew orthomodular poset, the non-collinear-endpoint contrast
poset `Fig3Poset` is not a Boolean poset. -/
theorem fig3Poset_not_isBooleanPoset : ¬ IsBooleanPoset Fig3Poset :=
  fun _ ↦ fig3Poset_not_isSkewOrthomodularPoset IsBooleanPoset.toIsSkewOrthomodularPoset

/-- In `Fig3Poset`, the upper bounds of `{a, c}` are `{d', b', 1}`. -/
theorem fig3Poset_upperBounds_a_c :
    upperBounds ({Fig3Poset.a, Fig3Poset.c} : Set Fig3Poset) =
      {Fig3Poset.dCompl, Fig3Poset.bCompl, Fig3Poset.top} := by
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases u <;> decide

/-- In `Fig3Poset`, `{a, c}` has two distinct minimal upper bounds `d'` and `b'`. -/
theorem fig3Poset_minimalElements_upperBounds_a_c :
    Order.minimalElements (upperBounds ({Fig3Poset.a, Fig3Poset.c} : Set Fig3Poset)) =
      {Fig3Poset.dCompl, Fig3Poset.bCompl} := by
  rw [fig3Poset_upperBounds_a_c]
  ext u
  simp only [Order.mem_minimalElements_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases u <;> decide

/-- In `Fig3Poset`, the elements `a` and `c` admit no least upper bound. -/
theorem fig3Poset_not_exists_isLUB_a_c :
    ¬ ∃ z : Fig3Poset, IsLUB {Fig3Poset.a, Fig3Poset.c} z := by
  rintro ⟨z, hz⟩
  have hmin := Order.minimalElements_upperBounds_eq_singleton_of_isLUB hz
  rw [fig3Poset_minimalElements_upperBounds_a_c] at hmin
  have heq : Fig3Poset.dCompl = Fig3Poset.bCompl :=
    (Set.mem_singleton_iff.mp (hmin ▸ Set.mem_insert _ _)).trans
      (Set.mem_singleton_iff.mp (hmin ▸ Set.mem_insert_of_mem _ rfl)).symm
  nomatch heq

/-- `Fig3Poset` admits no `Lattice` structure extending its canonical `PartialOrder`. -/
theorem fig3Poset_not_lattice :
    ¬ ∃ lat : Lattice Fig3Poset,
      lat.toPartialOrder = (inferInstance : PartialOrder Fig3Poset) :=
  not_exists_lattice_of_two_minimal_upperBounds (by decide : Fig3Poset.dCompl ≠ Fig3Poset.bCompl)
    (fig3Poset_minimalElements_upperBounds_a_c ▸ Set.mem_insert _ _)
    (fig3Poset_minimalElements_upperBounds_a_c ▸ Set.mem_insert_of_mem _ rfl)

/-- The twelve-element non-lattice Boolean poset of Figure 3 (`main.tex` lines 358–409), obtained
by pasting two eight-element Boolean algebras `{0, a, b, e', e, a', b', 1}` and
`{0, c, d, e, e', c', d', 1}` along `{0, e, e', 1}`. -/
inductive BooleanPoset12 : Type
  /-- Bottom element `0` (`⊥`). -/ | bot
  /-- Atom `a` of the first Boolean block. -/ | a
  /-- Atom `b` of the first Boolean block. -/ | b
  /-- Atom `c` of the second Boolean block. -/ | c
  /-- Atom `d` of the second Boolean block. -/ | d
  /-- Shared middle element `e = a ∨ b` (an atom of the second block). -/ | e
  /-- Shared middle element `e' = c ∨ d` (an atom of the first block). -/ | eCompl
  /-- Coatom `d' = c ∨ e` of the second block. -/ | dCompl
  /-- Coatom `c' = d ∨ e` of the second block. -/ | cCompl
  /-- Coatom `b' = a ∨ e'` of the first block. -/ | bCompl
  /-- Coatom `a' = b ∨ e'` of the first block. -/ | aCompl
  /-- Top element `1` (`⊤`). -/ | top
  deriving DecidableEq

namespace BooleanPoset12

/-- Explicit twelve-element `Fintype` enumeration of `BooleanPoset12`. -/
instance instFintype : Fintype BooleanPoset12 where
  elems := ⟨([bot, a, b, c, d, e, eCompl, dCompl, cCompl, bCompl, aCompl, top] :
    List BooleanPoset12), by decide⟩
  complete x := by cases x <;> decide

/-- `BooleanPoset12` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial BooleanPoset12 := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `BooleanPoset12`. -/
@[expose] def leBool : BooleanPoset12 → BooleanPoset12 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .e | .a, .bCompl | .a, .dCompl | .a, .cCompl => true
  | .b, .b | .b, .e | .b, .aCompl | .b, .dCompl | .b, .cCompl => true
  | .c, .c | .c, .eCompl | .c, .dCompl | .c, .bCompl | .c, .aCompl => true
  | .d, .d | .d, .eCompl | .d, .cCompl | .d, .bCompl | .d, .aCompl => true
  | .e, .e | .e, .dCompl | .e, .cCompl => true
  | .eCompl, .eCompl | .eCompl, .bCompl | .eCompl, .aCompl => true
  | .dCompl, .dCompl | .cCompl, .cCompl | .bCompl, .bCompl | .aCompl, .aCompl => true
  | _, _ => false

/-- Partial order structure on `BooleanPoset12`. -/
instance instPartialOrder : PartialOrder BooleanPoset12 where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Definitional unfolding of `(· ≤ ·)` on `BooleanPoset12`. -/
lemma le_def (x y : BooleanPoset12) : (x ≤ y) = (leBool x y = true) := rfl

/-- Characterization of `x ≤ y` in `BooleanPoset12` via `BooleanPoset12.leBool`. -/
@[simp, grind =]
lemma le_iff_leBool_eq_true {x y : BooleanPoset12} : x ≤ y ↔ leBool x y = true := Iff.rfl

/-- Decidability of `(· ≤ ·)` on `BooleanPoset12`. -/
instance instDecidableRelLE :
    DecidableRel (· ≤ · : BooleanPoset12 → BooleanPoset12 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order on `BooleanPoset12` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder BooleanPoset12 :=
  { top := .top, le_top := fun x ↦ by cases x <;> rfl,
    bot := .bot, bot_le := fun x ↦ by cases x <;> rfl }

/-- Orthocomplementation on `BooleanPoset12`. -/
instance instCompl : Compl BooleanPoset12 where
  compl
    | .bot => .top | .top => .bot | .a => .aCompl | .aCompl => .a
    | .b => .bCompl | .bCompl => .b | .c => .cCompl | .cCompl => .c
    | .d => .dCompl | .dCompl => .d | .e => .eCompl | .eCompl => .e

@[simp, grind =] theorem compl_bot : (bot : BooleanPoset12)ᶜ = top := rfl
@[simp, grind =] theorem compl_a : (a : BooleanPoset12)ᶜ = aCompl := rfl
@[simp, grind =] theorem compl_b : (b : BooleanPoset12)ᶜ = bCompl := rfl
@[simp, grind =] theorem compl_c : (c : BooleanPoset12)ᶜ = cCompl := rfl
@[simp, grind =] theorem compl_d : (d : BooleanPoset12)ᶜ = dCompl := rfl
@[simp, grind =] theorem compl_e : (e : BooleanPoset12)ᶜ = eCompl := rfl
@[simp, grind =] theorem compl_eCompl : (eCompl : BooleanPoset12)ᶜ = e := rfl
@[simp, grind =] theorem compl_dCompl : (dCompl : BooleanPoset12)ᶜ = d := rfl
@[simp, grind =] theorem compl_cCompl : (cCompl : BooleanPoset12)ᶜ = c := rfl
@[simp, grind =] theorem compl_bCompl : (bCompl : BooleanPoset12)ᶜ = b := rfl
@[simp, grind =] theorem compl_aCompl : (aCompl : BooleanPoset12)ᶜ = a := rfl
@[simp, grind =] theorem compl_top : (top : BooleanPoset12)ᶜ = bot := rfl

/-- `BooleanPoset12` forms an orthoposet. -/
instance instOrthoposet : Orthoposet BooleanPoset12 where
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  isLUB_compl x := by
    refine ⟨top_mem_upperBounds _, fun u hu ↦ ?_⟩
    have hx : x ≤ u := hu (Set.mem_insert x {xᶜ})
    have hxc : xᶜ ≤ u := hu (Set.mem_insert_of_mem x rfl)
    clear hu; revert x u; decide
  isGLB_compl x := by
    refine ⟨bot_mem_lowerBounds _, fun l hl ↦ ?_⟩
    have hx : l ≤ x := hl (Set.mem_insert x {xᶜ})
    have hxc : l ≤ xᶜ := hl (Set.mem_insert_of_mem x rfl)
    clear hl; revert x l; decide

private def allElems : List BooleanPoset12 :=
  [.bot, .a, .b, .c, .d, .e, .eCompl, .dCompl, .cCompl, .bCompl, .aCompl, .top]

private lemma mem_allElems (x : BooleanPoset12) : x ∈ allElems := by cases x <;> decide

private def upperList (s : List BooleanPoset12) : List BooleanPoset12 :=
  allElems.filter fun u ↦ s.all fun x ↦ leBool x u

private def lowerList (s : List BooleanPoset12) : List BooleanPoset12 :=
  allElems.filter fun l ↦ s.all fun x ↦ leBool l x

private lemma mem_upperList_iff {s : List BooleanPoset12} {u : BooleanPoset12} :
    u ∈ upperList s ↔ ∀ x ∈ s, x ≤ u := by simp [upperList, mem_allElems]

private lemma mem_lowerList_iff {s : List BooleanPoset12} {l : BooleanPoset12} :
    l ∈ lowerList s ↔ ∀ x ∈ s, l ≤ x := by simp [lowerList, mem_allElems]

private lemma distribList_eq (x y z : BooleanPoset12) :
    lowerList (z :: upperList [x, y]) =
      lowerList (upperList (lowerList [x, z] ++ lowerList [y, z])) := by
  cases x <;> revert y z <;> decide

end BooleanPoset12

/-- `BooleanPoset12` has cardinality `12`. -/
theorem booleanPoset12_card : Fintype.card BooleanPoset12 = 12 := rfl

/-- `BooleanPoset12` is a Boolean poset (`IsBooleanPoset`). -/
theorem booleanPoset12_isBooleanPoset : IsBooleanPoset BooleanPoset12 := by
  rw [isBooleanPoset_iff]
  intro x y z
  ext w
  have h := congrArg (w ∈ ·) (BooleanPoset12.distribList_eq x y z)
  simp only [BooleanPoset12.mem_lowerList_iff, BooleanPoset12.mem_upperList_iff,
    List.mem_cons, List.mem_append, List.not_mem_nil, false_implies, implies_true,
    forall_eq_or_imp, true_and, and_comm] at h
  simpa only [mem_lowerBounds, Set.mem_union, mem_upperBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_imp, forall_and, forall_eq_or_imp, forall_eq, and_comm] using
    iff_of_eq h

/-- `BooleanPoset12` is a skew orthomodular poset. -/
theorem booleanPoset12_isSkewOrthomodularPoset : IsSkewOrthomodularPoset BooleanPoset12 :=
  have : IsBooleanPoset BooleanPoset12 := booleanPoset12_isBooleanPoset
  IsBooleanPoset.toIsSkewOrthomodularPoset

/-- In `BooleanPoset12`, the upper bounds of `{a, c}` are `{d', b', 1}`. -/
theorem booleanPoset12_upperBounds_a_c :
    upperBounds ({BooleanPoset12.a, BooleanPoset12.c} : Set BooleanPoset12) =
      {BooleanPoset12.dCompl, BooleanPoset12.bCompl, BooleanPoset12.top} := by
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases u <;> decide

/-- In `BooleanPoset12`, `{a, c}` has two distinct minimal upper bounds `d'` and `b'`. -/
theorem booleanPoset12_minimalElements_upperBounds_a_c :
    Order.minimalElements
        (upperBounds ({BooleanPoset12.a, BooleanPoset12.c} : Set BooleanPoset12)) =
      {BooleanPoset12.dCompl, BooleanPoset12.bCompl} := by
  rw [booleanPoset12_upperBounds_a_c]
  ext u
  simp only [Order.mem_minimalElements_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases u <;> decide

/-- In `BooleanPoset12`, the elements `a` and `c` admit no least upper bound. -/
theorem booleanPoset12_not_exists_isLUB_a_c :
    ¬ ∃ z : BooleanPoset12, IsLUB {BooleanPoset12.a, BooleanPoset12.c} z := by
  rintro ⟨z, hz⟩
  have hmin := Order.minimalElements_upperBounds_eq_singleton_of_isLUB hz
  rw [booleanPoset12_minimalElements_upperBounds_a_c] at hmin
  have heq : BooleanPoset12.dCompl = BooleanPoset12.bCompl :=
    (Set.mem_singleton_iff.mp (hmin ▸ Set.mem_insert _ _)).trans
      (Set.mem_singleton_iff.mp (hmin ▸ Set.mem_insert_of_mem _ rfl)).symm
  nomatch heq

/-- `BooleanPoset12` admits no `Lattice` structure extending its canonical `PartialOrder`
(witnessed by `a` and `c` having distinct minimal upper bounds `d'` and `b'`). -/
theorem booleanPoset12_not_lattice :
    ¬ ∃ lat : Lattice BooleanPoset12,
      lat.toPartialOrder = (inferInstance : PartialOrder BooleanPoset12) :=
  not_exists_lattice_of_two_minimal_upperBounds
    (by decide : BooleanPoset12.dCompl ≠ BooleanPoset12.bCompl)
    (booleanPoset12_minimalElements_upperBounds_a_c ▸ Set.mem_insert _ _)
    (booleanPoset12_minimalElements_upperBounds_a_c ▸ Set.mem_insert_of_mem _ rfl)

end Figure3

end Papers.arxiv_2502_01266
