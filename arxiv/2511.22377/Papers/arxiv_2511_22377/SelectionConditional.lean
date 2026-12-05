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

public import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Selection Functions and Algebraic Conditionals on Finite Boolean Algebras

This module formalizes the algebraic theory of selection functions and selection function-based
conditional operators over finite Boolean algebras under standard Lean axioms, establishing the
correspondence between constraints on a selection function and equational or order-theoretic laws of
its induced conditional connective, together with preorder-induced preferential selection models and
concrete finite-world witnesses.

## Main declarations

- `Papers.arxiv_2511_22377.Atom`, `Papers.arxiv_2511_22377.setSingletonAtomEquiv`,
  `Papers.arxiv_2511_22377.bihimp`: subtype of atoms of a Boolean algebra, canonical bijection
  between worlds `X` and atoms of `Set X`, and Boolean bi-implication `(xᶜ ⊔ y) ⊓ (yᶜ ⊔ x)`.
- `Papers.arxiv_2511_22377.card_atomsBelow_eq_zero_iff`,
  `Papers.arxiv_2511_22377.card_atomsBelow_eq_one_iff_isAtom`,
  `Papers.arxiv_2511_22377.card_atomsBelow_le_one_iff_eq_bot_or_isAtom`: atom-count
  characterizations of `⊥` and atomic elements in a finite Boolean algebra.
- `Papers.arxiv_2511_22377.SelectionFunction`, `Papers.arxiv_2511_22377.selCond`,
  `Papers.arxiv_2511_22377.atom_le_selCond_iff`,
  `Papers.arxiv_2511_22377.mem_atomsBelow_selCond_iff`,
  `Papers.arxiv_2511_22377.selCond_eq_selCond_iff`: selection functions `A → Atom A → A`, the
  induced conditional operator `a ⊳_f b`, its fundamental atom-truth equivalence, and extensional
  recovery of `f` from `selCond f`.
- `Papers.arxiv_2511_22377.IsEmptySelection`, `Papers.arxiv_2511_22377.IsNormalSelection`,
  `Papers.arxiv_2511_22377.IsIdentitySelection`,
  `Papers.arxiv_2511_22377.IsCentering1Selection`,
  `Papers.arxiv_2511_22377.IsCentering2Selection`,
  `Papers.arxiv_2511_22377.IsCenteredSelection`, `Papers.arxiv_2511_22377.IsUniqueSelection`,
  `Papers.arxiv_2511_22377.IsWellOrderedSelection`,
  `Papers.arxiv_2511_22377.IsNestedSelection`: the nine semantic constraints on selection
  functions.
- `Papers.arxiv_2511_22377.IsVariablyStrictSelection`,
  `Papers.arxiv_2511_22377.IsCounterfactualSelection`,
  `Papers.arxiv_2511_22377.IsStalnakerSelection`: selection function classes corresponding to the
  conditional logics $\mathrm{C0}$, $\mathrm{C1}$, and $\mathrm{C2}$.
- `Papers.arxiv_2511_22377.selCond_bot_eq_top_iff`,
  `Papers.arxiv_2511_22377.selCond_le_compl_selCond_compl_iff`,
  `Papers.arxiv_2511_22377.selCond_self_eq_top_iff`,
  `Papers.arxiv_2511_22377.selCond_le_compl_sup_iff`,
  `Papers.arxiv_2511_22377.inf_le_selCond_iff`,
  `Papers.arxiv_2511_22377.inf_le_selCond_and_le_compl_sup_iff`,
  `Papers.arxiv_2511_22377.selCond_compl_sup_selCond_eq_top_iff`,
  `Papers.arxiv_2511_22377.selCond_inf_le_bihimp_iff`,
  `Papers.arxiv_2511_22377.selCond_nesting_bihimp_eq_top_iff`,
  `Papers.arxiv_2511_22377.fact1_selection_conditional_iff`: algebraic characterizations of all
  nine selection function constraints in terms of `selCond`.
- `Papers.arxiv_2511_22377.not_forall_selCond_prop_disjunction_of_exists_ne_atom`,
  `Papers.arxiv_2511_22377.nesting_prop_disjunction_counterexample`: counterexample showing that
  reading the nesting law on `selCond` as a global metalevel `Prop` disjunction rather than a
  Boolean-algebraic join with `bihimp` fails for every normal centered identity selection function
  on any finite Boolean algebra with at least two atoms (in particular on `Set Bool` for a
  Stalnaker selection function).
- `Papers.arxiv_2511_22377.preorderSelection`,
  `Papers.arxiv_2511_22377.stalnakerWitnessFin3`,
  `Papers.arxiv_2511_22377.counterfactualNotUniqueWitnessFin3`: preferential selection functions
  induced by world-indexed preorders on `Set X`, together with concrete non-degenerate Stalnaker
  and non-unique Lewis counterfactual witnesses on `Set (Fin 3)`.

## Source correspondence

Corresponds to Section 2 ("Selection Functions and Conditionals", lines 160–230) and the
preferential-conditional discussion in Section 3 (line 311) of `arXiv:2511.22377v1`
(`tark25.tex`):

- Equation `\eqref{eqCond}` (lines 163–174): `SelectionFunction`, `selCond`, `atom_le_selCond_iff`,
  `mem_atomsBelow_selCond_iff`.
- Selection function constraints (lines 181–202): `IsEmptySelection`, `IsNormalSelection`,
  `IsIdentitySelection`, `IsCentering1Selection`, `IsCentering2Selection`, `IsCenteredSelection`,
  `IsUniqueSelection`, `IsWellOrderedSelection`, `IsNestedSelection`.
- Fact 1 (`\label{fc:propoff}`, lines 206–221): `selCond_bot_eq_top_iff`,
  `selCond_le_compl_selCond_compl_iff`, `selCond_self_eq_top_iff`, `selCond_le_compl_sup_iff`,
  `inf_le_selCond_iff`, `inf_le_selCond_and_le_compl_sup_iff`,
  `selCond_compl_sup_selCond_eq_top_iff`, `selCond_inf_le_bihimp_iff`,
  `selCond_nesting_bihimp_eq_top_iff`, `fact1_selection_conditional_iff`.
- Variably strict, counterfactual, and Stalnaker conditionals (lines 224–225, 311):
  `IsVariablyStrictSelection`, `IsCounterfactualSelection`, `IsStalnakerSelection`,
  `preorderSelection`, `stalnakerWitnessFin3`, `counterfactualNotUniqueWitnessFin3`.

## Formalization Notes

In the ninth equivalence of Fact 1 (`\label{fc:propoff}`, line 217 of `tark25.tex`), the left-hand
side is written `((a ∨ b) ⊳_f a) ∨ ((a ∨ b) ⊳_f b) ∨ (((a ∨ b) ⊳_f c) = ((a ⊳_f c) ∧ (b ⊳_f c)))`,
mixing Boolean joins `∨` on the first two disjuncts with `=` in the third disjunct and omitting
`= ⊤`. Interpreting the third disjunct via Boolean bi-implication `bihimp` (`↔`) and equating the
threefold Boolean join to `⊤` (matching Lewis's $\mathrm{C0}$ axiom) yields the exact equivalence
`selCond_nesting_bihimp_eq_top_iff`. By contrast, reading the display as a metalevel `Prop`
disjunction `(a ⊔ b) ⊳_f a = ⊤ ∨ (a ⊔ b) ⊳_f b = ⊤ ∨ (a ⊔ b) ⊳_f c = (a ⊳_f c) ⊓ (b ⊳_f c)` is
strictly stronger than nesting whenever `A` has at least two atoms, as shown on `Set Bool` by
`nesting_prop_disjunction_counterexample` (and in general by
`not_forall_selCond_prop_disjunction_of_exists_ne_atom`).
-/

public section

namespace Papers.arxiv_2511_22377

/-! ### Boolean atoms, bi-implication, finite atom counts, and power-set atoms -/

section AtomsAndBihimp

/-- The subtype `{α : A // IsAtom α}` of atoms (possible worlds) of a Boolean algebra `A`. -/
abbrev Atom (A : Type*) [BooleanAlgebra A] : Type _ := {α : A // IsAtom α}

variable {A : Type*} [BooleanAlgebra A]

/-- Every atom of a Boolean algebra is distinct from `⊥`. -/
@[simp]
theorem Atom.ne_bot (α : Atom A) : α.1 ≠ ⊥ := α.2.ne_bot

/-- No atom of a Boolean algebra lies below `⊥`. -/
theorem atom_not_le_bot (α : Atom A) : ¬ α.1 ≤ ⊥ := fun h ↦ α.2.ne_bot (le_bot_iff.mp h)

/-- An atom of a Boolean algebra lies below `xᶜ` iff it does not lie below `x`. -/
@[simp, grind =]
theorem atom_le_compl_iff (α : Atom A) (x : A) : α.1 ≤ xᶜ ↔ ¬ α.1 ≤ x := by
  refine ⟨fun hcx hx ↦ α.2.ne_bot (le_bot_iff.mp ((le_inf hx hcx).trans inf_compl_eq_bot.le)),
    fun hnx ↦ ((BooleanAlgebra.isAtom_iff_le_or_le_compl.mp α.2).2 x).resolve_left hnx⟩

/-- An atom of a Boolean algebra lies below `x ⊔ y` iff it lies below `x` or `y`. -/
theorem atom_le_sup_iff (α : Atom A) (x y : A) : α.1 ≤ x ⊔ y ↔ α.1 ≤ x ∨ α.1 ≤ y :=
  BooleanAlgebra.isAtom_le_sup_iff α.2

/-- An atom of a Boolean algebra lies below `x ⇨ y` iff `α.1 ≤ x` implies `α.1 ≤ y`. -/
theorem atom_le_himp_iff (α : Atom A) (x y : A) : α.1 ≤ x ⇨ y ↔ (α.1 ≤ x → α.1 ≤ y) := by
  rw [himp_eq, sup_comm, atom_le_sup_iff, atom_le_compl_iff, imp_iff_not_or]

/-- Boolean material bi-implication `x ↔ y := (xᶜ ⊔ y) ⊓ (yᶜ ⊔ x)` in a Boolean algebra. -/
def bihimp (x y : A) : A := (xᶜ ⊔ y) ⊓ (yᶜ ⊔ x)

lemma bihimp_def (x y : A) : bihimp x y = (xᶜ ⊔ y) ⊓ (yᶜ ⊔ x) := by rfl

/-- `bihimp x y` coincides with the meet `(x ⇨ y) ⊓ (y ⇨ x)` of Boolean implications. -/
theorem bihimp_eq_himp_inf_himp (x y : A) : bihimp x y = (x ⇨ y) ⊓ (y ⇨ x) := by
  simp [bihimp_def, himp_eq, sup_comm]

@[simp, grind =] theorem bihimp_self (x : A) : bihimp x x = ⊤ := by simp [bihimp_def]

theorem bihimp_comm (x y : A) : bihimp x y = bihimp y x := inf_comm _ _

/-- `bihimp x y` equals `⊤` if and only if `x = y`. -/
@[simp, grind =]
theorem bihimp_eq_top_iff {x y : A} : bihimp x y = ⊤ ↔ x = y := by
  rw [bihimp_eq_himp_inf_himp, inf_eq_top_iff, himp_eq_top_iff, himp_eq_top_iff]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ le_antisymm hxy hyx, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- An atom `α` lies below `bihimp x y` if and only if `α.1 ≤ x ↔ α.1 ≤ y`. -/
@[simp, grind =]
theorem atom_le_bihimp_iff (α : Atom A) (x y : A) :
    α.1 ≤ bihimp x y ↔ (α.1 ≤ x ↔ α.1 ≤ y) := by
  rw [bihimp_eq_himp_inf_himp, le_inf_iff, atom_le_himp_iff, atom_le_himp_iff, ← iff_def]

end AtomsAndBihimp

section FiniteBooleanAtoms

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- In a finite Boolean algebra, `x ≤ y` iff every atom below `x` lies below `y`. -/
theorem le_iff_forall_atom_le {x y : A} :
    x ≤ y ↔ ∀ α : Atom A, α.1 ≤ x → α.1 ≤ y := by
  rw [← BooleanAlgebra.atomsBelow_le_atomsBelow_iff, Finset.subset_iff]; simp

/-- In a finite Boolean algebra, two elements are equal iff they dominate the same atoms. -/
theorem eq_iff_forall_atom_le {x y : A} :
    x = y ↔ ∀ α : Atom A, α.1 ≤ x ↔ α.1 ≤ y := by
  rw [← BooleanAlgebra.atomsBelow_inj, Finset.ext_iff]; simp

/-- In a finite Boolean algebra, `x = ⊤` iff every atom lies below `x`. -/
theorem eq_top_iff_forall_atom_le {x : A} :
    x = ⊤ ↔ ∀ α : Atom A, α.1 ≤ x := by
  rw [eq_iff_forall_atom_le]; simp

/-- In a finite Boolean algebra, `x = ⊥` iff no atom lies below `x`. -/
theorem eq_bot_iff_forall_atom_not_le {x : A} :
    x = ⊥ ↔ ∀ α : Atom A, ¬ α.1 ≤ x := by
  rw [eq_iff_forall_atom_le]
  exact ⟨fun h α hx ↦ atom_not_le_bot α ((h α).mp hx),
    fun h α ↦ ⟨fun hx ↦ False.elim (h α hx), fun hb ↦ False.elim (atom_not_le_bot α hb)⟩⟩

/-- In a finite Boolean algebra, `x ≠ ⊥` iff there exists an atom below `x`. -/
theorem ne_bot_iff_exists_atom_le {x : A} :
    x ≠ ⊥ ↔ ∃ α : Atom A, α.1 ≤ x := by
  rw [Ne, eq_bot_iff_forall_atom_not_le]; push Not; rfl

/-- For an atom `α : Atom A`, the finite set of atoms below `α.1` is the singleton `{α}`. -/
@[simp, grind =]
theorem atomsBelow_coe_atom (α : Atom A) : BooleanAlgebra.atomsBelow α.1 = {α} := by
  ext β
  rw [BooleanAlgebra.mem_atomsBelow, Finset.mem_singleton]
  exact ⟨fun hle ↦ Subtype.ext ((α.2.le_iff_eq β.2.ne_bot).mp hle), fun h ↦ h ▸ le_rfl⟩

/-- The finite set of atoms below `x` is empty iff `x = ⊥`. -/
@[simp, grind =]
theorem atomsBelow_eq_empty_iff {x : A} :
    BooleanAlgebra.atomsBelow x = ∅ ↔ x = ⊥ := by
  rw [← BooleanAlgebra.atomsBelow_bot, BooleanAlgebra.atomsBelow_inj]

/-- The atom count `(BooleanAlgebra.atomsBelow x).card` vanishes iff `x = ⊥`. -/
@[grind =]
theorem card_atomsBelow_eq_zero_iff {x : A} :
    (BooleanAlgebra.atomsBelow x).card = 0 ↔ x = ⊥ := by
  rw [Finset.card_eq_zero, atomsBelow_eq_empty_iff]

/-- An element `x` of a finite Boolean algebra has exactly one atom below it iff `IsAtom x`. -/
theorem card_atomsBelow_eq_one_iff_isAtom {x : A} :
    (BooleanAlgebra.atomsBelow x).card = 1 ↔ IsAtom x := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hx⟩, atomsBelow_coe_atom ⟨x, hx⟩⟩⟩
  have hsup : x = α.1 := by rw [← BooleanAlgebra.sup_atomsBelow x, hα, Finset.sup_singleton]
  exact hsup ▸ α.2

/-- An element `x` of a finite Boolean algebra has at most one atom below it iff `x = ⊥` or
`IsAtom x`. -/
theorem card_atomsBelow_le_one_iff_eq_bot_or_isAtom {x : A} :
    (BooleanAlgebra.atomsBelow x).card ≤ 1 ↔ x = ⊥ ∨ IsAtom x := by
  rw [Nat.le_one_iff_eq_zero_or_eq_one, card_atomsBelow_eq_zero_iff,
    card_atomsBelow_eq_one_iff_isAtom]

end FiniteBooleanAtoms

section PowerSetAtoms

/-- A subset `s : Set X` is an atom in `Set X` iff `s` is a singleton. -/
theorem isAtom_set_iff {X : Type*} {s : Set X} : IsAtom s ↔ ∃ x : X, s = {x} := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hs.ne_bot
    exact ⟨x, ((hs.le_iff_eq (Set.singleton_ne_empty x)).mp
      (Set.singleton_subset_iff.mpr hx)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Set.singleton_ne_empty x,
      fun t htx ↦ (Set.subset_singleton_iff_eq.mp htx.le).resolve_right htx.ne⟩

/-- Canonical bijection `X ≃ Atom (Set X)` sending each world `x : X` to `{x}`. -/
noncomputable def setSingletonAtomEquiv (X : Type*) : X ≃ Atom (Set X) where
  toFun := fun x : X ↦ ⟨{x}, isAtom_set_iff.mpr ⟨x, rfl⟩⟩
  invFun := fun α : Atom (Set X) ↦ (isAtom_set_iff.mp α.2).choose
  left_inv := fun x : X ↦ Set.singleton_eq_singleton_iff.mp
    (isAtom_set_iff.mp (isAtom_set_iff.mpr ⟨x, rfl⟩)).choose_spec.symm
  right_inv := fun α : Atom (Set X) ↦ Subtype.ext (isAtom_set_iff.mp α.2).choose_spec.symm

@[simp, grind =] theorem coe_setSingletonAtomEquiv_apply {X : Type*} (x : X) :
    (setSingletonAtomEquiv X x : Set X) = {x} := by rfl

theorem symm_setSingletonAtomEquiv_def {X : Type*} (α : Atom (Set X)) :
    (setSingletonAtomEquiv X).symm α = (isAtom_set_iff.mp α.2).choose := by rfl

@[simp, grind =] theorem singleton_setSingletonAtomEquiv_symm {X : Type*} (α : Atom (Set X)) :
    ({(setSingletonAtomEquiv X).symm α} : Set X) = α.1 :=
  congrArg Subtype.val ((setSingletonAtomEquiv X).apply_symm_apply α)

@[simp, grind =]
theorem symm_setSingletonAtomEquiv_mem_iff {X : Type*} (α : Atom (Set X)) (S : Set X) :
    (setSingletonAtomEquiv X).symm α ∈ S ↔ α.1 ≤ S := by
  rw [← Set.singleton_subset_iff, singleton_setSingletonAtomEquiv_symm]

@[simp, grind =]
theorem mem_coe_atom_set_iff {X : Type*} (α : Atom (Set X)) (x : X) :
    x ∈ α.1 ↔ x = (setSingletonAtomEquiv X).symm α := by
  rw [← singleton_setSingletonAtomEquiv_symm α, Set.mem_singleton_iff]

/-- On a finite world set `X`, `(BooleanAlgebra.atomsBelow S).card` coincides with `S.ncard`. -/
theorem card_atomsBelow_set {X : Type*} [Finite X] (S : Set X) :
    (BooleanAlgebra.atomsBelow S).card = S.ncard := by
  rw [← Set.ncard_coe_finset (BooleanAlgebra.atomsBelow S), BooleanAlgebra.coe_atomsBelow]
  have himg : setSingletonAtomEquiv X '' S = {a : Atom (Set X) | a.1 ≤ S} := by
    ext α
    refine ⟨fun ⟨x, hx, hα⟩ ↦ hα ▸ Set.singleton_subset_iff.mpr hx, fun hα ↦ ?_⟩
    exact ⟨(setSingletonAtomEquiv X).symm α, (symm_setSingletonAtomEquiv_mem_iff α S).mpr hα,
      (setSingletonAtomEquiv X).apply_symm_apply α⟩
  rw [← himg, Set.ncard_image_of_injective S (setSingletonAtomEquiv X).injective]

end PowerSetAtoms

/-! ### Selection functions and selection function-based conditionals -/

section SelectionConditional

/-- A selection function `f : A → Atom A → A` on a Boolean algebra `A`, assigning to each
antecedent `a : A` and world `α : Atom A` the element `f a α : A` of closest `a`-worlds to `α`. -/
abbrev SelectionFunction (A : Type*) [BooleanAlgebra A] : Type _ := A → Atom A → A

section FiniteConditional

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- The selection function-based conditional `a ⊳_f b` over a finite Boolean algebra `A`, defined
as the supremum of all atoms `α : Atom A` whose selected element `f a α` lies below `b`. -/
noncomputable def selCond (f : SelectionFunction A) (a b : A) : A := by
  classical
  exact ((BooleanAlgebra.atomsBelow (⊤ : A)).filter fun α ↦ f a α ≤ b).sup Subtype.val

/-- Explicit `Finset.filter` formula for `selCond` under any `DecidablePred` instance. -/
theorem selCond_def (f : SelectionFunction A) (a b : A)
    [DecidablePred fun α : Atom A ↦ f a α ≤ b] :
    selCond f a b =
      ((BooleanAlgebra.atomsBelow (⊤ : A)).filter fun α ↦ f a α ≤ b).sup Subtype.val := by
  have h : selCond f a b =
      (@Finset.filter (Atom A) (fun α ↦ f a α ≤ b) (Classical.decPred _)
        (BooleanAlgebra.atomsBelow (⊤ : A))).sup Subtype.val := by rfl
  rw [h]
  congr 1
  exact @Finset.filter_congr_decidable (Atom A) (BooleanAlgebra.atomsBelow (⊤ : A))
    (fun α ↦ f a α ≤ b) (Classical.decPred _) _

/-- Fundamental atom-truth equivalence for `selCond`: `α.1 ≤ selCond f a b ↔ f a α ≤ b`. -/
@[simp, grind =]
theorem atom_le_selCond_iff (f : SelectionFunction A) (a b : A) (α : Atom A) :
    α.1 ≤ selCond f a b ↔ f a α ≤ b := by
  classical
  rw [selCond_def, ← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe,
    Finset.mem_filter]
  simp

/-- Atom-membership form of the conditional truth condition: `α ∈ atomsBelow (selCond f a b)` iff
`f a α ≤ b`. -/
@[grind =]
theorem mem_atomsBelow_selCond_iff (f : SelectionFunction A) (a b : A) (α : Atom A) :
    α ∈ BooleanAlgebra.atomsBelow (selCond f a b) ↔ f a α ≤ b := by
  rw [BooleanAlgebra.mem_atomsBelow, atom_le_selCond_iff]

/-- Under `setAtomOrderIso A`, `selCond f a b` corresponds to `{α : Atom A | f a α ≤ b}`. -/
theorem setAtomOrderIso_selCond (f : SelectionFunction A) (a b : A) :
    BooleanAlgebra.setAtomOrderIso A (selCond f a b) = {α : Atom A | f a α ≤ b} := by
  ext α; simp

/-- For a fixed antecedent `a`, `selCond f a` preserves the top element: `selCond f a ⊤ = ⊤`. -/
@[simp, grind =]
theorem selCond_top (f : SelectionFunction A) (a : A) : selCond f a ⊤ = ⊤ := by
  rw [eq_top_iff_forall_atom_le]; intro α; simp

/-- For a fixed antecedent `a`, `selCond f a` distributes over binary meets. -/
@[simp, grind =]
theorem selCond_inf (f : SelectionFunction A) (a b c : A) :
    selCond f a (b ⊓ c) = selCond f a b ⊓ selCond f a c := by
  rw [eq_iff_forall_atom_le]; intro α; simp

/-- For a fixed antecedent `a`, `selCond f a` is monotone in the consequent. -/
theorem selCond_mono (f : SelectionFunction A) (a : A) : Monotone (selCond f a) := by
  intro b c hbc
  rw [le_iff_forall_atom_le]
  exact fun α hα ↦
    (atom_le_selCond_iff f a c α).mpr (((atom_le_selCond_iff f a b α).mp hα).trans hbc)

/-- For a fixed antecedent `a`, `selCond f a` obeys
`selCond f a (b ⇨ c) ≤ selCond f a b ⇨ selCond f a c`. -/
theorem selCond_himp_le (f : SelectionFunction A) (a b c : A) :
    selCond f a (b ⇨ c) ≤ selCond f a b ⇨ selCond f a c := by
  rw [le_himp_iff, ← selCond_inf]
  exact selCond_mono f a himp_inf_le

/-- Selection functions on a finite Boolean algebra are uniquely determined by their induced
conditional operators. -/
theorem selCond_eq_selCond_iff {f g : SelectionFunction A} :
    (∀ a b : A, selCond f a b = selCond g a b) ↔ f = g := by
  refine ⟨fun h ↦ funext fun a ↦ funext fun α ↦ le_antisymm ?_ ?_, fun h _ _ ↦ h ▸ rfl⟩
  · have hα : α.1 ≤ selCond f a (g a α) := by rw [h a (g a α), atom_le_selCond_iff]
    exact (atom_le_selCond_iff f a (g a α) α).mp hα
  · have hα : α.1 ≤ selCond g a (f a α) := by rw [← h a (f a α), atom_le_selCond_iff]
    exact (atom_le_selCond_iff g a (f a α) α).mp hα

end FiniteConditional

end SelectionConditional

/-! ### Nine selection function constraints and conditional logic classes -/

section SelectionConstraints

section GeneralConstraints

variable {A : Type*} [BooleanAlgebra A]

/-- Emptiness constraint on a selection function: `f ⊥ α = ⊥` for every atom `α`. -/
def IsEmptySelection (f : SelectionFunction A) : Prop := ∀ α : Atom A, f ⊥ α = ⊥
lemma isEmptySelection_def (f : SelectionFunction A) :
    IsEmptySelection f = (∀ α : Atom A, f ⊥ α = ⊥) := by rfl
@[simp, grind =] theorem isEmptySelection_iff {f : SelectionFunction A} :
    IsEmptySelection f ↔ ∀ α : Atom A, f ⊥ α = ⊥ := Iff.rfl

/-- Normality constraint on a selection function: `f a α ≠ ⊥` whenever `a ≠ ⊥`. -/
def IsNormalSelection (f : SelectionFunction A) : Prop :=
  ∀ a : A, a ≠ ⊥ → ∀ α : Atom A, f a α ≠ ⊥
lemma isNormalSelection_def (f : SelectionFunction A) :
    IsNormalSelection f = (∀ a : A, a ≠ ⊥ → ∀ α : Atom A, f a α ≠ ⊥) := by rfl
@[simp, grind =] theorem isNormalSelection_iff {f : SelectionFunction A} :
    IsNormalSelection f ↔ ∀ a : A, a ≠ ⊥ → ∀ α : Atom A, f a α ≠ ⊥ := Iff.rfl

/-- Identity constraint on a selection function: `f a α ≤ a` for all `a` and `α`. -/
def IsIdentitySelection (f : SelectionFunction A) : Prop := ∀ (a : A) (α : Atom A), f a α ≤ a
lemma isIdentitySelection_def (f : SelectionFunction A) :
    IsIdentitySelection f = (∀ (a : A) (α : Atom A), f a α ≤ a) := by rfl
@[simp, grind =] theorem isIdentitySelection_iff {f : SelectionFunction A} :
    IsIdentitySelection f ↔ ∀ (a : A) (α : Atom A), f a α ≤ a := Iff.rfl

/-- Weak centering (`centering-1`) constraint: if `α.1 ≤ a`, then `α.1 ≤ f a α`. -/
def IsCentering1Selection (f : SelectionFunction A) : Prop :=
  ∀ (a : A) (α : Atom A), α.1 ≤ a → α.1 ≤ f a α
lemma isCentering1Selection_def (f : SelectionFunction A) :
    IsCentering1Selection f = (∀ (a : A) (α : Atom A), α.1 ≤ a → α.1 ≤ f a α) := by rfl
@[simp, grind =] theorem isCentering1Selection_iff {f : SelectionFunction A} :
    IsCentering1Selection f ↔ ∀ (a : A) (α : Atom A), α.1 ≤ a → α.1 ≤ f a α := Iff.rfl

/-- Sub-atomic centering (`centering-2`) constraint: if `α.1 ≤ a`, then `f a α ≤ α.1`. -/
def IsCentering2Selection (f : SelectionFunction A) : Prop :=
  ∀ (a : A) (α : Atom A), α.1 ≤ a → f a α ≤ α.1
lemma isCentering2Selection_def (f : SelectionFunction A) :
    IsCentering2Selection f = (∀ (a : A) (α : Atom A), α.1 ≤ a → f a α ≤ α.1) := by rfl
@[simp, grind =] theorem isCentering2Selection_iff {f : SelectionFunction A} :
    IsCentering2Selection f ↔ ∀ (a : A) (α : Atom A), α.1 ≤ a → f a α ≤ α.1 := Iff.rfl

/-- Strong centering (`centering`) constraint: if `α.1 ≤ a`, then `f a α = α.1`. -/
def IsCenteredSelection (f : SelectionFunction A) : Prop :=
  ∀ (a : A) (α : Atom A), α.1 ≤ a → f a α = α.1
lemma isCenteredSelection_def (f : SelectionFunction A) :
    IsCenteredSelection f = (∀ (a : A) (α : Atom A), α.1 ≤ a → f a α = α.1) := by rfl
@[simp, grind =] theorem isCenteredSelection_iff {f : SelectionFunction A} :
    IsCenteredSelection f ↔ ∀ (a : A) (α : Atom A), α.1 ≤ a → f a α = α.1 := Iff.rfl

/-- Well-ordering (reciprocity) constraint: if `f a α ≤ b` and `f b α ≤ a`, then `f a α = f b α`. -/
def IsWellOrderedSelection (f : SelectionFunction A) : Prop :=
  ∀ (a b : A) (α : Atom A), f a α ≤ b → f b α ≤ a → f a α = f b α
lemma isWellOrderedSelection_def (f : SelectionFunction A) :
    IsWellOrderedSelection f =
      (∀ (a b : A) (α : Atom A), f a α ≤ b → f b α ≤ a → f a α = f b α) := by rfl
@[simp, grind =] theorem isWellOrderedSelection_iff {f : SelectionFunction A} :
    IsWellOrderedSelection f ↔
      ∀ (a b : A) (α : Atom A), f a α ≤ b → f b α ≤ a → f a α = f b α := Iff.rfl

/-- Nesting constraint: `f (a ⊔ b) α ≤ a ∨ f (a ⊔ b) α ≤ b ∨ f (a ⊔ b) α = f a α ⊔ f b α`. -/
def IsNestedSelection (f : SelectionFunction A) : Prop :=
  ∀ (a b : A) (α : Atom A), f (a ⊔ b) α ≤ a ∨ f (a ⊔ b) α ≤ b ∨ f (a ⊔ b) α = f a α ⊔ f b α
lemma isNestedSelection_def (f : SelectionFunction A) :
    IsNestedSelection f =
      (∀ (a b : A) (α : Atom A),
        f (a ⊔ b) α ≤ a ∨ f (a ⊔ b) α ≤ b ∨ f (a ⊔ b) α = f a α ⊔ f b α) := by rfl
@[simp, grind =] theorem isNestedSelection_iff {f : SelectionFunction A} :
    IsNestedSelection f ↔
      ∀ (a b : A) (α : Atom A),
        f (a ⊔ b) α ≤ a ∨ f (a ⊔ b) α ≤ b ∨ f (a ⊔ b) α = f a α ⊔ f b α := Iff.rfl

/-- Every selection function satisfying identity automatically satisfies emptiness. -/
theorem IsIdentitySelection.isEmptySelection {f : SelectionFunction A}
    (hf : IsIdentitySelection f) : IsEmptySelection f := fun α ↦ le_bot_iff.mp (hf ⊥ α)

/-- Strong centering is equivalent to the conjunction of `centering-1` and `centering-2`. -/
theorem isCenteredSelection_iff_centering1_and_centering2 {f : SelectionFunction A} :
    IsCenteredSelection f ↔ IsCentering1Selection f ∧ IsCentering2Selection f :=
  ⟨fun h ↦ ⟨fun a α hα ↦ (h a α hα).ge, fun a α hα ↦ (h a α hα).le⟩,
    fun ⟨h1, h2⟩ a α hα ↦ le_antisymm (h2 a α hα) (h1 a α hα)⟩

theorem IsCenteredSelection.isCentering1Selection {f : SelectionFunction A}
    (hf : IsCenteredSelection f) : IsCentering1Selection f :=
  (isCenteredSelection_iff_centering1_and_centering2.mp hf).1

theorem IsCenteredSelection.isCentering2Selection {f : SelectionFunction A}
    (hf : IsCenteredSelection f) : IsCentering2Selection f :=
  (isCenteredSelection_iff_centering1_and_centering2.mp hf).2

/-- A selection function induces a variably strict conditional (logic $\mathrm{C0}$) when it
satisfies identity, well-ordering, and nesting. -/
def IsVariablyStrictSelection (f : SelectionFunction A) : Prop :=
  IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f
lemma isVariablyStrictSelection_def (f : SelectionFunction A) :
    IsVariablyStrictSelection f =
      (IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f) := by rfl
@[grind =] theorem isVariablyStrictSelection_iff {f : SelectionFunction A} :
    IsVariablyStrictSelection f ↔
      IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f := Iff.rfl

theorem IsVariablyStrictSelection.isIdentitySelection {f : SelectionFunction A}
    (hf : IsVariablyStrictSelection f) : IsIdentitySelection f := hf.1
theorem IsVariablyStrictSelection.isWellOrderedSelection {f : SelectionFunction A}
    (hf : IsVariablyStrictSelection f) : IsWellOrderedSelection f := hf.2.1
theorem IsVariablyStrictSelection.isNestedSelection {f : SelectionFunction A}
    (hf : IsVariablyStrictSelection f) : IsNestedSelection f := hf.2.2
theorem IsVariablyStrictSelection.isEmptySelection {f : SelectionFunction A}
    (hf : IsVariablyStrictSelection f) : IsEmptySelection f :=
  hf.isIdentitySelection.isEmptySelection

/-- A selection function induces a Lewis counterfactual conditional (logic $\mathrm{C1}$) when it
satisfies identity, well-ordering, nesting, and centering. -/
def IsCounterfactualSelection (f : SelectionFunction A) : Prop :=
  IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f ∧ IsCenteredSelection f
lemma isCounterfactualSelection_def (f : SelectionFunction A) :
    IsCounterfactualSelection f =
      (IsIdentitySelection f ∧ IsWellOrderedSelection f ∧
        IsNestedSelection f ∧ IsCenteredSelection f) := by rfl
@[grind =] theorem isCounterfactualSelection_iff {f : SelectionFunction A} :
    IsCounterfactualSelection f ↔
      IsIdentitySelection f ∧ IsWellOrderedSelection f ∧
        IsNestedSelection f ∧ IsCenteredSelection f := Iff.rfl

/-- Every counterfactual selection function is variably strict. -/
theorem IsCounterfactualSelection.isVariablyStrictSelection {f : SelectionFunction A}
    (hf : IsCounterfactualSelection f) : IsVariablyStrictSelection f := ⟨hf.1, hf.2.1, hf.2.2.1⟩
theorem IsCounterfactualSelection.isIdentitySelection {f : SelectionFunction A}
    (hf : IsCounterfactualSelection f) : IsIdentitySelection f := hf.1
theorem IsCounterfactualSelection.isWellOrderedSelection {f : SelectionFunction A}
    (hf : IsCounterfactualSelection f) : IsWellOrderedSelection f := hf.2.1
theorem IsCounterfactualSelection.isNestedSelection {f : SelectionFunction A}
    (hf : IsCounterfactualSelection f) : IsNestedSelection f := hf.2.2.1
theorem IsCounterfactualSelection.isCenteredSelection {f : SelectionFunction A}
    (hf : IsCounterfactualSelection f) : IsCenteredSelection f := hf.2.2.2

end GeneralConstraints

section FiniteUniquenessAndStalnaker

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- Uniqueness constraint over a finite Boolean algebra: `(atomsBelow (f a α)).card ≤ 1`. -/
def IsUniqueSelection (f : SelectionFunction A) : Prop :=
  ∀ (a : A) (α : Atom A), (BooleanAlgebra.atomsBelow (f a α)).card ≤ 1
lemma isUniqueSelection_def (f : SelectionFunction A) :
    IsUniqueSelection f =
      (∀ (a : A) (α : Atom A), (BooleanAlgebra.atomsBelow (f a α)).card ≤ 1) := by rfl
@[simp, grind =] theorem isUniqueSelection_iff {f : SelectionFunction A} :
    IsUniqueSelection f ↔
      ∀ (a : A) (α : Atom A), (BooleanAlgebra.atomsBelow (f a α)).card ≤ 1 := Iff.rfl

/-- Uniqueness holds if and only if every selected value `f a α` is either `⊥` or an atom. -/
theorem isUniqueSelection_iff_eq_bot_or_isAtom {f : SelectionFunction A} :
    IsUniqueSelection f ↔ ∀ (a : A) (α : Atom A), f a α = ⊥ ∨ IsAtom (f a α) := by
  simp_rw [isUniqueSelection_iff, card_atomsBelow_le_one_iff_eq_bot_or_isAtom]

/-- Under uniqueness and normality, `f a α` is an atom whenever `a ≠ ⊥`. -/
theorem IsUniqueSelection.isAtom_of_isNormalSelection {f : SelectionFunction A}
    (hu : IsUniqueSelection f) (hn : IsNormalSelection f) {a : A} (ha : a ≠ ⊥) (α : Atom A) :
    IsAtom (f a α) :=
  ((isUniqueSelection_iff_eq_bot_or_isAtom.mp hu) a α).resolve_left (hn a ha α)

/-- Under uniqueness and normality, `(BooleanAlgebra.atomsBelow (f a α)).card = 1` for `a ≠ ⊥`. -/
theorem IsUniqueSelection.card_atomsBelow_eq_one_of_isNormalSelection {f : SelectionFunction A}
    (hu : IsUniqueSelection f) (hn : IsNormalSelection f) {a : A} (ha : a ≠ ⊥) (α : Atom A) :
    (BooleanAlgebra.atomsBelow (f a α)).card = 1 :=
  card_atomsBelow_eq_one_iff_isAtom.mpr (hu.isAtom_of_isNormalSelection hn ha α)

/-- A selection function induces a Stalnaker conditional (logic $\mathrm{C2}$) when it satisfies
identity, well-ordering, nesting, centering, and uniqueness. -/
def IsStalnakerSelection (f : SelectionFunction A) : Prop :=
  IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f ∧
    IsCenteredSelection f ∧ IsUniqueSelection f
lemma isStalnakerSelection_def (f : SelectionFunction A) :
    IsStalnakerSelection f =
      (IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f ∧
        IsCenteredSelection f ∧ IsUniqueSelection f) := by rfl
@[grind =] theorem isStalnakerSelection_iff {f : SelectionFunction A} :
    IsStalnakerSelection f ↔
      IsIdentitySelection f ∧ IsWellOrderedSelection f ∧ IsNestedSelection f ∧
        IsCenteredSelection f ∧ IsUniqueSelection f := Iff.rfl

/-- Every Stalnaker selection function is a counterfactual selection function. -/
theorem IsStalnakerSelection.isCounterfactualSelection {f : SelectionFunction A}
    (hf : IsStalnakerSelection f) : IsCounterfactualSelection f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩

/-- Every Stalnaker selection function is variably strict. -/
theorem IsStalnakerSelection.isVariablyStrictSelection {f : SelectionFunction A}
    (hf : IsStalnakerSelection f) : IsVariablyStrictSelection f :=
  hf.isCounterfactualSelection.isVariablyStrictSelection

theorem IsStalnakerSelection.isUniqueSelection {f : SelectionFunction A}
    (hf : IsStalnakerSelection f) : IsUniqueSelection f := hf.2.2.2.2

end FiniteUniquenessAndStalnaker

end SelectionConstraints

/-! ### Algebraic characterizations of selection function constraints -/

section Fact1Characterizations

variable {A : Type*} [BooleanAlgebra A] [Finite A] {f : SelectionFunction A}

/-- Emptiness characterization: `⊥ ⊳_f a = ⊤` for all `a` iff `f` satisfies emptiness. -/
theorem selCond_bot_eq_top_iff :
    (∀ a : A, selCond f ⊥ a = ⊤) ↔ IsEmptySelection f := by
  refine ⟨fun h α ↦ le_bot_iff.mp ?_, fun hf a ↦ eq_top_iff_forall_atom_le.mpr fun α ↦ ?_⟩
  · exact (atom_le_selCond_iff f ⊥ ⊥ α).mp (h ⊥ ▸ le_top)
  · simp [hf α]

/-- Normality characterization: `d ⊳_f b ≤ (d ⊳_f bᶜ)ᶜ` for all `d ≠ ⊥` and `b` iff `f` satisfies
normality. -/
theorem selCond_le_compl_selCond_compl_iff :
    (∀ d : A, d ≠ ⊥ → ∀ b : A, selCond f d b ≤ (selCond f d bᶜ)ᶜ) ↔ IsNormalSelection f := by
  refine ⟨fun h d hd α hbot ↦ ?_, fun hf d hd b ↦ le_iff_forall_atom_le.mpr fun α hα ↦ ?_⟩
  · have h1 : α.1 ≤ selCond f d ⊥ := by simp [hbot]
    have h2 : α.1 ≤ selCond f d ⊥ᶜ := by simp
    exact ((atom_le_compl_iff α (selCond f d ⊥ᶜ)).mp (h1.trans (h d hd ⊥))) h2
  · rw [atom_le_compl_iff, atom_le_selCond_iff]
    intro hbc
    have hb : f d α ≤ b := (atom_le_selCond_iff f d b α).mp hα
    exact hf d hd α (le_bot_iff.mp ((le_inf hb hbc).trans inf_compl_eq_bot.le))

/-- Identity characterization: `a ⊳_f a = ⊤` for all `a` iff `f` satisfies identity. -/
theorem selCond_self_eq_top_iff :
    (∀ a : A, selCond f a a = ⊤) ↔ IsIdentitySelection f := by
  simp_rw [eq_top_iff_forall_atom_le, atom_le_selCond_iff, isIdentitySelection_iff]

/-- Weak centering (`centering-1`, modus ponens) characterization: `a ⊳_f b ≤ aᶜ ⊔ b` for all
`a, b` iff `f` satisfies `centering-1`. -/
theorem selCond_le_compl_sup_iff :
    (∀ a b : A, selCond f a b ≤ aᶜ ⊔ b) ↔ IsCentering1Selection f := by
  refine ⟨fun h a α hαa ↦ ?_, fun hf a b ↦ le_iff_forall_atom_le.mpr fun α hα ↦ ?_⟩
  · have hmem : α.1 ≤ selCond f a (f a α) := by simp
    have hsup : α.1 ≤ aᶜ ⊔ f a α := hmem.trans (h a (f a α))
    exact ((atom_le_sup_iff α aᶜ (f a α)).mp hsup).resolve_left
      ((atom_le_compl_iff α a).not.mpr (not_not.mpr hαa))
  · rw [atom_le_sup_iff, atom_le_compl_iff]
    by_cases hαa : α.1 ≤ a
    · exact Or.inr ((hf a α hαa).trans ((atom_le_selCond_iff f a b α).mp hα))
    · exact Or.inl hαa

/-- Sub-atomic centering (`centering-2`, conjunctive sufficiency) characterization:
`a ⊓ b ≤ a ⊳_f b` for all `a, b` iff `f` satisfies `centering-2`. -/
theorem inf_le_selCond_iff :
    (∀ a b : A, a ⊓ b ≤ selCond f a b) ↔ IsCentering2Selection f := by
  refine ⟨fun h a α hαa ↦ ?_, fun hf a b ↦ le_iff_forall_atom_le.mpr fun α hα ↦ ?_⟩
  · exact (atom_le_selCond_iff f a α.1 α).mp ((le_inf hαa le_rfl).trans (h a α.1))
  · exact (atom_le_selCond_iff f a b α).mpr ((hf a α (hα.trans inf_le_left)).trans
      (hα.trans inf_le_right))

/-- Strong centering characterization: `a ⊓ b ≤ a ⊳_f b ≤ aᶜ ⊔ b` for all `a, b` iff `f` satisfies
centering. -/
theorem inf_le_selCond_and_le_compl_sup_iff :
    (∀ a b : A, a ⊓ b ≤ selCond f a b ∧ selCond f a b ≤ aᶜ ⊔ b) ↔ IsCenteredSelection f := by
  simp_rw [forall_and]
  rw [inf_le_selCond_iff, selCond_le_compl_sup_iff, and_comm,
    ← isCenteredSelection_iff_centering1_and_centering2]

/-- Uniqueness (conditional excluded middle) characterization: `(a ⊳_f bᶜ) ⊔ (a ⊳_f b) = ⊤` for all
`a, b` iff `f` satisfies uniqueness. -/
theorem selCond_compl_sup_selCond_eq_top_iff :
    (∀ a b : A, selCond f a bᶜ ⊔ selCond f a b = ⊤) ↔ IsUniqueSelection f := by
  rw [isUniqueSelection_iff_eq_bot_or_isAtom]
  refine ⟨fun h a α ↦ ?_, fun hf a b ↦ eq_top_iff_forall_atom_le.mpr fun α ↦ ?_⟩
  · classical
    by_cases hbot : f a α = ⊥
    · exact Or.inl hbot
    · refine Or.inr (BooleanAlgebra.isAtom_iff_le_or_le_compl.mpr ⟨hbot, fun b ↦ ?_⟩)
      have htop : α.1 ≤ selCond f a bᶜ ⊔ selCond f a b := h a b ▸ le_top
      rw [atom_le_sup_iff, atom_le_selCond_iff, atom_le_selCond_iff] at htop
      exact htop.symm
  · rw [atom_le_sup_iff, atom_le_selCond_iff, atom_le_selCond_iff]
    rcases hf a α with hbot | hatom
    · exact Or.inr (hbot ▸ bot_le)
    · exact ((BooleanAlgebra.isAtom_iff_le_or_le_compl.mp hatom).2 b).symm

/-- Well-ordering (reciprocity) characterization:
`(a ⊳_f b) ⊓ (b ⊳_f a) ≤ bihimp (a ⊳_f c) (b ⊳_f c)` for all `a, b, c` iff `f` satisfies
well-ordering. -/
theorem selCond_inf_le_bihimp_iff :
    (∀ a b c : A, selCond f a b ⊓ selCond f b a ≤ bihimp (selCond f a c) (selCond f b c)) ↔
      IsWellOrderedSelection f := by
  refine ⟨fun h a b α hab hba ↦ ?_, fun hf a b c ↦ le_iff_forall_atom_le.mpr fun α hα ↦ ?_⟩
  · have hmem : α.1 ≤ selCond f a b ⊓ selCond f b a := by simp [hab, hba]
    have h1 := (atom_le_bihimp_iff α _ _).mp (hmem.trans (h a b (f a α)))
    have h2 := (atom_le_bihimp_iff α _ _).mp (hmem.trans (h a b (f b α)))
    simp only [atom_le_selCond_iff, le_rfl, true_iff, iff_true] at h1 h2
    exact le_antisymm h2 h1
  · rw [le_inf_iff, atom_le_selCond_iff, atom_le_selCond_iff] at hα
    rw [atom_le_bihimp_iff, atom_le_selCond_iff, atom_le_selCond_iff, hf a b α hα.1 hα.2]

/-- Nesting characterization (Boolean-algebraic $\mathrm{C0}$ form):
`((a ⊔ b) ⊳_f a) ⊔ ((a ⊔ b) ⊳_f b) ⊔ bihimp ((a ⊔ b) ⊳_f c) ((a ⊳_f c) ⊓ (b ⊳_f c)) = ⊤` for all
`a, b, c` iff `f` satisfies nesting. -/
theorem selCond_nesting_bihimp_eq_top_iff :
    (∀ a b c : A,
      selCond f (a ⊔ b) a ⊔ selCond f (a ⊔ b) b ⊔
        bihimp (selCond f (a ⊔ b) c) (selCond f a c ⊓ selCond f b c) = ⊤) ↔
      IsNestedSelection f := by
  refine ⟨fun h a b α ↦ ?_, fun hf a b c ↦ eq_top_iff_forall_atom_le.mpr fun α ↦ ?_⟩
  · classical
    by_cases ha : f (a ⊔ b) α ≤ a
    · exact Or.inl ha
    · by_cases hb : f (a ⊔ b) α ≤ b
      · exact Or.inr (Or.inl hb)
      · refine Or.inr (Or.inr ?_)
        have hiff : ∀ c : A, f (a ⊔ b) α ≤ c ↔ f a α ⊔ f b α ≤ c := by
          intro c
          have htop := eq_top_iff_forall_atom_le.mp (h a b c) α
          rw [atom_le_sup_iff, atom_le_sup_iff, atom_le_selCond_iff, atom_le_selCond_iff,
            atom_le_bihimp_iff, le_inf_iff, atom_le_selCond_iff, atom_le_selCond_iff,
            atom_le_selCond_iff, ← sup_le_iff] at htop
          exact htop.resolve_left (not_or.mpr ⟨ha, hb⟩)
        exact le_antisymm ((hiff (f a α ⊔ f b α)).mpr le_rfl) ((hiff (f (a ⊔ b) α)).mp le_rfl)
  · rw [atom_le_sup_iff, atom_le_sup_iff, atom_le_selCond_iff, atom_le_selCond_iff,
      atom_le_bihimp_iff, le_inf_iff, atom_le_selCond_iff, atom_le_selCond_iff,
      atom_le_selCond_iff, ← sup_le_iff]
    rcases hf a b α with ha | hb | heq
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (heq ▸ Iff.rfl)

/-- Combined nine-part correspondence between equational/order laws of `selCond f` and semantic
constraints on `f` over a finite Boolean algebra. -/
theorem fact1_selection_conditional_iff (f : SelectionFunction A) :
    ((∀ a : A, selCond f ⊥ a = ⊤) ↔ IsEmptySelection f) ∧
    ((∀ d : A, d ≠ ⊥ → ∀ b : A, selCond f d b ≤ (selCond f d bᶜ)ᶜ) ↔ IsNormalSelection f) ∧
    ((∀ a : A, selCond f a a = ⊤) ↔ IsIdentitySelection f) ∧
    ((∀ a b : A, selCond f a b ≤ aᶜ ⊔ b) ↔ IsCentering1Selection f) ∧
    ((∀ a b : A, a ⊓ b ≤ selCond f a b) ↔ IsCentering2Selection f) ∧
    ((∀ a b : A, a ⊓ b ≤ selCond f a b ∧ selCond f a b ≤ aᶜ ⊔ b) ↔ IsCenteredSelection f) ∧
    ((∀ a b : A, selCond f a bᶜ ⊔ selCond f a b = ⊤) ↔ IsUniqueSelection f) ∧
    ((∀ a b c : A, selCond f a b ⊓ selCond f b a ≤ bihimp (selCond f a c) (selCond f b c)) ↔
      IsWellOrderedSelection f) ∧
    ((∀ a b c : A,
      selCond f (a ⊔ b) a ⊔ selCond f (a ⊔ b) b ⊔
        bihimp (selCond f (a ⊔ b) c) (selCond f a c ⊓ selCond f b c) = ⊤) ↔
      IsNestedSelection f) :=
  ⟨selCond_bot_eq_top_iff, selCond_le_compl_selCond_compl_iff, selCond_self_eq_top_iff,
    selCond_le_compl_sup_iff, inf_le_selCond_iff, inf_le_selCond_and_le_compl_sup_iff,
    selCond_compl_sup_selCond_eq_top_iff, selCond_inf_le_bihimp_iff,
    selCond_nesting_bihimp_eq_top_iff⟩

/-- The global metalevel `Prop`-disjunction reading of the nesting display implies
`IsNestedSelection f`, though the converse fails whenever `A` has at least two distinct atoms. -/
theorem isNestedSelection_of_selCond_prop_disjunction
    (h : ∀ a b c : A,
      selCond f (a ⊔ b) a = ⊤ ∨ selCond f (a ⊔ b) b = ⊤ ∨
        selCond f (a ⊔ b) c = selCond f a c ⊓ selCond f b c) :
    IsNestedSelection f := by
  refine selCond_nesting_bihimp_eq_top_iff.mp fun a b c ↦ ?_
  rcases h a b c with ha | hb | hc <;> simp [*]

/-- On any finite Boolean algebra possessing two distinct atoms `α₁ ≠ α₂`, **no** selection
function satisfying identity, normality, and centering satisfies the global metalevel `Prop`
disjunction `(a ⊔ b) ⊳_f a = ⊤ ∨ (a ⊔ b) ⊳_f b = ⊤ ∨ (a ⊔ b) ⊳_f c = (a ⊳_f c) ⊓ (b ⊳_f c)`. -/
theorem not_forall_selCond_prop_disjunction_of_exists_ne_atom
    {α₁ α₂ : Atom A} (hne : α₁ ≠ α₂)
    (hid : IsIdentitySelection f) (hnorm : IsNormalSelection f) (hcent : IsCenteredSelection f) :
    ¬ ∀ a b c : A,
      selCond f (a ⊔ b) a = ⊤ ∨ selCond f (a ⊔ b) b = ⊤ ∨
        selCond f (a ⊔ b) c = selCond f a c ⊓ selCond f b c := by
  intro hdisj
  have hdis : Disjoint α₁.1 α₂.1 := BooleanAlgebra.disjoint_coe_atom_iff_ne.mpr hne
  have hn12 : ¬ α₁.1 ≤ α₂.1 := fun h ↦ α₁.2.ne_bot (hdis.eq_bot_of_le h)
  have hn21 : ¬ α₂.1 ≤ α₁.1 := fun h ↦ α₂.2.ne_bot (hdis.symm.eq_bot_of_le h)
  have hf1 : f (α₁.1 ⊔ α₂.1) α₁ = α₁.1 := hcent (α₁.1 ⊔ α₂.1) α₁ le_sup_left
  have hf2 : f (α₁.1 ⊔ α₂.1) α₂ = α₂.1 := hcent (α₁.1 ⊔ α₂.1) α₂ le_sup_right
  have hfb1 : f α₂.1 α₁ = α₂.1 :=
    (α₂.2.le_iff_eq (hnorm α₂.1 α₂.2.ne_bot α₁)).mp (hid α₂.1 α₁)
  rcases hdisj α₁.1 α₂.1 α₁.1 with ha | hb | hc
  · exact hn21 (hf2 ▸ (atom_le_selCond_iff f (α₁.1 ⊔ α₂.1) α₁.1 α₂).mp (ha ▸ le_top))
  · exact hn12 (hf1 ▸ (atom_le_selCond_iff f (α₁.1 ⊔ α₂.1) α₂.1 α₁).mp (hb ▸ le_top))
  · have hmemL : α₁.1 ≤ selCond f (α₁.1 ⊔ α₂.1) α₁.1 := by simp [hf1]
    have hmemR : α₁.1 ≤ selCond f α₂.1 α₁.1 := (hc ▸ hmemL).trans inf_le_right
    exact hn21 (hfb1 ▸ (atom_le_selCond_iff f α₂.1 α₁.1 α₁).mp hmemR)

end Fact1Characterizations

/-! ### Preferential preorder-induced selection functions and finite-world witnesses -/

section PreferentialPreorders

/-- A family of world-indexed closeness relations `r : X → X → X → Prop` is strongly centered if
every world `w` is strictly closer to itself than any distinct world `y ≠ w`. -/
def IsStronglyCenteredPreorder {X : Type*} (r : X → X → X → Prop) : Prop :=
  ∀ w y : X, r w w y ∧ (r w y w → y = w)
lemma isStronglyCenteredPreorder_def {X : Type*} (r : X → X → X → Prop) :
    IsStronglyCenteredPreorder r = (∀ w y : X, r w w y ∧ (r w y w → y = w)) := by rfl
@[simp, grind =] theorem isStronglyCenteredPreorder_iff {X : Type*} {r : X → X → X → Prop} :
    IsStronglyCenteredPreorder r ↔ ∀ w y : X, r w w y ∧ (r w y w → y = w) := Iff.rfl

/-- Selection function on `Set X` induced by world-indexed closeness relations
`r : X → X → X → Prop`, selecting the `r w`-minimal elements of `a` around the world `w`
representing `α : Atom (Set X)`. -/
noncomputable def preorderSelection {X : Type*} (r : X → X → X → Prop) :
    SelectionFunction (Set X) :=
  fun a α ↦ {x ∈ a | ∀ y ∈ a,
    r ((setSingletonAtomEquiv X).symm α) y x → r ((setSingletonAtomEquiv X).symm α) x y}
lemma preorderSelection_def {X : Type*} (r : X → X → X → Prop) (a : Set X) (α : Atom (Set X)) :
    preorderSelection r a α =
      {x ∈ a | ∀ y ∈ a,
        r ((setSingletonAtomEquiv X).symm α) y x → r ((setSingletonAtomEquiv X).symm α) x y} :=
  by rfl
@[simp, grind =] theorem mem_preorderSelection_iff {X : Type*} (r : X → X → X → Prop) (a : Set X)
    (α : Atom (Set X)) (x : X) :
    x ∈ preorderSelection r a α ↔
      x ∈ a ∧ ∀ y ∈ a,
        r ((setSingletonAtomEquiv X).symm α) y x → r ((setSingletonAtomEquiv X).symm α) x y :=
  Iff.rfl

/-- When `r w` is total (`Std.Total (r w)`) for every world `w`, `preorderSelection r a α` consists
precisely of the `r w`-least elements of `a`. -/
theorem mem_preorderSelection_iff_forall_of_total {X : Type*} (r : X → X → X → Prop)
    [∀ w, Std.Total (r w)] (a : Set X) (α : Atom (Set X)) (x : X) :
    x ∈ preorderSelection r a α ↔
      x ∈ a ∧ ∀ y ∈ a, r ((setSingletonAtomEquiv X).symm α) x y := by
  let w := (setSingletonAtomEquiv X).symm α
  refine ⟨fun ⟨hxa, hmin⟩ ↦ ⟨hxa, fun y hya ↦ ?_⟩, fun ⟨hxa, hle⟩ ↦ ⟨hxa, fun y hya _ ↦ hle y hya⟩⟩
  rcases Std.Total.total (r := r w) x y with hxy | hyx
  · exact hxy
  · exact hmin y hya hyx

/-- Every `preorderSelection r` satisfies identity (`preorderSelection r a α ⊆ a`). -/
theorem preorderSelection_isIdentitySelection {X : Type*} (r : X → X → X → Prop) :
    IsIdentitySelection (preorderSelection r) := fun _ _ _ hx ↦ hx.1

/-- Every `preorderSelection r` satisfies emptiness (`preorderSelection r ⊥ α = ⊥`). -/
theorem preorderSelection_isEmptySelection {X : Type*} (r : X → X → X → Prop) :
    IsEmptySelection (preorderSelection r) :=
  (preorderSelection_isIdentitySelection r).isEmptySelection

/-- If `r` is strongly centered, `preorderSelection r` satisfies strong centering. -/
theorem preorderSelection_isCenteredSelection {X : Type*} {r : X → X → X → Prop}
    (hc : IsStronglyCenteredPreorder r) : IsCenteredSelection (preorderSelection r) := by
  intro a α hαa
  let w := (setSingletonAtomEquiv X).symm α
  have hwa : w ∈ a := (symm_setSingletonAtomEquiv_mem_iff α a).mpr hαa
  ext x
  rw [mem_preorderSelection_iff, mem_coe_atom_set_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ (hc w x).2 (hmin w hwa (hc w x).1), ?_⟩
  rintro rfl; exact ⟨hwa, fun y _ _ ↦ (hc w y).1⟩

/-- On a finite world set `X`, any family of transitive relations `r` makes `preorderSelection r`
normal (`preorderSelection r a α ≠ ∅` for `a ≠ ∅`), covering finite preferential models. -/
theorem preorderSelection_isNormalSelection {X : Type*} [Finite X] (r : X → X → X → Prop)
    [∀ w, IsTrans X (r w)] : IsNormalSelection (preorderSelection r) := by
  intro a ha α
  let w := (setSingletonAtomEquiv X).symm α
  let s : X → X → Prop := fun x y ↦ r w x y ∧ ¬ r w y x
  have htrans : IsTrans X s := ⟨fun x y z ⟨hxy, hnyx⟩ ⟨hyz, _⟩ ↦
    ⟨IsTrans.trans x y z hxy hyz, fun hzx ↦ hnyx (IsTrans.trans y z x hyz hzx)⟩⟩
  have hirrefl : Std.Irrefl s := ⟨fun x ⟨hxx, hnxx⟩ ↦ hnxx hxx⟩
  have hwf : WellFounded s := Finite.wellFounded_of_trans_of_irrefl s
  obtain ⟨x, hxa, hmin⟩ := hwf.has_min a (Set.nonempty_iff_ne_empty.mpr ha)
  refine Set.nonempty_iff_ne_empty.mp ⟨x, hxa, fun y hya hyx ↦ ?_⟩
  by_contra hnxy; exact hmin y hya ⟨hyx, hnxy⟩

/-- On a finite world set `X`, any family of total preorders `r` makes `preorderSelection r`
well-ordered. -/
theorem preorderSelection_isWellOrderedSelection {X : Type*} [Finite X] (r : X → X → X → Prop)
    [∀ w, Std.Total (r w)] [∀ w, IsTrans X (r w)] :
    IsWellOrderedSelection (preorderSelection r) := by
  intro a b α hab hba
  let w := (setSingletonAtomEquiv X).symm α
  by_cases ha : a = ⊥
  · subst ha
    by_cases hb : b = ⊥
    · subst hb; rfl
    · obtain ⟨y, hy⟩ :=
        Set.nonempty_iff_ne_empty.mpr (preorderSelection_isNormalSelection r b hb α)
      exact False.elim (hba hy)
  · by_cases hb : b = ⊥
    · subst hb
      obtain ⟨x, hx⟩ :=
        Set.nonempty_iff_ne_empty.mpr (preorderSelection_isNormalSelection r a ha α)
      exact False.elim (hab hx)
    · obtain ⟨x₀, hx₀⟩ :=
        Set.nonempty_iff_ne_empty.mpr (preorderSelection_isNormalSelection r a ha α)
      obtain ⟨y₀, hy₀⟩ :=
        Set.nonempty_iff_ne_empty.mpr (preorderSelection_isNormalSelection r b hb α)
      have hx₀b : x₀ ∈ b := hab hx₀
      have hy₀a : y₀ ∈ a := hba hy₀
      rw [mem_preorderSelection_iff_forall_of_total] at hx₀ hy₀
      have hsub : ∀ {u v : Set X}, preorderSelection r u α ≤ v →
          (∃ p ∈ u, p ∈ v ∧ (∀ z ∈ u, r w p z) ∧ (∀ z ∈ v, r w p z)) →
          preorderSelection r u α ≤ preorderSelection r v α := by
        intro u v huv ⟨p, hpu, _, _, hpv⟩ z hz
        have hzv : z ∈ v := huv hz
        rw [mem_preorderSelection_iff_forall_of_total] at hz ⊢
        exact ⟨hzv, fun q hqv ↦ IsTrans.trans z p q (hz.2 p hpu) (hpv q hqv)⟩
      exact le_antisymm
        (hsub hab ⟨x₀, hx₀.1, hx₀b, hx₀.2,
          fun q hqb ↦ IsTrans.trans x₀ y₀ q (hx₀.2 y₀ hy₀a) (hy₀.2 q hqb)⟩)
        (hsub hba ⟨y₀, hy₀.1, hy₀a, hy₀.2,
          fun q hqa ↦ IsTrans.trans y₀ x₀ q (hy₀.2 x₀ hx₀b) (hx₀.2 q hqa)⟩)

/-- On any world set `X`, any family of total preorders `r` makes `preorderSelection r`
nested. -/
theorem preorderSelection_isNestedSelection {X : Type*} (r : X → X → X → Prop)
    [∀ w, Std.Total (r w)] [∀ w, IsTrans X (r w)] : IsNestedSelection (preorderSelection r) := by
  intro a b α
  let w := (setSingletonAtomEquiv X).symm α
  classical
  by_cases hsubA : preorderSelection r (a ⊔ b) α ≤ a
  · exact Or.inl hsubA
  · by_cases hsubB : preorderSelection r (a ⊔ b) α ≤ b
    · exact Or.inr (Or.inl hsubB)
    · refine Or.inr (Or.inr ?_)
      obtain ⟨x₁, hx₁, hx₁na⟩ := Set.not_subset.mp hsubA
      obtain ⟨x₂, hx₂, hx₂nb⟩ := Set.not_subset.mp hsubB
      rw [mem_preorderSelection_iff_forall_of_total] at hx₁ hx₂
      have hx₁b : x₁ ∈ b := hx₁.1.resolve_left hx₁na
      have hx₂a : x₂ ∈ a := hx₂.1.resolve_right hx₂nb
      ext z
      simp only [Set.mem_union, mem_preorderSelection_iff_forall_of_total]
      refine ⟨fun ⟨hzab, hzmin⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hzab with hza | hzb
        · exact Or.inl ⟨hza, fun y hya ↦ hzmin y (Or.inl hya)⟩
        · exact Or.inr ⟨hzb, fun y hyb ↦ hzmin y (Or.inr hyb)⟩
      · rcases h with ⟨hza, hzmin⟩ | ⟨hzb, hzmin⟩
        · exact ⟨Or.inl hza, fun u hu ↦ IsTrans.trans z x₂ u (hzmin x₂ hx₂a) (hx₂.2 u hu)⟩
        · exact ⟨Or.inr hzb, fun u hu ↦ IsTrans.trans z x₁ u (hzmin x₁ hx₁b) (hx₁.2 u hu)⟩

/-- On a finite world set `X`, any family of total preorders `r` induces a variably strict
selection function (`IsVariablyStrictSelection`). -/
theorem preorderSelection_isVariablyStrictSelection {X : Type*} [Finite X] (r : X → X → X → Prop)
    [∀ w, Std.Total (r w)] [∀ w, IsTrans X (r w)] :
    IsVariablyStrictSelection (preorderSelection r) :=
  ⟨preorderSelection_isIdentitySelection r, preorderSelection_isWellOrderedSelection r,
    preorderSelection_isNestedSelection r⟩

/-- On a finite world set `X`, any strongly centered family of total preorders `r` induces a Lewis
counterfactual selection function (`IsCounterfactualSelection`). -/
theorem preorderSelection_isCounterfactualSelection {X : Type*} [Finite X] {r : X → X → X → Prop}
    [∀ w, Std.Total (r w)] [∀ w, IsTrans X (r w)] (hc : IsStronglyCenteredPreorder r) :
    IsCounterfactualSelection (preorderSelection r) :=
  ⟨preorderSelection_isIdentitySelection r, preorderSelection_isWellOrderedSelection r,
    preorderSelection_isNestedSelection r, preorderSelection_isCenteredSelection hc⟩

/-- If each `r w` is total and antisymmetric on a finite world set `X`, then `preorderSelection r`
satisfies uniqueness (`IsUniqueSelection`). -/
theorem preorderSelection_isUniqueSelection {X : Type*} [Finite X] (r : X → X → X → Prop)
    [∀ w, Std.Total (r w)] [∀ w, Std.Antisymm (r w)] :
    IsUniqueSelection (preorderSelection r) := by
  rw [isUniqueSelection_iff_eq_bot_or_isAtom]
  intro a α
  classical
  by_cases hemp : preorderSelection r a α = ∅
  · exact Or.inl hemp
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    refine Or.inr (isAtom_set_iff.mpr ⟨x, Set.Subset.antisymm (fun y hy ↦ ?_)
      (Set.singleton_subset_iff.mpr hx)⟩)
    rw [mem_preorderSelection_iff_forall_of_total] at hx hy
    exact Set.mem_singleton_iff.mpr (Std.Antisymm.antisymm y x (hy.2 x hx.1) (hx.2 y hy.1))

/-- On a finite world set `X`, any strongly centered family of linear orders `r` induces a
Stalnaker selection function (`IsStalnakerSelection`). -/
theorem preorderSelection_isStalnakerSelection {X : Type*} [Finite X] {r : X → X → X → Prop}
    [∀ w, Std.Total (r w)] [∀ w, IsTrans X (r w)] [∀ w, Std.Antisymm (r w)]
    (hc : IsStronglyCenteredPreorder r) : IsStalnakerSelection (preorderSelection r) :=
  ⟨preorderSelection_isIdentitySelection r, preorderSelection_isWellOrderedSelection r,
    preorderSelection_isNestedSelection r, preorderSelection_isCenteredSelection hc,
    preorderSelection_isUniqueSelection r⟩

end PreferentialPreorders

/-! ### Non-degenerate concrete witnesses on `Set Bool` and `Set (Fin 3)` -/

private def pullbackNatPreorder {X : Type*} (key : X → X → ℕ) (w x y : X) : Prop :=
  key w x ≤ key w y
private instance instTotalPullbackNatPreorder {X : Type*} (key : X → X → ℕ) (w : X) :
    Std.Total (pullbackNatPreorder key w) where total x y := Nat.le_total (key w x) (key w y)
private instance instIsTransPullbackNatPreorder {X : Type*} (key : X → X → ℕ) (w : X) :
    IsTrans X (pullbackNatPreorder key w) where trans _ _ _ := Nat.le_trans

private lemma isStronglyCentered_pullbackNatPreorder {X : Type*} (key : X → X → ℕ)
    (h0 : ∀ w y : X, key w y = 0 ↔ y = w) :
    IsStronglyCenteredPreorder (pullbackNatPreorder key) := by
  intro w y
  refine ⟨?_, fun hyw ↦ ?_⟩
  · change key w w ≤ key w y; rw [(h0 w w).mpr rfl]; exact Nat.zero_le _
  · change key w y ≤ key w w at hyw; rw [(h0 w w).mpr rfl, Nat.le_zero] at hyw
    exact (h0 w y).mp hyw

private def stalnakerKeyBool (w x : Bool) : ℕ := if x = w then 0 else 1
private instance instAntisymmStalnakerKeyBool (w : Bool) :
    Std.Antisymm (pullbackNatPreorder stalnakerKeyBool w) where
  antisymm x y hxy hyx := by
    have heq : stalnakerKeyBool w x = stalnakerKeyBool w y := Nat.le_antisymm hxy hyx
    revert heq; cases w <;> cases x <;> cases y <;> simp [stalnakerKeyBool]

/-- Concrete Stalnaker selection function on the four-element Boolean algebra `Set Bool` induced by
the strongly centered two-world closeness order. -/
noncomputable def stalnakerWitnessBool : SelectionFunction (Set Bool) :=
  preorderSelection (pullbackNatPreorder stalnakerKeyBool)

/-- Definitional unfolding of `stalnakerWitnessBool`. -/
theorem stalnakerWitnessBool_def :
    stalnakerWitnessBool =
      preorderSelection fun w x y : Bool ↦
        (if x = w then (0 : ℕ) else 1) ≤ (if y = w then 0 else 1) :=
  by rfl

/-- `stalnakerWitnessBool` satisfies `IsStalnakerSelection`, `IsNormalSelection`, and
`IsEmptySelection`. -/
theorem stalnakerWitnessBool_isStalnakerSelection :
    IsStalnakerSelection stalnakerWitnessBool ∧
      IsNormalSelection stalnakerWitnessBool ∧ IsEmptySelection stalnakerWitnessBool := by
  have hc : IsStronglyCenteredPreorder (pullbackNatPreorder stalnakerKeyBool) :=
    isStronglyCentered_pullbackNatPreorder stalnakerKeyBool fun w y ↦ by
      cases w <;> cases y <;> simp [stalnakerKeyBool]
  exact ⟨preorderSelection_isStalnakerSelection hc, preorderSelection_isNormalSelection _,
    preorderSelection_isEmptySelection _⟩

/-- Concrete counterexample on `Set Bool`: `stalnakerWitnessBool` satisfies `IsStalnakerSelection`,
`IsNormalSelection`, and `IsEmptySelection`, yet violates the global metalevel `Prop`-disjunction
reading of the nesting display. -/
theorem nesting_prop_disjunction_counterexample :
    IsStalnakerSelection stalnakerWitnessBool ∧
    IsNormalSelection stalnakerWitnessBool ∧
    IsEmptySelection stalnakerWitnessBool ∧
    ¬ ∀ a b c : Set Bool,
      selCond stalnakerWitnessBool (a ⊔ b) a = ⊤ ∨
        selCond stalnakerWitnessBool (a ⊔ b) b = ⊤ ∨
        selCond stalnakerWitnessBool (a ⊔ b) c =
          selCond stalnakerWitnessBool a c ⊓ selCond stalnakerWitnessBool b c := by
  obtain ⟨hstal, hnorm, hemp⟩ := stalnakerWitnessBool_isStalnakerSelection
  have hne : setSingletonAtomEquiv Bool true ≠ setSingletonAtomEquiv Bool false :=
    (setSingletonAtomEquiv Bool).injective.ne (by decide)
  exact ⟨hstal, hnorm, hemp,
    not_forall_selCond_prop_disjunction_of_exists_ne_atom hne
      hstal.isCounterfactualSelection.isIdentitySelection hnorm
      hstal.isCounterfactualSelection.isCenteredSelection⟩

private def stalnakerKeyFin3 (w x : Fin 3) : ℕ := if x = w then 0 else x.1 + 1
private instance instAntisymmStalnakerKeyFin3 (w : Fin 3) :
    Std.Antisymm (pullbackNatPreorder stalnakerKeyFin3 w) where
  antisymm x y hxy hyx := by
    have heq : stalnakerKeyFin3 w x = stalnakerKeyFin3 w y := Nat.le_antisymm hxy hyx
    by_cases hxw : x = w
    · subst hxw
      by_cases hyx2 : y = x
      · exact hyx2.symm
      · simp [stalnakerKeyFin3, hyx2] at heq
    · by_cases hyw : y = w
      · subst hyw; simp [stalnakerKeyFin3, hxw] at heq
      · simp only [stalnakerKeyFin3, hxw, hyw, ↓reduceIte] at heq
        exact Fin.ext (Nat.succ.inj heq)

/-- Concrete Stalnaker selection function on the eight-element Boolean algebra `Set (Fin 3)` (three
atoms), induced by a strongly centered linear closeness order at each world. -/
noncomputable def stalnakerWitnessFin3 : SelectionFunction (Set (Fin 3)) :=
  preorderSelection (pullbackNatPreorder stalnakerKeyFin3)

/-- Definitional unfolding of `stalnakerWitnessFin3`. -/
theorem stalnakerWitnessFin3_def :
    stalnakerWitnessFin3 =
      preorderSelection fun w x y : Fin 3 ↦
        (if x = w then 0 else x.1 + 1) ≤ (if y = w then 0 else y.1 + 1) :=
  by rfl

/-- `stalnakerWitnessFin3` satisfies `IsStalnakerSelection`, `IsNormalSelection`, and
`IsEmptySelection` on `Set (Fin 3)`. -/
theorem stalnakerWitnessFin3_isStalnakerSelection :
    IsStalnakerSelection stalnakerWitnessFin3 ∧
      IsNormalSelection stalnakerWitnessFin3 ∧ IsEmptySelection stalnakerWitnessFin3 := by
  have hc : IsStronglyCenteredPreorder (pullbackNatPreorder stalnakerKeyFin3) :=
    isStronglyCentered_pullbackNatPreorder stalnakerKeyFin3 fun w y ↦ by
      by_cases hyw : y = w <;> simp [stalnakerKeyFin3, hyw]
  exact ⟨preorderSelection_isStalnakerSelection hc, preorderSelection_isNormalSelection _,
    preorderSelection_isEmptySelection _⟩

private def flatShellKeyFin3 (w x : Fin 3) : ℕ := if x = w then 0 else 1
private lemma isStronglyCentered_flatShellKeyFin3 :
    IsStronglyCenteredPreorder (pullbackNatPreorder flatShellKeyFin3) :=
  isStronglyCentered_pullbackNatPreorder flatShellKeyFin3 fun w y ↦ by
    by_cases hyw : y = w <;> simp [flatShellKeyFin3, hyw]

/-- Concrete Lewis counterfactual selection function on `Set (Fin 3)` in which all distinct worlds
are equally close to `w`, violating Stalnaker uniqueness. -/
noncomputable def counterfactualNotUniqueWitnessFin3 : SelectionFunction (Set (Fin 3)) :=
  preorderSelection (pullbackNatPreorder flatShellKeyFin3)

/-- Definitional unfolding of `counterfactualNotUniqueWitnessFin3`. -/
theorem counterfactualNotUniqueWitnessFin3_def :
    counterfactualNotUniqueWitnessFin3 =
      preorderSelection fun w x y : Fin 3 ↦
        (if x = w then (0 : ℕ) else 1) ≤ (if y = w then 0 else 1) :=
  by rfl

/-- `counterfactualNotUniqueWitnessFin3` on `{1, 2}` from world `0` selects `{1, 2}`, while
selecting `{1}` from world `1` and `{2}` from world `2`. -/
theorem counterfactualNotUniqueWitnessFin3_apply_pair :
    counterfactualNotUniqueWitnessFin3 ({1, 2} : Set (Fin 3))
      (setSingletonAtomEquiv (Fin 3) 0) = {1, 2} ∧
    counterfactualNotUniqueWitnessFin3 ({1, 2} : Set (Fin 3))
      (setSingletonAtomEquiv (Fin 3) 1) = {1} ∧
    counterfactualNotUniqueWitnessFin3 ({1, 2} : Set (Fin 3))
      (setSingletonAtomEquiv (Fin 3) 2) = {2} := by
  have hcent := preorderSelection_isCenteredSelection isStronglyCentered_flatShellKeyFin3
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [counterfactualNotUniqueWitnessFin3_def, mem_preorderSelection_iff,
      Equiv.symm_apply_apply]
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun y hy _ ↦ ?_⟩⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · exact hcent {1, 2} (setSingletonAtomEquiv (Fin 3) 1) (by simp)
  · exact hcent {1, 2} (setSingletonAtomEquiv (Fin 3) 2) (by simp)

/-- `counterfactualNotUniqueWitnessFin3` satisfies `IsCounterfactualSelection`,
`IsNormalSelection`, and `IsEmptySelection` on `Set (Fin 3)`, while strictly failing
`IsUniqueSelection` (and hence failing `IsStalnakerSelection`). -/
theorem counterfactualNotUniqueWitnessFin3_isCounterfactual_not_unique :
    IsCounterfactualSelection counterfactualNotUniqueWitnessFin3 ∧
    IsNormalSelection counterfactualNotUniqueWitnessFin3 ∧
    IsEmptySelection counterfactualNotUniqueWitnessFin3 ∧
    ¬ IsUniqueSelection counterfactualNotUniqueWitnessFin3 ∧
    ¬ IsStalnakerSelection counterfactualNotUniqueWitnessFin3 := by
  have hnu : ¬ IsUniqueSelection counterfactualNotUniqueWitnessFin3 := by
    rw [isUniqueSelection_iff_eq_bot_or_isAtom]
    intro hu
    have hpair := counterfactualNotUniqueWitnessFin3_apply_pair.1
    rcases hu {1, 2} (setSingletonAtomEquiv (Fin 3) 0) with hbot | hatom
    · rw [hpair] at hbot; exact (Set.insert_nonempty 1 {2}).ne_empty hbot
    · rw [hpair, isAtom_set_iff] at hatom
      obtain ⟨z, hz⟩ := hatom
      have h1 : (1 : Fin 3) = z := Set.mem_singleton_iff.mp (hz ▸ Set.mem_insert 1 {2})
      have h2 : (2 : Fin 3) = z :=
        Set.mem_singleton_iff.mp (hz ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton 2))
      exact absurd (h1.trans h2.symm) (by decide)
  exact ⟨preorderSelection_isCounterfactualSelection isStronglyCentered_flatShellKeyFin3,
    preorderSelection_isNormalSelection _, preorderSelection_isEmptySelection _, hnu,
    fun hstal ↦ hnu hstal.isUniqueSelection⟩

end Papers.arxiv_2511_22377
end
