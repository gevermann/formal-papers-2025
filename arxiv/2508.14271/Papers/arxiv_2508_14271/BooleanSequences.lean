module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.SequencesSetsBool

/-!
# Boolean Sequences (`𝕃`, `𝕃₁`, `𝕃₂`, and `(is a b) ≅ 𝕃`)

This module formalizes Section 14.1 (*Boolean Sequences*, Figure 7, Table 2, and `(is a b) ≅ 𝕃`)
of Saul Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Short Boolean sequences `𝕃₁` (Figure 7)**: `L1Elem` (`{0, T, F}` with `Monoid L1Elem`),
  `L1Endo` with semiring equivalence `l1EndoEquivEndo` (`l1EndoEquivEndo_preserves`), all
  Figure 7 class predicates (`isL1Idempotent` through `isL1Identity`, linked to `Endo` via
  `l1Endo_predicates_iff_endo`), all 9 exact counts (`l1_figure7_counts`), all 6 class inclusions
  (`l1_figure7_inclusions`), multiplicative and additive closure of positive and inner
  endomorphisms (`l1_positive_subsemiring`), and failure of `IsDataSubsemiring` for positive
  endomorphisms because neither `0` nor `1` is positive (`l1_positive_not_dataSubsemiring`).
- **Length-2 Boolean sequences `𝕃₂` (Table 2)**: `L2Elem` with `Monoid L2Elem`, `7^7 = 823,543`
  endomorphisms (`l2_card_and_endo_card`), `l2ColonCount` and all 8 inner endomorphisms
  `l2Always`..`l2Never` (`l2_table2`), non-homomorphism and non-centrality under `l2AtomNot`
  (`l2_inner_not_homomorphism`), and position-swap invariance under `l2PosSwap`
  (`l2_inner_pos_swap_comm`).
- **Isomorphism `(is a b) ≅ 𝕃`**: `isABDataOp` and `seqBoolDataOp` on `FreeMonoid Coda`
  (`isSpace_isABDataOp`, `isSpace_seqBoolDataOp`), explicit space isomorphism
  `isABSpaceIsoBoolSeq : SpaceIso (isABDataOp a b) (seqBoolDataOp bTag)` for `a ≠ b`, and
  carrier monoid isomorphism `isABCarrierEquivSeqBool` identifying `SpaceCarrier (isABDataOp a b)`
  with `SpaceCarrier (seqSpaceOp boolDataOp)`.

## Formalization notes

- In Section 14.1 (`space.tex`, line 902), the Figure 7 caption describes the 8 positive
  endomorphisms of `𝕃₁` as a subsemiring; while they are closed under both composition and space
  addition (`l1_positive_subsemiring`), neither `0` (`000`) nor `1` (`0TF`) is positive, so they
  do not form an `IsDataSubsemiring` in the sense of Definition 4
  (`l1_positive_not_dataSubsemiring`).
- In Section 14.1 (`space.tex`, line 913), none of the eight inner endomorphisms of `𝕃₂` in
  Table 2 is a homomorphism or central in `Endo 𝕃₂` (each outputs a single `b`-atom, so none
  preserves `L2Elem.mul` or commutes with the `b`-atom negation automorphism `l2AtomNot`; see
  `l2_inner_not_homomorphism`), though all eight depend solely on `l2ColonCount` and commute with
  the position-swap involution `TF ↔ FT` (`l2_inner_pos_swap_comm`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

open scoped Papers.arxiv_2508_14271

/-! ### Section 14.1: Boolean Sequences `𝕃₁` (Figure 7) and `𝕃₂` (Table 2) -/

/-- The three data elements `{0, T, F}` of `𝕃₁ = 𝕃 · first · 𝕃`. -/
inductive L1Elem : Type
  | zero : L1Elem
  | T : L1Elem
  | F : L1Elem
  deriving DecidableEq, Repr

namespace L1Elem

/-- Finite type instance on `L1Elem`. -/
instance instFintype : Fintype L1Elem where
  elems := {.zero, .T, .F}
  complete x := by cases x <;> decide

/-- Space operation `first (x ++ y)` on `𝕃₁`: `0` is the neutral element and `T, F` are left
absorbing. -/
def add : L1Elem → L1Elem → L1Elem
  | .zero, y => y
  | .T, _ => .T
  | .F, _ => .F

/-- Monoid structure on `L1Elem` with neutral element `0` and multiplication `L1Elem.add`. -/
instance instMonoid : Monoid L1Elem where
  mul := add
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .zero
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

end L1Elem

/-- Endomorphisms of `𝕃₁` represented by their 3-letter value table `(f 0, f T, f F)` on
`{0, T, F}`. -/
structure L1Endo where
  /-- Value on `0`. -/
  f0 : L1Elem
  /-- Value on `T`. -/
  fT : L1Elem
  /-- Value on `F`. -/
  fF : L1Elem
  deriving DecidableEq, Repr

namespace L1Endo

/-- Evaluation of an `L1Endo` on `L1Elem`. -/
def eval (f : L1Endo) : L1Elem → L1Elem
  | .zero => f.f0
  | .T => f.fT
  | .F => f.fF

/-- Identity endomorphism `0TF` of `𝕃₁`. -/
def one : L1Endo := ⟨.zero, .T, .F⟩

/-- Zero endomorphism `000` of `𝕃₁`. -/
def zero : L1Endo := ⟨.zero, .zero, .zero⟩

/-- Composition product `f · g` of `𝕃₁` endomorphisms. -/
def mul (f g : L1Endo) : L1Endo := ⟨f.eval g.f0, f.eval g.fT, f.eval g.fF⟩

/-- Space addition `f ⊕ g` of `𝕃₁` endomorphisms. -/
def add (f g : L1Endo) : L1Endo := ⟨f.f0.add g.f0, f.fT.add g.fT, f.fF.add g.fF⟩

/-- Finite type instance on `L1Endo` transferred from `L1Elem × L1Elem × L1Elem`. -/
instance instFintype : Fintype L1Endo :=
  Fintype.ofEquiv (L1Elem × L1Elem × L1Elem)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun f => ⟨f.f0, f.fT, f.fF⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

end L1Endo

/-- Explicit equivalence between `L1Endo` and all functions `L1Elem → L1Elem`. -/
def l1EndoEquiv : L1Endo ≃ (L1Elem → L1Elem) where
  toFun := L1Endo.eval
  invFun f := ⟨f .zero, f .T, f .F⟩
  left_inv f := by cases f; rfl
  right_inv f := by ext x; cases x <;> rfl

/-- Semiring equivalence identifying `L1Endo` with `Endo (DataOp.pass : DataOp L1Elem)`. -/
def l1EndoEquivEndo : L1Endo ≃ Endo (DataOp.pass : DataOp L1Elem) :=
  l1EndoEquiv.trans passEndoEquivDataOp.symm

/-- `l1EndoEquivEndo` preserves `1`, `0`, `*`, and `Endo.add`. -/
theorem l1EndoEquivEndo_preserves :
    let hL1 : IsSpace (DataOp.pass : DataOp L1Elem) := (isSpace_pass_null_const (1 : L1Elem)).1
    l1EndoEquivEndo L1Endo.one = Endo.one hL1 ∧
      l1EndoEquivEndo L1Endo.zero = Endo.zero hL1 ∧
      (∀ f g : L1Endo,
        l1EndoEquivEndo (f.mul g) = l1EndoEquivEndo f * l1EndoEquivEndo g) ∧
      (∀ f g : L1Endo,
        l1EndoEquivEndo (f.add g) =
          Endo.add hL1 (l1EndoEquivEndo f) (l1EndoEquivEndo g)) :=
  ⟨Endo.ext_apply fun x => by cases x <;> rfl,
   Endo.ext_apply fun x => by cases x <;> rfl,
   fun _ _ => Endo.ext_apply fun x => by cases x <;> rfl,
   fun _ _ => Endo.ext_apply fun x => by cases x <;> rfl⟩

/-- Predicate for idempotent endomorphisms of `𝕃₁` (`f · f = f`). -/
def isL1Idempotent (f : L1Endo) : Bool :=
  decide (∀ x : L1Elem, f.eval (f.eval x) = f.eval x)

/-- Predicate for positive endomorphisms of `𝕃₁` (`∀ x, f x ≠ 0`). -/
def isL1Positive (f : L1Endo) : Bool :=
  decide (∀ x : L1Elem, f.eval x ≠ .zero)

/-- Predicate for unit (invertible/bijective) endomorphisms of `𝕃₁`. -/
def isL1Unit (f : L1Endo) : Bool :=
  decide (∀ y : L1Elem, ∃ x : L1Elem, f.eval x = y)

/-- Predicate for subspace endomorphisms of `𝕃₁` (`f · f = f` and `f(x + y) = f(f x + f y)`). -/
def isL1Space (f : L1Endo) : Bool :=
  decide ((∀ x : L1Elem, f.eval (f.eval x) = f.eval x) ∧
    ∀ x y : L1Elem, f.eval (x.add y) = f.eval ((f.eval x).add (f.eval y)))

/-- Predicate for involution endomorphisms of `𝕃₁` (`f · f = 1`). -/
def isL1Involution (f : L1Endo) : Bool :=
  decide (∀ x : L1Elem, f.eval (f.eval x) = x)

/-- Predicate for inner endomorphisms of `𝕃₁` (`𝕃₁ · (put b) · X · (get b) · 𝕃₁`), which return a
single `b`-atom (`f x ≠ 0`) and depend only on the extracted `(:)` content (`f 0 = f T`). -/
def isL1Inner (f : L1Endo) : Bool :=
  decide (f.f0 = f.fT ∧ ∀ x : L1Elem, f.eval x ≠ .zero)

/-- Predicate for constant endomorphisms of `𝕃₁` (`∃ c, ∀ x, f x = c`). -/
def isL1Constant (f : L1Endo) : Bool :=
  decide (∃ c : L1Elem, ∀ x : L1Elem, f.eval x = c)

/-- Predicate for the identity endomorphism of `𝕃₁` (`∀ x, f x = x`). -/
def isL1Identity (f : L1Endo) : Bool :=
  decide (∀ x : L1Elem, f.eval x = x)

/-- Each decidable Figure 7 predicate on `L1Endo` agrees with the corresponding Section 5–6.2
`DataOp`/`Endo` predicate via `l1EndoEquivEndo`. -/
theorem l1Endo_predicates_iff_endo (f : L1Endo) :
    let hL1 : IsSpace (DataOp.pass : DataOp L1Elem) := (isSpace_pass_null_const (1 : L1Elem)).1
    let e : Endo (DataOp.pass : DataOp L1Elem) := l1EndoEquivEndo f
    (isL1Idempotent f = true ↔ DataOp.IsIdempotent e.op) ∧
      (isL1Unit f = true ↔ Endo.IsUnitEndo hL1 e) ∧
      (isL1Space f = true ↔ Endo.IsSubspace e) ∧
      (isL1Involution f = true ↔ DataOp.IsInvolution e.op) ∧
      (isL1Constant f = true ↔ Endo.IsConstant hL1 e) ∧
      (isL1Identity f = true ↔ e = Endo.one hL1) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [isL1Idempotent, decide_eq_true_eq]
    exact ⟨fun h => DataOp.ext h, fun h x => congrFun h x⟩
  · simp only [isL1Unit, decide_eq_true_eq]
    have hbij : Function.Surjective f.eval ↔ Function.Bijective f.eval :=
      ⟨fun hs => ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, fun hb => hb.2⟩
    exact hbij.trans (pass_isUnitEndo_iff_bijective f.eval).symm
  · simp only [isL1Space, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => (isSpace_iff_idempotent_and_eq5 _).mpr ⟨DataOp.ext h1, h2⟩,
      fun h => let ⟨h1, h2⟩ := (isSpace_iff_idempotent_and_eq5 _).mp h
        ⟨fun x => congrFun h1 x, h2⟩⟩
  · simp only [isL1Involution, decide_eq_true_eq]
    exact ⟨fun h => DataOp.ext h, fun h x => congrFun h x⟩
  · simp only [isL1Constant, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc⟩
      exact Endo.ext_apply fun x => (hc .zero).trans (hc x).symm
    · intro h
      exact ⟨f.eval .zero, fun x => (congrFun (congrArg Endo.op h) x).symm⟩
  · simp only [isL1Identity, decide_eq_true_eq]
    exact ⟨fun h => Endo.ext_apply h, fun h x => congrFun (congrArg Endo.op h) x⟩

/-- Exact verification of all 9 endomorphism class counts for `𝕃₁`:
27 Morphisms, 10 Idempotents, 8 Positive, 6 Units, 6 Spaces, 4 Involutions, 4 Inner, 3 Constants,
and 1 Identity. -/
theorem l1_figure7_counts :
    Fintype.card L1Endo = 27 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Idempotent f)).card = 10 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Positive f)).card = 8 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Unit f)).card = 6 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Space f)).card = 6 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Involution f)).card = 4 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Inner f)).card = 4 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Constant f)).card = 3 ∧
      (Finset.univ.filter (fun f : L1Endo => isL1Identity f)).card = 1 := by
  decide

/-- Verification of all 6 class inclusion relations for `𝕃₁`:
`Identity ⊆ Space`, `Identity ⊆ Involution`, `Constant ⊆ Space`, `Space ⊆ Idempotent`,
`Involution ⊆ Unit`, and `Inner ⊆ Positive`. -/
theorem l1_figure7_inclusions (f : L1Endo) :
    (isL1Identity f → isL1Space f) ∧
      (isL1Identity f → isL1Involution f) ∧
      (isL1Constant f → isL1Space f) ∧
      (isL1Space f → isL1Idempotent f) ∧
      (isL1Involution f → isL1Unit f) ∧
      (isL1Inner f → isL1Positive f) := by
  revert f
  decide

/-- The 8 positive endomorphisms of `𝕃₁` (`isL1Positive`) are closed under both composition
`(f · g) x = f (g x)` and space addition `(f ⊕ g) x = f x + g x`, forming a non-unital subsemiring
(closed under both operations, containing the 4 inner endomorphisms `isL1Inner`). -/
theorem l1_positive_subsemiring (f g : L1Endo) :
    (isL1Positive f → isL1Positive g →
      isL1Positive ⟨f.eval g.f0, f.eval g.fT, f.eval g.fF⟩ ∧
        isL1Positive ⟨f.f0.add g.f0, f.fT.add g.fT, f.fF.add g.fF⟩) ∧
      (isL1Inner f → isL1Inner g →
        isL1Inner ⟨f.eval g.f0, f.eval g.fT, f.eval g.fF⟩ ∧
          isL1Inner ⟨f.f0.add g.f0, f.fT.add g.fT, f.fF.add g.fF⟩) := by
  revert f g
  decide

/-- Neither `0` (`000`) nor `1` (`0TF`) is a positive endomorphism of `𝕃₁`, so the positive
endomorphisms do not form an `IsDataSubsemiring` of `Endo 𝕃₁` (which requires `0` and `1`
membership), clarifying the Figure 7 caption in Section 14.1. -/
theorem l1_positive_not_dataSubsemiring :
    ¬ isL1Positive L1Endo.zero ∧ ¬ isL1Positive L1Endo.one ∧
      ¬ @IsDataSubsemiring (Endo (DataOp.pass : DataOp L1Elem))
          (Endo.dataSemiring (isSpace_pass_null_const (1 : L1Elem)).1)
          {f | isL1Positive (l1EndoEquivEndo.symm f) = true} := by
  have h0 : ¬ isL1Positive L1Endo.zero := by decide
  have h1 : ¬ isL1Positive L1Endo.one := by decide
  refine ⟨h0, h1, fun hSub => ?_⟩
  rcases hSub with ⟨hmem, _, _, _⟩
  change isL1Positive (l1EndoEquivEndo.symm
    (Endo.zero (isSpace_pass_null_const (1 : L1Elem)).1)) = true at hmem
  rw [← l1EndoEquivEndo_preserves.2.1, Equiv.symm_apply_apply] at hmem
  exact h0 hmem

/-- The seven data elements `{0, T, F, TT, TF, FT, FF}` of `𝕃₂ = 𝕃 · (first 2) · 𝕃`. -/
inductive L2Elem : Type
  | zero : L2Elem
  | T : L2Elem
  | F : L2Elem
  | TT : L2Elem
  | TF : L2Elem
  | FT : L2Elem
  | FF : L2Elem
  deriving DecidableEq, Repr

namespace L2Elem

/-- Finite type instance on `L2Elem`. -/
instance instFintype : Fintype L2Elem where
  elems := {.zero, .T, .F, .TT, .TF, .FT, .FF}
  complete x := by cases x <;> decide

/-- Space multiplication on `L2Elem`: concatenation of `{T, F}`-sequences truncated to length
at most `2`, with `zero` as neutral element. -/
def mul : L2Elem → L2Elem → L2Elem
  | .zero, y => y
  | .T, .zero => .T
  | .T, .T | .T, .TT | .T, .TF => .TT
  | .T, .F | .T, .FT | .T, .FF => .TF
  | .F, .zero => .F
  | .F, .T | .F, .TT | .F, .TF => .FT
  | .F, .F | .F, .FT | .F, .FF => .FF
  | .TT, _ => .TT
  | .TF, _ => .TF
  | .FT, _ => .FT
  | .FF, _ => .FF

/-- Monoid structure on `L2Elem` with neutral element `zero` and truncated concatenation `mul`. -/
instance instMonoid : Monoid L2Elem where
  mul := mul
  mul_assoc a b c := by revert a b c; decide
  one := .zero
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

end L2Elem

/-- `𝕃₂` has 7 data elements and `7^7 = 823,543` endomorphisms. -/
theorem l2_card_and_endo_card :
    Fintype.card L2Elem = 7 ∧
      Fintype.card (L2Elem → L2Elem) = 823543 :=
  ⟨by decide, by rw [Fintype.card_fun]; decide⟩

/-- Number of `(:)` atoms contained in the `b`-atoms of an element of `𝕃₂`. -/
def l2ColonCount : L2Elem → ℕ
  | .zero => 0
  | .T => 0
  | .F => 1
  | .TT => 0
  | .TF => 1
  | .FT => 1
  | .FF => 2

/-- Inner endomorphism `e₁` (`always` / `TRUE`) of `𝕃₂`: always returns `T`. -/
def l2Always (_ : L2Elem) : L2Elem := .T

/-- Inner endomorphism `e₂` (`any` / `OR`) of `𝕃₂`: returns `T` iff `l2ColonCount x < 2`. -/
def l2Any (x : L2Elem) : L2Elem :=
  if l2ColonCount x < 2 then .T else .F

/-- Inner endomorphism `e₃` (`even` / `XNOR`) of `𝕃₂`: returns `T` iff `l2ColonCount x` is even. -/
def l2Even (x : L2Elem) : L2Elem :=
  if l2ColonCount x % 2 = 0 then .T else .F

/-- Inner endomorphism `e₄` (`all` / `AND`) of `𝕃₂`: returns `T` iff `l2ColonCount x = 0`. -/
def l2All (x : L2Elem) : L2Elem :=
  if l2ColonCount x = 0 then .T else .F

/-- Inner endomorphism `e₅` (`notall` / `NAND`) of `𝕃₂`: returns `T` iff `0 < l2ColonCount x`. -/
def l2Notall (x : L2Elem) : L2Elem :=
  if 0 < l2ColonCount x then .T else .F

/-- Inner endomorphism `e₆` (`odd` / `XOR`) of `𝕃₂`: returns `T` iff `l2ColonCount x` is odd. -/
def l2Odd (x : L2Elem) : L2Elem :=
  if l2ColonCount x % 2 = 1 then .T else .F

/-- Inner endomorphism `e₇` (`none` / `NOR`) of `𝕃₂`: returns `T` iff `l2ColonCount x = 2`. -/
def l2None (x : L2Elem) : L2Elem :=
  if l2ColonCount x = 2 then .T else .F

/-- Inner endomorphism `e₈` (`never` / `FALSE`) of `𝕃₂`: always returns `F`. -/
def l2Never (_ : L2Elem) : L2Elem := .F

/-- Complete verification of the values of the eight inner morphisms `e₁, ..., e₈` and the `(:)`
count across all seven inputs `[0, T, F, TT, TF, FT, FF]` of `𝕃₂`. -/
theorem l2_table2 :
    let inputs : List L2Elem := [.zero, .T, .F, .TT, .TF, .FT, .FF]
    inputs.map l2Always = [.T, .T, .T, .T, .T, .T, .T] ∧
      inputs.map l2Any    = [.T, .T, .T, .T, .T, .T, .F] ∧
      inputs.map l2Even   = [.T, .T, .F, .T, .F, .F, .T] ∧
      inputs.map l2All    = [.T, .T, .F, .T, .F, .F, .F] ∧
      inputs.map l2Notall = [.F, .F, .T, .F, .T, .T, .T] ∧
      inputs.map l2Odd    = [.F, .F, .T, .F, .T, .T, .F] ∧
      inputs.map l2None   = [.F, .F, .F, .F, .F, .F, .T] ∧
      inputs.map l2Never  = [.F, .F, .F, .F, .F, .F, .F] ∧
      inputs.map l2ColonCount = [0, 0, 1, 0, 1, 1, 2] := by
  decide

/-- The `b`-atom negation bijection on `L2Elem` (`0 ↦ 0`, `T ↔ F`, `TT ↔ FF`, `TF ↔ FT`), which is
an involutive monoid automorphism (and unit endomorphism) of `𝕃₂`. -/
def l2AtomNot : L2Elem → L2Elem
  | .zero => .zero
  | .T => .F
  | .F => .T
  | .TT => .FF
  | .TF => .FT
  | .FT => .TF
  | .FF => .TT

/-- The position-swap involution on `L2Elem` swapping `TF ↔ FT` and fixing all other elements. -/
def l2PosSwap : L2Elem → L2Elem
  | .TF => .FT
  | .FT => .TF
  | x => x

/-- The list of all eight Table 2 inner endomorphisms of `𝕃₂`. -/
def l2InnerOps : List (L2Elem → L2Elem) :=
  [l2Always, l2Any, l2Even, l2All, l2Notall, l2Odd, l2None, l2Never]

/-- None of the eight Table 2 inner endomorphisms of `𝕃₂` preserves `L2Elem.mul` (hence none is a
homomorphism `Endo.IsHom`) or commutes with the `b`-atom negation automorphism `l2AtomNot` (hence
none is central `Endo.IsCentral`), clarifying Section 14.1 of the paper. -/
theorem l2_inner_not_homomorphism :
    let hL2 : IsSpace (DataOp.pass : DataOp L2Elem) := (isSpace_pass_null_const (1 : L2Elem)).1
    (∀ x y : L2Elem, l2AtomNot (x * y) = l2AtomNot x * l2AtomNot y) ∧
      (∀ x : L2Elem, l2AtomNot (l2AtomNot x) = x) ∧
      Endo.IsUnitEndo hL2 (passEndo l2AtomNot) ∧
      ∀ f ∈ l2InnerOps,
        ¬ (∀ x y : L2Elem, f (x * y) = f x * f y) ∧
          ¬ Endo.IsHom hL2 (passEndo f) ∧
          ¬ (∀ x : L2Elem, f (l2AtomNot x) = l2AtomNot (f x)) ∧
          ¬ Endo.IsCentral hL2 (passEndo f) := by
  dsimp
  have hAut : ∀ x y : L2Elem, l2AtomNot (x * y) = l2AtomNot x * l2AtomNot y := by decide
  have hInv : ∀ x : L2Elem, l2AtomNot (l2AtomNot x) = x := by decide
  have hUnit : Endo.IsUnitEndo (isSpace_pass_null_const (1 : L2Elem)).1 (passEndo l2AtomNot) :=
    ⟨passEndo l2AtomNot, Endo.ext_apply hInv, Endo.ext_apply hInv⟩
  refine ⟨hAut, hInv, hUnit, fun f hf => ?_⟩
  have hTF : f .zero = .T ∨ f .zero = .F := by
    simp only [l2InnerOps, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hNotMul : ¬ (∀ x y : L2Elem, f (x * y) = f x * f y) := fun hmul => by
    have h0 := hmul .zero .zero
    change f .zero = f .zero * f .zero at h0
    rcases hTF with h | h <;> rw [h] at h0 <;> cases h0
  have hNotHom : ¬ Endo.IsHom (isSpace_pass_null_const (1 : L2Elem)).1 (passEndo f) := fun h =>
    hNotMul (((pass_space_properties (D := L2Elem)).2.2.2.2.2.1 f).mp h)
  have hNotComm : ¬ (∀ x : L2Elem, f (l2AtomNot x) = l2AtomNot (f x)) := fun hcomm => by
    have h0 := hcomm .zero
    change f .zero = l2AtomNot (f .zero) at h0
    rcases hTF with h | h <;> rw [h] at h0 <;> cases h0
  have hNotCent : ¬ Endo.IsCentral (isSpace_pass_null_const (1 : L2Elem)).1 (passEndo f) :=
    fun hC => hNotComm (fun x => congrFun (congrArg Endo.op (hC (passEndo l2AtomNot) hUnit)) x)
  exact ⟨hNotMul, hNotHom, hNotComm, hNotCent⟩

/-- All eight Table 2 inner endomorphisms of `𝕃₂` commute with the position-swap involution
`l2PosSwap` (`TF ↔ FT`) and depend only on `l2ColonCount`. -/
theorem l2_inner_pos_swap_comm :
    (∀ x : L2Elem, l2PosSwap (l2PosSwap x) = x) ∧
      ∀ f ∈ l2InnerOps,
        (∀ x : L2Elem, f (l2PosSwap x) = l2PosSwap (f x)) ∧
          (∀ x y : L2Elem, l2ColonCount x = l2ColonCount y → f x = f y) := by
  refine ⟨by decide, fun f hf => ?_⟩
  simp only [l2InnerOps, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ### Section 14.1: Isomorphism `(is a b) ≅ 𝕃` -/

/-- The two-atom filter space operator `is a b` on `FreeMonoid Coda`. -/
def isABDataOp (a b : Coda) : DataOp (FreeMonoid Coda) := fun X =>
  FreeMonoid.ofList (isOp [a, b] X.toList)

/-- The Boolean-sequence space operator `𝕃 = (Seq b : bool)` on `FreeMonoid Coda`, mapping each
coda `Coda.mk [bTag] X` to `[Coda.mk [bTag] (if X.isEmpty then [] else [colonCoda])]` and dropping
codas whose left component differs from `[bTag]`. -/
def seqBoolDataOp (bTag : Coda) : DataOp (FreeMonoid Coda) := fun X =>
  FreeMonoid.ofList <|
    X.toList.flatMap fun c =>
      if c.left = [bTag] then
        [Coda.mk [bTag] (if c.right.isEmpty then [] else [colonCoda])]
      else []

private lemma isOp_eq (A B : PureData) :
    isOp A B = B.filter (fun c => decide (c ∈ A)) := rfl

private lemma boolDataOp_eval_eq (X : FreeMonoid Coda) :
    boolDataOp.eval X =
      if (FreeMonoid.toList X).isEmpty then 1 else FreeMonoid.ofList [colonCoda] := rfl

private lemma isABDataOp_distributive (a b : Coda) : DataOp.IsDistributive (isABDataOp a b) :=
  fun X Y => by
    change FreeMonoid.ofList (isOp [a, b] (X * Y).toList) =
      FreeMonoid.ofList (isOp [a, b] X.toList) * FreeMonoid.ofList (isOp [a, b] Y.toList)
    rw [FreeMonoid.toList_mul, isOp_eq, List.filter_append, ← FreeMonoid.ofList_append]
    rfl

private lemma isABDataOp_idempotent (a b : Coda) : DataOp.IsIdempotent (isABDataOp a b) :=
  DataOp.ext fun X => by
    change FreeMonoid.ofList (isOp [a, b] (isOp [a, b] X.toList)) =
      FreeMonoid.ofList (isOp [a, b] X.toList)
    simp only [isOp_eq, List.filter_filter, Bool.and_self]

/-- `isABDataOp a b` is a space on `FreeMonoid Coda`. -/
theorem isSpace_isABDataOp (a b : Coda) : IsSpace (isABDataOp a b) :=
  isSpace_of_idempotent_of_distributive (isABDataOp_idempotent a b) (isABDataOp_distributive a b)

private lemma seqBoolDataOp_distributive (bTag : Coda) :
    DataOp.IsDistributive (seqBoolDataOp bTag) := fun X Y => by
  change FreeMonoid.ofList ((X * Y).toList.flatMap _) =
    FreeMonoid.ofList (X.toList.flatMap _) * FreeMonoid.ofList (Y.toList.flatMap _)
  rw [FreeMonoid.toList_mul, List.flatMap_append, ← FreeMonoid.ofList_append]

private lemma seqBoolDataOp_idempotent (bTag : Coda) :
    DataOp.IsIdempotent (seqBoolDataOp bTag) :=
  DataOp.ext fun X => by
    let step (c : Coda) : List Coda :=
      if c.left = [bTag] then
        [Coda.mk [bTag] (if c.right.isEmpty then [] else [colonCoda])]
      else []
    change FreeMonoid.ofList ((X.toList.flatMap step).flatMap step) =
      FreeMonoid.ofList (X.toList.flatMap step)
    rw [List.flatMap_assoc]
    refine congrArg FreeMonoid.ofList (List.flatMap_congr fun c _ => ?_)
    dsimp only [step]
    split_ifs <;> simp

/-- `seqBoolDataOp bTag` is a space on `FreeMonoid Coda`. -/
theorem isSpace_seqBoolDataOp (bTag : Coda) : IsSpace (seqBoolDataOp bTag) :=
  isSpace_of_idempotent_of_distributive
    (seqBoolDataOp_idempotent bTag) (seqBoolDataOp_distributive bTag)

/-- Explicit space isomorphism `(is a b) ≅ 𝕃` between `isABDataOp a b` and `seqBoolDataOp bTag`
on `FreeMonoid Coda` for any two distinct atoms `a ≠ b` and tag `bTag`. -/
def isABSpaceIsoBoolSeq (a b bTag : Coda) (hab : a ≠ b) :
    SpaceIso (isABDataOp a b) (seqBoolDataOp bTag) :=
  let cT : Coda := Coda.mk [bTag] []
  let cF : Coda := Coda.mk [bTag] [colonCoda]
  let homOp : DataOp (FreeMonoid Coda) := fun X =>
    FreeMonoid.ofList ((isOp [a, b] X.toList).map fun c => if c = a then cT else cF)
  let invOp : DataOp (FreeMonoid Coda) := fun X =>
    FreeMonoid.ofList ((seqBoolDataOp bTag X).toList.map fun c => if c.right.isEmpty then a else b)
  have hSeqHom : ∀ X : FreeMonoid Coda, seqBoolDataOp bTag (homOp X) = homOp X := fun X => by
    let step (c : Coda) : List Coda :=
      if c.left = [bTag] then
        [Coda.mk [bTag] (if c.right.isEmpty then [] else [colonCoda])]
      else []
    change FreeMonoid.ofList
        (((isOp [a, b] X.toList).map fun c => if c = a then cT else cF).flatMap step) =
      FreeMonoid.ofList ((isOp [a, b] X.toList).map fun c => if c = a then cT else cF)
    rw [List.flatMap_map]
    refine congrArg FreeMonoid.ofList ?_
    induction isOp [a, b] X.toList with
    | nil => rfl
    | cons c l ih =>
      simp only [List.flatMap_cons, List.map_cons, ih]
      have h1 : step (if c = a then cT else cF) = [if c = a then cT else cF] := by
        split_ifs <;> simp [step, cT, cF]
      rw [h1, List.singleton_append]
  have hHomIsAB : ∀ X : FreeMonoid Coda, homOp (isABDataOp a b X) = homOp X := fun X => by
    change FreeMonoid.ofList
        ((isOp [a, b] (isOp [a, b] X.toList)).map fun c => if c = a then cT else cF) =
      FreeMonoid.ofList ((isOp [a, b] X.toList).map fun c => if c = a then cT else cF)
    simp only [isOp_eq, List.filter_filter, Bool.and_self]
  have hHomDist : ∀ X Y : FreeMonoid Coda, homOp (X * Y) = homOp X * homOp Y := fun X Y => by
    change FreeMonoid.ofList
        ((isOp [a, b] (X * Y).toList).map fun c => if c = a then cT else cF) =
      FreeMonoid.ofList ((isOp [a, b] X.toList).map fun c => if c = a then cT else cF) *
        FreeMonoid.ofList ((isOp [a, b] Y.toList).map fun c => if c = a then cT else cF)
    rw [FreeMonoid.toList_mul, isOp_eq, List.filter_append, List.map_append,
      ← FreeMonoid.ofList_append]
    rfl
  have hInvSeq : ∀ X : FreeMonoid Coda, invOp (seqBoolDataOp bTag X) = invOp X := fun X => by
    have hId : seqBoolDataOp bTag (seqBoolDataOp bTag X) = seqBoolDataOp bTag X :=
      congrFun (seqBoolDataOp_idempotent bTag) X
    change FreeMonoid.ofList
        ((seqBoolDataOp bTag (seqBoolDataOp bTag X)).toList.map
          fun c => if c.right.isEmpty then a else b) =
      FreeMonoid.ofList
        ((seqBoolDataOp bTag X).toList.map fun c => if c.right.isEmpty then a else b)
    rw [hId]
  have hIsABInv : ∀ X : FreeMonoid Coda, isABDataOp a b (invOp X) = invOp X := fun X => by
    change FreeMonoid.ofList
        (isOp [a, b] ((seqBoolDataOp bTag X).toList.map
          fun c => if c.right.isEmpty then a else b)) =
      FreeMonoid.ofList
        ((seqBoolDataOp bTag X).toList.map fun c => if c.right.isEmpty then a else b)
    refine congrArg FreeMonoid.ofList (List.filter_eq_self.mpr fun d hd => ?_)
    rw [List.mem_map] at hd
    rcases hd with ⟨c, _, rfl⟩
    split_ifs <;> simp
  have hInvDist : ∀ X Y : FreeMonoid Coda, invOp (X * Y) = invOp X * invOp Y := fun X Y => by
    have hDist := seqBoolDataOp_distributive bTag X Y
    change FreeMonoid.ofList
        ((seqBoolDataOp bTag (X * Y)).toList.map fun c => if c.right.isEmpty then a else b) =
      FreeMonoid.ofList
          ((seqBoolDataOp bTag X).toList.map fun c => if c.right.isEmpty then a else b) *
        FreeMonoid.ofList
          ((seqBoolDataOp bTag Y).toList.map fun c => if c.right.isEmpty then a else b)
    rw [hDist, FreeMonoid.toList_mul, List.map_append, ← FreeMonoid.ofList_append]
  { hom := homOp
    inv := invOp
    isHom_hom := (isHomomorphism_iff_apply (isSpace_isABDataOp a b)).mpr
      ⟨⟨DataOp.ext hHomIsAB, DataOp.ext hSeqHom⟩, fun X Y => by
        rw [hHomIsAB, hHomDist, seqBoolDataOp_distributive bTag, hSeqHom, hSeqHom]⟩
    isHom_inv := (isHomomorphism_iff_apply (isSpace_seqBoolDataOp bTag)).mpr
      ⟨⟨DataOp.ext hInvSeq, DataOp.ext hIsABInv⟩, fun X Y => by
        rw [hInvSeq, hInvDist, isABDataOp_distributive a b, hIsABInv, hIsABInv]⟩
    inv_mul_hom := DataOp.ext fun X => by
      change invOp (homOp X) = isABDataOp a b X
      dsimp only [invOp]
      rw [hSeqHom]
      change FreeMonoid.ofList
          (((isOp [a, b] X.toList).map fun c => if c = a then cT else cF).map
            fun c => if c.right.isEmpty then a else b) =
        FreeMonoid.ofList (isOp [a, b] X.toList)
      rw [List.map_map]
      refine congrArg FreeMonoid.ofList
        ((List.map_congr_left (g := id) fun c hc => ?_).trans (List.map_id _))
      simp only [isOp_eq, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc.2 with rfl | rfl
      · simp [cT]
      · simp [hab.symm, cF]
    hom_mul_inv := DataOp.ext fun X => by
      change homOp (invOp X) = seqBoolDataOp bTag X
      dsimp only [homOp]
      have hIsInv : isOp [a, b] (invOp X).toList = (invOp X).toList :=
        congrArg FreeMonoid.toList (hIsABInv X)
      rw [hIsInv]
      change FreeMonoid.ofList
          (((seqBoolDataOp bTag X).toList.map fun c => if c.right.isEmpty then a else b).map
            fun c => if c = a then cT else cF) =
        seqBoolDataOp bTag X
      rw [List.map_map]
      have hEq :
          ((seqBoolDataOp bTag X).toList.map
            ((fun c => if c = a then cT else cF) ∘ fun c => if c.right.isEmpty then a else b)) =
          (seqBoolDataOp bTag X).toList := by
        refine (List.map_congr_left (g := id) fun c hc => ?_).trans (List.map_id _)
        change c ∈ X.toList.flatMap
          (fun d => if d.left = [bTag] then
            [Coda.mk [bTag] (if d.right.isEmpty then [] else [colonCoda])] else []) at hc
        rw [List.mem_flatMap] at hc
        rcases hc with ⟨d, _, hd⟩
        split_ifs at hd with h1 h2
        · simp only [List.mem_singleton] at hd
          subst hd
          simp [cT]
        · simp only [List.mem_singleton] at hd
          subst hd
          simp [hab.symm, cF]
        · simp at hd
      rw [hEq, FreeMonoid.ofList_toList] }

/-- Explicit monoid structure on `SpaceCarrier (isABDataOp a b)`. -/
instance instMonoidIsABCarrier (a b : Coda) : Monoid (SpaceCarrier (isABDataOp a b)) :=
  spaceCarrierMonoid (isSpace_isABDataOp a b)

/-- Explicit monoid structure on `SpaceCarrier (seqSpaceOp boolDataOp)`. -/
instance instMonoidSeqBoolCarrier : Monoid (SpaceCarrier (seqSpaceOp boolDataOp)) :=
  spaceCarrierMonoid (isSpace_seqSpaceOp isSpace_boolDataOp.1.isIdempotent).2.2

/-- Monoid isomorphism identifying `SpaceCarrier (isABDataOp a b)` with
`SpaceCarrier (seqSpaceOp boolDataOp)` for any two distinct atoms `a ≠ b`. -/
def isABCarrierEquivSeqBool (a b : Coda) (hab : a ≠ b) :
    SpaceCarrier (isABDataOp a b) ≃* SpaceCarrier (seqSpaceOp boolDataOp) where
  toFun X :=
    ⟨FreeMonoid.ofList
        (X.1.toList.map fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda]), by
      change FreeMonoid.ofList
          ((X.1.toList.map fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda]).map
            boolDataOp.eval) =
        FreeMonoid.ofList
          (X.1.toList.map fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda])
      rw [List.map_map]
      refine congrArg FreeMonoid.ofList (List.map_congr_left fun c _ => ?_)
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl⟩
  invFun Y :=
    ⟨FreeMonoid.ofList (Y.1.toList.map fun u => if u.toList.isEmpty then a else b), by
      change FreeMonoid.ofList
          (isOp [a, b] (Y.1.toList.map fun u => if u.toList.isEmpty then a else b)) =
        FreeMonoid.ofList (Y.1.toList.map fun u => if u.toList.isEmpty then a else b)
      refine congrArg FreeMonoid.ofList (List.filter_eq_self.mpr fun c hc => ?_)
      rw [List.mem_map] at hc
      rcases hc with ⟨u, _, rfl⟩
      split_ifs <;> simp⟩
  left_inv X := Subtype.ext <| by
    have hX : isOp [a, b] X.1.toList = X.1.toList := congrArg FreeMonoid.toList X.2
    change FreeMonoid.ofList
        ((X.1.toList.map fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda]).map
          fun u => if u.toList.isEmpty then a else b) = X.1
    rw [List.map_map]
    have hEq :
        (X.1.toList.map
          ((fun u => if u.toList.isEmpty then a else b) ∘
            fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda])) =
        X.1.toList := by
      refine (List.map_congr_left (g := id) fun c hc => ?_).trans (List.map_id _)
      rw [← hX] at hc
      simp only [isOp_eq, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc.2 with rfl | rfl
      · simp
      · simp [hab.symm]
    rw [hEq, FreeMonoid.ofList_toList]
  right_inv Y := Subtype.ext <| by
    have hY : Y.1.toList.map boolDataOp.eval = Y.1.toList := congrArg FreeMonoid.toList Y.2
    change FreeMonoid.ofList
        ((Y.1.toList.map fun u => if u.toList.isEmpty then a else b).map
          fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda]) = Y.1
    rw [List.map_map]
    have hEq :
        (Y.1.toList.map
          ((fun c => if c = a then 1 else FreeMonoid.ofList [colonCoda]) ∘
            fun u => if u.toList.isEmpty then a else b)) =
        Y.1.toList := by
      refine (List.map_congr_left (g := id) fun u hu => ?_).trans (List.map_id _)
      rw [← hY, List.mem_map] at hu
      rcases hu with ⟨v, _, rfl⟩
      dsimp only [Function.comp_apply, id_eq]
      rw [boolDataOp_eval_eq]
      by_cases hv : v.toList.isEmpty
      · simp [hv]
      · simp [hv, hab.symm]
    rw [hEq, FreeMonoid.ofList_toList]
  map_mul' X₁ X₂ := Subtype.ext <| by
    have hmulL : (X₁ * X₂).1 = X₁.1 * X₂.1 := by
      change isABDataOp a b (X₁.1 * X₂.1) = X₁.1 * X₂.1
      rw [isABDataOp_distributive a b, X₁.2, X₂.2]
    let g (c : Coda) : FreeMonoid Coda := if c = a then 1 else FreeMonoid.ofList [colonCoda]
    change FreeMonoid.ofList ((X₁ * X₂).1.toList.map g) =
      seqSpaceOp boolDataOp (FreeMonoid.ofList (X₁.1.toList.map g) *
        FreeMonoid.ofList (X₂.1.toList.map g))
    rw [hmulL, FreeMonoid.toList_mul, List.map_append, ← FreeMonoid.ofList_append]
    change FreeMonoid.ofList (X₁.1.toList.map g) * FreeMonoid.ofList (X₂.1.toList.map g) =
      FreeMonoid.ofList
        ((FreeMonoid.ofList (X₁.1.toList.map g) * FreeMonoid.ofList (X₂.1.toList.map g)).toList.map
          boolDataOp.eval)
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
      ← List.map_append, List.map_map, ← FreeMonoid.ofList_append, ← List.map_append]
    refine (congrArg FreeMonoid.ofList (List.map_congr_left fun c _ => ?_)).symm
    dsimp only [Function.comp_apply, g]
    split_ifs <;> rfl

end Papers.arxiv_2508_14271
