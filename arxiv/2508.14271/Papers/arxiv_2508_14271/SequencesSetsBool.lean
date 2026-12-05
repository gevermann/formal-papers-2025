module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.Substructures
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Number Sequences, Sets, and Boolean Spaces

This module formalizes Section 12 (*Number Sequences*, Equations 11–13), Section 13 (*Sets*,
Figure 6), and Section 14 (*Bool*, Table 1) of Saul Youssef, *Pure Data Spaces*
(`arXiv:2508.14271v1`); Section 14.1 (*Boolean Sequences*, `𝕃₁`, `𝕃₂`, Table 2, Figure 7, and
`(is a b) ≅ 𝕃`) is formalized in `Papers.«arxiv-2508.14271».BooleanSequences`:

- **Section 12 (Number Sequences `Seq` and `inner`)**: `seqSpaceOp S` on canonical `FreeMonoid D`
  (`isSpace_seqSpaceOp`), `innerOp S f` (`isEndomorphism_innerOp`, `isSpace_innerOp`),
  `sumSeqOp_eq_innerOp`, `innerNatOp`, `sumSeqOp`, `sortSeqOp`, `minSeqOp`, and `firstSeqOp` on
  `List ℕ` with Equation (12) on `T = [3, 0, 2, 1, 0]` (`seqNat_subspaces_and_eq12`,
  `sortSeqOp_and_minSeqOp_space_properties`), and Fibonacci generation via `seriesLast2Step`
  (`seriesLast2_fibonacci`).
- **Section 13 (Sets and Figure 6)**: `S₁ = first · (is a b c)` both directly on `FreeMonoid Coda`
  (`firstIsABCOp`, `isSpace_firstIsABCOp`, `not_isDistributive_firstIsABCOp`,
  `firstIsABCCarrierEquiv`) and on `FirstSet α` (`Option α` with `Option.or`:
  `firstSet_properties`, `firstSet_hom_iff`, `firstSet_map_one_not_hom_counterexample`), and
  `S₂ = sort · once · (is a b c)` on `FinsetUnion α` (`Finset α` with `∪` and `∅`:
  `finsetUnion_semilattice_properties`, `finsetUnion_hasse_order`, `finsetUnionAut_bijective`,
  `finsetUnion_all_units_card`, `finsetUnion_central_iff_equivariant`).
- **Section 14 (`bool`, Table 1)**: `BoolData` with carrier isomorphism `boolSpaceCarrierEquiv`
  identifying `SpaceCarrier boolDataOp` with `BoolData`, `BoolEndo` (`ID`, `TRUE`, `FALSE`, `NOT`)
  with semiring equivalence `boolEndoEquivEndo`, `isFieldSpace_boolData`, Table 1
  (`boolEndo_table1`), semilattice/field/unit/center properties (`boolSpace_properties`,
  `boolDataOp_pass_properties`), and 2-element monoid and space classifications
  (`twoElemMonoid_classification`, `evenOddDataOp_two_elem_not_iso_bool`,
  `twoElemSpace_classification`).

## Formalization notes

- In Section 12 (`space.tex`, lines 780–795), `innerOp S f` is a space whenever `S` and `f` are
  commuting spaces (`S * f = f * S`, which holds in particular whenever `f` is a subspace of `S`;
  see `isSpace_innerOp`).
- In Section 13 (`space.tex`, lines 802–804), `S₁ = first · (is a b c)` on `FreeMonoid Coda`
  (`firstIsABCOp`) is a space whose carrier is monoid-isomorphic to `FirstSet (Fin 3)`
  (`firstIsABCCarrierEquiv`), but it is not distributive (`not_isDistributive_firstIsABCOp`, since
  `first · (is a b c) : (a b) = a ≠ a b`); moreover, fixing `()` (`h 1 = 1`) does not by itself
  force an endomorphism of `FirstSet α` to be a homomorphism
  (`firstSet_map_one_not_hom_counterexample`), with the exact characterization given by
  `firstSet_hom_iff`. For `FinsetUnion (Fin 3)`, Figure 6 depicts the subset-inclusion order
  induced by semilattice addition `Endo.add` on constants (`finsetUnion_hasse_order`), while
  union-preserving automorphisms form `S₃` of order `6` (`finsetUnionAut_bijective`) inside the
  full unit group `S₈` of order `40320` (`finsetUnion_all_units_card`).
- In Section 8 (`space.tex`, lines 538, 550) and Section 14 (`space.tex`, lines 827–828),
  `boolDataOp` is algebraic and a semilattice space (`IsSemilatticeSpace`) and is not distributive
  and not a homomorphism of `pass`, nor is it central (or even automorphism-central) in `Endo pass`
  because any coda-swapping automorphism moving `(:)` fails to commute with `boolDataOp`
  (`boolDataOp_pass_properties`). Furthermore, the claim that `bool` is the unique space containing
  two data elements omits the 2-element parity space `evenOddDataOp` on `PureData` isomorphic to
  `Multiplicative (ZMod 2)` (`evenOddDataOp_two_elem_not_iso_bool`); `twoElemSpace_classification`
  proves that every 2-element space is isomorphic to either `BoolData` or `Multiplicative (ZMod 2)`,
  with `BoolData` characterized uniquely among 2-element spaces by semilattice idempotence
  `f ⊕ f = f`.
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

open scoped Papers.arxiv_2508_14271

/-! ### Section 12: Number Sequences (`Seq` and `inner`) -/

/-- The sequence space operator `Seq` mapping a data operator `S : DataOp D` elementwise across
sequences in `FreeMonoid D`. -/
def seqSpaceOp {D : Type*} (S : DataOp D) : DataOp (FreeMonoid D) :=
  fun xs => FreeMonoid.ofList ((FreeMonoid.toList xs).map S.eval)

/-- If `S : DataOp D` is idempotent, `seqSpaceOp S` is idempotent, distributive, and hence a space
on `FreeMonoid D`. -/
theorem isSpace_seqSpaceOp {D : Type*} {S : DataOp D} (hS : DataOp.IsIdempotent S) :
    DataOp.IsIdempotent (seqSpaceOp S) ∧
      DataOp.IsDistributive (seqSpaceOp S) ∧
      IsSpace (seqSpaceOp S) := by
  have hidemp : DataOp.IsIdempotent (seqSpaceOp S) :=
    DataOp.ext fun xs => by
      change FreeMonoid.ofList (((FreeMonoid.toList xs).map S.eval).map S.eval) =
        FreeMonoid.ofList ((FreeMonoid.toList xs).map S.eval)
      rw [List.map_map]
      exact congrArg (fun g => FreeMonoid.ofList ((FreeMonoid.toList xs).map g)) hS
  have hdist : DataOp.IsDistributive (seqSpaceOp S) := fun xs ys => by
    change FreeMonoid.ofList (((xs * ys).toList).map S.eval) =
      FreeMonoid.ofList ((xs.toList).map S.eval) * FreeMonoid.ofList ((ys.toList).map S.eval)
    rw [FreeMonoid.toList_mul, List.map_append, ← FreeMonoid.ofList_append]
  exact ⟨hidemp, hdist, isSpace_of_idempotent_of_distributive hidemp hdist⟩

/-- The `inner` operator transforming an operator `f : DataOp D` on a space `S` into an operator on
`FreeMonoid D` that folds the sequence elements in `D` and returns a single-element sequence
`[S (f (∏ xs))]`. -/
def innerOp {D : Type*} [Monoid D] (S f : DataOp D) : DataOp (FreeMonoid D) :=
  fun xs => FreeMonoid.ofList [S (f ((FreeMonoid.toList xs).foldr (· * ·) 1))]

private lemma foldr_mul_append {D : Type*} [Monoid D] (l₁ l₂ : List D) :
    (l₁ ++ l₂).foldr (· * ·) 1 = l₁.foldr (· * ·) 1 * l₂.foldr (· * ·) 1 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [ih, mul_assoc]

private lemma space_foldr_map {D : Type*} [Monoid D] {S : DataOp D} (hS : IsSpace S)
    (l : List D) :
    S ((l.map S.eval).foldr (· * ·) 1) = S (l.foldr (· * ·) 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    change S (S a * (l.map S.eval).foldr (· * ·) 1) = S (a * l.foldr (· * ·) 1)
    calc
      S (S a * (l.map S.eval).foldr (· * ·) 1) =
          S (S a * S ((l.map S.eval).foldr (· * ·) 1)) := (hS (S a) _).2
      _ = S (S a * S (l.foldr (· * ·) 1)) := by rw [ih]
      _ = S (a * l.foldr (· * ·) 1) := (hS.eq5 a _).symm

/-- If `f` is an endomorphism of a space `S`, then `innerOp S f` is an endomorphism of
`seqSpaceOp S`. -/
theorem isEndomorphism_innerOp {D : Type*} [Monoid D] {S f : DataOp D}
    (hS : IsSpace S) (hf : IsEndomorphism S f) :
    IsEndomorphism (seqSpaceOp S) (innerOp S f) := by
  have hfS : ∀ z : D, f (S z) = f z := fun z => congrFun hf.1 z
  constructor
  · apply DataOp.ext
    intro xs
    change FreeMonoid.ofList [S (f (((FreeMonoid.toList xs).map S.eval).foldr (· * ·) 1))] =
      FreeMonoid.ofList [S (f ((FreeMonoid.toList xs).foldr (· * ·) 1))]
    rw [← hfS ((xs.toList.map S.eval).foldr (· * ·) 1), space_foldr_map hS xs.toList, hfS]
  · apply DataOp.ext
    intro xs
    change FreeMonoid.ofList [S (S (f ((FreeMonoid.toList xs).foldr (· * ·) 1)))] =
      FreeMonoid.ofList [S (f ((FreeMonoid.toList xs).foldr (· * ·) 1))]
    rw [hS.apply_apply]

/-- If `S` and `f` are commuting spaces (`S * f = f * S`, in particular whenever `f` is a subspace
of `S`), then `innerOp S f` is a space on `FreeMonoid D`. -/
theorem isSpace_innerOp {D : Type*} [Monoid D] {S f : DataOp D}
    (hS : IsSpace S) (hf : IsSpace f) (hcomm : S * f = f * S) :
    IsSpace (innerOp S f) := by
  have hSf : IsSpace (S * f) := isSpace_mul_of_comm hS hf hcomm
  rw [isSpace_iff_idempotent_and_eq5]
  refine ⟨DataOp.ext fun xs => ?_, fun xs ys => ?_⟩
  · change FreeMonoid.ofList [(S * f) ((S * f) (xs.toList.foldr (· * ·) 1) * 1)] =
      FreeMonoid.ofList [(S * f) (xs.toList.foldr (· * ·) 1)]
    rw [mul_one, hSf.apply_apply]
  · change FreeMonoid.ofList [(S * f) ((xs * ys).toList.foldr (· * ·) 1)] =
      FreeMonoid.ofList [(S * f)
        ((innerOp S f xs * innerOp S f ys).toList.foldr (· * ·) 1)]
    have hmul : (innerOp S f xs * innerOp S f ys).toList =
        [(S * f) (xs.toList.foldr (· * ·) 1), (S * f) (ys.toList.foldr (· * ·) 1)] := by
      rw [FreeMonoid.toList_mul]
      rfl
    rw [FreeMonoid.toList_mul, foldr_mul_append, hmul]
    simp only [List.foldr_cons, List.foldr_nil, mul_one]
    exact congrArg (fun z => FreeMonoid.ofList [z]) (hSf.eq5 _ _)

/-- Specialization of `inner` to sequences of natural numbers `List ℕ`: applies `f : ℕ → ℕ` to the
sum of the sequence and wraps the result in a singleton list. -/
def innerNatOp (f : ℕ → ℕ) (xs : List ℕ) : List ℕ :=
  [f xs.sum]

/-- The `sum` subspace operator on `List ℕ` (`inner : N`). -/
def sumSeqOp (xs : List ℕ) : List ℕ :=
  [xs.sum]

/-- `sumSeqOp` coincides with `innerOp DataOp.pass DataOp.pass` on `FreeMonoid (Multiplicative ℕ)`
under `Multiplicative.ofAdd` / `Multiplicative.toAdd`. -/
theorem sumSeqOp_eq_innerOp (xs : List ℕ) :
    sumSeqOp xs =
      (innerOp (DataOp.pass : DataOp (Multiplicative ℕ)) DataOp.pass
        (FreeMonoid.ofList (xs.map Multiplicative.ofAdd))).toList.map Multiplicative.toAdd := by
  have hfold : ∀ ys : List ℕ,
      Multiplicative.toAdd ((ys.map Multiplicative.ofAdd).foldr (· * ·) 1) = ys.sum := by
    intro ys
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.map_cons, List.foldr_cons, toAdd_mul, toAdd_ofAdd, List.sum_cons, ih]
  change [xs.sum] = [Multiplicative.toAdd ((xs.map Multiplicative.ofAdd).foldr (· * ·) 1)]
  rw [hfold]

/-- The `sort` subspace operator on `List ℕ` sorting elements in nondecreasing order. -/
def sortSeqOp (xs : List ℕ) : List ℕ :=
  xs.insertionSort (· ≤ ·)

/-- The `min` subspace operator on `List ℕ` returning `[m]` where `m` is the minimum element (or
`[]` on the empty list). -/
def minSeqOp (xs : List ℕ) : List ℕ :=
  match xs.min? with
  | some m => [m]
  | none => []

/-- The `first` subspace operator on `List ℕ` returning the first element (or `[]` if empty). -/
def firstSeqOp (xs : List ℕ) : List ℕ :=
  xs.take 1

/-- The example sequence `T = [3, 0, 2, 1, 0]` of five `n`-atoms. -/
def exampleSeqT : List ℕ := [3, 0, 2, 1, 0]

/-- `sumSeqOp` equals `innerNatOp id`, defines an algebraic space on `FreeMonoid ℕ`, `firstSeqOp`
defines a non-algebraic space on `FreeMonoid ℕ`, and on `T = [3, 0, 2, 1, 0]` the four operators
evaluate to `[6]`, `[0, 0, 1, 2, 3]`, `[0]`, and `[3]`. -/
theorem seqNat_subspaces_and_eq12 :
    sumSeqOp = innerNatOp id ∧
      (∀ xs : List ℕ, sumSeqOp (sumSeqOp xs) = sumSeqOp xs) ∧
      (∀ xs ys : List ℕ, sumSeqOp (xs ++ ys) = sumSeqOp (sumSeqOp xs ++ sumSeqOp ys)) ∧
      (∀ xs ys : List ℕ, sumSeqOp (xs ++ ys) = sumSeqOp (ys ++ xs)) ∧
      (∀ xs : List ℕ, firstSeqOp (firstSeqOp xs) = firstSeqOp xs) ∧
      (∀ xs ys : List ℕ, firstSeqOp (xs ++ ys) = firstSeqOp (firstSeqOp xs ++ firstSeqOp ys)) ∧
      firstSeqOp ([3] ++ [0]) ≠ firstSeqOp ([0] ++ [3]) ∧
      sumSeqOp exampleSeqT = [6] ∧
      sortSeqOp exampleSeqT = [0, 0, 1, 2, 3] ∧
      minSeqOp exampleSeqT = [0] ∧
      firstSeqOp exampleSeqT = [3] := by
  refine ⟨rfl, fun xs => by simp [sumSeqOp], fun xs ys => by simp [sumSeqOp, List.sum_append],
    fun xs ys => by simp [sumSeqOp, List.sum_append, Nat.add_comm],
    fun xs => by cases xs <;> rfl, fun xs ys => by cases xs <;> cases ys <;> rfl,
    by decide, by decide, by simp [sortSeqOp, exampleSeqT], by decide, by decide⟩

private lemma sortSeqOp_eq_of_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    sortSeqOp xs = sortSeqOp ys := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (List.pairwise_insertionSort (· ≤ ·) xs) (List.pairwise_insertionSort (· ≤ ·) ys)
  exact (List.perm_insertionSort _ xs).trans (h.trans (List.perm_insertionSort _ ys).symm)

private lemma min?_minSeqOp (xs : List ℕ) : (minSeqOp xs).min? = xs.min? := by
  dsimp [minSeqOp]; cases xs.min? <;> rfl

private lemma min?_append_eq (xs ys : List ℕ) :
    (xs ++ ys).min? =
      match xs.min?, ys.min? with
      | none, o => o
      | some a, none => some a
      | some a, some b => some (min a b) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, List.min?_cons, ih]
    cases xs.min? <;> cases ys.min? <;> simp [Nat.min_assoc]

/-- `sortSeqOp` and `minSeqOp` are idempotent, satisfy the space equation
`s (xs ++ ys) = s (s xs ++ s ys)`, and are algebraic (`s (xs ++ ys) = s (ys ++ xs)`) on
`List ℕ`. -/
theorem sortSeqOp_and_minSeqOp_space_properties (xs ys : List ℕ) :
    sortSeqOp (sortSeqOp xs) = sortSeqOp xs ∧
      sortSeqOp (xs ++ ys) = sortSeqOp (sortSeqOp xs ++ sortSeqOp ys) ∧
      sortSeqOp (xs ++ ys) = sortSeqOp (ys ++ xs) ∧
      minSeqOp (minSeqOp xs) = minSeqOp xs ∧
      minSeqOp (xs ++ ys) = minSeqOp (minSeqOp xs ++ minSeqOp ys) ∧
      minSeqOp (xs ++ ys) = minSeqOp (ys ++ xs) := by
  refine ⟨sortSeqOp_eq_of_perm (List.perm_insertionSort _ xs),
    sortSeqOp_eq_of_perm
      ((List.perm_insertionSort _ xs).append (List.perm_insertionSort _ ys)).symm,
    sortSeqOp_eq_of_perm List.perm_append_comm, ?_, ?_, ?_⟩
  · cases h : xs.min? <;> simp [minSeqOp, h]
  · conv_lhs => rw [minSeqOp]
    conv_rhs => rw [minSeqOp]
    rw [min?_append_eq, min?_append_eq, min?_minSeqOp, min?_minSeqOp]
  · simp only [minSeqOp, min?_append_eq]
    cases xs.min? <;> cases ys.min? <;> simp [Nat.min_comm]

/-- The `last2` operator (`inner : last 2`) summing the last two elements of a sequence in
`List ℕ`. -/
def last2SeqOp (xs : List ℕ) : List ℕ :=
  [(xs.drop (xs.length - 2)).sum]

/-- One step of `(series last2)`, appending `last2SeqOp xs` to `xs`. -/
def seriesLast2Step (xs : List ℕ) : List ℕ :=
  xs ++ last2SeqOp xs

/-- Iterating `seriesLast2Step` five times from `[1, 1]` generates the Fibonacci sequence
`[1, 1, 2, 3, 5, 8, 13]`. -/
theorem seriesLast2_fibonacci :
    (seriesLast2Step^[5] [1, 1]) = [1, 1, 2, 3, 5, 8, 13] := by
  decide

/-! ### Section 13: Sets (`first · (is a b c)` and `sort · once · (is a b c)`, Figure 6) -/

/-- Carrier for the space `S₁ = first · (is a b c)`: `Option α` where `none` represents `()` and
`some x` represents the single atom `x`. -/
structure FirstSet (α : Type*) where
  /-- Underlying optional atom (`none` for `()`, `some x` for atom `x`). -/
  val : Option α
  deriving DecidableEq, Repr

namespace FirstSet

variable {α : Type*}

@[ext]
lemma ext {x y : FirstSet α} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Finite type instance on `FirstSet α` transferred from `Option α`. -/
instance instFintype [Fintype α] : Fintype (FirstSet α) :=
  Fintype.ofEquiv (Option α) ⟨FirstSet.mk, FirstSet.val, fun _ => rfl, fun _ => rfl⟩

/-- Monoid structure on `FirstSet α` where `1 = none` (`()`) and `x * y = x.val.or y.val`
(`first (x ++ y)`). -/
instance instMonoid : Monoid (FirstSet α) where
  mul x y := ⟨x.val.or y.val⟩
  mul_assoc _ _ _ := ext Option.or_assoc
  one := ⟨none⟩
  one_mul _ := ext Option.none_or
  mul_one _ := ext Option.or_none

@[simp]
lemma mul_self (x : FirstSet α) : x * x = x := by
  cases x with
  | mk v =>
    cases v <;> rfl

end FirstSet

/-- For `S₁ = pass` on `FirstSet (Fin 3)` (representing `first · (is a b c)` on `{(), a, b, c}`),
`S₁` is a 4-element space satisfying `f ⊕ f = f` for all endomorphisms `f`, `S₁` is not algebraic,
and every homomorphism of `S₁` either fixes `()` (`h 1 = 1`) or is constant. -/
theorem firstSet_properties :
    let S₁ : DataOp (FirstSet (Fin 3)) := DataOp.pass
    let hS₁ : IsSpace S₁ := (isSpace_pass_null_const 1).1
    Fintype.card (FirstSet (Fin 3)) = 4 ∧
      (∀ f : Endo S₁, Endo.add hS₁ f f = f) ∧
      ¬ DataOp.IsAlgebraic S₁ ∧
      (∀ h : FirstSet (Fin 3) → FirstSet (Fin 3),
        (∀ x y, h (x * y) = h x * h y) →
          h 1 = 1 ∨ ∃ c, ∀ x, h x = c) := by
  refine ⟨by decide, fun f => Endo.ext_apply fun x => FirstSet.mul_self (f.op x), ?_, ?_⟩
  · intro halg
    have h := halg ⟨some 0⟩ ⟨some 1⟩
    revert h
    decide
  · intro h hmul
    cases h1 : h 1 with
    | mk v =>
      cases v with
      | none => exact Or.inl rfl
      | some c =>
        refine Or.inr ⟨⟨some c⟩, fun x => ?_⟩
        have hx := hmul 1 x
        rw [one_mul, h1] at hx
        exact hx

/-- Exact characterization of homomorphisms of `FirstSet α`: a function
`h : FirstSet α → FirstSet α` preserves `*` if and only if either `h` fixes `1` and maps every
non-neutral element `⟨some x⟩` to some non-neutral element `⟨some c⟩`, or `h` is constant. -/
theorem firstSet_hom_iff {α : Type*} (h : FirstSet α → FirstSet α) :
    (∀ x y, h (x * y) = h x * h y) ↔
      (h 1 = 1 ∧ ∀ x : α, ∃ c : α, h ⟨some x⟩ = ⟨some c⟩) ∨
        (∃ c : FirstSet α, ∀ x, h x = c) := by
  constructor
  · intro hmul
    cases h1 : h 1 with
    | mk v =>
      cases v with
      | some c =>
        refine Or.inr ⟨⟨some c⟩, fun x => ?_⟩
        have hx := hmul 1 x
        rw [one_mul, h1] at hx
        exact hx
      | none =>
        by_cases hall : ∀ x : α, ∃ c : α, h ⟨some x⟩ = ⟨some c⟩
        · exact Or.inl ⟨rfl, hall⟩
        · push Not at hall
          rcases hall with ⟨a, ha⟩
          have ha1 : h ⟨some a⟩ = 1 := by
            cases hval : h ⟨some a⟩ with
            | mk w =>
              cases w with
              | none => rfl
              | some c => exact (ha c hval).elim
          refine Or.inr ⟨1, fun x => ?_⟩
          cases x with
          | mk v =>
            cases v with
            | none => exact h1
            | some b =>
              have hab := hmul ⟨some a⟩ ⟨some b⟩
              have hprod : (⟨some a⟩ : FirstSet α) * ⟨some b⟩ = ⟨some a⟩ := rfl
              rw [hprod, ha1, one_mul] at hab
              exact hab.symm
  · rintro (⟨h1, hsome⟩ | ⟨c, hc⟩)
    · intro x y
      cases x with
      | mk vx =>
        cases vx with
        | none =>
          change h (1 * y) = h 1 * h y
          rw [one_mul, h1, one_mul]
        | some a =>
          rcases hsome a with ⟨c, hc⟩
          have hprod : (⟨some a⟩ : FirstSet α) * y = ⟨some a⟩ := rfl
          rw [hprod, hc]
          rfl
    · intro x y
      rw [hc (x * y), hc x, hc y, FirstSet.mul_self]

/-- Counterexample on `FirstSet (Fin 3)` showing that `h 1 = 1` alone does not guarantee that `h`
is a homomorphism of `FirstSet (Fin 3)` (clarifying Section 13 of the paper). -/
theorem firstSet_map_one_not_hom_counterexample :
    ∃ h : FirstSet (Fin 3) → FirstSet (Fin 3),
      h 1 = 1 ∧ ¬ (∀ x y, h (x * y) = h x * h y) := by
  let h : FirstSet (Fin 3) → FirstSet (Fin 3) := fun x =>
    match x.val with
    | none => 1
    | some 0 => 1
    | some i => ⟨some i⟩
  refine ⟨h, rfl, fun hmul => ?_⟩
  have h01 := hmul ⟨some 0⟩ ⟨some 1⟩
  revert h01
  decide

/-- The Section 13 operator `S₁ = first · (is a b c)` directly on `FreeMonoid Coda`: returns the
first atom in `{a, b, c}` occurring in the sequence, or `()` (`1`) if none occurs. -/
def firstIsABCOp (a b c : Coda) : DataOp (FreeMonoid Coda) :=
  fun X => FreeMonoid.ofList (firstOp (isOp [a, b, c] (FreeMonoid.toList X)))

private lemma firstIsABCOp_toList (a b c : Coda) (X : FreeMonoid Coda) :
    FreeMonoid.toList (firstIsABCOp a b c X) =
      ((FreeMonoid.toList X).filter (fun x => decide (x ∈ [a, b, c]))).take 1 := rfl

private lemma freeMonoid_toList_inj {α : Type*} {x y : FreeMonoid α}
    (h : FreeMonoid.toList x = FreeMonoid.toList y) : x = y := by
  simpa using congrArg FreeMonoid.ofList h

private lemma filter_cons_pred {α : Type*} {p : α → Bool} {l : List α} {x : α} {xs : List α}
    (h : l.filter p = x :: xs) : p x = true :=
  (List.mem_filter.mp (h ▸ List.mem_cons_self)).2

private lemma take_one_filter_append {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    ((l₁ ++ l₂).filter p).take 1 =
      (((l₁.filter p).take 1 ++ (l₂.filter p).take 1).filter p).take 1 := by
  rw [List.filter_append]
  cases h1 : l₁.filter p with
  | nil =>
    cases h2 : l₂.filter p with
    | nil => rfl
    | cons y ys =>
      simp [filter_cons_pred h2]
  | cons x xs =>
    simp [filter_cons_pred h1]

/-- `firstIsABCOp a b c` is a space on `FreeMonoid Coda`. -/
theorem isSpace_firstIsABCOp (a b c : Coda) : IsSpace (firstIsABCOp a b c) := by
  rw [isSpace_iff_idempotent_and_eq5]
  refine ⟨DataOp.ext fun X => ?_, fun X Y => ?_⟩
  · apply freeMonoid_toList_inj
    change ((FreeMonoid.toList (firstIsABCOp a b c X)).filter
        (fun x => decide (x ∈ [a, b, c]))).take 1 =
      FreeMonoid.toList (firstIsABCOp a b c X)
    rw [firstIsABCOp_toList]
    cases h : (FreeMonoid.toList X).filter (fun x => decide (x ∈ [a, b, c])) with
    | nil => rfl
    | cons y ys =>
      have hy : decide (y ∈ [a, b, c]) = true :=
        filter_cons_pred (p := fun x => decide (x ∈ [a, b, c])) h
      simp only [List.take_succ_cons, List.take_zero, List.filter_cons, hy, ↓reduceIte,
        List.filter_nil]
  · apply freeMonoid_toList_inj
    change (((FreeMonoid.toList X ++ FreeMonoid.toList Y).filter
        (fun x => decide (x ∈ [a, b, c]))).take 1) =
      (((FreeMonoid.toList (firstIsABCOp a b c X) ++
          FreeMonoid.toList (firstIsABCOp a b c Y)).filter
        (fun x => decide (x ∈ [a, b, c]))).take 1)
    rw [firstIsABCOp_toList, firstIsABCOp_toList]
    exact take_one_filter_append (fun x => decide (x ∈ [a, b, c]))
      (FreeMonoid.toList X) (FreeMonoid.toList Y)

/-- Refutation of the Section 13 prose claim (`space.tex:802`) that `S = first · (is a b c)` is
distributive: on `a * b`, `first · (is a b c) : (a b) = a ≠ a b`. -/
theorem not_isDistributive_firstIsABCOp (a b c : Coda) :
    ¬ DataOp.IsDistributive (firstIsABCOp a b c) := by
  intro hdist
  have h := congrArg (fun X => (FreeMonoid.toList X).length)
    (hdist (FreeMonoid.of a) (FreeMonoid.of b))
  have hL : (FreeMonoid.toList (firstIsABCOp a b c (FreeMonoid.of a * FreeMonoid.of b))).length =
    1 := by
    rw [firstIsABCOp_toList]
    simp [FreeMonoid.toList_mul]
  have hR : (FreeMonoid.toList (firstIsABCOp a b c (FreeMonoid.of a) *
      firstIsABCOp a b c (FreeMonoid.of b))).length = 2 := by
    rw [FreeMonoid.toList_mul, List.length_append, firstIsABCOp_toList, firstIsABCOp_toList]
    simp
  omega

/-- Explicit monoid structure on `SpaceCarrier (firstIsABCOp a b c)`. -/
instance instMonoidFirstIsABCCarrier (a b c : Coda) :
    Monoid (SpaceCarrier (firstIsABCOp a b c)) :=
  spaceCarrierMonoid (isSpace_firstIsABCOp a b c)

/-- Decode a filtered head-atom list from `first · (is a b c)` into `FirstSet (Fin 3)`. -/
def firstIsABCToFirstSet (a b : Coda) : PureData → FirstSet (Fin 3)
  | y :: _ => if y = a then ⟨some 0⟩ else if y = b then ⟨some 1⟩ else ⟨some 2⟩
  | [] => ⟨none⟩

/-- For pairwise distinct codas `a, b, c`, the carrier of `first · (is a b c)` on `FreeMonoid Coda`
is monoid-isomorphic to `FirstSet (Fin 3)`. -/
def firstIsABCCarrierEquiv (a b c : Coda) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    SpaceCarrier (firstIsABCOp a b c) ≃* FirstSet (Fin 3) where
  toFun x := firstIsABCToFirstSet a b (FreeMonoid.toList x.1)
  invFun
    | ⟨none⟩ => ⟨1, rfl⟩
    | ⟨some ⟨0, _⟩⟩ => ⟨FreeMonoid.of a, by
        apply freeMonoid_toList_inj; rw [firstIsABCOp_toList]; simp⟩
    | ⟨some ⟨1, _⟩⟩ => ⟨FreeMonoid.of b, by
        apply freeMonoid_toList_inj; rw [firstIsABCOp_toList]; simp⟩
    | ⟨some ⟨2, _⟩⟩ => ⟨FreeMonoid.of c, by
        apply freeMonoid_toList_inj; rw [firstIsABCOp_toList]; simp⟩
  left_inv x := by
    apply Subtype.ext
    apply freeMonoid_toList_inj
    have hx : FreeMonoid.toList (firstIsABCOp a b c x.1) = FreeMonoid.toList x.1 :=
      congrArg FreeMonoid.toList x.2
    rw [firstIsABCOp_toList] at hx
    cases hf : (FreeMonoid.toList x.1).filter (fun y => decide (y ∈ [a, b, c])) with
    | nil =>
      rw [hf] at hx
      simp [firstIsABCToFirstSet, ← hx]
    | cons y ys =>
      rw [hf] at hx
      have hy : y ∈ [a, b, c] :=
        of_decide_eq_true (filter_cons_pred (p := fun z => decide (z ∈ [a, b, c])) hf)
      simp only [List.take_succ_cons, List.take_zero] at hx
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [← hx, firstIsABCToFirstSet]
      · rcases List.mem_cons.mp hy with rfl | hy
        · simp [← hx, firstIsABCToFirstSet, hab.symm]
        · rcases List.mem_singleton.mp hy with rfl
          simp [← hx, firstIsABCToFirstSet, hac.symm, hbc.symm]
  right_inv y := by
    rcases y with ⟨_ | i⟩
    · rfl
    · fin_cases i
      · simp [firstIsABCToFirstSet, FreeMonoid.toList_of]
      · simp [firstIsABCToFirstSet, FreeMonoid.toList_of, hab.symm]
      · simp [firstIsABCToFirstSet, FreeMonoid.toList_of, hac.symm, hbc.symm]
  map_mul' x y := by
    have hx : FreeMonoid.toList (firstIsABCOp a b c x.1) = FreeMonoid.toList x.1 :=
      congrArg FreeMonoid.toList x.2
    have hy : FreeMonoid.toList (firstIsABCOp a b c y.1) = FreeMonoid.toList y.1 :=
      congrArg FreeMonoid.toList y.2
    rw [firstIsABCOp_toList] at hx hy
    have hmul : FreeMonoid.toList (x * y).1 =
        ((FreeMonoid.toList x.1 ++ FreeMonoid.toList y.1).filter
          (fun z => decide (z ∈ [a, b, c]))).take 1 := by
      change FreeMonoid.toList (firstIsABCOp a b c (x.1 * y.1)) = _
      rw [firstIsABCOp_toList, FreeMonoid.toList_mul]
    change firstIsABCToFirstSet a b (FreeMonoid.toList (x * y).1) =
      firstIsABCToFirstSet a b (FreeMonoid.toList x.1) *
        firstIsABCToFirstSet a b (FreeMonoid.toList y.1)
    cases hfx : (FreeMonoid.toList x.1).filter (fun z => decide (z ∈ [a, b, c])) with
    | nil =>
      rw [hfx] at hx
      have hx0 : FreeMonoid.toList x.1 = [] := hx.symm
      rw [hx0, List.nil_append, hy] at hmul
      rw [hmul, hx0]
      exact (one_mul _).symm
    | cons u us =>
      rw [hfx] at hx
      have hu : decide (u ∈ [a, b, c]) = true :=
        filter_cons_pred (p := fun z => decide (z ∈ [a, b, c])) hfx
      have hxu : FreeMonoid.toList x.1 = [u] := by simpa using hx.symm
      rw [hxu, List.singleton_append, List.filter_cons, hu] at hmul
      simp only [↓reduceIte, List.take_succ_cons, List.take_zero] at hmul
      rw [hmul, hxu]
      simp only [firstIsABCToFirstSet]
      split_ifs <;> rfl

/-- Carrier for the semilattice set space `S₂ = sort · once · (is a b c)`: finite subsets
`Finset α` under set union `∪` and empty set `∅`. -/
structure FinsetUnion (α : Type*) where
  /-- The underlying finite subset. -/
  set : Finset α
  deriving DecidableEq

namespace FinsetUnion

variable {α : Type*}

@[ext]
lemma ext {A B : FinsetUnion α} (h : A.set = B.set) : A = B := by
  cases A; cases B; congr

variable [DecidableEq α]

/-- Finite type instance on `FinsetUnion α` transferred from `Finset α`. -/
instance instFintype [Fintype α] : Fintype (FinsetUnion α) :=
  Fintype.ofEquiv (Finset α) ⟨FinsetUnion.mk, FinsetUnion.set, fun _ => rfl, fun _ => rfl⟩

/-- Commutative idempotent monoid structure on `FinsetUnion α` with `A * B = A ∪ B` and `1 = ∅`. -/
instance instCommMonoid : CommMonoid (FinsetUnion α) where
  mul A B := ⟨A.set ∪ B.set⟩
  mul_assoc A B C := ext (Finset.union_assoc A.set B.set C.set)
  one := ⟨∅⟩
  one_mul A := ext (Finset.empty_union A.set)
  mul_one A := ext (Finset.union_empty A.set)
  mul_comm A B := ext (Finset.union_comm A.set B.set)

@[simp]
lemma mul_set (A B : FinsetUnion α) : (A * B).set = A.set ∪ B.set := rfl

@[simp]
lemma one_set : (1 : FinsetUnion α).set = ∅ := rfl

@[simp]
lemma mul_self (A : FinsetUnion α) : A * A = A :=
  ext (Finset.union_idempotent A.set)

end FinsetUnion

/-- The space `S₂ = pass` on `FinsetUnion (Fin 3)` (representing `sort · once · (is a b c)`) has
`2^3 = 8` elements and is an algebraic semilattice space. -/
theorem finsetUnion_semilattice_properties :
    let S₂ : DataOp (FinsetUnion (Fin 3)) := DataOp.pass
    let hS₂ : IsSpace S₂ := (isSpace_pass_null_const 1).1
    Fintype.card (FinsetUnion (Fin 3)) = 8 ∧
      IsSemilatticeSpace hS₂ := by
  refine ⟨by decide, ⟨fun A B => mul_comm A B, fun f => ?_⟩⟩
  exact Endo.ext_apply fun A => FinsetUnion.mul_self (f.op A)

/-- Action of a permutation `σ : Equiv.Perm α` on `FinsetUnion α` by elementwise image. -/
def permToFinsetUnionMulEquiv {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    FinsetUnion α ≃* FinsetUnion α where
  toFun A := ⟨A.set.map σ.toEmbedding⟩
  invFun A := ⟨A.set.map σ.symm.toEmbedding⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp
  map_mul' _ _ := by ext x; simp

/-- Every union-preserving automorphism `e : FinsetUnion α ≃* FinsetUnion α` maps each singleton
`{x}` to a unique singleton `{y}`. -/
lemma finsetUnionAut_maps_singleton {α : Type*} [DecidableEq α]
    (e : FinsetUnion α ≃* FinsetUnion α) (x : α) :
    ∃! y : α, e ⟨{x}⟩ = ⟨{y}⟩ := by
  have hne : (e ⟨{x}⟩).set ≠ ∅ := fun hemp =>
    Finset.singleton_ne_empty x <| congrArg FinsetUnion.set <| e.injective <|
      (FinsetUnion.ext hemp).trans (map_one e).symm
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨y, hy⟩
  have hmul : (⟨{y}⟩ : FinsetUnion α) * e ⟨{x}⟩ = e ⟨{x}⟩ :=
    FinsetUnion.ext (Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy))
  have hsymm_mul : e.symm ⟨{y}⟩ * ⟨{x}⟩ = ⟨{x}⟩ := by
    calc
      e.symm ⟨{y}⟩ * ⟨{x}⟩ = e.symm ⟨{y}⟩ * e.symm (e ⟨{x}⟩) := by simp
      _ = e.symm (⟨{y}⟩ * e ⟨{x}⟩) := (map_mul e.symm _ _).symm
      _ = ⟨{x}⟩ := by rw [hmul, e.symm_apply_apply]
  have hsub_x : (e.symm ⟨{y}⟩).set ⊆ {x} :=
    Finset.union_eq_right.mp (congrArg FinsetUnion.set hsymm_mul)
  have hsymm_ne : (e.symm ⟨{y}⟩).set ≠ ∅ := fun hemp =>
    Finset.singleton_ne_empty y <| congrArg FinsetUnion.set <| e.symm.injective <|
      (FinsetUnion.ext hemp).trans (map_one e.symm).symm
  have hsymm_eq : (e.symm ⟨{y}⟩).set = {x} :=
    (Finset.subset_singleton_iff.mp hsub_x).resolve_left hsymm_ne
  have hey : e ⟨{x}⟩ = ⟨{y}⟩ :=
    (congrArg e (FinsetUnion.ext hsymm_eq).symm).trans (e.apply_symm_apply _)
  refine ⟨y, hey, fun z hz => ?_⟩
  exact (Finset.singleton_inj.mp (congrArg FinsetUnion.set (hey.symm.trans hz))).symm

/-- Every union-preserving automorphism `e : FinsetUnion α ≃* FinsetUnion α` is induced by a
unique permutation `σ : Equiv.Perm α`. -/
theorem finsetUnionAut_bijective {α : Type*} [DecidableEq α] :
    Function.Bijective (permToFinsetUnionMulEquiv (α := α)) := by
  refine ⟨fun σ τ h => Equiv.ext fun x => ?_, fun e => ?_⟩
  · have hx := congrArg (fun (g : FinsetUnion α ≃* FinsetUnion α) => (g ⟨{x}⟩).set) h
    simpa [permToFinsetUnionMulEquiv] using hx
  · classical
    let toFun (x : α) : α := (finsetUnionAut_maps_singleton e x).choose
    have htoFun (x : α) : e ⟨{x}⟩ = ⟨{toFun x}⟩ :=
      (finsetUnionAut_maps_singleton e x).choose_spec.1
    let invFun (y : α) : α := (finsetUnionAut_maps_singleton e.symm y).choose
    have hinvFun (y : α) : e.symm ⟨{y}⟩ = ⟨{invFun y}⟩ :=
      (finsetUnionAut_maps_singleton e.symm y).choose_spec.1
    let σ : Equiv.Perm α :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun x => Finset.singleton_inj.mp <| congrArg FinsetUnion.set <| by
          rw [← hinvFun (toFun x), ← htoFun x, e.symm_apply_apply]
        right_inv := fun y => Finset.singleton_inj.mp <| congrArg FinsetUnion.set <| by
          rw [← htoFun (invFun y), ← hinvFun y, e.apply_symm_apply] }
    refine ⟨σ, MulEquiv.ext fun ⟨A⟩ => FinsetUnion.ext ?_⟩
    induction A using Finset.induction_on with
    | empty => exact (congrArg FinsetUnion.set (map_one e)).symm
    | @insert x s _ ih =>
      have hins : (⟨insert x s⟩ : FinsetUnion α) = ⟨{x}⟩ * ⟨s⟩ :=
        FinsetUnion.ext (Finset.singleton_union x s).symm
      have hset := congrArg FinsetUnion.set (by rw [hins, map_mul] :
        e ⟨insert x s⟩ = e ⟨{x}⟩ * e ⟨s⟩)
      change (e ⟨insert x s⟩).set = (e ⟨{x}⟩).set ∪ (e ⟨s⟩).set at hset
      rw [hset, congrArg FinsetUnion.set (htoFun x), ← ih]
      simp [permToFinsetUnionMulEquiv, σ, Finset.singleton_union]

/-- On `Fin 3`, the permutation group `S₃ = Equiv.Perm (Fin 3)` has cardinality `6`, and an
endofunction `f : FinsetUnion (Fin 3) → FinsetUnion (Fin 3)` commutes with every permutation
automorphism `permToFinsetUnionMulEquiv σ` (`σ ∈ S₃`) if and only if `f` is `S₃`-equivariant. -/
theorem finsetUnion_central_iff_equivariant
    (f : FinsetUnion (Fin 3) → FinsetUnion (Fin 3)) :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      ((∀ σ : Equiv.Perm (Fin 3),
        f ∘ permToFinsetUnionMulEquiv σ = permToFinsetUnionMulEquiv σ ∘ f) ↔
        ∀ (σ : Equiv.Perm (Fin 3)) (A : Finset (Fin 3)),
          (f ⟨A.map σ.toEmbedding⟩).set = (f ⟨A⟩).set.map σ.toEmbedding) := by
  refine ⟨by decide, ⟨fun h σ A => congrArg FinsetUnion.set (congrFun (h σ) ⟨A⟩), ?_⟩⟩
  intro h σ
  funext ⟨A⟩
  exact FinsetUnion.ext (h σ A)

/-- Hasse-diagram order on constant endomorphisms of `S₂ = pass` on `FinsetUnion (Fin 3)`
(Figure 6): semilattice addition `Endo.add` on constant endomorphisms `kA, kB` recovers subset
inclusion (`kA ⊕ kB = kA ↔ B ⊆ A` and `kA ⊕ kB = kB ↔ A ⊆ B`), whereas the multiplicative
idempotent relation `Endo.idempLe kA kB` holds unconditionally for all constant endomorphisms. -/
theorem finsetUnion_hasse_order (A B : Finset (Fin 3)) :
    let S₂ : DataOp (FinsetUnion (Fin 3)) := DataOp.pass
    let hS₂ : IsSpace S₂ := (isSpace_pass_null_const 1).1
    let kA : Endo S₂ := Endo.ofSpaceCarrier ⟨⟨A⟩, rfl⟩
    let kB : Endo S₂ := Endo.ofSpaceCarrier ⟨⟨B⟩, rfl⟩
    (Endo.add hS₂ kA kB = kA ↔ B ⊆ A) ∧
      (Endo.add hS₂ kA kB = kB ↔ A ⊆ B) ∧
      Endo.idempLe kA kB := by
  dsimp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, Endo.ext_apply fun _ => rfl⟩
  · have hEq := congrArg FinsetUnion.set (congrFun (congrArg Endo.op h) 1)
    exact Finset.union_eq_left.mp hEq
  · exact Endo.ext_apply fun _ => FinsetUnion.ext (Finset.union_eq_left.mpr h)
  · have hEq := congrArg FinsetUnion.set (congrFun (congrArg Endo.op h) 1)
    exact Finset.union_eq_right.mp hEq
  · exact Endo.ext_apply fun _ => FinsetUnion.ext (Finset.union_eq_right.mpr h)

/-- Full unit group cardinality of `FinsetUnion (Fin 3)`: while union-preserving automorphisms form
`S₃` of order `6` (`finsetUnionAut_bijective`), all unit endomorphisms (arbitrary bijections of the
8-element carrier) form `S₈` of order `8! = 40320`. -/
theorem finsetUnion_all_units_card :
    Fintype.card (Equiv.Perm (FinsetUnion (Fin 3))) = 40320 := by
  rw [Fintype.card_perm, (finsetUnion_semilattice_properties).1]
  decide

/-! ### Section 14: The Space `bool` (Table 1) -/

/-- The two elements of the space `bool`: `T` representing `()` ("true", the neutral element) and
`F` representing `(:)` ("false"). -/
inductive BoolData : Type
  | T : BoolData
  | F : BoolData
  deriving DecidableEq, Repr

namespace BoolData

/-- Finite type instance on `BoolData`. -/
instance instFintype : Fintype BoolData where
  elems := {.T, .F}
  complete x := by cases x <;> decide

/-- Space multiplication on `BoolData` induced by `bool(X ++ Y)`: `()` (`T`) is the two-sided
neutral element and `(:)` (`F`) is absorbing. -/
def mul : BoolData → BoolData → BoolData
  | .T, .T => .T
  | _, _ => .F

instance instCommMonoid : CommMonoid BoolData where
  mul := mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .T
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

end BoolData

/-- Explicit monoid structure on `SpaceCarrier boolDataOp`. -/
instance instMonoidBoolDataCarrier : Monoid (SpaceCarrier boolDataOp) :=
  spaceCarrierMonoid isSpace_boolDataOp.1

/-- Monoid isomorphism identifying `SpaceCarrier boolDataOp` (the carrier of `bool` on
`FreeMonoid Coda`) with `BoolData`. -/
def boolSpaceCarrierEquiv : SpaceCarrier boolDataOp ≃* BoolData where
  toFun x := if (FreeMonoid.toList x.1).isEmpty then .T else .F
  invFun
    | .T => ⟨1, rfl⟩
    | .F => ⟨FreeMonoid.ofList [colonCoda], rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hx : (if (FreeMonoid.toList x.1).isEmpty then (1 : FreeMonoid Coda)
        else FreeMonoid.ofList [colonCoda]) = x.1 := x.2
    split_ifs at hx with h <;> simpa [h] using hx
  right_inv b := by
    cases b <;> rfl
  map_mul' x y := by
    have hmul : (x * y).1 = boolDataOp (x.1 * y.1) := rfl
    have hx : (if (FreeMonoid.toList x.1).isEmpty then (1 : FreeMonoid Coda)
        else FreeMonoid.ofList [colonCoda]) = x.1 := x.2
    have hy : (if (FreeMonoid.toList y.1).isEmpty then (1 : FreeMonoid Coda)
        else FreeMonoid.ofList [colonCoda]) = y.1 := y.2
    split_ifs at hx with h1 <;> split_ifs at hy with h2
    all_goals
      have h1' : x.1 = _ := hx.symm
      have h2' : y.1 = _ := hy.symm
      change (if (FreeMonoid.toList (x * y).1).isEmpty then BoolData.T else BoolData.F) =
        (if (FreeMonoid.toList x.1).isEmpty then BoolData.T else BoolData.F) *
          (if (FreeMonoid.toList y.1).isEmpty then BoolData.T else BoolData.F)
      rw [hmul, h1', h2']
      rfl

/-- The four endomorphisms of `bool`: `ID`, `TRUE` (`const ()`), `FALSE` (`const (:)`), and `NOT`
(`bool · not · bool`). -/
inductive BoolEndo : Type
  | ID : BoolEndo
  | TRUE : BoolEndo
  | FALSE : BoolEndo
  | NOT : BoolEndo
  deriving DecidableEq, Repr

namespace BoolEndo

/-- Finite type instance on `BoolEndo`. -/
instance instFintype : Fintype BoolEndo where
  elems := {.ID, .TRUE, .FALSE, .NOT}
  complete x := by cases x <;> decide

/-- Evaluation of a `BoolEndo` on `BoolData`. -/
def eval : BoolEndo → BoolData → BoolData
  | .ID, x => x
  | .TRUE, _ => .T
  | .FALSE, _ => .F
  | .NOT, .T => .F
  | .NOT, .F => .T

/-- Composition product `f · g` of `bool` endomorphisms. -/
def mul (f g : BoolEndo) : BoolEndo :=
  match f.eval (g.eval .T), f.eval (g.eval .F) with
  | .T, .F => .ID
  | .T, .T => .TRUE
  | .F, .F => .FALSE
  | .F, .T => .NOT

/-- Semiring sum `f ⊕ g` of `bool` endomorphisms. -/
def add (f g : BoolEndo) : BoolEndo :=
  match f.eval .T * g.eval .T, f.eval .F * g.eval .F with
  | .T, .F => .ID
  | .T, .T => .TRUE
  | .F, .F => .FALSE
  | .F, .T => .NOT

end BoolEndo

/-- Explicit equivalence between `BoolEndo` and all functions `BoolData → BoolData`. -/
def boolEndoEquiv : BoolEndo ≃ (BoolData → BoolData) where
  toFun := BoolEndo.eval
  invFun f :=
    match f .T, f .F with
    | .T, .F => .ID
    | .T, .T => .TRUE
    | .F, .F => .FALSE
    | .F, .T => .NOT
  left_inv e := by cases e <;> rfl
  right_inv f := by
    ext x
    cases hT : f .T <;> cases hF : f .F <;> cases x <;>
      simp [BoolEndo.eval, hT, hF]

/-- Semiring equivalence identifying `BoolEndo` with `Endo (DataOp.pass : DataOp BoolData)`. -/
def boolEndoEquivEndo : BoolEndo ≃ Endo (DataOp.pass : DataOp BoolData) :=
  boolEndoEquiv.trans passEndoEquivDataOp.symm

/-- `boolEndoEquivEndo` preserves `1` (`ID`), `0` (`TRUE`), composition (`*`), and space addition
(`Endo.add`). -/
theorem boolEndoEquivEndo_preserves :
    let hBool : IsSpace (DataOp.pass : DataOp BoolData) := (isSpace_pass_null_const 1).1
    boolEndoEquivEndo .ID = Endo.one hBool ∧
      boolEndoEquivEndo .TRUE = Endo.zero hBool ∧
      (∀ f g : BoolEndo,
        boolEndoEquivEndo (f.mul g) = boolEndoEquivEndo f * boolEndoEquivEndo g) ∧
      (∀ f g : BoolEndo,
        boolEndoEquivEndo (f.add g) =
          Endo.add hBool (boolEndoEquivEndo f) (boolEndoEquivEndo g)) := by
  refine ⟨Endo.ext_apply fun x => by cases x <;> rfl,
    Endo.ext_apply fun x => by cases x <;> rfl, ?_, ?_⟩
  · intro f g
    cases f <;> cases g <;> apply Endo.ext_apply <;> intro x <;> cases x <;> rfl
  · intro f g
    cases f <;> cases g <;> apply Endo.ext_apply <;> intro x <;> cases x <;> rfl

/-- `DataOp.pass` on `BoolData` is a field space: every proper subspace (`s ≠ 1_bool`) is a
constant (`TRUE` or `FALSE`). -/
theorem isFieldSpace_boolData :
    IsFieldSpace (isSpace_pass_null_const (1 : BoolData)).1 := by
  intro s hs hne
  have hs_eq : s = boolEndoEquivEndo (boolEndoEquivEndo.symm s) :=
    (boolEndoEquivEndo.apply_symm_apply s).symm
  cases he : boolEndoEquivEndo.symm s
  · exfalso
    apply hne
    rw [hs_eq, he]
    exact boolEndoEquivEndo_preserves.1
  · rw [hs_eq, he]
    exact Endo.ext_apply fun _ => rfl
  · rw [hs_eq, he]
    exact Endo.ext_apply fun _ => rfl
  · exfalso
    have hidemp := congrFun hs.isIdempotent .T
    rw [hs_eq, he] at hidemp
    revert hidemp
    decide

/-- Complete verification of all 16 multiplication entries and all 16 addition entries for `ID`,
`TRUE`, `FALSE`, and `NOT`. -/
theorem boolEndo_table1 :
    (∀ g : BoolEndo, BoolEndo.ID.mul g = g) ∧
      (∀ g : BoolEndo, BoolEndo.TRUE.mul g = .TRUE) ∧
      (∀ g : BoolEndo, BoolEndo.FALSE.mul g = .FALSE) ∧
      BoolEndo.NOT.mul .ID = .NOT ∧
      BoolEndo.NOT.mul .TRUE = .FALSE ∧
      BoolEndo.NOT.mul .FALSE = .TRUE ∧
      BoolEndo.NOT.mul .NOT = .ID ∧
      BoolEndo.ID.add .ID = .ID ∧
      BoolEndo.ID.add .TRUE = .ID ∧
      BoolEndo.ID.add .FALSE = .FALSE ∧
      BoolEndo.ID.add .NOT = .FALSE ∧
      (∀ g : BoolEndo, BoolEndo.TRUE.add g = g) ∧
      (∀ g : BoolEndo, BoolEndo.FALSE.add g = .FALSE) ∧
      BoolEndo.NOT.add .ID = .FALSE ∧
      BoolEndo.NOT.add .TRUE = .NOT ∧
      BoolEndo.NOT.add .FALSE = .FALSE ∧
      BoolEndo.NOT.add .NOT = .NOT := by
  decide

/-- Structural properties of the `bool` semiring:
(1) `Fintype.card (BoolData → BoolData) = 4`,
(2) `f ⊕ g = g ⊕ f` and `f ⊕ f = f` (semilattice space),
(3) the subspaces of `bool` (which also coincide with its homomorphisms) are `{ID, TRUE, FALSE}`
(so the only proper subspaces are the constants `TRUE` and `FALSE`, making `bool` a field space),
(4) the units of `bool` are `{ID, NOT}`,
(5) the endomorphisms commuting with all units `{ID, NOT}` are `{ID, NOT}`, and `ID` is the unique
central homomorphism (and unique element commuting with all endomorphisms) of `bool`, while
`0_bool = TRUE` does not commute with `NOT`. -/
theorem boolSpace_properties :
    Fintype.card (BoolData → BoolData) = 4 ∧
      (∀ f g : BoolEndo, f.add g = g.add f) ∧
      (∀ f : BoolEndo, f.add f = f) ∧
      (∀ s : BoolEndo,
        (s.mul s = s ∧ ∀ x y : BoolData, s.eval (x * y) = s.eval (s.eval x * s.eval y)) ↔
          s = .ID ∨ s = .TRUE ∨ s = .FALSE) ∧
      (∀ h : BoolEndo,
        (∀ x y : BoolData, h.eval (x * y) = h.eval x * h.eval y) ↔
          h = .ID ∨ h = .TRUE ∨ h = .FALSE) ∧
      (∀ u : BoolEndo, (∃ v : BoolEndo, u.mul v = .ID ∧ v.mul u = .ID) ↔
        u = .ID ∨ u = .NOT) ∧
      (∀ c : BoolEndo, (∀ u : BoolEndo, (u = .ID ∨ u = .NOT) → c.mul u = u.mul c) ↔
        c = .ID ∨ c = .NOT) ∧
      (∀ c : BoolEndo, (∀ f : BoolEndo, c.mul f = f.mul c) ↔ c = .ID) := by
  refine ⟨by rw [Fintype.card_fun]; decide, by decide⟩

/-- Section 8 (`space.tex:538`) and Section 14 (`space.tex:827–828`) ambient properties of
`boolDataOp` inside `pass` on `FreeMonoid Coda`: `boolDataOp` is algebraic and a semilattice space,
is not distributive and not a homomorphism of `pass`, and is neither central nor
automorphism-central in `Endo pass` (since the coda-swap automorphism exchanging `(:)` and `(:(:))`
does not commute with `boolDataOp`). -/
theorem boolDataOp_pass_properties :
    let hPass : IsSpace (DataOp.pass : DataOp (FreeMonoid Coda)) := (isSpace_pass_null_const 1).1
    let boolEndo : Endo (DataOp.pass : DataOp (FreeMonoid Coda)) := ⟨boolDataOp, rfl, rfl⟩
    DataOp.IsAlgebraic boolDataOp ∧
      IsSemilatticeSpace isSpace_boolDataOp.1 ∧
      IsSemilatticeSpace (isSpace_pass_null_const (1 : BoolData)).1 ∧
      ¬ DataOp.IsDistributive boolDataOp ∧
      ¬ Endo.IsHom hPass boolEndo ∧
      ¬ Endo.IsCentral hPass boolEndo ∧
      ¬ Endo.IsAutCentral hPass boolEndo := by
  dsimp
  set hPass : IsSpace (DataOp.pass : DataOp (FreeMonoid Coda)) := (isSpace_pass_null_const 1).1
  set boolEndo : Endo (DataOp.pass : DataOp (FreeMonoid Coda)) := ⟨boolDataOp, rfl, rfl⟩
  have halg : DataOp.IsAlgebraic boolDataOp := isSpace_boolDataOp.2
  have hSemiOp : IsSemilatticeSpace isSpace_boolDataOp.1 := by
    refine ⟨halg, fun f => Endo.ext_apply fun X => ?_⟩
    simp only [Endo.add_apply]
    have hfx : boolDataOp (f.op X) = f.op X := f.space_apply X
    change boolDataOp (f.op X * f.op X) = f.op X
    rw [← hfx]
    by_cases h : (FreeMonoid.toList (f.op X)).isEmpty = true
    · have h1 : boolDataOp (f.op X) = 1 := by
        change (if (FreeMonoid.toList (f.op X)).isEmpty then (1 : FreeMonoid Coda)
          else FreeMonoid.ofList [colonCoda]) = 1
        simp only [h, ↓reduceIte]
      rw [h1]
      rfl
    · have h2 : boolDataOp (f.op X) = FreeMonoid.ofList [colonCoda] := by
        change (if (FreeMonoid.toList (f.op X)).isEmpty then (1 : FreeMonoid Coda)
          else FreeMonoid.ofList [colonCoda]) = FreeMonoid.ofList [colonCoda]
        simp only [h]; rfl
      rw [h2]
      rfl
  have hSemiBool : IsSemilatticeSpace (isSpace_pass_null_const (1 : BoolData)).1 := by
    refine ⟨fun x y => mul_comm x y, fun f => Endo.ext_apply fun x => ?_⟩
    simp only [Endo.add_apply, DataOp.pass_apply]
    cases f.op x <;> rfl
  have hNotDist : ¬ DataOp.IsDistributive boolDataOp := by
    intro hdist
    have h := congrArg (fun X => (FreeMonoid.toList X).length)
      (hdist (FreeMonoid.of colonCoda) (FreeMonoid.of colonCoda))
    have hL : (FreeMonoid.toList
        (boolDataOp (FreeMonoid.of colonCoda * FreeMonoid.of colonCoda))).length = 1 := rfl
    have hR : (FreeMonoid.toList
        (boolDataOp (FreeMonoid.of colonCoda) * boolDataOp (FreeMonoid.of colonCoda))).length = 2 :=
      rfl
    omega
  have hNotHom : ¬ Endo.IsHom hPass boolEndo := by
    intro hhom
    exact hNotDist
      (((distributiveSpace_add_and_hom_iff hPass (fun _ _ => rfl)).2 boolEndo).mp hhom)
  let c1 : Coda := Coda.mk [] [colonCoda]
  have hcNe : c1 ≠ colonCoda := by
    intro h
    have hlen : c1.right.length = colonCoda.right.length :=
      congrArg (fun c => c.right.length) h
    change 1 = 0 at hlen
    omega
  let swapCoda : Coda → Coda := fun c =>
    if c = colonCoda then c1 else if c = c1 then colonCoda else c
  have hswap_invol : ∀ c, swapCoda (swapCoda c) = c := fun c => by
    simp only [swapCoda]
    by_cases h1 : c = colonCoda
    · simp [h1, hcNe]
    · by_cases h2 : c = c1
      · simp [h2, hcNe]
      · simp [h1, h2]
  let u : Endo (DataOp.pass : DataOp (FreeMonoid Coda)) :=
    ⟨fun X => FreeMonoid.map swapCoda X, rfl, rfl⟩
  have huu : u * u = Endo.one hPass := Endo.ext_apply fun X => by
    change FreeMonoid.map swapCoda (FreeMonoid.map swapCoda X) = X
    rw [← MonoidHom.comp_apply, ← FreeMonoid.map_comp]
    have hcomp : swapCoda ∘ swapCoda = id := funext hswap_invol
    rw [hcomp, FreeMonoid.map_id, MonoidHom.id_apply]
  have huUnit : Endo.IsUnitEndo hPass u := ⟨u, huu, huu⟩
  have huHom : Endo.IsHom hPass u :=
    ((distributiveSpace_add_and_hom_iff hPass (fun _ _ => rfl)).2 u).mpr fun X Y =>
      map_mul (FreeMonoid.map swapCoda) X Y
  have hNotComm : boolEndo * u ≠ u * boolEndo := fun hEq => by
    have h1 := congrFun (congrArg Endo.op hEq) (FreeMonoid.of colonCoda)
    have hL : (boolEndo * u).op (FreeMonoid.of colonCoda) = FreeMonoid.of colonCoda := by
      change boolDataOp (FreeMonoid.map swapCoda (FreeMonoid.of colonCoda)) =
        FreeMonoid.of colonCoda
      rw [FreeMonoid.map_of]
      rfl
    have hR : (u * boolEndo).op (FreeMonoid.of colonCoda) = FreeMonoid.of c1 := by
      change FreeMonoid.map swapCoda (boolDataOp (FreeMonoid.of colonCoda)) = FreeMonoid.of c1
      have hb : boolDataOp (FreeMonoid.of colonCoda) = FreeMonoid.of colonCoda := rfl
      rw [hb, FreeMonoid.map_of]
      simp [swapCoda]
    rw [hL, hR] at h1
    exact hcNe (FreeMonoid.of_injective h1).symm
  have hNotAutCent : ¬ Endo.IsAutCentral hPass boolEndo := fun hAC =>
    hNotComm (hAC u huUnit huHom)
  have hNotCent : ¬ Endo.IsCentral hPass boolEndo := fun hC =>
    hNotComm (hC u huUnit)
  exact ⟨halg, hSemiOp, hSemiBool, hNotDist, hNotHom, hNotCent, hNotAutCent⟩

/-- Classification of 2-element monoids on `BoolData` with identity `T`: every binary operation
`op` on `BoolData` with two-sided identity `T` satisfies either `op F F = F` (the semilattice
monoid of `bool`) or `op F F = T` (the group `ZMod 2` of `rem(2, 2)`). -/
theorem twoElemMonoid_classification (op : BoolData → BoolData → BoolData)
    (h1L : ∀ x, op .T x = x) (h1R : ∀ x, op x .T = x) :
    (∀ x y, op x y = x * y) ∨
      (op .T .T = .T ∧ op .T .F = .F ∧ op .F .T = .F ∧ op .F .F = .T) := by
  cases hFF : op .F .F
  · right
    exact ⟨h1L .T, h1L .F, h1R .F, rfl⟩
  · left
    intro x y
    cases x <;> cases y
    · exact h1L .T
    · exact h1L .F
    · exact h1R .F
    · exact hFF

/-- The 2-element parity operator on `PureData`: maps even-length sequences to `[]` and odd-length
sequences to `[colonCoda]`. -/
def evenOddDataOp : DataOp PureData := fun X =>
  if X.length % 2 = 0 then [] else [colonCoda]

/-- `evenOddDataOp` is a space on `PureData`. -/
theorem isSpace_evenOddDataOp : IsSpace evenOddDataOp := by
  have hlen : ∀ X : PureData, (evenOddDataOp X).length % 2 = X.length % 2 := fun X => by
    dsimp [evenOddDataOp]
    split_ifs with h <;> simp [h]
    omega
  intro X Y
  constructor
  · change (if (X ++ Y).length % 2 = 0 then [] else [colonCoda]) =
      (if (evenOddDataOp X ++ Y).length % 2 = 0 then [] else [colonCoda])
    have hmod : (evenOddDataOp X ++ Y).length % 2 = (X ++ Y).length % 2 := by
      rw [List.length_append, List.length_append, Nat.add_mod, hlen, ← Nat.add_mod]
    rw [hmod]
  · change (if (X ++ Y).length % 2 = 0 then [] else [colonCoda]) =
      (if (X ++ evenOddDataOp Y).length % 2 = 0 then [] else [colonCoda])
    have hmod : (X ++ evenOddDataOp Y).length % 2 = (X ++ Y).length % 2 := by
      rw [List.length_append, List.length_append, Nat.add_mod, hlen, ← Nat.add_mod]
    rw [hmod]

/-- Explicit monoid structure on `SpaceCarrier evenOddDataOp`. -/
instance instMonoidEvenOddCarrier : Monoid (SpaceCarrier evenOddDataOp) :=
  spaceCarrierMonoid isSpace_evenOddDataOp

/-- Equivalence identifying `SpaceCarrier evenOddDataOp` with `Multiplicative (ZMod 2)`. -/
def evenOddCarrierEquiv : SpaceCarrier evenOddDataOp ≃ Multiplicative (ZMod 2) where
  toFun x := if x.1.length % 2 = 0 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  invFun z :=
    if Multiplicative.toAdd z = 0 then ⟨[], rfl⟩ else ⟨[colonCoda], rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.2
    dsimp [evenOddDataOp] at hx
    split_ifs at hx <;> simp [← hx]
  right_inv z := by
    have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
      generalize Multiplicative.toAdd z = a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz with h0 | h1
    · simp [h0, ← Multiplicative.toAdd.injective.eq_iff]
    · simp [h1, ← Multiplicative.toAdd.injective.eq_iff]

/-- Finite type instance on `SpaceCarrier evenOddDataOp` transferred from `ZMod 2`. -/
instance instFintypeEvenOddCarrier : Fintype (SpaceCarrier evenOddDataOp) :=
  Fintype.ofEquiv (ZMod 2) (evenOddCarrierEquiv.trans Multiplicative.toAdd).symm

/-- Explicit counterexample on `PureData` to the claim that `bool` is the unique 2-element space:
`evenOddDataOp` has `2` elements in `SpaceCarrier evenOddDataOp`, yet is isomorphic to
`Multiplicative (ZMod 2)` rather than `BoolData`. -/
theorem evenOddDataOp_two_elem_not_iso_bool :
    Fintype.card (SpaceCarrier evenOddDataOp) = 2 ∧
      ¬ Nonempty (SpaceCarrier evenOddDataOp ≃* BoolData) ∧
      Nonempty (SpaceCarrier evenOddDataOp ≃* Multiplicative (ZMod 2)) := by
  have hcard : Fintype.card (SpaceCarrier evenOddDataOp) = 2 := by
    rw [Fintype.card_congr (evenOddCarrierEquiv.trans Multiplicative.toAdd)]
    decide
  refine ⟨hcard, ?_, ?_⟩
  · rintro ⟨e⟩
    let x : SpaceCarrier evenOddDataOp := ⟨[colonCoda], rfl⟩
    have hx_ne : x ≠ 1 := fun h => by
      have h1 : [colonCoda] = ([] : PureData) := congrArg Subtype.val h
      cases h1
    have hxx : x * x = 1 := Subtype.ext <| by
      have hmul : (x * x).1 = evenOddDataOp (x.1 ++ x.1) := rfl
      have hone : (1 : SpaceCarrier evenOddDataOp).1 = [] := rfl
      rw [hmul, hone]
      simp [x, evenOddDataOp]
    have hex_ne : e x ≠ .T := fun h => hx_ne (e.injective (h.trans (map_one e).symm))
    have hex_eq : e x = .F := by
      cases hval : e x with
      | T => exact (hex_ne hval).elim
      | F => rfl
    have h1 := map_mul e x x
    rw [hxx, map_one, hex_eq] at h1
    cases h1
  · refine ⟨{ evenOddCarrierEquiv with map_mul' := ?_ }⟩
    intro x y
    have hmul : (x * y).1 = evenOddDataOp (x.1 ++ y.1) := rfl
    have hx := x.2
    have hy := y.2
    dsimp [evenOddDataOp] at hx hy
    split_ifs at hx with h1 <;> split_ifs at hy with h2
    all_goals
      have h1' : x.1 = _ := hx.symm
      have h2' : y.1 = _ := hy.symm
      change (if (x * y).1.length % 2 = 0 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) =
        (if x.1.length % 2 = 0 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) *
          (if y.1.length % 2 = 0 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1)
      rw [hmul, h1', h2']
      decide

/-- Classification of 2-element spaces over any data monoid `D`: if `SpaceCarrier S` has
cardinality `2`, then `(SpaceCarrier S, *_S)` is isomorphic as a monoid to either `BoolData` or
`Multiplicative (ZMod 2)`, and it is isomorphic to `BoolData` if and only if `S` satisfies
semilattice idempotence `f ⊕_S f = f` for all `f : Endo S`. -/
theorem twoElemSpace_classification {D : Type*} [Monoid D] {S : DataOp D}
    (hS : IsSpace S) [Fintype (SpaceCarrier S)] (hcard : Fintype.card (SpaceCarrier S) = 2) :
    let : Monoid (SpaceCarrier S) := spaceCarrierMonoid hS
    (Nonempty (SpaceCarrier S ≃* BoolData) ∨
        Nonempty (SpaceCarrier S ≃* Multiplicative (ZMod 2))) ∧
      (Nonempty (SpaceCarrier S ≃* BoolData) ↔ ∀ f : Endo S, Endo.add hS f f = f) := by
  classical
  let : Monoid (SpaceCarrier S) := spaceCarrierMonoid hS
  rcases Finset.card_eq_two.mp (show (Finset.univ : Finset (SpaceCarrier S)).card = 2 from hcard)
    with ⟨u, v, huv, huniv⟩
  have huv_all : ∀ x : SpaceCarrier S, x = u ∨ x = v := fun x => by
    have hx : x ∈ ({u, v} : Finset (SpaceCarrier S)) := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hExA : ∃ a : SpaceCarrier S, a ≠ 1 ∧ ∀ x : SpaceCarrier S, x = 1 ∨ x = a := by
    rcases huv_all 1 with h1u | h1v
    · refine ⟨v, h1u ▸ huv.symm, fun x => ?_⟩
      simpa [h1u] using huv_all x
    · refine ⟨u, h1v ▸ huv, fun x => ?_⟩
      rcases huv_all x with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl h1v.symm
  rcases hExA with ⟨a, ha1, hall⟩
  have hBoolOfIdemp : a * a = a → Nonempty (SpaceCarrier S ≃* BoolData) := fun haa => by
    refine ⟨{
      toFun := fun x => if x = 1 then .T else .F
      invFun := fun b => match b with | .T => 1 | .F => a
      left_inv := fun x => by
        rcases hall x with rfl | rfl <;> simp [ha1]
      right_inv := fun b => by
        cases b <;> simp [ha1]
      map_mul' := fun x y => by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
          simp only [one_mul, mul_one, haa, ha1, ↓reduceIte] <;> rfl
    }⟩
  have hZ2OfInv : a * a = 1 → Nonempty (SpaceCarrier S ≃* Multiplicative (ZMod 2)) := fun haa => by
    refine ⟨{
      toFun := fun x => if x = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
      invFun := fun z => if Multiplicative.toAdd z = 0 then 1 else a
      left_inv := fun x => by
        rcases hall x with rfl | rfl <;> simp [ha1]
      right_inv := fun z => by
        have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
          generalize Multiplicative.toAdd z = c
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hz with h0 | h1
        · simp [h0, ← Multiplicative.toAdd.injective.eq_iff]
        · simp [h1, ha1, ← Multiplicative.toAdd.injective.eq_iff]
      map_mul' := fun x y => by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
          simp only [one_mul, mul_one, haa, ha1, ↓reduceIte] <;> decide
    }⟩
  refine ⟨?_, ?_⟩
  · rcases hall (a * a) with h1 | haa
    · exact Or.inr (hZ2OfInv h1)
    · exact Or.inl (hBoolOfIdemp haa)
  · constructor
    · rintro ⟨e⟩ f
      apply Endo.ext_apply
      intro X
      let x : SpaceCarrier S := ⟨f.op X, f.space_apply X⟩
      have hxx : x * x = x := e.injective <| by
        rw [map_mul]
        cases e x <;> rfl
      exact congrArg Subtype.val hxx
    · intro hAddIdemp
      have hfa := hAddIdemp (Endo.ofSpaceCarrier a)
      have haa : a * a = a := Subtype.ext (congrFun (congrArg Endo.op hfa) 1)
      exact hBoolOfIdemp haa

end Papers.arxiv_2508_14271
