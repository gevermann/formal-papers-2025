module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Krokhin, Danny Vagnozzi,
   "Approximating 1-in-3 SAT by linearly ordered hypergraph 3-colouring is NP-hard",
   arXiv:2508.14606, https://arxiv.org/abs/2508.14606. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14606.PCSP
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.Hypergraph.KneserColoring.ZpTucker

/-!
# Polymorphisms of `(LO_2, LO_3)`, Recolouring, Saturation, and the Kneser Lemma

Formalizes Sections 3.1–3.3 (`main.tex:324-478`) of arXiv:2508.14606:

- Subset-view carrier `PolLO23 n` of `n`-ary polymorphisms of `(LO_2, LO_3)`, with explicit
  equivalence `polLO23Equiv` to `Polymorphism (loTemplate (by decide : 2 ≤ 3)) n`.
- `i`-sets, boolean sets, small `2`-sets (`card ≤ 3`), boolean partitions, recolouring, static
  boolean sets, recoloured projections, upwards closure, saturation, pure saturation, minimal
  `2`-sets, and the union `minTwoSetUnion f` (`T_f`).
- Lemma `lem:kneser` (`exists_small_nonzero_set`, via Lovász's Kneser chromatic number theorem
  `SimpleGraph.exists_monochromatic_edge_kneserGraph`).
- Lemma `lem:static` (`isStatic_iff_exists_booleanPartition`).
- Lemma `lem:2set` (`not_disjoint_twoSets`, `empty_ne_two`, `isRecolorableTo_two_iff` with the
  non-empty hypothesis, plus the compiling counterexample `lem_2set_literal_counterexample` for
  `X = ∅` on the 1-ary projection).
- Lemma `lem:upwards_closure`, Lemma `lem:complementarity`, Corollary `cor:lift`, the
  characterization `isSaturation_iff`, Lemma `lem:boolean_recolouring`, Lemma
  `lem:unique_saturation2`, and `seven_le_card_minTwoSetUnion`.
-/

public section

namespace Papers.arxiv_2508_14606

open Finset

/-! ### Subset View of `Pol(LO_2, LO_3)` -/

/-- The `(LO_2, LO_3)` PCSP template. -/
@[expose]
def lo23Template : PCSPTemplate Unit ternaryArity (Fin 2) (Fin 3) :=
  loTemplate (by decide : 2 ≤ 3)

/-- An `n`-ary polymorphism of `(LO_2, LO_3)` in the subset representation `2^[n] → {0, 1, 2}`:
for every 3-partition `(X, Y, Z)` of `Fin n`, `(f X, f Y, f Z) ∈ LO_3` (`main.tex:329-341`). -/
@[ext]
structure PolLO23 (n : ℕ) where
  /-- Color assigned to each subset of `Fin n`. -/
  toFun : Finset (Fin n) → Fin 3
  /-- Polymorphism condition on 3-partitions of `Fin n`. -/
  map_partition' : ∀ X Y Z : Finset (Fin n), IsPartition3 X Y Z →
    ![toFun X, toFun Y, toFun Z] ∈ loRel 3

instance {n : ℕ} : FunLike (PolLO23 n) (Finset (Fin n)) (Fin 3) where
  coe := PolLO23.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Polymorphism condition on 3-partitions of `Fin n`. -/
theorem PolLO23.map_partition {n : ℕ} (f : PolLO23 n) {X Y Z : Finset (Fin n)}
    (hP : IsPartition3 X Y Z) :
    ![f X, f Y, f Z] ∈ loRel 3 :=
  f.map_partition' X Y Z hP

/-- Convert a matrix-form polymorphism of `(LO_2, LO_3)` to its subset form. -/
def Polymorphism.toPolLO23 {n : ℕ} (f : Polymorphism lo23Template n) : PolLO23 n where
  toFun S := f (subsetToTuple S)
  map_partition' X Y Z hP := by
    have h := f.map_rel () ![subsetToTuple X, subsetToTuple Y, subsetToTuple Z]
      (partition3_to_lo2_matrix hP)
    have hvec : (fun i : Fin 3 ↦ f (![subsetToTuple X, subsetToTuple Y, subsetToTuple Z] i)) =
        ![f (subsetToTuple X), f (subsetToTuple Y), f (subsetToTuple Z)] := by
      funext i; fin_cases i <;> rfl
    change ![f (subsetToTuple X), f (subsetToTuple Y), f (subsetToTuple Z)] ∈ loRel 3
    rw [← hvec]
    exact h

/-- Convert a subset-form polymorphism of `(LO_2, LO_3)` to its matrix form. -/
def PolLO23.toPolymorphism {n : ℕ} (f : PolLO23 n) : Polymorphism lo23Template n where
  toFun a := f (tupleToSubset a)
  map_rel' _ M hM := by
    let X := tupleToSubset (M 0)
    let Y := tupleToSubset (M 1)
    let Z := tupleToSubset (M 2)
    have hP : IsPartition3 X Y Z := by
      refine ⟨Finset.disjoint_left.2 ?_, Finset.disjoint_left.2 ?_,
        Finset.disjoint_left.2 ?_, Finset.eq_univ_iff_forall.2 ?_⟩
      · intro j hjX hjY
        simp only [X, Y, mem_tupleToSubset] at hjX hjY
        rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, h1, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
          simp_all
      · intro j hjX hjZ
        simp only [X, Z, mem_tupleToSubset] at hjX hjZ
        rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, _, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
          simp_all
      · intro j hjY hjZ
        simp only [Y, Z, mem_tupleToSubset] at hjY hjZ
        rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩ <;>
          simp_all
      · intro j
        simp only [X, Y, Z, mem_union, mem_tupleToSubset]
        rcases (mem_loRel_two_iff _).mp (hM j) with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    have h := f.map_partition hP
    have hvec : (fun i : Fin 3 ↦ f.toFun (tupleToSubset (M i))) = ![f X, f Y, f Z] := by
      funext i; fin_cases i <;> rfl
    change (fun i : Fin 3 ↦ f.toFun (tupleToSubset (M i))) ∈ loRel 3
    rw [hvec]
    exact h

/-- Explicit equivalence between matrix-form and subset-form `n`-ary polymorphisms of
`(LO_2, LO_3)` (`main.tex:330`). -/
def polLO23Equiv (n : ℕ) : Polymorphism lo23Template n ≃ PolLO23 n where
  toFun := Polymorphism.toPolLO23
  invFun := PolLO23.toPolymorphism
  left_inv f := by
    apply Polymorphism.ext; funext a
    change f (subsetToTuple (tupleToSubset a)) = f a
    rw [subsetToTuple_tupleToSubset]
  right_inv f := by
    apply PolLO23.ext; funext S
    change f (tupleToSubset (subsetToTuple S)) = f S
    rw [tupleToSubset_subsetToTuple]

/-- Preimage of a subset under a minor map `π : Fin n → Fin m`. -/
@[expose]
def finPreimage {n m : ℕ} (π : Fin n → Fin m) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ π i ∈ S

/-- Membership in `finPreimage`. -/
@[simp]
theorem mem_finPreimage {n m : ℕ} {π : Fin n → Fin m} {S : Finset (Fin m)} {i : Fin n} :
    i ∈ finPreimage π S ↔ π i ∈ S := by
  simp [finPreimage]

/-- `finPreimage` preserves disjointness. -/
theorem disjoint_finPreimage {n m : ℕ} (π : Fin n → Fin m) {A B : Finset (Fin m)}
    (hAB : Disjoint A B) : Disjoint (finPreimage π A) (finPreimage π B) :=
  Finset.disjoint_left.2 fun _ ha hb ↦
    Finset.disjoint_left.1 hAB (mem_finPreimage.1 ha) (mem_finPreimage.1 hb)

/-- `finPreimage` commutes with unions. -/
@[simp]
theorem finPreimage_union {n m : ℕ} (π : Fin n → Fin m) (A B : Finset (Fin m)) :
    finPreimage π (A ∪ B) = finPreimage π A ∪ finPreimage π B := by
  ext i; simp

/-- `finPreimage` commutes with complements. -/
@[simp]
theorem finPreimage_compl {n m : ℕ} (π : Fin n → Fin m) (A : Finset (Fin m)) :
    finPreimage π Aᶜ = (finPreimage π A)ᶜ := by
  ext i; simp

/-- `finPreimage` preserves `Finset.univ`. -/
@[simp]
theorem finPreimage_univ {n m : ℕ} (π : Fin n → Fin m) :
    finPreimage π Finset.univ = Finset.univ := by
  ext i; simp

/-- `finPreimage` is monotone. -/
theorem finPreimage_mono {n m : ℕ} (π : Fin n → Fin m) {A B : Finset (Fin m)} (h : A ⊆ B) :
    finPreimage π A ⊆ finPreimage π B :=
  fun _ hi ↦ mem_finPreimage.2 (h (mem_finPreimage.1 hi))

/-- `finPreimage` preserves 3-partitions. -/
theorem isPartition3_finPreimage {n m : ℕ} (π : Fin n → Fin m) {X Y Z : Finset (Fin m)}
    (hP : IsPartition3 X Y Z) :
    IsPartition3 (finPreimage π X) (finPreimage π Y) (finPreimage π Z) :=
  ⟨disjoint_finPreimage π hP.1, disjoint_finPreimage π hP.2.1, disjoint_finPreimage π hP.2.2.1,
    by rw [← finPreimage_union, ← finPreimage_union, hP.2.2.2, finPreimage_univ]⟩

/-- Minor of a `PolLO23` polymorphism along `π : Fin n → Fin m` (`main.tex:330-331`). -/
def PolLO23.minor {n m : ℕ} (f : PolLO23 n) (π : Fin n → Fin m) : PolLO23 m where
  toFun S := f (finPreimage π S)
  map_partition' _ _ _ hP := f.map_partition (isPartition3_finPreimage π hP)

/-- Evaluation of `PolLO23.minor`. -/
@[simp]
theorem PolLO23.minor_apply {n m : ℕ} (f : PolLO23 n) (π : Fin n → Fin m) (S : Finset (Fin m)) :
    f.minor π S = f (finPreimage π S) := by
  exact rfl

/-- Compatibility of `polLO23Equiv` with minor formation. -/
theorem polLO23Equiv_minor {n m : ℕ} (f : Polymorphism lo23Template n) (π : Fin n → Fin m) :
    polLO23Equiv m (f.minor π) = (polLO23Equiv n f).minor π := by
  apply PolLO23.ext; funext S
  change f.minor π (subsetToTuple S) = f (subsetToTuple (finPreimage π S))
  rw [Polymorphism.minor_apply]
  congr 1
  funext i
  by_cases hi : π i ∈ S <;> simp [hi]

/-- Every polymorphism of `(LO_2, LO_3)` has positive arity `1 ≤ n`. -/
theorem PolLO23.arity_pos {n : ℕ} (f : PolLO23 n) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have hP : IsPartition3 (∅ : Finset (Fin 0)) ∅ ∅ := by
    refine ⟨by simp, by simp, by simp, ?_⟩
    ext i; exact Fin.elim0 i
  have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hlo
  rcases hlo with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ | ⟨h2, h0, _⟩ |
    ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ | ⟨h2, h0, _⟩
  · exact h1 h0
  · exact h0 h1
  · exact h0 h2
  · exact absurd (h0.symm.trans h1) (by decide)
  · exact absurd (h1.symm.trans h0) (by decide)
  · exact absurd (h2.symm.trans h0) (by decide)

/-- The `t`-th `n`-ary projection as a polymorphism of `(LO_2, LO_3)` (`main.tex:342`). -/
def PolLO23.proj {n : ℕ} (t : Fin n) : PolLO23 n where
  toFun S := if t ∈ S then 1 else 0
  map_partition' X Y Z hP := by
    rw [mem_loRel_three_iff]
    have ht : t ∈ X ∪ Y ∪ Z := by rw [hP.2.2.2]; exact mem_univ t
    simp only [mem_union] at ht
    rcases ht with (htX | htY) | htZ
    · have hY : t ∉ Y := Finset.disjoint_left.mp hP.1 htX
      have hZ : t ∉ Z := Finset.disjoint_left.mp hP.2.1 htX
      right; right; right; left; simp [htX, hY, hZ]
    · have hX : t ∉ X := Finset.disjoint_right.mp hP.1 htY
      have hZ : t ∉ Z := Finset.disjoint_left.mp hP.2.2.1 htY
      right; right; right; right; left; simp [hX, htY, hZ]
    · have hX : t ∉ X := Finset.disjoint_right.mp hP.2.1 htZ
      have hY : t ∉ Y := Finset.disjoint_right.mp hP.2.2.1 htZ
      right; right; right; right; right; simp [hX, hY, htZ]

/-- Evaluation of `PolLO23.proj`. -/
@[simp]
theorem PolLO23.proj_apply {n : ℕ} (t : Fin n) (S : Finset (Fin n)) :
    PolLO23.proj t S = if t ∈ S then 1 else 0 := by
  exact rfl

/-! ### Core Predicates: Boolean Sets, Small `2`-Sets, Recolouring, Static Sets, Saturation -/

/-- A subset `X` is a boolean set of `f` if `f X ∈ {0, 1}`, i.e. `f X ≠ 2` (`main.tex:331`). -/
@[expose]
def IsBooleanSet {n : ℕ} (f : PolLO23 n) (X : Finset (Fin n)) : Prop :=
  f X ≠ 2

/-- Boolean sets take value `0` or `1`. -/
theorem IsBooleanSet.eq_zero_or_one {n : ℕ} {f : PolLO23 n} {X : Finset (Fin n)}
    (h : IsBooleanSet f X) : f X = 0 ∨ f X = 1 := by
  have hlt := (f X).2
  have hne : (f X).1 ≠ 2 := fun h2 ↦ h (Fin.ext h2)
  rcases (by omega : (f X).1 = 0 ∨ (f X).1 = 1) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

/-- Boolean sets of a minor correspond to boolean preimages. -/
@[simp]
theorem isBooleanSet_minor_iff {n m : ℕ} {f : PolLO23 n} {π : Fin n → Fin m}
    {X : Finset (Fin m)} :
    IsBooleanSet (f.minor π) X ↔ IsBooleanSet f (finPreimage π X) :=
  Iff.rfl

/-- A `2`-set `X` is small if it has at most `3` elements (`main.tex:332`). -/
@[expose]
def IsSmallTwoSet {n : ℕ} (f : PolLO23 n) (X : Finset (Fin n)) : Prop :=
  f X = 2 ∧ X.card ≤ 3

/-- A polymorphism `f` has no small `2`-sets if every `2`-set has at least `4` elements. -/
@[expose]
def NoSmallTwoSets {n : ℕ} (f : PolLO23 n) : Prop :=
  ∀ X : Finset (Fin n), f X = 2 → 4 ≤ X.card

/-- Equivalent characterization of `NoSmallTwoSets` as nonexistence of small `2`-sets. -/
theorem noSmallTwoSets_iff {n : ℕ} (f : PolLO23 n) :
    NoSmallTwoSets f ↔ ¬ ∃ X, IsSmallTwoSet f X := by
  constructor
  · rintro h ⟨X, hX2, hX3⟩
    have := h X hX2; omega
  · intro h X hX2
    by_contra hlt
    exact h ⟨X, hX2, by omega⟩

/-- If `f` has no small `2`-sets, every subset of size at most `3` is boolean. -/
theorem NoSmallTwoSets.isBooleanSet_of_card_le_three {n : ℕ} {f : PolLO23 n}
    (hf : NoSmallTwoSets f) {X : Finset (Fin n)} (hX : X.card ≤ 3) :
    IsBooleanSet f X := fun h2 ↦ by
  have := hf X h2; omega

/-- A 3-partition `(X, Y, Z)` of `Fin n` is a boolean partition for `f` if all three parts are
boolean sets (equivalently `{f X, f Y, f Z} = {0, 1}`, `main.tex:342`). -/
@[expose]
def IsBooleanPartition {n : ℕ} (f : PolLO23 n) (X Y Z : Finset (Fin n)) : Prop :=
  IsPartition3 X Y Z ∧ IsBooleanSet f X ∧ IsBooleanSet f Y ∧ IsBooleanSet f Z

/-- In a boolean partition, exactly one part is a `1`-set and the other two are `0`-sets. -/
theorem IsBooleanPartition.values {n : ℕ} {f : PolLO23 n} {X Y Z : Finset (Fin n)}
    (h : IsBooleanPartition f X Y Z) :
    (f X = 1 ∧ f Y = 0 ∧ f Z = 0) ∨
    (f X = 0 ∧ f Y = 1 ∧ f Z = 0) ∨
    (f X = 0 ∧ f Y = 0 ∧ f Z = 1) := by
  have hlo := (mem_loRel_three_iff _).mp (f.map_partition h.1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hlo
  rcases hlo with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | h3 | h4 | h5
  · exact absurd h0 h.2.1
  · exact absurd h1 h.2.2.1
  · exact absurd h2 h.2.2.2
  · exact Or.inl h3
  · exact Or.inr (Or.inl ⟨h4.2.1, h4.1, h4.2.2⟩)
  · exact Or.inr (Or.inr ⟨h5.2.1, h5.2.2, h5.1⟩)

/-- Permuting a boolean partition preserves being a boolean partition. -/
theorem IsBooleanPartition.rot {n : ℕ} {f : PolLO23 n} {X Y Z : Finset (Fin n)}
    (h : IsBooleanPartition f X Y Z) : IsBooleanPartition f Y Z X :=
  ⟨⟨h.1.2.2.1, h.1.1.symm, h.1.2.1.symm, by
      rw [← h.1.2.2.2]; ext a; simp [or_comm, or_left_comm]⟩,
    h.2.2.1, h.2.2.2, h.2.1⟩

/-- Function obtained from `f` by updating its value at `X` to `c`. -/
@[expose]
def updateColor {n : ℕ} (f : Finset (Fin n) → Fin 3) (X : Finset (Fin n)) (c : Fin 3) :
    Finset (Fin n) → Fin 3 :=
  fun Y ↦ if Y = X then c else f Y

/-- Updating `f` at `X` evaluates to `c` at `X`. -/
@[simp]
theorem updateColor_self {n : ℕ} (f : Finset (Fin n) → Fin 3) (X : Finset (Fin n)) (c : Fin 3) :
    updateColor f X c X = c := by
  simp [updateColor]

/-- Updating `f` at `X` leaves every `Y ≠ X` unchanged. -/
@[simp]
theorem updateColor_of_ne {n : ℕ} (f : Finset (Fin n) → Fin 3) {X Y : Finset (Fin n)} (h : Y ≠ X)
    (c : Fin 3) : updateColor f X c Y = f Y := by
  simp [updateColor, h]

/-- A subset `X` is `c`-recolourable for `f` if `c ≠ f X` and replacing `f X` with `c` still
yields a polymorphism of `(LO_2, LO_3)` (`main.tex:361-368`). -/
@[expose]
def IsRecolorableTo {n : ℕ} (f : PolLO23 n) (X : Finset (Fin n)) (c : Fin 3) : Prop :=
  c ≠ f X ∧ ∃ f' : PolLO23 n, f'.toFun = updateColor f X c

/-- The opposite boolean colour: `0 ↦ 1`, `1 ↦ 0`. -/
@[expose]
def flipBoolColor (c : Fin 3) : Fin 3 :=
  if c = 0 then 1 else 0

/-- Flipping boolean colour `0` yields `1`. -/
@[simp]
theorem flipBoolColor_zero : flipBoolColor 0 = 1 := rfl

/-- Flipping boolean colour `1` yields `0`. -/
@[simp]
theorem flipBoolColor_one : flipBoolColor 1 = 0 := rfl

/-- A boolean set `X` is static for `f` if it is not recolourable to its opposite boolean value
(`main.tex:368`). -/
@[expose]
def IsStatic {n : ℕ} (f : PolLO23 n) (X : Finset (Fin n)) : Prop :=
  IsBooleanSet f X ∧ ¬ IsRecolorableTo f X (flipBoolColor (f X))

/-- Iverson bracket `[t ∈ S]` in `Fin 3`. -/
@[expose]
def iverson {n : ℕ} (t : Fin n) (S : Finset (Fin n)) : Fin 3 :=
  if t ∈ S then 1 else 0

/-- `iverson t S = 1` when `t ∈ S`. -/
@[simp]
theorem iverson_of_mem {n : ℕ} {t : Fin n} {S : Finset (Fin n)} (h : t ∈ S) :
    iverson t S = 1 := by
  simp [iverson, h]

/-- `iverson t S = 0` when `t ∉ S`. -/
@[simp]
theorem iverson_of_notMem {n : ℕ} {t : Fin n} {S : Finset (Fin n)} (h : t ∉ S) :
    iverson t S = 0 := by
  simp [iverson, h]

/-- Explicit `if`-form of `iverson`. -/
theorem iverson_eq_ite {n : ℕ} (t : Fin n) (S : Finset (Fin n)) :
    iverson t S = if t ∈ S then 1 else 0 :=
  rfl

/-- `f` is a recoloured projection with dictating variable `t` if `f S = [t ∈ S]` for every static
boolean set `S` of `f` (Definition at `main.tex:378-380`). -/
@[expose]
def IsRecoloredProjection {n : ℕ} (f : PolLO23 n) (t : Fin n) : Prop :=
  ∀ S : Finset (Fin n), IsStatic f S → f S = iverson t S

/-- A polymorphism `f` is upwards closed if every superset of a `2`-set is a `2`-set
(`main.tex:389`). -/
@[expose]
def IsUpwardsClosed {n : ℕ} (f : PolLO23 n) : Prop :=
  ∀ X Y : Finset (Fin n), f X = 2 → X ⊆ Y → f Y = 2

/-- A polymorphism `f` is saturated if it is upwards closed and the complement of every boolean
set is a `2`-set (`main.tex:389`). -/
@[expose]
def IsSaturated {n : ℕ} (f : PolLO23 n) : Prop :=
  IsUpwardsClosed f ∧ ∀ X : Finset (Fin n), IsBooleanSet f X → f Xᶜ = 2

/-- Single `2`-recolouring step from `f` to `g`: `g` is obtained by recolouring one boolean set
of `f` to `2`. -/
@[expose]
def RecolorTwoStep {n : ℕ} (f g : PolLO23 n) : Prop :=
  ∃ X : Finset (Fin n), IsBooleanSet f X ∧ g.toFun = updateColor f X 2

/-- `g` is reachable from `f` by a saturation path of `2`-recolouring steps
(`main.tex:391-393`). -/
@[expose]
def HasSaturationPath {n : ℕ} (f g : PolLO23 n) : Prop :=
  Relation.ReflTransGen RecolorTwoStep f g

/-- `g` is a saturation of `f` if `g` is saturated and reachable from `f` by a saturation path
(Definition at `main.tex:391-393`). -/
@[expose]
def IsSaturation {n : ℕ} (f g : PolLO23 n) : Prop :=
  IsSaturated g ∧ HasSaturationPath f g

/-- `g` is a pure saturation of `f` if `g` is a saturation of `f` with no small `2`-sets
(Definition at `main.tex:391-393`). -/
@[expose]
def IsPureSaturation {n : ℕ} (f g : PolLO23 n) : Prop :=
  IsSaturation f g ∧ NoSmallTwoSets g

/-- `X` is a minimal `2`-set of `f` if `f X = 2` and no proper subset of `X` is a `2`-set
(`main.tex:426`, footnote). -/
@[expose]
def IsMinimalTwoSet {n : ℕ} (f : PolLO23 n) (X : Finset (Fin n)) : Prop :=
  f X = 2 ∧ ∀ Y : Finset (Fin n), Y ⊂ X → f Y ≠ 2

/-- The union `T_f` of all minimal `2`-sets of `f` (`main.tex:426`). -/
noncomputable def minTwoSetUnion {n : ℕ} (f : PolLO23 n) : Finset (Fin n) := by
  classical
  exact (Finset.univ.filter fun X : Finset (Fin n) ↦ IsMinimalTwoSet f X).biUnion id

/-- Membership characterization for `minTwoSetUnion f` (`T_f`). -/
theorem mem_minTwoSetUnion_iff {n : ℕ} {f : PolLO23 n} {x : Fin n} :
    x ∈ minTwoSetUnion f ↔ ∃ Q : Finset (Fin n), IsMinimalTwoSet f Q ∧ x ∈ Q := by
  classical
  simp [minTwoSetUnion]

/-- Every `2`-set contains a minimal `2`-set. -/
theorem exists_minimalTwoSet_subset {n : ℕ} {f : PolLO23 n} {X : Finset (Fin n)} (hX : f X = 2) :
    ∃ Q : Finset (Fin n), Q ⊆ X ∧ IsMinimalTwoSet f Q := by
  obtain ⟨k, hk⟩ : ∃ k, X.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    by_cases hmin : ∀ Y : Finset (Fin n), Y ⊂ X → f Y ≠ 2
    · exact ⟨X, Subset.rfl, hX, hmin⟩
    · push Not at hmin
      obtain ⟨Y, hYX, hY2⟩ := hmin
      have hcard : Y.card < k := hk ▸ Finset.card_lt_card hYX
      obtain ⟨Q, hQY, hQmin⟩ := ih Y.card hcard hY2 rfl
      exact ⟨Q, hQY.trans hYX.subset, hQmin⟩

/-! ### Lemma `lem:kneser` (Lemma 13 in [bbb21]) -/

/-- Lovász's Kneser theorem for `t`-colourings via `ZpTucker.zp_tucker` at `p = 2`: if `1 ≤ k`,
`1 ≤ t`, and `2 * k + t - 1 ≤ n`, then every `t`-colouring of the `k`-element subsets of `Fin n`
has two disjoint `k`-element subsets of the same colour. -/
private theorem exists_disjoint_monochromatic_ksubsets {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hn : 2 * k + t - 1 ≤ n) (c : {S : Finset (Fin n) // S.card = k} → Fin t) :
    ∃ (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k),
      Disjoint A B ∧ c ⟨A, hA⟩ = c ⟨B, hB⟩ := by
  classical
  by_contra hno
  push Not at hno
  have hdisj_ne : ∀ (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k),
      Disjoint A B → c ⟨A, hA⟩ ≠ c ⟨B, hB⟩ := fun A B hA hB hAB ↦ hno A B hA hB hAB
  let colorsOf (S : Finset (Fin n)) : Finset (Fin t) :=
    (S.powersetCard k).attach.image fun A ↦ c ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
  have hcol_ne : ∀ {S : Finset (Fin n)}, k ≤ S.card → (colorsOf S).Nonempty := by
    intro S hS
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hS
    have hAmem : A ∈ S.powersetCard k := Finset.mem_powersetCard.mpr ⟨hAS, hAcard⟩
    exact ⟨c ⟨A, hAcard⟩, Finset.mem_image.mpr ⟨⟨A, hAmem⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hcol_spec : ∀ {S : Finset (Fin n)} {col : Fin t}, col ∈ colorsOf S →
      ∃ A ⊆ S, ∃ hA : A.card = k, c ⟨A, hA⟩ = col := by
    intro S col hmem
    obtain ⟨⟨A, hAmem⟩, -, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hAmem
    exact ⟨A, hAS, hAcard, rfl⟩
  let bestCol (S : Finset (Fin n)) : Fin t :=
    if h : (colorsOf S).Nonempty then (colorsOf S).min' h else ⟨0, ht⟩
  have hbestCol_mem : ∀ {S : Finset (Fin n)}, k ≤ S.card → bestCol S ∈ colorsOf S := by
    intro S hS
    simp only [bestCol, hcol_ne hS, ↓reduceDIte]
    exact Finset.min'_mem _ (hcol_ne hS)
  have hbestCol_ne : ∀ {S₁ S₂ : Finset (Fin n)}, k ≤ S₁.card → k ≤ S₂.card →
      Disjoint S₁ S₂ → bestCol S₁ ≠ bestCol S₂ := by
    intro S₁ S₂ h₁ h₂ hdisj heq
    obtain ⟨A, hAS₁, hAcard, hAc⟩ := hcol_spec (hbestCol_mem h₁)
    obtain ⟨B, hBS₂, hBcard, hBc⟩ := hcol_spec (hbestCol_mem h₂)
    exact hdisj_ne A B hAcard hBcard (hdisj.mono hAS₁ hBS₂) (hAc.trans (heq.trans hBc.symm))
  have hsum_fib : ∀ x : ZpTucker.NonzeroZpVec (Fin n) 2,
      (ZpTucker.vecSupport x.1).card =
        (ZpTucker.vecFiber x.1 0).card + (ZpTucker.vecFiber x.1 1).card := by
    intro x
    rw [ZpTucker.card_vecSupport_eq_sum_card_vecFiber x.1]
    exact Fin.sum_univ_two fun g : ZMod 2 ↦ (ZpTucker.vecFiber x.1 g).card
  let α : ZpTucker.NonzeroZpVec (Fin n) 2 → ZMod 2 := fun x ↦
    if (ZpTucker.vecSupport x.1).card ≤ 2 * k - 2 then
      let imin := (ZpTucker.vecSupport x.1).min' (ZpTucker.vecSupport_nonempty x)
      (x.1 imin).getD 0
    else if k ≤ (ZpTucker.vecFiber x.1 0).card then
      if k ≤ (ZpTucker.vecFiber x.1 1).card then
        if bestCol (ZpTucker.vecFiber x.1 0) < bestCol (ZpTucker.vecFiber x.1 1) then 0 else 1
      else 0
    else 1
  let β : ZpTucker.NonzeroZpVec (Fin n) 2 → Fin (2 * k - 2) ⊕ Fin t := fun x ↦
    if hsmall : (ZpTucker.vecSupport x.1).card ≤ 2 * k - 2 then
      have hpos : 1 ≤ (ZpTucker.vecSupport x.1).card :=
        Finset.card_pos.mpr (ZpTucker.vecSupport_nonempty x)
      Sum.inl ⟨(ZpTucker.vecSupport x.1).card - 1, by omega⟩
    else if k ≤ (ZpTucker.vecFiber x.1 0).card then
      if k ≤ (ZpTucker.vecFiber x.1 1).card then
        Sum.inr (min (bestCol (ZpTucker.vecFiber x.1 0)) (bestCol (ZpTucker.vecFiber x.1 1)))
      else Sum.inr (bestCol (ZpTucker.vecFiber x.1 0))
    else Sum.inr (bestCol (ZpTucker.vecFiber x.1 1))
  have hfib_shift : ∀ (x : ZpTucker.NonzeroZpVec (Fin n) 2),
      ZpTucker.vecFiber (ZpTucker.shiftNonzeroVec 1 x).1 0 = ZpTucker.vecFiber x.1 1 ∧
      ZpTucker.vecFiber (ZpTucker.shiftNonzeroVec 1 x).1 1 = ZpTucker.vecFiber x.1 0 := by
    intro x
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    constructor
    · rw [ZpTucker.shiftNonzeroVec_coe, ← h11]
      exact ZpTucker.vecFiber_shiftVec (1 : ZMod 2) (1 : ZMod 2) x.1
    · rw [ZpTucker.shiftNonzeroVec_coe, ← h10]
      exact ZpTucker.vecFiber_shiftVec (1 : ZMod 2) (0 : ZMod 2) x.1
  have hzmod2 : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  have hα_shift : ∀ (g : ZMod 2) (x : ZpTucker.NonzeroZpVec (Fin n) 2),
      α (ZpTucker.shiftNonzeroVec g x) = g + α x := by
    intro g x
    rcases hzmod2 g with rfl | rfl
    · simp [ZpTucker.shiftNonzeroVec_zero]
    · have hsupp : ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec 1 x).1 =
          ZpTucker.vecSupport x.1 := by
        rw [ZpTucker.shiftNonzeroVec_coe, ZpTucker.vecSupport_shiftVec]
      have ⟨hf0, hf1⟩ := hfib_shift x
      dsimp only [α]
      by_cases hsmall : (ZpTucker.vecSupport x.1).card ≤ 2 * k - 2
      · simp only [hsupp, hsmall, ↓reduceIte]
        set imin := (ZpTucker.vecSupport x.1).min' (ZpTucker.vecSupport_nonempty x)
        have hmem : imin ∈ ZpTucker.vecSupport x.1 := Finset.min'_mem _ _
        have hne : x.1 imin ≠ none := ZpTucker.mem_vecSupport.mp hmem
        cases hx : x.1 imin with
        | none => exact absurd hx hne
        | some v =>
          rw [ZpTucker.shiftNonzeroVec_coe]
          simp [ZpTucker.shiftVec_apply, hx]
      · simp only [hsupp, hsmall, ↓reduceIte]
        by_cases h0 : k ≤ (ZpTucker.vecFiber x.1 0).card <;>
          by_cases h1 : k ≤ (ZpTucker.vecFiber x.1 1).card
        · have hdisj : Disjoint (ZpTucker.vecFiber x.1 0) (ZpTucker.vecFiber x.1 1) :=
            ZpTucker.disjoint_vecFiber x.1 (by decide)
          have hne := hbestCol_ne h0 h1 hdisj
          simp only [hf0, hf1, h0, h1, ↓reduceIte]
          rcases lt_trichotomy (bestCol (ZpTucker.vecFiber x.1 0))
              (bestCol (ZpTucker.vecFiber x.1 1)) with hlt | heq | hgt
          · have hnot : ¬ bestCol (ZpTucker.vecFiber x.1 1) <
                bestCol (ZpTucker.vecFiber x.1 0) := not_lt_of_gt hlt
            simp only [hlt, hnot, ↓reduceIte]; decide
          · exact absurd heq hne
          · have hnot : ¬ bestCol (ZpTucker.vecFiber x.1 0) <
                bestCol (ZpTucker.vecFiber x.1 1) := not_lt_of_gt hgt
            simp only [hgt, hnot, ↓reduceIte]; decide
        · simp only [hf0, h0, h1, ↓reduceIte]; decide
        · simp only [hf0, hf1, h0, h1, ↓reduceIte]; decide
        · have := hsum_fib x; omega
  have hβ_shift : ∀ (g : ZMod 2) (x : ZpTucker.NonzeroZpVec (Fin n) 2),
      β (ZpTucker.shiftNonzeroVec g x) = β x := by
    intro g x
    rcases hzmod2 g with rfl | rfl
    · simp [ZpTucker.shiftNonzeroVec_zero]
    · have hsupp : ZpTucker.vecSupport (ZpTucker.shiftNonzeroVec 1 x).1 =
          ZpTucker.vecSupport x.1 := by
        rw [ZpTucker.shiftNonzeroVec_coe, ZpTucker.vecSupport_shiftVec]
      have ⟨hf0, hf1⟩ := hfib_shift x
      dsimp only [β]
      by_cases hsmall : (ZpTucker.vecSupport x.1).card ≤ 2 * k - 2
      · simp only [hsupp, hsmall, ↓reduceDIte]
      · simp only [hsupp, hsmall, ↓reduceDIte]
        by_cases h0 : k ≤ (ZpTucker.vecFiber x.1 0).card <;>
          by_cases h1 : k ≤ (ZpTucker.vecFiber x.1 1).card
        · simp only [hf0, hf1, h0, h1, ↓reduceIte]
          exact congrArg Sum.inr (min_comm _ _)
        · simp only [hf0, hf1, h0, h1, ↓reduceIte]
        · simp only [hf0, hf1, h0, h1, ↓reduceIte]
        · have := hsum_fib x; omega
  have hcard : 2 * k - 2 + t * (2 - 1) < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; omega
  rcases ZpTucker.zp_tucker Nat.prime_two hcard α β hα_shift hβ_shift with
    ⟨x, y, j, hxy, hβx, hβy, hαne⟩ | ⟨chain, col, hchain, hβchain, hinj⟩
  · have hxsmall : (ZpTucker.vecSupport x.1).card ≤ 2 * k - 2 := by
      by_contra hbig
      dsimp only [β] at hβx
      simp only [hbig, ↓reduceDIte] at hβx
      split_ifs at hβx
    have hysmall : (ZpTucker.vecSupport y.1).card ≤ 2 * k - 2 := by
      by_contra hbig
      dsimp only [β] at hβy
      simp only [hbig, ↓reduceDIte] at hβy
      split_ifs at hβy
    dsimp only [β] at hβx hβy
    simp only [hxsmall, hysmall, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hβx hβy
    have hxpos : 1 ≤ (ZpTucker.vecSupport x.1).card :=
      Finset.card_pos.mpr (ZpTucker.vecSupport_nonempty x)
    have hypos : 1 ≤ (ZpTucker.vecSupport y.1).card :=
      Finset.card_pos.mpr (ZpTucker.vecSupport_nonempty y)
    have hcard_eq : (ZpTucker.vecSupport x.1).card = (ZpTucker.vecSupport y.1).card := by omega
    have hveq : x.1 = y.1 := ZpTucker.eq_of_faceLE_of_card_vecSupport_eq hxy hcard_eq
    have heq : x = y := Subtype.ext hveq
    exact hαne (congrArg α heq)
  · have hfib_col : ∀ (x : ZpTucker.NonzeroZpVec (Fin n) 2), β x = Sum.inr col →
        col ∈ colorsOf (ZpTucker.vecFiber x.1 (α x)) := by
      intro x hβx
      have hbig : ¬ (ZpTucker.vecSupport x.1).card ≤ 2 * k - 2 := by
        intro hsm; dsimp only [β] at hβx; simp [hsm] at hβx
      dsimp only [α, β] at hβx ⊢
      simp only [hbig, ↓reduceDIte, ↓reduceIte] at hβx ⊢
      by_cases h0 : k ≤ (ZpTucker.vecFiber x.1 0).card <;>
        by_cases h1 : k ≤ (ZpTucker.vecFiber x.1 1).card
      · simp only [h0, h1, ↓reduceIte, Sum.inr.injEq] at hβx ⊢
        split_ifs with hlt
        · rw [← hβx, min_eq_left hlt.le]; exact hbestCol_mem h0
        · rw [← hβx, min_eq_right (le_of_not_gt hlt)]; exact hbestCol_mem h1
      · simp only [h0, h1, ↓reduceIte, Sum.inr.injEq] at hβx ⊢
        rw [← hβx]; exact hbestCol_mem h0
      · simp only [h0, ↓reduceIte, Sum.inr.injEq] at hβx ⊢
        rw [← hβx]; exact hbestCol_mem h1
      · have := hsum_fib x; omega
    have hxy : ZpTucker.FaceLE (chain 0).1 (chain 1).1 := hchain 0 1 (by decide)
    have hαne : α (chain 0) ≠ α (chain 1) := fun h ↦ absurd (hinj h) (by decide)
    obtain ⟨A, hAsub, hAcard, hAc⟩ := hcol_spec (hfib_col (chain 0) (hβchain 0))
    obtain ⟨B, hBsub, hBcard, hBc⟩ := hcol_spec (hfib_col (chain 1) (hβchain 1))
    have hAsub' : A ⊆ ZpTucker.vecFiber (chain 1).1 (α (chain 0)) :=
      hAsub.trans (ZpTucker.vecFiber_subset_of_faceLE hxy _)
    have hdisj : Disjoint A B :=
      (ZpTucker.disjoint_vecFiber (chain 1).1 hαne).mono hAsub' hBsub
    exact hdisj_ne A B hAcard hBcard hdisj (hAc.trans hBc.symm)

/-- **Lemma `lem:kneser`** (Lemma 13 in [bbb21], `main.tex:356-358`):
every polymorphism of `(LO_2, LO_3)` has a `1`-set or a `2`-set with at most `3` elements. -/
theorem exists_small_nonzero_set {n : ℕ} (f : PolLO23 n) :
    ∃ S : Finset (Fin n), S.card ≤ 3 ∧ f S ≠ 0 := by
  by_contra h
  push Not at h
  by_cases hn : n ≤ 3
  · have hP : IsPartition3 (∅ : Finset (Fin n)) ∅ Finset.univ :=
      ⟨by simp, by simp, by simp, by simp⟩
    have h0 : f ∅ = 0 := h ∅ (by simp)
    have hu : f Finset.univ = 0 := h Finset.univ (by simpa using hn)
    have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
    simp [h0, hu] at hlo
  · let k : ℕ := (n - 2) / 2
    have hk : 1 ≤ k := by omega
    have h2k : 2 * k + 3 - 1 ≤ n := by omega
    obtain ⟨A, B, hAcard, hBcard, hdisj, heq⟩ :=
      exists_disjoint_monochromatic_ksubsets hk (by decide : 1 ≤ 3) h2k (fun s ↦ f s.1)
    let C : Finset (Fin n) := (A ∪ B)ᶜ
    have hCcard : C.card ≤ 3 := by
      have hAB : (A ∪ B).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
      have hC : C.card = n - 2 * k := by
        simp only [C, Finset.card_compl, Fintype.card_fin, hAB]
      omega
    have hP : IsPartition3 A B C :=
      ⟨hdisj, disjoint_compl_right.mono_left subset_union_left,
        disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩
    have hC0 : f C = 0 := h C hCcard
    have hlo : ![f B, f B, (0 : Fin 3)] ∈ loRel 3 := by
      simpa [heq, hC0] using f.map_partition hP
    rw [mem_loRel_three_iff] at hlo
    revert hlo
    generalize f B = b
    fin_cases b <;> simp

/-! ### Lemma `lem:2set` and Literal Counterexample for `X = ∅` -/

/-- **Lemma `lem:2set`, Part 1** (`main.tex:383-385`): a polymorphism of `(LO_2, LO_3)` has no
disjoint `2`-sets. -/
theorem not_disjoint_twoSets {n : ℕ} (f : PolLO23 n) {X Y : Finset (Fin n)}
    (hX : f X = 2) (hY : f Y = 2) : ¬ Disjoint X Y := by
  intro hXY
  have hP : IsPartition3 X Y (X ∪ Y)ᶜ :=
    ⟨hXY, disjoint_compl_right.mono_left subset_union_left,
      disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩
  have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
  simp [hX, hY] at hlo

/-- Two `2`-sets of `f` always have non-empty intersection. -/
theorem inter_nonempty_of_twoSets {n : ℕ} (f : PolLO23 n) {X Y : Finset (Fin n)}
    (hX : f X = 2) (hY : f Y = 2) : (X ∩ Y).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  exact fun h ↦ not_disjoint_twoSets f hX hY (Finset.disjoint_iff_inter_eq_empty.mpr h)

/-- **Lemma `lem:2set`, Part 2** (`main.tex:384`): the empty set is never a `2`-set. -/
theorem empty_ne_two {n : ℕ} (f : PolLO23 n) : f ∅ ≠ 2 :=
  fun h ↦ not_disjoint_twoSets f h h (Finset.disjoint_empty_left ∅)

/-- Any set disjoint from a `2`-set is boolean. -/
theorem isBooleanSet_of_disjoint_twoSet {n : ℕ} {f : PolLO23 n} {X Z : Finset (Fin n)}
    (hZ : f Z = 2) (hXZ : Disjoint X Z) : IsBooleanSet f X :=
  fun hX ↦ not_disjoint_twoSets f hX hZ hXZ

/-- **Lemma `lem:2set`, Part 3 (repaired)** (`main.tex:384-385`): a non-empty boolean set `X` is
`2`-recolourable if and only if it intersects every `2`-set of `f`. -/
theorem isRecolorableTo_two_iff {n : ℕ} {f : PolLO23 n} {X : Finset (Fin n)}
    (hbool : IsBooleanSet f X) (hne : X.Nonempty) :
    IsRecolorableTo f X 2 ↔ ∀ Z : Finset (Fin n), f Z = 2 → (X ∩ Z).Nonempty := by
  constructor
  · rintro ⟨-, f', hf'⟩ Z hZ2
    have hfX : f' X = 2 := by
      change f'.toFun X = 2
      rw [hf']; simp [updateColor]
    have hZX : Z ≠ X := fun h ↦ hbool (h ▸ hZ2)
    have hfZ : f' Z = 2 := by
      change f'.toFun Z = 2
      rw [hf']; simp [updateColor, hZX, hZ2]
    exact inter_nonempty_of_twoSets f' hfX hfZ
  · intro hinter
    refine ⟨Ne.symm hbool, ⟨updateColor f X 2, fun A B C hP ↦ ?_⟩, rfl⟩
    by_cases hA : A = X
    · subst hA
      have hBX : B ≠ A := fun h ↦
        hne.ne_empty (disjoint_self.mp (h ▸ hP.1))
      have hCX : C ≠ A := fun h ↦
        hne.ne_empty (disjoint_self.mp (h ▸ hP.2.1))
      have hB2 : f B ≠ 2 := fun h2 ↦
        (Finset.disjoint_iff_inter_eq_empty.mp hP.1) ▸ (hinter B h2).ne_empty |> absurd rfl
      have hC2 : f C ≠ 2 := fun h2 ↦
        (Finset.disjoint_iff_inter_eq_empty.mp hP.2.1) ▸ (hinter C h2).ne_empty |> absurd rfl
      rw [mem_loRel_three_iff]
      left; simp [updateColor, hBX, hCX, hB2, hC2]
    · by_cases hB : B = X
      · subst hB
        have hCB : C ≠ B := fun h ↦
          hne.ne_empty (disjoint_self.mp (h ▸ hP.2.2.1))
        have hA2 : f A ≠ 2 := fun h2 ↦
          (Finset.disjoint_iff_inter_eq_empty.mp hP.1.symm) ▸ (hinter A h2).ne_empty |> absurd rfl
        have hC2 : f C ≠ 2 := fun h2 ↦
          (Finset.disjoint_iff_inter_eq_empty.mp hP.2.2.1) ▸ (hinter C h2).ne_empty |> absurd rfl
        rw [mem_loRel_three_iff]
        right; left; simp [updateColor, hA, hCB, hA2, hC2]
      · by_cases hC : C = X
        · subst hC
          have hA2 : f A ≠ 2 := fun h2 ↦
            (Finset.disjoint_iff_inter_eq_empty.mp hP.2.1.symm) ▸
              (hinter A h2).ne_empty |> absurd rfl
          have hB2 : f B ≠ 2 := fun h2 ↦
            (Finset.disjoint_iff_inter_eq_empty.mp hP.2.2.1.symm) ▸
              (hinter B h2).ne_empty |> absurd rfl
          rw [mem_loRel_three_iff]
          right; right; left; simp [updateColor, hA, hB, hA2, hB2]
        · simpa [updateColor, hA, hB, hC] using f.map_partition hP

/-- Counterexample to the literal statement of Lemma `lem:2set` (`main.tex:384-385`) without
non-emptiness of `X`: for the 1-ary projection `f`, `∅` is a boolean set that vacuously intersects
every `2`-set of `f` (there are none), yet `∅` is not `2`-recolourable. -/
theorem lem_2set_literal_counterexample :
    ∃ (f : PolLO23 1) (X : Finset (Fin 1)),
      IsBooleanSet f X ∧
      (∀ Z : Finset (Fin 1), f Z = 2 → (X ∩ Z).Nonempty) ∧
      ¬ IsRecolorableTo f X 2 := by
  refine ⟨PolLO23.proj 0, ∅, ?_, ?_, ?_⟩
  · simp [IsBooleanSet]
  · intro Z hZ
    simp only [PolLO23.proj_apply] at hZ
    split_ifs at hZ <;> exact absurd hZ (by decide)
  · rintro ⟨-, f', hf'⟩
    have h2 : f' ∅ = 2 := by
      change f'.toFun ∅ = 2
      rw [hf']; simp [updateColor]
    exact empty_ne_two f' h2

/-! ### Lemma `lem:static` -/

/-- **Lemma `lem:static`** (`main.tex:370-373`): a boolean set `X` of `f` is static if and only if
there exist `Y, Z` such that `(X, Y, Z)` is a boolean partition of `Fin n`. -/
theorem isStatic_iff_exists_booleanPartition {n : ℕ} {f : PolLO23 n} {X : Finset (Fin n)}
    (hbool : IsBooleanSet f X) :
    IsStatic f X ↔ ∃ Y Z : Finset (Fin n), IsBooleanPartition f X Y Z := by
  have hflip_ne : flipBoolColor (f X) ≠ f X := by
    rcases hbool.eq_zero_or_one with h | h <;> simp [flipBoolColor, h]
  have hflip_bool : flipBoolColor (f X) ≠ 2 := by
    rcases hbool.eq_zero_or_one with h | h <;> simp [flipBoolColor, h]
  constructor
  · intro hstat
    by_contra hno
    push Not at hno
    refine hstat.2 ⟨hflip_ne, ⟨updateColor f X (flipBoolColor (f X)), fun A B C hP ↦ ?_⟩, rfl⟩
    by_cases hA : A = X
    · subst hA
      have hnotb : ¬ IsBooleanPartition f A B C := hno B C
      have h2BC : f B = 2 ∨ f C = 2 := by
        by_contra hnb; push Not at hnb
        exact hnotb ⟨hP, hbool, hnb.1, hnb.2⟩
      rcases h2BC with hB2 | hC2
      · have hBX : B ≠ A := fun h ↦ hbool (h ▸ hB2)
        have hC2' : f C ≠ 2 := fun hC2 ↦ not_disjoint_twoSets f hB2 hC2 hP.2.2.1
        have hCflip : updateColor f A (flipBoolColor (f A)) C ≠ 2 := by
          unfold updateColor; split_ifs <;> assumption
        rw [mem_loRel_three_iff]
        right; left
        exact ⟨by simp [updateColor, hBX, hB2], by simp [updateColor, hflip_bool], hCflip⟩
      · have hCX : C ≠ A := fun h ↦ hbool (h ▸ hC2)
        have hB2' : f B ≠ 2 := fun hB2 ↦ not_disjoint_twoSets f hB2 hC2 hP.2.2.1
        have hBflip : updateColor f A (flipBoolColor (f A)) B ≠ 2 := by
          unfold updateColor; split_ifs <;> assumption
        rw [mem_loRel_three_iff]
        right; right; left
        exact ⟨by simp [updateColor, hCX, hC2], by simp [updateColor, hflip_bool], hBflip⟩
    · by_cases hB : B = X
      · subst hB
        have hP' : IsPartition3 B C A :=
          ⟨hP.2.2.1, hP.1.symm, hP.2.1.symm, by
            rw [← hP.2.2.2]; ext a; simp [or_comm, or_left_comm]⟩
        have hnotb : ¬ IsBooleanPartition f B C A := hno C A
        have h2CA : f C = 2 ∨ f A = 2 := by
          by_contra hnb; push Not at hnb
          exact hnotb ⟨hP', hbool, hnb.1, hnb.2⟩
        rcases h2CA with hC2 | hA2
        · have hCB : C ≠ B := fun h ↦ hbool (h ▸ hC2)
          have hA2' : f A ≠ 2 := fun hA2 ↦ not_disjoint_twoSets f hA2 hC2 hP.2.1
          rw [mem_loRel_three_iff]
          right; right; left; simp [updateColor, hA, hCB, hC2, hflip_bool, hA2']
        · have hC2' : f C ≠ 2 := fun hC2 ↦ not_disjoint_twoSets f hA2 hC2 hP.2.1
          have hCflip : updateColor f B (flipBoolColor (f B)) C ≠ 2 := by
            unfold updateColor; split_ifs <;> assumption
          rw [mem_loRel_three_iff]
          left
          exact ⟨by simp [updateColor, hA, hA2], by simp [updateColor, hflip_bool], hCflip⟩
      · by_cases hC : C = X
        · subst hC
          have hP' : IsPartition3 C A B :=
            ⟨hP.2.1.symm, hP.2.2.1.symm, hP.1, by
              rw [← hP.2.2.2]; ext a; simp [or_comm, or_assoc]⟩
          have hnotb : ¬ IsBooleanPartition f C A B := hno A B
          have h2AB : f A = 2 ∨ f B = 2 := by
            by_contra hnb; push Not at hnb
            exact hnotb ⟨hP', hbool, hnb.1, hnb.2⟩
          rcases h2AB with hA2 | hB2
          · have hB2' : f B ≠ 2 := fun hB2 ↦ not_disjoint_twoSets f hA2 hB2 hP.1
            rw [mem_loRel_three_iff]
            left; simp [updateColor, hA, hB, hA2, hflip_bool, hB2']
          · have hA2' : f A ≠ 2 := fun hA2 ↦ not_disjoint_twoSets f hA2 hB2 hP.1
            rw [mem_loRel_three_iff]
            right; left; simp [updateColor, hA, hB, hB2, hflip_bool, hA2']
        · simpa [updateColor, hA, hB, hC] using f.map_partition hP
  · rintro ⟨Y, Z, hBP⟩
    refine ⟨hbool, ?_⟩
    rintro ⟨-, f', hf'⟩
    have hlo := (mem_loRel_three_iff _).mp (f'.map_partition hBP.1)
    have hfX : f' X = flipBoolColor (f X) := by
      change f'.toFun X = _; rw [hf']; simp [updateColor]
    have hvals := hBP.values
    rcases hvals with ⟨hX1, hY0, hZ0⟩ | ⟨hX0, hY1, hZ0⟩ | ⟨hX0, hY0, hZ1⟩
    · have hYX : Y ≠ X := fun h ↦ absurd (hY0.symm.trans (h ▸ hX1)) (by decide)
      have hZX : Z ≠ X := fun h ↦ absurd (hZ0.symm.trans (h ▸ hX1)) (by decide)
      have hfY : f' Y = 0 := by change f'.toFun Y = 0; rw [hf']; simp [updateColor, hYX, hY0]
      have hfZ : f' Z = 0 := by change f'.toFun Z = 0; rw [hf']; simp [updateColor, hZX, hZ0]
      simp [hfX, hX1, flipBoolColor, hfY, hfZ] at hlo
    · have hYX : Y ≠ X := fun h ↦ absurd (hY1.symm.trans (h ▸ hX0)) (by decide)
      have hfY : f' Y = 1 := by change f'.toFun Y = 1; rw [hf']; simp [updateColor, hYX, hY1]
      have hfZ : f' Z = 0 ∨ f' Z = 1 := by
        change f'.toFun Z = 0 ∨ f'.toFun Z = 1; rw [hf']; unfold updateColor
        split_ifs <;> simp [hX0, flipBoolColor, hZ0]
      rcases hfZ with hfZ | hfZ <;> simp [hfX, hX0, flipBoolColor, hfY, hfZ] at hlo
    · have hZX : Z ≠ X := fun h ↦ absurd (hZ1.symm.trans (h ▸ hX0)) (by decide)
      have hfZ : f' Z = 1 := by change f'.toFun Z = 1; rw [hf']; simp [updateColor, hZX, hZ1]
      have hfY : f' Y = 0 ∨ f' Y = 1 := by
        change f'.toFun Y = 0 ∨ f'.toFun Y = 1; rw [hf']; unfold updateColor
        split_ifs <;> simp [hX0, flipBoolColor, hY0]
      rcases hfY with hfY | hfY <;> simp [hfX, hX0, flipBoolColor, hfY, hfZ] at hlo

/-! ### Lemmas `lem:upwards_closure`, `lem:complementarity`, Corollary `cor:lift` -/

/-- **Lemma `lem:upwards_closure`** (`main.tex:397-402`): if `X` is a `2`-set and `Y` is a boolean
set with `X ⊆ Y`, then `Y` is `2`-recolourable. -/
theorem isRecolorableTo_two_of_subset {n : ℕ} {f : PolLO23 n} {X Y : Finset (Fin n)}
    (hX : f X = 2) (hY : IsBooleanSet f Y) (hXY : X ⊆ Y) :
    IsRecolorableTo f Y 2 := by
  have hXne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; exact empty_ne_two f (h ▸ hX)
  exact (isRecolorableTo_two_iff hY (hXne.mono hXY)).mpr fun Z hZ2 ↦
    (inter_nonempty_of_twoSets f hX hZ2).mono (Finset.inter_subset_inter_right hXY)

/-- **Lemma `lem:complementarity`** (`main.tex:406-411`): for an upwards closed polymorphism `f`,
if `X` and `Y` are disjoint non-empty boolean sets with `X ∪ Y = Finset.univ`, then both `X` and
`Y` are `2`-recolourable. -/
theorem isRecolorableTo_two_of_compl {n : ℕ} {f : PolLO23 n} (hup : IsUpwardsClosed f)
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hX : IsBooleanSet f X) (hY : IsBooleanSet f Y) (hcov : X ∪ Y = Finset.univ) :
    IsRecolorableTo f X 2 ∧ IsRecolorableTo f Y 2 := by
  have hcomplY : Xᶜ = Y := by
    ext a; simp only [mem_compl]
    constructor
    · intro ha
      have : a ∈ X ∪ Y := by rw [hcov]; exact mem_univ a
      exact (mem_union.mp this).resolve_left ha
    · exact fun ha hax ↦ Finset.disjoint_left.mp hdisj hax ha
  have hcomplX : Yᶜ = X := by
    rw [← hcomplY, compl_compl]
  constructor
  · refine (isRecolorableTo_two_iff hX hXne).mpr fun Z hZ2 ↦ ?_
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    have hZY : Z ⊆ Y := by
      rw [← hcomplY]
      exact Finset.subset_compl_iff_disjoint_left.mpr hempty
    exact hY (hup Z Y hZ2 hZY)
  · refine (isRecolorableTo_two_iff hY hYne).mpr fun Z hZ2 ↦ ?_
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    have hZX : Z ⊆ X := by
      rw [← hcomplX]
      exact Finset.subset_compl_iff_disjoint_left.mpr hempty
    exact hX (hup Z X hZ2 hZX)

/-- Along any saturation path, `2`-sets are preserved and boolean sets of the endpoint keep their
original value. -/
theorem hasSaturationPath_spec {n : ℕ} {f g : PolLO23 n} (hpath : HasSaturationPath f g) :
    (∀ X, f X = 2 → g X = 2) ∧ (∀ X, IsBooleanSet g X → g X = f X) := by
  induction hpath with
  | refl => exact ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨Y, hYbool, hc⟩
    refine ⟨fun X hX2 ↦ ?_, fun X hXc ↦ ?_⟩
    · have hb2 : b X = 2 := ih.1 X hX2
      have hXY : X ≠ Y := fun h ↦ hYbool (h ▸ hb2)
      change c.toFun X = 2; rw [hc]; simp [updateColor, hXY, hb2]
    · have hXY : X ≠ Y := by
        intro h; subst h
        apply hXc
        change c.toFun X = 2; rw [hc]; simp [updateColor]
      have hceq : c X = b X := by change c.toFun X = b X; rw [hc]; simp [updateColor, hXY]
      rw [hceq]
      exact ih.2 X (fun h ↦ hXc (hceq.trans h))

/-- Characterization of saturation paths: `g` is reachable from `f` by `2`-recolouring steps iff
every `2`-set of `f` is a `2`-set of `g` and `g` agrees with `f` on all boolean sets of `g`
(`main.tex:423`). -/
theorem hasSaturationPath_iff {n : ℕ} {f g : PolLO23 n} :
    HasSaturationPath f g ↔
      (∀ X, f X = 2 → g X = 2) ∧ (∀ X, IsBooleanSet g X → g X = f X) := by
  classical
  refine ⟨hasSaturationPath_spec, fun hcond ↦ ?_⟩
  let diff : PolLO23 n → Finset (Finset (Fin n)) :=
    fun h ↦ Finset.univ.filter fun X ↦ h X ≠ 2 ∧ g X = 2
  obtain ⟨k, hk⟩ : ∃ k, (diff f).card = k := ⟨_, rfl⟩
  induction k generalizing f with
  | zero =>
    obtain ⟨h2, hbool⟩ := hcond
    have heq : f = g := by
      apply PolLO23.ext; funext X
      by_cases hg2 : g X = 2
      · by_contra hne
        have hne2 : f X ≠ 2 := fun h ↦ hne (h.trans hg2.symm)
        have hmem : X ∈ diff f := by simp [diff, hne2, hg2]
        have := Finset.card_pos.mpr ⟨X, hmem⟩
        omega
      · exact (hbool X hg2).symm
    subst heq
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    obtain ⟨h2, hbool⟩ := hcond
    have hpos : 0 < (diff f).card := by omega
    obtain ⟨X, hXmem⟩ := Finset.card_pos.mp hpos
    simp only [diff, mem_filter, mem_univ, true_and] at hXmem
    obtain ⟨hXf, hXg⟩ := hXmem
    have hXne : X.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; exact empty_ne_two g (h ▸ hXg)
    have hrec : IsRecolorableTo f X 2 :=
      (isRecolorableTo_two_iff hXf hXne).mpr fun Z hZ2 ↦
        inter_nonempty_of_twoSets g hXg (h2 Z hZ2)
    obtain ⟨-, f', hf'⟩ := hrec
    have hstep : RecolorTwoStep f f' := ⟨X, hXf, hf'⟩
    have hf'2 : ∀ Z, f' Z = 2 → g Z = 2 := by
      intro Z hZ
      change f'.toFun Z = 2 at hZ
      rw [hf'] at hZ
      unfold updateColor at hZ
      split_ifs at hZ with hZX
      · exact hZX ▸ hXg
      · exact h2 Z hZ
    have hf'bool : ∀ Z, IsBooleanSet g Z → g Z = f' Z := by
      intro Z hZb
      have hZX : Z ≠ X := fun h ↦ hZb (h ▸ hXg)
      have hfeq : f' Z = f Z := by change f'.toFun Z = f Z; rw [hf']; simp [updateColor, hZX]
      rw [hfeq]
      exact hbool Z hZb
    have hdiff_eq : diff f' = (diff f).erase X := by
      ext Z
      simp only [diff, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hZf', hZg⟩
        have hZX : Z ≠ X := by
          intro h; subst h; apply hZf'
          change f'.toFun Z = 2; rw [hf']; simp [updateColor]
        have hfeq : f' Z = f Z := by change f'.toFun Z = f Z; rw [hf']; simp [updateColor, hZX]
        exact ⟨hZX, hfeq ▸ hZf', hZg⟩
      · rintro ⟨hZX, hZf, hZg⟩
        have hfeq : f' Z = f Z := by change f'.toFun Z = f Z; rw [hf']; simp [updateColor, hZX]
        exact ⟨hfeq ▸ hZf, hZg⟩
    have hcard' : (diff f').card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem (by simp [diff, hXf, hXg]), hk]; simp
    exact Relation.ReflTransGen.head hstep (ih ⟨hf'2, hf'bool⟩ hcard')

/-- Characterization of `IsSaturation f g`. -/
theorem isSaturation_iff {n : ℕ} {f g : PolLO23 n} :
    IsSaturation f g ↔
      IsSaturated g ∧ (∀ X, f X = 2 → g X = 2) ∧ (∀ X, IsBooleanSet g X → g X = f X) := by
  rw [IsSaturation, hasSaturationPath_iff]

/-- **Corollary `cor:lift`, Part 1** (`main.tex:413-421`): every polymorphism `f` of `(LO_2, LO_3)`
has a saturation. -/
theorem exists_saturation {n : ℕ} (f : PolLO23 n) :
    ∃ g : PolLO23 n, IsSaturation f g := by
  classical
  let numBool : PolLO23 n → ℕ := fun h ↦ (Finset.univ.filter fun X ↦ h X ≠ 2).card
  obtain ⟨k, hk⟩ : ∃ k, numBool f = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    by_cases hsat : IsSaturated f
    · exact ⟨f, hsat, Relation.ReflTransGen.refl⟩
    · have hex : ∃ X : Finset (Fin n), IsBooleanSet f X ∧ IsRecolorableTo f X 2 := by
        by_cases hup : IsUpwardsClosed f
        · unfold IsSaturated at hsat
          push Not at hsat
          obtain ⟨X, hXbool, hXcbool⟩ := hsat hup
          by_cases hXne : X.Nonempty
          · by_cases hXcne : Xᶜ.Nonempty
            · exact ⟨X, hXbool, (isRecolorableTo_two_of_compl hup disjoint_compl_right hXne hXcne
                hXbool hXcbool (by simp)).1⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hXcne
              have hXu : X = Finset.univ := by rw [← compl_compl X, hXcne, compl_empty]
              exact ⟨X, hXbool, (isRecolorableTo_two_iff hXbool hXne).mpr fun Z hZ2 ↦ by
                rw [hXu, Finset.univ_inter, Finset.nonempty_iff_ne_empty]
                intro h; exact empty_ne_two f (h ▸ hZ2)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hXne
            have hXcu : Xᶜ = Finset.univ := by rw [hXne, compl_empty]
            have hune : (Finset.univ : Finset (Fin n)).Nonempty := by
              have := f.arity_pos
              exact ⟨⟨0, this⟩, mem_univ _⟩
            exact ⟨Xᶜ, hXcbool, (isRecolorableTo_two_iff hXcbool (hXcu ▸ hune)).mpr fun Z hZ2 ↦ by
              rw [hXcu, Finset.univ_inter, Finset.nonempty_iff_ne_empty]
              intro h; exact empty_ne_two f (h ▸ hZ2)⟩
        · unfold IsUpwardsClosed at hup
          push Not at hup
          obtain ⟨X, Y, hX2, hXY, hYbool⟩ := hup
          exact ⟨Y, hYbool, isRecolorableTo_two_of_subset hX2 hYbool hXY⟩
      obtain ⟨X, hXbool, -, f', hf'⟩ := hex
      have hstep : RecolorTwoStep f f' := ⟨X, hXbool, hf'⟩
      have hsub : (Finset.univ.filter fun Y ↦ f' Y ≠ 2) =
          (Finset.univ.filter fun Y ↦ f Y ≠ 2).erase X := by
        ext Y
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · intro hYf'
          have hYX : Y ≠ X := by
            intro h; subst h; apply hYf'
            change f'.toFun Y = 2; rw [hf']; simp [updateColor]
          have heq : f' Y = f Y := by change f'.toFun Y = f Y; rw [hf']; simp [updateColor, hYX]
          exact ⟨hYX, heq ▸ hYf'⟩
        · rintro ⟨hYX, hYf⟩
          have heq : f' Y = f Y := by change f'.toFun Y = f Y; rw [hf']; simp [updateColor, hYX]
          exact heq ▸ hYf
      have hlt : numBool f' < k := by
        rw [← hk]; simp only [numBool, hsub]
        exact Finset.card_erase_lt_of_mem
          (by simp only [mem_filter, mem_univ, true_and]; exact hXbool)
      obtain ⟨g, hgsat, hgpath⟩ := ih (numBool f') hlt f' rfl
      exact ⟨g, hgsat, Relation.ReflTransGen.head hstep hgpath⟩

/-- **Corollary `cor:lift`, Part 2** (`main.tex:413-421`): if `f` has arity at least `7` and no
small `2`-sets, then `f` has a pure saturation. -/
theorem exists_pureSaturation {n : ℕ} (hn : 7 ≤ n) {f : PolLO23 n} (hf : NoSmallTwoSets f) :
    ∃ g : PolLO23 n, IsPureSaturation f g := by
  classical
  let numBool : PolLO23 n → ℕ := fun h ↦ (Finset.univ.filter fun X ↦ h X ≠ 2).card
  obtain ⟨k, hk⟩ : ∃ k, numBool f = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    by_cases hsat : IsSaturated f
    · exact ⟨f, ⟨hsat, Relation.ReflTransGen.refl⟩, hf⟩
    · have hex : ∃ X : Finset (Fin n), 4 ≤ X.card ∧ IsBooleanSet f X ∧ IsRecolorableTo f X 2 := by
        by_cases hup : IsUpwardsClosed f
        · unfold IsSaturated at hsat
          push Not at hsat
          obtain ⟨X, hXbool, hXcbool⟩ := hsat hup
          have hsum : X.card + Xᶜ.card = n := by
            rw [Finset.card_compl, Fintype.card_fin]
            have hle : X.card ≤ n := by simpa using Finset.card_le_univ X
            omega
          by_cases h4 : 4 ≤ X.card
          · have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
            by_cases hXcne : Xᶜ.Nonempty
            · exact ⟨X, h4, hXbool, (isRecolorableTo_two_of_compl hup disjoint_compl_right hXne
                hXcne hXbool hXcbool (by simp)).1⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hXcne
              have hXu : X = Finset.univ := by rw [← compl_compl X, hXcne, compl_empty]
              exact ⟨X, h4, hXbool, (isRecolorableTo_two_iff hXbool hXne).mpr fun Z hZ2 ↦ by
                rw [hXu, Finset.univ_inter, Finset.nonempty_iff_ne_empty]
                intro h; exact empty_ne_two f (h ▸ hZ2)⟩
          · have h4c : 4 ≤ Xᶜ.card := by omega
            have hXcne : Xᶜ.Nonempty := Finset.card_pos.mp (by omega)
            by_cases hXne : X.Nonempty
            · exact ⟨Xᶜ, h4c, hXcbool, (isRecolorableTo_two_of_compl hup disjoint_compl_right hXne
                hXcne hXbool hXcbool (by simp)).2⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hXne
              have hXcu : Xᶜ = Finset.univ := by rw [hXne, compl_empty]
              exact ⟨Xᶜ, h4c, hXcbool, (isRecolorableTo_two_iff hXcbool hXcne).mpr fun Z hZ2 ↦ by
                rw [hXcu, Finset.univ_inter, Finset.nonempty_iff_ne_empty]
                intro h; exact empty_ne_two f (h ▸ hZ2)⟩
        · unfold IsUpwardsClosed at hup
          push Not at hup
          obtain ⟨X, Y, hX2, hXY, hYbool⟩ := hup
          exact ⟨Y, (hf X hX2).trans (Finset.card_le_card hXY), hYbool,
            isRecolorableTo_two_of_subset hX2 hYbool hXY⟩
      obtain ⟨X, hX4, hXbool, -, f', hf'⟩ := hex
      have hstep : RecolorTwoStep f f' := ⟨X, hXbool, hf'⟩
      have hf'pure : NoSmallTwoSets f' := by
        intro Z hZ2
        change f'.toFun Z = 2 at hZ2
        rw [hf'] at hZ2
        unfold updateColor at hZ2
        split_ifs at hZ2 with hZX
        · exact hZX ▸ hX4
        · exact hf Z hZ2
      have hsub : (Finset.univ.filter fun Y ↦ f' Y ≠ 2) =
          (Finset.univ.filter fun Y ↦ f Y ≠ 2).erase X := by
        ext Y
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · intro hYf'
          have hYX : Y ≠ X := by
            intro h; subst h; apply hYf'
            change f'.toFun Y = 2; rw [hf']; simp [updateColor]
          have heq : f' Y = f Y := by change f'.toFun Y = f Y; rw [hf']; simp [updateColor, hYX]
          exact ⟨hYX, heq ▸ hYf'⟩
        · rintro ⟨hYX, hYf⟩
          have heq : f' Y = f Y := by change f'.toFun Y = f Y; rw [hf']; simp [updateColor, hYX]
          exact heq ▸ hYf
      have hlt : numBool f' < k := by
        rw [← hk]; simp only [numBool, hsub]
        exact Finset.card_erase_lt_of_mem
          (by simp only [mem_filter, mem_univ, true_and]; exact hXbool)
      obtain ⟨g, ⟨hgsat, hgpath⟩, hgpure⟩ := ih (numBool f') hlt hf'pure rfl
      exact ⟨g, ⟨hgsat, Relation.ReflTransGen.head hstep hgpath⟩, hgpure⟩

/-! ### Lemmas `lem:boolean_recolouring`, `lem:unique_saturation2`, and `|T_f| ≥ 7` -/

/-- **Lemma `lem:boolean_recolouring`** (`main.tex:428-435`): for a saturated polymorphism `f`,
a boolean set `X` is static if and only if `X ∩ T_f` is non-empty. -/
theorem isStatic_iff_inter_minTwoSetUnion_nonempty {n : ℕ} {f : PolLO23 n} (hsat : IsSaturated f)
    {X : Finset (Fin n)} (hbool : IsBooleanSet f X) :
    IsStatic f X ↔ (X ∩ minTwoSetUnion f).Nonempty := by
  rw [isStatic_iff_exists_booleanPartition hbool]
  constructor
  · intro ⟨U, V, hP, _, hUbool, hVbool⟩
    have hUc2 : f Uᶜ = 2 := hsat.2 U hUbool
    obtain ⟨Q, hQUc, hQmin⟩ := exists_minimalTwoSet_subset hUc2
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    have hQV : Q ⊆ V := by
      intro a haQ
      have haUc : a ∈ Uᶜ := hQUc haQ
      have haU : a ∉ U := mem_compl.mp haUc
      have haT : a ∈ minTwoSetUnion f := mem_minTwoSetUnion_iff.mpr ⟨Q, hQmin, haQ⟩
      have haX : a ∉ X := Finset.disjoint_right.mp hempty haT
      have hcov : a ∈ X ∪ U ∪ V := by rw [hP.2.2.2]; exact mem_univ a
      simp only [mem_union, haX, haU, false_or] at hcov
      exact hcov
    exact hVbool (hsat.1 Q V hQmin.1 hQV)
  · intro ⟨a, ha⟩
    rw [mem_inter, mem_minTwoSetUnion_iff] at ha
    obtain ⟨haX, Q, hQmin, haQ⟩ := ha
    refine ⟨Q \ X, (Q ∪ X)ᶜ, ?_, hbool, ?_, ?_⟩
    · refine ⟨disjoint_sdiff, disjoint_compl_right.mono_left subset_union_right,
        disjoint_compl_right.mono_left (sdiff_subset.trans subset_union_left), ?_⟩
      ext b
      simp only [mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]
      by_cases hbX : b ∈ X
      · exact Or.inl (Or.inl hbX)
      · by_cases hbQ : b ∈ Q
        · exact Or.inl (Or.inr ⟨hbQ, hbX⟩)
        · exact Or.inr (fun h ↦ h.elim hbQ hbX)
    · have hss : Q \ X ⊂ Q := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨sdiff_subset, fun heq ↦ ?_⟩
        have : a ∈ Q \ X := heq.symm ▸ haQ
        exact (mem_sdiff.mp this).2 haX
      exact hQmin.2 (Q \ X) hss
    · exact isBooleanSet_of_disjoint_twoSet hQmin.1
        (disjoint_compl_left.mono_right subset_union_left)

/-- For a saturated polymorphism `f` with no small `2`-sets, `T_f` has at least `7` elements
(used in `lem:induction_step`, `main.tex:856`). -/
theorem seven_le_card_minTwoSetUnion {n : ℕ} {f : PolLO23 n} (hsat : IsSaturated f)
    (hpure : NoSmallTwoSets f) :
    7 ≤ (minTwoSetUnion f).card := by
  classical
  by_contra hlt
  have hle6 : (minTwoSetUnion f).card ≤ 6 := by omega
  set T := minTwoSetUnion f with hTdef
  have hTle : T.card ≤ 6 := hle6
  obtain ⟨A, hAT, hAcard⟩ : ∃ A ⊆ T, A.card = min 3 T.card :=
    Finset.exists_subset_card_eq (Nat.min_le_right 3 T.card)
  have hA3 : A.card ≤ 3 := by omega
  have hB3 : (T \ A).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hAT]; omega
  have hAbool : IsBooleanSet f A := hpure.isBooleanSet_of_card_le_three hA3
  have hAc2 : f Aᶜ = 2 := hsat.2 A hAbool
  obtain ⟨Q, hQAc, hQmin⟩ := exists_minimalTwoSet_subset hAc2
  have hQT : Q ⊆ T := fun a ha ↦ mem_minTwoSetUnion_iff.mpr ⟨Q, hQmin, ha⟩
  have hQsub : Q ⊆ T \ A := fun a ha ↦
    mem_sdiff.mpr ⟨hQT ha, mem_compl.mp (hQAc ha)⟩
  have hQ4 : 4 ≤ Q.card := hpure Q hQmin.1
  have hQle : Q.card ≤ 3 := (Finset.card_le_card hQsub).trans hB3
  omega

/-- For a saturated polymorphism `f` with no small `2`-sets, every subset of size at least `n - 3`
is a `2`-set (`main.tex:547`). -/
theorem twoSet_of_sub_three_le_card {n : ℕ} {f : PolLO23 n} (hsat : IsSaturated f)
    (hpure : NoSmallTwoSets f) {X : Finset (Fin n)} (hX : n - 3 ≤ X.card) :
    f X = 2 := by
  have hXc3 : Xᶜ.card ≤ 3 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  simpa using hsat.2 Xᶜ (hpure.isBooleanSet_of_card_le_three hXc3)

/-- **Lemma `lem:unique_saturation2`** (`main.tex:439-447`): for `f` of arity `n ≥ 7` with no small
`2`-sets, a boolean set `X` of `f`, and a pure saturation `g` of `f`:
- if `|X| ≥ n - 3` or some proper subset of `X` is a `2`-set of `f`, then `g X ≠ f X`;
- if moreover `g` is the unique pure saturation of `f`, then the converse holds. -/
theorem pureSaturation_ne_of_large_or_subset {n : ℕ} {f g : PolLO23 n}
    (hg : IsPureSaturation f g) {X : Finset (Fin n)} (hX : IsBooleanSet f X) :
    (n - 3 ≤ X.card ∨ ∃ Z : Finset (Fin n), Z ⊂ X ∧ f Z = 2) → g X ≠ f X := by
  rintro (hlarge | ⟨Z, hZX, hZ2⟩)
  · have hgX : g X = 2 := twoSet_of_sub_three_le_card hg.1.1 hg.2 hlarge
    exact hgX.symm ▸ Ne.symm hX
  · have hgZ : g Z = 2 := (isSaturation_iff.mp hg.1).2.1 Z hZ2
    have hgX : g X = 2 := hg.1.1.1 Z X hgZ hZX.subset
    exact hgX.symm ▸ Ne.symm hX

/-- Converse direction of **Lemma `lem:unique_saturation2`** (`main.tex:439-447`) when `g` is the
unique pure saturation of `f`. -/
theorem unique_pureSaturation_ne_iff {n : ℕ} (hn : 7 ≤ n) {f g : PolLO23 n}
    (hg : IsPureSaturation f g) (huniq : ∀ g', IsPureSaturation f g' → g' = g)
    {X : Finset (Fin n)} (hX : IsBooleanSet f X) :
    g X ≠ f X ↔ n - 3 ≤ X.card ∨ ∃ Z : Finset (Fin n), Z ⊂ X ∧ f Z = 2 := by
  refine ⟨fun hne ↦ ?_, pureSaturation_ne_of_large_or_subset hg hX⟩
  have hgX2 : g X = 2 := by
    by_contra hbool
    exact hne ((isSaturation_iff.mp hg.1).2.2 X hbool)
  by_contra hcon
  push Not at hcon
  obtain ⟨hsmall, hnosub⟩ := hcon
  have hXc4 : 4 ≤ Xᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hXcne : Xᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hXcbool : IsBooleanSet f Xᶜ := fun hXc2 ↦
    not_disjoint_twoSets g hgX2 ((isSaturation_iff.mp hg.1).2.1 Xᶜ hXc2) disjoint_compl_right
  have hinter : ∀ Z : Finset (Fin n), f Z = 2 → (Xᶜ ∩ Z).Nonempty := by
    intro Z hZ2
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    have hZX : Z ⊆ X := by
      have := Finset.subset_compl_iff_disjoint_left.mpr hempty
      simpa using this
    by_cases heq : Z = X
    · exact hX (heq ▸ hZ2)
    · exact hnosub Z (Finset.ssubset_iff_subset_ne.mpr ⟨hZX, heq⟩) hZ2
  obtain ⟨-, f', hf'⟩ := (isRecolorableTo_two_iff hXcbool hXcne).mpr hinter
  have hstep : RecolorTwoStep f f' := ⟨Xᶜ, hXcbool, hf'⟩
  have hf'pure : NoSmallTwoSets f' := by
    intro Z hZ2
    change f'.toFun Z = 2 at hZ2
    rw [hf'] at hZ2
    unfold updateColor at hZ2
    split_ifs at hZ2 with hZc
    · exact hZc ▸ hXc4
    · exact hg.2 Z ((isSaturation_iff.mp hg.1).2.1 Z hZ2)
  obtain ⟨g', hg'sat, hg'pure⟩ := exists_pureSaturation hn hf'pure
  have hg'f : IsPureSaturation f g' :=
    ⟨⟨hg'sat.1, Relation.ReflTransGen.head hstep hg'sat.2⟩, hg'pure⟩
  have heq : g' = g := huniq g' hg'f
  have hf'Xc : f' Xᶜ = 2 := by change f'.toFun Xᶜ = 2; rw [hf']; simp [updateColor]
  have hg'Xc : g' Xᶜ = 2 := (isSaturation_iff.mp hg'sat).2.1 Xᶜ hf'Xc
  rw [heq] at hg'Xc
  exact not_disjoint_twoSets g hgX2 hg'Xc disjoint_compl_right

end Papers.arxiv_2508_14606
