module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Ong, Dexter Kozen, "A Decision
   Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism", arXiv:2507.10980,
   https://arxiv.org/abs/2507.10980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.VectorMeasure.Defs

import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# Finite Prefix-Closed Trees and Cylinder Sets on `ℕ^(Σ*)`

This module formalizes finite prefix-closed trees `FiniteTree Γ`, their boundaries `∂A`, tree
grafting `A ∪ xB`, and cylinder sets `[α]_A` on `ℕ^(Σ*)` from Section 2.3 of Ong and Kozen,
*A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism*
(`arXiv:2507.10980`).
-/

public section

namespace Papers.arxiv_2507_10980

open MeasureTheory

/-! ## Word Prefixes and Finite Trees -/

/-- `IsWordPrefix x y` holds when `x` is a prefix of `y` in the free monoid `Γ*`. -/
def IsWordPrefix {Γ : Type*} (x y : FreeMonoid Γ) : Prop :=
  x.toList <+: y.toList

/-- Characterization of `IsWordPrefix` in terms of `List.IsPrefix`. -/
theorem isWordPrefix_iff_toList {Γ : Type*} {x y : FreeMonoid Γ} :
    IsWordPrefix x y ↔ x.toList <+: y.toList := Iff.rfl

/-- Prefix-incomparability of a set of strings `B ⊆ Γ*`. -/
def PairwisePrefixIncomparable {Γ : Type*} (B : Set (FreeMonoid Γ)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, IsWordPrefix x y → x = y

/-- Unfolding lemma for `PairwisePrefixIncomparable`. -/
theorem pairwisePrefixIncomparable_iff {Γ : Type*} {B : Set (FreeMonoid Γ)} :
    PairwisePrefixIncomparable B ↔ ∀ x ∈ B, ∀ y ∈ B, IsWordPrefix x y → x = y := Iff.rfl

/-- Subsets of pairwise prefix-incomparable sets are pairwise prefix-incomparable. -/
theorem PairwisePrefixIncomparable.mono {Γ : Type*} {A B : Set (FreeMonoid Γ)}
    (hsub : A ⊆ B) (hB : PairwisePrefixIncomparable B) : PairwisePrefixIncomparable A :=
  fun x hx y hy hp ↦ hB x (hsub hx) y (hsub hy) hp

/-- `IsWordPrefix x y` is equivalent to `∃ z, y = x * z`. -/
theorem isWordPrefix_iff_exists_mul {Γ : Type*} {x y : FreeMonoid Γ} :
    IsWordPrefix x y ↔ ∃ z : FreeMonoid Γ, y = x * z := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨FreeMonoid.ofList l, ?_⟩
    apply FreeMonoid.toListEquiv.injective
    change y.toList = (x * FreeMonoid.ofList l).toList
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]
    exact hl.symm
  · rintro ⟨z, rfl⟩
    exact ⟨z.toList, by simp [FreeMonoid.toList_mul]⟩

/-- Reflexivity of `IsWordPrefix`. -/
theorem isWordPrefix_refl {Γ : Type*} (x : FreeMonoid Γ) : IsWordPrefix x x :=
  List.prefix_refl x.toList

/-- Antisymmetry of `IsWordPrefix`. -/
theorem isWordPrefix_antisymm {Γ : Type*} {x y : FreeMonoid Γ}
    (hxy : IsWordPrefix x y) (hyx : IsWordPrefix y x) : x = y := by
  apply FreeMonoid.toListEquiv.injective
  exact List.IsPrefix.eq_of_length hxy (le_antisymm hxy.length_le hyx.length_le)

/-- Transitivity of `IsWordPrefix`. -/
theorem isWordPrefix_trans {Γ : Type*} {x y z : FreeMonoid Γ}
    (hxy : IsWordPrefix x y) (hyz : IsWordPrefix y z) : IsWordPrefix x z :=
  hxy.trans hyz

/-- The empty word `1` is a prefix of every word. -/
theorem one_isWordPrefix {Γ : Type*} (x : FreeMonoid Γ) : IsWordPrefix 1 x :=
  List.nil_prefix

/-- If `x` is a prefix of `y`, then `x.toList.length ≤ y.toList.length`. -/
theorem IsWordPrefix.length_le {Γ : Type*} {x y : FreeMonoid Γ}
    (h : IsWordPrefix x y) : x.toList.length ≤ y.toList.length :=
  List.IsPrefix.length_le h

/-- Two prefixes of the same word are comparable. -/
theorem isWordPrefix_total_of_prefix {Γ : Type*} {x y z : FreeMonoid Γ}
    (hx : IsWordPrefix x z) (hy : IsWordPrefix y z) :
    IsWordPrefix x y ∨ IsWordPrefix y x := by
  rcases hx with ⟨lx, hlx⟩
  rcases hy with ⟨ly, hly⟩
  have h := hlx.trans hly.symm
  rcases List.append_eq_append_iff.mp h with ⟨c, h1, _⟩ | ⟨c, h1, _⟩
  · exact Or.inl ⟨c, h1.symm⟩
  · exact Or.inr ⟨c, h1.symm⟩

/-- Left multiplication preserves and reflects `IsWordPrefix`. -/
theorem isWordPrefix_mul_left_iff {Γ : Type*} (u x y : FreeMonoid Γ) :
    IsWordPrefix (u * x) (u * y) ↔ IsWordPrefix x y := by
  simp only [isWordPrefix_iff_exists_mul, mul_assoc, mul_right_inj]

/-- If `u * x = u * y` in `FreeMonoid Γ`, then `x = y`. -/
theorem freeMonoid_mul_left_cancel {Γ : Type*} {u x y : FreeMonoid Γ}
    (h : u * x = u * y) : x = y := by
  have h' : u.toList ++ x.toList = u.toList ++ y.toList := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
  exact FreeMonoid.toListEquiv.injective (List.append_cancel_left h')

/-- If `A` and `B` are pairwise prefix-incomparable, so is their concatenation product `A * B`. -/
theorem PairwisePrefixIncomparable.mul {Γ : Type*} {A B : Set (FreeMonoid Γ)}
    (hA : PairwisePrefixIncomparable A) (hB : PairwisePrefixIncomparable B) :
    PairwisePrefixIncomparable { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } := by
  rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ hpref
  have hu₁_pref : IsWordPrefix u₁ (u₂ * v₂) :=
    isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨v₁, rfl⟩) hpref
  have hu₂_pref : IsWordPrefix u₂ (u₂ * v₂) := isWordPrefix_iff_exists_mul.mpr ⟨v₂, rfl⟩
  have hu_eq : u₁ = u₂ := by
    rcases isWordPrefix_total_of_prefix hu₁_pref hu₂_pref with h | h
    · exact hA u₁ hu₁ u₂ hu₂ h
    · exact (hA u₂ hu₂ u₁ hu₁ h).symm
  subst hu_eq
  have hv_pref : IsWordPrefix v₁ v₂ := (isWordPrefix_mul_left_iff u₁ v₁ v₂).mp hpref
  rw [hB v₁ hv₁ v₂ hv₂ hv_pref]

/-- Every singleton set of words is pairwise prefix-incomparable. -/
theorem pairwisePrefixIncomparable_singleton {Γ : Type*} (x : FreeMonoid Γ) :
    PairwisePrefixIncomparable ({x} : Set (FreeMonoid Γ)) := by
  intro u hu v hv _
  rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]

/-- A finite tree is a finite prefix-closed subset of `Γ*`. -/
@[ext]
structure FiniteTree (Γ : Type*) where
  /-- Underlying finite set of words in `Γ*`. -/
  carrier : Finset (FreeMonoid Γ)
  /-- Closure under taking word prefixes. -/
  prefix_closed : ∀ {x y : FreeMonoid Γ}, y ∈ carrier → IsWordPrefix x y → x ∈ carrier

namespace FiniteTree

variable {Γ : Type*}

/-- The empty finite tree `∅`. -/
def empty : FiniteTree Γ where
  carrier := ∅
  prefix_closed hy _ := by simp at hy

/-- Carrier of `FiniteTree.empty`. -/
@[simp]
theorem carrier_empty : (empty : FiniteTree Γ).carrier = ∅ := by rfl

/-- The singleton tree `{ε}`. -/
def singletonOne : FiniteTree Γ where
  carrier := {1}
  prefix_closed {x y} hy hxy := by
    simp only [Finset.mem_singleton] at hy ⊢
    subst hy
    exact isWordPrefix_antisymm hxy (one_isWordPrefix x)

/-- Carrier of `FiniteTree.singletonOne`. -/
@[simp]
theorem carrier_singletonOne : (singletonOne : FiniteTree Γ).carrier = {1} := by rfl

/-- Union of two finite trees is a finite tree. -/
noncomputable def union (A B : FiniteTree Γ) : FiniteTree Γ := by
  classical
  exact
    { carrier := A.carrier ∪ B.carrier
      prefix_closed := fun {x y} hy hxy ↦ by
        rw [Finset.mem_union] at hy ⊢
        exact hy.imp (fun h ↦ A.prefix_closed h hxy) (fun h ↦ B.prefix_closed h hxy) }

/-- Membership in `A.union B`. -/
@[simp]
theorem mem_union_iff (A B : FiniteTree Γ) (w : FreeMonoid Γ) :
    w ∈ (A.union B).carrier ↔ w ∈ A.carrier ∨ w ∈ B.carrier := by
  classical
  simp [union]

/-- The set of all words of length strictly less than `n`, as a finite tree. -/
noncomputable def ltLen [Fintype Γ] (n : ℕ) : FiniteTree Γ := by
  classical
  refine ⟨(Finset.range n).biUnion fun k ↦
      (Finset.univ : Finset (List.Vector Γ k)).image (fun v ↦ FreeMonoid.ofList v.toList), ?_⟩
  intro x y hy hxy
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and] at hy ⊢
  rcases hy with ⟨k, hk, v, hv⟩
  have hlen : x.toList.length < n := by
    have hy_len : y.toList.length = k := by
      rw [← hv, FreeMonoid.toList_ofList]
      exact v.2
    exact lt_of_le_of_lt hxy.length_le (hy_len ▸ hk)
  refine ⟨x.toList.length, hlen, ⟨x.toList, rfl⟩, ?_⟩
  simp

/-- Membership characterization for `FiniteTree.ltLen`. -/
@[simp]
theorem mem_ltLen_iff [Fintype Γ] {n : ℕ} {x : FreeMonoid Γ} :
    x ∈ (ltLen n : FiniteTree Γ).carrier ↔ x.toList.length < n := by
  classical
  simp only [ltLen, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, v, rfl⟩
    rw [FreeMonoid.toList_ofList, List.Vector.toList_length]
    exact hk
  · intro hx
    refine ⟨x.toList.length, hx, ⟨x.toList, rfl⟩, ?_⟩
    simp

/-- Predicate characterizing boundary elements `x ∈ ∂A`: prefix-minimal elements of `Γ* \ A`. -/
def IsBoundary (A : FiniteTree Γ) (x : FreeMonoid Γ) : Prop :=
  x ∉ A.carrier ∧ ∀ y : FreeMonoid Γ, IsWordPrefix y x → y ≠ x → y ∈ A.carrier

/-- Unfolding characterization of `A.IsBoundary x`. -/
theorem isBoundary_iff (A : FiniteTree Γ) (x : FreeMonoid Γ) :
    A.IsBoundary x ↔
      x ∉ A.carrier ∧ ∀ y : FreeMonoid Γ, IsWordPrefix y x → y ≠ x → y ∈ A.carrier :=
  by rfl

/-- The boundary `∂A` as a `Finset` when `Γ` is finite. -/
noncomputable def boundary [Fintype Γ] (A : FiniteTree Γ) : Finset (FreeMonoid Γ) := by
  classical
  exact if A.carrier = ∅ then {1}
    else (A.carrier.biUnion fun y ↦
      (Finset.univ : Finset Γ).image fun a ↦ y * FreeMonoid.of a).filter (· ∉ A.carrier)

/-- Characterization of membership in `A.boundary`. -/
theorem mem_boundary_iff [Fintype Γ] (A : FiniteTree Γ) (x : FreeMonoid Γ) :
    x ∈ A.boundary ↔ A.IsBoundary x := by
  classical
  unfold boundary IsBoundary
  split_ifs with hA
  · simp only [hA, Finset.mem_singleton, Finset.notMem_empty, not_false_eq_true, true_and]
    constructor
    · rintro rfl y hy hne
      exact absurd (isWordPrefix_antisymm hy (one_isWordPrefix y)) hne
    · intro h
      by_contra hx
      exact h 1 (one_isWordPrefix x) (Ne.symm hx)
  · have h1 : (1 : FreeMonoid Γ) ∈ A.carrier := by
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact A.prefix_closed hw (one_isWordPrefix w)
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨y, hyA, a, rfl⟩, hxnot⟩
      refine ⟨hxnot, fun z hzx hzne ↦ ?_⟩
      have hlen : z.toList.length ≤ y.toList.length := by
        have hlt : z.toList.length < (y * FreeMonoid.of a).toList.length := by
          rcases lt_or_eq_of_le hzx.length_le with hlt | heq
          · exact hlt
          · exact absurd (FreeMonoid.toListEquiv.injective (List.IsPrefix.eq_of_length hzx heq))
              hzne
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
          List.length_singleton] at hlt
        omega
      have hzy : IsWordPrefix z y := by
        rcases isWordPrefix_total_of_prefix hzx
            (isWordPrefix_iff_exists_mul.mpr ⟨FreeMonoid.of a, rfl⟩) with h | h
        · exact h
        · have heq : y = z := FreeMonoid.toListEquiv.injective
            (List.IsPrefix.eq_of_length h (le_antisymm h.length_le hlen))
          rw [heq]
          exact isWordPrefix_refl z
      exact A.prefix_closed hyA hzy
    · rintro ⟨hxnot, hproper⟩
      refine ⟨?_, hxnot⟩
      have hx_ne_one : x ≠ 1 := fun h ↦ hxnot (h ▸ h1)
      have hl_ne : x.toList ≠ [] := fun h ↦ hx_ne_one (FreeMonoid.toListEquiv.injective h)
      rcases List.eq_nil_or_concat x.toList with hnil | ⟨init, a, hinit⟩
      · exact absurd hnil hl_ne
      · rw [List.concat_eq_append] at hinit
        refine ⟨FreeMonoid.ofList init, ?_, a, ?_⟩
        · have hpref : IsWordPrefix (FreeMonoid.ofList init) x := by
            refine ⟨[a], ?_⟩
            rw [FreeMonoid.toList_ofList]
            exact hinit.symm
          have hne : FreeMonoid.ofList init ≠ x := by
            intro h
            have hlen := congrArg (fun z : FreeMonoid Γ ↦ z.toList.length) h
            rw [FreeMonoid.toList_ofList, hinit, List.length_append, List.length_singleton] at hlen
            omega
          exact hproper _ hpref hne
        · apply FreeMonoid.toListEquiv.injective
          change (FreeMonoid.ofList init * FreeMonoid.of a).toList = x.toList
          rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of]
          exact hinit.symm

/-- Elements of `A.boundary` are pairwise prefix-incomparable. -/
theorem boundary_prefix_incomparable [Fintype Γ] (A : FiniteTree Γ) :
    PairwisePrefixIncomparable (A.boundary : Set (FreeMonoid Γ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, A.mem_boundary_iff] at hx hy
  by_contra hne
  exact hx.1 (hy.2 x hxy hne)

/-- Every word outside `A` has a prefix in `∂A`. -/
theorem exists_boundary_prefix_of_notMem [Fintype Γ] (A : FiniteTree Γ) {w : FreeMonoid Γ}
    (hw : w ∉ A.carrier) : ∃ x ∈ A.boundary, IsWordPrefix x w := by
  have hex : ∃ n, ∃ x : FreeMonoid Γ, x.toList.length = n ∧ IsWordPrefix x w ∧ x ∉ A.carrier :=
    ⟨w.toList.length, w, rfl, isWordPrefix_refl w, hw⟩
  classical
  obtain ⟨x, hlen, hxw, hxnot⟩ := Nat.find_spec hex
  refine ⟨x, (A.mem_boundary_iff x).mpr ⟨hxnot, fun y hyx hyne ↦ ?_⟩, hxw⟩
  by_contra hynot
  have hlt : y.toList.length < Nat.find hex := by
    rw [← hlen]
    rcases lt_or_eq_of_le hyx.length_le with h | h
    · exact h
    · exact absurd (FreeMonoid.toListEquiv.injective (List.IsPrefix.eq_of_length hyx h)) hyne
  exact Nat.find_min hex hlt ⟨y, rfl, isWordPrefix_trans hyx hxw, hynot⟩

/-- For a nonempty finite alphabet, `∂A` is always nonempty. -/
theorem boundary_nonempty [Fintype Γ] [Nonempty Γ] (A : FiniteTree Γ) :
    A.boundary.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty Γ›
  have hpow_len : ∀ k : ℕ, ((FreeMonoid.of a) ^ k).toList.length = k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ih, FreeMonoid.toList_of,
        List.length_singleton]
  let N := A.carrier.sup (fun u ↦ u.toList.length) + 1
  have hw_not : (FreeMonoid.of a) ^ N ∉ A.carrier := by
    intro hw
    have hle : ((FreeMonoid.of a) ^ N).toList.length ≤
        A.carrier.sup (fun u ↦ u.toList.length) :=
      Finset.le_sup (f := fun u : FreeMonoid Γ ↦ u.toList.length) hw
    rw [hpow_len N] at hle
    omega
  obtain ⟨x, hx, _⟩ := A.exists_boundary_prefix_of_notMem hw_not
  exact ⟨x, hx⟩

/-- `∂∅ = {1}`. -/
@[simp]
theorem boundary_empty [Fintype Γ] : (empty : FiniteTree Γ).boundary = {1} := by
  classical
  simp [boundary, empty]

/-- Membership in `∂{1}`: `x ∈ ∂{1} ↔ ∃ a, x = of a`. -/
theorem mem_boundary_singletonOne_iff [Fintype Γ] (x : FreeMonoid Γ) :
    x ∈ (singletonOne : FiniteTree Γ).boundary ↔ ∃ a : Γ, x = FreeMonoid.of a := by
  rw [mem_boundary_iff]
  constructor
  · rintro ⟨hxnot, hprop⟩
    have hx1 : x ≠ 1 := by simpa [singletonOne] using hxnot
    have hl : x.toList ≠ [] := fun h ↦ hx1 (FreeMonoid.toListEquiv.injective h)
    obtain ⟨a, l, hl'⟩ := List.exists_cons_of_ne_nil hl
    have hpref : IsWordPrefix (FreeMonoid.of a) x :=
      ⟨l, by simpa [FreeMonoid.toList_of] using hl'.symm⟩
    have heq : FreeMonoid.of a = x := by
      by_contra hne
      have hmem := hprop (FreeMonoid.of a) hpref hne
      simp [singletonOne] at hmem
    exact ⟨a, heq.symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨by simp [singletonOne], fun y hy hne ↦ ?_⟩
    have hlen : y.toList.length < 1 := by
      rcases lt_or_eq_of_le hy.length_le with h | h
      · simpa [FreeMonoid.toList_of] using h
      · exact absurd (FreeMonoid.toListEquiv.injective (List.IsPrefix.eq_of_length hy h)) hne
    have hy0 : y.toList = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hlen)
    have hy1 : y = 1 := FreeMonoid.toListEquiv.injective hy0
    simp [singletonOne, hy1]

/-- Inserting a boundary element `x ∈ ∂A` yields a finite tree `A ∪ {x}`. -/
noncomputable def insert [Fintype Γ] (A : FiniteTree Γ) (x : FreeMonoid Γ)
    (hx : x ∈ A.boundary) : FiniteTree Γ := by
  classical
  exact
    { carrier := Insert.insert x A.carrier
      prefix_closed := fun {u y} hy huy ↦ by
        rw [Finset.mem_insert] at hy ⊢
        rcases hy with hyx | hyA
        · rw [hyx] at huy
          by_cases hux : u = x
          · exact Or.inl hux
          · exact Or.inr (((A.mem_boundary_iff x).mp hx).2 u huy hux)
        · exact Or.inr (A.prefix_closed hyA huy) }

/-- Membership in `A.insert x hx`. -/
@[simp]
theorem mem_insert_iff [Fintype Γ] (A : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) (w : FreeMonoid Γ) :
    w ∈ (A.insert x hx).carrier ↔ w = x ∨ w ∈ A.carrier := by
  classical
  have h : (A.insert x hx).carrier = Insert.insert x A.carrier := rfl
  simp [h]

/-- Cardinality increases by `1` on inserting a boundary node. -/
theorem card_insert [Fintype Γ] (A : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) :
    (A.insert x hx).carrier.card = A.carrier.card + 1 := by
  classical
  exact Finset.card_insert_of_notMem ((A.mem_boundary_iff x).mp hx).1

/-- Grafting a finite tree `B` onto `A` at a boundary node `x ∈ ∂A`: `A ∪ xB`. -/
noncomputable def graft [Fintype Γ] (A : FiniteTree Γ) (x : FreeMonoid Γ)
    (B : FiniteTree Γ) (hx : x ∈ A.boundary) : FiniteTree Γ := by
  classical
  exact
    { carrier := A.carrier ∪ B.carrier.image (x * ·)
      prefix_closed := fun {u y} hy huy ↦ by
        rw [Finset.mem_union] at hy ⊢
        rcases hy with hyA | hyB
        · exact Or.inl (A.prefix_closed hyA huy)
        · rw [Finset.mem_image] at hyB
          rcases hyB with ⟨b, hbB, rfl⟩
          have hx_pref : IsWordPrefix x (x * b) := isWordPrefix_iff_exists_mul.mpr ⟨b, rfl⟩
          rcases isWordPrefix_total_of_prefix huy hx_pref with hux | hxu
          · by_cases heq : u = x
            · subst heq
              refine Or.inr (Finset.mem_image.mpr
                ⟨1, B.prefix_closed hbB (one_isWordPrefix b), by simp⟩)
            · exact Or.inl (((A.mem_boundary_iff x).mp hx).2 u hux heq)
          · obtain ⟨v, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxu
            have hvb : IsWordPrefix v b := (isWordPrefix_mul_left_iff x v b).mp huy
            exact Or.inr (Finset.mem_image.mpr ⟨v, B.prefix_closed hbB hvb, rfl⟩) }

/-- Membership characterization for `A.graft x B hx`. -/
@[simp]
theorem mem_graft_iff [Fintype Γ] (A B : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) (w : FreeMonoid Γ) :
    w ∈ (A.graft x B hx).carrier ↔ w ∈ A.carrier ∨ ∃ b ∈ B.carrier, x * b = w := by
  classical
  simp [graft]

/-- `A` and `xB` are disjoint for `x ∈ ∂A`. -/
theorem disjoint_graft [Fintype Γ] (A : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) {w : FreeMonoid Γ} (hwA : w ∈ A.carrier)
    {b : FreeMonoid Γ} (hb : x * b = w) : False := by
  have hxA : x ∈ A.carrier := A.prefix_closed hwA (isWordPrefix_iff_exists_mul.mpr ⟨b, hb.symm⟩)
  exact ((A.mem_boundary_iff x).mp hx).1 hxA

/-- Grafting the empty tree does not change `A`. -/
@[simp]
theorem graft_empty [Fintype Γ] (A : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) : A.graft x empty hx = A := by
  ext w
  rw [A.mem_graft_iff]
  simp [empty]

/-- Grafting `{1}` at `x ∈ ∂A` equals `A.insert x hx`. -/
theorem graft_singletonOne [Fintype Γ] (A : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) : A.graft x singletonOne hx = A.insert x hx := by
  ext w
  rw [A.mem_graft_iff, A.mem_insert_iff]
  simp [singletonOne, or_comm, eq_comm]

/-- Membership characterization of `∂(A ∪ xB)`: `∂(A ∪ xB) = (∂A \ {x}) ∪ x(∂B)`. -/
theorem mem_boundary_graft_iff [Fintype Γ] (A B : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) (w : FreeMonoid Γ) :
    w ∈ (A.graft x B hx).boundary ↔
      (w ∈ A.boundary ∧ w ≠ x) ∨ ∃ v ∈ B.boundary, x * v = w := by
  rw [mem_boundary_iff]
  constructor
  · rintro ⟨hwnot, hprop⟩
    simp only [mem_graft_iff, not_or, not_exists, not_and] at hwnot
    by_cases hxw : IsWordPrefix x w
    · right
      obtain ⟨v, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxw
      refine ⟨v, (B.mem_boundary_iff v).mpr ⟨?_, ?_⟩, rfl⟩
      · intro hvB
        exact hwnot.2 v hvB rfl
      · intro u huv hune
        have hmem := hprop (x * u) ((isWordPrefix_mul_left_iff x u v).mpr huv)
          (fun h ↦ hune (freeMonoid_mul_left_cancel h))
        rw [mem_graft_iff] at hmem
        rcases hmem with hA | ⟨b, hbB, hxb⟩
        · exact absurd (A.prefix_closed hA (isWordPrefix_iff_exists_mul.mpr ⟨u, rfl⟩))
            ((A.mem_boundary_iff x).mp hx).1
        · exact freeMonoid_mul_left_cancel hxb ▸ hbB
    · left
      refine ⟨(A.mem_boundary_iff w).mpr ⟨hwnot.1, ?_⟩, fun h ↦ hxw (h ▸ isWordPrefix_refl w)⟩
      intro u huw hune
      have hmem := hprop u huw hune
      rw [mem_graft_iff] at hmem
      rcases hmem with hA | ⟨b, _, rfl⟩
      · exact hA
      · exact absurd (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨b, rfl⟩) huw) hxw
  · rintro (⟨hwA, hwnex⟩ | ⟨v, hvB, rfl⟩)
    · rw [mem_boundary_iff] at hwA
      have hnot_pref : ¬ IsWordPrefix x w := fun h ↦
        hwnex (A.boundary_prefix_incomparable x hx w ((A.mem_boundary_iff w).mpr hwA) h).symm
      refine ⟨?_, fun u huw hune ↦ ?_⟩
      · simp only [mem_graft_iff, not_or, not_exists, not_and]
        exact ⟨hwA.1, fun b _ hxb ↦ hnot_pref (isWordPrefix_iff_exists_mul.mpr ⟨b, hxb.symm⟩)⟩
      · exact (mem_graft_iff A B hx u).mpr (Or.inl (hwA.2 u huw hune))
    · rw [mem_boundary_iff] at hvB
      refine ⟨?_, fun u huv hune ↦ ?_⟩
      · simp only [mem_graft_iff, not_or, not_exists, not_and]
        refine ⟨fun hA ↦ ((A.mem_boundary_iff x).mp hx).1
            (A.prefix_closed hA (isWordPrefix_iff_exists_mul.mpr ⟨v, rfl⟩)), ?_⟩
        intro b hbB hxb
        exact hvB.1 (freeMonoid_mul_left_cancel hxb ▸ hbB)
      · rw [mem_graft_iff]
        have hx_pref : IsWordPrefix x (x * v) := isWordPrefix_iff_exists_mul.mpr ⟨v, rfl⟩
        rcases isWordPrefix_total_of_prefix huv hx_pref with hux | hxu
        · by_cases heq : u = x
          · subst heq
            have hv1 : v ≠ 1 := fun h ↦ hune (by simp [h])
            exact Or.inr ⟨1, hvB.2 1 (one_isWordPrefix v) hv1.symm, by simp⟩
          · exact Or.inl (((A.mem_boundary_iff x).mp hx).2 u hux heq)
        · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxu
          have hzv : IsWordPrefix z v := (isWordPrefix_mul_left_iff x z v).mp huv
          have hzne : z ≠ v := fun h ↦ hune (by simp [h])
          exact Or.inr ⟨z, hvB.2 z hzv hzne, rfl⟩

/-- Membership characterization of `∂(A ∪ {x})`: `∂(A ∪ {x}) = (∂A \ {x}) ∪ xΓ`. -/
theorem mem_boundary_insert_iff [Fintype Γ] (A : FiniteTree Γ) {x : FreeMonoid Γ}
    (hx : x ∈ A.boundary) (w : FreeMonoid Γ) :
    w ∈ (A.insert x hx).boundary ↔
      (w ∈ A.boundary ∧ w ≠ x) ∨ ∃ a : Γ, x * FreeMonoid.of a = w := by
  rw [← graft_singletonOne A hx, mem_boundary_graft_iff]
  simp [mem_boundary_singletonOne_iff]

/-- Associativity of tree grafting: `(A ∪ xB) ∪ xyC = A ∪ x(B ∪ yC)`. -/
theorem graft_graft [Fintype Γ] (A B C : FiniteTree Γ)
    {x y : FreeMonoid Γ} (hx : x ∈ A.boundary) (hy : y ∈ B.boundary) :
    (A.graft x B hx).graft (x * y) C
        ((mem_boundary_graft_iff A B hx (x * y)).mpr (Or.inr ⟨y, hy, rfl⟩)) =
      A.graft x (B.graft y C hy) hx := by
  ext w
  simp only [mem_graft_iff]
  constructor
  · rintro ((hA | ⟨b, hbB, rfl⟩) | ⟨c, hcC, rfl⟩)
    · exact Or.inl hA
    · exact Or.inr ⟨b, Or.inl hbB, rfl⟩
    · exact Or.inr ⟨y * c, Or.inr ⟨c, hcC, rfl⟩, (mul_assoc x y c).symm⟩
  · rintro (hA | ⟨u, huB | ⟨c, hcC, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr ⟨u, huB, rfl⟩)
    · exact Or.inr ⟨c, hcC, mul_assoc x y c⟩

/-- The `a`-branch subtree `A_a = {w | a * w ∈ A}` of a finite tree `A`. -/
noncomputable def subTree (A : FiniteTree Γ) (a : Γ) : FiniteTree Γ := by
  classical
  exact
    { carrier := (A.carrier.filter (fun w ↦ IsWordPrefix (FreeMonoid.of a) w)).image
        (fun w ↦ FreeMonoid.ofList w.toList.tail)
      prefix_closed := fun {u v} hv huv ↦ by
        rw [Finset.mem_image] at hv ⊢
        rcases hv with ⟨w, hw, rfl⟩
        rw [Finset.mem_filter] at hw
        obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hw.2
        have hz : FreeMonoid.ofList (FreeMonoid.of a * z).toList.tail = z := by simp
        rw [hz] at huv
        refine ⟨FreeMonoid.of a * u, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
        · exact A.prefix_closed hw.1 ((isWordPrefix_mul_left_iff (FreeMonoid.of a) u z).mpr huv)
        · exact isWordPrefix_iff_exists_mul.mpr ⟨u, rfl⟩ }

/-- Membership characterization for `A.subTree a`. -/
@[simp]
theorem mem_subTree_iff (A : FiniteTree Γ) (a : Γ) (w : FreeMonoid Γ) :
    w ∈ (A.subTree a).carrier ↔ FreeMonoid.of a * w ∈ A.carrier := by
  classical
  simp only [subTree, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨huA, hpref⟩, rfl⟩
    obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
    simpa using huA
  · intro h
    exact ⟨FreeMonoid.of a * w, ⟨h, isWordPrefix_iff_exists_mul.mpr ⟨w, rfl⟩⟩, by simp⟩

/-- For nonempty `A`, every subtree `A.subTree a` has strictly smaller cardinality than `A`. -/
theorem card_subTree_lt {A : FiniteTree Γ} (hA : A.carrier.Nonempty) (a : Γ) :
    (A.subTree a).carrier.card < A.carrier.card := by
  classical
  have h1 : (1 : FreeMonoid Γ) ∈ A.carrier := by
    obtain ⟨w, hw⟩ := hA
    exact A.prefix_closed hw (one_isWordPrefix w)
  have hsub : (A.subTree a).carrier.image (FreeMonoid.of a * ·) ⊂ A.carrier := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact (A.mem_subTree_iff a u).mp hu
    · intro heq
      have h1' : (1 : FreeMonoid Γ) ∈ (A.subTree a).carrier.image (FreeMonoid.of a * ·) :=
        heq ▸ h1
      rw [Finset.mem_image] at h1'
      rcases h1' with ⟨u, _, hu⟩
      have hlen := congrArg (fun z : FreeMonoid Γ ↦ z.toList.length) hu
      simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hlen
  calc (A.subTree a).carrier.card
      = ((A.subTree a).carrier.image (FreeMonoid.of a * ·)).card :=
        (Finset.card_image_of_injective _ fun _ _ h ↦ freeMonoid_mul_left_cancel h).symm
    _ < A.carrier.card := Finset.card_lt_card hsub

/-- Inserting `a * u` into a tree `A` inserts `u` into `A.subTree a`. -/
theorem subTree_insert_eq [Fintype Γ] {A : FiniteTree Γ}
    (a : Γ) {u : FreeMonoid Γ} (hx : FreeMonoid.of a * u ∈ A.boundary) :
    ((A.insert (FreeMonoid.of a * u) hx).subTree a) =
      (A.subTree a).insert u (by
        rw [mem_boundary_iff] at hx ⊢
        refine ⟨by simpa using hx.1, fun z hzu hzne ↦ ?_⟩
        rw [mem_subTree_iff]
        exact hx.2 (FreeMonoid.of a * z)
          ((isWordPrefix_mul_left_iff (FreeMonoid.of a) z u).mpr hzu)
          (fun h ↦ hzne (freeMonoid_mul_left_cancel h))) := by
  ext w
  simp only [mem_subTree_iff, mem_insert_iff]
  exact ⟨fun h ↦ h.imp freeMonoid_mul_left_cancel id, fun h ↦ h.imp (congrArg _) id⟩

/-- Inserting `a * u` into `A` leaves `A.subTree b` unchanged for `b ≠ a`. -/
theorem subTree_insert_ne [Fintype Γ] {A : FiniteTree Γ}
    {a b : Γ} (hab : b ≠ a) {u : FreeMonoid Γ} (hx : FreeMonoid.of a * u ∈ A.boundary) :
    (A.insert (FreeMonoid.of a * u) hx).subTree b = A.subTree b := by
  ext w
  simp only [mem_subTree_iff, mem_insert_iff]
  constructor
  · rintro (heq | h)
    · have hhd := congrArg (fun z : FreeMonoid Γ ↦ z.toList.head?) heq
      simp only [FreeMonoid.toList_of_mul, List.head?_cons, Option.some.injEq] at hhd
      exact absurd hhd hab
    · exact h
  · exact Or.inr

end FiniteTree

/-! ## Cylinder Sets and Extensionality on `ℕ^(Σ*)` -/

/-- The cylinder set `[α]_A = {β ∈ ℕ^(Σ*) | ∀ x ∈ A, β x = α x}` for a finite tree `A`. -/
def cylinderSet {Γ : Type*} (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ) :
    Set (FreeMonoid Γ → ℕ) :=
  { β | ∀ x ∈ A.carrier, β x = α x }

/-- Membership characterization for `cylinderSet`. -/
theorem mem_cylinderSet_iff {Γ : Type*} {A : FiniteTree Γ} {α β : FreeMonoid Γ → ℕ} :
    β ∈ cylinderSet A α ↔ ∀ x ∈ A.carrier, β x = α x := Iff.rfl

/-- Depth-`n` cylinder set `[α]_n = {β ∈ ℕ^(Σ*) | ∀ x, |x| < n → β x = α x}`. -/
def depthCylinder {Γ : Type*} (n : ℕ) (α : FreeMonoid Γ → ℕ) :
    Set (FreeMonoid Γ → ℕ) :=
  { β | ∀ x : FreeMonoid Γ, x.toList.length < n → β x = α x }

/-- Membership characterization for `depthCylinder`. -/
theorem mem_depthCylinder_iff {Γ : Type*} {n : ℕ} {α β : FreeMonoid Γ → ℕ} :
    β ∈ depthCylinder n α ↔ ∀ x : FreeMonoid Γ, x.toList.length < n → β x = α x := Iff.rfl

/-- `depthCylinder n α` coincides with `cylinderSet (FiniteTree.ltLen n) α`. -/
theorem depthCylinder_eq_cylinderSet {Γ : Type*} [Fintype Γ] (n : ℕ) (α : FreeMonoid Γ → ℕ) :
    depthCylinder n α = cylinderSet (FiniteTree.ltLen n) α := by
  ext β
  simp [depthCylinder, cylinderSet]

/-- Every cylinder set `cylinderSet A α` is measurable in `ℕ^(Σ*)`. -/
@[measurability]
theorem measurableSet_cylinderSet {Γ : Type*} (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ) :
    MeasurableSet (cylinderSet A α) := by
  have heq : cylinderSet A α = ⋂ x ∈ A.carrier, (fun β : FreeMonoid Γ → ℕ ↦ β x) ⁻¹' {α x} := by
    ext β
    simp [cylinderSet]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun x _ ↦
    (measurable_pi_apply x) (MeasurableSet.singleton (α x))

/-- Every depth-`n` cylinder set is measurable for finite alphabets `Γ`. -/
@[measurability]
theorem measurableSet_depthCylinder {Γ : Type*} [Finite Γ] (n : ℕ) (α : FreeMonoid Γ → ℕ) :
    MeasurableSet (depthCylinder n α) := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  rw [depthCylinder_eq_cylinderSet]
  exact measurableSet_cylinderSet _ _

/-- `cylinderSet empty α = Set.univ`. -/
@[simp]
theorem cylinderSet_empty {Γ : Type*} (α : FreeMonoid Γ → ℕ) :
    cylinderSet FiniteTree.empty α = Set.univ := by
  ext β
  simp [cylinderSet, FiniteTree.empty]

/-- `depthCylinder 0 α = Set.univ`. -/
@[simp]
theorem depthCylinder_zero {Γ : Type*} (α : FreeMonoid Γ → ℕ) :
    depthCylinder 0 α = Set.univ := by
  ext β
  simp [depthCylinder]

/-- The family of finite-tree cylinder sets (together with `∅`) forms a `π`-system. -/
theorem isPiSystem_cylinderSets (Γ : Type*) :
    IsPiSystem { s : Set (FreeMonoid Γ → ℕ) |
      s = ∅ ∨ ∃ (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ), s = cylinderSet A α } := by
  rintro s (rfl | ⟨A, α, rfl⟩) t (rfl | ⟨B, β, rfl⟩) hne
  · simp at hne
  · simp at hne
  · simp at hne
  · right
    obtain ⟨γ, hγA, hγB⟩ := hne
    refine ⟨A.union B, γ, ?_⟩
    ext δ
    simp only [Set.mem_inter_iff, cylinderSet, Set.mem_ofPred_eq, FiniteTree.mem_union_iff]
    constructor
    · rintro ⟨hA, hB⟩ x (hxA | hxB)
      · exact (hA x hxA).trans (hγA x hxA).symm
      · exact (hB x hxB).trans (hγB x hxB).symm
    · intro h
      exact ⟨fun x hxA ↦ (h x (Or.inl hxA)).trans (hγA x hxA),
        fun x hxB ↦ (h x (Or.inr hxB)).trans (hγB x hxB)⟩

/-- Finite tree consisting of all prefixes of a single word `w`. -/
noncomputable def prefixTree {Γ : Type*} (w : FreeMonoid Γ) : FiniteTree Γ := by
  classical
  refine ⟨(Finset.range (w.toList.length + 1)).image
    (fun k ↦ FreeMonoid.ofList (w.toList.take k)), ?_⟩
  intro x y hy hxy
  simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
  rcases hy with ⟨k, hk, rfl⟩
  have hpref_w : IsWordPrefix x w := isWordPrefix_trans hxy ⟨w.toList.drop k, by simp⟩
  refine ⟨x.toList.length, Nat.lt_succ_of_le hpref_w.length_le, ?_⟩
  apply FreeMonoid.toListEquiv.injective
  rcases hpref_w with ⟨l, hl⟩
  change List.take x.toList.length w.toList = x.toList
  rw [← hl, List.take_left]

/-- Membership characterization for `prefixTree w`. -/
theorem mem_prefixTree_iff {Γ : Type*} {w x : FreeMonoid Γ} :
    x ∈ (prefixTree w).carrier ↔ IsWordPrefix x w := by
  classical
  simp only [prefixTree, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨w.toList.drop k, by simp⟩
  · intro h
    refine ⟨x.toList.length, Nat.lt_succ_of_le h.length_le, ?_⟩
    apply FreeMonoid.toListEquiv.injective
    rcases h with ⟨l, hl⟩
    change List.take x.toList.length w.toList = x.toList
    rw [← hl, List.take_left]

/-- A word `w` belongs to its own `prefixTree w`. -/
theorem mem_prefixTree_self {Γ : Type*} (w : FreeMonoid Γ) :
    w ∈ (prefixTree w).carrier :=
  mem_prefixTree_iff.mpr (isWordPrefix_refl w)

/-- The `π`-system of finite-tree cylinder sets generates the product `σ`-algebra on `ℕ^(Σ*)`. -/
theorem generateFrom_cylinderSets (Γ : Type*) :
    MeasurableSpace.generateFrom { s : Set (FreeMonoid Γ → ℕ) |
      s = ∅ ∨ ∃ (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ), s = cylinderSet A α } =
      (inferInstance : MeasurableSpace (FreeMonoid Γ → ℕ)) := by
  classical
  apply le_antisymm
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro s (rfl | ⟨A, α, rfl⟩)
    · exact @MeasurableSet.empty (FreeMonoid Γ → ℕ) _
    · exact measurableSet_cylinderSet A α
  · change MeasurableSpace.pi ≤ _
    refine iSup_le fun w ↦ ?_
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    have hpre : (fun β : FreeMonoid Γ → ℕ ↦ β w) ⁻¹' t =
        ⋃ k : { n : ℕ // n ∈ t }, (fun β : FreeMonoid Γ → ℕ ↦ β w) ⁻¹' {(k : ℕ)} := by
      ext β
      simp
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ ?_
    let A := prefixTree w
    have hwA : w ∈ A.carrier := mem_prefixTree_self w
    let F := { f : A.carrier → ℕ // f ⟨w, hwA⟩ = (k : ℕ) }
    have : Countable F := Subtype.countable
    have hunion : (fun β : FreeMonoid Γ → ℕ ↦ β w) ⁻¹' {(k : ℕ)} =
        ⋃ f : F, cylinderSet A (fun x ↦ if hx : x ∈ A.carrier then f.1 ⟨x, hx⟩ else 0) := by
      ext β
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, cylinderSet,
        Set.mem_ofPred_eq]
      constructor
      · intro hβ
        refine ⟨⟨fun x ↦ β x.1, hβ⟩, fun x hx ↦ ?_⟩
        simp [hx]
      · rintro ⟨f, hf⟩
        have h := hf w hwA
        simpa [hwA, f.2] using h
    rw [hunion]
    refine MeasurableSet.iUnion fun f ↦ MeasurableSpace.measurableSet_generateFrom ?_
    exact Or.inr ⟨A, _, rfl⟩

/-- Two signed measures on `ℕ^(Σ*)` agreeing on all finite-tree cylinder sets are equal. -/
theorem signedMeasure_ext_cylinderSet {Γ : Type*}
    {μ ν : SignedMeasure (FreeMonoid Γ → ℕ)}
    (h : ∀ (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ),
      μ (cylinderSet A α) = ν (cylinderSet A α)) : μ = ν := by
  refine VectorMeasure.ext_of_generateFrom
    { s : Set (FreeMonoid Γ → ℕ) |
      s = ∅ ∨ ∃ (A : FiniteTree Γ) (α : FreeMonoid Γ → ℕ), s = cylinderSet A α }
    ?_ (generateFrom_cylinderSets Γ).symm (isPiSystem_cylinderSets Γ) ?_
  · rintro s (rfl | ⟨A, α, rfl⟩)
    · simp
    · exact h A α
  · have h0 := h FiniteTree.empty 0
    simpa using h0

/-- A cylinder set `cylinderSet A α` is a countable disjoint union of finer cylinder sets
`cylinderSet B β` whenever `A.carrier ⊆ B.carrier`. -/
theorem signedMeasure_cylinderSet_eq_of_subset {Γ : Type*}
    {μ ν : SignedMeasure (FreeMonoid Γ → ℕ)} {A B : FiniteTree Γ}
    (hAB : A.carrier ⊆ B.carrier)
    (hB : ∀ β : FreeMonoid Γ → ℕ, μ (cylinderSet B β) = ν (cylinderSet B β))
    (α : FreeMonoid Γ → ℕ) :
    μ (cylinderSet A α) = ν (cylinderSet A α) := by
  classical
  let D := B.carrier \ A.carrier
  let extFun (g : D → ℕ) (w : FreeMonoid Γ) : ℕ :=
    if hw : w ∈ D then g ⟨w, hw⟩ else α w
  have : Countable (D → ℕ) := inferInstance
  have hunion : cylinderSet A α = ⋃ g : D → ℕ, cylinderSet B (extFun g) := by
    ext γ
    simp only [cylinderSet, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hγ
      refine ⟨fun d ↦ γ d.1, fun x hxB ↦ ?_⟩
      by_cases hxA : x ∈ A.carrier
      · have hxD : x ∉ D := fun h ↦ (Finset.mem_sdiff.mp h).2 hxA
        simp [extFun, hxD, hγ x hxA]
      · have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        simp [extFun, hxD]
    · rintro ⟨g, hg⟩ x hxA
      have hxB : x ∈ B.carrier := hAB hxA
      have hxD : x ∉ D := fun h ↦ (Finset.mem_sdiff.mp h).2 hxA
      simpa [extFun, hxD] using hg x hxB
  have hdisj : Pairwise (Function.onFun Disjoint fun g : D → ℕ ↦ cylinderSet B (extFun g)) := by
    intro g₁ g₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro γ h₁ h₂
    apply hne
    funext d
    have hdB : d.1 ∈ B.carrier := (Finset.mem_sdiff.mp d.2).1
    have h1 := h₁ d.1 hdB
    have h2 := h₂ d.1 hdB
    simp only [extFun, d.2, dite_true] at h1 h2
    exact h1.symm.trans h2
  rw [hunion,
    μ.of_disjoint_iUnion (fun g ↦ measurableSet_cylinderSet B (extFun g)) hdisj,
    ν.of_disjoint_iUnion (fun g ↦ measurableSet_cylinderSet B (extFun g)) hdisj]
  congr 1
  funext g
  exact hB (extFun g)

/-- Two signed measures on `ℕ^(Σ*)` agreeing on all depth-`n` cylinder sets for all `n` are
equal. -/
theorem signedMeasure_ext_depthCylinder {Γ : Type*} [Finite Γ]
    {μ ν : SignedMeasure (FreeMonoid Γ → ℕ)}
    (h : ∀ (n : ℕ) (α : FreeMonoid Γ → ℕ),
      μ (depthCylinder n α) = ν (depthCylinder n α)) : μ = ν := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  apply signedMeasure_ext_cylinderSet
  intro A α
  let n := A.carrier.sup (fun w ↦ w.toList.length) + 1
  have hsub : A.carrier ⊆ (FiniteTree.ltLen n).carrier := by
    intro w hw
    rw [FiniteTree.mem_ltLen_iff]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun u : FreeMonoid Γ ↦ u.toList.length) hw)
  exact signedMeasure_cylinderSet_eq_of_subset hsub (fun β ↦ by
    rw [← depthCylinder_eq_cylinderSet]
    exact h n β) α

end Papers.arxiv_2507_10980
