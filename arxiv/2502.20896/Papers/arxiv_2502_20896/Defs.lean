module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith

/-!
# Layered Graph Drawing with Few Gaps and Few Crossings — Core Definitions

Core mathematical definitions and basic API for `arXiv:2502.20896`,
*Layered Graph Drawing with Few Gaps and Few Crossings* by Alexander Dobler and Jakob Roithinger
(Section 2, `main.tex:181-193`).

## Main definitions

- `PermList V`: linear orderings (permutations as duplicate-free complete lists) of a finite
  vertex set `V`, together with precedence `PermList.Before`, swaps `PermList.swap`, induced
  permutations `PermList.induced`, and constructors from strict total orders.
- `TwoLayerGraph V₁ V₂`: bipartite (multi)graphs between layers `V₁` and `V₂`, with `IsSimple`
  and bridges `ofSimpleGraph`/`toSimpleGraph` to `Mathlib.Combinatorics.SimpleGraph`.
- `vertexPairCrossings`, `setCrossings`, `crossings`: combinatorial crossing counts `cr(G, S, S')`
  and `cr(G, π₁, π₂)`.
-/

public section

namespace Papers.arxiv_2502_20896

/-! ### Permutations as Lists -/

/-- A permutation of a finite set `V`, represented as a duplicate-free list containing every
element of `V` (Section 2, `main.tex:182-183`). -/
@[ext]
structure PermList (V : Type*) [Fintype V] where
  /-- The underlying ordered list of vertices. -/
  toList : List V
  /-- Each vertex appears at most once. -/
  nodup : toList.Nodup
  /-- Every vertex of `V` appears in the list. -/
  complete : ∀ v : V, v ∈ toList

namespace PermList

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The length of a permutation list equals the cardinality of `V`. -/
@[simp]
theorem length_toList (π : PermList V) : π.toList.length = Fintype.card V := by
  classical
  have hfin : π.toList.toFinset = Finset.univ := by
    ext v
    simp [π.complete v]
  rw [← List.toFinset_card_of_nodup π.nodup, hfin, Finset.card_univ]

/-- The 0-based position of `v` in `π`. -/
def pos [DecidableEq V] (π : PermList V) (v : V) : ℕ :=
  π.toList.idxOf v

/-- Position equals `List.idxOf` in `π.toList`. -/
theorem pos_eq_idxOf [DecidableEq V] (π : PermList V) (v : V) :
    π.pos v = π.toList.idxOf v := by
  rfl

/-- Every vertex's position is strictly less than the length of `π`. -/
theorem pos_lt_length [DecidableEq V] (π : PermList V) (v : V) :
    π.pos v < π.toList.length :=
  List.idxOf_lt_length_of_mem (π.complete v)

/-- Every vertex's position is strictly less than `Fintype.card V`. -/
theorem pos_lt_card [DecidableEq V] (π : PermList V) (v : V) :
    π.pos v < Fintype.card V := by
  simpa [π.length_toList] using π.pos_lt_length v

/-- Looking up `π.toList` at `π.pos v` recovers `v`. -/
@[simp]
theorem getElem_pos [DecidableEq V] (π : PermList V) (v : V) :
    π.toList[π.pos v]'(π.pos_lt_length v) = v := by
  simp [pos]

/-- The position of the `i`-th element of `π.toList` is `i`. -/
@[simp]
theorem pos_getElem [DecidableEq V] (π : PermList V) {i : ℕ} (hi : i < π.toList.length) :
    π.pos (π.toList[i]'hi) = i :=
  List.Nodup.idxOf_getElem π.nodup i hi

/-- The position map `π.pos` is injective. -/
theorem pos_injective [DecidableEq V] (π : PermList V) : Function.Injective π.pos := by
  intro u v h
  have hu := π.getElem_pos u
  have hv := π.getElem_pos v
  rw [← hu, ← hv]
  congr 1

/-- The equivalence `V ≃ Fin (Fintype.card V)` induced by vertex positions in `π`. -/
def toEquivFin [DecidableEq V] (π : PermList V) : V ≃ Fin (Fintype.card V) where
  toFun v := ⟨π.pos v, π.pos_lt_card v⟩
  invFun i := π.toList[i.1]'(by simp [π.length_toList])
  left_inv v := by
    simp only [getElem_pos]
  right_inv i := by
    ext
    simp only [pos_getElem]

/-- Construct a `PermList V` from an equivalence `e : V ≃ Fin (Fintype.card V)`. -/
def ofEquivFin (e : V ≃ Fin (Fintype.card V)) : PermList V where
  toList := (List.finRange (Fintype.card V)).map e.symm
  nodup := (List.nodup_finRange _).map e.symm.injective
  complete v := by
    refine List.mem_map.mpr ⟨e v, List.mem_finRange _, ?_⟩
    simp

/-- Position of `v` in `ofEquivFin e` equals `(e v).1`. -/
@[simp]
theorem ofEquivFin_pos [DecidableEq V] (e : V ≃ Fin (Fintype.card V)) (v : V) :
    (ofEquivFin e).pos v = (e v).1 := by
  have hi : (e v).1 < (ofEquivFin e).toList.length := by
    simp [ofEquivFin]
  have hget : (ofEquivFin e).toList[(e v).1]'hi = v := by
    simp [ofEquivFin]
  simpa [hget] using (ofEquivFin e).pos_getElem hi

/-- Equivalence between `PermList V` and bijections `V ≃ Fin (Fintype.card V)`. -/
def equivEquivFin [DecidableEq V] : PermList V ≃ (V ≃ Fin (Fintype.card V)) where
  toFun := toEquivFin
  invFun := ofEquivFin
  left_inv π := by
    apply PermList.ext
    apply List.ext_getElem
    · simp [ofEquivFin, π.length_toList]
    · intro i h₁ h₂
      simp [ofEquivFin, toEquivFin]
  right_inv e := by
    ext v
    simp [toEquivFin]

/-- The canonical identity permutation of `Fin n`. -/
def finRange (n : ℕ) : PermList (Fin n) where
  toList := List.finRange n
  nodup := List.nodup_finRange n
  complete i := List.mem_finRange i

/-- Underlying list of `PermList.finRange n`. -/
@[simp]
theorem finRange_toList (n : ℕ) : (finRange n).toList = List.finRange n := by
  rfl

/-- Position of `i` in `PermList.finRange n` equals `i.1`. -/
@[simp]
theorem finRange_pos (n : ℕ) (i : Fin n) : (finRange n).pos i = i.1 := by
  have hi : i.1 < (finRange n).toList.length := by simp [finRange]
  have hget : (finRange n).toList[i.1]'hi = i := by simp [finRange]
  simpa [hget] using (finRange n).pos_getElem hi

noncomputable instance instFintype [DecidableEq V] : Fintype (PermList V) := by
  have : Finite (PermList V) :=
    Finite.of_injective (fun π (v : V) ↦ (⟨π.pos v, π.pos_lt_card v⟩ : Fin (Fintype.card V)))
      (fun π₁ π₂ h ↦ by
        apply equivEquivFin.injective
        ext v
        simpa [equivEquivFin, toEquivFin] using congrArg Fin.val (congrFun h v))
  exact Fintype.ofFinite (PermList V)

instance instNonempty : Nonempty (PermList V) := by
  classical
  exact ⟨ofEquivFin (Fintype.equivFin V)⟩

/-- `π.Before u v` means `u` precedes `v` in `π` (`u ≺_π v`, Section 2, `main.tex:182`). -/
def Before [DecidableEq V] (π : PermList V) (u v : V) : Prop :=
  π.pos u < π.pos v

instance instDecidableBefore [DecidableEq V] (π : PermList V) (u v : V) :
    Decidable (π.Before u v) :=
  inferInstanceAs (Decidable (π.pos u < π.pos v))

/-- Precedence characterization in terms of positions. -/
theorem before_iff_pos_lt [DecidableEq V] (π : PermList V) (u v : V) :
    π.Before u v ↔ π.pos u < π.pos v :=
  Iff.rfl

/-- Precedence in `PermList.finRange n` is ordinary `<` on `Fin n`. -/
@[simp]
theorem finRange_before_iff (n : ℕ) (i j : Fin n) :
    (finRange n).Before i j ↔ i.1 < j.1 := by
  simp [before_iff_pos_lt]

/-- Precedence is irreflexive. -/
theorem before_irrefl [DecidableEq V] (π : PermList V) (u : V) : ¬π.Before u u :=
  Nat.lt_irrefl _

/-- Preceding implies distinctness. -/
theorem before_ne [DecidableEq V] {π : PermList V} {u v : V} (h : π.Before u v) : u ≠ v := by
  intro heq
  subst heq
  exact π.before_irrefl u h

/-- Precedence is asymmetric. -/
theorem before_asymm [DecidableEq V] {π : PermList V} {u v : V} (h : π.Before u v) :
    ¬π.Before v u :=
  Nat.not_lt_of_gt h

/-- Precedence is transitive. -/
theorem before_trans [DecidableEq V] {π : PermList V} {u v w : V}
    (huv : π.Before u v) (hvw : π.Before v w) : π.Before u w :=
  Nat.lt_trans huv hvw

/-- Distinct vertices are comparable under `Before`. -/
theorem before_trichotomous [DecidableEq V] (π : PermList V) {u v : V} (hne : u ≠ v) :
    π.Before u v ∨ π.Before v u := by
  have hne' : π.pos u ≠ π.pos v := fun h ↦ hne (π.pos_injective h)
  exact lt_or_gt_of_ne hne'

/-- Negation of `Before` on distinct vertices flips the arguments. -/
theorem not_before_iff [DecidableEq V] (π : PermList V) {u v : V} (hne : u ≠ v) :
    ¬π.Before u v ↔ π.Before v u := by
  constructor
  · intro h
    exact (π.before_trichotomous hne).resolve_left h
  · exact π.before_asymm

/-- Two permutations with the same precedence relation are equal. -/
theorem ext_before [DecidableEq V] {π₁ π₂ : PermList V}
    (h : ∀ u v, π₁.Before u v ↔ π₂.Before u v) : π₁ = π₂ := by
  have hpos : ∀ v, π₁.pos v = π₂.pos v := by
    intro v
    have hcard : ∀ (π : PermList V),
        π.pos v = (Finset.univ.filter (fun u ↦ π.Before u v)).card := by
      intro π
      have hbij : Finset.univ.filter (fun u ↦ π.Before u v) =
          (Finset.range (π.pos v)).image
            (fun i ↦ if hi : i < π.toList.length then π.toList[i]'hi else v) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        constructor
        · intro huv
          refine ⟨π.pos u, huv, ?_⟩
          have hlt := π.pos_lt_length u
          simp only [hlt, ↓reduceDIte, getElem_pos]
        · rintro ⟨i, hi, rfl⟩
          have hil : i < π.toList.length := lt_trans hi (π.pos_lt_length v)
          simp only [hil, ↓reduceDIte, before_iff_pos_lt, pos_getElem]
          exact hi
      rw [hbij, Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        have hil : i < π.toList.length := lt_trans hi (π.pos_lt_length v)
        have hjl : j < π.toList.length := lt_trans hj (π.pos_lt_length v)
        simp only [hil, hjl, ↓reduceDIte] at hij
        have := congrArg π.pos hij
        simpa [π.pos_getElem hil, π.pos_getElem hjl] using this
    rw [hcard π₁, hcard π₂]
    congr 1
    ext u
    simp [h u v]
  apply equivEquivFin.injective
  ext v
  exact hpos v

/-- Construct a `PermList V` whose precedence matches a strict total order `r`. -/
noncomputable def ofStrictTotalOrder [DecidableEq V] (r : V → V → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (htrich : ∀ x y, x ≠ y → r x y ∨ r y x) : PermList V := by
  let rank : V → ℕ := fun v ↦ (Finset.univ.filter (fun u ↦ r u v)).card
  have hrank_lt : ∀ x y, r x y → rank x < rank y := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact htrans u x y hu hxy
    · intro heq
      have hx : x ∈ Finset.univ.filter (fun u ↦ r u y) := by simp [hxy]
      rw [← heq] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hirr x hx
  have hrank_inj : Function.Injective rank := by
    intro x y hxy
    by_contra hne
    rcases htrich x y hne with h | h
    · exact Nat.ne_of_lt (hrank_lt x y h) hxy
    · exact Nat.ne_of_gt (hrank_lt y x h) hxy
  have hrank_bound : ∀ v, rank v < Fintype.card V := by
    intro v
    have hss : Finset.univ.filter (fun u ↦ r u v) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hv : v ∈ Finset.univ.filter (fun u ↦ r u v) := by rw [heq]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hirr v hv
    simpa [rank, Finset.card_univ] using Finset.card_lt_card hss
  let f : V → Fin (Fintype.card V) := fun v ↦ ⟨rank v, hrank_bound v⟩
  have hf_inj : Function.Injective f := fun x y h ↦ hrank_inj (congrArg Fin.val h)
  exact ofEquivFin (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩))

/-- The permutation constructed by `ofStrictTotalOrder` realizes the strict total order `r`. -/
theorem ofStrictTotalOrder_before_iff [DecidableEq V] (r : V → V → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (htrich : ∀ x y, x ≠ y → r x y ∨ r y x) (u v : V) :
    (ofStrictTotalOrder r hirr htrans htrich).Before u v ↔ r u v := by
  dsimp only [ofStrictTotalOrder, Before]
  rw [ofEquivFin_pos, ofEquivFin_pos]
  simp only [Equiv.ofBijective_apply]
  constructor
  · intro hlt
    by_contra hnot
    by_cases heq : u = v
    · subst heq; exact Nat.lt_irrefl _ hlt
    · have hvu : r v u := (htrich u v heq).resolve_left hnot
      have hss : Finset.univ.filter (fun w ↦ r w v) ⊂ Finset.univ.filter (fun w ↦ r w u) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw ↦ ?_, fun heq' ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact htrans w v u hw hvu
        · have hv : v ∈ Finset.univ.filter (fun w ↦ r w u) := by simp [hvu]
          rw [← heq'] at hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hirr v hv
      exact Nat.not_lt_of_gt (Finset.card_lt_card hss) hlt
  · intro huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ ?_, fun heq' ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact htrans w u v hw huv
    · have hu : u ∈ Finset.univ.filter (fun w ↦ r w v) := by simp [huv]
      rw [← heq'] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hirr u hu

/-- Swap the positions of two vertices `a` and `b` in `π`. -/
def swap [DecidableEq V] (π : PermList V) (a b : V) : PermList V where
  toList := π.toList.map (Equiv.swap a b)
  nodup := π.nodup.map (Equiv.swap a b).injective
  complete v := by
    refine List.mem_map.mpr ⟨Equiv.swap a b v, π.complete _, ?_⟩
    simp

/-- Position of `v` after swapping `a` and `b` in `π`. -/
@[simp]
theorem swap_pos [DecidableEq V] (π : PermList V) (a b v : V) :
    (π.swap a b).pos v = π.pos (Equiv.swap a b v) := by
  have hi : π.pos (Equiv.swap a b v) < (π.swap a b).toList.length := by
    simp only [swap, List.length_map]
    exact π.pos_lt_length _
  have hget : (π.swap a b).toList[π.pos (Equiv.swap a b v)]'hi = v := by
    simp [swap]
  simpa [hget] using (π.swap a b).pos_getElem hi

/-- Precedence after swapping `a` and `b` in `π`. -/
theorem swap_before_iff [DecidableEq V] (π : PermList V) (a b u v : V) :
    (π.swap a b).Before u v ↔ π.Before (Equiv.swap a b u) (Equiv.swap a b v) := by
  simp only [Before, swap_pos]

/-- Swapping two vertices with equal tag `f a = f b` preserves the mapped tag list. -/
theorem swap_map_eq_of_eq [DecidableEq V] {α : Type*} (π : PermList V) {f : V → α}
    {a b : V} (hab : f a = f b) :
    (π.swap a b).toList.map f = π.toList.map f := by
  simp only [swap, List.map_map]
  refine List.map_congr_left fun x _ ↦ ?_
  simp only [Function.comp_apply]
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hab]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Push a permutation forward along a bijection `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (π : PermList V) : PermList W where
  toList := π.toList.map e
  nodup := π.nodup.map e.injective
  complete w := List.mem_map.mpr ⟨e.symm w, π.complete _, by simp⟩

@[simp]
theorem mapEquiv_toList (e : V ≃ W) (π : PermList V) :
    (π.mapEquiv e).toList = π.toList.map e := by
  rfl

@[simp]
theorem mapEquiv_pos [DecidableEq V] [DecidableEq W] (e : V ≃ W) (π : PermList V) (v : V) :
    (π.mapEquiv e).pos (e v) = π.pos v := by
  have hi : π.pos v < (π.mapEquiv e).toList.length := by
    simp only [mapEquiv, List.length_map]
    exact π.pos_lt_length _
  have hget : (π.mapEquiv e).toList[π.pos v]'hi = e v := by
    simp [mapEquiv]
  simpa [hget] using (π.mapEquiv e).pos_getElem hi

theorem mapEquiv_before_iff [DecidableEq V] [DecidableEq W] (e : V ≃ W) (π : PermList V)
    (u v : V) : (π.mapEquiv e).Before (e u) (e v) ↔ π.Before u v := by
  simp only [Before, mapEquiv_pos]

/-- The induced permutation `π[p]` on the subtype `{v : V // p v}` (Section 2, `main.tex:182`). -/
def induced (π : PermList V) (p : V → Prop) [DecidablePred p] : PermList {v : V // p v} where
  toList := π.toList.filterMap (fun v ↦ if hv : p v then some ⟨v, hv⟩ else none)
  nodup := by
    apply List.Nodup.filterMap _ π.nodup
    intro a b c ha hb
    split_ifs at ha hb with hpa hpb
    · simp only [Option.mem_def, Option.some.injEq] at ha hb
      have heq : (⟨a, hpa⟩ : {v : V // p v}) = ⟨b, hpb⟩ := ha.trans hb.symm
      exact congrArg Subtype.val heq
    · simp at hb
    · simp at ha
    · simp at ha
  complete v := by
    rw [List.mem_filterMap]
    refine ⟨v.1, π.complete v.1, ?_⟩
    simp only [v.2, ↓reduceDIte]

omit [Fintype V] in
private theorem idxOf_filterMap_lt [DecidableEq V] (l : List V) (p : V → Prop) [DecidablePred p]
    {x y : {v : V // p v}} (hx : x.1 ∈ l) (hy : y.1 ∈ l) (hnodup : l.Nodup) :
    (l.filterMap (fun v ↦ if hv : p v then some ⟨v, hv⟩ else none)).idxOf x <
      (l.filterMap (fun v ↦ if hv : p v then some ⟨v, hv⟩ else none)).idxOf y ↔
      l.idxOf x.1 < l.idxOf y.1 := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨_, htl_nodup⟩
    by_cases hxa : a = x.1
    · subst hxa
      by_cases hxy : x.1 = y.1
      · have hsub : x = y := Subtype.ext hxy
        subst hsub
        simp
      · have hpa : p x.1 := x.2
        have hne_sub : (⟨x.1, hpa⟩ : {v : V // p v}) ≠ y :=
          fun h ↦ hxy (congrArg Subtype.val h)
        simp only [List.filterMap_cons, hpa, ↓reduceDIte, List.idxOf_cons_self,
          List.idxOf_cons_ne _ hne_sub, List.idxOf_cons_ne _ hxy, Nat.zero_lt_succ]
    · by_cases hya : a = y.1
      · subst hya
        have hpa : p y.1 := y.2
        have hne_sub : (⟨y.1, hpa⟩ : {v : V // p v}) ≠ x :=
          fun h ↦ hxa (congrArg Subtype.val h)
        simp only [List.filterMap_cons, hpa, ↓reduceDIte, List.idxOf_cons_self,
          List.idxOf_cons_ne _ hne_sub, List.idxOf_cons_ne _ hxa, Nat.not_lt_zero]
      · have hx_tl : x.1 ∈ tl := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
        have hy_tl : y.1 ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hya)
        simp only [List.filterMap_cons, List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hya]
        split_ifs with hpa
        · have hne_x : (⟨a, hpa⟩ : {v : V // p v}) ≠ x :=
            fun h ↦ hxa (congrArg Subtype.val h)
          have hne_y : (⟨a, hpa⟩ : {v : V // p v}) ≠ y :=
            fun h ↦ hya (congrArg Subtype.val h)
          simp only [List.idxOf_cons_ne _ hne_x, List.idxOf_cons_ne _ hne_y,
            Nat.succ_lt_succ_iff]
          exact ih hx_tl hy_tl htl_nodup
        · rw [Nat.succ_lt_succ_iff]
          exact ih hx_tl hy_tl htl_nodup

/-- The induced permutation preserves relative order (`main.tex:182`). -/
theorem induced_before_iff [DecidableEq V] (π : PermList V) (p : V → Prop) [DecidablePred p]
    (x y : {v : V // p v}) :
    (π.induced p).Before x y ↔ π.Before x.1 y.1 := by
  unfold Before pos induced
  have hbeq : (instBEqOfDecidableEq : BEq {v : V // p v}) = Subtype.instBEq := by
    have hf : ∀ a b : {v : V // p v},
        (@BEq.beq _ instBEqOfDecidableEq a b) = (@BEq.beq _ Subtype.instBEq a b) := by
      intro a b
      rw [Bool.eq_iff_iff]
      simp [beq_iff_eq, Subtype.ext_iff]
    cases h1 : (instBEqOfDecidableEq : BEq {v : V // p v})
    cases h2 : (Subtype.instBEq : BEq {v : V // p v})
    congr 1
    funext a b
    have h := hf a b
    rw [h1, h2] at h
    exact h
  rw [hbeq]
  exact idxOf_filterMap_lt π.toList p (π.complete x.1) (π.complete y.1) π.nodup

/-- Mapping `Subtype.val` over `(π.induced p).toList` equals
`π.toList.filter (fun v ↦ decide (p v))`. -/
theorem induced_toList_map_val (π : PermList V) (p : V → Prop) [DecidablePred p] :
    (π.induced p).toList.map Subtype.val = π.toList.filter (fun v ↦ decide (p v)) := by
  dsimp only [induced]
  induction π.toList with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases hpa : p a <;> simp [hpa, ih]

end PermList

/-! ### Two-Layer Bipartite Graphs -/

/-- A two-layer bipartite (multi)graph `G = (V₁ ⊔ V₂, E)` between bottom layer `V₁` and top layer
`V₂`, represented by edge multiplicities `edgeMult u v : ℕ`. Simple bipartite graphs correspond
to `IsSimple` (`∀ u v, edgeMult u v ≤ 1`). -/
@[ext]
structure TwoLayerGraph (V₁ V₂ : Type*) where
  /-- Multiplicity of edges between bottom-layer vertex `u` and top-layer vertex `v`. -/
  edgeMult : V₁ → V₂ → ℕ

namespace TwoLayerGraph

variable {V₁ V₂ V₂' W₁ W₂ : Type*}

/-- A two-layer graph is simple if every pair `(u, v) ∈ V₁ × V₂` has at most one edge
(Section 2, `main.tex:186`). -/
def IsSimple (G : TwoLayerGraph V₁ V₂) : Prop :=
  ∀ u v, G.edgeMult u v ≤ 1

/-- Characterization of simplicity in terms of edge multiplicities. -/
theorem isSimple_iff (G : TwoLayerGraph V₁ V₂) :
    G.IsSimple ↔ ∀ u v, G.edgeMult u v ≤ 1 :=
  Iff.rfl

/-- Construct a simple `TwoLayerGraph` from a `SimpleGraph (V₁ ⊕ V₂)`. -/
def ofSimpleGraph (H : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel H.Adj] : TwoLayerGraph V₁ V₂ where
  edgeMult u v := if H.Adj (Sum.inl u) (Sum.inr v) then 1 else 0

/-- `ofSimpleGraph` always yields a simple two-layer graph. -/
theorem isSimple_ofSimpleGraph (H : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel H.Adj] :
    (ofSimpleGraph H).IsSimple := by
  intro u v
  dsimp only [ofSimpleGraph]
  split_ifs <;> omega

/-- The underlying `SimpleGraph (V₁ ⊕ V₂)` whose edges are pairs with positive multiplicity. -/
def toSimpleGraph (G : TwoLayerGraph V₁ V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inr v => 0 < G.edgeMult u v
    | Sum.inr v, Sum.inl u => 0 < G.edgeMult u v
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

/-- `G.toSimpleGraph` is bipartite with parts `V₁` and `V₂`. -/
theorem toSimpleGraph_isBipartiteWith (G : TwoLayerGraph V₁ V₂) :
    G.toSimpleGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
  mem_of_adj := by
    rintro (u | v) (u' | v') h
    · exact False.elim h
    · exact Or.inl ⟨⟨u, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
    · exact False.elim h

/-- For a simple `TwoLayerGraph`, `ofSimpleGraph G.toSimpleGraph = G`. -/
theorem ofSimpleGraph_toSimpleGraph {G : TwoLayerGraph V₁ V₂} (hG : G.IsSimple)
    [DecidableRel G.toSimpleGraph.Adj] :
    ofSimpleGraph G.toSimpleGraph = G := by
  ext u v
  dsimp only [ofSimpleGraph]
  have hle := hG u v
  split_ifs with h
  · change 0 < G.edgeMult u v at h
    omega
  · change ¬(0 < G.edgeMult u v) at h
    omega

/-- Total number of edges `m = |E|` counted with multiplicity (`main.tex:186`). -/
def numEdges [Fintype V₁] [Fintype V₂] (G : TwoLayerGraph V₁ V₂) : ℕ :=
  ∑ u : V₁, ∑ v : V₂, G.edgeMult u v

/-- Sum formula for `numEdges`. -/
theorem numEdges_eq_sum [Fintype V₁] [Fintype V₂] (G : TwoLayerGraph V₁ V₂) :
    G.numEdges = ∑ u : V₁, ∑ v : V₂, G.edgeMult u v := by
  rfl

/-- Degree of a bottom-layer vertex `u ∈ V₁`. -/
def degreeV₁ [Fintype V₂] (G : TwoLayerGraph V₁ V₂) (u : V₁) : ℕ :=
  ∑ v : V₂, G.edgeMult u v

/-- Sum formula for `degreeV₁`. -/
theorem degreeV₁_eq_sum [Fintype V₂] (G : TwoLayerGraph V₁ V₂) (u : V₁) :
    G.degreeV₁ u = ∑ v : V₂, G.edgeMult u v := by
  rfl

/-- Degree of a top-layer vertex `v ∈ V₂`. -/
def degreeV₂ [Fintype V₁] (G : TwoLayerGraph V₁ V₂) (v : V₂) : ℕ :=
  ∑ u : V₁, G.edgeMult u v

/-- Sum formula for `degreeV₂`. -/
theorem degreeV₂_eq_sum [Fintype V₁] (G : TwoLayerGraph V₁ V₂) (v : V₂) :
    G.degreeV₂ v = ∑ u : V₁, G.edgeMult u v := by
  rfl

/-- Sum of degrees in `V₂` equals `numEdges`. -/
theorem sum_degreeV₂ [Fintype V₁] [Fintype V₂] (G : TwoLayerGraph V₁ V₂) :
    ∑ v : V₂, G.degreeV₂ v = G.numEdges := by
  unfold degreeV₂ numEdges
  rw [Finset.sum_comm]

/-- Sum of degrees in `V₁` equals `numEdges`. -/
theorem sum_degreeV₁ [Fintype V₁] [Fintype V₂] (G : TwoLayerGraph V₁ V₂) :
    ∑ u : V₁, G.degreeV₁ u = G.numEdges := by
  rfl

/-- Pull back a two-layer graph along a map `f : V₂' → V₂` (e.g., induced subgraph on `V₂^r`). -/
def restrictV₂ (G : TwoLayerGraph V₁ V₂) (f : V₂' → V₂) : TwoLayerGraph V₁ V₂' where
  edgeMult u v' := G.edgeMult u (f v')

/-- Edge multiplicity of a pullback graph `restrictV₂`. -/
@[simp]
theorem restrictV₂_edgeMult (G : TwoLayerGraph V₁ V₂) (f : V₂' → V₂) (u : V₁) (v' : V₂') :
    (G.restrictV₂ f).edgeMult u v' = G.edgeMult u (f v') := by
  rfl

/-- `restrictV₂` preserves simplicity. -/
theorem isSimple_restrictV₂ {G : TwoLayerGraph V₁ V₂} (hG : G.IsSimple) (f : V₂' → V₂) :
    (G.restrictV₂ f).IsSimple :=
  fun u v' ↦ hG u (f v')

/-- Relabel both layers along equivalences. -/
def mapEquiv (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) (G : TwoLayerGraph V₁ V₂) : TwoLayerGraph W₁ W₂ where
  edgeMult u v := G.edgeMult (e₁.symm u) (e₂.symm v)

/-- Extend `G : TwoLayerGraph (Fin n₁) (Fin n₂)` by appending `n'` new vertices on the right of
layer 2 with edge multiplicities `E'` (Definition 1, `main.tex:247`). -/
def extendRight {n₁ n₂ n' : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (E' : Fin n₁ → Fin n' → ℕ) : TwoLayerGraph (Fin n₁) (Fin (n₂ + n')) where
  edgeMult u v :=
    if h : v.1 < n₂ then G.edgeMult u ⟨v.1, h⟩
    else E' u ⟨v.1 - n₂, by omega⟩

/-- Edge multiplicity formula for `extendRight`. -/
theorem extendRight_edgeMult {n₁ n₂ n' : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (E' : Fin n₁ → Fin n' → ℕ) (u : Fin n₁) (v : Fin (n₂ + n')) :
    (G.extendRight E').edgeMult u v =
      if h : v.1 < n₂ then G.edgeMult u ⟨v.1, h⟩ else E' u ⟨v.1 - n₂, by omega⟩ := by
  rfl

/-- `extendRight` preserves simplicity when all appended edge multiplicities are at most `1`. -/
theorem isSimple_extendRight {n₁ n₂ n' : ℕ} {G : TwoLayerGraph (Fin n₁) (Fin n₂)}
    {E' : Fin n₁ → Fin n' → ℕ} (hG : G.IsSimple) (hE : ∀ u w, E' u w ≤ 1) :
    (G.extendRight E').IsSimple := by
  intro u v
  rw [extendRight_edgeMult]
  split_ifs with hv
  · exact hG u ⟨v.1, hv⟩
  · exact hE u ⟨v.1 - n₂, by omega⟩

/-- Edge multiplicity of `extendRight` on an original vertex `Fin.castAdd n' v`. -/
@[simp]
theorem extendRight_castAdd {n₁ n₂ n' : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (E' : Fin n₁ → Fin n' → ℕ) (u : Fin n₁) (v : Fin n₂) :
    (G.extendRight E').edgeMult u (Fin.castAdd n' v) = G.edgeMult u v := by
  simp [extendRight, v.2]

/-- Edge multiplicity of `extendRight` on an appended vertex `Fin.natAdd n₂ w`. -/
@[simp]
theorem extendRight_natAdd {n₁ n₂ n' : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (E' : Fin n₁ → Fin n' → ℕ) (u : Fin n₁) (w : Fin n') :
    (G.extendRight E').edgeMult u (Fin.natAdd n₂ w) = E' u w := by
  simp [extendRight]

/-- Every dummy node has degree 1 (standing assumption, Section 2, `main.tex:193`). -/
def HasUnitDummyDegree [Fintype V₁] (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool) : Prop :=
  ∀ v : V₂, isDummy v = true → G.degreeV₂ v = 1

/-- Characterization of `HasUnitDummyDegree`. -/
theorem hasUnitDummyDegree_iff [Fintype V₁] (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool) :
    G.HasUnitDummyDegree isDummy ↔ ∀ v : V₂, isDummy v = true → G.degreeV₂ v = 1 :=
  Iff.rfl

/-- If `G.degreeV₂ v = 1`, there exists a unique neighbor `u ∈ V₁` with `edgeMult u v = 1`. -/
theorem existsUnique_neighbor_of_degreeV₂_eq_one [Fintype V₁] {G : TwoLayerGraph V₁ V₂} {v : V₂}
    (hv : G.degreeV₂ v = 1) :
    ∃! u : V₁, G.edgeMult u v = 1 ∧ ∀ u' : V₁, u' ≠ u → G.edgeMult u' v = 0 := by
  classical
  have hex : ∃ u : V₁, G.edgeMult u v ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : G.degreeV₂ v = 0 := by
      unfold degreeV₂
      exact Finset.sum_eq_zero (fun u _ ↦ hall u)
    omega
  rcases hex with ⟨u, hu⟩
  have hsum : G.edgeMult u v + ∑ u' ∈ Finset.univ.erase u, G.edgeMult u' v = 1 := by
    simpa [degreeV₂] using
      (Finset.add_sum_erase Finset.univ (fun x ↦ G.edgeMult x v) (Finset.mem_univ u)).trans hv
  have hu1 : G.edgeMult u v = 1 := by omega
  have hrest : ∑ u' ∈ Finset.univ.erase u, G.edgeMult u' v = 0 := by omega
  have hzero : ∀ u' : V₁, u' ≠ u → G.edgeMult u' v = 0 := by
    intro u' hne
    have hmem : u' ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u'⟩
    exact (Finset.sum_eq_zero_iff.mp hrest) u' hmem
  refine ⟨u, ⟨hu1, hzero⟩, ?_⟩
  rintro u' ⟨hu'1, _⟩
  by_contra hne
  have := hzero u' hne
  omega

/-- The unique bottom-layer neighbor of a degree-1 vertex `v ∈ V₂`. -/
noncomputable def uniqueNeighbor [Fintype V₁] (G : TwoLayerGraph V₁ V₂) {v : V₂}
    (hv : G.degreeV₂ v = 1) : V₁ :=
  (existsUnique_neighbor_of_degreeV₂_eq_one hv).choose

theorem edgeMult_uniqueNeighbor [Fintype V₁] (G : TwoLayerGraph V₁ V₂) {v : V₂}
    (hv : G.degreeV₂ v = 1) :
    G.edgeMult (G.uniqueNeighbor hv) v = 1 :=
  (existsUnique_neighbor_of_degreeV₂_eq_one hv).choose_spec.1.1

theorem edgeMult_eq_zero_of_ne_uniqueNeighbor [Fintype V₁] (G : TwoLayerGraph V₁ V₂) {v : V₂}
    (hv : G.degreeV₂ v = 1) {u : V₁} (hne : u ≠ G.uniqueNeighbor hv) :
    G.edgeMult u v = 0 :=
  (existsUnique_neighbor_of_degreeV₂_eq_one hv).choose_spec.1.2 u hne

theorem eq_uniqueNeighbor_of_pos [Fintype V₁] (G : TwoLayerGraph V₁ V₂) {v : V₂}
    (hv : G.degreeV₂ v = 1) {u : V₁} (hpos : 0 < G.edgeMult u v) :
    u = G.uniqueNeighbor hv := by
  by_contra hne
  have := G.edgeMult_eq_zero_of_ne_uniqueNeighbor hv hne
  omega

end TwoLayerGraph

/-! ### Edge Crossings -/

section PairCrossings

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]

/-- `cr(G, {u}, {v})`: number of crossings between edges incident to `u` and edges incident to `v`
when `u` precedes `v` in layer 2 (Section 2, `main.tex:190`). -/
def vertexPairCrossings (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (u v : V₂) : ℕ :=
  ∑ x : V₁, ∑ y : V₁, if π₁.Before y x then G.edgeMult x u * G.edgeMult y v else 0

/-- Sum formula for `vertexPairCrossings`. -/
theorem vertexPairCrossings_eq_sum (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (u v : V₂) :
    vertexPairCrossings G π₁ u v =
      ∑ x : V₁, ∑ y : V₁, if π₁.Before y x then G.edgeMult x u * G.edgeMult y v else 0 := by
  rfl

/-- `cr(G, S, S')`: number of crossings between edges incident to `S` and edges incident to `S'`
when all nodes of `S` precede all nodes of `S'` (Section 2, `main.tex:190`). -/
def setCrossings (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (S S' : Finset V₂) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S', vertexPairCrossings G π₁ u v

/-- Sum formula for `setCrossings`. -/
theorem setCrossings_eq_sum (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (S S' : Finset V₂) :
    setCrossings G π₁ S S' = ∑ u ∈ S, ∑ v ∈ S', vertexPairCrossings G π₁ u v := by
  rfl

/-- `vertexPairCrossings` pulls back along `restrictV₂`. -/
@[simp]
theorem vertexPairCrossings_restrictV₂ {V₂' : Type*} (G : TwoLayerGraph V₁ V₂) (f : V₂' → V₂)
    (π₁ : PermList V₁) (u v : V₂') :
    vertexPairCrossings (G.restrictV₂ f) π₁ u v = vertexPairCrossings G π₁ (f u) (f v) := by
  rfl

/-- `setCrossings` on singletons equals `vertexPairCrossings`. -/
@[simp]
theorem setCrossings_singleton (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (u v : V₂) :
    setCrossings G π₁ {u} {v} = vertexPairCrossings G π₁ u v := by
  simp [setCrossings]

/-- `setCrossings` is additive in the first set on disjoint unions. -/
theorem setCrossings_union_left [DecidableEq V₂] (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    {S₁ S₂ : Finset V₂} (hdisj : Disjoint S₁ S₂) (T : Finset V₂) :
    setCrossings G π₁ (S₁ ∪ S₂) T = setCrossings G π₁ S₁ T + setCrossings G π₁ S₂ T := by
  simp only [setCrossings, Finset.sum_union hdisj]

/-- `setCrossings` is additive in the second set on disjoint unions. -/
theorem setCrossings_union_right [DecidableEq V₂] (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    (S : Finset V₂) {T₁ T₂ : Finset V₂} (hdisj : Disjoint T₁ T₂) :
    setCrossings G π₁ S (T₁ ∪ T₂) = setCrossings G π₁ S T₁ + setCrossings G π₁ S T₂ := by
  simp only [setCrossings, Finset.sum_union hdisj, Finset.sum_add_distrib]

/-- For a degree-1 vertex `u` with unique neighbor `x`, `vertexPairCrossings G π₁ u v` counts
edges of `v` whose bottom endpoint precedes `x` in `π₁`. -/
theorem vertexPairCrossings_of_unitDegree_left (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    {u : V₂} (hu : G.degreeV₂ u = 1) (v : V₂) :
    vertexPairCrossings G π₁ u v =
      ∑ y : V₁, if π₁.Before y (G.uniqueNeighbor hu) then G.edgeMult y v else 0 := by
  unfold vertexPairCrossings
  rw [Finset.sum_eq_single (G.uniqueNeighbor hu)]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [G.edgeMult_uniqueNeighbor hu]
  · intro x _ hne
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [G.edgeMult_eq_zero_of_ne_uniqueNeighbor hu hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For a degree-1 vertex `v` with unique neighbor `y`, `vertexPairCrossings G π₁ u v` counts
edges of `u` whose bottom endpoint follows `y` in `π₁`. -/
theorem vertexPairCrossings_of_unitDegree_right (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    (u : V₂) {v : V₂} (hv : G.degreeV₂ v = 1) :
    vertexPairCrossings G π₁ u v =
      ∑ x : V₁, if π₁.Before (G.uniqueNeighbor hv) x then G.edgeMult x u else 0 := by
  unfold vertexPairCrossings
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (G.uniqueNeighbor hv)]
  · simp [G.edgeMult_uniqueNeighbor hv]
  · intro y _ hne
    simp [G.edgeMult_eq_zero_of_ne_uniqueNeighbor hv hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For two degree-1 vertices `u, v`, `vertexPairCrossings G π₁ u v` is 1 iff `N(v) ≺_{π₁} N(u)`. -/
theorem vertexPairCrossings_of_unitDegree_both (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    {u v : V₂} (hu : G.degreeV₂ u = 1) (hv : G.degreeV₂ v = 1) :
    vertexPairCrossings G π₁ u v =
      if π₁.Before (G.uniqueNeighbor hv) (G.uniqueNeighbor hu) then 1 else 0 := by
  rw [vertexPairCrossings_of_unitDegree_left G π₁ hu v,
    Finset.sum_eq_single (G.uniqueNeighbor hv)]
  · simp [G.edgeMult_uniqueNeighbor hv]
  · intro y _ hne
    simp [G.edgeMult_eq_zero_of_ne_uniqueNeighbor hv hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

end PairCrossings

section Crossings

variable {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]

/-- Combinatorial crossing predicate for two edges `e₁ = (u₁, u₂)` and `e₂ = (v₁, v₂)` with
respect to `π₁` and `π₂` (Section 2, `main.tex:187`). -/
def EdgesCross (π₁ : PermList V₁) (π₂ : PermList V₂) (e₁ e₂ : V₁ × V₂) : Prop :=
  (π₁.Before e₁.1 e₂.1 ∧ π₂.Before e₂.2 e₁.2) ∨ (π₁.Before e₂.1 e₁.1 ∧ π₂.Before e₁.2 e₂.2)

/-- Characterization of `EdgesCross`. -/
theorem edgesCross_iff (π₁ : PermList V₁) (π₂ : PermList V₂) (e₁ e₂ : V₁ × V₂) :
    EdgesCross π₁ π₂ e₁ e₂ ↔
      (π₁.Before e₁.1 e₂.1 ∧ π₂.Before e₂.2 e₁.2) ∨
      (π₁.Before e₂.1 e₁.1 ∧ π₂.Before e₁.2 e₂.2) :=
  Iff.rfl

instance instDecidableEdgesCross (π₁ : PermList V₁) (π₂ : PermList V₂) (e₁ e₂ : V₁ × V₂) :
    Decidable (EdgesCross π₁ π₂ e₁ e₂) :=
  inferInstanceAs (Decidable ((π₁.Before e₁.1 e₂.1 ∧ π₂.Before e₂.2 e₁.2) ∨
    (π₁.Before e₂.1 e₁.1 ∧ π₂.Before e₁.2 e₂.2)))

/-- `cr(G, π₁, π₂)`: total number of edge crossings in the two-layer drawing determined by
`π₁` and `π₂` (Section 2, `main.tex:188`). -/
def crossings (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (π₂ : PermList V₂) : ℕ :=
  ∑ u : V₂, ∑ v : V₂, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0

/-- Sum formula for `crossings`. -/
theorem crossings_eq_sum (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (π₂ : PermList V₂) :
    crossings G π₁ π₂ =
      ∑ u : V₂, ∑ v : V₂, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0 := by
  rfl

/-- For a simple graph, `2 * crossings G π₁ π₂` equals the number of ordered pairs of edges of
`G` satisfying `EdgesCross π₁ π₂`, verifying exact agreement with unordered crossing pairs
(`main.tex:187-188`). -/
theorem two_mul_crossings_eq_card_crossing_pairs {G : TwoLayerGraph V₁ V₂} (hG : G.IsSimple)
    (π₁ : PermList V₁) (π₂ : PermList V₂) :
    2 * crossings G π₁ π₂ =
      ((Finset.univ.filter (fun e : V₁ × V₂ ↦ G.edgeMult e.1 e.2 = 1) ×ˢ
        Finset.univ.filter (fun e : V₁ × V₂ ↦ G.edgeMult e.1 e.2 = 1)).filter
        (fun p ↦ EdgesCross π₁ π₂ p.1 p.2)).card := by
  have hcr : crossings G π₁ π₂ =
      ∑ p : (V₁ × V₂) × (V₁ × V₂),
        if (G.edgeMult p.1.1 p.1.2 = 1 ∧ G.edgeMult p.2.1 p.2.2 = 1) ∧
            (π₁.Before p.2.1 p.1.1 ∧ π₂.Before p.1.2 p.2.2)
        then 1 else 0 := by
    have hrhs :
        (∑ p : (V₁ × V₂) × (V₁ × V₂),
          if (G.edgeMult p.1.1 p.1.2 = 1 ∧ G.edgeMult p.2.1 p.2.2 = 1) ∧
              (π₁.Before p.2.1 p.1.1 ∧ π₂.Before p.1.2 p.2.2)
          then 1 else 0) =
        ∑ u : V₂, ∑ v : V₂, ∑ x : V₁, ∑ y : V₁,
          if (G.edgeMult x u = 1 ∧ G.edgeMult y v = 1) ∧ (π₁.Before y x ∧ π₂.Before u v)
          then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      calc
        (∑ x : V₁, ∑ y : V₁, ∑ v : V₂,
            if (G.edgeMult x u = 1 ∧ G.edgeMult y v = 1) ∧ (π₁.Before y x ∧ π₂.Before u v)
            then 1 else 0)
          = ∑ x : V₁, ∑ v : V₂, ∑ y : V₁,
              if (G.edgeMult x u = 1 ∧ G.edgeMult y v = 1) ∧ (π₁.Before y x ∧ π₂.Before u v)
              then 1 else 0 := Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ v : V₂, ∑ x : V₁, ∑ y : V₁,
              if (G.edgeMult x u = 1 ∧ G.edgeMult y v = 1) ∧ (π₁.Before y x ∧ π₂.Before u v)
              then 1 else 0 := Finset.sum_comm
    rw [hrhs]
    unfold crossings vertexPairCrossings
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : π₂.Before u v
    · simp only [huv, ↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hG x u) with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hG y v) with h2 | h2 <;>
        simp [h1, h2]
    · simp only [huv, ↓reduceIte, and_false, Finset.sum_const_zero]
  have hcr2 : crossings G π₁ π₂ =
      ∑ p : (V₁ × V₂) × (V₁ × V₂),
        if (G.edgeMult p.1.1 p.1.2 = 1 ∧ G.edgeMult p.2.1 p.2.2 = 1) ∧
            (π₁.Before p.1.1 p.2.1 ∧ π₂.Before p.2.2 p.1.2)
        then 1 else 0 := by
    rw [hcr]
    refine Fintype.sum_equiv (Equiv.prodComm (V₁ × V₂) (V₁ × V₂)) _ _ fun p ↦ ?_
    simp [and_comm]
  have hcard :
      ((Finset.univ.filter (fun e : V₁ × V₂ ↦ G.edgeMult e.1 e.2 = 1) ×ˢ
        Finset.univ.filter (fun e : V₁ × V₂ ↦ G.edgeMult e.1 e.2 = 1)).filter
        (fun p ↦ EdgesCross π₁ π₂ p.1 p.2)).card =
      ∑ p : (V₁ × V₂) × (V₁ × V₂),
        if (G.edgeMult p.1.1 p.1.2 = 1 ∧ G.edgeMult p.2.1 p.2.2 = 1) ∧ EdgesCross π₁ π₂ p.1 p.2
        then 1 else 0 := by
    have hset :
        (Finset.univ.filter (fun e : V₁ × V₂ ↦ G.edgeMult e.1 e.2 = 1) ×ˢ
          Finset.univ.filter (fun e : V₁ × V₂ ↦ G.edgeMult e.1 e.2 = 1)).filter
          (fun p ↦ EdgesCross π₁ π₂ p.1 p.2) =
        Finset.univ.filter (fun p : (V₁ × V₂) × (V₁ × V₂) ↦
          (G.edgeMult p.1.1 p.1.2 = 1 ∧ G.edgeMult p.2.1 p.2.2 = 1) ∧
            EdgesCross π₁ π₂ p.1 p.2) := by
      ext ⟨e₁, e₂⟩
      simp [Finset.mem_product, and_assoc]
    rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, two_mul]
  nth_rw 1 [hcr2]
  rw [hcr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold EdgesCross
  by_cases he : G.edgeMult p.1.1 p.1.2 = 1 ∧ G.edgeMult p.2.1 p.2.2 = 1
  · by_cases ha : π₁.Before p.1.1 p.2.1 ∧ π₂.Before p.2.2 p.1.2
    · have hnb : ¬(π₁.Before p.2.1 p.1.1 ∧ π₂.Before p.1.2 p.2.2) :=
        fun hb ↦ π₁.before_asymm ha.1 hb.1
      simp [he, ha, hnb]
    · by_cases hb : π₁.Before p.2.1 p.1.1 ∧ π₂.Before p.1.2 p.2.2
      · simp [he, ha, hb]
      · simp [he, ha, hb]
  · simp [he]

/-- `crossings` is invariant under relabeling both vertex layers along equivalences. -/
theorem crossings_mapEquiv (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) (G : TwoLayerGraph V₁ V₂)
    (π₁ : PermList V₁) (π₂ : PermList V₂) :
    crossings (G.mapEquiv e₁ e₂) (π₁.mapEquiv e₁) (π₂.mapEquiv e₂) = crossings G π₁ π₂ := by
  unfold crossings vertexPairCrossings TwoLayerGraph.mapEquiv
  refine Fintype.sum_equiv e₂.symm _ _ fun u ↦ ?_
  refine Fintype.sum_equiv e₂.symm _ _ fun v ↦ ?_
  have hbef : (π₂.mapEquiv e₂).Before u v ↔ π₂.Before (e₂.symm u) (e₂.symm v) := by
    simpa using π₂.mapEquiv_before_iff e₂ (e₂.symm u) (e₂.symm v)
  simp only [hbef]
  split_ifs
  · refine Fintype.sum_equiv e₁.symm _ _ fun x ↦ ?_
    refine Fintype.sum_equiv e₁.symm _ _ fun y ↦ ?_
    have hbef₁ : (π₁.mapEquiv e₁).Before y x ↔ π₁.Before (e₁.symm y) (e₁.symm x) := by
      simpa using π₁.mapEquiv_before_iff e₁ (e₁.symm y) (e₁.symm x)
    simp [hbef₁]
  · rfl

/-- Decomposition of `crossings G π₁ π₂` into real-real, dummy-dummy, and dummy-real crossings
for any partition `isDummy : V₂ → Bool`. -/
theorem crossings_partition (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (π₂ : PermList V₂) :
    crossings G π₁ π₂ =
      crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = false} → V₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = false)) +
      crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = true} → V₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = true)) +
      (∑ u ∈ Finset.univ.filter (fun v ↦ isDummy v = true),
        ∑ v ∈ Finset.univ.filter (fun v ↦ isDummy v = false),
          if π₂.Before u v then vertexPairCrossings G π₁ u v
          else vertexPairCrossings G π₁ v u) := by
  let R := Finset.univ.filter (fun v : V₂ ↦ isDummy v = false)
  let D := Finset.univ.filter (fun v : V₂ ↦ isDummy v = true)
  have hR_sum :
      crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = false} → V₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = false)) =
      ∑ u ∈ R, ∑ v ∈ R, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0 := by
    unfold crossings
    simp_rw [π₂.induced_before_iff]
    change (∑ u : {v : V₂ // isDummy v = false}, ∑ v : {v : V₂ // isDummy v = false},
        if π₂.Before u.1 v.1 then vertexPairCrossings G π₁ u.1 v.1 else 0) = _
    symm
    rw [Finset.sum_subtype (p := fun x ↦ isDummy x = false) R (fun x ↦ by simp [R])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_subtype (p := fun x ↦ isDummy x = false) R (fun x ↦ by simp [R])]
  have hD_sum :
      crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = true} → V₂))
        π₁ (π₂.induced (fun v ↦ isDummy v = true)) =
      ∑ u ∈ D, ∑ v ∈ D, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0 := by
    unfold crossings
    simp_rw [π₂.induced_before_iff]
    change (∑ u : {v : V₂ // isDummy v = true}, ∑ v : {v : V₂ // isDummy v = true},
        if π₂.Before u.1 v.1 then vertexPairCrossings G π₁ u.1 v.1 else 0) = _
    symm
    rw [Finset.sum_subtype (p := fun x ↦ isDummy x = true) D (fun x ↦ by simp [D])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_subtype (p := fun x ↦ isDummy x = true) D (fun x ↦ by simp [D])]
  have hpart : ∀ (f : V₂ → ℕ), ∑ x : V₂, f x = (∑ x ∈ R, f x) + ∑ x ∈ D, f x := by
    intro f
    have hdisj : Disjoint R D := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    have hunion : R ∪ D = Finset.univ := by
      ext x
      simp only [R, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases isDummy x <;> simp
    rw [← hunion, Finset.sum_union hdisj]
  have hRD_DR :
      (∑ u ∈ R, ∑ v ∈ D, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0) +
      (∑ u ∈ D, ∑ v ∈ R, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0) =
      ∑ u ∈ D, ∑ v ∈ R,
        if π₂.Before u v then vertexPairCrossings G π₁ u v
        else vertexPairCrossings G π₁ v u := by
    rw [Finset.sum_comm (s := R) (t := D), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : u ≠ v := by
      intro heq
      subst heq
      simp only [R, D, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [hu] at hv
      simp at hv
    by_cases huv : π₂.Before u v
    · have hnvu : ¬π₂.Before v u := π₂.before_asymm huv
      simp [huv, hnvu]
    · have hvu : π₂.Before v u := (π₂.not_before_iff hne).mp huv
      simp [huv, hvu]
  rw [hR_sum, hD_sum]
  unfold crossings
  rw [hpart]
  simp_rw [hpart]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [hRD_DR]

end Crossings

end Papers.arxiv_2502_20896
