module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted Treedepth: Core Definitions, Observations, and NP Membership

This module formalizes Section 2 (Preliminaries) of Dirks, Schirrmacher, Siebertz, and Vigny,
*Weighted Treedepth is NP-complete on Graphs of Bounded Degree* (`arXiv:2510.18584`).

We define forest orders (`ForestOrder`, `main.tex:314`), treedepth decompositions
(`IsTreedepthDecomposition`, `main.tex:323`), weighted path lengths and weighted depth
(`pathWeight`, `weightedDepth`, `main.tex:331`), and unweighted / weighted treedepth
(`treedepth`, `weightedTreedepth`, `main.tex:333-335`). We prove Observations 1 and 2
(`obs_conn_decomposition`, `obs_induced_subgraph`), least common ancestors, deletion and
component decomposition bounds, and `NP` membership for `WeightedTreedepth` and
`WeightedTreedepthMaxDeg`.

## Main definitions

* `Papers.arxiv_2510_18584.ForestOrder`, `Papers.arxiv_2510_18584.IsTreedepthDecomposition`
* `Papers.arxiv_2510_18584.pathWeight`, `Papers.arxiv_2510_18584.weightedDepth`,
  `Papers.arxiv_2510_18584.subtreeWeightedDepth`
* `Papers.arxiv_2510_18584.HasWeightedTreedepthLe`, `Papers.arxiv_2510_18584.weightedTreedepth`,
  `Papers.arxiv_2510_18584.treedepth`
* `Papers.arxiv_2510_18584.TreedepthInstance`, `Papers.arxiv_2510_18584.UnweightedTreedepth`,
  `Papers.arxiv_2510_18584.UnweightedTreedepthChordal`
* `Papers.arxiv_2510_18584.WeightedGraphInstance`, `Papers.arxiv_2510_18584.WeightedTreedepth`,
  `Papers.arxiv_2510_18584.WeightedTreedepthPolyBounded`,
  `Papers.arxiv_2510_18584.WeightedTreedepthChordal`,
  `Papers.arxiv_2510_18584.WeightedTreedepthMaxDeg`

## Main results

* `Papers.arxiv_2510_18584.weightedDepth_eq_sup_leaves`: weighted depth equals the supremum of
  root-to-leaf path weights.
* `Papers.arxiv_2510_18584.obs_conn_decomposition`: Observation 1 (unique minimal element of a
  connected subgraph in any treedepth decomposition).
* `Papers.arxiv_2510_18584.obs_induced_subgraph`: Observation 2 (subtree weighted depth at the
  minimal element is at least the weighted treedepth of the connected subgraph).
* `Papers.arxiv_2510_18584.WeightedTreedepth.mem_NP`,
  `Papers.arxiv_2510_18584.WeightedTreedepthMaxDeg.mem_NP`: containment in `NP`.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

section ForestOrder

variable {V W : Type*}

/-- A *forest order* on `V` (`main.tex:314`): a partial order `≤` such that for every `x : V`,
the down-set `{y : V | y ≤ x}` is linearly ordered by `≤`. -/
structure ForestOrder (V : Type*) extends PartialOrder V where
  /-- Any two elements below a common element `v` are comparable. -/
  le_total_of_le : ∀ ⦃u w v : V⦄, le u v → le w v → le u w ∨ le w u

namespace ForestOrder

@[ext]
theorem ext {T₁ T₂ : ForestOrder V} (h : ∀ u v : V, T₁.le u v ↔ T₂.le u v) : T₁ = T₂ := by
  cases T₁; cases T₂; congr
  exact PartialOrder.ext h

theorem lt_iff_le_not_le (T : ForestOrder V) {u v : V} :
    T.lt u v ↔ T.le u v ∧ ¬T.le v u :=
  T.toPartialOrder.lt_iff_le_not_ge u v

/-- A vertex `v` is a root of `T` if it is `≤_T`-minimal. -/
def IsRoot (T : ForestOrder V) (v : V) : Prop :=
  ∀ ⦃u : V⦄, T.le u v → u = v

/-- A vertex `v` is a leaf of `T` if it is `≤_T`-maximal. -/
def IsLeaf (T : ForestOrder V) (v : V) : Prop :=
  ∀ ⦃u : V⦄, T.le v u → u = v

/-- Strict ancestors `{u | T.le u v ∧ u ≠ v}` of `v` in a finite forest order `T`. -/
noncomputable def ancestors [Fintype V] (T : ForestOrder V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => T.le u v ∧ u ≠ v

@[simp]
theorem mem_ancestors [Fintype V] {T : ForestOrder V} {u v : V} :
    u ∈ T.ancestors v ↔ T.le u v ∧ u ≠ v := by
  classical
  simp [ancestors]

theorem not_mem_ancestors_self [Fintype V] (T : ForestOrder V) (v : V) :
    v ∉ T.ancestors v := by
  simp

theorem ancestors_subset_of_le [Fintype V] (T : ForestOrder V) {u v : V} (huv : T.le u v) :
    T.ancestors u ⊆ T.ancestors v := by
  intro w hw
  rw [mem_ancestors] at hw ⊢
  exact ⟨T.le_trans w u v hw.1 huv, fun h => hw.2 (T.le_antisymm w u hw.1 (h ▸ huv))⟩

theorem ancestors_ssubset_of_lt [Fintype V] (T : ForestOrder V) {u v : V} (huv : T.le u v)
    (hne : u ≠ v) : T.ancestors u ⊂ T.ancestors v := by
  rw [Finset.ssubset_iff_of_subset (T.ancestors_subset_of_le huv)]
  exact ⟨u, mem_ancestors.mpr ⟨huv, hne⟩, T.not_mem_ancestors_self u⟩

/-- The closed ancestor finset `{u | T.le u v}` of `v` in `T`. -/
noncomputable def closedAncestors [Fintype V] (T : ForestOrder V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => T.le u v

@[simp]
theorem mem_closedAncestors [Fintype V] {T : ForestOrder V} {u v : V} :
    u ∈ T.closedAncestors v ↔ T.le u v := by
  classical
  simp [closedAncestors]

theorem closedAncestors_eq_filter [Fintype V] (T : ForestOrder V) (v : V)
    [DecidablePred fun u => T.le u v] :
    T.closedAncestors v = Finset.univ.filter fun u => T.le u v := by
  ext u
  simp [mem_closedAncestors]

theorem closedAncestors_eq_insert_ancestors [Fintype V] [DecidableEq V] (T : ForestOrder V)
    (v : V) : T.closedAncestors v = insert v (T.ancestors v) := by
  ext u
  simp only [mem_closedAncestors, Finset.mem_insert, mem_ancestors]
  exact ⟨fun huv => (eq_or_ne u v).imp_right fun hne => ⟨huv, hne⟩,
    fun h => h.elim (fun h => h ▸ T.le_refl v) And.left⟩

theorem closedAncestors_subset_of_le [Fintype V] (T : ForestOrder V) {u v : V} (huv : T.le u v) :
    T.closedAncestors u ⊆ T.closedAncestors v := by
  intro x hx
  rw [mem_closedAncestors] at hx ⊢
  exact T.le_trans x u v hx huv

/-- The level (number of strict ancestors) of `v` in a finite forest order `T`. -/
noncomputable def level [Fintype V] (T : ForestOrder V) (v : V) : ℕ :=
  (T.ancestors v).card

theorem card_closedAncestors [Fintype V] (T : ForestOrder V) (v : V) :
    (T.closedAncestors v).card = T.level v + 1 := by
  classical
  rw [closedAncestors_eq_insert_ancestors, Finset.card_insert_of_notMem (by simp), level]

theorem level_le_of_le [Fintype V] (T : ForestOrder V) {u v : V} (huv : T.le u v) :
    T.level u ≤ T.level v :=
  Finset.card_le_card (T.ancestors_subset_of_le huv)

theorem level_lt_of_lt [Fintype V] (T : ForestOrder V) {u v : V} (huv : T.le u v) (hne : u ≠ v) :
    T.level u < T.level v :=
  Finset.card_lt_card (T.ancestors_ssubset_of_lt huv hne)

theorem le_of_le_of_le_of_level_le [Fintype V] (T : ForestOrder V) {u₁ u₂ v : V}
    (hu₁ : T.le u₁ v) (hu₂ : T.le u₂ v) (hlev : T.level u₁ ≤ T.level u₂) : T.le u₁ u₂ := by
  rcases T.le_total_of_le hu₁ hu₂ with h12 | h21
  · exact h12
  · by_cases heq : u₂ = u₁
    · exact heq ▸ T.le_refl u₁
    · exact absurd (T.level_lt_of_lt h21 heq) (not_lt_of_ge hlev)

/-- Pullback of a forest order along an embedding `f : W ↪ V`. -/
def comap (T : ForestOrder V) (f : W ↪ V) : ForestOrder W where
  le w₁ w₂ := T.le (f w₁) (f w₂)
  lt w₁ w₂ := T.lt (f w₁) (f w₂)
  le_refl w := T.le_refl (f w)
  le_trans _ _ _ h₁₂ h₂₃ := T.le_trans _ _ _ h₁₂ h₂₃
  lt_iff_le_not_ge _ _ := T.lt_iff_le_not_le
  le_antisymm _ _ h₁₂ h₂₁ := f.injective (T.le_antisymm _ _ h₁₂ h₂₁)
  le_total_of_le _ _ _ hu hw := T.le_total_of_le hu hw

@[simp]
theorem comap_le (T : ForestOrder V) (f : W ↪ V) {w₁ w₂ : W} :
    (T.comap f).le w₁ w₂ ↔ T.le (f w₁) (f w₂) := Iff.rfl

/-- Linear forest order induced by an equivalence `e : V ≃ Fin n`. -/
def ofEquivFin {n : ℕ} (e : V ≃ Fin n) : ForestOrder V where
  le u v := e u ≤ e v
  lt u v := e u < e v
  le_refl u := le_refl (e u)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := e.injective (le_antisymm h₁ h₂)
  le_total_of_le u w _ _ _ := le_total (e u) (e w)

/-- Linear forest order induced by any `LinearOrder V`. -/
def ofLinearOrder [LinearOrder V] : ForestOrder V where
  toPartialOrder := inferInstance
  le_total_of_le u w _ _ _ := le_total u w

/-- Every vertex in a finite forest order lies above (or equals) some `≤_T`-maximal leaf. -/
theorem exists_leaf_ge [Finite V] (T : ForestOrder V) (v : V) :
    ∃ l : V, T.IsLeaf l ∧ T.le v l := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter fun u => T.le v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, T.le_refl v⟩⟩
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image s T.level hs
  refine ⟨l, ?_, (Finset.mem_filter.mp hl).2⟩
  intro u hlu
  by_contra hne
  have hvu : u ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, T.le_trans v l u (Finset.mem_filter.mp hl).2 hlu⟩
  exact not_lt_of_ge (hmax u hvu) (T.level_lt_of_lt hlu (Ne.symm hne))

/-- Least common ancestor in a finite forest order for two vertices sharing a common ancestor. -/
theorem exists_lca [Finite V] (T : ForestOrder V) {u v : V}
    (hca : ∃ z : V, T.le z u ∧ T.le z v) :
    ∃ a : V, T.le a u ∧ T.le a v ∧ ∀ z : V, T.le z u → T.le z v → T.le z a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter fun z => T.le z u ∧ T.le z v
  have hs : s.Nonempty := by
    obtain ⟨z, hzu, hzv⟩ := hca
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzu, hzv⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s T.level hs
  obtain ⟨hau, hav⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨a, hau, hav, fun z hzu hzv => ?_⟩
  have hzs : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzu, hzv⟩
  exact T.le_of_le_of_le_of_level_le hzu hau (hmax z hzs)

end ForestOrder

/-- A *treedepth decomposition* of a graph `G` (`main.tex:323`): a forest order `T` on `V(G)`
such that every edge `uv ∈ E(G)` satisfies `u ≤_T v` or `v ≤_T u`. -/
def IsTreedepthDecomposition (G : SimpleGraph V) (T : ForestOrder V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → T.le u v ∨ T.le v u

theorem isTreedepthDecomposition_iff {G : SimpleGraph V} {T : ForestOrder V} :
    IsTreedepthDecomposition G T ↔ ∀ ⦃u v : V⦄, G.Adj u v → T.le u v ∨ T.le v u := by rfl

theorem IsTreedepthDecomposition.mono {G₁ G₂ : SimpleGraph V} {T : ForestOrder V}
    (hle : G₁ ≤ G₂) (hT : IsTreedepthDecomposition G₂ T) : IsTreedepthDecomposition G₁ T :=
  fun _ _ hadj => hT (hle hadj)

theorem IsTreedepthDecomposition.comap {G : SimpleGraph V} {T : ForestOrder V} (f : W ↪ V)
    (hT : IsTreedepthDecomposition G T) : IsTreedepthDecomposition (G.comap f) (T.comap f) :=
  fun _ _ hadj => hT hadj

theorem IsTreedepthDecomposition.induce {G : SimpleGraph V} {T : ForestOrder V} (s : Set V)
    (hT : IsTreedepthDecomposition G T) :
    IsTreedepthDecomposition (G.induce s) (T.comap (Function.Embedding.subtype (· ∈ s))) :=
  hT.comap _

theorem isTreedepthDecomposition_ofEquivFin {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) :
    IsTreedepthDecomposition G (ForestOrder.ofEquivFin e) :=
  fun u v _ => le_total (e u) (e v)

/-- Walk minimum-level common-ancestor lemma for treedepth decompositions. -/
theorem IsTreedepthDecomposition.have_common_ancestor_of_walk [Fintype V] {G : SimpleGraph V}
    {T : ForestOrder V} (hT : IsTreedepthDecomposition G T) {x y z : V} {ℓ : ℕ}
    (w : G.Walk x y) (hsupp : ∀ u ∈ w.support, ℓ ≤ T.level u)
    (hzx : T.le z x) (hzlev : T.level z ≤ ℓ) : ∀ u ∈ w.support, T.le z u := by
  induction w with
  | nil =>
    intro u hu
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact hu ▸ hzx
  | @cons x x' y hadj w' ih =>
    have hx' : ℓ ≤ T.level x' :=
      hsupp x' (Walk.support_cons hadj w' ▸ List.mem_cons_of_mem x w'.start_mem_support)
    have hzx' : T.le z x' := by
      rcases hT hadj with hxx' | hx'x
      · exact T.le_trans z x x' hzx hxx'
      · exact T.le_of_le_of_le_of_level_le hzx hx'x (hzlev.trans hx')
    intro u hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact hzx
    · exact ih (fun v hv => hsupp v (Walk.support_cons hadj w' ▸ List.mem_cons_of_mem x hv))
        hzx' u hu'

end ForestOrder

section WeightedTreedepthCore

variable {V W : Type*}

/-- The weight of the root-to-`v` path in a forest order `T`. -/
noncomputable def pathWeight [Fintype V] (T : ForestOrder V) (w : V → ℕ) (v : V) : ℕ :=
  ∑ u ∈ T.closedAncestors v, w u

theorem pathWeight_eq_sum [Fintype V] (T : ForestOrder V) (w : V → ℕ) (v : V) :
    pathWeight T w v = ∑ u ∈ T.closedAncestors v, w u := by rfl

theorem pathWeight_eq_sum_ancestors_add [Fintype V] (T : ForestOrder V) (w : V → ℕ) (v : V) :
    pathWeight T w v = (∑ u ∈ T.ancestors v, w u) + w v := by
  classical
  rw [pathWeight, ForestOrder.closedAncestors_eq_insert_ancestors,
    Finset.sum_insert (T.not_mem_ancestors_self v), Nat.add_comm]

theorem pathWeight_mono_of_le [Fintype V] (T : ForestOrder V) (w : V → ℕ) {u v : V}
    (huv : T.le u v) : pathWeight T w u ≤ pathWeight T w v :=
  Finset.sum_le_sum_of_subset (T.closedAncestors_subset_of_le huv)

theorem weight_le_pathWeight [Fintype V] (T : ForestOrder V) (w : V → ℕ) (v : V) :
    w v ≤ pathWeight T w v := by
  rw [pathWeight_eq_sum_ancestors_add]
  omega

theorem pathWeight_const_one [Fintype V] (T : ForestOrder V) (v : V) :
    pathWeight T (fun _ => 1) v = T.level v + 1 := by
  simp [pathWeight, ForestOrder.card_closedAncestors]

theorem pathWeight_le_sum_univ [Fintype V] (T : ForestOrder V) (w : V → ℕ) (v : V) :
    pathWeight T w v ≤ ∑ u : V, w u :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem pathWeight_comap_le [Fintype V] [Fintype W] (T : ForestOrder V) (w : V → ℕ) (f : W ↪ V)
    (v : W) : pathWeight (T.comap f) (w ∘ f) v ≤ pathWeight T w (f v) := by
  classical
  unfold pathWeight
  calc ∑ u ∈ (T.comap f).closedAncestors v, w (f u)
      = ∑ x ∈ ((T.comap f).closedAncestors v).image f, w x := by
        rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
    _ ≤ ∑ x ∈ T.closedAncestors (f v), w x := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [ForestOrder.mem_closedAncestors] at hu ⊢
        exact hu

theorem pathWeight_comap_eq [Fintype V] [Fintype W] (T : ForestOrder V) (w : V → ℕ) (e : W ≃ V)
    (v : W) : pathWeight (T.comap e.toEmbedding) (w ∘ e) v = pathWeight T w (e v) := by
  unfold pathWeight
  refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [ForestOrder.mem_closedAncestors] at hu ⊢
    exact hu
  · intro _ _ _ _ h
    exact e.injective h
  · intro x hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    rw [ForestOrder.mem_closedAncestors] at hx ⊢
    simpa [ForestOrder.comap_le] using hx
  · intro _ _
    rfl

/-- The weighted depth of a forest order `T` with respect to weights `w`: the maximum weight of any
root-to-vertex (equivalently root-to-leaf) path (`main.tex:331`). -/
noncomputable def weightedDepth [Fintype V] (T : ForestOrder V) (w : V → ℕ) : ℕ :=
  Finset.univ.sup (pathWeight T w)

theorem pathWeight_le_weightedDepth [Fintype V] (T : ForestOrder V) (w : V → ℕ) (v : V) :
    pathWeight T w v ≤ weightedDepth T w :=
  Finset.le_sup (f := pathWeight T w) (Finset.mem_univ v)

theorem weightedDepth_le_iff [Fintype V] {T : ForestOrder V} {w : V → ℕ} {k : ℕ} :
    weightedDepth T w ≤ k ↔ ∀ v : V, pathWeight T w v ≤ k := by
  simp [weightedDepth]

theorem weightedDepth_of_isEmpty [Fintype V] [IsEmpty V] (T : ForestOrder V) (w : V → ℕ) :
    weightedDepth T w = 0 := by
  simp [weightedDepth]

/-- The weighted depth equals the supremum of root-to-leaf path weights. -/
theorem weightedDepth_eq_sup_leaves [Fintype V] (T : ForestOrder V) [DecidablePred T.IsLeaf]
    (w : V → ℕ) :
    weightedDepth T w = (Finset.univ.filter T.IsLeaf).sup (pathWeight T w) := by
  apply le_antisymm
  · refine Finset.sup_le fun v _ => ?_
    obtain ⟨l, hl, hvl⟩ := T.exists_leaf_ge v
    exact (pathWeight_mono_of_le T w hvl).trans
      (Finset.le_sup (f := pathWeight T w) (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩))
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem weightedDepth_comap_le [Fintype V] [Fintype W] (T : ForestOrder V) (w : V → ℕ)
    (f : W ↪ V) : weightedDepth (T.comap f) (w ∘ f) ≤ weightedDepth T w :=
  Finset.sup_le fun v _ => (pathWeight_comap_le T w f v).trans (pathWeight_le_weightedDepth T w _)

theorem weightedDepth_comap_eq [Fintype V] [Fintype W] (T : ForestOrder V) (w : V → ℕ)
    (e : W ≃ V) : weightedDepth (T.comap e.toEmbedding) (w ∘ e) = weightedDepth T w := by
  apply le_antisymm
  · exact weightedDepth_comap_le T w e.toEmbedding
  · refine Finset.sup_le fun v _ => ?_
    have h := pathWeight_comap_eq T w e (e.symm v)
    rw [e.apply_symm_apply] at h
    rw [← h]
    exact pathWeight_le_weightedDepth _ _ _

/-- The weighted depth of the subtree `T_h` of `T` rooted at `h`. -/
noncomputable def subtreeWeightedDepth [Fintype V] (T : ForestOrder V) (w : V → ℕ) (h : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => T.le h v).sup fun v =>
    ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u

theorem sum_ancestors_add_subtreeWeightedDepth_le [Fintype V] (T : ForestOrder V) (w : V → ℕ)
    (h : V) : (∑ u ∈ T.ancestors h, w u) + subtreeWeightedDepth T w h ≤ weightedDepth T w := by
  classical
  rw [subtreeWeightedDepth]
  have hne : (Finset.univ.filter fun v => T.le h v).Nonempty :=
    ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, T.le_refl h⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (fun v =>
    ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u) hne
  have hsup : (Finset.univ.filter fun v => T.le h v).sup
      (fun v => ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u) ≤
      ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u :=
    Finset.sup_le fun y hy => hmax y hy
  have hhv : T.le h v := (Finset.mem_filter.mp hv).2
  have hdisj : Disjoint (T.ancestors h) ((T.closedAncestors v).filter fun u => T.le h u) := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [ForestOrder.mem_ancestors] at hu₁
    rw [Finset.mem_filter] at hu₂
    exact hu₁.2 (T.le_antisymm u h hu₁.1 hu₂.2)
  have hsub : T.ancestors h ∪ (T.closedAncestors v).filter (fun u => T.le h u) ⊆
      T.closedAncestors v := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu₁ | hu₂
    · rw [ForestOrder.mem_ancestors] at hu₁
      exact ForestOrder.mem_closedAncestors.mpr (T.le_trans u h v hu₁.1 hhv)
    · exact (Finset.mem_filter.mp hu₂).1
  calc (∑ u ∈ T.ancestors h, w u) +
        (Finset.univ.filter fun v => T.le h v).sup
          (fun v => ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u)
      ≤ (∑ u ∈ T.ancestors h, w u) +
        ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u :=
          Nat.add_le_add_left hsup _
    _ = ∑ u ∈ T.ancestors h ∪ (T.closedAncestors v).filter (fun u => T.le h u), w u :=
          (Finset.sum_union hdisj).symm
    _ ≤ pathWeight T w v := Finset.sum_le_sum_of_subset hsub
    _ ≤ weightedDepth T w := pathWeight_le_weightedDepth T w v

/-- `HasWeightedTreedepthLe G w k` holds when `G` admits a treedepth decomposition of weighted
depth at most `k`. -/
def HasWeightedTreedepthLe [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (k : ℕ) : Prop :=
  ∃ T : ForestOrder V, IsTreedepthDecomposition G T ∧ weightedDepth T w ≤ k

theorem hasWeightedTreedepthLe_iff [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {k : ℕ} :
    HasWeightedTreedepthLe G w k ↔
      ∃ T : ForestOrder V, IsTreedepthDecomposition G T ∧ weightedDepth T w ≤ k := by rfl

theorem hasWeightedTreedepthLe_sum [Fintype V] (G : SimpleGraph V) (w : V → ℕ) :
    HasWeightedTreedepthLe G w (∑ v : V, w v) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨ForestOrder.ofEquivFin e, isTreedepthDecomposition_ofEquivFin G e, ?_⟩
  rw [weightedDepth_le_iff]
  intro v
  exact pathWeight_le_sum_univ _ _ v

theorem HasWeightedTreedepthLe.mono_k [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {k₁ k₂ : ℕ}
    (h : HasWeightedTreedepthLe G w k₁) (hk : k₁ ≤ k₂) : HasWeightedTreedepthLe G w k₂ :=
  let ⟨T, hT, hd⟩ := h
  ⟨T, hT, hd.trans hk⟩

theorem HasWeightedTreedepthLe.mono_graph [Fintype V] {G₁ G₂ : SimpleGraph V} {w : V → ℕ} {k : ℕ}
    (hle : G₁ ≤ G₂) (h : HasWeightedTreedepthLe G₂ w k) : HasWeightedTreedepthLe G₁ w k :=
  let ⟨T, hT, hd⟩ := h
  ⟨T, hT.mono hle, hd⟩

theorem HasWeightedTreedepthLe.mono_weight [Fintype V] {G : SimpleGraph V} {w₁ w₂ : V → ℕ} {k : ℕ}
    (hle : ∀ v, w₁ v ≤ w₂ v) (h : HasWeightedTreedepthLe G w₂ k) :
    HasWeightedTreedepthLe G w₁ k := by
  obtain ⟨T, hT, hd⟩ := h
  refine ⟨T, hT, ?_⟩
  rw [weightedDepth_le_iff] at hd ⊢
  intro v
  exact (Finset.sum_le_sum fun u _ => hle u).trans (hd v)

theorem HasWeightedTreedepthLe.comap [Fintype V] [Fintype W] {G : SimpleGraph V} {w : V → ℕ}
    {k : ℕ} (f : W ↪ V) (h : HasWeightedTreedepthLe G w k) :
    HasWeightedTreedepthLe (G.comap f) (w ∘ f) k :=
  let ⟨T, hT, hd⟩ := h
  ⟨T.comap f, hT.comap f, (weightedDepth_comap_le T w f).trans hd⟩

theorem HasWeightedTreedepthLe.iso_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {wG : V → ℕ} {wH : W → ℕ} {k : ℕ} (e : G ≃g H)
    (hw : ∀ v, wH (e v) = wG v) :
    HasWeightedTreedepthLe G wG k ↔ HasWeightedTreedepthLe H wH k := by
  constructor
  · rintro ⟨T, hT, hd⟩
    refine ⟨T.comap e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · intro u v hadj
      exact hT ((e.symm.map_rel_iff).mpr hadj)
    · have hfn : wG ∘ e.symm.toEquiv = wH := by
        funext u
        simpa [Function.comp] using (hw (e.symm u)).symm
      rw [← hfn, weightedDepth_comap_eq T wG e.symm.toEquiv]
      exact hd
  · rintro ⟨T, hT, hd⟩
    refine ⟨T.comap e.toEquiv.toEmbedding, ?_, ?_⟩
    · intro u v hadj
      exact hT ((e.map_rel_iff).mpr hadj)
    · have hfn : wH ∘ e.toEquiv = wG := funext hw
      rw [← hfn, weightedDepth_comap_eq T wH e.toEquiv]
      exact hd

/-- **Definition (Weighted treedepth, `main.tex:333-335`)**: the minimum weighted depth over all
treedepth decompositions of `(G, w)`. -/
noncomputable def weightedTreedepth [Fintype V] (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {k : ℕ | HasWeightedTreedepthLe G w k}

/-- **Definition (Unweighted treedepth, `main.tex:333-335`)**: weighted treedepth with unit
weights `fun _ => 1`. -/
noncomputable def treedepth [Fintype V] (G : SimpleGraph V) : ℕ :=
  weightedTreedepth G (fun _ => 1)

theorem treedepth_eq_weightedTreedepth [Fintype V] (G : SimpleGraph V) :
    treedepth G = weightedTreedepth G (fun _ => 1) := by rfl

theorem hasWeightedTreedepthLe_weightedTreedepth [Fintype V] (G : SimpleGraph V) (w : V → ℕ) :
    HasWeightedTreedepthLe G w (weightedTreedepth G w) := by
  have hne : ({k : ℕ | HasWeightedTreedepthLe G w k}).Nonempty :=
    ⟨∑ v : V, w v, hasWeightedTreedepthLe_sum G w⟩
  exact Nat.sInf_mem hne

theorem weightedTreedepth_le_iff [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {k : ℕ} :
    weightedTreedepth G w ≤ k ↔ HasWeightedTreedepthLe G w k :=
  ⟨fun h => (hasWeightedTreedepthLe_weightedTreedepth G w).mono_k h, fun h => Nat.sInf_le h⟩

theorem weightedTreedepth_le_of_decomp [Fintype V] {G : SimpleGraph V} {w : V → ℕ}
    {T : ForestOrder V} (hT : IsTreedepthDecomposition G T) :
    weightedTreedepth G w ≤ weightedDepth T w :=
  weightedTreedepth_le_iff.mpr ⟨T, hT, le_rfl⟩

theorem weightedTreedepth_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (w : V → ℕ) :
    weightedTreedepth G w = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [weightedTreedepth_le_iff]
  exact ⟨ForestOrder.ofEquivFin (Fintype.equivFin V), isTreedepthDecomposition_ofEquivFin G _,
    by simp [weightedDepth]⟩

theorem weightedTreedepth_le_sum [Fintype V] (G : SimpleGraph V) (w : V → ℕ) :
    weightedTreedepth G w ≤ ∑ v : V, w v :=
  weightedTreedepth_le_iff.mpr (hasWeightedTreedepthLe_sum G w)

theorem weight_le_weightedTreedepth [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (v : V) :
    w v ≤ weightedTreedepth G w := by
  obtain ⟨T, _, hd⟩ := hasWeightedTreedepthLe_weightedTreedepth G w
  exact (weight_le_pathWeight T w v).trans ((pathWeight_le_weightedDepth T w v).trans hd)

theorem weightedTreedepth_mono_graph [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (w : V → ℕ) : weightedTreedepth G₁ w ≤ weightedTreedepth G₂ w :=
  weightedTreedepth_le_iff.mpr ((hasWeightedTreedepthLe_weightedTreedepth G₂ w).mono_graph hle)

theorem weightedTreedepth_mono_weight [Fintype V] (G : SimpleGraph V) {w₁ w₂ : V → ℕ}
    (hle : ∀ v, w₁ v ≤ w₂ v) : weightedTreedepth G w₁ ≤ weightedTreedepth G w₂ :=
  weightedTreedepth_le_iff.mpr ((hasWeightedTreedepthLe_weightedTreedepth G w₂).mono_weight hle)

theorem weightedTreedepth_comap_le [Fintype V] [Fintype W] (G : SimpleGraph V) (w : V → ℕ)
    (f : W ↪ V) : weightedTreedepth (G.comap f) (w ∘ f) ≤ weightedTreedepth G w :=
  weightedTreedepth_le_iff.mpr ((hasWeightedTreedepthLe_weightedTreedepth G w).comap f)

theorem weightedTreedepth_induce_le [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (s : Set V)
    [Fintype s] :
    weightedTreedepth (G.induce s) (w ∘ Subtype.val) ≤ weightedTreedepth G w :=
  weightedTreedepth_comap_le G w (Function.Embedding.subtype (· ∈ s))

theorem weightedTreedepth_iso_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {wG : V → ℕ} {wH : W → ℕ} (e : G ≃g H) (hw : ∀ v, wH (e v) = wG v) :
    weightedTreedepth G wG = weightedTreedepth H wH := by
  apply le_antisymm
  · rw [weightedTreedepth_le_iff, HasWeightedTreedepthLe.iso_iff e hw]
    exact hasWeightedTreedepthLe_weightedTreedepth H wH
  · rw [weightedTreedepth_le_iff, ← HasWeightedTreedepthLe.iso_iff e hw]
    exact hasWeightedTreedepthLe_weightedTreedepth G wG

theorem treedepth_le_card [Fintype V] (G : SimpleGraph V) : treedepth G ≤ Fintype.card V := by
  simpa [treedepth] using weightedTreedepth_le_sum G (fun _ => 1)

theorem treedepth_iso_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : treedepth G = treedepth H :=
  weightedTreedepth_iso_eq e (fun _ => rfl)

/-- **Observation 1 (`obs:conn-decomposition`, `main.tex:325-329`)**: In any treedepth decomposition
`T` of `G`, every connected induced subgraph `G[s]` has a unique `≤_T`-minimum element `x ∈ s`. -/
theorem obs_conn_decomposition [Finite V] {G : SimpleGraph V} {T : ForestOrder V}
    (hT : IsTreedepthDecomposition G T) {s : Set V} (hconn : (G.induce s).Connected) :
    ∃! x : V, x ∈ s ∧ ∀ y ∈ s, T.le x y := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype s := Fintype.ofFinite s
  have : Nonempty s := hconn.nonempty
  obtain ⟨x₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset s)
    (fun z : s => T.level z.1) Finset.univ_nonempty
  have hle_all : ∀ y ∈ s, T.le x₀.1 y := by
    intro y hy
    obtain ⟨w⟩ := hconn x₀ ⟨y, hy⟩
    let wG : G.Walk x₀.1 y := w.map (SimpleGraph.Embedding.induce s).toHom
    have hsupp : ∀ u ∈ wG.support, T.level x₀.1 ≤ T.level u := by
      intro u hu
      have hu' : u ∈ (w.map (SimpleGraph.Embedding.induce s).toHom).support := hu
      rw [Walk.support_map, List.mem_map] at hu'
      obtain ⟨z, _, rfl⟩ := hu'
      exact hmin z (Finset.mem_univ z)
    exact hT.have_common_ancestor_of_walk wG hsupp (T.le_refl x₀.1) le_rfl y wG.end_mem_support
  exact ⟨x₀.1, ⟨x₀.2, hle_all⟩,
    fun x ⟨hxs, hxmin⟩ => T.le_antisymm x x₀.1 (hxmin x₀.1 x₀.2) (hle_all x hxs)⟩

/-- Subgraph version of Observation 1 (`obs:conn-decomposition`, `main.tex:325-329`). -/
theorem obs_conn_decomposition_subgraph [Finite V] {G : SimpleGraph V} {T : ForestOrder V}
    (hT : IsTreedepthDecomposition G T) {H : G.Subgraph} (hconn : H.Connected) :
    ∃! x : V, x ∈ H.verts ∧ ∀ y ∈ H.verts, T.le x y := by
  have hind : (G.induce H.verts).Connected := by
    have : Nonempty H.verts := hconn.nonempty.to_subtype
    exact SimpleGraph.Connected.mk fun u v => by
      obtain ⟨w⟩ := hconn u v
      let f : H.coe →g G.induce H.verts := ⟨id, fun {a b} hab => H.adj_sub hab⟩
      exact ⟨w.map f⟩
  exact obs_conn_decomposition hT hind

/-- **Observation 2 (`obs:induced-subgraph`, `main.tex:337-342`)**: If `H = G[s]` is a connected
induced subgraph of `G` and `h ∈ s` is the `≤_T`-minimum element of `s` in a treedepth
decomposition `T` of `G`, then the weighted depth of the subtree `T_h` rooted at `h` is at least
the weighted treedepth of `H`. -/
theorem obs_induced_subgraph [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {T : ForestOrder V}
    (hT : IsTreedepthDecomposition G T) {s : Set V} [Fintype s] {h : V}
    (hh : ∀ y ∈ s, T.le h y) :
    weightedTreedepth (G.induce s) (w ∘ Subtype.val) ≤ subtreeWeightedDepth T w h := by
  classical
  refine (weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce s hT)).trans ?_
  rw [weightedDepth_le_iff]
  intro y
  have hhy : T.le h y.1 := hh y.1 y.2
  have hsub : ((T.comap (Function.Embedding.subtype (· ∈ s))).closedAncestors y).image
      Subtype.val ⊆ (T.closedAncestors y.1).filter (fun u => T.le h u) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    rw [ForestOrder.mem_closedAncestors, ForestOrder.comap_le] at hz
    exact Finset.mem_filter.mpr ⟨ForestOrder.mem_closedAncestors.mpr hz, hh z.1 z.2⟩
  calc pathWeight (T.comap (Function.Embedding.subtype (· ∈ s))) (w ∘ Subtype.val) y
      = ∑ u ∈ ((T.comap (Function.Embedding.subtype (· ∈ s))).closedAncestors y).image
          Subtype.val, w u := by
        unfold pathWeight
        rw [Finset.sum_image (fun _ _ _ _ heq => Subtype.ext heq)]
        rfl
    _ ≤ ∑ u ∈ (T.closedAncestors y.1).filter (fun u => T.le h u), w u :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ subtreeWeightedDepth T w h := by
        unfold subtreeWeightedDepth
        convert Finset.le_sup (f := fun v =>
          ∑ u ∈ (T.closedAncestors v).filter (fun u => T.le h u), w u)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, hhy⟩) using 2

/-- Subgraph version of Observation 2 (`obs:induced-subgraph`, `main.tex:337-342`). -/
theorem obs_induced_subgraph_of_subgraph [Fintype V] {G : SimpleGraph V} {w : V → ℕ}
    {T : ForestOrder V} (hT : IsTreedepthDecomposition G T) {H : G.Subgraph} [Fintype H.verts]
    {h : V} (hh : ∀ y ∈ H.verts, T.le h y) :
    weightedTreedepth H.coe (w ∘ Subtype.val) ≤ subtreeWeightedDepth T w h := by
  have hle : H.coe ≤ G.induce H.verts := fun _ _ hab => H.adj_sub hab
  exact (weightedTreedepth_mono_graph hle _).trans (obs_induced_subgraph hT hh)

/-- Ancestors strictly above the minimum `h` of `s` plus `wtd(G[s], w)` is bounded by
`weightedDepth T w`. -/
theorem sum_ancestors_add_weightedTreedepth_le [Fintype V] {G : SimpleGraph V} {w : V → ℕ}
    {T : ForestOrder V} (hT : IsTreedepthDecomposition G T) {s : Set V} [Fintype s] {h : V}
    (hh : ∀ y ∈ s, T.le h y) :
    (∑ u ∈ T.ancestors h, w u) + weightedTreedepth (G.induce s) (w ∘ Subtype.val) ≤
      weightedDepth T w :=
  (Nat.add_le_add_left (obs_induced_subgraph hT hh) _).trans
    (sum_ancestors_add_subtreeWeightedDepth_le T w h)

/-- Placing a new root `r` strictly above a forest order `T` on `{x // x ≠ r}`. -/
def prependRoot (r : V) (T : ForestOrder {x : V // x ≠ r}) : ForestOrder V where
  le u v := u = r ∨ ∃ (hu : u ≠ r) (hv : v ≠ r), T.le ⟨u, hu⟩ ⟨v, hv⟩
  lt u v := (u = r ∨ ∃ (hu : u ≠ r) (hv : v ≠ r), T.le ⟨u, hu⟩ ⟨v, hv⟩) ∧
    ¬(v = r ∨ ∃ (hv : v ≠ r) (hu : u ≠ r), T.le ⟨v, hv⟩ ⟨u, hu⟩)
  le_refl u := by
    by_cases hu : u = r
    · exact Or.inl hu
    · exact Or.inr ⟨hu, hu, T.le_refl ⟨u, hu⟩⟩
  le_trans u v z huv hvz := by
    rcases huv with rfl | ⟨hu, hv, huv'⟩
    · exact Or.inl rfl
    · rcases hvz with rfl | ⟨_, hz, hvz'⟩
      · exact False.elim (hv rfl)
      · exact Or.inr ⟨hu, hz, T.le_trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨z, hz⟩ huv' hvz'⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v huv hvu := by
    rcases huv with rfl | ⟨hu, hv, huv'⟩
    · rcases hvu with rfl | ⟨_, hne, _⟩
      · rfl
      · exact False.elim (hne rfl)
    · rcases hvu with rfl | ⟨_, _, hvu'⟩
      · exact False.elim (hv rfl)
      · exact congrArg Subtype.val (T.le_antisymm ⟨u, hu⟩ ⟨v, hv⟩ huv' hvu')
  le_total_of_le u z v huv hzv := by
    rcases huv with rfl | ⟨hu, hv, huv'⟩
    · exact Or.inl (Or.inl rfl)
    · rcases hzv with rfl | ⟨hz, _, hzv'⟩
      · exact Or.inr (Or.inl rfl)
      · rcases T.le_total_of_le huv' hzv' with huz | hzu
        · exact Or.inl (Or.inr ⟨hu, hz, huz⟩)
        · exact Or.inr (Or.inr ⟨hz, hu, hzu⟩)

theorem prependRoot_le (r : V) (T : ForestOrder {x : V // x ≠ r}) {u v : V} :
    (prependRoot r T).le u v ↔
      u = r ∨ ∃ (hu : u ≠ r) (hv : v ≠ r), T.le ⟨u, hu⟩ ⟨v, hv⟩ := by rfl

theorem isTreedepthDecomposition_prependRoot {G : SimpleGraph V} (r : V)
    {T : ForestOrder {x : V // x ≠ r}}
    (hT : IsTreedepthDecomposition (G.induce {x : V | x ≠ r}) T) :
    IsTreedepthDecomposition G (prependRoot r T) := by
  intro u v hadj
  by_cases hu : u = r
  · exact Or.inl (Or.inl hu)
  · by_cases hv : v = r
    · exact Or.inr (Or.inl hv)
    · rcases hT (show (G.induce {x : V | x ≠ r}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj) with h | h
      · exact Or.inl (Or.inr ⟨hu, hv, h⟩)
      · exact Or.inr (Or.inr ⟨hv, hu, h⟩)

theorem weightedDepth_prependRoot [Fintype V] [DecidableEq V] (r : V) (w : V → ℕ)
    (T : ForestOrder {x : V // x ≠ r}) :
    weightedDepth (prependRoot r T) w = w r + weightedDepth T (w ∘ Subtype.val) := by
  classical
  have hr : pathWeight (prependRoot r T) w r = w r := by
    unfold pathWeight
    have hset : (prependRoot r T).closedAncestors r = {r} := by
      ext u
      simp only [ForestOrder.mem_closedAncestors, Finset.mem_singleton, prependRoot]
      exact ⟨fun h => h.elim id fun ⟨_, hr, _⟩ => False.elim (hr rfl), fun h => Or.inl h⟩
    rw [hset, Finset.sum_singleton]
  have hne : ∀ (v : {x : V // x ≠ r}),
      pathWeight (prependRoot r T) w v.1 = w r + pathWeight T (w ∘ Subtype.val) v := by
    intro v
    unfold pathWeight
    have hset : (prependRoot r T).closedAncestors v.1 =
        insert r ((T.closedAncestors v).image Subtype.val) := by
      ext u
      simp only [ForestOrder.mem_closedAncestors, Finset.mem_insert, Finset.mem_image, prependRoot]
      constructor
      · rintro (rfl | ⟨hu, _, hle⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨u, hu⟩, hle, rfl⟩
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨z.2, v.2, hz⟩
    rw [hset, Finset.sum_insert]
    · congr 1
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      rfl
    · simp only [Finset.mem_image, not_exists, not_and]
      intro z _ hz
      exact z.2 hz
  apply le_antisymm
  · rw [weightedDepth_le_iff]
    intro v
    by_cases hv : v = r
    · subst hv; rw [hr]; omega
    · rw [hne ⟨v, hv⟩]
      exact Nat.add_le_add_left (pathWeight_le_weightedDepth T _ ⟨v, hv⟩) _
  · by_cases hempty : IsEmpty {x : V // x ≠ r}
    · rw [weightedDepth_of_isEmpty, Nat.add_zero, ← hr]
      exact pathWeight_le_weightedDepth _ _ r
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨v, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset {x : V // x ≠ r})
        (pathWeight T (w ∘ Subtype.val)) Finset.univ_nonempty
      have hle : weightedDepth T (w ∘ Subtype.val) ≤ pathWeight T (w ∘ Subtype.val) v :=
        Finset.sup_le fun u _ => hmax u (Finset.mem_univ u)
      calc w r + weightedDepth T (w ∘ Subtype.val)
          ≤ w r + pathWeight T (w ∘ Subtype.val) v := Nat.add_le_add_left hle _
        _ = pathWeight (prependRoot r T) w v.1 := (hne v).symm
        _ ≤ weightedDepth (prependRoot r T) w := pathWeight_le_weightedDepth _ _ _

/-- `wtd(G, w) ≤ w r + wtd(G - r, w)`. -/
theorem weightedTreedepth_le_add_delete [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℕ) (r : V) :
    weightedTreedepth G w ≤
      w r + weightedTreedepth (G.induce {x : V | x ≠ r}) (w ∘ Subtype.val) := by
  obtain ⟨T, hT, hd⟩ :=
    hasWeightedTreedepthLe_weightedTreedepth (G.induce {x : V | x ≠ r}) (w ∘ Subtype.val)
  refine (weightedTreedepth_le_of_decomp (isTreedepthDecomposition_prependRoot r hT)).trans ?_
  rw [weightedDepth_prependRoot]
  exact Nat.add_le_add_left hd _

/-- Disjoint union of forest orders along a partition `p : V → ι`. -/
def disjointUnionForestOrder {ι : Type*} (p : V → ι)
    (Ts : ∀ i : ι, ForestOrder {v : V // p v = i}) : ForestOrder V where
  le u v := ∃ (i : ι) (hu : p u = i) (hv : p v = i), (Ts i).le ⟨u, hu⟩ ⟨v, hv⟩
  lt u v := (∃ (i : ι) (hu : p u = i) (hv : p v = i), (Ts i).le ⟨u, hu⟩ ⟨v, hv⟩) ∧
    ¬(∃ (i : ι) (hv : p v = i) (hu : p u = i), (Ts i).le ⟨v, hv⟩ ⟨u, hu⟩)
  le_refl u := ⟨p u, rfl, rfl, (Ts (p u)).le_refl ⟨u, rfl⟩⟩
  le_trans u v z huv hvz := by
    rcases huv with ⟨i, hu, hv, huvle⟩
    rcases hvz with ⟨j, hv', hz, hvzle⟩
    have hij : i = j := hv.symm.trans hv'
    subst hij
    exact ⟨i, hu, hz, (Ts i).le_trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨z, hz⟩ huvle hvzle⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v huv hvu := by
    rcases huv with ⟨i, hu, hv, huvle⟩
    rcases hvu with ⟨j, hv', hu', hvule⟩
    have hij : i = j := hv.symm.trans hv'
    subst hij
    exact congrArg Subtype.val ((Ts i).le_antisymm ⟨u, hu⟩ ⟨v, hv⟩ huvle hvule)
  le_total_of_le u z v huv hzv := by
    rcases huv with ⟨i, hu, hv, huvle⟩
    rcases hzv with ⟨j, hz, hv', hzvle⟩
    have hij : i = j := hv.symm.trans hv'
    subst hij
    rcases (Ts i).le_total_of_le huvle hzvle with huz | hzu
    · exact Or.inl ⟨i, hu, hz, huz⟩
    · exact Or.inr ⟨i, hz, hu, hzu⟩

theorem disjointUnionForestOrder_le {ι : Type*} (p : V → ι)
    (Ts : ∀ i : ι, ForestOrder {v : V // p v = i}) {u v : V} :
    (disjointUnionForestOrder p Ts).le u v ↔
      ∃ (i : ι) (hu : p u = i) (hv : p v = i), (Ts i).le ⟨u, hu⟩ ⟨v, hv⟩ := by rfl

theorem weightedDepth_disjointUnionForestOrder [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : V → ι) (w : V → ℕ) (Ts : ∀ i : ι, ForestOrder {v : V // p v = i}) :
    weightedDepth (disjointUnionForestOrder p Ts) w =
      Finset.univ.sup fun i : ι => weightedDepth (Ts i) (w ∘ Subtype.val) := by
  classical
  have hpw : ∀ (i : ι) (v : {v : V // p v = i}),
      pathWeight (disjointUnionForestOrder p Ts) w v.1 =
      pathWeight (Ts i) (w ∘ Subtype.val) v := by
    intro i v
    unfold pathWeight
    refine Finset.sum_bij
      (fun u hu => ⟨u, by
        rcases ForestOrder.mem_closedAncestors.mp hu with ⟨j, huj, hvj, _⟩
        exact huj.trans (hvj.symm.trans v.2)⟩) ?_ ?_ ?_ ?_
    · intro u hu
      rcases ForestOrder.mem_closedAncestors.mp hu with ⟨j, huj, hvj, hle⟩
      have hji : j = i := hvj.symm.trans v.2
      subst hji
      exact ForestOrder.mem_closedAncestors.mpr hle
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro z hz
      exact ⟨z.1, ForestOrder.mem_closedAncestors.mpr
        ⟨i, z.2, v.2, ForestOrder.mem_closedAncestors.mp hz⟩, Subtype.ext rfl⟩
    · intro _ _
      rfl
  apply le_antisymm
  · rw [weightedDepth_le_iff]
    intro v
    rw [hpw (p v) ⟨v, rfl⟩]
    exact (pathWeight_le_weightedDepth (Ts (p v)) _ ⟨v, rfl⟩).trans
      (Finset.le_sup (f := fun i => weightedDepth (Ts i) (w ∘ Subtype.val)) (Finset.mem_univ (p v)))
  · refine Finset.sup_le fun i _ => ?_
    rw [weightedDepth_le_iff]
    intro v
    rw [← hpw i v]
    exact pathWeight_le_weightedDepth _ _ v.1

/-- If `p : V → ι` has no edges crossing between distinct fibers, `weightedTreedepth G w` equals
the supremum over fibers of the induced weighted treedepth. -/
theorem weightedTreedepth_eq_sup_of_no_cross_edges [Fintype V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (G : SimpleGraph V) (w : V → ℕ) (p : V → ι)
    (hsep : ∀ ⦃u v : V⦄, G.Adj u v → p u = p v) :
    weightedTreedepth G w =
      Finset.univ.sup fun i : ι =>
        weightedTreedepth (G.induce {v : V | p v = i}) (w ∘ Subtype.val) := by
  classical
  apply le_antisymm
  · choose Ts hTs hds using fun i : ι =>
      hasWeightedTreedepthLe_weightedTreedepth (G.induce {v : V | p v = i}) (w ∘ Subtype.val)
    have hemb : IsTreedepthDecomposition G (disjointUnionForestOrder p Ts) := by
      intro u v hadj
      have hp : p u = p v := hsep hadj
      rcases hTs (p v) (show (G.induce {x : V | p x = p v}).Adj ⟨u, hp⟩ ⟨v, rfl⟩ from hadj) with
        h | h
      · exact Or.inl ⟨p v, hp, rfl, h⟩
      · exact Or.inr ⟨p v, rfl, hp, h⟩
    refine (weightedTreedepth_le_of_decomp hemb).trans ?_
    rw [weightedDepth_disjointUnionForestOrder]
    exact Finset.sup_mono_fun fun i _ => hds i
  · refine Finset.sup_le fun i _ => weightedTreedepth_induce_le G w _

/-- **Component decomposition**: the weighted treedepth of `G` equals the maximum weighted
treedepth over its connected components. -/
theorem weightedTreedepth_eq_sup_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent] (w : V → ℕ) :
    weightedTreedepth G w =
      Finset.univ.sup fun C : G.ConnectedComponent =>
        weightedTreedepth (G.induce {v : V | G.connectedComponentMk v = C}) (w ∘ Subtype.val) := by
  exact weightedTreedepth_eq_sup_of_no_cross_edges G w G.connectedComponentMk
    (fun _ _ hadj => ConnectedComponent.sound hadj.reachable)

/-- **Connected root characterization**: on a connected graph `G`, `wtd(G, w)` is attained by some
root `r : V` as `w r + wtd(G - r, w)`. -/
theorem weightedTreedepth_eq_min_delete_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (w : V → ℕ) :
    ∃ r : V, weightedTreedepth G w =
      w r + weightedTreedepth (G.induce {x : V | x ≠ r}) (w ∘ Subtype.val) := by
  obtain ⟨T, hT, hd⟩ := hasWeightedTreedepthLe_weightedTreedepth G w
  have hind : (G.induce Set.univ).Connected := by
    have : Nonempty (Set.univ : Set V) := ⟨⟨hconn.nonempty.some, trivial⟩⟩
    exact SimpleGraph.Connected.mk fun u v => by
      obtain ⟨p⟩ := hconn u.1 v.1
      let f : G →g G.induce Set.univ := ⟨fun x => ⟨x, trivial⟩, fun hadj => hadj⟩
      exact ⟨p.map f⟩
  obtain ⟨r, ⟨-, hrmin⟩, -⟩ := obs_conn_decomposition hT hind
  have hge : w r + weightedTreedepth (G.induce {x : V | x ≠ r}) (w ∘ Subtype.val) ≤
      weightedTreedepth G w := by
    have hrem : weightedTreedepth (G.induce {x : V | x ≠ r}) (w ∘ Subtype.val) ≤
        weightedDepth (T.comap (Function.Embedding.subtype (· ∈ {x : V | x ≠ r})))
          (w ∘ Subtype.val) :=
      weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce _ hT)
    refine (Nat.add_le_add_left hrem (w r)).trans ?_
    refine le_trans ?_ hd
    by_cases hempty : IsEmpty {x : V // x ≠ r}
    · rw [weightedDepth_of_isEmpty, Nat.add_zero]
      exact (weight_le_pathWeight T w r).trans (pathWeight_le_weightedDepth T w r)
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨v, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset {x : V // x ≠ r})
        (pathWeight (T.comap (Function.Embedding.subtype (· ∈ {x : V | x ≠ r}))) (w ∘ Subtype.val))
        Finset.univ_nonempty
      have hsup : weightedDepth (T.comap (Function.Embedding.subtype (· ∈ {x : V | x ≠ r})))
          (w ∘ Subtype.val) ≤
          pathWeight (T.comap (Function.Embedding.subtype (· ∈ {x : V | x ≠ r})))
            (w ∘ Subtype.val) v :=
        Finset.sup_le fun u _ => hmax u (Finset.mem_univ u)
      have hrv : T.le r v.1 := hrmin v.1 trivial
      have hpw : w r + pathWeight (T.comap (Function.Embedding.subtype (· ∈ {x : V | x ≠ r})))
          (w ∘ Subtype.val) v ≤ pathWeight T w v.1 := by
        unfold pathWeight
        set subEmb : {x : V // x ≠ r} ↪ V := Function.Embedding.subtype (· ∈ {x : V | x ≠ r})
        have hrnot : r ∉ ((T.comap subEmb).closedAncestors v).image Subtype.val := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro z _ hz
          exact z.2 hz
        calc w r + ∑ u ∈ (T.comap subEmb).closedAncestors v, (w ∘ Subtype.val) u
            = w r + ∑ u ∈ ((T.comap subEmb).closedAncestors v).image Subtype.val, w u := by
              congr 1
              exact (Finset.sum_image (f := w) (g := Subtype.val)
                (fun _ _ _ _ h => Subtype.ext h)).symm
          _ = ∑ u ∈ insert r (((T.comap subEmb).closedAncestors v).image Subtype.val), w u :=
              (Finset.sum_insert hrnot).symm
          _ ≤ ∑ u ∈ T.closedAncestors v.1, w u := by
              apply Finset.sum_le_sum_of_subset
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact ForestOrder.mem_closedAncestors.mpr hrv
              · rcases Finset.mem_image.mp hu' with ⟨z, hz, rfl⟩
                exact ForestOrder.mem_closedAncestors.mpr
                  ((ForestOrder.comap_le T subEmb).mp (ForestOrder.mem_closedAncestors.mp hz))
      exact (Nat.add_le_add_left hsup (w r)).trans (hpw.trans (pathWeight_le_weightedDepth T w v.1))
  exact ⟨r, le_antisymm (weightedTreedepth_le_add_delete G w r) hge⟩

end WeightedTreedepthCore

end Papers.arxiv_2510_18584
