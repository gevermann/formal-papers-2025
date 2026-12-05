module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.AuxTreeGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Tree Vertex Sets and Size Bound (Sections 3.3–3.4 of arXiv:2504.17887)

Constructs `𝒳`, `𝒴`, `𝒵` and proves `auxTreeSizeLemma` (`|𝒵| ≤ 4k - 3`), `costDZinTObservation`,
and the bare-open-path characterization of `subtreeSpan T 𝒳 \ 𝒴`.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

variable {V : Type*}


/-- Representative set `𝒳 ⊆ S` choosing one vertex from each heavy module in
`heavyModules T S c a` (`main.tex:368`). -/
noncomputable def auxSetX [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (c : V → ℝ)
    (a : ℝ) : Finset V := by
  classical
  exact (heavyModules T S c a).attach.image fun H ↦
    (isSubtreeSet_of_mem_compSets (mem_heavyModules_iff.mp H.2)).nonempty.choose

/-- Branch-closed set `𝒴 = 𝒳 ∪ { v ∈ T⟨𝒳⟩ | deg_{T⟨𝒳⟩}(v) ≥ 3 }` (`main.tex:369`). -/
noncomputable def auxSetY [Fintype V] [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (a : ℝ) : Finset V :=
  let X := auxSetX T S c a
  let SX := subtreeSpan T X
  X ∪ SX.filter fun v ↦ 3 ≤ (neighborsIn T SX {v}).card

/-- Nonempty open paths `P_T(u, v)` between distinct vertices `u, v ∈ Y` disjoint from `Y`. -/
noncomputable def bareOpenPaths [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (Y : Finset V) : Finset (Finset V) :=
  ((Y ×ˢ Y).filter fun p ↦ p.1 ≠ p.2 ∧ (openPath T hT p.1 p.2).Nonempty ∧
    Disjoint (openPath T hT p.1 p.2) Y).image fun p ↦ openPath T hT p.1 p.2

/-- Membership characterization for `bareOpenPaths`. -/
theorem mem_bareOpenPaths_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {Y P : Finset V} :
    P ∈ bareOpenPaths T hT Y ↔
      ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ (openPath T hT u v).Nonempty ∧
        Disjoint (openPath T hT u v) Y ∧ openPath T hT u v = P := by
  unfold bareOpenPaths
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, hne, hneO, hdisj⟩, heq⟩
    exact ⟨u, hu, v, hv, hne, hneO, hdisj, heq⟩
  · rintro ⟨u, hu, v, hv, hne, hneO, hdisj, heq⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, hne, hneO, hdisj⟩, heq⟩

/-- A minimum-cost vertex in a nonempty finite set `P`. -/
noncomputable def minCostVert (c : V → ℝ) (P : Finset V) (hP : P.Nonempty) : V :=
  (Finset.exists_min_image P c hP).choose

theorem minCostVert_mem (c : V → ℝ) (P : Finset V) (hP : P.Nonempty) :
    minCostVert c P hP ∈ P :=
  (Finset.exists_min_image P c hP).choose_spec.1

theorem minCostVert_le (c : V → ℝ) (P : Finset V) (hP : P.Nonempty) {x : V} (hx : x ∈ P) :
    c (minCostVert c P hP) ≤ c x :=
  (Finset.exists_min_image P c hP).choose_spec.2 x hx

/-- The auxiliary vertex set `𝒵` obtained by adding a lightest vertex from each bare open path
of `𝒴` (`main.tex:369-370`). -/
noncomputable def auxSetZ [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (c : V → ℝ) (a : ℝ) : Finset V :=
  let Y := auxSetY T S c a
  Y ∪ (bareOpenPaths T hT Y).attach.image fun P ↦
    minCostVert c P.1 (by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp P.2
      rw [← hpeq]
      exact (Finset.mem_filter.mp hp).2.2.1)

/-- Membership characterization for `auxSetZ`. -/
theorem mem_auxSetZ_iff [Fintype V] [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {S : Finset V} {c : V → ℝ} {a : ℝ} {z : V} :
    z ∈ auxSetZ T hT S c a ↔
      z ∈ auxSetY T S c a ∨
        ∃ (P : Finset V), P ∈ bareOpenPaths T hT (auxSetY T S c a) ∧
          ∃ (hP : P.Nonempty), minCostVert c P hP = z := by
  unfold auxSetZ
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro (h | ⟨P, hP, rfl⟩)
    · exact Or.inl h
    · right
      obtain ⟨u, _, v, _, _, hne, _, hEq⟩ := mem_bareOpenPaths_iff.mp hP
      exact ⟨P, hP, hEq ▸ hne, rfl⟩
  · rintro (h | ⟨P, hP, hne, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨P, hP, rfl⟩

/-- Every vertex in `auxSetX` belongs to `S` and is heavy (`a < c v`). -/
theorem auxSetX_subset [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (c : V → ℝ) (a : ℝ) :
    auxSetX T S c a ⊆ S := by
  classical
  intro x hx
  obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hx
  have hHcomp : H.1 ∈ compSets T (S.filter fun v ↦ a < c v) := mem_heavyModules_iff.mp H.2
  have hmem := (isSubtreeSet_of_mem_compSets hHcomp).nonempty.choose_spec
  exact (Finset.mem_filter.mp (subset_of_mem_compSets hHcomp hmem)).1

/-- Every heavy module `H ∈ heavyModules T S c a` meets `auxSetX T S c a`. -/
theorem auxSetX_meets_heavyModule [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {c : V → ℝ}
    {a : ℝ} {H : Finset V} (hH : H ∈ heavyModules T S c a) :
    ∃ x ∈ auxSetX T S c a, x ∈ H := by
  classical
  have hHcomp : H ∈ compSets T (S.filter fun v ↦ a < c v) := mem_heavyModules_iff.mp hH
  refine ⟨(isSubtreeSet_of_mem_compSets hHcomp).nonempty.choose, ?_,
    (isSubtreeSet_of_mem_compSets hHcomp).nonempty.choose_spec⟩
  exact Finset.mem_image.mpr ⟨⟨H, hH⟩, Finset.mem_attach _ _, rfl⟩

/-- `|𝒳| = |ℋ|` (heavy modules are pairwise disjoint, so representatives are distinct). -/
theorem auxSetX_card_eq [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (c : V → ℝ) (a : ℝ) :
    (auxSetX T S c a).card = (heavyModules T S c a).card := by
  classical
  unfold auxSetX
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro H₁ H₂ heq
  apply Subtype.ext
  by_contra hne
  have h1 : H₁.1 ∈ compSets T (S.filter fun v ↦ a < c v) := mem_heavyModules_iff.mp H₁.2
  have h2 : H₂.1 ∈ compSets T (S.filter fun v ↦ a < c v) := mem_heavyModules_iff.mp H₂.2
  have hm1 := (isSubtreeSet_of_mem_compSets h1).nonempty.choose_spec
  have hm2 := (isSubtreeSet_of_mem_compSets h2).nonempty.choose_spec
  dsimp only at heq
  exact Finset.disjoint_left.mp (disjoint_of_mem_compSets h1 h2 hne) hm1 (by rw [heq]; exact hm2)

/-- `auxSetX` is nonempty iff `heavyModules` is nonempty. -/
theorem auxSetX_nonempty_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {c : V → ℝ}
    {a : ℝ} : (auxSetX T S c a).Nonempty ↔ (heavyModules T S c a).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, auxSetX_card_eq]

/-- `auxSetX ⊆ auxSetY`. -/
theorem auxSetX_subset_auxSetY [Fintype V] [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (a : ℝ) : auxSetX T S c a ⊆ auxSetY T S c a :=
  Finset.subset_union_left

/-- `auxSetY ⊆ subtreeSpan T (auxSetX T S c a)`. -/
theorem auxSetY_subset_subtreeSpanX [Fintype V] [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ) (a : ℝ) : auxSetY T S c a ⊆ subtreeSpan T (auxSetX T S c a) :=
  Finset.union_subset (subset_subtreeSpan T _) (Finset.filter_subset _ _)

/-- `auxSetY ⊆ auxSetZ`. -/
theorem auxSetY_subset_auxSetZ [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (c : V → ℝ) (a : ℝ) : auxSetY T S c a ⊆ auxSetZ T hT S c a :=
  Finset.subset_union_left

/-- `auxSetZ ⊆ subtreeSpan T (auxSetX T S c a)`. -/
theorem auxSetZ_subset_subtreeSpanX [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (hH : (heavyModules T S c a).Nonempty) :
    auxSetZ T hT S c a ⊆ subtreeSpan T (auxSetX T S c a) := by
  have hSX : IsSubtreeSet T (subtreeSpan T (auxSetX T S c a)) :=
    isSubtreeSet_subtreeSpan hT (auxSetX_nonempty_iff.mpr hH)
  refine Finset.union_subset (auxSetY_subset_subtreeSpanX T S c a) ?_
  intro z hz
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp P.2
  have hp_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  have hPne : P.1.Nonempty := hpeq ▸ (Finset.mem_filter.mp hp).2.2.1
  have hzP : minCostVert c P.1 hPne ∈ openPath T hT p.1 p.2 := by
    rw [hpeq]
    exact minCostVert_mem c P.1 hPne
  exact treePathVerts_subset_of_isSubtreeSet hT hSX
    (auxSetY_subset_subtreeSpanX T S c a hp_mem.1)
    (auxSetY_subset_subtreeSpanX T S c a hp_mem.2)
    ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hzP).1)

/-- `subtreeSpan T (auxSetY) = subtreeSpan T (auxSetX)` and
`subtreeSpan T (auxSetZ) = subtreeSpan T (auxSetX)`. -/
theorem subtreeSpan_auxSetY_eq [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (hH : (heavyModules T S c a).Nonempty) :
    subtreeSpan T (auxSetY T S c a) = subtreeSpan T (auxSetX T S c a) := by
  apply Finset.Subset.antisymm
  · exact subtreeSpan_subset_of_isSubtreeSet hT
      (isSubtreeSet_subtreeSpan hT (auxSetX_nonempty_iff.mpr hH))
      (auxSetY_subset_subtreeSpanX T S c a)
  · exact subtreeSpan_mono (auxSetX_subset_auxSetY T S c a)

theorem subtreeSpan_auxSetZ_eq [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (hH : (heavyModules T S c a).Nonempty) :
    subtreeSpan T (auxSetZ T hT S c a) = subtreeSpan T (auxSetX T S c a) := by
  apply Finset.Subset.antisymm
  · exact subtreeSpan_subset_of_isSubtreeSet hT
      (isSubtreeSet_subtreeSpan hT (auxSetX_nonempty_iff.mpr hH))
      (auxSetZ_subset_subtreeSpanX hT hH)
  · exact subtreeSpan_mono
      ((auxSetX_subset_auxSetY T S c a).trans (auxSetY_subset_auxSetZ T hT S c a))

/-- `auxSetZ ⊆ S`. -/
theorem auxSetZ_subset [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ} {a : ℝ}
    (hH : (heavyModules T S c a).Nonempty) : auxSetZ T hT S c a ⊆ S :=
  (auxSetZ_subset_subtreeSpanX hT hH).trans
    (subtreeSpan_subset_of_isSubtreeSet hT hS (auxSetX_subset T S c a))

/-- Both `auxSetY` and `auxSetZ` are median-closed! -/
theorem isMedianClosed_auxSetY [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (hH : (heavyModules T S c a).Nonempty) :
    IsMedianClosed T hT (auxSetY T S c a) := by
  apply isMedianClosed_of_branchVerts hT
  rw [subtreeSpan_auxSetY_eq hT hH]
  intro v hv hdeg
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hdeg⟩)

theorem isMedianClosed_auxSetZ [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (hH : (heavyModules T S c a).Nonempty) :
    IsMedianClosed T hT (auxSetZ T hT S c a) := by
  apply isMedianClosed_of_branchVerts hT
  rw [subtreeSpan_auxSetZ_eq hT hH]
  intro v hv hdeg
  exact auxSetY_subset_auxSetZ T hT S c a
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hdeg⟩))

/-- Deleting a degree-`≤ 1` vertex from a finite subtree of size `≥ 2` preserves connectedness. -/
private theorem isSubtreeSet_erase_of_deg_le_one [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {M : Finset V} (hM : IsSubtreeSet T M) {v : V} (hvM : v ∈ M) (hge2 : 2 ≤ M.card)
    (hdeg : (neighborsIn T M {v}).card ≤ 1) : IsSubtreeSet T (M.erase v) := by
  have hne : (M.erase v).Nonempty := by
    have := Finset.card_erase_of_mem hvM
    exact Finset.card_pos.mp (by omega)
  refine isSubtreeSet_of_path_convex hT hne ?_
  intro x hx y hy z hz
  have hxM := Finset.mem_of_mem_erase hx
  have hyM := Finset.mem_of_mem_erase hy
  have hzM : z ∈ M := treePathVerts_subset_of_isSubtreeSet hT hM hxM hyM hz
  refine Finset.mem_erase.mpr ⟨?_, hzM⟩
  intro hzv
  rw [hzv] at hz
  -- If `v ∈ treePathVerts T hT x y` with `v ≠ x` and `v ≠ y`, then `v` has 2 distinct neighbors!
  have hvx : v ≠ x := (Finset.mem_erase.mp hx).1.symm
  have hvy : v ≠ y := (Finset.mem_erase.mp hy).1.symm
  cases hp1 : hT.uniquePath v x with
  | nil => exact hvx rfl
  | @cons _ nx _ hadj1 rest1 =>
    cases hp2 : hT.uniquePath v y with
    | nil => exact hvy rfl
    | @cons _ ny _ hadj2 rest2 =>
      have hnxP : nx ∈ treePathVerts T hT v x := by
        rw [mem_treePathVerts_iff hT, hp1, Walk.support_cons]
        exact List.mem_cons_of_mem _ rest1.start_mem_support
      have hnyP : ny ∈ treePathVerts T hT v y := by
        rw [mem_treePathVerts_iff hT, hp2, Walk.support_cons]
        exact List.mem_cons_of_mem _ rest2.start_mem_support
      have hnxN : nx ∈ neighborsIn T M {v} := mem_neighborsIn_iff.mpr
        ⟨treePathVerts_subset_of_isSubtreeSet hT hM hvM hxM hnxP,
          Finset.notMem_singleton.mpr hadj1.ne.symm, ⟨v, Finset.mem_singleton_self v, hadj1⟩⟩
      have hnyN : ny ∈ neighborsIn T M {v} := mem_neighborsIn_iff.mpr
        ⟨treePathVerts_subset_of_isSubtreeSet hT hM hvM hyM hnyP,
          Finset.notMem_singleton.mpr hadj2.ne.symm, ⟨v, Finset.mem_singleton_self v, hadj2⟩⟩
      have hne_n : nx ≠ ny := by
        rintro rfl
        have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hz)
        have hnx_xv : nx ∈ treePathVerts T hT x v := by rwa [treePathVerts_symm hT]
        have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hnx_xv)
        have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hnyP)
        have hnx_xy : nx ∈ treePathVerts T hT x y := by
          rw [treePathVerts_eq_union_of_mem hT hz]; exact Finset.mem_union_left _ hnx_xv
        have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          ((mem_treePathVerts_iff hT).mp hnx_xy)
        have hsym := SimpleGraph.dist_comm (G := T) (u := v) (v := nx)
        have hzero : T.dist v nx = 0 := by omega
        exact hadj1.ne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
          (not_not.mpr (hT.connected.preconnected v nx)))
      have hsub2 : ({nx, ny} : Finset V) ⊆ neighborsIn T M {v} := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have hcard2 : ({nx, ny} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_n]), Finset.card_singleton]
      have := Finset.card_le_card hsub2
      omega

/-- Every leaf (`deg ≤ 1`) of `subtreeSpan T X` belongs to `X`. -/
private theorem mem_of_deg_le_one_subtreeSpan [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {X : Finset V} (hX : X.Nonempty) {v : V} (hv : v ∈ subtreeSpan T X)
    (hdeg : (neighborsIn T (subtreeSpan T X) {v}).card ≤ 1) : v ∈ X := by
  classical
  by_contra hvnot
  have hSX := isSubtreeSet_subtreeSpan hT hX
  have hge2 : 2 ≤ (subtreeSpan T X).card := by
    obtain ⟨x, hxX⟩ := hX
    have hxSX := subset_subtreeSpan T X hxX
    have hxv : x ≠ v := fun h ↦ hvnot (h ▸ hxX)
    have hsub2 : ({x, v} : Finset V) ⊆ subtreeSpan T X := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hc2 : ({x, v} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxv]), Finset.card_singleton]
    have := Finset.card_le_card hsub2; omega
  have herase : IsSubtreeSet T ((subtreeSpan T X).erase v) :=
    isSubtreeSet_erase_of_deg_le_one hT hSX hv hge2 hdeg
  have hXsub : X ⊆ (subtreeSpan T X).erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hvnot (h ▸ hx), subset_subtreeSpan T X hx⟩
  have hsub := subtreeSpan_subset_of_isSubtreeSet hT herase hXsub
  exact Finset.notMem_erase v (subtreeSpan T X) (hsub hv)

/-- Degree in `T.induce (M : Set V)` equals `(neighborsIn T M {v.1}).card`. -/
private theorem induce_degree_eq_card_neighborsIn {T : SimpleGraph V}
    {M : Finset V} (v : M)
    [Fintype ((T.induce (M : Set V)).neighborSet v)] :
    (T.induce (M : Set V)).degree v = (neighborsIn T M {v.1}).card := by
  classical
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun (w : M) _ ↦ w.1) ?_ ?_ ?_
  · intro w hw
    have hadj : (T.induce (M : Set V)).Adj v w :=
      (SimpleGraph.mem_neighborFinset (T.induce (M : Set V)) v w).mp hw
    have hadjT : T.Adj v.1 w.1 := hadj
    exact mem_neighborsIn_iff.mpr ⟨w.2, Finset.notMem_singleton.mpr hadjT.ne.symm,
      ⟨v.1, Finset.mem_singleton_self v.1, hadjT⟩⟩
  · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
  · intro u hu
    obtain ⟨huM, _, z, hz, hadj⟩ := mem_neighborsIn_iff.mp hu
    rw [Finset.mem_singleton] at hz; subst hz
    exact ⟨⟨u, huM⟩, (SimpleGraph.mem_neighborFinset (T.induce (M : Set V)) v ⟨u, huM⟩).mpr hadj,
      rfl⟩

/-- Handshake bound on `𝒴`: if `ℋ` is nonempty, `|𝒴| ≤ 2 |𝒳| - 1`. -/
theorem auxSetY_card_le [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (hH : (heavyModules T S c a).Nonempty) :
    (auxSetY T S c a).card ≤ 2 * (auxSetX T S c a).card - 1 := by
  classical
  set X := auxSetX T S c a
  set SX := subtreeSpan T X
  have hXne : X.Nonempty := auxSetX_nonempty_iff.mpr hH
  have hSX : IsSubtreeSet T SX := isSubtreeSet_subtreeSpan hT hXne
  by_cases hSX1 : SX.card ≤ 1
  · have hYsub : auxSetY T S c a ⊆ SX := auxSetY_subset_subtreeSpanX T S c a
    have hXpos := hXne.card_pos
    have := Finset.card_le_card hYsub
    omega
  · push Not at hSX1
    let G := T.induce (SX : Set V)
    have hGtree : G.IsTree := hSX.isTree hT
    have hsum_deg : ∑ v : SX, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hedge : G.edgeFinset.card + 1 = Fintype.card SX := hGtree.card_edgeFinset
    have hcard_coe : Fintype.card SX = SX.card := Fintype.card_coe SX
    -- Every vertex of `G` has `1 ≤ G.degree v` (since `G` is connected on `≥ 2` vertices).
    have hdeg_pos : ∀ v : SX, 1 ≤ G.degree v := by
      intro v
      have hne_oth : ∃ w : SX, w ≠ v := by
        by_contra hall
        push Not at hall
        have hle1 : Fintype.card SX ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro a b; rw [hall a, hall b]
        omega
      obtain ⟨w, hwv⟩ := hne_oth
      obtain ⟨p⟩ := hGtree.connected v w
      cases p with
      | nil => exact absurd rfl hwv
      | @cons _ u _ huv _ =>
        have hmem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
        exact Finset.card_pos.mpr ⟨u, hmem⟩
    -- Partition `Finset.univ : Finset SX` into `L` (`deg = 1`), `M` (`deg = 2`), `B` (`deg ≥ 3`).
    set L : Finset SX := Finset.univ.filter fun v ↦ G.degree v = 1
    set B : Finset SX := Finset.univ.filter fun v ↦ 3 ≤ G.degree v
    have hdisjLB : Disjoint L B := by
      rw [Finset.disjoint_left]; intro v hvL hvB
      have h1 := (Finset.mem_filter.mp hvL).2
      have h3 := (Finset.mem_filter.mp hvB).2
      omega
    -- Algebraic lower bound: `∑ v, G.degree v + L.card ≥ 2 * Fintype.card SX + B.card`!
    have hsum_ge : 2 * Fintype.card SX + B.card ≤ (∑ v : SX, G.degree v) + L.card := by
      have hpt : ∀ v : SX, 2 + (if v ∈ B then 1 else 0) ≤
          G.degree v + (if v ∈ L then 1 else 0) := by
        intro v
        have hdp := hdeg_pos v
        by_cases hvB : v ∈ B <;> by_cases hvL : v ∈ L
        · exact absurd hvB (Finset.disjoint_left.mp hdisjLB hvL)
        · have h3 := (Finset.mem_filter.mp hvB).2; simp [hvB, hvL]; omega
        · have h1 := (Finset.mem_filter.mp hvL).2; simp [hvB, hvL]; omega
        · have hn1 : G.degree v ≠ 1 := fun h ↦ hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hvB, hvL]; omega
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hpt v
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
      omega
    -- Show `L.card ≤ X.card` (every leaf of `SX` lies in `X`).
    have hL_le_X : L.card ≤ X.card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
      intro v hvL
      have hdeg1 : G.degree v = 1 := (Finset.mem_filter.mp hvL).2
      rw [induce_degree_eq_card_neighborsIn] at hdeg1
      exact mem_of_deg_le_one_subtreeSpan hT hXne v.2 (by dsimp only [SX] at hdeg1; omega)
    -- Show `(SX.filter fun v ↦ 3 ≤ (neighborsIn T SX {v}).card).card = B.card`.
    have hB_card : (SX.filter fun v ↦ 3 ≤ (neighborsIn T SX {v}).card).card = B.card := by
      refine Finset.card_bij (fun (v : V) hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [induce_degree_eq_card_neighborsIn]
        exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ heq; exact congrArg Subtype.val heq
      · intro v hvB
        refine ⟨v.1, Finset.mem_filter.mpr ⟨v.2, ?_⟩, rfl⟩
        rw [← induce_degree_eq_card_neighborsIn]
        exact (Finset.mem_filter.mp hvB).2
    have hY_le : (auxSetY T S c a).card ≤ X.card + B.card := by
      unfold auxSetY
      exact le_trans (Finset.card_union_le _ _) (by rw [hB_card])
    omega

/-- **Lemma `auxTreeSizeLemma` (`main.tex:388-399`)**:
If `heavyModules T S c a` is nonempty (with `0 ≤ a`), then
`|𝒵| ≤ 4 * upModularity T S c - 3`. -/
theorem auxTreeSizeLemma [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {c : V → ℝ} {a : ℝ} (ha : 0 ≤ a) (hH : (heavyModules T S c a).Nonempty) :
    (auxSetZ T hT S c a).card ≤ 4 * upModularity T S c - 3 := by
  classical
  set Y := auxSetY T S c a
  have hYne : Y.Nonempty := (auxSetX_nonempty_iff.mpr hH).mono (auxSetX_subset_auxSetY T S c a)
  have hYM : IsMedianClosed T hT Y := isMedianClosed_auxSetY hT hH
  have hGY : (auxTreeGraph T hT Y).IsTree := isTree_auxTreeGraph hT hYne hYM
  -- Bound `(bareOpenPaths T hT Y).card ≤ (auxTreeGraph T hT Y).edgeFinset.card = Y.card - 1`.
  let fEdge : Sym2 Y → Finset V :=
    Sym2.lift ⟨fun u v ↦ openPath T hT u.1 v.1, fun u v ↦ openPath_symm hT u.1 v.1⟩
  have hbare_sub : bareOpenPaths T hT Y ⊆ (auxTreeGraph T hT Y).edgeFinset.image fEdge := by
    intro P hP
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨huv_prod, huv_ne, _, hdisj⟩ := Finset.mem_filter.mp hp
    obtain ⟨huY, hvY⟩ := Finset.mem_product.mp huv_prod
    have hadj : (auxTreeGraph T hT Y).Adj ⟨u, huY⟩ ⟨v, hvY⟩ :=
      auxTreeGraph_adj_iff.mpr ⟨fun h ↦ huv_ne (congrArg Subtype.val h), hdisj⟩
    refine Finset.mem_image.mpr ⟨s(⟨u, huY⟩, ⟨v, hvY⟩), ?_, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  have hbare_card : (bareOpenPaths T hT Y).card ≤ Y.card - 1 := by
    have h1 := Finset.card_le_card hbare_sub
    have h2 := Finset.card_image_le (s := (auxTreeGraph T hT Y).edgeFinset) (f := fEdge)
    have h3 : (auxTreeGraph T hT Y).edgeFinset.card + 1 = Fintype.card Y := hGY.card_edgeFinset
    have h4 : Fintype.card Y = Y.card := Fintype.card_coe Y
    omega
  have hZ_card : (auxSetZ T hT S c a).card ≤ Y.card + (bareOpenPaths T hT Y).card := by
    unfold auxSetZ
    refine le_trans (Finset.card_union_le _ _) ?_
    refine Nat.add_le_add_left (le_trans Finset.card_image_le ?_) Y.card
    rw [Finset.card_attach]
  have hY_card : Y.card ≤ 2 * (auxSetX T S c a).card - 1 := auxSetY_card_le hT hH
  have hX_eq := auxSetX_card_eq T S c a
  have hH_le : (heavyModules T S c a).card ≤ upModularity T S c := heavyModuleSetSize T S c ha
  have hH_pos : 1 ≤ (heavyModules T S c a).card := hH.card_pos
  have hY_pos : 1 ≤ Y.card := hYne.card_pos
  omega

/-- Version of `Lemma auxTreeSizeLemma` stated directly in terms of `IsKUpModular T S c k`. -/
theorem auxTreeSizeLemma_of_isKUpModular [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {S : Finset V} {c : V → ℝ} {a : ℝ} (ha : 0 ≤ a) {k : ℕ}
    (hk : IsKUpModular T S c k) (hH : (heavyModules T S c a).Nonempty) :
    (auxSetZ T hT S c a).card ≤ 4 * k - 3 := by
  have h1 := auxTreeSizeLemma hT ha hH
  have h2 : upModularity T S c ≤ k := isKUpModular_iff.mp hk
  omega

/-- **Observation `CostDZinTObservation` (`main.tex:378-380`)**:
Any valid decision tree `D_Z` for the auxiliary tree `𝒯_𝒵` lifts to a partial decision tree
`D = D_Z.map Subtype.val` for `𝒯` with the exact same cost on `𝒯` and `𝒯_𝒵`. -/
theorem costDZinTObservation [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ} {a : ℝ}
    (hH : (heavyModules T S c a).Nonempty) {D_Z : SearchTree (auxSetZ T hT S c a)}
    (hDZ : IsDecisionTree (auxTreeGraph T hT (auxSetZ T hT S c a)) Finset.univ D_Z) :
    IsPartialDecisionTree T S (D_Z.map Subtype.val) ∧
    (D_Z.map Subtype.val).cost c = D_Z.cost (fun x ↦ c x.1) ∧
    partialCost T S hS.nonempty c (D_Z.map Subtype.val) = D_Z.cost (fun x ↦ c x.1) := by
  have hZne : (auxSetZ T hT S c a).Nonempty :=
    (auxSetX_nonempty_iff.mpr hH).mono
      ((auxSetX_subset_auxSetY T S c a).trans (auxSetY_subset_auxSetZ T hT S c a))
  have hP := isPartialDecisionTree_of_auxTree hT hS hZne (auxSetZ_subset hT hS hH)
    (isMedianClosed_auxSetZ hT hH) hDZ
  have hcost := SearchTree.map_cost Subtype.val_injective c hDZ.nodupVerts
  exact ⟨hP, hcost, (partialCost_eq_cost hS.nonempty c hP).trans hcost⟩

section AuxTreeCostAndHeavyGroup

variable {V : Type*}

/-- Every connected component `K` of `SX \ Y` (where `SX = subtreeSpan T X`, `Y = auxSetY`) is a
bare open path `openPath T hT u v ∈ bareOpenPaths T hT Y` between its two unique neighbors
`u, v ∈ Y` in `SX`! -/
theorem comp_sdiff_auxSetY_eq_bareOpenPath [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {S : Finset V} {c : V → ℝ} {a : ℝ}
    (hH : (heavyModules T S c a).Nonempty) {K : Finset V}
    (hK : K ∈ compSets T (subtreeSpan T (auxSetX T S c a) \ auxSetY T S c a)) :
    ∃ u ∈ auxSetY T S c a, ∃ v ∈ auxSetY T S c a,
      u ≠ v ∧ K = openPath T hT u v ∧ K ∈ bareOpenPaths T hT (auxSetY T S c a) ∧
      neighborsIn T (subtreeSpan T (auxSetX T S c a)) K = {u, v} := by
  classical
  set X := auxSetX T S c a
  set SX := subtreeSpan T X
  set Y := auxSetY T S c a
  have hXne : X.Nonempty := auxSetX_nonempty_iff.mpr hH
  have hSX : IsSubtreeSet T SX := isSubtreeSet_subtreeSpan hT hXne
  have hYM : IsMedianClosed T hT Y := isMedianClosed_auxSetY hT hH
  have hKtree : IsSubtreeSet T K := isSubtreeSet_of_mem_compSets hK
  have hKsub : K ⊆ SX \ Y := subset_of_mem_compSets hK
  have hKsubSX : K ⊆ SX := hKsub.trans Finset.sdiff_subset
  have hKdisjY : Disjoint K Y :=
    Finset.disjoint_left.mpr fun x hxK ↦ (Finset.mem_sdiff.mp (hKsub hxK)).2
  -- Every neighbor of `K` in `SX` belongs to `Y`.
  have hNsubY : neighborsIn T SX K ⊆ Y := by
    intro y hy
    obtain ⟨hySX, hynotK, u, huK, hadj⟩ := mem_neighborsIn_iff.mp hy
    by_contra hynotY
    have hyDiff : y ∈ SX \ Y := Finset.mem_sdiff.mpr ⟨hySX, hynotY⟩
    have hy_in : y ∈ compOf T (SX \ Y) u :=
      mem_compOf_iff.mpr ⟨hKsub huK, hyDiff, Adj.reachable hadj⟩
    rw [compOf_eq_of_mem_compSets hK huK] at hy_in
    exact hynotK hy_in
  -- Show `(neighborsIn T SX K).card ≥ 2`: if `≤ 1`, `K` contains a leaf of `SX` (hence in `X ⊆ Y`)!
  have hN_ge2 : 2 ≤ (neighborsIn T SX K).card := by
    by_contra hlt
    push Not at hlt
    have hle1 : (neighborsIn T SX K).card ≤ 1 := by omega
    by_cases hK1 : K.card = 1
    · obtain ⟨w, hwK⟩ := Finset.card_eq_one.mp hK1
      have hnw : neighborsIn T SX {w} = neighborsIn T SX K := by rw [hwK]
      have hwX : w ∈ X := mem_of_deg_le_one_subtreeSpan hT hXne
        (hKsubSX (hwK ▸ Finset.mem_singleton_self w)) (hnw ▸ hle1)
      exact Finset.disjoint_left.mp hKdisjY (hwK ▸ Finset.mem_singleton_self w)
        (auxSetX_subset_auxSetY T S c a hwX)
    · have hKge2 : 2 ≤ K.card := by have := hKtree.nonempty.card_pos; omega
      -- A tree `T[K]` on `≥ 2` vertices has at least 2 leaves (by handshake lemma on `T[K]`)!
      let GK := T.induce (K : Set V)
      have hGK : GK.IsTree := hKtree.isTree hT
      have hsum : ∑ w : K, GK.degree w = 2 * GK.edgeFinset.card :=
        GK.sum_degrees_eq_twice_card_edges
      have hedge : GK.edgeFinset.card + 1 = Fintype.card K := hGK.card_edgeFinset
      have hcc := Fintype.card_coe K
      set L := Finset.univ.filter fun w : K ↦ GK.degree w = 1
      have hdeg_pos : ∀ w : K, 1 ≤ GK.degree w := by
        intro w
        have hne_oth : ∃ z : K, z ≠ w := by
          by_contra hall; push Not at hall
          have : Fintype.card K ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by rw [hall a, hall b]
          omega
        obtain ⟨z, hzw⟩ := hne_oth
        obtain ⟨p⟩ := hGK.connected w z
        cases p with
        | nil => exact absurd rfl hzw
        | @cons _ u _ hwu _ =>
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwu⟩
      have hL_ge2 : 2 ≤ L.card := by
        have hpt : ∀ w : K, 2 ≤ GK.degree w + if w ∈ L then 1 else 0 := by
          intro w
          have hdp := hdeg_pos w
          by_cases hwL : w ∈ L
          · simp [hwL]; omega
          · have hne1 : GK.degree w ≠ 1 :=
              fun h ↦ hwL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hwL]; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hpt w
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
        omega
      -- At most one leaf of `K` can be adjacent to the `≤ 1` vertex in `neighborsIn T SX K`!
      obtain ⟨w₁, hw₁L, w₂, hw₂L, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      have hno_ext : ∃ w : K, w ∈ L ∧ ∀ y ∈ neighborsIn T SX K, ¬ T.Adj w.1 y := by
        by_contra hall
        push Not at hall
        obtain ⟨y₁, hy₁N, hadj₁⟩ := hall w₁ hw₁L
        obtain ⟨y₂, hy₂N, hadj₂⟩ := hall w₂ hw₂L
        have hy_eq : y₁ = y₂ := by
          by_contra hne
          have hsub2 : ({y₁, y₂} : Finset V) ⊆ neighborsIn T SX K := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          have hc2 : ({y₁, y₂} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
          have := Finset.card_le_card hsub2; omega
        subst hy_eq
        -- `y₁ ∉ K` is adjacent to two distinct vertices `w₁.1 ≠ w₂.1` in the connected subtree `K`.
        have hy₁_notK : y₁ ∉ K := (mem_neighborsIn_iff.mp hy₁N).2.1
        have hKsubE : K ⊆ SX.erase y₁ := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hy₁_notK (h ▸ hz), hKsubSX hz⟩
        obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hKtree hKsubE
        obtain ⟨_, _, huniq⟩ := existsUnique_adj_of_mem_compSets_erase hT hSX
          (mem_neighborsIn_iff.mp hy₁N).1 hMm
        exact hne12 (Subtype.ext ((huniq w₁.1 ⟨hKM w₁.2, hadj₁.symm⟩).trans
          (huniq w₂.1 ⟨hKM w₂.2, hadj₂.symm⟩).symm))
      obtain ⟨w, hwL, hno⟩ := hno_ext
      -- Then `neighborsIn T SX {w.1} ⊆ neighborsIn T K {w.1}`, which has card `1`!
      have hsub_n : neighborsIn T SX {w.1} ⊆ neighborsIn T K {w.1} := by
        intro q hq
        obtain ⟨hqSX, hqne, z, hz, hadj⟩ := mem_neighborsIn_iff.mp hq
        rw [Finset.mem_singleton] at hz; subst hz
        have hqK : q ∈ K := by
          by_contra hqnotK
          exact hno q (mem_neighborsIn_iff.mpr ⟨hqSX, hqnotK, w.1, w.2, hadj⟩) hadj
        exact mem_neighborsIn_iff.mpr ⟨hqK, hqne, w.1, Finset.mem_singleton_self w.1, hadj⟩
      have hdeg1 : (neighborsIn T K {w.1}).card = 1 := by
        rw [← induce_degree_eq_card_neighborsIn]
        exact (Finset.mem_filter.mp hwL).2
      have hwX : w.1 ∈ X :=
        mem_of_deg_le_one_subtreeSpan hT hXne (hKsubSX w.2)
          (le_trans (Finset.card_le_card hsub_n) (by omega))
      exact Finset.disjoint_left.mp hKdisjY w.2 (auxSetX_subset_auxSetY T S c a hwX)
  -- Show `(neighborsIn T SX K).card ≤ 2`: if `≥ 3`, median of 3 neighbors lies in `K ∩ Y = ∅`!
  have hN_le2 : (neighborsIn T SX K).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (neighborsIn T SX K).card)
    set rest1 := (neighborsIn T SX K).erase y₁
    have hcard1 : rest1.card = (neighborsIn T SX K).card - 1 := Finset.card_erase_of_mem hy₁
    obtain ⟨y₂, hy₂, y₃, hy₃, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < rest1.card)
    have h12 : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₂).1.symm
    have h13 : y₁ ≠ y₃ := (Finset.mem_erase.mp hy₃).1.symm
    have hy₂N : y₂ ∈ neighborsIn T SX K := Finset.mem_of_mem_erase hy₂
    have hy₃N : y₃ ∈ neighborsIn T SX K := Finset.mem_of_mem_erase hy₃
    -- For any two distinct `a, b ∈ neighborsIn T SX K`, `openPath T hT a b ⊆ K`!
    have hopen_K : ∀ {p q : V}, p ∈ neighborsIn T SX K → q ∈ neighborsIn T SX K → p ≠ q →
        openPath T hT p q ⊆ K := by
      intro p q hpN hqN hpq
      obtain ⟨_, hpnotK, up, hupK, hadj_p⟩ := mem_neighborsIn_iff.mp hpN
      obtain ⟨_, hqnotK, uq, huqK, hadj_q⟩ := mem_neighborsIn_iff.mp hqN
      -- Concatenate `p ~ up` + `uniquePath up uq` (inside `K`) + `uq ~ q`: simple path!
      have hP_K : treePathVerts T hT up uq ⊆ K :=
        treePathVerts_subset_of_isSubtreeSet hT hKtree hupK huqK
      let pMid := hT.uniquePath up uq
      let wFull : T.Walk p q := Walk.cons hadj_p.symm (pMid.append (Walk.cons hadj_q Walk.nil))
      have hpath : wFull.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hp_in
          rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_append, List.mem_singleton] at hp_in
          rcases hp_in with h | h
          · exact hpnotK (hP_K ((mem_treePathVerts_iff hT).mpr h))
          · exact hpq h
        · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.nodup_append]
          refine ⟨(hT.uniquePath_isPath up uq).support_nodup, List.nodup_singleton q, ?_⟩
          intro z hz z' hz' heq
          rw [List.mem_singleton] at hz'; subst hz'; subst heq
          exact hqnotK (hP_K ((mem_treePathVerts_iff hT).mpr hz))
      have hup := hT.uniquePath_eq_of_isPath hpath
      intro z hz
      obtain ⟨hzS, hzp, hzq⟩ := (mem_openPath_iff hT).mp hz
      rw [← hup, Walk.support_cons, List.mem_cons] at hzS
      rcases hzS with rfl | hzS'
      · exact absurd rfl hzp
      · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_append, List.mem_singleton] at hzS'
        rcases hzS' with h | rfl
        · exact hP_K ((mem_treePathVerts_iff hT).mpr h)
        · exact absurd rfl hzq
    obtain ⟨m, hm12, hm13, hm23⟩ := exists_tree_median hT y₁ y₂ y₃
    have hmY : m ∈ Y :=
      isMedianClosed_iff.mp hYM y₁ (hNsubY hy₁) y₂ (hNsubY hy₂N) y₃ (hNsubY hy₃N) m hm12 hm13 hm23
    -- `m` cannot equal `y₁`, `y₂`, or `y₃`? Wait: if `m = y₁`, then `y₁ ∈ openPath y₂ y₃ ⊆ K`!
    by_cases hm1 : m = y₁
    · subst hm1
      have hmO : m ∈ openPath T hT y₂ y₃ :=
        (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hm23, h12, h13⟩
      exact Finset.disjoint_left.mp hKdisjY (hopen_K hy₂N hy₃N h23 hmO) hmY
    · by_cases hm2 : m = y₂
      · subst hm2
        have hmO : m ∈ openPath T hT y₁ y₃ :=
          (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hm13, h12.symm, h23⟩
        exact Finset.disjoint_left.mp hKdisjY (hopen_K hy₁ hy₃N h13 hmO) hmY
      · have hmO : m ∈ openPath T hT y₁ y₂ :=
          (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hm12, hm1, hm2⟩
        exact Finset.disjoint_left.mp hKdisjY (hopen_K hy₁ hy₂N h12 hmO) hmY
  -- Therefore `(neighborsIn T SX K).card = 2`: write `neighborsIn T SX K = {u, v}` with `u ≠ v`!
  have hN_eq2 : (neighborsIn T SX K).card = 2 := by omega
  obtain ⟨u, v, huv, hN_eq⟩ := Finset.card_eq_two.mp hN_eq2
  have huN : u ∈ neighborsIn T SX K := hN_eq ▸ Finset.mem_insert_self u {v}
  have hvN : v ∈ neighborsIn T SX K :=
    hN_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huY : u ∈ Y := hNsubY huN
  have hvY : v ∈ Y := hNsubY hvN
  -- Show `K = openPath T hT u v`!
  obtain ⟨_, hunotK, uu, huuK, hadj_u⟩ := mem_neighborsIn_iff.mp huN
  obtain ⟨_, hvnotK, uv, huvK, hadj_v⟩ := mem_neighborsIn_iff.mp hvN
  have hP_K : treePathVerts T hT uu uv ⊆ K :=
    treePathVerts_subset_of_isSubtreeSet hT hKtree huuK huvK
  have hopen_eq_P : openPath T hT u v = treePathVerts T hT uu uv := by
    let pMid := hT.uniquePath uu uv
    let wFull : T.Walk u v := Walk.cons hadj_u.symm (pMid.append (Walk.cons hadj_v Walk.nil))
    have hpath : wFull.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hu_in
        rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_append, List.mem_singleton] at hu_in
        rcases hu_in with h | h
        · exact hunotK (hP_K ((mem_treePathVerts_iff hT).mpr h))
        · exact huv h
      · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.nodup_append]
        refine ⟨(hT.uniquePath_isPath uu uv).support_nodup, List.nodup_singleton v, ?_⟩
        intro z hz z' hz' heq
        rw [List.mem_singleton] at hz'; subst hz'; subst heq
        exact hvnotK (hP_K ((mem_treePathVerts_iff hT).mpr hz))
    have hup := hT.uniquePath_eq_of_isPath hpath
    ext z
    rw [mem_openPath_iff hT, mem_treePathVerts_iff hT, ← hup, Walk.support_cons, List.mem_cons,
      Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨(rfl | h | rfl), hzu, hzv⟩
      · exact absurd rfl hzu
      · exact h
      · exact absurd rfl hzv
    · intro hzP
      exact ⟨Or.inr (Or.inl hzP), fun h ↦ hunotK (h ▸ hP_K ((mem_treePathVerts_iff hT).mpr hzP)),
        fun h ↦ hvnotK (h ▸ hP_K ((mem_treePathVerts_iff hT).mpr hzP))⟩
  have hK_eq_open : K = openPath T hT u v := by
    apply Finset.Subset.antisymm _ (hopen_eq_P.symm ▸ hP_K)
    -- If `K \ openPath u v` were nonempty, pick a component `K'` of `K \ openPath u v`:
    -- its ONLY neighbor in `SX` is a single vertex of `openPath u v` (since `u` and `v` have
    -- unique neighbors `uu, uv ∈ openPath u v` inside `K`!), giving a leaf of `SX` in `K' ⊆ K`!
    by_contra hnot
    rw [Finset.not_subset] at hnot
    obtain ⟨w₀, hw₀K, hw₀notO⟩ := hnot
    set P := openPath T hT u v
    have hPsubK : P ⊆ K := hopen_eq_P.symm ▸ hP_K
    have hPtree : IsSubtreeSet T P := by
      rw [hopen_eq_P]
      refine isSubtreeSet_of_path_convex hT ⟨uu, left_mem_treePathVerts hT uu uv⟩ ?_
      intro x hx y hy z hz
      have h1 := treePathVerts_eq_union_of_mem hT hx
      have h2 := treePathVerts_eq_union_of_mem hT hy
      have hsub := treePathVerts_subset_union hT x uu y hz
      rw [treePathVerts_symm hT x uu] at hsub
      rcases Finset.mem_union.mp hsub with h | h
      · rw [h1]; exact Finset.mem_union_left _ h
      · rw [h2]; exact Finset.mem_union_left _ h
    -- `K' = compOf T (K \ P) w₀` has `≤ 1` neighbor in `SX`.
    set K' := compOf T (K \ P) w₀
    have hw₀D : w₀ ∈ K \ P := Finset.mem_sdiff.mpr ⟨hw₀K, hw₀notO⟩
    have hK'tree : IsSubtreeSet T K' := isSubtreeSet_compOf hw₀D
    have hK'subK : K' ⊆ K := (compOf_subset w₀).trans Finset.sdiff_subset
    have hK'disjP : Disjoint K' P := Finset.disjoint_left.mpr fun z hz ↦
      (Finset.mem_sdiff.mp (compOf_subset w₀ hz)).2
    have hK'subSX : K' ⊆ SX := hK'subK.trans hKsubSX
    -- Every neighbor of `K'` in `SX` lies in `P` (not in `SX \ K` since `u, v` are only adjacent
    -- to `uu, uv ∈ P`, and not in `K \ P \ K'` since `K'` is a component of `K \ P`!).
    have hN'_sub_P : neighborsIn T SX K' ⊆ P := by
      intro q hq
      obtain ⟨hqSX, hqnotK', z, hzK', hadj⟩ := mem_neighborsIn_iff.mp hq
      by_cases hqK : q ∈ K
      · by_contra hqnotP
        have hqD : q ∈ K \ P := Finset.mem_sdiff.mpr ⟨hqK, hqnotP⟩
        have hq_in : q ∈ compOf T (K \ P) z :=
          mem_compOf_iff.mpr ⟨compOf_subset w₀ hzK', hqD, Adj.reachable hadj⟩
        rw [compOf_eq_of_mem hzK'] at hq_in
        exact hqnotK' hq_in
      · exfalso
        have hqN : q ∈ neighborsIn T SX K :=
          mem_neighborsIn_iff.mpr ⟨hqSX, hqK, z, hK'subK hzK', hadj⟩
        rw [hN_eq, Finset.mem_insert, Finset.mem_singleton] at hqN
        rcases hqN with hqu | hqv
        · -- `u` is adjacent to `z ∈ K' ⊆ K` AND to `uu ∈ P ⊆ K`, so `z = uu`!
          rw [hqu] at hadj
          have hKsubE : K ⊆ SX.erase u := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hunotK (h ▸ hx), hKsubSX hx⟩
          obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hKtree hKsubE
          obtain ⟨_, _, huniq⟩ :=
            existsUnique_adj_of_mem_compSets_erase hT hSX (mem_neighborsIn_iff.mp huN).1 hMm
          have hzeq : z = uu :=
            (huniq z ⟨hKM (hK'subK hzK'), hadj.symm⟩).trans (huniq uu ⟨hKM huuK, hadj_u.symm⟩).symm
          exact Finset.disjoint_left.mp hK'disjP hzK'
            (hzeq ▸ hopen_eq_P.symm ▸ left_mem_treePathVerts hT uu uv)
        · rw [hqv] at hadj
          have hKsubE : K ⊆ SX.erase v := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hvnotK (h ▸ hx), hKsubSX hx⟩
          obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hKtree hKsubE
          obtain ⟨_, _, huniq⟩ :=
            existsUnique_adj_of_mem_compSets_erase hT hSX (mem_neighborsIn_iff.mp hvN).1 hMm
          have hzeq : z = uv :=
            (huniq z ⟨hKM (hK'subK hzK'), hadj.symm⟩).trans (huniq uv ⟨hKM huvK, hadj_v.symm⟩).symm
          exact Finset.disjoint_left.mp hK'disjP hzK'
            (hzeq ▸ hopen_eq_P.symm ▸ right_mem_treePathVerts hT uu uv)
    -- `K'` has at most one neighbor in `P` (since `K'` and `P` are disjoint subtrees).
    have hN'_le1 : (neighborsIn T SX K').card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro p₁ p₂ hp₁ hp₂
      by_contra hne
      obtain ⟨_, _, z₁, hz₁, hadj₁⟩ := mem_neighborsIn_iff.mp hp₁
      obtain ⟨_, _, z₂, hz₂, hadj₂⟩ := mem_neighborsIn_iff.mp hp₂
      have hp₁P := hN'_sub_P hp₁
      have hp₂P := hN'_sub_P hp₂
      -- Two edges `(z₁, p₁)` and `(z₂, p₂)` between disjoint subtrees `K'` and `P` form a cycle!
      have hpath1 : (hT.uniquePath z₁ z₂).support.toFinset ⊆ K' := fun q hq ↦
        treePathVerts_subset_of_isSubtreeSet hT hK'tree hz₁ hz₂
          ((mem_treePathVerts_iff hT).mpr (List.mem_toFinset.mp hq))
      have hP_sub : treePathVerts T hT p₁ p₂ ⊆ P :=
        treePathVerts_subset_of_isSubtreeSet hT hPtree hp₁P hp₂P
      have hp₁_notK' : p₁ ∉ K' := (mem_neighborsIn_iff.mp hp₁).2.1
      -- Path `p₁ ~ z₁ -> z₂ ~ p₂` has all internal vertices in `K'`, so it equals `uniquePath`.
      let wMid := hT.uniquePath z₁ z₂
      let wFull : T.Walk p₁ p₂ := Walk.cons hadj₁.symm (wMid.append (Walk.cons hadj₂ Walk.nil))
      have hpath : wFull.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro h1
          rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_append, List.mem_singleton] at h1
          rcases h1 with h | h
          · exact hp₁_notK' (hpath1 (List.mem_toFinset.mpr h))
          · exact hne h
        · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.nodup_append]
          refine ⟨(hT.uniquePath_isPath z₁ z₂).support_nodup, List.nodup_singleton p₂, ?_⟩
          intro q hq q' hq' heq
          rw [List.mem_singleton] at hq'; subst hq'; subst heq
          exact (mem_neighborsIn_iff.mp hp₂).2.1 (hpath1 (List.mem_toFinset.mpr hq))
      have hup := hT.uniquePath_eq_of_isPath hpath
      have hz₁_in_P : z₁ ∈ P := hP_sub (by
        rw [mem_treePathVerts_iff hT, ← hup, Walk.support_cons, Walk.support_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ wMid.start_mem_support))
      exact Finset.disjoint_left.mp hK'disjP hz₁ hz₁_in_P
    -- Now `K'` has `≤ 1` neighbor in `SX`, so just as above, `K'` contains a vertex in `X ⊆ Y`!
    by_cases hK'1 : K'.card = 1
    · obtain ⟨w, hwK'⟩ := Finset.card_eq_one.mp hK'1
      have hnw : neighborsIn T SX {w} = neighborsIn T SX K' := by rw [hwK']
      have hwX : w ∈ X := mem_of_deg_le_one_subtreeSpan hT hXne
        (hK'subSX (hwK' ▸ Finset.mem_singleton_self w)) (hnw ▸ hN'_le1)
      exact Finset.disjoint_left.mp hKdisjY (hK'subK (hwK' ▸ Finset.mem_singleton_self w))
        (auxSetX_subset_auxSetY T S c a hwX)
    · have hK'ge2 : 2 ≤ K'.card := by have := hK'tree.nonempty.card_pos; omega
      let GK' := T.induce (K' : Set V)
      have hGK' : GK'.IsTree := hK'tree.isTree hT
      have hsum : ∑ w : K', GK'.degree w = 2 * GK'.edgeFinset.card :=
        GK'.sum_degrees_eq_twice_card_edges
      have hedge : GK'.edgeFinset.card + 1 = Fintype.card K' := hGK'.card_edgeFinset
      have hcc := Fintype.card_coe K'
      set L' := Finset.univ.filter fun w : K' ↦ GK'.degree w = 1
      have hdeg_pos : ∀ w : K', 1 ≤ GK'.degree w := by
        intro w
        have hne_oth : ∃ z : K', z ≠ w := by
          by_contra hall; push Not at hall
          have : Fintype.card K' ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by rw [hall a, hall b]
          omega
        obtain ⟨z, hzw⟩ := hne_oth
        obtain ⟨p⟩ := hGK'.connected w z
        cases p with
        | nil => exact absurd rfl hzw
        | @cons _ u _ hwu _ =>
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwu⟩
      have hL'_ge2 : 2 ≤ L'.card := by
        have hpt : ∀ w : K', 2 ≤ GK'.degree w + if w ∈ L' then 1 else 0 := by
          intro w
          have hdp := hdeg_pos w
          by_cases hwL : w ∈ L'
          · simp [hwL]; omega
          · have hne1 : GK'.degree w ≠ 1 :=
              fun h ↦ hwL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hwL]; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hpt w
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
        omega
      obtain ⟨w₁, hw₁L, w₂, hw₂L, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < L'.card)
      have hno_ext : ∃ w : K', w ∈ L' ∧ ∀ y ∈ neighborsIn T SX K', ¬ T.Adj w.1 y := by
        by_contra hall; push Not at hall
        obtain ⟨y₁, hy₁N, hadj₁⟩ := hall w₁ hw₁L
        obtain ⟨y₂, hy₂N, hadj₂⟩ := hall w₂ hw₂L
        have hy_eq : y₁ = y₂ := Finset.card_le_one_iff.mp hN'_le1 hy₁N hy₂N
        subst hy_eq
        have hK'subE : K' ⊆ SX.erase y₁ := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun h ↦ (mem_neighborsIn_iff.mp hy₁N).2.1 (h ▸ hz), hK'subSX hz⟩
        obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hK'tree hK'subE
        obtain ⟨_, _, huniq⟩ := existsUnique_adj_of_mem_compSets_erase hT hSX
          (mem_neighborsIn_iff.mp hy₁N).1 hMm
        exact hne12 (Subtype.ext ((huniq w₁.1 ⟨hKM w₁.2, hadj₁.symm⟩).trans
          (huniq w₂.1 ⟨hKM w₂.2, hadj₂.symm⟩).symm))
      obtain ⟨w, hwL, hno⟩ := hno_ext
      have hsub_n : neighborsIn T SX {w.1} ⊆ neighborsIn T K' {w.1} := by
        intro q hq
        obtain ⟨hqSX, hqne, z, hz, hadj⟩ := mem_neighborsIn_iff.mp hq
        rw [Finset.mem_singleton] at hz; subst hz
        have hqK' : q ∈ K' := by
          by_contra hqnotK'
          exact hno q (mem_neighborsIn_iff.mpr ⟨hqSX, hqnotK', w.1, w.2, hadj⟩) hadj
        exact mem_neighborsIn_iff.mpr ⟨hqK', hqne, w.1, Finset.mem_singleton_self w.1, hadj⟩
      have hdeg1 : (neighborsIn T K' {w.1}).card = 1 := by
        rw [← induce_degree_eq_card_neighborsIn]
        exact (Finset.mem_filter.mp hwL).2
      have hwX : w.1 ∈ X :=
        mem_of_deg_le_one_subtreeSpan hT hXne (hK'subSX w.2)
          (le_trans (Finset.card_le_card hsub_n) (by omega))
      exact Finset.disjoint_left.mp hKdisjY (hK'subK w.2) (auxSetX_subset_auxSetY T S c a hwX)
  refine ⟨u, huY, v, hvY, huv, hK_eq_open, ?_, hN_eq⟩
  refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huY, hvY⟩,
    huv, hK_eq_open ▸ hKtree.nonempty, by rwa [← hK_eq_open]⟩, hK_eq_open.symm⟩

end AuxTreeCostAndHeavyGroup

end Papers.arxiv_2504_17887
