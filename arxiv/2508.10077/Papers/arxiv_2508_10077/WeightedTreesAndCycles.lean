module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.Defs
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Tree Medians, Weighted Cycles, and Quadratic Subtree Bounds

Formalizes the weighted-graph preliminaries and algebraic bounds from Section 3 of
`arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with bounded faces" by Peter
Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under standard Lean axioms.

## Main declarations

- **Graph isomorphism transfer**:
  `weightedDist_congr`, `weightedTotalDist_congr`, `isWeightedMedian_congr`.
- **Branch weights and weighted tree medians (Kariv–Hakimi)**:
  `branchWeight`, `branchWeight_nonneg`, `branchWeight_le_iff`,
  `IsTree.branchWeight_eq_sup_bridgeReachSet`, `IsTree.branchWeight_le_iff_bridgeReachSet`,
  `IsTree.isWeightedMedian_iff_branchWeight_le_half`,
  `IsTree.exists_isWeightedMedian_branchWeight_le_half`.
- **Weighted total distance and median-type bounds on cycles (Dankelmann)**:
  `weightedTotalDist_cycleGraph_even`, `weightedTotalDist_cycleGraph_even_eq_iff`,
  `weightedTotalDist_cycleGraph_odd`, `weightedTotalDist_cycleGraph_odd_eq_iff`,
  `weightedTotalDist_le_of_iso_cycleGraph_even`, `weightedTotalDist_eq_of_iso_cycleGraph_even_iff`,
  `weightedTotalDist_le_of_iso_cycleGraph_odd`, `weightedTotalDist_eq_of_iso_cycleGraph_odd_iff`,
  `exists_weightedDist_le_cycleGraph`, `exists_weightedDist_le_of_iso_cycleGraph`.
- **Algebraic case bounds for weighted face decomposition**:
  `sum_halfSq_le_case1`, `sum_halfSq_le_two_parts`, `sum_halfSq_le_two_parts_real`,
  `case2_convex_quadratic_bound`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Graph Isomorphism Transfer for Weighted Distances -/

section WeightedIso

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Graph isomorphisms preserve `weightedDist`. -/
theorem weightedDist_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → ℝ) (v : V) :
    weightedDist G (c ∘ e) v = weightedDist H c (e v) := by
  rw [weightedDist_def, weightedDist_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun w ↦ ?_
  change c (e w) * (G.dist v w : ℝ) = c (e w) * (H.dist (e v) (e w) : ℝ)
  rw [e.dist_eq]

/-- Graph isomorphisms preserve `weightedTotalDist`. -/
theorem weightedTotalDist_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → ℝ) :
    weightedTotalDist G (c ∘ e) = weightedTotalDist H c := by
  have h2 : 2 * weightedTotalDist G (c ∘ e) = 2 * weightedTotalDist H c := by
    rw [two_mul_weightedTotalDist_eq_double_sum, two_mul_weightedTotalDist_eq_double_sum]
    refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_
    change c (e x) * c (e y) * (G.dist x y : ℝ) = c (e x) * c (e y) * (H.dist (e x) (e y) : ℝ)
    rw [e.dist_eq]
  linarith

/-- Graph isomorphisms preserve `IsWeightedMedian`. -/
theorem isWeightedMedian_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W → ℝ) (v : V) :
    IsWeightedMedian G (c ∘ e) v ↔ IsWeightedMedian H c (e v) := by
  rw [isWeightedMedian_def, isWeightedMedian_def, weightedDist_congr e c v]
  exact ⟨fun h w ↦ by simpa [weightedDist_congr e c (e.symm w)] using h (e.symm w),
    fun h w ↦ (weightedDist_congr e c w).symm ▸ h (e w)⟩

end WeightedIso

/-! ### Branch Weight and Weighted Tree Medians -/

section BranchWeightAndTreeMedian

variable {V : Type*} [Fintype V]

/-- For a finite graph `T`, vertex weight function `c : V → ℝ`, and vertex `v : V`, the
branch weight `branchWeight T c v` is the maximum total weight of any connected component of
`T - v` (and `0` if `T - v` is empty). -/
@[expose] noncomputable def branchWeight (T : SimpleGraph V) (c : V → ℝ) (v : V) : ℝ :=
  sSup (insert (0 : ℝ)
    (Set.range fun C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent ↦
      ∑ x ∈ (Set.toFinite (Subtype.val '' C.supp)).toFinset, c x))

/-- Definitional expansion of `branchWeight`. -/
theorem branchWeight_def (T : SimpleGraph V) (c : V → ℝ) (v : V) :
    branchWeight T c v = sSup (insert (0 : ℝ)
      (Set.range fun C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent ↦
        ∑ x ∈ (Set.toFinite (Subtype.val '' C.supp)).toFinset, c x)) :=
  rfl

/-- Every branch weight is nonnegative. -/
@[simp]
theorem branchWeight_nonneg (T : SimpleGraph V) (c : V → ℝ) (v : V) :
    0 ≤ branchWeight T c v := by
  have : Finite (T.induce ({v}ᶜ : Set V)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  exact le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert 0 _)

/-- Each connected component of `T - v` has weight at most `branchWeight T c v`. -/
theorem sum_supp_le_branchWeight (T : SimpleGraph V) (c : V → ℝ) (v : V)
    (C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    (∑ x ∈ (Set.toFinite (Subtype.val '' C.supp)).toFinset, c x) ≤ branchWeight T c v := by
  have : Finite (T.induce ({v}ᶜ : Set V)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  exact le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert_of_mem 0 ⟨C, rfl⟩)

/-- For `0 ≤ M`, `branchWeight T c v ≤ M` iff every connected component of `T - v` has weight at
most `M`. -/
theorem branchWeight_le_iff {T : SimpleGraph V} {c : V → ℝ} {v : V} {M : ℝ} (hM : 0 ≤ M) :
    branchWeight T c v ≤ M ↔
      ∀ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (∑ x ∈ (Set.toFinite (Subtype.val '' C.supp)).toFinset, c x) ≤ M := by
  refine ⟨fun h C ↦ (sum_supp_le_branchWeight T c v C).trans h, fun h ↦ ?_⟩
  rw [branchWeight_def]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨C, rfl⟩)
  · exact hM
  · exact h C

/-- On a finite tree `T`, `branchWeight T c v` is the supremum of `c(T.bridgeReachSet y v)` over
neighbors `y` of `v` (together with `0`). -/
theorem IsTree.branchWeight_eq_sup_bridgeReachSet {T : SimpleGraph V} (hT : T.IsTree)
    (c : V → ℝ) (v : V) :
    branchWeight T c v = sSup (insert (0 : ℝ)
      (Set.range fun y : T.neighborSet v ↦
        ∑ x ∈ (Set.toFinite (T.bridgeReachSet y.1 v)).toFinset, c x)) := by
  rw [branchWeight_def]
  congr 2
  ext r
  simp only [Set.mem_range]
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v
  constructor
  · rintro ⟨C, rfl⟩
    have himg : Subtype.val '' C.supp = T.bridgeReachSet (e.symm C).1 v := by
      rw [← hT.image_val_supp_neighborSetEquivConnectedComponentCompl v (e.symm C),
        e.apply_symm_apply]
    have hfin : (Set.toFinite (Subtype.val '' C.supp)).toFinset =
        (Set.toFinite (T.bridgeReachSet (e.symm C).1 v)).toFinset := by
      ext x
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, himg]
    exact ⟨e.symm C, by rw [hfin]⟩
  · rintro ⟨y, rfl⟩
    have himg : Subtype.val '' (e y).supp = T.bridgeReachSet y.1 v :=
      hT.image_val_supp_neighborSetEquivConnectedComponentCompl v y
    have hfin : (Set.toFinite (Subtype.val '' (e y).supp)).toFinset =
        (Set.toFinite (T.bridgeReachSet y.1 v)).toFinset := by
      ext x
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, himg]
    exact ⟨e y, by rw [hfin]⟩

private lemma toFinset_bridgeReachSet_eq_edgeSide (G : SimpleGraph V) (x y : V) :
    (Set.toFinite (G.bridgeReachSet x y)).toFinset = G.edgeSide x y := by
  ext z
  rw [Set.Finite.mem_toFinset, mem_bridgeReachSet, mem_edgeSide]

/-- On a finite tree `T`, for `0 ≤ M`, `branchWeight T c v ≤ M` iff every neighbor branch
`T.bridgeReachSet y v` has total weight at most `M`. -/
theorem IsTree.branchWeight_le_iff_bridgeReachSet {T : SimpleGraph V} (hT : T.IsTree)
    {c : V → ℝ} {v : V} {M : ℝ} (hM : 0 ≤ M) :
    branchWeight T c v ≤ M ↔
      ∀ y : V, T.Adj v y →
        (∑ x ∈ (Set.toFinite (T.bridgeReachSet y v)).toFinset, c x) ≤ M := by
  rw [IsTree.branchWeight_eq_sup_bridgeReachSet hT]
  constructor
  · intro h y hvy
    have : Finite (T.neighborSet v) := Subtype.finite
    have hbdd : BddAbove (insert (0 : ℝ) (Set.range fun y : T.neighborSet v ↦
        ∑ x ∈ (Set.toFinite (T.bridgeReachSet y.1 v)).toFinset, c x)) :=
      ((Set.finite_range _).insert 0).bddAbove
    exact (le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨⟨y, hvy⟩, rfl⟩)).trans h
  · intro h
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨y, rfl⟩)
    · exact hM
    · exact h y.1 y.2

/-- Each neighbor branch `T.edgeSide y v` in a finite tree has weight at most
`branchWeight T c v`. -/
theorem IsTree.sum_edgeSide_le_branchWeight {T : SimpleGraph V} (hT : T.IsTree) (c : V → ℝ)
    {v y : V} (hvy : T.Adj v y) :
    ∑ x ∈ T.edgeSide y v, c x ≤ branchWeight T c v := by
  rw [← toFinset_bridgeReachSet_eq_edgeSide]
  exact (IsTree.branchWeight_le_iff_bridgeReachSet hT
    (branchWeight_nonneg T c v)).mp le_rfl y hvy

/-- Edge-crossing balance identity for weighted distances in a finite tree: moving across an edge
`u ~ v` changes `weightedDist T c` by `(∑ x, c x) - 2 * ∑ x ∈ T.edgeSide v u, c x`. -/
theorem IsTree.weightedDist_sub_weightedDist_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    (c : V → ℝ) {u v : V} (huv : T.Adj u v) :
    weightedDist T c v - weightedDist T c u =
      (∑ x : V, c x) - 2 * ∑ x ∈ T.edgeSide v u, c x := by
  classical
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
  have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hsplit : ∀ f : V → ℝ,
      (∑ x : V, f x) = (∑ x ∈ T.edgeSide u v, f x) + ∑ x ∈ T.edgeSide v u, f x := fun f ↦ by
    rw [← Finset.sum_union hbr.disjoint_edgeSide,
      ← hbr.compl_edgeSide hT.connected.preconnected, Finset.union_compl]
  have hduv : ∀ x ∈ T.edgeSide u v, (T.dist v x : ℝ) = (T.dist u x : ℝ) + 1 := fun x hx ↦ by
    have hx' : x ∈ T.bridgeReachSet u v := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hx
    have hdist := hbr.dist_eq_add_one_add_of_adj huv hx' (T.self_mem_bridgeReachSet v u)
    rw [SimpleGraph.dist_self, add_zero, dist_comm (u := x) (v := v),
      dist_comm (u := x) (v := u)] at hdist
    exact_mod_cast hdist
  have hdvu : ∀ x ∈ T.edgeSide v u, (T.dist u x : ℝ) = (T.dist v x : ℝ) + 1 := fun x hx ↦ by
    have hx' : x ∈ T.bridgeReachSet v u := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hx
    have hdist := hbr'.dist_eq_add_one_add_of_adj huv.symm hx' (T.self_mem_bridgeReachSet u v)
    rw [SimpleGraph.dist_self, add_zero, dist_comm (u := x) (v := u),
      dist_comm (u := x) (v := v)] at hdist
    exact_mod_cast hdist
  have hv_eq : weightedDist T c v =
      (∑ x ∈ T.edgeSide u v, c x * (T.dist u x : ℝ)) + (∑ x ∈ T.edgeSide u v, c x) +
        ∑ x ∈ T.edgeSide v u, c x * (T.dist v x : ℝ) := by
    rw [weightedDist_def, hsplit (fun x ↦ c x * (T.dist v x : ℝ))]
    have hleft : ∑ x ∈ T.edgeSide u v, c x * (T.dist v x : ℝ) =
        (∑ x ∈ T.edgeSide u v, c x * (T.dist u x : ℝ)) + ∑ x ∈ T.edgeSide u v, c x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hduv x hx, mul_add, mul_one]
    rw [hleft]
  have hu_eq : weightedDist T c u =
      (∑ x ∈ T.edgeSide u v, c x * (T.dist u x : ℝ)) +
        ((∑ x ∈ T.edgeSide v u, c x * (T.dist v x : ℝ)) + ∑ x ∈ T.edgeSide v u, c x) := by
    rw [weightedDist_def, hsplit (fun x ↦ c x * (T.dist u x : ℝ))]
    have hright : ∑ x ∈ T.edgeSide v u, c x * (T.dist u x : ℝ) =
        (∑ x ∈ T.edgeSide v u, c x * (T.dist v x : ℝ)) + ∑ x ∈ T.edgeSide v u, c x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hdvu x hx, mul_add, mul_one]
    rw [hright]
  rw [hv_eq, hu_eq, hsplit c]; ring

/-- Kariv–Hakimi characterization of weighted tree medians: a vertex `v` in a finite tree `T`
with nonnegative vertex weights `c` is a `c`-median vertex iff `branchWeight T c v ≤ N / 2`, where
`N = ∑ x, c x`. -/
theorem IsTree.isWeightedMedian_iff_branchWeight_le_half {T : SimpleGraph V} (hT : T.IsTree)
    {c : V → ℝ} (hc : ∀ x : V, 0 ≤ c x) (v : V) :
    IsWeightedMedian T c v ↔ branchWeight T c v ≤ (∑ x : V, c x) / 2 := by
  have hN_nonneg : 0 ≤ (∑ x : V, c x) / 2 :=
    div_nonneg (Finset.sum_nonneg fun x _ ↦ hc x) (by norm_num)
  constructor
  · intro hv
    rw [IsTree.branchWeight_le_iff_bridgeReachSet hT hN_nonneg]
    intro y hvy
    rw [toFinset_bridgeReachSet_eq_edgeSide]
    linarith [IsTree.weightedDist_sub_weightedDist_of_adj hT c hvy, hv y]
  · intro hbw w
    by_cases hvw : w = v
    · subst hvw; exact le_rfl
    · have hw_compl : w ∈ ({v}ᶜ : Set V) := hvw
      rw [← hT.biUnion_bridgeReachSet_neighborSet v] at hw_compl
      simp only [Set.mem_iUnion, mem_neighborSet] at hw_compl
      obtain ⟨y, hvy, hyw⟩ := hw_compl
      have hdesc : ∀ d : ℕ, ∀ u : V, T.dist v u = d → u ∈ T.bridgeReachSet y v →
          weightedDist T c v ≤ weightedDist T c u := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro u hdu hyu
          have huv_ne : u ≠ v := fun h ↦
            (hT.isBridge_of_adj hvy).notMem_bridgeReachSet_swap (h ▸ hyu)
          obtain ⟨p, hp⟩ := (hT.connected u v).exists_walk_length_eq_dist
          cases p with
          | nil => exact absurd rfl huv_ne
          | @cons _ a _ hau q =>
            have hda : T.dist v a + 1 = d := by
              have hle : T.dist a v ≤ q.length := T.dist_le q
              have htri : T.dist u v ≤ T.dist u a + T.dist a v :=
                hT.connected.dist_triangle
              have h1 : T.dist u a = 1 := T.dist_eq_one_iff_adj.mpr hau
              have hca : T.dist a v = T.dist v a := SimpleGraph.dist_comm
              have hcu : T.dist u v = T.dist v u := SimpleGraph.dist_comm
              simp only [Walk.length_cons] at hp
              omega
            have ha_le : weightedDist T c v ≤ weightedDist T c a := by
              by_cases hav : a = v
              · rw [hav]
              · have hedge : s(u, a) ≠ s(y, v) := fun heq ↦ by
                  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hav h
                  · exact huv_ne h
                exact ih (T.dist v a) (by omega) a rfl ((hau.mem_bridgeReachSet_iff hedge).mp hyu)
            have hsub : T.edgeSide u a ⊆ T.edgeSide y v := by
              by_cases hav : a = v
              · rw [hav]
                by_cases huy : u = y
                · subst huy; exact Finset.Subset.rfl
                · have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet v
                    (i := ⟨u, hav ▸ hau.symm⟩) (j := ⟨y, hvy⟩)
                    (fun h ↦ huy (congrArg Subtype.val h))
                  exact absurd hyu (Set.disjoint_left.mp hdisj (T.self_mem_bridgeReachSet u v))
              · intro z hz
                rw [← Finset.mem_coe, coe_edgeSide_eq_bridgeReachSet] at hz ⊢
                have hbr := hT.isBridge_of_adj hau.symm
                have hv_aw : v ∈ T.bridgeReachSet a u := by
                  by_contra hnot
                  have hv_ua : v ∈ T.bridgeReachSet u a :=
                    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).mpr hnot
                  have hd := hbr.dist_eq_add_one_add_of_adj hau.symm
                    (T.self_mem_bridgeReachSet a u) hv_ua
                  rw [SimpleGraph.dist_self, zero_add] at hd
                  have hcav : T.dist a v = T.dist v a := SimpleGraph.dist_comm
                  have hcuv : T.dist u v = T.dist v u := SimpleGraph.dist_comm
                  omega
                have hdz := (hT.isBridge_of_adj hau).dist_eq_add_one_add_of_adj hau hz hv_aw
                have hdyu : 1 + T.dist y u = T.dist v u := by
                  have hsec := (hT.bridgeReachSet_eq_sector hvy).symm ▸ hyu
                  rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq,
                    T.dist_eq_one_iff_adj.mpr hvy] at hsec
                  exact hsec
                have htri1 : T.dist y z ≤ T.dist y u + T.dist u z := hT.connected.dist_triangle
                have htri2 : T.dist v z ≤ T.dist v y + T.dist y z := hT.connected.dist_triangle
                have hvy1 : T.dist v y = 1 := T.dist_eq_one_iff_adj.mpr hvy
                have hz_sec : z ∈ hT.sector v y := by
                  rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, hvy1]
                  have hczv : T.dist z v = T.dist v z := SimpleGraph.dist_comm
                  have hczu : T.dist z u = T.dist u z := SimpleGraph.dist_comm
                  have hcav : T.dist a v = T.dist v a := SimpleGraph.dist_comm
                  omega
                exact (hT.bridgeReachSet_eq_sector hvy).symm ▸ hz_sec
            have hsum_le : ∑ x ∈ T.edgeSide u a, c x ≤ ∑ x ∈ T.edgeSide y v, c x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hc x
            have hbw_le := (IsTree.sum_edgeSide_le_branchWeight hT c hvy).trans hbw
            have hdiff := IsTree.weightedDist_sub_weightedDist_of_adj hT c hau.symm
            linarith
      exact hdesc (T.dist v w) w rfl hyw

/-- Every finite tree with nonnegative vertex weights has a vertex whose branch weight is at most
half the total weight. -/
theorem IsTree.exists_isWeightedMedian_branchWeight_le_half {T : SimpleGraph V} (hT : T.IsTree)
    {c : V → ℝ} (hc : ∀ x : V, 0 ≤ c x) :
    ∃ v : V, branchWeight T c v ≤ (∑ x : V, c x) / 2 := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v, hv⟩ := exists_isWeightedMedian T c
  exact ⟨v, (IsTree.isWeightedMedian_iff_branchWeight_le_half hT hc v).mp hv⟩

end BranchWeightAndTreeMedian

/-! ### Weighted Cycle Total Distance and Median Bounds -/

section WeightedCycles

private def halfArc (n : ℕ) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ (x - k).val < n / 2

private lemma mem_halfArc_iff {n : ℕ} {k x : Fin n} :
    x ∈ halfArc n k ↔ (x - k).val < n / 2 := by
  simp [halfArc]

private lemma card_halfArc (n : ℕ) [NeZero n] (k : Fin n) :
    (halfArc n k).card = n / 2 := by
  have hsub : (halfArc n k).card = (Finset.univ.filter fun t : Fin n ↦ t.val < n / 2).card := by
    refine Finset.card_bij (fun x _ ↦ x - k) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      fun t ht ↦ ⟨t + k, ?_, add_sub_cancel_right t k⟩
    · simpa [mem_halfArc_iff] using hx
    · simpa [mem_halfArc_iff] using ht
  rw [hsub]
  let f : Fin (n / 2) → Fin n := Fin.castLE (Nat.div_le_self n 2)
  have himg : Finset.univ.image f = Finset.univ.filter (fun t : Fin n ↦ t.val < n / 2) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun ht ↦ ⟨⟨t.val, ht⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]

private lemma card_filter_mem_halfArc {n : ℕ} [NeZero n] (x : Fin n) :
    (Finset.univ.filter fun k ↦ x ∈ halfArc n k).card = n / 2 := by
  have hbij : (Finset.univ.filter fun k : Fin n ↦ x ∈ halfArc n k).card = (halfArc n 0).card := by
    refine Finset.card_bij (fun k _ ↦ x - k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      fun t ht ↦ ⟨x - t, ?_, by abel⟩
    · simpa [mem_halfArc_iff] using hk
    · simpa [mem_halfArc_iff] using ht
  exact hbij.trans (card_halfArc n 0)

private lemma card_halfArc_cut (n : ℕ) [NeZero n] (x y : Fin n) :
    (Finset.univ.filter fun k ↦ x ∈ halfArc n k ∧ y ∉ halfArc n k).card =
      (cycleGraph n).dist x y := by
  rw [dist_cycleGraph, cycleDist_def]
  have heq : (Finset.univ.filter fun k : Fin n ↦ x ∈ halfArc n k ∧ y ∉ halfArc n k).card =
      (Finset.univ.filter fun t : Fin n ↦ t.val < n / 2 ∧ n / 2 ≤ ((y - x) + t).val).card := by
    refine Finset.card_bij (fun k _ ↦ x - k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      fun t ht ↦ ⟨x - t, ?_, by abel⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_halfArc_iff, not_lt] at hk ⊢
      rwa [show (y - x) + (x - k) = y - k by abel]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_halfArc_iff, not_lt] at ht ⊢
      rwa [show x - (x - t) = t by abel, show y - (x - t) = (y - x) + t by abel]
  rw [heq]
  set d := (y - x).val
  have hd_lt : d < n := (y - x).isLt
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hyx : y - x = 0 := Fin.ext hd0
    have hemp : (Finset.univ.filter fun t : Fin n ↦
        t.val < n / 2 ∧ n / 2 ≤ ((y - x) + t).val) = ∅ := by
      ext t; simp [hyx]
    rw [hemp, Finset.card_empty, hd0, min_eq_left (Nat.zero_le _)]
  · have hxy_val : (x - y).val = n - d := by
      have hne0 : y - x ≠ 0 := fun h ↦ by have := congrArg Fin.val h; change d = 0 at this; omega
      rw [show x - y = -(y - x) by abel, Fin.val_neg]; simp [hne0, d]
    rw [hxy_val]
    rcases le_or_gt d (n / 2) with hd_le | hd_gt
    · have hbij : (Finset.univ.filter fun t : Fin n ↦
          t.val < n / 2 ∧ n / 2 ≤ ((y - x) + t).val).card =
          (Finset.Ico (n / 2 - d) (n / 2)).card := by
        refine Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          fun j hj ↦ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
            Fin.val_add] at ht ⊢
          rw [Nat.mod_eq_of_lt (by omega : d + t.val < n)] at ht
          exact ⟨by omega, ht.1⟩
        · simp only [Finset.mem_Ico] at hj
          refine ⟨⟨j, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_add]
          rw [Nat.mod_eq_of_lt (by omega : d + j < n)]
          exact ⟨hj.2, by omega⟩
      rw [hbij, Nat.card_Ico]; omega
    · have hbij : (Finset.univ.filter fun t : Fin n ↦
          t.val < n / 2 ∧ n / 2 ≤ ((y - x) + t).val).card = (Finset.range (n - d)).card := by
        refine Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          fun j hj ↦ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
            Fin.val_add] at ht ⊢
          by_contra hge; push Not at hge
          rw [show d + t.val = n + (t.val - (n - d)) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at ht
          omega
        · simp only [Finset.mem_range] at hj
          refine ⟨⟨j, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_add]
          rw [Nat.mod_eq_of_lt (by omega : d + j < n)]
          exact ⟨by omega, by omega⟩
      rw [hbij, Finset.card_range]; omega

private lemma halfArc_shift_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c : Fin n → ℝ) (k : Fin n) :
    (∑ x ∈ halfArc n k, c x) + c (k + ⟨n / 2, by omega⟩) =
      c k + ∑ x ∈ halfArc n (k + 1), c x := by
  have hnot1 : k + ⟨n / 2, by omega⟩ ∉ halfArc n k := by simp [mem_halfArc_iff]
  have h1_val : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have h1_ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [h1_val, Fin.val_zero] at this; omega
  have hnot2 : k ∉ halfArc n (k + 1) := by
    rw [mem_halfArc_iff, show k - (k + 1) = (-1 : Fin n) by abel, Fin.val_neg,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1_ne0, h1_val]
    omega
  have hins : insert (k + ⟨n / 2, by omega⟩) (halfArc n k) = insert k (halfArc n (k + 1)) := by
    ext x
    simp only [Finset.mem_insert, mem_halfArc_iff, show x - (k + 1) = (x - k) - 1 by abel]
    constructor
    · rintro (rfl | hx)
      · rw [add_sub_cancel_left]
        have hne0 : (⟨n / 2, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        right; rw [Fin.val_sub_one_of_ne_zero hne0]; dsimp; omega
      · by_cases hx0 : x - k = 0
        · exact Or.inl (sub_eq_zero.mp hx0)
        · exact Or.inr (by rw [Fin.val_sub_one_of_ne_zero hx0]; omega)
    · rintro (rfl | hx)
      · exact Or.inr (by simp; omega)
      · by_cases hx0 : x - k = 0
        · exact Or.inr (by simp [sub_eq_zero.mp hx0]; omega)
        · rw [Fin.val_sub_one_of_ne_zero hx0] at hx
          by_cases htop : (x - k).val = n / 2
          · exact Or.inl (eq_add_of_sub_eq' (Fin.ext htop))
          · exact Or.inr (by omega)
  rw [add_comm (∑ x ∈ halfArc n k, c x), ← Finset.sum_insert hnot1, hins, Finset.sum_insert hnot2]

private lemma two_mul_weightedTotalDist_cycleGraph_eq_sum {n : ℕ} [NeZero n] (c : Fin n → ℝ) :
    2 * weightedTotalDist (cycleGraph n) c =
      ∑ k : Fin n, (∑ x ∈ halfArc n k, c x) * ((∑ x : Fin n, c x) - ∑ x ∈ halfArc n k, c x) := by
  rw [two_mul_weightedTotalDist_eq_double_sum]
  have h1 : ∀ x y : Fin n, c x * c y * ((cycleGraph n).dist x y : ℝ) =
      ∑ k : Fin n, if x ∈ halfArc n k ∧ y ∉ halfArc n k then c x * c y else 0 := fun x y ↦ by
    rw [← card_halfArc_cut n x y, Finset.sum_ite]; simp [mul_comm]
  simp_rw [h1]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← eq_sub_of_add_eq (Finset.sum_compl_add_sum (halfArc n k) c), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ x : Fin n,
      (∑ y : Fin n, if x ∈ halfArc n k ∧ y ∉ halfArc n k then c x * c y else 0) =
        if x ∈ halfArc n k then ∑ y ∈ (halfArc n k)ᶜ, c x * c y else 0 := fun x ↦ by
    by_cases hx : x ∈ halfArc n k
    · simp only [hx, true_and, ↓reduceIte, ← Finset.sum_filter]
      congr 1; ext y; simp
    · simp [hx]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_halfArc_sum (n : ℕ) [NeZero n] (c : Fin n → ℝ) :
    ∑ k : Fin n, ∑ x ∈ halfArc n k, c x = ((n / 2 : ℕ) : ℝ) * ∑ x : Fin n, c x := by
  have h1 : ∀ k : Fin n, ∑ x ∈ halfArc n k, c x =
      ∑ x : Fin n, if x ∈ halfArc n k then c x else 0 := fun k ↦ by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n,
      (∑ k : Fin n, if x ∈ halfArc n k then c x else 0) = ((n / 2 : ℕ) : ℝ) * c x := fun x ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_mem_halfArc x, nsmul_eq_mul]
  simp_rw [h2, ← Finset.mul_sum]

private lemma cycleGraph_even_gap_identity {n : ℕ} [NeZero n] (c : Fin n → ℝ) :
    (n : ℝ) * (∑ x : Fin n, c x) ^ 2 - 8 * weightedTotalDist (cycleGraph n) c =
      ∑ k : Fin n, ((∑ x : Fin n, c x) - 2 * ∑ x ∈ halfArc n k, c x) ^ 2 := by
  set N := ∑ x : Fin n, c x
  set S : Fin n → ℝ := fun k ↦ ∑ x ∈ halfArc n k, c x
  have hsq : ∑ k : Fin n, (N - 2 * S k) ^ 2 = ∑ k : Fin n, (N ^ 2 - 4 * (S k * (N - S k))) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← two_mul_weightedTotalDist_cycleGraph_eq_sum c]
  ring

/-- Weighted total distance of `cycleGraph n` (`n ≥ 3`, `Even n`) is at most `n * N² / 8`. -/
theorem weightedTotalDist_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (c : Fin n → ℝ) :
    weightedTotalDist (cycleGraph n) c ≤ (n : ℝ) * (∑ x : Fin n, c x) ^ 2 / 8 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := heven
  have hnonneg : 0 ≤ ∑ k : Fin (m + m),
      ((∑ x : Fin (m + m), c x) - 2 * ∑ x ∈ halfArc (m + m) k, c x) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [← cycleGraph_even_gap_identity c] at hnonneg
  linarith

/-- Equality holds in `weightedTotalDist_cycleGraph_even` iff antipodal vertices have equal
weights. -/
theorem weightedTotalDist_cycleGraph_even_eq_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n)
    (c : Fin n → ℝ) :
    weightedTotalDist (cycleGraph n) c = (n : ℝ) * (∑ x : Fin n, c x) ^ 2 / 8 ↔
      ∀ i : Fin n, c i = c (cycleAntipodeIso n i) := by
  set N := ∑ x : Fin n, c x
  set S : Fin n → ℝ := fun k ↦ ∑ x ∈ halfArc n k, c x
  have hgap : weightedTotalDist (cycleGraph n) c = (n : ℝ) * N ^ 2 / 8 ↔
      ∀ k : Fin n, S k = N / 2 := by
    have h1 : weightedTotalDist (cycleGraph n) c = (n : ℝ) * N ^ 2 / 8 ↔
        (n : ℝ) * N ^ 2 - 8 * weightedTotalDist (cycleGraph n) c = 0 :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h1, cycleGraph_even_gap_identity c,
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)]
    exact ⟨fun h k ↦ by linarith [sq_eq_zero_iff.mp (h k (Finset.mem_univ k))],
      fun h k _ ↦ sq_eq_zero_iff.mpr (by linarith [h k])⟩
  rw [hgap]
  have hanti_eq : ∀ i : Fin n, cycleAntipodeIso n i = i + ⟨n / 2, by omega⟩ := fun i ↦ by
    rw [cycleAntipodeIso_apply]; congr 1
    exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : n / 2 < n)])
  constructor
  · intro h i
    have hshift := halfArc_shift_sum (by omega : 2 ≤ n) c i
    have hi := h i; have hi1 := h (i + 1)
    rw [hanti_eq i]; linarith
  · intro h k
    have hconst_step : ∀ j : Fin n, S (j + 1) = S j := fun j ↦ by
      have hshift := halfArc_shift_sum (by omega : 2 ≤ n) c j
      have hj := h j
      rw [hanti_eq j] at hj; linarith
    have hconst_nat : ∀ t : ℕ, S (Fin.ofNat n t) = S 0 := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : Fin.ofNat n (t + 1) = Fin.ofNat n t + 1 := by
          ext; simp [Fin.val_add, Nat.add_mod]
        rw [hstep, hconst_step, ih]
    have hconst : ∀ j : Fin n, S j = S 0 := fun j ↦ by simpa using hconst_nat j.val
    have hsum : ∑ j : Fin n, S j = (n : ℝ) * S 0 := by
      simp [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [sum_halfArc_sum n c] at hsum
    rcases heven with ⟨m, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [show (m + m) / 2 = m by omega] at hsum
    push_cast at hsum
    rw [hconst k]
    linarith [mul_left_cancel₀ hm_pos.ne' (by linarith : (m : ℝ) * (2 * S 0) = (m : ℝ) * N)]

private lemma cycleGraph_odd_gap_identity {m : ℕ} (c : Fin (2 * m + 1) → ℝ) :
    ((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1) * (∑ x, c x) ^ 2 -
        8 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * weightedTotalDist (cycleGraph (2 * m + 1)) c =
      4 * ∑ k : Fin (2 * m + 1), (((2 * m + 1 : ℕ) : ℝ) * (∑ x ∈ halfArc (2 * m + 1) k, c x) -
        (m : ℝ) * (∑ x, c x)) ^ 2 := by
  set N := ∑ x : Fin (2 * m + 1), c x
  set S : Fin (2 * m + 1) → ℝ := fun k ↦ ∑ x ∈ halfArc (2 * m + 1) k, c x
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hsumS : ∑ k : Fin (2 * m + 1), S k = (m : ℝ) * N := by
    simpa [hdiv] using sum_halfArc_sum (2 * m + 1) c
  have hS_sq : ∑ k : Fin (2 * m + 1), S k * (N - S k) =
      (m : ℝ) * N ^ 2 - ∑ k : Fin (2 * m + 1), S k ^ 2 := by
    have hexp : ∑ k : Fin (2 * m + 1), S k * (N - S k) =
        ∑ k : Fin (2 * m + 1), (N * S k - S k ^ 2) := Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumS]; ring
  have hW : 2 * weightedTotalDist (cycleGraph (2 * m + 1)) c =
      (m : ℝ) * N ^ 2 - ∑ k : Fin (2 * m + 1), S k ^ 2 :=
    (two_mul_weightedTotalDist_cycleGraph_eq_sum c).trans hS_sq
  have hrhs : ∑ k : Fin (2 * m + 1), ((2 * (m : ℝ) + 1) * S k - (m : ℝ) * N) ^ 2 =
      (2 * (m : ℝ) + 1) ^ 2 * ∑ k : Fin (2 * m + 1), S k ^ 2 -
        (2 * (m : ℝ) + 1) * (m : ℝ) ^ 2 * N ^ 2 := by
    have hexp : ∑ k : Fin (2 * m + 1), ((2 * (m : ℝ) + 1) * S k - (m : ℝ) * N) ^ 2 =
        ∑ k : Fin (2 * m + 1), ((2 * (m : ℝ) + 1) ^ 2 * S k ^ 2 -
          2 * (2 * (m : ℝ) + 1) * (m : ℝ) * N * S k + ((m : ℝ) * N) ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsumS, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  change _ = 4 * ∑ k : Fin (2 * m + 1), (((2 * m + 1 : ℕ) : ℝ) * S k - (m : ℝ) * N) ^ 2
  push_cast at hrhs ⊢
  rw [hrhs, show 8 * (2 * (m : ℝ) + 1) ^ 2 * weightedTotalDist (cycleGraph (2 * m + 1)) c =
    4 * (2 * (m : ℝ) + 1) ^ 2 * (2 * weightedTotalDist (cycleGraph (2 * m + 1)) c) by ring, hW]
  ring

/-- Weighted total distance of `cycleGraph n` (`n ≥ 3`, `Odd n`) is at most
`(n² - 1) * N² / (8n)`. -/
theorem weightedTotalDist_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (c : Fin n → ℝ) :
    weightedTotalDist (cycleGraph n) c ≤
      ((n : ℝ) ^ 2 - 1) * (∑ x : Fin n, c x) ^ 2 / (8 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨m, rfl⟩ := hodd
  have hnonneg : 0 ≤ 4 * ∑ k : Fin (2 * m + 1), (((2 * m + 1 : ℕ) : ℝ) *
      (∑ x ∈ halfArc (2 * m + 1) k, c x) - (m : ℝ) * (∑ x, c x)) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  rw [← cycleGraph_odd_gap_identity c] at hnonneg
  rw [le_div_iff₀ (by positivity)]
  have hm_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := hn_pos
  nlinarith

/-- Equality holds in `weightedTotalDist_cycleGraph_odd` iff all vertices have equal weights. -/
theorem weightedTotalDist_cycleGraph_odd_eq_iff {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (c : Fin n → ℝ) :
    weightedTotalDist (cycleGraph n) c =
        ((n : ℝ) ^ 2 - 1) * (∑ x : Fin n, c x) ^ 2 / (8 * (n : ℝ)) ↔
      ∀ i j : Fin n, c i = c j := by
  obtain ⟨m, rfl⟩ := hodd
  set N := ∑ x : Fin (2 * m + 1), c x
  set S : Fin (2 * m + 1) → ℝ := fun k ↦ ∑ x ∈ halfArc (2 * m + 1) k, c x
  have hn_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  have hiff_S : weightedTotalDist (cycleGraph (2 * m + 1)) c =
        (((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1) * N ^ 2 / (8 * ((2 * m + 1 : ℕ) : ℝ)) ↔
      ∀ k : Fin (2 * m + 1), ((2 * m + 1 : ℕ) : ℝ) * S k = (m : ℝ) * N := by
    have h1 : weightedTotalDist (cycleGraph (2 * m + 1)) c =
          (((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1) * N ^ 2 / (8 * ((2 * m + 1 : ℕ) : ℝ)) ↔
        ((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) ^ 2 - 1) * N ^ 2 -
          8 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * weightedTotalDist (cycleGraph (2 * m + 1)) c = 0 := by
      constructor
      · intro h
        have hmul := congrArg (8 * ((2 * m + 1 : ℕ) : ℝ) * ·) h
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        nlinarith [hmul]
      · intro h
        rw [eq_div_iff (by positivity)]
        nlinarith
    rw [h1, cycleGraph_odd_gap_identity c]
    have h4 : 4 * ∑ k : Fin (2 * m + 1), (((2 * m + 1 : ℕ) : ℝ) * S k - (m : ℝ) * N) ^ 2 = 0 ↔
        ∑ k : Fin (2 * m + 1), (((2 * m + 1 : ℕ) : ℝ) * S k - (m : ℝ) * N) ^ 2 = 0 :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h4, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)]
    exact ⟨fun h k ↦ by linarith [sq_eq_zero_iff.mp (h k (Finset.mem_univ k))],
      fun h k _ ↦ sq_eq_zero_iff.mpr (by linarith [h k])⟩
  rw [hiff_S]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  constructor
  · intro hS i j
    have hshift : ∀ k : Fin (2 * m + 1), c (k + ⟨m, by omega⟩) = c k := fun k ↦ by
      have hs := halfArc_shift_sum (by omega : 2 ≤ 2 * m + 1) c k
      have hSk : S (k + 1) = S k := mul_left_cancel₀ hn_pos.ne' ((hS (k + 1)).trans (hS k).symm)
      have hmid : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext hdiv
      rw [hmid] at hs; linarith
    have hpred : ∀ k : Fin (2 * m + 1), c (k - 1) = c k := fun k ↦ by
      have h2m : (⟨m, by omega⟩ : Fin (2 * m + 1)) + ⟨m, by omega⟩ = -1 := by
        ext
        have hm1 : (-1 : Fin (2 * m + 1)).val = 2 * m := by
          rw [Fin.val_neg, Fin.val_one' (2 * m + 1), Nat.mod_eq_of_lt (by omega)]; simp
        rw [Fin.val_add, hm1, Nat.mod_eq_of_lt (by omega : m + m < 2 * m + 1)]; omega
      rw [show k - 1 = k + ⟨m, by omega⟩ + ⟨m, by omega⟩ by rw [add_assoc, h2m, sub_eq_add_neg],
        hshift, hshift]
    have hsucc : ∀ k : Fin (2 * m + 1), c (k + 1) = c k := fun k ↦ by
      simpa using (hpred (k + 1)).symm
    have hzero : ∀ t : ℕ, c (Fin.ofNat (2 * m + 1) t) = c 0 := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : Fin.ofNat (2 * m + 1) (t + 1) = Fin.ofNat (2 * m + 1) t + 1 := by
          ext; simp [Fin.val_add, Nat.add_mod]
        rw [hstep, hsucc, ih]
    have hi : c i = c 0 := by simpa using hzero i.val
    have hj : c j = c 0 := by simpa using hzero j.val
    exact hi.trans hj.symm
  · intro hconst k
    let a := c 0
    have hc_eq : ∀ x : Fin (2 * m + 1), c x = a := fun x ↦ hconst x 0
    have hN : N = ((2 * m + 1 : ℕ) : ℝ) * a := by simp [N, hc_eq, Finset.sum_const, nsmul_eq_mul]
    have hSk : S k = (m : ℝ) * a := by
      have hc : (halfArc (2 * m + 1) k).card = m := by simpa [hdiv] using card_halfArc (2 * m + 1) k
      simp [S, hc_eq, Finset.sum_const, hc, nsmul_eq_mul]
    rw [hN, hSk]; ring

private lemma dist_cycleGraph_eq_half_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n)
    (i j : Fin n) :
    (cycleGraph n).dist i j = n / 2 ↔ j = cycleAntipodeIso n i := by
  constructor
  · intro h
    rw [dist_cycleGraph, cycleDist_def] at h
    have hij : i ≠ j := by rintro rfl; simp at h; omega
    have hsum : (j - i).val + (i - j).val = n := by
      have hne0 : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
      rw [show i - j = -(j - i) by abel, Fin.val_neg]; simp [hne0]
    obtain ⟨m, rfl⟩ := heven
    rw [show (m + m) / 2 = m by omega] at h
    rw [cycleAntipodeIso_apply]
    apply eq_add_of_sub_eq'
    ext; dsimp
    rw [show (m + m) / 2 = m by omega, Nat.mod_eq_of_lt (by omega : m < m + m)]
    omega
  · rintro rfl
    exact dist_cycleGraph_cycleAntipodeIso i

/-- Weighted total distance of a graph isomorphic to `cycleGraph n` (`Even n`). -/
theorem weightedTotalDist_le_of_iso_cycleGraph_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (e : G ≃g cycleGraph n) (c : V → ℝ) :
    weightedTotalDist G c ≤ (n : ℝ) * (∑ x : V, c x) ^ 2 / 8 := by
  have hcongr := weightedTotalDist_congr e (c ∘ e.symm)
  rw [show (c ∘ e.symm) ∘ e = c by ext x; simp] at hcongr
  have hsum : ∑ i : Fin n, (c ∘ e.symm) i = ∑ x : V, c x :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hcongr, ← hsum]
  exact weightedTotalDist_cycleGraph_even hn heven (c ∘ e.symm)

/-- Equality holds in `weightedTotalDist_le_of_iso_cycleGraph_even` iff antipodal vertices (at
distance `n / 2`) have equal weights. -/
theorem weightedTotalDist_eq_of_iso_cycleGraph_even_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (e : G ≃g cycleGraph n)
    (c : V → ℝ) :
    weightedTotalDist G c = (n : ℝ) * (∑ x : V, c x) ^ 2 / 8 ↔
      ∀ u v : V, G.dist u v = n / 2 → c u = c v := by
  have : NeZero n := ⟨by omega⟩
  have hcongr := weightedTotalDist_congr e (c ∘ e.symm)
  rw [show (c ∘ e.symm) ∘ e = c by ext x; simp] at hcongr
  have hsum : ∑ i : Fin n, (c ∘ e.symm) i = ∑ x : V, c x :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hcongr, ← hsum, weightedTotalDist_cycleGraph_even_eq_iff hn heven (c ∘ e.symm)]
  constructor
  · intro h u v huv
    have hev := (dist_cycleGraph_eq_half_iff hn heven (e u) (e v)).mp
      (by simpa [e.dist_eq] using huv)
    have hcu := h (e u)
    rw [← hev] at hcu
    simpa using hcu
  · intro h i
    refine h (e.symm i) (e.symm (cycleAntipodeIso n i)) ?_
    rw [← e.dist_eq, e.apply_symm_apply, e.apply_symm_apply]
    exact dist_cycleGraph_cycleAntipodeIso i

/-- Weighted total distance of a graph isomorphic to `cycleGraph n` (`Odd n`). -/
theorem weightedTotalDist_le_of_iso_cycleGraph_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (e : G ≃g cycleGraph n) (c : V → ℝ) :
    weightedTotalDist G c ≤ ((n : ℝ) ^ 2 - 1) * (∑ x : V, c x) ^ 2 / (8 * (n : ℝ)) := by
  have hcongr := weightedTotalDist_congr e (c ∘ e.symm)
  rw [show (c ∘ e.symm) ∘ e = c by ext x; simp] at hcongr
  have hsum : ∑ i : Fin n, (c ∘ e.symm) i = ∑ x : V, c x :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hcongr, ← hsum]
  exact weightedTotalDist_cycleGraph_odd hn hodd (c ∘ e.symm)

/-- Equality holds in `weightedTotalDist_le_of_iso_cycleGraph_odd` iff all vertices have equal
weights. -/
theorem weightedTotalDist_eq_of_iso_cycleGraph_odd_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (e : G ≃g cycleGraph n)
    (c : V → ℝ) :
    weightedTotalDist G c = ((n : ℝ) ^ 2 - 1) * (∑ x : V, c x) ^ 2 / (8 * (n : ℝ)) ↔
      ∀ u v : V, c u = c v := by
  have hcongr := weightedTotalDist_congr e (c ∘ e.symm)
  rw [show (c ∘ e.symm) ∘ e = c by ext x; simp] at hcongr
  have hsum : ∑ i : Fin n, (c ∘ e.symm) i = ∑ x : V, c x :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hcongr, ← hsum, weightedTotalDist_cycleGraph_odd_eq_iff hn hodd (c ∘ e.symm)]
  exact ⟨fun h u v ↦ by simpa using h (e u) (e v), fun h i j ↦ h (e.symm i) (e.symm j)⟩

/-- Every cycle graph of order `n ≥ 3` with nonnegative weights `c` has a vertex with weighted
distance at most `nN / 4` (even `n`) or `(n² - 1)N / (4n)` (odd `n`). -/
theorem exists_weightedDist_le_of_iso_cycleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 3 ≤ n) (e : G ≃g cycleGraph n) {c : V → ℝ} (hc : ∀ x : V, 0 ≤ c x) :
    ∃ v : V, weightedDist G c v ≤
      if Even n then (n : ℝ) * (∑ x : V, c x) / 4
      else ((n : ℝ) ^ 2 - 1) * (∑ x : V, c x) / (4 * (n : ℝ)) := by
  set N := ∑ x : V, c x
  let v₀ : V := e.symm ⟨0, by omega⟩
  have : Nonempty V := ⟨v₀⟩
  by_cases hN0 : N = 0
  · have hc0 : ∀ x : V, c x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hc y).mp hN0 x (Finset.mem_univ x)
    refine ⟨v₀, ?_⟩
    rw [show weightedDist G c v₀ = 0 by simp [weightedDist_def, hc0]]
    split_ifs <;> simp [N, hN0]
  · obtain ⟨v, hv⟩ := exists_isWeightedMedian G c
    refine ⟨v, ?_⟩
    by_contra hgt; push Not at hgt
    set B := if Even n then (n : ℝ) * N / 4 else ((n : ℝ) ^ 2 - 1) * N / (4 * (n : ℝ))
    have hlt_all : ∀ w : V, B < weightedDist G c w := fun w ↦ lt_of_lt_of_le hgt (hv w)
    have hex_pos : ∃ w₀ : V, 0 < c w₀ := by
      by_contra hno; push Not at hno
      exact hN0 (Finset.sum_eq_zero fun w _ ↦ le_antisymm (hno w) (hc w))
    obtain ⟨w₀, hw₀⟩ := hex_pos
    have hsum_lt : ∑ w : V, c w * B < ∑ w : V, c w * weightedDist G c w :=
      Finset.sum_lt_sum (fun w _ ↦ mul_le_mul_of_nonneg_left (hlt_all w).le (hc w))
        ⟨w₀, Finset.mem_univ w₀, mul_lt_mul_of_pos_left (hlt_all w₀) hw₀⟩
    rw [← Finset.sum_mul, ← two_mul_weightedTotalDist_eq] at hsum_lt
    have hbound : 2 * weightedTotalDist G c ≤ N * B := by
      rcases Nat.even_or_odd n with heven | hodd
      · have hle := weightedTotalDist_le_of_iso_cycleGraph_even hn heven e c
        have hB : B = (n : ℝ) * N / 4 := ite_eq_left_iff.mpr fun h ↦ absurd heven h
        rw [hB]; linarith
      · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        have hle := weightedTotalDist_le_of_iso_cycleGraph_odd hn hodd e c
        have hB : B = ((n : ℝ) ^ 2 - 1) * N / (4 * (n : ℝ)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        rw [hB]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hmul : N * (((n : ℝ) ^ 2 - 1) * N / (4 * (n : ℝ))) =
            2 * (((n : ℝ) ^ 2 - 1) * N ^ 2 / (8 * (n : ℝ))) := by field_simp; ring
        linarith
    linarith

/-- Specialization of `exists_weightedDist_le_of_iso_cycleGraph` to `cycleGraph n`. -/
theorem exists_weightedDist_le_cycleGraph {n : ℕ} (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ x : Fin n, 0 ≤ c x) :
    ∃ v : Fin n, weightedDist (cycleGraph n) c v ≤
      if Even n then (n : ℝ) * (∑ x : Fin n, c x) / 4
      else ((n : ℝ) ^ 2 - 1) * (∑ x : Fin n, c x) / (4 * (n : ℝ)) :=
  exists_weightedDist_le_of_iso_cycleGraph hn Iso.refl hc

end WeightedCycles

/-! ### Algebraic Helper Bounds for Weighted Face Decomposition -/

section AlgebraicBounds

private lemma sq_add_one_le_four_mul_halfSq (x : ℕ) :
    (x + 1) ^ 2 ≤ 4 * ((x + 1) ^ 2 / 4) + 1 := by
  rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have : (t + t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    omega
  · have : (2 * t + 1 + 1) ^ 2 = 4 * (t + 1) ^ 2 := by ring
    omega

private lemma halfSq_add_le (a b : ℕ) :
    (a + 1) ^ 2 / 4 + (b + 1) ^ 2 / 4 ≤ (a + b + 1) ^ 2 / 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have ha_le := Nat.mul_div_le ((a + 1) ^ 2) 4
      have hb_le := Nat.mul_div_le ((b + 1) ^ 2) 4
      have hab_ge := sq_add_one_le_four_mul_halfSq (a + b)
      have hpoly : (a + 1) ^ 2 + (b + 1) ^ 2 + 1 ≤ (a + b + 1) ^ 2 := by nlinarith
      omega

private lemma sum_halfSq_le_sum {ι : Type*} (s : Finset ι) (p : ι → ℕ) :
    ∑ i ∈ s, (p i + 1) ^ 2 / 4 ≤ ((∑ i ∈ s, p i) + 1) ^ 2 / 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (Nat.add_le_add_left ih _).trans (halfSq_add_le (p a) (∑ i ∈ s, p i))

private lemma heron_three_parts_bound {a b c m : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = m) (ha2 : 2 * a ≤ m) (hb2 : 2 * b ≤ m) (hc2 : 2 * c ≤ m) :
    2 * ((a + 1) ^ 2 + (b + 1) ^ 2 + (c + 1) ^ 2) ≤ (m + 2) ^ 2 := by
  zify at hsum ha2 hb2 hc2 ⊢
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hdiff : 2 ≤ (a : ℤ) * (b + c - a) + b * (c + a - b) + c * (a + b - c) := by
    by_cases h1 : (b : ℤ) + c = a
    · nlinarith
    · by_cases h2 : (c : ℤ) + a = b
      · nlinarith
      · by_cases h3 : (a : ℤ) + b = c
        · nlinarith
        · have hx : 1 ≤ (b : ℤ) + c - a := by omega
          have hy : 1 ≤ (c : ℤ) + a - b := by omega
          have hz : 1 ≤ (a : ℤ) + b - c := by omega
          nlinarith
  nlinarith

private lemma eight_mul_sum_halfSq_le_pos {ι : Type*} :
    ∀ (N : ℕ) (s : Finset ι) (p : ι → ℕ) (m : ℕ),
      s.card ≤ N → (∀ i ∈ s, 0 < p i) → ∑ i ∈ s, p i = m → (∀ i ∈ s, 2 * p i ≤ m) →
      8 * ∑ i ∈ s, (p i + 1) ^ 2 / 4 ≤ (m + 2) ^ 2 := by
  classical
  intro N
  induction N with
  | zero =>
    intro s p m hcard _ _ _
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hs; simp
  | succ N ih =>
    intro s p m hcard hpos hsum hle
    rcases le_or_gt s.card 3 with hle3 | hgt3
    · have h03 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      rcases h03 with hc0 | hc1 | hc2 | hc3
      · have hs : s = ∅ := Finset.card_eq_zero.mp hc0; subst hs; simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        simp only [Finset.sum_singleton] at hsum
        have := hpos a (Finset.mem_singleton_self a)
        have := hle a (Finset.mem_singleton_self a)
        omega
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
        simp only [Finset.sum_pair hab] at hsum ⊢
        have := hle a (Finset.mem_insert_self a {b})
        have := hle b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have := Nat.mul_div_le ((p a + 1) ^ 2) 4
        have := Nat.mul_div_le ((p b + 1) ^ 2) 4
        nlinarith
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
        have hb_not : b ∉ ({c} : Finset ι) := by simp [hbc]
        have ha_not : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
        have hsum3 : p a + p b + p c = m := by
          rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton] at hsum
          omega
        have hheron := heron_three_parts_bound (hpos a (by simp)) (hpos b (by simp))
          (hpos c (by simp)) hsum3 (hle a (by simp)) (hle b (by simp)) (hle c (by simp))
        have := Nat.mul_div_le ((p a + 1) ^ 2) 4
        have := Nat.mul_div_le ((p b + 1) ^ 2) 4
        have := Nat.mul_div_le ((p c + 1) ^ 2) 4
        rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
        omega
    · have hex4 : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ 2 * (p u + p v) ≤ m := by
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        have hc1_eq : (s.erase i₁).card = s.card - 1 := Finset.card_erase_of_mem hi₁
        obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase i₁).card)
        have hc2_eq : ((s.erase i₁).erase i₂).card = (s.erase i₁).card - 1 :=
          Finset.card_erase_of_mem hi₂
        obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase i₁).erase i₂).card)
        have hc3_eq : (((s.erase i₁).erase i₂).erase i₃).card =
            ((s.erase i₁).erase i₂).card - 1 := Finset.card_erase_of_mem hi₃
        obtain ⟨i₄, hi₄⟩ := Finset.card_pos.mp
          (by omega : 0 < (((s.erase i₁).erase i₂).erase i₃).card)
        have hne12 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
        have hi₂s : i₂ ∈ s := Finset.mem_of_mem_erase hi₂
        have hne23 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃).1
        have hne13 : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₃)).1
        have hi₃s : i₃ ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃)
        have hne34 : i₄ ≠ i₃ := (Finset.mem_erase.mp hi₄).1
        have hne24 : i₄ ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₄)).1
        have hne14 : i₄ ≠ i₁ :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₄))).1
        have hi₄s : i₄ ∈ s :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₄))
        have hsub : ({i₁, i₂, i₃, i₄} : Finset ι) ⊆ s := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hsum4 : p i₁ + p i₂ + p i₃ + p i₄ ≤ m := by
          have hle_sub := Finset.sum_le_sum_of_subset hsub (f := p)
          have h3not : i₃ ∉ ({i₄} : Finset ι) := by simp [hne34.symm]
          have h2not : i₂ ∉ ({i₃, i₄} : Finset ι) := by simp [hne23.symm, hne24.symm]
          have h1not : i₁ ∉ ({i₂, i₃, i₄} : Finset ι) := by
            simp [hne12.symm, hne13.symm, hne14.symm]
          rw [Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_insert h3not,
            Finset.sum_singleton, hsum] at hle_sub
          omega
        by_cases h12 : 2 * (p i₁ + p i₂) ≤ m
        · exact ⟨i₁, hi₁, i₂, hi₂s, hne12.symm, h12⟩
        · exact ⟨i₃, hi₃s, i₄, hi₄s, hne34.symm, by omega⟩
      obtain ⟨u, hu, v, hv, huv, hmerge⟩ := hex4
      let s' := s.erase v
      let p' := Function.update p u (p u + p v)
      have hs'_card : s'.card ≤ N := by rw [Finset.card_erase_of_mem hv]; omega
      have hp'_pos : ∀ i ∈ s', 0 < p' i := fun i hi ↦ by
        by_cases hiu : i = u
        · subst hiu; simp only [p', Function.update_self]; have := hpos i hu; omega
        · simp only [p', Function.update_of_ne hiu]; exact hpos i (Finset.mem_of_mem_erase hi)
      have hu_s' : u ∈ s' := Finset.mem_erase.mpr ⟨huv, hu⟩
      have hsum_eq : ∑ i ∈ s', p' i = m := by
        rw [← Finset.add_sum_erase s' p' hu_s']
        have hrest : ∑ i ∈ s'.erase u, p' i = ∑ i ∈ s'.erase u, p i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        rw [hrest, show p' u = p u + p v from Function.update_self _ _ _]
        have h1 : p u + ∑ i ∈ s'.erase u, p i = ∑ i ∈ s', p i := Finset.add_sum_erase s' p hu_s'
        have h2 : p v + ∑ i ∈ s', p i = ∑ i ∈ s, p i := Finset.add_sum_erase s p hv
        omega
      have hle' : ∀ i ∈ s', 2 * p' i ≤ m := fun i hi ↦ by
        by_cases hiu : i = u
        · subst hiu; simpa [p', Function.update_self] using hmerge
        · simpa [p', Function.update_of_ne hiu] using hle i (Finset.mem_of_mem_erase hi)
      have hf_le : ∑ i ∈ s, (p i + 1) ^ 2 / 4 ≤ ∑ i ∈ s', (p' i + 1) ^ 2 / 4 := by
        rw [← Finset.add_sum_erase s (fun i ↦ (p i + 1) ^ 2 / 4) hv,
          ← Finset.add_sum_erase s' (fun i ↦ (p i + 1) ^ 2 / 4) hu_s',
          ← Finset.add_sum_erase s' (fun i ↦ (p' i + 1) ^ 2 / 4) hu_s']
        have hrest : ∑ i ∈ s'.erase u, (p' i + 1) ^ 2 / 4 =
            ∑ i ∈ s'.erase u, (p i + 1) ^ 2 / 4 := Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [p']; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest, show p' u = p u + p v from Function.update_self _ _ _]
        have := halfSq_add_le (p u) (p v)
        omega
      exact (Nat.mul_le_mul_left 8 hf_le).trans (ih s' p' m hs'_card hp'_pos hsum_eq hle')

/-- In the balanced case (`2 * p i ≤ n - k` for all `i`), the sum of `⌊(p i + 1)² / 4⌋` is at
most `(n - k + 2)² / 8`. -/
theorem sum_halfSq_le_case1 {k n : ℕ} (p : Fin k → ℕ) (hsum : ∑ i : Fin k, p i = n - k)
    (hle : ∀ i : Fin k, 2 * p i ≤ n - k) (hkn : k ≤ n) :
    (∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ)) ≤ ((n : ℝ) - (k : ℝ) + 2) ^ 2 / 8 := by
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < p i
  have hs_sub : s ⊆ Finset.univ := Finset.filter_subset _ _
  have hsum_s : ∑ i ∈ s, p i = n - k := by
    rw [← hsum]
    refine Finset.sum_subset hs_sub fun i _ hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    exact hi
  have hf_eq : ∑ i : Fin k, (p i + 1) ^ 2 / 4 = ∑ i ∈ s, (p i + 1) ^ 2 / 4 := by
    symm
    refine Finset.sum_subset hs_sub fun i _ hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    simp [hi]
  have hnat : 8 * ∑ i : Fin k, (p i + 1) ^ 2 / 4 ≤ (n - k + 2) ^ 2 := by
    rw [hf_eq]
    exact eight_mul_sum_halfSq_le_pos s.card s p (n - k) le_rfl
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) hsum_s (fun i _ ↦ hle i)
  have hreal : (8 : ℝ) * (∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ)) ≤
      (((n - k : ℕ) : ℝ) + 2) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at this
    exact this
  rw [Nat.cast_sub hkn] at hreal
  linarith

/-- For any partition `∑ i, p i = n - k`, separating out one part `p i₀` bounds the total sum of
`⌊(p i + 1)² / 4⌋` by `⌊(p i₀ + 1)² / 4⌋ + ⌊(n - k - p i₀ + 1)² / 4⌋`. -/
theorem sum_halfSq_le_two_parts {k n : ℕ} (p : Fin k → ℕ) (hsum : ∑ i : Fin k, p i = n - k)
    (i₀ : Fin k) :
    ∑ i : Fin k, (p i + 1) ^ 2 / 4 ≤
      (p i₀ + 1) ^ 2 / 4 + (n - k - p i₀ + 1) ^ 2 / 4 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  refine Nat.add_le_add_left ?_ _
  have hrest : ∑ i ∈ Finset.univ.erase i₀, p i = n - k - p i₀ := by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀); omega
  simpa [hrest] using sum_halfSq_le_sum (Finset.univ.erase i₀) p

/-- Real-valued consequence of `sum_halfSq_le_two_parts` without integer floors on the right-hand
side. -/
theorem sum_halfSq_le_two_parts_real {k n : ℕ} (p : Fin k → ℕ) (hsum : ∑ i : Fin k, p i = n - k)
    (i₀ : Fin k) :
    (∑ i : Fin k, (((p i + 1) ^ 2 / 4 : ℕ) : ℝ)) ≤
      ((p i₀ : ℝ) + 1) ^ 2 / 4 + (((n - k - p i₀ : ℕ) : ℝ) + 1) ^ 2 / 4 := by
  have hnat := (Nat.cast_le (α := ℝ)).mpr (sum_halfSq_le_two_parts p hsum i₀)
  push_cast at hnat
  have h1 : (4 : ℝ) * (((p i₀ + 1) ^ 2 / 4 : ℕ) : ℝ) ≤ ((p i₀ : ℝ) + 1) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_div_le ((p i₀ + 1) ^ 2) 4)
    push_cast at this; exact this
  have h2 : (4 : ℝ) * (((n - k - p i₀ + 1) ^ 2 / 4 : ℕ) : ℝ) ≤
      (((n - k - p i₀ : ℕ) : ℝ) + 1) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_div_le ((n - k - p i₀ + 1) ^ 2) 4)
    push_cast at this; exact this
  linarith

/-- Convex quadratic bound used in the large-component case (`2 * p₀ ≥ n - k + 1`). -/
theorem case2_convex_quadratic_bound {k n p₀ : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hp₀_lo : n - k + 1 ≤ 2 * p₀) (hp₀_hi : 2 * p₀ ≤ n - 2) (hp₀_le : p₀ ≤ n - k) :
    ((k ^ 2 / 4 : ℕ) : ℝ) + (p₀ : ℝ) / 2 +
        ((n - k - p₀ : ℕ) : ℝ) * ((k : ℝ) - 1) / 2 +
        ((p₀ : ℝ) + 1) ^ 2 / 4 + (((n - k - p₀ : ℕ) : ℝ) + 1) ^ 2 / 4 ≤
      ((n : ℝ) ^ 2 + 4 * (n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 4) / 8 := by
  have hk_sq : (4 : ℝ) * ((k ^ 2 / 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_div_le (k ^ 2) 4)
    push_cast at this; exact this
  rw [Nat.cast_sub hp₀_le, Nat.cast_sub hkn]
  have hloR : (n : ℝ) - (k : ℝ) + 1 ≤ 2 * (p₀ : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hp₀_lo; push_cast [hkn] at this; exact this
  have hhiR : 2 * (p₀ : ℝ) ≤ (n : ℝ) - 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hp₀_hi
    have hn2 : 2 ≤ n := by omega
    push_cast [hn2] at this; exact this
  let Q : ℝ := (k : ℝ) ^ 2 / 4 + (p₀ : ℝ) / 2 +
    ((n : ℝ) - (k : ℝ) - (p₀ : ℝ)) * ((k : ℝ) - 1) / 2 +
    ((p₀ : ℝ) + 1) ^ 2 / 4 + (((n : ℝ) - (k : ℝ) - (p₀ : ℝ)) + 1) ^ 2 / 4
  have hleQ : ((k ^ 2 / 4 : ℕ) : ℝ) + (p₀ : ℝ) / 2 +
      ((n : ℝ) - (k : ℝ) - (p₀ : ℝ)) * ((k : ℝ) - 1) / 2 +
      ((p₀ : ℝ) + 1) ^ 2 / 4 + (((n : ℝ) - (k : ℝ) - (p₀ : ℝ)) + 1) ^ 2 / 4 ≤ Q := by
    dsimp only [Q]; linarith [hk_sq]
  suffices hQ : 8 * Q - ((n : ℝ) ^ 2 + 4 * (n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 4) ≤ 0 by
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk4
  · push_cast at hloR ⊢
    have hp2 : 2 * (p₀ : ℝ) = (n : ℝ) - 2 := by linarith
    have hid : 8 * Q - ((n : ℝ) ^ 2 + 4 * (n : ℝ) + (3 : ℝ) ^ 2 - 4 * (3 : ℝ) + 4) =
        (2 * (p₀ : ℝ) - ((n : ℝ) - 2)) ^ 2 - 1 := by simp only [Q]; ring
    rw [hid, hp2]
    norm_num
  · have hk3_pos : (0 : ℝ) < (k : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      linarith
    set u : ℝ := 2 * (p₀ : ℝ) - ((n : ℝ) - (k : ℝ) + 1)
    set v : ℝ := (n : ℝ) - 2 - 2 * (p₀ : ℝ)
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have h2k5 : 0 ≤ 2 * (k : ℝ) - 5 := by linarith
    have hneg : 0 ≤ (2 * (k : ℝ) - 5) * v + ((k : ℝ) - 2) ^ 2 * u + ((k : ℝ) - 3) * u * v := by
      have hk3_nonneg : 0 ≤ (k : ℝ) - 3 := hk3_pos.le
      positivity
    have hid : ((k : ℝ) - 3) *
          (8 * Q - ((n : ℝ) ^ 2 + 4 * (n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 4)) =
        -((2 * (k : ℝ) - 5) * v + ((k : ℝ) - 2) ^ 2 * u + ((k : ℝ) - 3) * u * v) := by
      simp only [Q, u, v]; ring
    exact nonpos_of_mul_nonpos_right (by linarith) hk3_pos

end AlgebraicBounds

end Papers.arxiv_2508_10077
