module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import Papers.arxiv_2506_09767.CorePartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors

/-!
# Rooted Black-Subtree Weight Bounds and Low-Gray Classifications

Formalizes under standard Lean axioms the structural and weight foundations for rooted black
subtrees `T_v` (`v ∈ D`) in `C_{2ℓ}`-saturated graphs (`14 ≤ ℓ`): distance monotonicity along
subtrees, pendant-neighbor membership in `T_v`, `ε(v)` bounds, rooted downward black chains
`IsBlackChain`, classifications of subtrees with `g(T_v) ∈ {0, 1}`, lower bounds on `wt(v)`, and
the nonnegative natural-number excess decomposition of `β(T_v)`.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.IsBlackChain`,
  `Papers.arxiv_2506_09767.CoreSetup.exists_walk_of_isBlackChain`: rooted downward black chains
  and extraction of induced simple walks.
* `Papers.arxiv_2506_09767.CoreSetup.degree_eq_one_of_subtreeGray_eq_zero`,
  `Papers.arxiv_2506_09767.CoreSetup.subtreeGray_eq_zero_iff`,
  `Papers.arxiv_2506_09767.CoreSetup.isPathTree_of_subtreeGray_eq_one`,
  `Papers.arxiv_2506_09767.CoreSetup.grayDeg_eq_one_iff_of_subtreeGray_eq_one`: classification
  of subtrees `T_v` with `g(T_v) = 0` or `g(T_v) = 1`.
* `Papers.arxiv_2506_09767.CoreSetup.vertexExcessNat`,
  `Papers.arxiv_2506_09767.CoreSetup.treeBetaNat`,
  `Papers.arxiv_2506_09767.CoreSetup.vertexWeight_ge_degree_sub_eps`,
  `Papers.arxiv_2506_09767.CoreSetup.epsVal_mul_alpha_le_vertexWeight`,
  `Papers.arxiv_2506_09767.CoreSetup.treeBeta_eq_sum_sub_eps`,
  `Papers.arxiv_2506_09767.CoreSetup.treeBeta_eq_treeBetaNat_mul_alpha`: vertex-weight lower
  bounds, natural-number excess accounting, and compensated overweight summation formula.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2, Lemma 4.6 (`\label{lCv}`, lines 608–635): `subtreeGray_eq_zero_iff`,
  `degree_eq_one_of_subtreeGray_eq_zero`, `isPathTree_of_subtreeGray_eq_one`,
  `grayDeg_eq_one_iff_of_subtreeGray_eq_one`.
* Section 4.2, Lemma 4.7 (`\label{lCvSH}`, `\eqref{betaN}`, lines 645–684):
  `vertexWeight_ge_degree_sub_eps`, `epsVal_mul_alpha_le_vertexWeight`, `treeBeta_eq_sum_sub_eps`,
  `treeBeta_eq_treeBetaNat_mul_alpha`, `treeBeta_nonneg_of_two_le_degree`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Layer Steps, Degree Identities, and Pendant Children in `D` -/

/-- A `C_{2ℓ}`-saturated graph (`14 ≤ ℓ`) containing a vertex in `D` has at least `3`
vertices. -/
lemma card_ge_three_of_mem_setD (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    3 ≤ Fintype.card V :=
  card_ge_three_of_not_mem_core hℓ hG cs ⟨v, (cs.mem_remD.mp (cs.setD_subset_remD hv)).1⟩

/-- Every black child `x ∈ N_{T_v}(v)` lies one layer further from `roots` than `v`. -/
theorem distToRoots_of_mem_treeChildren (cs : CoreSetup ℓ G) {v x : V}
    (hx : x ∈ cs.treeChildren v) : cs.distToRoots x = cs.distToRoots v + 1 := by
  obtain ⟨hvD, hxD, hbp⟩ := cs.mem_treeChildren.mp hx
  obtain ⟨⟨_, hx2⟩, hxL⟩ := cs.mem_layerD_distToRoots_of_mem_setD hxD
  have hv_le := (cs.mem_layerD_distToRoots_of_mem_setD hvD).1.1
  by_cases hd1 : cs.distToRoots x = 1
  · obtain ⟨r, hr, hr_eq, _⟩ := cs.exists_blackParent_of_mem_layerD_one (by omega) (hd1 ▸ hxL)
    cases Option.some.inj (hr_eq.symm.trans hbp)
    rcases cs.mem_roots.mp hr with hB | hD0
    · exact absurd hB (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.1
    · exact absurd hD0 (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.2
  · obtain ⟨w, hwL, hw_eq, _⟩ := cs.exists_blackParent_of_mem_layerD_ge_two (by omega) hx2 hxL
    cases Option.some.inj (hw_eq.symm.trans hbp)
    have hdw := (cs.mem_layerD.mp hwL).2.2.2; omega

private lemma parentIter_succ_of_blackParent (cs : CoreSetup ℓ G) {x y : V}
    (hxy : cs.blackParent x = some y) :
    ∀ k : ℕ, cs.parentIter (k + 1) x = cs.parentIter k y := by
  intro k; induction k with
  | zero => simp [hxy]
  | succ k ih => rw [parentIter_succ, ih, ← parentIter_succ]

private lemma parentIter_succ_eq_none_of_blackParent_eq_none (cs : CoreSetup ℓ G) {z : V}
    (hz : cs.blackParent z = none) : ∀ t : ℕ, cs.parentIter (t + 1) z = none := by
  intro t; induction t with
  | zero => simp [hz]
  | succ t iht => rw [parentIter_succ, iht]; rfl

private lemma mem_setD_of_parentIter_eq_some (cs : CoreSetup ℓ G) {v y : V} (hvD : v ∈ cs.setD) :
    ∀ k : ℕ, cs.parentIter k y = some v → y ∈ cs.setD := by
  intro k hk; by_contra hyD
  by_cases hy0 : y ∈ cs.setD0
  · obtain ⟨m, hmM, hm_eq, _⟩ := cs.exists_blackParent_of_mem_setD0 hy0
    cases k with
    | zero =>
      rw [parentIter_zero] at hk; cases Option.some.inj hk
      exact (cs.mem_remD.mp (cs.setD_subset_remD hvD)).2.2.2 hy0
    | succ k' =>
      rw [cs.parentIter_succ_of_blackParent hm_eq] at hk
      have hm_none : cs.blackParent m = none := cs.blackParent_eq_none_iff.mpr
        ⟨fun h ↦ (cs.mem_setD0.mp h).1 hmM,
          fun h ↦ (cs.mem_remD.mp (cs.setD_subset_remD h)).1 hmM⟩
      cases k' with
      | zero =>
        rw [parentIter_zero] at hk; cases Option.some.inj hk
        exact (cs.mem_remD.mp (cs.setD_subset_remD hvD)).1 hmM
      | succ k'' =>
        rw [cs.parentIter_succ_eq_none_of_blackParent_eq_none hm_none k''] at hk; simp at hk
  · have hy_none := cs.blackParent_eq_none_iff.mpr ⟨hy0, hyD⟩
    cases k with
    | zero => rw [parentIter_zero] at hk; cases Option.some.inj hk; exact hyD hvD
    | succ k' =>
      rw [cs.parentIter_succ_eq_none_of_blackParent_eq_none hy_none k'] at hk; simp at hk

/-- Any vertex `x ∈ V(T_u)` distinct from `u` is a black child of some `p ∈ V(T_u)`. -/
lemma exists_parent_mem_subtreeVerts_of_ne (cs : CoreSetup ℓ G) {u x : V}
    (hx : x ∈ cs.subtreeVerts u) (hxu : x ≠ u) :
    ∃ p ∈ cs.subtreeVerts u, x ∈ cs.treeChildren p := by
  obtain ⟨huD, hxD, k, hk⟩ := cs.mem_subtreeVerts.mp hx
  cases k with
  | zero => rw [parentIter_zero] at hk; exact absurd (Option.some.inj hk) hxu
  | succ m =>
    have hx_ne : cs.blackParent x ≠ none := fun hn ↦ (cs.blackParent_eq_none_iff.mp hn).2 hxD
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hx_ne
    rw [cs.parentIter_succ_of_blackParent hp] at hk
    have hpD := cs.mem_setD_of_parentIter_eq_some huD m hk
    exact ⟨p, cs.mem_subtreeVerts.mpr ⟨huD, hpD, m, hk⟩, cs.mem_treeChildren.mpr ⟨hpD, hxD, hp⟩⟩

/-- Every vertex `x ∈ V(T_v)` satisfies `distToRoots v ≤ distToRoots x`. -/
theorem distToRoots_le_of_mem_subtreeVerts (cs : CoreSetup ℓ G) {v x : V}
    (hx : x ∈ cs.subtreeVerts v) : cs.distToRoots v ≤ cs.distToRoots x := by
  obtain ⟨hvD, hxD, k, hk⟩ := cs.mem_subtreeVerts.mp hx
  induction k generalizing x with
  | zero => rw [parentIter_zero] at hk; cases Option.some.inj hk; exact le_rfl
  | succ k ih =>
    have hx_ne : cs.blackParent x ≠ none := fun hn ↦ (cs.blackParent_eq_none_iff.mp hn).2 hxD
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hx_ne
    rw [cs.parentIter_succ_of_blackParent hy] at hk
    have hyD := cs.mem_setD_of_parentIter_eq_some hvD k hk
    have hdx := cs.distToRoots_of_mem_treeChildren (cs.mem_treeChildren.mpr ⟨hyD, hxD, hy⟩)
    have hle := ih (cs.mem_subtreeVerts.mpr ⟨hvD, hyD, k, hk⟩) hyD hk
    omega

/-- For `v ∈ D`, `V(T_v) = {v}` if and only if `v` has no black children. -/
theorem subtreeVerts_eq_singleton_iff (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    cs.subtreeVerts v = {v} ↔ cs.treeChildren v = ∅ := by
  obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion hv
  constructor
  · intro hs; rw [eq_empty_iff_forall_notMem]; intro x hx
    have hxv : x ∈ cs.subtreeVerts v := by
      rw [heq]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx,
        cs.self_mem_subtreeVerts (cs.mem_treeChildren.mp hx).2.1⟩)
    rw [hs, mem_singleton] at hxv
    have := cs.distToRoots_of_mem_treeChildren hx
    subst x; omega
  · intro hemp; rw [heq, hemp]; simp

/-- Every vertex `v ∈ D` has `1 ≤ deg_G(v)`. -/
theorem one_le_degree_of_mem_setD (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    1 ≤ G.degree v := by have := cs.degree_eq_of_mem_setD hv; omega

/-- For `v ∈ D`, `deg_G(v) = 1` if and only if `N_{T_v}(v) = ∅` and `g(v) = 0`. -/
theorem degree_eq_one_iff_of_mem_setD (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    G.degree v = 1 ↔ cs.treeChildren v = ∅ ∧ cs.grayDeg v = 0 := by
  rw [cs.degree_eq_of_mem_setD hv, ← card_eq_zero]; omega

/-- Every degree-one neighbor `w` of `v ∈ D` in a `C_{2ℓ}`-saturated graph (`14 ≤ ℓ`) is a
black child of `v` in `T_v`. -/
theorem mem_treeChildren_of_adj_degree_eq_one (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v w : V} (hv : v ∈ cs.setD)
    (hvw : G.Adj v w) (hw1 : G.degree w = 1) : w ∈ cs.treeChildren v := by
  have hw_iff := adj_iff_of_degree_eq_one hw1 hvw.symm
  have hv_rem := cs.mem_remD.mp (cs.setD_subset_remD hv)
  have hw_not_M : w ∉ cs.core := fun hwM ↦
    hv_rem.2.2.2 (cs.mem_setD0.mpr ⟨hv_rem.1, hv_rem.2.1, hv_rem.2.2.1, w, hwM, hvw⟩)
  have hw_not_A : w ∉ cs.setA := fun hwA ↦ by
    obtain ⟨_, _, m, hmM, hwm⟩ := cs.mem_setA.mp hwA
    exact hv_rem.1 (((hw_iff m).mp hwm) ▸ hmM)
  have hw_not_B : w ∉ cs.setB := fun hwB ↦ by
    have hcut := (cs.mem_setB.mp hwB).2; rw [degCutoff_apply] at hcut; omega
  have hw_not_D0 : w ∉ cs.setD0 := fun hw0 ↦ by
    have := cs.two_le_degree_of_mem_setD0 hw0; omega
  have hwD : w ∈ cs.setD := by
    have huniv : w ∈ cs.core ∪ cs.setA ∪ cs.setB ∪ cs.setD0 ∪ cs.setD := by
      rw [cs.univ_eq_partition hℓ hG]; exact mem_univ w
    simp only [mem_union] at huniv
    rcases huniv with (((h | h) | h) | h) | h
    · exact absurd h hw_not_M
    · exact absurd h hw_not_A
    · exact absurd h hw_not_B
    · exact absurd h hw_not_D0
    · exact h
  have hw_ne : cs.blackParent w ≠ none := fun hn ↦ (cs.blackParent_eq_none_iff.mp hn).2 hwD
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hw_ne
  exact cs.mem_treeChildren.mpr ⟨hv, hwD, ((hw_iff p).mp (cs.adj_of_blackParent_eq_some hp)) ▸ hp⟩

omit [DecidableEq V] in
/-- The neighbor finset of a degree-one vertex `x` adjacent to `y` is `{y}`. -/
lemma neighborFinset_eq_singleton_of_degree_eq_one {x y : V}
    (hx : G.degree x = 1) (hxy : G.Adj x y) : G.neighborFinset x = {y} := by
  ext z; rw [mem_neighborFinset, mem_singleton]; exact adj_iff_of_degree_eq_one hx hxy z

omit [DecidableEq V] in
/-- For every vertex `v`, `ε(v) ≤ 2`. -/
lemma epsVal_le_two (v : V) : epsVal G v ≤ 2 := by
  rw [epsVal_apply]; split_ifs <;> omega

omit [DecidableEq V] in
/-- If `2 ≤ deg_G(v)` and `v` has no degree-one neighbor, then `ε(v) = 1`. -/
lemma epsVal_eq_one_of_no_pendant {v : V}
    (hv2 : 2 ≤ G.degree v) (hpend : ∀ w : V, G.Adj v w → G.degree w ≠ 1) :
    epsVal G v = 1 := by
  have hd1 : G.degree v ≠ 1 := by omega
  rw [epsVal_apply]; split_ifs with h1 h2
  · exact absurd h1 hd1
  · rfl
  · exact absurd ⟨hv2, hpend⟩ h2

omit [DecidableEq V] in
/-- If `2 ≤ deg_G(v)` and `v` has a degree-one neighbor, then `ε(v) = 2`. -/
lemma epsVal_eq_two_of_not_no_pendant {v : V}
    (hv2 : 2 ≤ G.degree v) (hpend : ¬ ∀ w : V, G.Adj v w → G.degree w ≠ 1) :
    epsVal G v = 2 := by
  have hd1 : G.degree v ≠ 1 := by omega
  rw [epsVal_apply]; split_ifs with h1 h2
  · exact absurd h1 hd1
  · exact absurd h2.2 hpend
  · rfl

omit [DecidableEq V] in
/-- If `ε(u) = 1`, then no neighbor `c` of `u` has degree `1`. -/
lemma degree_ne_one_of_epsVal_eq_one {u c : V} (heps : epsVal G u = 1)
    (huc : G.Adj u c) : G.degree c ≠ 1 := by
  rw [epsVal_apply] at heps
  by_cases h1 : G.degree u = 1
  · simp [h1] at heps
  · by_cases h2 : 2 ≤ G.degree u ∧ ∀ w : V, G.Adj u w → G.degree w ≠ 1
    · exact h2.2 c huc
    · simp [h1, h2] at heps

omit [DecidableEq V] in
/-- If `2 ≤ deg_G(v)`, then `ε(v) ≠ 0`. -/
lemma epsVal_ne_zero_of_two_le_degree {v : V} (hv2 : 2 ≤ G.degree v) :
    epsVal G v ≠ 0 := by
  have hd1 : G.degree v ≠ 1 := by omega
  rw [epsVal_apply]; split_ifs <;> omega

/-- If `v ∈ D` satisfies `ε(v) = 2`, then `3 ≤ deg_G(v)`, `distToRoots v ≤ ℓ - 3`, and `v` has a
unique degree-one neighbor `w`, which belongs to `N_{T_v}(v)`. -/
theorem existsUnique_pendant_of_epsVal_eq_two (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (heps : epsVal G v = 2) :
    3 ≤ G.degree v ∧ cs.distToRoots v ≤ ℓ - 3 ∧
      ∃ w ∈ cs.treeChildren v, G.degree w = 1 ∧
        ∀ z : V, G.Adj v z → G.degree z = 1 → z = w := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hv
  have hv_deg1 : G.degree v ≠ 1 := fun h1 ↦ by simp [epsVal_apply, h1] at heps
  have hv_ge2 : 2 ≤ G.degree v := by have := cs.one_le_degree_of_mem_setD hv; omega
  have hex : ∃ w : V, G.Adj v w ∧ G.degree w = 1 := by
    by_contra! hall; have := epsVal_eq_one_of_no_pendant hv_ge2 hall; omega
  obtain ⟨w, hvw, hw1⟩ := hex
  have hwC : w ∈ cs.treeChildren v := cs.mem_treeChildren_of_adj_degree_eq_one hℓ hG hv hvw hw1
  have hv_ge3 : 3 ≤ G.degree v :=
    three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hvw.symm (Or.inl rfl) hvw.ne
  have hdw := cs.distToRoots_of_mem_treeChildren hwC
  have hw_le := (cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_treeChildren.mp hwC).2.1).1.2
  refine ⟨hv_ge3, by omega, w, hwC, hw1, fun z hvz hz1 ↦ ?_⟩
  by_contra hzw
  have hz_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hvw.symm (Or.inr hvz) hzw
  omega

/-- A sum of natural numbers over a `Finset` equals `1` if and only if a unique term equals `1`
and all other terms vanish. -/
lemma sum_nat_eq_one_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ} :
    ∑ x ∈ s, f x = 1 ↔ ∃ c ∈ s, f c = 1 ∧ ∀ x ∈ s, x ≠ c → f x = 0 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ c ∈ s, f c ≠ 0 := by
      by_contra! hall; rw [sum_eq_zero hall] at hsum; omega
    obtain ⟨c, hc, _⟩ := hex
    rw [← sum_erase_add _ _ hc] at hsum
    have hfc1 : f c = 1 := by omega
    have her0 : ∑ x ∈ s.erase c, f x = 0 := by omega
    rw [sum_eq_zero_iff] at her0
    exact ⟨c, hc, hfc1, fun x hx hne ↦ her0 x (mem_erase.mpr ⟨hne, hx⟩)⟩
  · rintro ⟨c, hc, hfc1, hrest⟩
    rw [← sum_erase_add _ _ hc, hfc1,
      sum_eq_zero (fun x hx ↦ hrest x (mem_of_mem_erase hx) (ne_of_mem_erase hx))]

/-! ### 2. Rooted Black Chains and Subtrees with `g(T_v) ∈ {0, 1}` -/

/-- `cs.IsBlackChain u w` holds when `w ∈ V(T_u)`, `w` is a leaf of `T_u`, and every ancestor
`x ∈ V(T_u) \ {w}` has a unique black child in `T_u`. -/
def IsBlackChain (cs : CoreSetup ℓ G) (u w : V) : Prop :=
  w ∈ cs.subtreeVerts u ∧ cs.treeChildren w = ∅ ∧
    ∀ x ∈ cs.subtreeVerts u, x ≠ w → (cs.treeChildren x).card = 1

theorem isBlackChain_def (cs : CoreSetup ℓ G) (u w : V) :
    cs.IsBlackChain u w =
      (w ∈ cs.subtreeVerts u ∧ cs.treeChildren w = ∅ ∧
        ∀ x ∈ cs.subtreeVerts u, x ≠ w → (cs.treeChildren x).card = 1) := by rfl

@[grind =]
theorem isBlackChain_iff (cs : CoreSetup ℓ G) {u w : V} :
    cs.IsBlackChain u w ↔
      w ∈ cs.subtreeVerts u ∧ cs.treeChildren w = ∅ ∧
        ∀ x ∈ cs.subtreeVerts u, x ≠ w → (cs.treeChildren x).card = 1 := by rfl

/-- One-step unfolding characterization of `cs.IsBlackChain u w`. -/
theorem isBlackChain_step_iff (cs : CoreSetup ℓ G) {u w : V} :
    cs.IsBlackChain u w ↔
      (u = w ∧ u ∈ cs.setD ∧ cs.treeChildren u = ∅) ∨
        (u ∈ cs.setD ∧ ∃ c, cs.treeChildren u = {c} ∧ cs.IsBlackChain c w) := by
  constructor
  · rintro ⟨hw_mem, hw_emp, hchain⟩
    have huD : u ∈ cs.setD := (cs.mem_subtreeVerts.mp hw_mem).1
    by_cases huw : u = w
    · subst w; exact Or.inl ⟨rfl, huD, hw_emp⟩
    · obtain ⟨c, hc_eq⟩ := card_eq_one.mp (hchain u (cs.self_mem_subtreeVerts huD) huw)
      obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
      rw [hc_eq, singleton_biUnion] at heq
      have hw_c : w ∈ cs.subtreeVerts c := by
        rw [heq, mem_insert] at hw_mem; exact hw_mem.resolve_left (Ne.symm huw)
      refine Or.inr ⟨huD, c, hc_eq, hw_c, hw_emp, fun x hx hx_ne ↦ hchain x ?_ hx_ne⟩
      rw [heq]; exact mem_insert_of_mem hx
  · rintro (⟨rfl, huD, hemp⟩ | ⟨huD, c, hc_eq, hw_c, hw_emp, hchain_c⟩)
    · refine ⟨cs.self_mem_subtreeVerts huD, hemp, fun x hx hne ↦ ?_⟩
      rw [(cs.subtreeVerts_eq_singleton_iff huD).mpr hemp, mem_singleton] at hx
      exact absurd hx hne
    · obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
      rw [hc_eq, singleton_biUnion] at heq
      refine ⟨by rw [heq]; exact mem_insert_of_mem hw_c, hw_emp, fun x hx hx_ne ↦ ?_⟩
      rw [heq, mem_insert] at hx
      rcases hx with rfl | hx_c
      · rw [hc_eq, card_singleton]
      · exact hchain_c x hx_c hx_ne

/-- Extracts the unique downward simple walk `p : G.Walk u w` along black edges from
`cs.IsBlackChain u w`. -/
theorem exists_walk_of_isBlackChain (cs : CoreSetup ℓ G) {u w : V} (hch : cs.IsBlackChain u w) :
    ∃ p : G.Walk u w, p.IsPath ∧ p.length = cs.distToRoots w - cs.distToRoots u ∧
      p.support.toFinset = cs.subtreeVerts u := by
  have hd : ∃ d : ℕ, cs.distToRoots w - cs.distToRoots u = d := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ := hd
  induction d generalizing u with
  | zero =>
    rcases cs.isBlackChain_step_iff.mp hch with ⟨rfl, huD, hemp⟩ | ⟨_, c, hc_eq, hc_ch⟩
    · refine ⟨Walk.nil, Walk.IsPath.nil, by simp, ?_⟩
      rw [(cs.subtreeVerts_eq_singleton_iff huD).mpr hemp]; simp
    · have hdc := cs.distToRoots_of_mem_treeChildren (hc_eq ▸ mem_singleton_self c)
      have hle := cs.distToRoots_le_of_mem_subtreeVerts hc_ch.1; omega
  | succ d ih =>
    rcases cs.isBlackChain_step_iff.mp hch with ⟨rfl, _, _⟩ | ⟨huD, c, hc_eq, hc_ch⟩
    · omega
    · have hc_mem : c ∈ cs.treeChildren u := hc_eq ▸ mem_singleton_self c
      have hdc := cs.distToRoots_of_mem_treeChildren hc_mem
      have hle := cs.distToRoots_le_of_mem_subtreeVerts hc_ch.1
      obtain ⟨q, hq_path, hq_len, hq_sup⟩ := ih hc_ch (by omega)
      have hadj : G.Adj u c :=
        (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hc_mem).2.2).symm
      obtain ⟨heq, hu_not, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
      rw [hc_eq, singleton_biUnion] at heq hu_not
      have hu_not_q : u ∉ q.support := fun hm ↦ hu_not (hq_sup ▸ List.mem_toFinset.mpr hm)
      refine ⟨Walk.cons hadj q, hq_path.cons hu_not_q, ?_, ?_⟩
      · rw [Walk.length_cons, hq_len]; omega
      · rw [Walk.support_cons, List.toFinset_cons, hq_sup, heq]

/-- If `v ∈ D` satisfies `g(T_v) = 0`, then `deg_G(v) = 1`. -/
theorem degree_eq_one_of_subtreeGray_eq_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hg : cs.subtreeGray v = 0) : G.degree v = 1 := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hv
  have hrem : ∃ d : ℕ, ℓ - 2 - cs.distToRoots v = d := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ := hrem
  induction d generalizing v with
  | zero =>
    have hg_rec := cs.subtreeGray_eq hv; rw [hg] at hg_rec
    have hg0 : cs.grayDeg v = 0 := by omega
    have hemp : cs.treeChildren v = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw
      have hdw := cs.distToRoots_of_mem_treeChildren hw
      have hw_le := (cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_treeChildren.mp hw).2.1).1.2
      omega
    exact (cs.degree_eq_one_iff_of_mem_setD hv).mpr ⟨hemp, hg0⟩
  | succ d ih =>
    have hg_rec := cs.subtreeGray_eq hv; rw [hg] at hg_rec
    have hg0 : cs.grayDeg v = 0 := by omega
    have hsum0 : ∑ x ∈ cs.treeChildren v, cs.subtreeGray x = 0 := by omega
    rw [sum_eq_zero_iff] at hsum0
    by_cases hemp : cs.treeChildren v = ∅
    · exact (cs.degree_eq_one_iff_of_mem_setD hv).mpr ⟨hemp, hg0⟩
    · obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hemp
      have hwD := (cs.mem_treeChildren.mp hw).2.1
      have hdw := cs.distToRoots_of_mem_treeChildren hw
      have hv_le := (cs.mem_layerD_distToRoots_of_mem_setD hv).1.2
      have hw1 : G.degree w = 1 := ih hwD (hsum0 w hw) (by omega)
      have hwv : G.Adj w v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hw).2.2
      have hv_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hwv
        (Or.inl rfl) hwv.ne.symm
      have hsub : cs.treeChildren v = {w} := by
        ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hw⟩
        by_contra hzw
        have hzD := (cs.mem_treeChildren.mp hz).2.1
        have hdz := cs.distToRoots_of_mem_treeChildren hz
        have hz1 : G.degree z = 1 := ih hzD (hsum0 z hz) (by omega)
        have hzv : G.Adj v z :=
          (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz).2.2).symm
        have hz_ge3 :=
          three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hwv (Or.inr hzv) hzw
        omega
      have hdeg2 : G.degree v = 2 := by
        rw [cs.degree_eq_of_mem_setD hv, hsub, card_singleton, hg0]
      omega

/-- If `v ∈ D` satisfies `g(T_v) = 0`, then `V(T_v) = {v}`. -/
theorem subtreeVerts_eq_singleton_of_subtreeGray_eq_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hg : cs.subtreeGray v = 0) : cs.subtreeVerts v = {v} := by
  have hd1 := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hv hg
  exact (cs.subtreeVerts_eq_singleton_iff hv).mpr ((cs.degree_eq_one_iff_of_mem_setD hv).mp hd1).1

/-- For `v ∈ D`, `g(T_v) = 0` if and only if `deg_G(v) = 1`. -/
theorem subtreeGray_eq_zero_iff (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    cs.subtreeGray v = 0 ↔ G.degree v = 1 := by
  refine ⟨cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hv, fun hd1 ↦ ?_⟩
  obtain ⟨hemp, hg0⟩ := (cs.degree_eq_one_iff_of_mem_setD hv).mp hd1
  rw [cs.subtreeGray_eq hv, hemp, hg0, sum_empty, add_zero]

/-- Every vertex on a black chain with a single gray half-edge at its leaf `w` has degree `2`
in `G`. -/
theorem degree_eq_two_of_isBlackChain_grayDeg (cs : CoreSetup ℓ G) {u w : V}
    (hch : cs.IsBlackChain u w) (hgw : cs.grayDeg w = 1)
    (hrest : ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0) :
    ∀ x ∈ cs.subtreeVerts u, G.degree x = 2 := by
  intro x hx
  have hxD := (cs.mem_subtreeVerts.mp hx).2.1
  rw [cs.degree_eq_of_mem_setD hxD]
  by_cases hxw : x = w
  · subst x; rw [hch.2.1, card_empty, hgw]
  · rw [hch.2.2 x hx hxw, hrest x hx hxw]

/-- A black chain with a single gray half-edge at its leaf `w` has `g(T_u) = 1`. -/
theorem subtreeGray_of_isBlackChain_grayDeg (cs : CoreSetup ℓ G) {u w : V}
    (hch : cs.IsBlackChain u w) (hgw : cs.grayDeg w = 1)
    (hrest : ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0) :
    cs.subtreeGray u = 1 := by
  rw [subtreeGray_def, ← sum_erase_add _ _ hch.1, hgw]
  have hzero : ∀ x ∈ (cs.subtreeVerts u).erase w, cs.grayDeg x = 0 :=
    fun x hx ↦ hrest x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  rw [sum_eq_zero hzero, zero_add]

/-- Overweight formula `β(T_u) = (ℓ - 2 - distToRoots w) α` for a black chain with a single gray
half-edge at its leaf `w`. -/
theorem treeBeta_of_isBlackChain_grayDeg (cs : CoreSetup ℓ G) {u w : V}
    (hch : cs.IsBlackChain u w) (hgw : cs.grayDeg w = 1)
    (hrest : ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0) :
    cs.treeBeta u = ((ℓ - 2 - cs.distToRoots w : ℕ) : ℝ) * alphaVal ℓ := by
  have hd : ∃ d : ℕ, cs.distToRoots w - cs.distToRoots u = d := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ := hd
  induction d generalizing u with
  | zero =>
    rcases cs.isBlackChain_step_iff.mp hch with ⟨rfl, huD, hemp⟩ | ⟨_, c, hc_eq, hc_ch⟩
    · have hg1 := cs.subtreeGray_of_isBlackChain_grayDeg hch hgw hrest
      rw [cs.treeBeta_eq huD, hemp, sum_empty, add_zero, vertexWeight_def, hg1, hgw]; ring
    · have hdc := cs.distToRoots_of_mem_treeChildren (hc_eq ▸ mem_singleton_self c)
      have hle := cs.distToRoots_le_of_mem_subtreeVerts hc_ch.1; omega
  | succ d ih =>
    rcases cs.isBlackChain_step_iff.mp hch with ⟨rfl, _, _⟩ | ⟨huD, c, hc_eq, hc_ch⟩
    · omega
    · have hc_mem : c ∈ cs.treeChildren u := hc_eq ▸ mem_singleton_self c
      have hdc := cs.distToRoots_of_mem_treeChildren hc_mem
      have hle := cs.distToRoots_le_of_mem_subtreeVerts hc_ch.1
      obtain ⟨heq, hu_not, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
      rw [hc_eq, singleton_biUnion] at heq hu_not
      have huw : u ≠ w := fun h ↦ hu_not (h ▸ hc_ch.1)
      have hgu := hrest u (cs.self_mem_subtreeVerts huD) huw
      have hgu_sub := cs.subtreeGray_of_isBlackChain_grayDeg hch hgw hrest
      have hrest_c : ∀ x ∈ cs.subtreeVerts c, x ≠ w → cs.grayDeg x = 0 :=
        fun x hx hne ↦ hrest x (by rw [heq]; exact mem_insert_of_mem hx) hne
      have hbeta_c := ih hc_ch hrest_c (by omega)
      rw [cs.treeBeta_eq huD, hc_eq, sum_singleton, hbeta_c, vertexWeight_def, hgu_sub, hgu]; ring

private lemma treeChildren_eq_singleton_of_subtreeVerts_pair (cs : CoreSetup ℓ G) {v w : V}
    (hv : v ∈ cs.setD) (hwC : w ∈ cs.treeChildren v) (hpair : cs.subtreeVerts v = {v, w}) :
    cs.treeChildren v = {w} := by
  ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hwC⟩
  obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion hv
  have hzv : z ∈ cs.subtreeVerts v := by
    rw [heq]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨z, hz,
      cs.self_mem_subtreeVerts (cs.mem_treeChildren.mp hz).2.1⟩)
  rw [hpair, mem_insert, mem_singleton] at hzv
  have := cs.distToRoots_of_mem_treeChildren hz
  rcases hzv with rfl | hzw <;> [omega; exact hzw]

/-- Classification of subtrees `T_v` (`v ∈ D`) with `g(T_v) = 1`: either `g(v) = 1` and `V(T_v)`
is `{v}` or `{v, w}` for a degree-one child `w`, or `g(v) = 0` and `T_v` is a nontrivial downward
black chain to a leaf `w ≠ v` carrying the unique gray half-edge, on degree-two vertices. -/
theorem isPathTree_of_subtreeGray_eq_one (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hg : cs.subtreeGray v = 1) :
    (cs.grayDeg v = 1 ∧
        (cs.subtreeVerts v = {v} ∨
          ∃ w ∈ cs.treeChildren v, G.degree w = 1 ∧ cs.subtreeVerts v = {v, w})) ∨
      (cs.grayDeg v = 0 ∧
        ∃ w ∈ cs.subtreeVerts v, w ≠ v ∧ cs.IsBlackChain v w ∧ cs.grayDeg w = 1 ∧
          (∀ x ∈ cs.subtreeVerts v, x ≠ w → cs.grayDeg x = 0) ∧
          (∀ x ∈ cs.subtreeVerts v, G.degree x = 2) ∧
          cs.treeBeta v = ((ℓ - 2 - cs.distToRoots w : ℕ) : ℝ) * alphaVal ℓ) := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hv
  have hrem : ∃ d : ℕ, ℓ - 2 - cs.distToRoots v = d := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ := hrem
  induction d generalizing v with
  | zero =>
    have hemp : cs.treeChildren v = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw
      have hdw := cs.distToRoots_of_mem_treeChildren hw
      have hw_le := (cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_treeChildren.mp hw).2.1).1.2
      omega
    have hg_rec := cs.subtreeGray_eq hv; rw [hg, hemp, sum_empty, add_zero] at hg_rec
    exact Or.inl ⟨hg_rec.symm, Or.inl ((cs.subtreeVerts_eq_singleton_iff hv).mpr hemp)⟩
  | succ d ih =>
    have hg_rec := cs.subtreeGray_eq hv; rw [hg] at hg_rec
    by_cases hgv1 : cs.grayDeg v = 1
    · left; refine ⟨hgv1, ?_⟩
      have hsum0 : ∑ x ∈ cs.treeChildren v, cs.subtreeGray x = 0 := by omega
      rw [sum_eq_zero_iff] at hsum0
      by_cases hemp : cs.treeChildren v = ∅
      · exact Or.inl ((cs.subtreeVerts_eq_singleton_iff hv).mpr hemp)
      · obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hemp
        have hwD := (cs.mem_treeChildren.mp hw).2.1
        have hw1 := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hwD (hsum0 w hw)
        have hwv : G.Adj w v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hw).2.2
        have hsub : cs.treeChildren v = {w} := by
          ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hw⟩
          by_contra hzw
          have hz1 := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG
            (cs.mem_treeChildren.mp hz).2.1 (hsum0 z hz)
          have hzv : G.Adj v z :=
            (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz).2.2).symm
          have hz_ge3 :=
            three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hwv (Or.inr hzv) hzw
          omega
        obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion hv
        have hw_verts := cs.subtreeVerts_eq_singleton_of_subtreeGray_eq_zero hℓ hG hwD (hsum0 w hw)
        rw [hsub, singleton_biUnion, hw_verts] at heq
        exact Or.inr ⟨w, hw, hw1, heq⟩
    · have hgv0 : cs.grayDeg v = 0 := by omega
      have hsum1 : ∑ x ∈ cs.treeChildren v, cs.subtreeGray x = 1 := by omega
      obtain ⟨c, hc_mem, hgc1, hrest0⟩ := sum_nat_eq_one_iff.mp hsum1
      have hcD := (cs.mem_treeChildren.mp hc_mem).2.1
      have hdc := cs.distToRoots_of_mem_treeChildren hc_mem
      have hv_le := (cs.mem_layerD_distToRoots_of_mem_setD hv).1.2
      have hcv : G.Adj c v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hc_mem).2.2
      have hih := ih hcD hgc1 (by omega)
      rcases hih with ⟨hgc_deg1, hc_single | ⟨w', hw'C, hw'1, hc_pair⟩⟩ |
          ⟨_, w, hw_c, _, hch_c, hgw1, hrest_c, hdeg_c, _⟩
      · have hc_emp : cs.treeChildren c = ∅ := (cs.subtreeVerts_eq_singleton_iff hcD).mp hc_single
        have hc_deg2 : G.degree c = 2 := by
          rw [cs.degree_eq_of_mem_setD hcD, hc_emp, card_empty, hgc_deg1]
        have hsub : cs.treeChildren v = {c} := by
          ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hc_mem⟩
          by_contra hzc
          have hz1 := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG
            (cs.mem_treeChildren.mp hz).2.1 (hrest0 z hz hzc)
          have hzv : G.Adj z v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz).2.2
          have hc_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hz1 hzv
            (Or.inr hcv.symm) (Ne.symm hzc)
          omega
        obtain ⟨heq, hv_not, _⟩ := cs.subtreeVerts_eq_insert_biUnion hv
        rw [hsub, singleton_biUnion, hc_single] at heq hv_not
        have hch_v : cs.IsBlackChain v c := cs.isBlackChain_step_iff.mpr
          (Or.inr ⟨hv, c, hsub, cs.isBlackChain_step_iff.mpr (Or.inl ⟨rfl, hcD, hc_emp⟩)⟩)
        have hrest_v : ∀ x ∈ cs.subtreeVerts v, x ≠ c → cs.grayDeg x = 0 := by
          intro x hx hne; rw [heq, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hgv0; exact absurd rfl hne]
        exact Or.inr ⟨hgv0, c, by rw [heq]; simp, fun h ↦ hv_not (mem_singleton.mpr h.symm),
          hch_v, hgc_deg1, hrest_v,
          cs.degree_eq_two_of_isBlackChain_grayDeg hch_v hgc_deg1 hrest_v,
          cs.treeBeta_of_isBlackChain_grayDeg hch_v hgc_deg1 hrest_v⟩
      · exfalso
        have hw'c : G.Adj w' c := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hw'C).2.2
        have hdw' := cs.distToRoots_of_mem_treeChildren hw'C
        have hvw'_ne : v ≠ w' := fun h ↦ by subst v; omega
        have hv_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw'1 hw'c
          (Or.inr hcv) hvw'_ne
        have hc_sub := cs.treeChildren_eq_singleton_of_subtreeVerts_pair hcD hw'C hc_pair
        have hc_deg3 : G.degree c = 3 := by
          rw [cs.degree_eq_of_mem_setD hcD, hc_sub, card_singleton, hgc_deg1]
        have hv_sub : cs.treeChildren v = {c} := by
          ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hc_mem⟩
          by_contra hzc
          have hz1 := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG
            (cs.mem_treeChildren.mp hz).2.1 (hrest0 z hz hzc)
          have hzv : G.Adj z v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz).2.2
          have hdz := cs.distToRoots_of_mem_treeChildren hz
          have hw'z_ne : w' ≠ z := fun h ↦ by subst z; omega
          have hc_ge4 := (degree_ge_of_degree_eq_one_pair (by omega) hV hG hw'z_ne hw'1 hz1
            (neighborFinset_eq_singleton_of_degree_eq_one hw'1 hw'c)
            (neighborFinset_eq_singleton_of_degree_eq_one hz1 hzv)).2 hcv
          omega
        have hv_deg2 : G.degree v = 2 := by
          rw [cs.degree_eq_of_mem_setD hv, hv_sub, card_singleton, hgv0]
        omega
      · have hc_deg2 := hdeg_c c (cs.self_mem_subtreeVerts hcD)
        have hsub : cs.treeChildren v = {c} := by
          ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hc_mem⟩
          by_contra hzc
          have hz1 := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG
            (cs.mem_treeChildren.mp hz).2.1 (hrest0 z hz hzc)
          have hzv : G.Adj z v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz).2.2
          have hc_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hz1 hzv
            (Or.inr hcv.symm) (Ne.symm hzc)
          omega
        obtain ⟨heq, hv_not, _⟩ := cs.subtreeVerts_eq_insert_biUnion hv
        rw [hsub, singleton_biUnion] at heq hv_not
        have hch_v : cs.IsBlackChain v w :=
          cs.isBlackChain_step_iff.mpr (Or.inr ⟨hv, c, hsub, hch_c⟩)
        have hwv_ne : w ≠ v := fun h ↦ hv_not (h ▸ hw_c)
        have hrest_v : ∀ x ∈ cs.subtreeVerts v, x ≠ w → cs.grayDeg x = 0 := by
          intro x hx hne; rw [heq, mem_insert] at hx
          rcases hx with rfl | hx_c <;> [exact hgv0; exact hrest_c x hx_c hne]
        exact Or.inr ⟨hgv0, w, by rw [heq]; exact mem_insert_of_mem hw_c, hwv_ne,
          hch_v, hgw1, hrest_v,
          cs.degree_eq_two_of_isBlackChain_grayDeg hch_v hgw1 hrest_v,
          cs.treeBeta_of_isBlackChain_grayDeg hch_v hgw1 hrest_v⟩

/-- Every subtree `T_v` (`v ∈ D`) with `g(T_v) = 1` is a downward black chain `v →* w` whose
unique gray half-edge is incident with one of the two endpoints `v` or `w`. -/
theorem exists_isBlackChain_of_subtreeGray_eq_one (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hg : cs.subtreeGray v = 1) :
    ∃ w ∈ cs.subtreeVerts v, cs.IsBlackChain v w ∧ (cs.grayDeg v = 1 ∨ cs.grayDeg w = 1) := by
  rcases cs.isPathTree_of_subtreeGray_eq_one hℓ hG hv hg with
      ⟨hgv1, hsingle | ⟨w, hwC, hw1, hpair⟩⟩ | ⟨_, w, hw, _, hch, hgw1, _, _, _⟩
  · exact ⟨v, cs.self_mem_subtreeVerts hv, cs.isBlackChain_step_iff.mpr
      (Or.inl ⟨rfl, hv, (cs.subtreeVerts_eq_singleton_iff hv).mp hsingle⟩), Or.inl hgv1⟩
  · have hwD := (cs.mem_treeChildren.mp hwC).2.1
    have hw_emp := ((cs.degree_eq_one_iff_of_mem_setD hwD).mp hw1).1
    have hv_sub := cs.treeChildren_eq_singleton_of_subtreeVerts_pair hv hwC hpair
    exact ⟨w, by rw [hpair]; simp, cs.isBlackChain_step_iff.mpr
      (Or.inr ⟨hv, w, hv_sub, cs.isBlackChain_step_iff.mpr (Or.inl ⟨rfl, hwD, hw_emp⟩)⟩),
      Or.inl hgv1⟩
  · exact ⟨w, hw, hch, Or.inr hgw1⟩

/-- For `v ∈ D` with `g(T_v) = 1`, `g(v) = 1` holds if and only if either `V(T_v) = {v}` or
`V(T_v) = {v, w}` for some degree-one vertex `w`. -/
theorem grayDeg_eq_one_iff_of_subtreeGray_eq_one (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hg : cs.subtreeGray v = 1) :
    cs.grayDeg v = 1 ↔
      (cs.subtreeVerts v = {v} ∨ ∃ w, G.degree w = 1 ∧ cs.subtreeVerts v = {v, w}) := by
  constructor
  · intro hgv1
    rcases cs.isPathTree_of_subtreeGray_eq_one hℓ hG hv hg with
        ⟨_, hsingle | ⟨w, _, hw1, hpair⟩⟩ | ⟨hgv0, _⟩
    · exact Or.inl hsingle
    · exact Or.inr ⟨w, hw1, hpair⟩
    · omega
  · rintro (hsingle | ⟨w, hw1, hpair⟩)
    · rw [subtreeGray_def, hsingle, sum_singleton] at hg; exact hg
    · have hwv_ne : v ≠ w := fun h ↦ by
        subst w; have := (cs.subtreeGray_eq_zero_iff hℓ hG hv).mpr hw1; omega
      have hw_mem : w ∈ cs.subtreeVerts v := by rw [hpair]; simp
      have hwD := (cs.mem_subtreeVerts.mp hw_mem).2.1
      have hgw0 := ((cs.degree_eq_one_iff_of_mem_setD hwD).mp hw1).2
      rw [subtreeGray_def, hpair, sum_pair hwv_ne, hgw0, add_zero] at hg; exact hg

/-! ### 3. Edge-Weight Lower Bounds and Natural-Number Overweight Accounting -/

/-- Natural-number weight excess `(g(T_v) + (ℓ - 2 - distToRoots v) g(v)) - ε(v)`. -/
noncomputable def vertexExcessNat (cs : CoreSetup ℓ G) (v : V) : ℕ :=
  (cs.subtreeGray v + (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v) - epsVal G v

theorem vertexExcessNat_def (cs : CoreSetup ℓ G) (v : V) :
    cs.vertexExcessNat v =
      (cs.subtreeGray v + (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v) - epsVal G v := by rfl

@[simp, grind =]
theorem vertexExcessNat_apply (cs : CoreSetup ℓ G) (v : V) :
    cs.vertexExcessNat v =
      (cs.subtreeGray v + (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v) - epsVal G v := by rfl

/-- Natural-number subtree overweight coefficient `∑_{x ∈ V(T_v)} vertexExcessNat x`. -/
noncomputable def treeBetaNat (cs : CoreSetup ℓ G) (v : V) : ℕ :=
  ∑ x ∈ cs.subtreeVerts v, cs.vertexExcessNat x

theorem treeBetaNat_def (cs : CoreSetup ℓ G) (v : V) :
    cs.treeBetaNat v = ∑ x ∈ cs.subtreeVerts v, cs.vertexExcessNat x := by rfl

@[simp, grind =]
theorem treeBetaNat_apply (cs : CoreSetup ℓ G) (v : V) :
    cs.treeBetaNat v = ∑ x ∈ cs.subtreeVerts v, cs.vertexExcessNat x := by rfl

/-- Recursion formula `treeBetaNat v = vertexExcessNat v + ∑_{x ∈ N_{T_v}(v)} treeBetaNat x`. -/
theorem treeBetaNat_eq (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD) :
    cs.treeBetaNat v = cs.vertexExcessNat v + ∑ x ∈ cs.treeChildren v, cs.treeBetaNat x := by
  obtain ⟨heq, hv_not, hdisj⟩ := cs.subtreeVerts_eq_insert_biUnion hv
  rw [treeBetaNat_def, heq, sum_insert hv_not, sum_biUnion hdisj]; rfl

/-- For any degree-one vertex `v ∈ D`, `treeBetaNat v = 0`. -/
theorem treeBetaNat_eq_zero_of_degree_eq_one (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD)
    (hd1 : G.degree v = 1) : cs.treeBetaNat v = 0 := by
  obtain ⟨hemp, hgv0⟩ := (cs.degree_eq_one_iff_of_mem_setD hv).mp hd1
  have hs := (cs.subtreeVerts_eq_singleton_iff hv).mpr hemp
  have hsg0 : cs.subtreeGray v = 0 := by rw [subtreeGray_def, hs, sum_singleton, hgv0]
  have heps0 : epsVal G v = 0 := by simp [epsVal_apply, hd1]
  rw [treeBetaNat_def, hs, sum_singleton, vertexExcessNat_def, hsg0, hgv0, heps0]; simp

/-- For any degree-one vertex `v ∈ D`, `β(T_v) = -α`. -/
theorem treeBeta_of_degree_eq_one (cs : CoreSetup ℓ G) {v : V} (hv : v ∈ cs.setD)
    (hd1 : G.degree v = 1) : cs.treeBeta v = -alphaVal ℓ := by
  obtain ⟨hemp, hgv0⟩ := (cs.degree_eq_one_iff_of_mem_setD hv).mp hd1
  have hs := (cs.subtreeVerts_eq_singleton_iff hv).mpr hemp
  have hsg0 : cs.subtreeGray v = 0 := by rw [subtreeGray_def, hs, sum_singleton, hgv0]
  rw [treeBeta_def, hs, sum_singleton, vertexWeight_def, hsg0, hgv0]; ring

/-- If `w ∈ N_{T_v}(v)` is `G`-pendant, then any distinct child `x ∈ N_{T_v}(v)` satisfies
`2 ≤ g(T_x)`. -/
lemma two_le_subtreeGray_of_adj_pendant (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v w x : V} (hv : v ∈ cs.setD)
    (hwC : w ∈ cs.treeChildren v) (hw1 : G.degree w = 1)
    (hxC : x ∈ cs.treeChildren v) (hxw : x ≠ w) : 2 ≤ cs.subtreeGray x := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hv
  have hwv : G.Adj w v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hwC).2.2
  have hxv : G.Adj x v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hxC).2.2
  have hxD := (cs.mem_treeChildren.mp hxC).2.1
  have hx_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hwv (Or.inr hxv.symm) hxw
  have hgx_ne0 : cs.subtreeGray x ≠ 0 := fun h0 ↦ by
    have := cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hxD h0; omega
  by_contra hlt2
  have hgx1 : cs.subtreeGray x = 1 := by omega
  rcases cs.isPathTree_of_subtreeGray_eq_one hℓ hG hxD hgx1 with
      ⟨hgx_deg1, hx_single | ⟨w', hw'C, hw'1, hx_pair⟩⟩ | ⟨_, _, _, _, _, _, _, hdeg2, _⟩
  · have hx_emp := (cs.subtreeVerts_eq_singleton_iff hxD).mp hx_single
    rw [cs.degree_eq_of_mem_setD hxD, hx_emp, card_empty, hgx_deg1] at hx_ge3; omega
  · have hw'x : G.Adj w' x := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hw'C).2.2
    have hdw := cs.distToRoots_of_mem_treeChildren hwC
    have hdx := cs.distToRoots_of_mem_treeChildren hxC
    have hdw' := cs.distToRoots_of_mem_treeChildren hw'C
    have hw'w_ne : w' ≠ w := fun h ↦ by subst w'; omega
    have hx_sub := cs.treeChildren_eq_singleton_of_subtreeVerts_pair hxD hw'C hx_pair
    have hx_deg3 : G.degree x = 3 := by
      rw [cs.degree_eq_of_mem_setD hxD, hx_sub, card_singleton, hgx_deg1]
    have hx_ge4 := (degree_ge_of_degree_eq_one_pair (by omega) hV hG hw'w_ne hw'1 hw1
      (neighborFinset_eq_singleton_of_degree_eq_one hw'1 hw'x)
      (neighborFinset_eq_singleton_of_degree_eq_one hw1 hwv)).2 hxv
    omega
  · have := hdeg2 x (cs.self_mem_subtreeVerts hxD); omega

/-- Natural-number weight inequality `ε(v) ≤ deg_G(v)` and
`(deg_G(v) - ε(v)) * ε(v) ≤ g(T_v) + (ℓ - 2 - distToRoots v) * g(v)` for `v ∈ D`. -/
lemma wtNat_ge_degree_sub_eps (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    epsVal G v ≤ G.degree v ∧
      (G.degree v - epsVal G v) * epsVal G v ≤
        cs.subtreeGray v + (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v := by
  have hv_deg_eq := cs.degree_eq_of_mem_setD hv
  by_cases hd1 : G.degree v = 1
  · have heps0 : epsVal G v = 0 := by simp [epsVal_apply, hd1]
    rw [heps0]; omega
  · have hv_ge2 : 2 ≤ G.degree v := by omega
    by_cases hpend : ∀ w : V, G.Adj v w → G.degree w ≠ 1
    · have heps1 := epsVal_eq_one_of_no_pendant hv_ge2 hpend
      have hch_ge1 : ∀ x ∈ cs.treeChildren v, 1 ≤ cs.subtreeGray x := fun x hx ↦ by
        have hxD := (cs.mem_treeChildren.mp hx).2.1
        have hxv := (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hx).2.2).symm
        have hne1 := hpend x hxv
        have hne0 : cs.subtreeGray x ≠ 0 :=
          fun h0 ↦ hne1 (cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hxD h0)
        omega
      have hsum_ge : (cs.treeChildren v).card ≤ ∑ x ∈ cs.treeChildren v, cs.subtreeGray x := by
        simpa using Finset.sum_le_sum hch_ge1
      have hsg_eq := cs.subtreeGray_eq hv
      rw [heps1]; omega
    · have heps2 := epsVal_eq_two_of_not_no_pendant hv_ge2 hpend
      obtain ⟨hv_ge3, hdv_le, w, hwC, hw1, _⟩ :=
        cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hv heps2
      have hch_ge2 : ∀ x ∈ (cs.treeChildren v).erase w, 2 ≤ cs.subtreeGray x := fun x hx ↦
        cs.two_le_subtreeGray_of_adj_pendant hℓ hG hv hwC hw1
          (mem_of_mem_erase hx) (ne_of_mem_erase hx)
      have hsum_ge : 2 * ((cs.treeChildren v).erase w).card ≤
          ∑ x ∈ (cs.treeChildren v).erase w, cs.subtreeGray x := by
        have := Finset.sum_le_sum hch_ge2; simpa [mul_comm] using this
      have hcard_er := card_erase_add_one hwC
      have hsg_eq := cs.subtreeGray_eq hv; rw [← sum_erase_add _ _ hwC] at hsg_eq
      have hmult : 1 ≤ ℓ - 2 - cs.distToRoots v := by omega
      have hgv_le : cs.grayDeg v ≤ (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v :=
        Nat.le_mul_of_pos_left _ hmult
      rw [heps2]; omega

/-- For every `v ∈ D`, `wt(v) ≥ (deg_G(v) - ε(v)) ε(v) α`. -/
theorem vertexWeight_ge_degree_sub_eps (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    ((G.degree v : ℝ) - (epsVal G v : ℝ)) * (epsVal G v : ℝ) * alphaVal ℓ ≤ cs.vertexWeight v := by
  obtain ⟨heps_le, hnat⟩ := cs.wtNat_ge_degree_sub_eps hℓ hG hv
  have hcast : (((G.degree v - epsVal G v) * epsVal G v : ℕ) : ℝ) ≤
      (cs.subtreeGray v : ℝ) + ((ℓ - 2 - cs.distToRoots v : ℕ) : ℝ) * (cs.grayDeg v : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_sub heps_le] at hcast
  rw [vertexWeight_def]
  exact mul_le_mul_of_nonneg_right hcast (alphaVal_pos (by omega)).le

/-- For every `v ∈ D`, `ε(v) ≤ g(T_v) + (ℓ - 2 - distToRoots v) * g(v)`. -/
lemma epsVal_le_wtNat (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    epsVal G v ≤ cs.subtreeGray v + (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v := by
  obtain ⟨_, hnat⟩ := cs.wtNat_ge_degree_sub_eps hℓ hG hv
  by_cases hd1 : G.degree v = 1
  · have heps0 : epsVal G v = 0 := by simp [epsVal_apply, hd1]
    omega
  · have hv_ge2 : 2 ≤ G.degree v := by have := cs.one_le_degree_of_mem_setD hv; omega
    by_cases hpend : ∀ w : V, G.Adj v w → G.degree w ≠ 1
    · have heps1 := epsVal_eq_one_of_no_pendant hv_ge2 hpend; rw [heps1] at hnat ⊢; omega
    · have heps2 := epsVal_eq_two_of_not_no_pendant hv_ge2 hpend
      obtain ⟨hv_ge3, _, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hv heps2
      rw [heps2] at hnat
      have hge2 : 2 ≤ (G.degree v - 2) * 2 := by omega
      rw [heps2]; exact le_trans hge2 hnat

/-- Exact excess representation `wt(v) - ε(v) α = vertexExcessNat v * α` for `v ∈ D`. -/
theorem vertexWeight_sub_eps_eq (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    cs.vertexWeight v - (epsVal G v : ℝ) * alphaVal ℓ =
      (cs.vertexExcessNat v : ℝ) * alphaVal ℓ := by
  have hle := cs.epsVal_le_wtNat hℓ hG hv
  rw [vertexExcessNat_def, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, vertexWeight_def]; ring

/-- For every `v ∈ D`, `ε(v) α ≤ wt(v)`. -/
theorem epsVal_mul_alpha_le_vertexWeight (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    (epsVal G v : ℝ) * alphaVal ℓ ≤ cs.vertexWeight v := by
  have h := cs.vertexWeight_sub_eps_eq hℓ hG hv
  have hnn : 0 ≤ (cs.vertexExcessNat v : ℝ) * alphaVal ℓ :=
    mul_nonneg (Nat.cast_nonneg _) (alphaVal_pos (by omega)).le
  linarith

/-- For every `v ∈ D`, `0 ≤ wt(v) - ε(v) α`. -/
theorem vertexWeight_sub_eps_nonneg (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD) :
    0 ≤ cs.vertexWeight v - (epsVal G v : ℝ) * alphaVal ℓ := by
  linarith [cs.epsVal_mul_alpha_le_vertexWeight hℓ hG hv]

private lemma sum_epsVal_eq_card_subtreeVerts (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hv2 : 2 ≤ G.degree v) :
    ∑ x ∈ cs.subtreeVerts v, epsVal G x = (cs.subtreeVerts v).card := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hv
  have hrem : ∃ d : ℕ, ℓ - 2 - cs.distToRoots v = d := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ := hrem
  induction d generalizing v with
  | zero =>
    have hemp : cs.treeChildren v = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw
      have hdw := cs.distToRoots_of_mem_treeChildren hw
      have hw_le := (cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_treeChildren.mp hw).2.1).1.2
      omega
    have heps1 : epsVal G v = 1 := by
      by_cases hpend : ∀ w : V, G.Adj v w → G.degree w ≠ 1
      · exact epsVal_eq_one_of_no_pendant hv2 hpend
      · exfalso
        obtain ⟨_, hdv_le, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hv
          (epsVal_eq_two_of_not_no_pendant hv2 hpend)
        have hv_le := (cs.mem_layerD_distToRoots_of_mem_setD hv).1.2; omega
    rw [(cs.subtreeVerts_eq_singleton_iff hv).mpr hemp, sum_singleton, card_singleton, heps1]
  | succ d ih =>
    obtain ⟨heq, hv_not, hdisj⟩ := cs.subtreeVerts_eq_insert_biUnion hv
    rw [heq, sum_insert hv_not, sum_biUnion hdisj, card_insert_of_notMem hv_not,
      card_biUnion hdisj]
    have hv_le := (cs.mem_layerD_distToRoots_of_mem_setD hv).1.2
    by_cases hpend : ∀ w : V, G.Adj v w → G.degree w ≠ 1
    · have heps1 := epsVal_eq_one_of_no_pendant hv2 hpend
      have hch_eq : ∀ c ∈ cs.treeChildren v,
          ∑ x ∈ cs.subtreeVerts c, epsVal G x = (cs.subtreeVerts c).card := fun c hc ↦ by
        have hcD := (cs.mem_treeChildren.mp hc).2.1
        have hdc := cs.distToRoots_of_mem_treeChildren hc
        have hcv := (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hc).2.2).symm
        have hc_ge2 : 2 ≤ G.degree c := by
          have := cs.one_le_degree_of_mem_setD hcD; have := hpend c hcv; omega
        exact ih hcD hc_ge2 (by omega)
      rw [heps1, sum_congr rfl hch_eq, add_comm]
    · have heps2 := epsVal_eq_two_of_not_no_pendant hv2 hpend
      obtain ⟨_, _, w, hwC, hw1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hv heps2
      have hwD := (cs.mem_treeChildren.mp hwC).2.1
      have hwv : G.Adj w v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hwC).2.2
      have hw_verts : cs.subtreeVerts w = {w} :=
        (cs.subtreeVerts_eq_singleton_iff hwD).mpr ((cs.degree_eq_one_iff_of_mem_setD hwD).mp hw1).1
      have hw_eps : epsVal G w = 0 := by simp [epsVal_apply, hw1]
      have hch_eq : ∀ c ∈ (cs.treeChildren v).erase w,
          ∑ x ∈ cs.subtreeVerts c, epsVal G x = (cs.subtreeVerts c).card := fun c hc ↦ by
        have hcC := mem_of_mem_erase hc; have hcw := ne_of_mem_erase hc
        have hcD := (cs.mem_treeChildren.mp hcC).2.1
        have hdc := cs.distToRoots_of_mem_treeChildren hcC
        have hcv := (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hcC).2.2).symm
        have hc_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hw1 hwv
          (Or.inr hcv) hcw
        exact ih hcD (by omega) (by omega)
      rw [← sum_erase_add _ _ hwC, ← sum_erase_add (cs.treeChildren v) _ hwC,
        sum_congr rfl hch_eq, hw_verts, sum_singleton, card_singleton, hw_eps, heps2]
      omega

/-- Compensated overweight formula `β(T_v) = ∑_{x ∈ V(T_v)} (wt(x) - ε(x) α)` for `v ∈ D` with
`2 ≤ deg_G(v)`. -/
theorem treeBeta_eq_sum_sub_eps (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hv2 : 2 ≤ G.degree v) :
    cs.treeBeta v =
      ∑ x ∈ cs.subtreeVerts v, (cs.vertexWeight x - (epsVal G x : ℝ) * alphaVal ℓ) := by
  have hsum_real : (∑ x ∈ cs.subtreeVerts v, (epsVal G x : ℝ)) =
      ((cs.subtreeVerts v).card : ℝ) := by
    exact_mod_cast cs.sum_epsVal_eq_card_subtreeVerts hℓ hG hv hv2
  rw [treeBeta_def, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hsum_real, sum_const, nsmul_eq_mul]

/-- For `v ∈ D` with `2 ≤ deg_G(v)`, `β(T_v) = treeBetaNat v * α`. -/
theorem treeBeta_eq_treeBetaNat_mul_alpha (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hv2 : 2 ≤ G.degree v) :
    cs.treeBeta v = (cs.treeBetaNat v : ℝ) * alphaVal ℓ := by
  rw [cs.treeBeta_eq_sum_sub_eps hℓ hG hv hv2, treeBetaNat_def, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun x hx ↦
    cs.vertexWeight_sub_eps_eq hℓ hG (cs.mem_subtreeVerts.mp hx).2.1

/-- For `v ∈ D` with `2 ≤ deg_G(v)`, `0 ≤ β(T_v)`. -/
theorem treeBeta_nonneg_of_two_le_degree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v : V} (hv : v ∈ cs.setD)
    (hv2 : 2 ≤ G.degree v) : 0 ≤ cs.treeBeta v := by
  rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hv hv2]
  exact mul_nonneg (Nat.cast_nonneg _) (alphaVal_pos (by omega)).le

end CoreSetup

end Papers.arxiv_2506_09767
