module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_03789.Basic
public import Papers.arxiv_2512_03789.BalancedLabelings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum 3-Coloring Diameter of Trees: Universal Lower Bound and Structural Reduction

This module formalizes Section 5 (`sec:minimum-3-coloring-diameter`, Lemmas 5.1--5.5 and
Corollary 5.6) of `arXiv:2512.03789`, establishing the universal lower bound $\lfloor 3n/2 \rfloor$
on the 3-coloring diameter of an $n$-vertex tree and proving that every tree on $n \ge 7$ vertices
achieving this minimum diameter is isomorphic either to the star $K_{1, n-1}$ or to a double star
$S(a, b)$ with $|a - b| \le 4$.

## Main declarations

- `Papers.arxiv_2512_03789.sphereAt` and `Papers.arxiv_2512_03789.outsideBall`: the distance
  layers $N_i(v)$ and $N_{\ge i}(v)$.
- `Papers.arxiv_2512_03789.three_mul_div_two_le_diam_threeColoringGraph`: universal lower bound
  $\lfloor 3n/2 \rfloor \le \mathrm{diam}(\mathcal{C}_3(T))$ (`lem:universal-lower-bound`).
- `Papers.arxiv_2512_03789.succ_three_mul_div_two_le_diam_of_small_second_neighborhood` and
  `Papers.arxiv_2512_03789.succ_three_mul_div_two_le_diam_of_large_second_neighborhood`:
  strict lower bounds when a leaf has small $N_2(v)$ or large $N_{\ge 4}(v)$
  (`lem:small-2-neighborhood`, `lem:large-2-neighborhood`).
- `Papers.arxiv_2512_03789.three_mul_div_two_lt_diam_doubleStar`,
  `Papers.arxiv_2512_03789.diam_le_three_of_neighborhood_bounds`, and
  `Papers.arxiv_2512_03789.isStar_or_balancedDoubleStar_of_diam_eq_min`: structural reduction
  for trees achieving minimum 3-coloring diameter (`lem:unbalanced-double-star`,
  `lem:reduction-diameter-3`, `cor:minimum-3-coloring-diameter`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

variable {V : Type*}

/-- The distance layer $N_i(v) = \{x \in V(G) : \mathrm{dist}_G(v, x) = i\}$. -/
noncomputable def sphereAt [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun x ↦ G.dist v x = i

/-- The outer distance layer $N_{\ge i}(v) = \{x \in V(G) : \mathrm{dist}_G(v, x) \ge i\}$. -/
noncomputable def outsideBall [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun x ↦ i ≤ G.dist v x

@[simp, grind =]
lemma mem_sphereAt [Fintype V] {G : SimpleGraph V} {v x : V} {i : ℕ} :
    x ∈ sphereAt G v i ↔ G.dist v x = i := by
  simp [sphereAt]

@[simp, grind =]
lemma mem_outsideBall [Fintype V] {G : SimpleGraph V} {v x : V} {i : ℕ} :
    x ∈ outsideBall G v i ↔ i ≤ G.dist v x := by
  simp [outsideBall]

private lemma isPath_dist_eq {T : SimpleGraph V} (hT : T.IsTree) {u w : V}
    {p : T.Walk u w} (hp : p.IsPath) : T.dist u w = p.length := by
  obtain ⟨q, hq, hq_dist⟩ := (hT.connected u w).exists_path_of_dist
  exact (hT.existsUnique_path u w).unique hp hq ▸ hq_dist.symm

private lemma leaf_dist_eq_add_one {T : SimpleGraph V} (hT : T.IsTree) {v u x : V}
    (hu_uniq : ∀ w : V, T.Adj v w → w = u) (hxv : x ≠ v) :
    T.dist v x = T.dist u x + 1 := by
  obtain ⟨p, hp, hp_dist⟩ := (hT.connected v x).exists_path_of_dist
  cases p with
  | nil => exact absurd rfl hxv
  | @cons _ w _ hvw q =>
    have hwu : w = u := hu_uniq w hvw
    subst hwu
    rw [← hp_dist, isPath_dist_eq hT hp.of_cons, Walk.length_cons]

private lemma sphereAt_one_of_leaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {v u : V}
    (hvu : T.Adj v u) (hu_uniq : ∀ w : V, T.Adj v w → w = u) :
    sphereAt T v 1 = {u} := by
  ext x
  simp only [mem_sphereAt, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ T.dist_eq_one_iff_adj.mpr hvu⟩
  by_cases hxv : x = v
  · subst hxv; simp at hx
  · rw [leaf_dist_eq_add_one hT hu_uniq hxv] at hx
    exact ((hT.connected u x).dist_eq_zero_iff.mp (by omega)).symm

private lemma mem_sphereAt_two_of_leaf_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u x : V} (hvu : T.Adj v u) (hu_uniq : ∀ w : V, T.Adj v w → w = u) :
    x ∈ sphereAt T v 2 ↔ T.Adj u x ∧ x ≠ v := by
  rw [mem_sphereAt]
  by_cases hxv : x = v
  · subst hxv; simp
  · rw [leaf_dist_eq_add_one hT hu_uniq hxv]
    refine ⟨fun h ↦ ⟨?_, hxv⟩, fun ⟨hux, _⟩ ↦ by rw [T.dist_eq_one_iff_adj.mpr hux]⟩
    have hux1 : T.dist u x = 1 := by omega
    obtain ⟨p, _, hp_dist⟩ := (hT.connected u x).exists_path_of_dist
    rw [hux1] at hp_dist
    rcases p with _ | ⟨huy, _ | _⟩ <;> simp_all

private lemma card_partition_four_of_leaf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {v u : V} (hvu : T.Adj v u) (hu_uniq : ∀ w : V, T.Adj v w → w = u) :
    Fintype.card V =
      2 + (sphereAt T v 2).card + (sphereAt T v 3).card + (outsideBall T v 4).card := by
  classical
  have h1 : sphereAt T v 1 = {u} := sphereAt_one_of_leaf hT hvu hu_uniq
  have hdisj : Disjoint ({v, u} : Finset V)
      (sphereAt T v 2 ∪ sphereAt T v 3 ∪ outsideBall T v 4) := by
    rw [Finset.disjoint_left]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      mem_sphereAt, mem_outsideBall] at hx ⊢
    rcases hx with rfl | rfl
    · simp
    · rw [T.dist_eq_one_iff_adj.mpr hvu]; omega
  have hunion :
      ({v, u} : Finset V) ∪ (sphereAt T v 2 ∪ sphereAt T v 3 ∪ outsideBall T v 4) =
        Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_sphereAt,
      mem_outsideBall, Finset.mem_univ, iff_true]
    have hd : T.dist v x = 0 ∨ T.dist v x = 1 ∨ T.dist v x = 2 ∨ T.dist v x = 3 ∨
        4 ≤ T.dist v x := by omega
    rcases hd with hd0 | hd1 | hd2 | hd3 | hd4
    · left; left; exact ((hT.connected v x).dist_eq_zero_iff.mp hd0).symm
    · left; right; have hx1 := mem_sphereAt.mpr hd1; rw [h1, Finset.mem_singleton] at hx1; exact hx1
    · right; left; left; exact hd2
    · right; left; right; exact hd3
    · right; right; exact hd4
  have hd23 : Disjoint (sphereAt T v 2) (sphereAt T v 3) := by
    rw [Finset.disjoint_left]; intro x h2 h3; simp at h2 h3; omega
  have hd234 : Disjoint (sphereAt T v 2 ∪ sphereAt T v 3) (outsideBall T v 4) := by
    rw [Finset.disjoint_left]; intro x h23 h4; simp at h23 h4; omega
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd234,
    Finset.card_union_of_disjoint hd23, Finset.card_pair (T.ne_of_adj hvu),
    Finset.card_univ] at htot
  omega

private lemma sum_two_sets_const [Fintype V] [DecidableEq V] (S : Finset V) (f : V → ℕ)
    (c₁ c₂ : ℕ) (h1 : ∀ x ∈ S, f x = c₁) (h2 : ∀ x ∈ Finset.univ \ S, f x = c₂) :
    ∑ x : V, f x = S.card * c₁ + (Finset.univ \ S).card * c₂ := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_const, Finset.sum_const]
  simp only [smul_eq_mul]

/-- Universal lower bound (`lem:universal-lower-bound`): every $n$-vertex tree $T$ satisfies
$\mathrm{diam}(\mathcal{C}_3(T)) \ge \lfloor 3n/2 \rfloor$. -/
theorem three_mul_div_two_le_diam_threeColoringGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : 3 * Fintype.card V / 2 ≤ (threeColoringGraph T).diam := by
  classical
  set n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr hT.connected.nonempty
  obtain ⟨U₁, _, hU₁_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := (n + 1) / 2)
      (by rw [Finset.card_univ]; omega)
  let h : V → ℤ := fun u ↦ if u ∈ U₁ then 1 else 2
  have hh_lab : IsLabeling T h := fun _ _ _ ↦ by dsimp [h]; split_ifs <;> norm_num
  have hU₁_compl : (Finset.univ \ U₁).card = n - (n + 1) / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU₁_card]
  have hnot : ∀ u ∈ Finset.univ \ U₁, u ∉ U₁ := fun u hu ↦ (Finset.mem_sdiff.mp hu).2
  have hnorm : l1Norm h = 3 * n / 2 := by
    rw [l1Norm_def, sum_two_sets_const U₁ _ 1 2
      (fun u hu ↦ by simp [h, hu]) (fun u hu ↦ by simp [h, hnot u hu]),
      hU₁_card, hU₁_compl]; omega
  have hnorm_sub : l1Norm (fun u ↦ h u - 3) = 2 * ((n + 1) / 2) + (n - (n + 1) / 2) := by
    rw [l1Norm_def, sum_two_sets_const U₁ _ 2 1
      (fun u hu ↦ by simp [h, hu]) (fun u hu ↦ by simp [h, hnot u hu]),
      hU₁_card, hU₁_compl]; omega
  have hnorm_add : l1Norm (fun u ↦ h u + 3) = 4 * ((n + 1) / 2) + 5 * (n - (n + 1) / 2) := by
    rw [l1Norm_def, sum_two_sets_const U₁ _ 4 5
      (fun u hu ↦ by simp [h, hu]) (fun u hu ↦ by simp [h, hnot u hu]),
      hU₁_card, hU₁_compl]; omega
  have hbal : IsBalanced T h :=
    isBalanced_iff_le_sub_three_and_add_three.mpr ⟨hh_lab, by omega, by omega⟩
  exact hnorm ▸ l1Norm_le_diam_of_isBalanced hT hbal

private lemma leaf_one_two_three_bound [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {v u : V} (hvu : T.Adj v u) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    {S₁ S₃ : Finset V} (hs2_sub : sphereAt T v 2 ⊆ S₁)
    (hdisj_vu_1 : Disjoint ({v, u} : Finset V) S₁)
    (hdisj_vu1_3 : Disjoint (({v, u} : Finset V) ∪ S₁) S₃)
    (hno_edge_13 : ∀ x ∈ S₁, ∀ y, T.Adj x y → y ∉ S₃)
    (hsub_ok : 1 + S₁.card + 3 * S₃.card + 2 * (Fintype.card V - (2 + S₁.card + S₃.card)) ≤
      7 + S₁.card * 2 + (Fintype.card V - (2 + S₁.card + S₃.card))) :
    1 + S₁.card + 3 * S₃.card + 2 * (Fintype.card V - (2 + S₁.card + S₃.card)) ≤
      (threeColoringGraph T).diam := by
  have hvu_ne : v ≠ u := T.ne_of_adj hvu
  set n := Fintype.card V
  let P := ({v, u} : Finset V) ∪ S₁ ∪ S₃
  have hP_card : P.card = 2 + S₁.card + S₃.card := by
    rw [Finset.card_union_of_disjoint hdisj_vu1_3, Finset.card_union_of_disjoint hdisj_vu_1,
      Finset.card_pair hvu_ne]
  let S₂ := Finset.univ \ P
  have hS₂_card : S₂.card = n - (2 + S₁.card + S₃.card) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hP_card]
  let h : V → ℤ := fun x ↦
    if x = v then -1 else if x = u then 0 else if x ∈ S₁ then 1 else if x ∈ S₃ then 3 else 2
  have hstep : ∀ x y, T.Adj x y → h x ≤ h y + 1 := by
    intro x y hxy
    by_cases hxv : x = v
    · subst hxv; obtain rfl := hu_uniq y hxy; simp [h, hvu_ne.symm]
    · by_cases hyv : y = v
      · subst hyv; obtain rfl := hu_uniq x hxy.symm; simp [h, hvu_ne.symm]
      · by_cases hxu : x = u
        · subst hxu
          have hy1 := hs2_sub ((mem_sphereAt_two_of_leaf_iff hT hvu hu_uniq).mpr ⟨hxy, hyv⟩)
          simp [h, hvu_ne.symm, hyv, T.ne_of_adj hxy.symm, hy1]
        · by_cases hyu : y = u
          · subst hyu
            have hx1 := hs2_sub ((mem_sphereAt_two_of_leaf_iff hT hvu hu_uniq).mpr ⟨hxy.symm, hxv⟩)
            simp [h, hvu_ne.symm, hxv, T.ne_of_adj hxy, hx1]
          · by_cases hx1 : x ∈ S₁
            · have hy3 : y ∉ S₃ := hno_edge_13 x hx1 y hxy
              simp only [h, hxv, hyv, hxu, hyu, hx1, hy3, ↓reduceIte]; split_ifs <;> omega
            · by_cases hy1 : y ∈ S₁
              · have hx3 : x ∉ S₃ := hno_edge_13 y hy1 x hxy.symm
                simp only [h, hxv, hyv, hxu, hyu, hx1, hy1, hx3, ↓reduceIte]; omega
              · simp only [h, hxv, hyv, hxu, hyu, hx1, hy1, ↓reduceIte]; split_ifs <;> omega
  have hh_lab : IsLabeling T h := fun x y hxy ↦
    abs_le.mpr ⟨by linarith [hstep y x hxy.symm], by linarith [hstep x y hxy]⟩
  have hval_1 : ∀ x ∈ S₁, h x = 1 := fun x hx ↦ by
    have hnot : x ∉ ({v, u} : Finset V) := fun hm ↦ Finset.disjoint_left.mp hdisj_vu_1 hm hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [h, hnot.1, hnot.2, hx]
  have hval_3 : ∀ x ∈ S₃, h x = 3 := fun x hx ↦ by
    have hnot : x ∉ ({v, u} : Finset V) ∪ S₁ := fun hm ↦ Finset.disjoint_left.mp hdisj_vu1_3 hm hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [h, hnot.1.1, hnot.1.2, hnot.2, hx]
  have hval_2 : ∀ x ∈ S₂, h x = 2 := fun x hx ↦ by
    simp only [S₂, P, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hx
    simp [h, hx.1.1.1, hx.1.1.2, hx.1.2, hx.2]
  have hsum5 : ∀ (f : V → ℕ) (c1 c3 c2 : ℕ),
      (∀ x ∈ S₁, f x = c1) → (∀ x ∈ S₃, f x = c3) → (∀ x ∈ S₂, f x = c2) →
      ∑ x : V, f x = f v + f u + S₁.card * c1 + S₃.card * c3 + S₂.card * c2 := by
    intro f c1 c3 c2 h1 h3 h2
    conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ P)]
    rw [Finset.sum_union Finset.disjoint_sdiff]
    simp only [P]
    rw [Finset.sum_union hdisj_vu1_3, Finset.sum_union hdisj_vu_1, Finset.sum_pair hvu_ne,
      Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, Finset.sum_congr rfl h2,
      Finset.sum_const, Finset.sum_const, Finset.sum_const]
    simp only [smul_eq_mul]
  have hnorm : l1Norm h = 1 + S₁.card + 3 * S₃.card + 2 * (n - (2 + S₁.card + S₃.card)) := by
    rw [l1Norm_def, hsum5 _ 1 3 2 (fun x hx ↦ by simp [hval_1 x hx])
      (fun x hx ↦ by simp [hval_3 x hx]) (fun x hx ↦ by simp [hval_2 x hx]),
      hS₂_card, show (h v).natAbs = 1 by simp [h],
      show (h u).natAbs = 0 by simp [h, hvu_ne.symm]]; omega
  have hnorm_sub : l1Norm (fun x ↦ h x - 3) = 7 + S₁.card * 2 + (n - (2 + S₁.card + S₃.card)) := by
    rw [l1Norm_def, hsum5 _ 2 0 1 (fun x hx ↦ by simp [hval_1 x hx])
      (fun x hx ↦ by simp [hval_3 x hx]) (fun x hx ↦ by simp [hval_2 x hx]),
      hS₂_card, show (h v - 3).natAbs = 4 by simp [h],
      show (h u - 3).natAbs = 3 by simp [h, hvu_ne.symm]]; omega
  have hnorm_add : l1Norm (fun x ↦ h x + 3) =
      5 + S₁.card * 4 + S₃.card * 6 + (n - (2 + S₁.card + S₃.card)) * 5 := by
    rw [l1Norm_def, hsum5 _ 4 6 5 (fun x hx ↦ by simp [hval_1 x hx])
      (fun x hx ↦ by simp [hval_3 x hx]) (fun x hx ↦ by simp [hval_2 x hx]),
      hS₂_card, show (h v + 3).natAbs = 2 by simp [h],
      show (h u + 3).natAbs = 3 by simp [h, hvu_ne.symm]]
  exact hnorm ▸ l1Norm_le_diam_of_isBalanced hT
    (isBalanced_iff_le_sub_three_and_add_three.mpr ⟨hh_lab, by omega, by omega⟩)

/-- Small second-neighborhood bound (`lem:small-2-neighborhood`): if a tree $T$ on $n$ vertices has
a leaf $v$ with $|N_2(v)| + 4 \le \lceil n/2 \rceil$, then
$\mathrm{diam}(\mathcal{C}_3(T)) \ge \lfloor 3n/2 \rfloor + 1$. -/
theorem succ_three_mul_div_two_le_diam_of_small_second_neighborhood [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hleaf : ∃ v : V, T.IsLeaf v ∧ (sphereAt T v 2).card + 4 ≤ (Fintype.card V + 1) / 2) :
    3 * Fintype.card V / 2 + 1 ≤ (threeColoringGraph T).diam := by
  classical
  obtain ⟨v, hv_leaf, hs2_le⟩ := hleaf
  obtain ⟨u, hvu, hu_uniq⟩ := hv_leaf
  have hdisj_vu : Disjoint ({v, u} : Finset V) (sphereAt T v 2) := by
    rw [Finset.disjoint_left]; intro x hx h2
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_sphereAt] at hx h2
    rcases hx with rfl | rfl
    · simp at h2
    · rw [T.dist_eq_one_iff_adj.mpr hvu] at h2; omega
  let base := ({v, u} : Finset V) ∪ sphereAt T v 2
  have hbase_card : base.card = 2 + (sphereAt T v 2).card := by
    rw [Finset.card_union_of_disjoint hdisj_vu, Finset.card_pair (T.ne_of_adj hvu)]
  let rem := Finset.univ \ base
  have hrem_card : rem.card = Fintype.card V - (2 + (sphereAt T v 2).card) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hbase_card]
  obtain ⟨A, hA_sub, hA_card⟩ :=
    Finset.exists_subset_card_eq (s := rem)
      (by omega : (Fintype.card V + 1) / 2 - 4 - (sphereAt T v 2).card ≤ rem.card)
  let S₁ := sphereAt T v 2 ∪ A
  have hdisj_s2A : Disjoint (sphereAt T v 2) A := by
    rw [Finset.disjoint_left]; intro x hx2 hxA
    have := hA_sub hxA; simp only [rem, base, Finset.mem_sdiff, Finset.mem_union] at this
    exact this.2 (Or.inr hx2)
  have hS₁_card : S₁.card = (Fintype.card V + 1) / 2 - 4 := by
    rw [Finset.card_union_of_disjoint hdisj_s2A, hA_card]; omega
  have hdisj_vu_S₁ : Disjoint ({v, u} : Finset V) S₁ := by
    rw [Finset.disjoint_left]; rintro x hvu_x hS₁_x
    rcases Finset.mem_union.mp hS₁_x with hx2 | hxA
    · exact Finset.disjoint_left.mp hdisj_vu hvu_x hx2
    · have := hA_sub hxA; simp only [rem, base, Finset.mem_sdiff, Finset.mem_union] at this
      exact this.2 (Or.inl hvu_x)
  have hbnd := leaf_one_two_three_bound (S₃ := ∅) hT hvu hu_uniq Finset.subset_union_left
    hdisj_vu_S₁ (Finset.disjoint_empty_right _) (fun _ _ _ _ ↦ by simp)
    (by rw [hS₁_card]; simp; omega)
  rw [hS₁_card] at hbnd; simp only [Finset.card_empty] at hbnd; omega

/-- Large second-neighborhood bound (`lem:large-2-neighborhood`): if a tree $T$ on $n$ vertices has
a leaf $v$ and an integer $k \ge 1$ with $|N_2(v)| + 4 = \lceil n/2 \rceil + k$ and
$|N_{\ge 4}(v)| \ge k$, then $\mathrm{diam}(\mathcal{C}_3(T)) \ge \lfloor 3n/2 \rfloor + 1$. -/
theorem succ_three_mul_div_two_le_diam_of_large_second_neighborhood [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hleaf : ∃ (v : V) (k : ℕ), T.IsLeaf v ∧ 1 ≤ k ∧
      (sphereAt T v 2).card + 4 = (Fintype.card V + 1) / 2 + k ∧
      k ≤ (outsideBall T v 4).card) :
    3 * Fintype.card V / 2 + 1 ≤ (threeColoringGraph T).diam := by
  classical
  obtain ⟨v, k, hv_leaf, hk1, hs2_eq, hs4_ge⟩ := hleaf
  obtain ⟨u, hvu, hu_uniq⟩ := hv_leaf
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Finset.exists_subset_card_eq hs4_ge
  have hpart := card_partition_four_of_leaf hT hvu hu_uniq
  have hdisj_vu_2 : Disjoint ({v, u} : Finset V) (sphereAt T v 2) := by
    rw [Finset.disjoint_left]; intro x hx h2
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_sphereAt] at hx h2
    rcases hx with rfl | rfl
    · simp at h2
    · rw [T.dist_eq_one_iff_adj.mpr hvu] at h2; omega
  have hdisj_vu2_3 : Disjoint (({v, u} : Finset V) ∪ sphereAt T v 2) S₃ := by
    rw [Finset.disjoint_left]; intro x hx h3
    have h4 := mem_outsideBall.mp (hS₃_sub h3)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_sphereAt] at hx
    rcases hx with (rfl | rfl) | h2
    · simp at h4
    · rw [T.dist_eq_one_iff_adj.mpr hvu] at h4; omega
    · omega
  have hno_edge : ∀ x ∈ sphereAt T v 2, ∀ y, T.Adj x y → y ∉ S₃ := by
    intro x hx y hxy hy3
    have hdy : T.dist v y ≤ 3 := calc
      T.dist v y ≤ T.dist v x + T.dist x y := hT.connected.dist_triangle
      _ = 2 + 1 := by rw [mem_sphereAt.mp hx, T.dist_eq_one_iff_adj.mpr hxy]
      _ = 3 := rfl
    have := mem_outsideBall.mp (hS₃_sub hy3); omega
  have hbnd := leaf_one_two_three_bound hT hvu hu_uniq Finset.Subset.rfl
    hdisj_vu_2 hdisj_vu2_3 hno_edge (by rw [hS₃_card]; omega)
  rw [hS₃_card] at hbnd; omega

section StructuralReduction

variable {V : Type*}

private lemma unbalanced_doubleStar_of_add_five_le {a b : ℕ} (ha : 1 ≤ a) (hab : a + 5 ≤ b) :
    3 * (a + b + 2) / 2 < (threeColoringGraph (SimpleGraph.doubleStar a b)).diam := by
  classical
  let T := SimpleGraph.doubleStar a b
  have hT : T.IsTree := SimpleGraph.isTree_doubleStar a b
  have hcard : Fintype.card (Option (Fin a) ⊕ Option (Fin b)) = a + b + 2 := by simp; omega
  let v : Option (Fin a) ⊕ Option (Fin b) := Sum.inl (some ⟨0, ha⟩)
  let u : Option (Fin a) ⊕ Option (Fin b) := Sum.inl none
  have hvu : T.Adj v u := by simp [T, v, u]
  have hu_uniq : ∀ w, T.Adj v w → w = u := by
    intro w hw; rcases w with (_ | i) | (_ | j) <;> simp_all [T, v, u]
  have hv_leaf : T.IsLeaf v := ⟨u, hvu, hu_uniq⟩
  have hs2 : sphereAt T v 2 = Finset.univ.filter fun x ↦
      x = Sum.inr none ∨ ∃ i : Fin a, x = Sum.inl (some i) ∧ i ≠ ⟨0, ha⟩ := by
    ext x
    rw [mem_sphereAt_two_of_leaf_iff hT hvu hu_uniq, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    cases x with
    | inl x => cases x <;> simp [T, u, v]
    | inr x => cases x <;> simp [T, u, v]
  have hs2_card : (sphereAt T v 2).card = a := by
    rw [hs2]
    let e : Fin a ≃ {x : Option (Fin a) ⊕ Option (Fin b) //
        x = Sum.inr none ∨ ∃ i : Fin a, x = Sum.inl (some i) ∧ i ≠ ⟨0, ha⟩} :=
      { toFun := fun i ↦ if hi : i = ⟨0, ha⟩ then ⟨Sum.inr none, Or.inl rfl⟩
          else ⟨Sum.inl (some i), Or.inr ⟨i, rfl, hi⟩⟩
        invFun := fun x ↦ match x.1 with
          | Sum.inl (some i) => i
          | _ => ⟨0, ha⟩
        left_inv := fun i ↦ by by_cases hi : i = ⟨0, ha⟩ <;> simp [hi]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases hx with rfl | ⟨i, rfl, hi⟩
          · simp
          · by_cases hi' : i = ⟨0, ha⟩
            · exact absurd hi' hi
            · simp [hi'] }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
  have hge := succ_three_mul_div_two_le_diam_of_small_second_neighborhood hT
    ⟨v, hv_leaf, by omega⟩
  dsimp only [T] at hge
  rw [hcard] at hge
  omega

/-- Unbalanced double stars fail to minimize 3-coloring diameter (`lem:unbalanced-double-star`):
if $a, b \ge 1$ and $|a - b| > 4$, then
$\mathrm{diam}(\mathcal{C}_3(S(a, b))) > \lfloor 3(a + b + 2)/2 \rfloor$. -/
theorem three_mul_div_two_lt_diam_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 4 < Int.natAbs ((a : ℤ) - b)) :
    3 * (a + b + 2) / 2 < (threeColoringGraph (SimpleGraph.doubleStar a b)).diam := by
  have hcases : a + 5 ≤ b ∨ b + 5 ≤ a := by omega
  rcases hcases with h1 | h2
  · exact unbalanced_doubleStar_of_add_five_le ha h1
  · rw [diam_threeColoringGraph_congr (SimpleGraph.doubleStarCommIso a b), add_comm a b]
    exact unbalanced_doubleStar_of_add_five_le hb h2

private lemma exists_max_dist_leaves [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hdiam : 4 ≤ T.diam) :
    ∃ v w : V, T.degree v = 1 ∧ T.degree w = 1 ∧ T.dist v w = T.diam := by
  obtain ⟨v, w, hvw_diam⟩ := @SimpleGraph.exists_dist_eq_diam V T hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ :=
    (@connected_iff_ediam_ne_top V T hT.connected.nonempty (Finite.of_fintype V)).mp hT.connected
  have his_leaf : ∀ a b : V, 4 ≤ T.dist a b → T.dist a b = T.diam → T.degree a = 1 := by
    intro a b hdab _
    obtain ⟨p, hp, hp_dist⟩ := (hT.connected a b).exists_path_of_dist
    have hp_not_nil : ¬p.Nil := by rw [Walk.not_nil_iff_lt_length]; omega
    refine degree_eq_one_iff_existsUnique_adj.mpr ⟨p.snd, p.adj_snd hp_not_nil, fun a' ha' ↦ ?_⟩
    by_contra hne_snd
    have ha'_not_supp : a' ∉ p.support := fun hsupp ↦
      hne_snd (hT.isAcyclic.eq_snd_of_adj_start hp ha' hsupp)
    have hp' : (Walk.cons ha'.symm p).IsPath := Walk.IsPath.cons hp ha'_not_supp
    have hd' : T.dist a' b = p.length + 1 := by rw [isPath_dist_eq hT hp', Walk.length_cons]
    have hle : T.dist a' b ≤ T.diam := dist_le_diam hed
    omega
  exact ⟨v, w, his_leaf v w (hvw_diam ▸ hdiam) hvw_diam,
    his_leaf w v (by rw [dist_comm, hvw_diam]; exact hdiam) (by rw [dist_comm]; exact hvw_diam),
    hvw_diam⟩

private lemma diam_le_three_of_neighborhood_bounds_aux [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 7 ≤ Fintype.card V)
    (hbnd : ∀ v : V, T.degree v = 1 →
      (Fintype.card V + 1) / 2 < (sphereAt T v 2).card + 4 ∧
      (outsideBall T v 4).card + (Fintype.card V + 1) / 2 < (sphereAt T v 2).card + 4) :
    T.diam ≤ 3 := by
  classical
  by_contra hnot_le
  have hdiam4 : 4 ≤ T.diam := by omega
  obtain ⟨v₀, w₀, hv₀_deg, hw₀_deg, hvw₀_dist⟩ := exists_max_dist_leaves hT hdiam4
  have hcontra_of_le : ∀ v w : V, T.degree v = 1 → T.degree w = 1 → 4 ≤ T.dist v w →
      (sphereAt T v 2).card ≤ (sphereAt T w 2).card → False := by
    intro v w hv_deg hw_deg hδ_ge hs2_le
    obtain ⟨p, hp, hp_dist⟩ := (hT.connected v w).exists_path_of_dist
    set δ := T.dist v w
    have hpr : p.reverse.IsPath := hp.reverse
    have hpr_len : p.reverse.length = δ := by simp [hp_dist]
    have hpr_nnil : ¬p.reverse.Nil := by rw [Walk.not_nil_iff_lt_length]; omega
    set x := p.reverse.snd
    have hwx : T.Adj w x := p.reverse.adj_snd hpr_nnil
    obtain ⟨w', _, hw'_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hw_deg
    have hx_uniq : ∀ z, T.Adj w z → z = x := fun z hz ↦
      (hw'_uniq z hz).trans (hw'_uniq x hwx).symm
    have htail1_nnil : ¬p.reverse.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length]; have := Walk.length_tail_add_one hpr_nnil; omega
    set y := p.reverse.tail.snd
    have hxy : T.Adj x y := p.reverse.tail.adj_snd htail1_nnil
    have htail1_path : p.reverse.tail.IsPath := hpr.tail
    have htail1_len : p.reverse.tail.length = δ - 1 := by
      have := Walk.length_tail_add_one hpr_nnil; omega
    have hdx : T.dist v x = δ - 1 := by
      rw [dist_comm, isPath_dist_eq hT htail1_path, htail1_len]
    have hs2w : sphereAt T w 2 = T.neighborFinset x \ {w} := by
      ext z; rw [mem_sphereAt_two_of_leaf_iff hT hwx hx_uniq, Finset.mem_sdiff,
        mem_neighborFinset, Finset.mem_singleton]
    have hs2w_card : (sphereAt T w 2).card = T.degree x - 1 := by
      rw [hs2w, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        (by simp [mem_neighborFinset, hwx.symm])), Finset.card_singleton,
        card_neighborFinset_eq_degree]
    have hy_mem : y ∈ T.neighborFinset x := by simp [mem_neighborFinset, hxy]
    have hneigh_sub : ∀ z ∈ T.neighborFinset x \ {y}, T.dist v z = δ := by
      intro z hz
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hz
      have hz_not_supp : z ∉ p.reverse.tail.support := fun hsupp ↦
        hz.2 (hT.isAcyclic.eq_snd_of_adj_start htail1_path hz.1 hsupp)
      have htail2 : (Walk.cons hz.1.symm p.reverse.tail).IsPath :=
        Walk.IsPath.cons htail1_path hz_not_supp
      rw [dist_comm, isPath_dist_eq hT htail2, Walk.length_cons, htail1_len]; omega
    have hv_bnd := (hbnd v hv_deg).2
    by_cases hδ4 : δ = 4
    · have hsub : T.neighborFinset x \ {y} ⊆ outsideBall T v 4 := by
        intro z hz; rw [mem_outsideBall, hneigh_sub z hz]; omega
      have hcard_ge : T.degree x - 1 ≤ (outsideBall T v 4).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy_mem),
          Finset.card_singleton, card_neighborFinset_eq_degree] at h1; exact h1
      omega
    · have hsub : insert x (T.neighborFinset x \ {y}) ⊆ outsideBall T v 4 := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · rw [mem_outsideBall]; omega
        · rw [mem_outsideBall, hneigh_sub z hz']; omega
      have hcard_ge : T.degree x ≤ (outsideBall T v 4).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy_mem),
          Finset.card_singleton, card_neighborFinset_eq_degree] at h1
        have hdeg_pos : 1 ≤ T.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, by simp [mem_neighborFinset, hwx.symm]⟩
        omega
      omega
  by_cases hle : (sphereAt T v₀ 2).card ≤ (sphereAt T w₀ 2).card
  · exact hcontra_of_le v₀ w₀ hv₀_deg hw₀_deg (hvw₀_dist ▸ hdiam4) hle
  · exact hcontra_of_le w₀ v₀ hw₀_deg hv₀_deg (by rwa [dist_comm, hvw₀_dist]) (by omega)

/-- Diameter-3 reduction (`lem:reduction-diameter-3`): if a tree $T$ on $n \ge 7$ vertices
satisfies $\lceil n/2 \rceil < |N_2(v)| + 4$ and $|N_{\ge 4}(v)| + \lceil n/2 \rceil < |N_2(v)| + 4$
for every leaf $v$, then $\mathrm{diam}(T) \le 3$. -/
theorem diam_le_three_of_neighborhood_bounds [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hn : 7 ≤ Fintype.card V)
    (hbnd : ∀ v : V, T.IsLeaf v →
      (Fintype.card V + 1) / 2 < (sphereAt T v 2).card + 4 ∧
      (outsideBall T v 4).card + (Fintype.card V + 1) / 2 < (sphereAt T v 2).card + 4) :
    T.diam ≤ 3 := by
  classical
  exact diam_le_three_of_neighborhood_bounds_aux hT hn fun v hv ↦
    hbnd v (SimpleGraph.isLeaf_iff_degree_eq_one.mpr hv)

private lemma isStar_or_doubleStar_of_diam_le_three [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 7 ≤ Fintype.card V) (hdiam : T.diam ≤ 3) :
    Nonempty (T ≃g SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) ∨
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 2 = Fintype.card V ∧
        Nonempty (T ≃g SimpleGraph.doubleStar a b) := by
  classical
  set n := Fintype.card V
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hed : T.ediam ≠ ⊤ :=
    (@connected_iff_ediam_ne_top V T hT.connected.nonempty (Finite.of_fintype V)).mp hT.connected
  have hno_tri : ∀ u₁ u₂ u₃ : V, T.Adj u₁ u₂ → T.Adj u₂ u₃ → T.Adj u₁ u₃ → False := by
    intro u₁ u₂ u₃ h12 h23 h13
    have hp1 : (Walk.cons h12 (Walk.cons h23 Walk.nil)).IsPath := by
      simp [Walk.cons_isPath_iff, T.ne_of_adj h12, T.ne_of_adj h23, T.ne_of_adj h13]
    have hp2 : (Walk.cons h13 Walk.nil).IsPath := by
      simp [Walk.cons_isPath_iff, T.ne_of_adj h13]
    have heq := congrArg Walk.length ((hT.existsUnique_path u₁ u₃).unique hp1 hp2); simp at heq
  have hno_quad : ∀ u₁ u₂ u₃ u₄ : V,
      T.Adj u₁ u₂ → T.Adj u₂ u₃ → T.Adj u₁ u₄ → T.Adj u₄ u₃ → u₁ ≠ u₃ → u₂ ≠ u₄ → False := by
    intro u₁ u₂ u₃ u₄ h12 h23 h14 h43 h13 h24
    have hp1 : (Walk.cons h12 (Walk.cons h23 Walk.nil)).IsPath := by
      simp [Walk.cons_isPath_iff, T.ne_of_adj h12, T.ne_of_adj h23, h13]
    have hp2 : (Walk.cons h14 (Walk.cons h43 Walk.nil)).IsPath := by
      simp [Walk.cons_isPath_iff, T.ne_of_adj h14, T.ne_of_adj h43, h13]
    exact h24 (congrArg Walk.snd ((hT.existsUnique_path u₁ u₃).unique hp1 hp2))
  by_cases hdiam2 : T.diam ≤ 2
  · left
    obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨c, hvc, hc_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have huniv : T.IsUniversal c := by
      intro x hxc
      by_cases hxv : x = v
      · exact hxv ▸ hvc.symm
      · have hdist : T.dist v x ≤ 2 := (dist_le_diam hed).trans hdiam2
        obtain ⟨p, _, hp_dist⟩ := (hT.connected v x).exists_path_of_dist
        cases p with
        | nil => exact absurd rfl hxv
        | @cons _ y _ hvy q =>
          have hyc : y = c := hc_uniq y hvy
          subst hyc
          cases q with
          | nil => exact absurd rfl hxc
          | @cons _ z _ hcz r =>
            cases r with
            | nil => exact hcz
            | cons _ _ => simp at hp_dist; omega
    have hT_eq : T = SimpleGraph.starGraph c :=
      eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three
    let e0 : V ≃ Fin n := Fintype.equivFin V
    let r0 : Fin n := ⟨0, by omega⟩
    let e : V ≃ Fin n := e0.trans (Equiv.swap (e0 c) r0)
    have hec : e c = r0 := by simp [e]
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    rw [hT_eq, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (h | h) <;> [left; right] <;> exact e.injective (h.trans hec.symm)
    · rintro (rfl | rfl) <;> [left; right] <;> exact hec
  · right
    have hdiam3 : T.diam = 3 := by omega
    obtain ⟨v, w, hvw_dist⟩ := @SimpleGraph.exists_dist_eq_diam V T hT.connected.nonempty
    rw [hdiam3] at hvw_dist
    obtain ⟨p, hp, hp_dist⟩ := (hT.connected v w).exists_path_of_dist
    rw [hvw_dist] at hp_dist
    rcases p with _ | @⟨_, c₁, _, hvc₁, _ | @⟨_, c₂, _, hc₁c₂, _ | @⟨_, _, _, hc₂w, _ | _⟩⟩⟩
    all_goals simp at hp_dist
    have hv_ne_c₂ : v ≠ c₂ := by simp [Walk.cons_isPath_iff] at hp; tauto
    have hw_ne_c₁ : w ≠ c₁ := by simp [Walk.cons_isPath_iff] at hp; tauto
    have hpart_vert : ∀ x : V,
        (x = c₁ ∨ (T.Adj c₁ x ∧ x ≠ c₂)) ∨ (x = c₂ ∨ (T.Adj c₂ x ∧ x ≠ c₁)) := by
      intro x
      by_cases hxc₁ : x = c₁
      · exact Or.inl (Or.inl hxc₁)
      · by_cases hxc₂ : x = c₂
        · exact Or.inr (Or.inl hxc₂)
        · obtain ⟨q, hq, _⟩ := (hT.connected c₁ x).exists_path_of_dist
          cases q with
          | nil => exact absurd rfl hxc₁
          | @cons _ y _ hc₁y q' =>
            by_cases hyc₂ : y = c₂
            · subst hyc₂
              cases q' with
              | nil => exact absurd rfl hxc₂
              | @cons _ z _ hc₂z q'' =>
                cases q'' with
                | nil => exact Or.inr (Or.inr ⟨hc₂z, hxc₁⟩)
                | @cons _ u _ hzu r =>
                  exfalso
                  have hv_not :
                      v ∉ (Walk.cons hc₁c₂ (Walk.cons hc₂z (Walk.cons hzu r))).support :=
                    fun hv_in ↦ hv_ne_c₂ (hT.isAcyclic.eq_snd_of_adj_start hq hvc₁.symm hv_in)
                  have hp_vx : (Walk.cons hvc₁ (Walk.cons hc₁c₂
                      (Walk.cons hc₂z (Walk.cons hzu r)))).IsPath := by
                    rw [Walk.cons_isPath_iff]; exact ⟨hq, hv_not⟩
                  have hd_vx : T.dist v x = r.length + 4 := by
                    rw [isPath_dist_eq hT hp_vx]; simp
                  have : T.dist v x ≤ 3 := (dist_le_diam hed).trans hdiam3.le
                  omega
            · cases q' with
              | nil => exact Or.inl (Or.inr ⟨hc₁y, hxc₂⟩)
              | @cons _ z _ hyz r =>
                exfalso
                have hc₂_not : c₂ ∉ (Walk.cons hc₁y (Walk.cons hyz r)).support := fun hc₂_in ↦
                  hyc₂ (hT.isAcyclic.eq_snd_of_adj_start hq hc₁c₂ hc₂_in).symm
                have hw_not :
                    w ∉ (Walk.cons hc₁c₂.symm (Walk.cons hc₁y (Walk.cons hyz r))).support := by
                  rw [Walk.support_cons, List.mem_cons, not_or]
                  refine ⟨(T.ne_of_adj hc₂w).symm, fun hw_in ↦ ?_⟩
                  have hp_c1w : (Walk.cons hc₁c₂ (Walk.cons hc₂w Walk.nil)).IsPath := by
                    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.support_cons,
                      Walk.support_nil]
                    exact ⟨⟨Walk.IsPath.nil, by simp [T.ne_of_adj hc₂w]⟩,
                      by simp [T.ne_of_adj hc₁c₂, hw_ne_c₁.symm]⟩
                  have hu := (hT.existsUnique_path c₁ w).unique (hq.takeUntil hw_in) hp_c1w
                  have hc₂_mem : c₂ ∈ (Walk.cons hc₁c₂ (Walk.cons hc₂w Walk.nil)).support := by
                    rw [Walk.support_cons, Walk.support_cons, Walk.support_nil]
                    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                  rw [← hu] at hc₂_mem
                  exact hc₂_not (Walk.support_takeUntil_subset_support _ _ hc₂_mem)
                have hp_wx : (Walk.cons hc₂w.symm (Walk.cons hc₁c₂.symm
                    (Walk.cons hc₁y (Walk.cons hyz r)))).IsPath := by
                  rw [Walk.cons_isPath_iff]
                  exact ⟨by rw [Walk.cons_isPath_iff]; exact ⟨hq, hc₂_not⟩, hw_not⟩
                have hd_wx : T.dist w x = r.length + 4 := by
                  rw [isPath_dist_eq hT hp_wx]; simp
                have : T.dist w x ≤ 3 := (dist_le_diam hed).trans hdiam3.le
                omega
    let L₁ : Finset V := Finset.univ.filter fun x ↦ T.Adj c₁ x ∧ x ≠ c₂
    let L₂ : Finset V := Finset.univ.filter fun x ↦ T.Adj c₂ x ∧ x ≠ c₁
    have hdisj_sides : ∀ x y : V,
        (x = c₁ ∨ (T.Adj c₁ x ∧ x ≠ c₂)) → (y = c₂ ∨ (T.Adj c₂ y ∧ y ≠ c₁)) → x ≠ y := by
      intro x y hx hy hxy; subst hxy
      rcases hx with rfl | ⟨hx1, hx2⟩
      · rcases hy with h | ⟨_, hy2_ne⟩
        · exact T.ne_of_adj hc₁c₂ h
        · exact hy2_ne rfl
      · rcases hy with rfl | ⟨hy2, _⟩
        · exact hx2 rfl
        · exact hno_tri c₁ x c₂ hx1 hy2.symm hc₁c₂
    have hdisj_LR : Disjoint (insert c₁ L₁) (insert c₂ L₂) := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      simp only [L₁, L₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
      exact hdisj_sides x x hxL hxR rfl
    have hunion_LR : insert c₁ L₁ ∪ insert c₂ L₂ = Finset.univ := by
      ext x; simp only [Finset.mem_union, L₁, L₂, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hpart_vert x
    set a := L₁.card; set b := L₂.card
    have ha_pos : 1 ≤ a := Finset.card_pos.mpr ⟨v, by simp [L₁, hvc₁.symm, hv_ne_c₂]⟩
    have hb_pos : 1 ≤ b := Finset.card_pos.mpr ⟨w, by simp [L₂, hc₂w, hw_ne_c₁]⟩
    have hab_sum : a + b + 2 = n := by
      have htot := congrArg Finset.card hunion_LR
      rw [Finset.card_union_of_disjoint hdisj_LR, Finset.card_insert_of_notMem (by simp [L₁]),
        Finset.card_insert_of_notMem (by simp [L₂]), Finset.card_univ] at htot; omega
    let f₁ : L₁ ≃ Fin a := (Fintype.equivFin L₁).trans (finCongr (Fintype.card_coe L₁))
    let f₂ : L₂ ≃ Fin b := (Fintype.equivFin L₂).trans (finCongr (Fintype.card_coe L₂))
    let toDS : V → Option (Fin a) ⊕ Option (Fin b) := fun x ↦
      if hx1 : x = c₁ then Sum.inl none
      else if hxL : x ∈ L₁ then Sum.inl (some (f₁ ⟨x, hxL⟩))
      else if hx2 : x = c₂ then Sum.inr none
      else if hxR : x ∈ L₂ then Sum.inr (some (f₂ ⟨x, hxR⟩))
      else Sum.inl none
    let fromDS : Option (Fin a) ⊕ Option (Fin b) → V := fun z ↦ match z with
      | Sum.inl none => c₁ | Sum.inl (some i) => (f₁.symm i).1
      | Sum.inr none => c₂ | Sum.inr (some j) => (f₂.symm j).1
    have hL₁_prop : ∀ i : Fin a, T.Adj c₁ (f₁.symm i).1 ∧ (f₁.symm i).1 ≠ c₂ :=
      fun i ↦ (Finset.mem_filter.mp (f₁.symm i).2).2
    have hL₂_prop : ∀ j : Fin b, T.Adj c₂ (f₂.symm j).1 ∧ (f₂.symm j).1 ≠ c₁ :=
      fun j ↦ (Finset.mem_filter.mp (f₂.symm j).2).2
    have hinj : Function.Injective fromDS := by
      intro z₁ z₂ h
      rcases z₁ with (none | i) | (none | j) <;> rcases z₂ with (none | i') | (none | j') <;>
        simp only [fromDS] at h
      exacts [rfl, absurd h.symm (T.ne_of_adj (hL₁_prop i').1).symm,
        absurd h (T.ne_of_adj hc₁c₂),
        absurd h (hdisj_sides _ _ (Or.inl rfl) (Or.inr (hL₂_prop j'))),
        absurd h (T.ne_of_adj (hL₁_prop i).1).symm,
        congrArg (Sum.inl ∘ some) (f₁.symm.injective (Subtype.ext h)),
        absurd h (hL₁_prop i).2,
        absurd h (hdisj_sides _ _ (Or.inr (hL₁_prop i)) (Or.inr (hL₂_prop j'))),
        absurd h.symm (T.ne_of_adj hc₁c₂), absurd h.symm (hL₁_prop i').2, rfl,
        absurd h.symm (T.ne_of_adj (hL₂_prop j').1).symm,
        absurd h (hdisj_sides _ _ (Or.inl rfl) (Or.inr (hL₂_prop j))).symm,
        absurd h (hdisj_sides _ _ (Or.inr (hL₁_prop i')) (Or.inr (hL₂_prop j))).symm,
        absurd h (T.ne_of_adj (hL₂_prop j).1).symm,
        congrArg (Sum.inr ∘ some) (f₂.symm.injective (Subtype.ext h))]
    have hleft_inv : Function.LeftInverse fromDS toDS := by
      intro x
      by_cases hx1 : x = c₁
      · simp [toDS, fromDS, hx1]
      · by_cases hxL : x ∈ L₁
        · simp [toDS, fromDS, hx1, hxL]
        · by_cases hx2 : x = c₂
          · have hc₂_ne1 : c₂ ≠ c₁ := (T.ne_of_adj hc₁c₂).symm
            have hc₂_notL : c₂ ∉ L₁ := by simp [L₁]
            simp [toDS, fromDS, hx2, hc₂_ne1, hc₂_notL]
          · have hxR : x ∈ L₂ := by
              have hp := hpart_vert x
              simp only [L₁, L₂, Finset.mem_filter, Finset.mem_univ, true_and] at hxL ⊢; tauto
            simp [toDS, fromDS, hx1, hxL, hx2, hxR]
    have hdir1 : ∀ zx zy,
        (SimpleGraph.doubleStar a b).Adj zx zy → T.Adj (fromDS zx) (fromDS zy) := by
      intro zx zy h
      rcases zx with (none | i) | (none | j) <;> rcases zy with (none | i') | (none | j') <;>
        simp [SimpleGraph.doubleStar_adj_inl_inl, SimpleGraph.doubleStar_adj_inr_inr,
          SimpleGraph.doubleStar_adj_inl_inr, SimpleGraph.doubleStar_adj_inr_inl] at h
      exacts [(hL₁_prop i').1, hc₁c₂, (hL₁_prop i).1.symm, hc₁c₂.symm,
        (hL₂_prop j').1, (hL₂_prop j).1.symm]
    have hadj_cross : ∀ (i : Fin a) (j : Fin b), ¬T.Adj (f₁.symm i).1 (f₂.symm j).1 :=
      fun i j h ↦ hno_quad c₁ _ _ c₂ (hL₁_prop i).1 h hc₁c₂ (hL₂_prop j).1
        (hL₂_prop j).2.symm (hL₁_prop i).2
    have hdir2 : ∀ zx zy,
        T.Adj (fromDS zx) (fromDS zy) → (SimpleGraph.doubleStar a b).Adj zx zy := by
      intro zx zy h
      rcases zx with (none | i) | (none | j) <;> rcases zy with (none | i') | (none | j') <;>
        simp only [fromDS] at h ⊢
      exacts [absurd h (T.loopless.irrefl _), by simp, by simp,
        absurd h fun h' ↦ hno_tri c₁ _ c₂ h' (hL₂_prop j').1.symm hc₁c₂,
        by simp, absurd h fun h' ↦ hno_tri c₁ _ _ (hL₁_prop i).1 h' (hL₁_prop i').1,
        absurd h fun h' ↦ hno_tri c₁ _ c₂ (hL₁_prop i).1 h' hc₁c₂,
        absurd h (hadj_cross i j'), by simp,
        absurd h fun h' ↦ hno_tri c₁ _ c₂ (hL₁_prop i').1 h'.symm hc₁c₂,
        absurd h (T.loopless.irrefl _), by simp,
        absurd h fun h' ↦ hno_tri c₁ _ c₂ h'.symm (hL₂_prop j).1.symm hc₁c₂,
        absurd h.symm (hadj_cross i' j), by simp,
        absurd h fun h' ↦ hno_tri c₂ _ _ (hL₂_prop j).1 h' (hL₂_prop j').1]
    let isoDS : SimpleGraph.doubleStar a b ≃g T :=
      { toFun := fromDS, invFun := toDS,
        left_inv := fun z ↦ hinj (hleft_inv (fromDS z)), right_inv := hleft_inv,
        map_rel_iff' := fun {zx zy} ↦ ⟨hdir2 zx zy, hdir1 zx zy⟩ }
    exact ⟨a, b, ha_pos, hb_pos, hab_sum, ⟨isoDS.symm⟩⟩

/-- Structural characterization of trees achieving minimum 3-coloring diameter
(`cor:minimum-3-coloring-diameter`): if $T$ is a tree on $n \ge 7$ vertices with
$\mathrm{diam}(\mathcal{C}_3(T)) = \lfloor 3n/2 \rfloor$, then $T$ is either the star $K_{1, n-1}$
or a double star $S(a, b)$ with $|a - b| \le 4$. -/
theorem isStar_or_balancedDoubleStar_of_diam_eq_min [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 7 ≤ Fintype.card V)
    (hdiam : (threeColoringGraph T).diam = 3 * Fintype.card V / 2) :
    Nonempty (T ≃g SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) ∨
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 2 = Fintype.card V ∧
        Int.natAbs ((a : ℤ) - b) ≤ 4 ∧ Nonempty (T ≃g SimpleGraph.doubleStar a b) := by
  have hdiam_le3 : T.diam ≤ 3 := by
    refine diam_le_three_of_neighborhood_bounds hT hn fun v hv_leaf ↦ ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have := succ_three_mul_div_two_le_diam_of_small_second_neighborhood hT ⟨v, hv_leaf, hle⟩
      omega
    · by_contra hge; push Not at hge
      have hs2_gt : (Fintype.card V + 1) / 2 < (sphereAt T v 2).card + 4 := by
        by_contra hle; push Not at hle
        have := succ_three_mul_div_two_le_diam_of_small_second_neighborhood hT ⟨v, hv_leaf, hle⟩
        omega
      set k := (sphereAt T v 2).card + 4 - (Fintype.card V + 1) / 2
      have := succ_three_mul_div_two_le_diam_of_large_second_neighborhood hT
        ⟨v, k, hv_leaf, by omega, by omega, by omega⟩
      omega
  rcases isStar_or_doubleStar_of_diam_le_three hT hn hdiam_le3 with
    hstar | ⟨a, b, ha, hb, hsum, ⟨iso⟩⟩
  · exact Or.inl hstar
  · refine Or.inr ⟨a, b, ha, hb, hsum, ?_, ⟨iso⟩⟩
    by_contra hgt; push Not at hgt
    have hlt := three_mul_div_two_lt_diam_doubleStar ha hb hgt
    rw [← diam_threeColoringGraph_congr iso, hdiam, ← hsum] at hlt
    omega

end StructuralReduction
end Papers.arxiv_2512_03789
