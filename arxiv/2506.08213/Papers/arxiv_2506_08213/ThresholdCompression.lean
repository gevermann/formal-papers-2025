module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Papers.arxiv_2506_08213.TotalSigmaBounds

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kelmans Compression and Threshold Graph Durfee Decomposition

Auxiliary structural reductions for **Theorem 2.6 (`\label{paa}`, `\cite{m1}`)** in Section 2 of
Hamoud and Kornosov (`arXiv:2506.08213`), and for the threshold reduction of **Proposition 2.1**
(Bell's spectral irregularity bound):

1. **Kelmans compression (`SimpleGraph.kelmans`, `exists_threshold_ge`)**: Shifting non-common
   neighbors of a lower-degree vertex $v$ onto a higher-degree vertex $u$ via canonical
   `SimpleGraph.kelmans` preserves edge count (`kelmans_card_edgeFinset`) and degree sum while
   non-decreasingly shifting both $M_1(G) = \sum_v \deg_G(v)^2$,
   $\sigma_t(G) = n M_1(G) - (\sum \deg)^2$, and $\lambda_1(G)$ (`adjSpectralRadius_le_kelmans`),
   terminating at a threshold graph (`IsThresholdAdj`, characterized as canonical
   `SimpleGraph.IsThresholdGraph` via `IsThresholdAdj.isThresholdGraph`,
   `IsThresholdGraph.isThresholdAdj`, and `isThresholdGraph_iff_isThresholdAdj`).
2. **Threshold Durfee decomposition (`threshold_firstZagreb_identity`,
   `threshold_durfee_partition`)**: Ordering vertices by non-increasing degree
   $d_0 \ge \dots \ge d_{n-1}$ with Durfee rank $k = \#\{i \mid i + 1 \le d_i\}$ partitions
   $V(G)$ into a $k$-clique $A$ and an independent set $B$ of size $b = n - k$, yielding
   $$M_1(G) = k(k - 1)^2 + 2(k - 1)c + \sum_{i < k} a_i^2 + \sum_{i < k} (2i + 1)a_i.$$
-/

namespace Papers.arxiv_2506_08213

public section

open Finset SimpleGraph

/-! ### 1. Kelmans Compression to Threshold Graphs -/

section KelmansCompression

/-- Threshold adjacency property: whenever `u ≠ v` and `deg(v) ≤ deg(u)`, every neighbor of `v`
other than `u` and `v` is also a neighbor of `u`. -/
@[expose] def IsThresholdAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, u ≠ v → G.degree v ≤ G.degree u →
    ∀ w : V, w ≠ u → w ≠ v → G.Adj v w → G.Adj u w

private lemma kelmans_degree_of_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    [DecidableRel (G.kelmans u v).Adj] :
    (G.kelmans u v).degree w = G.degree w := by
  classical
  let S₀ := G.neighborFinset w \ {u, v}
  have hnbG : G.neighborFinset w =
      (if G.Adj w u then {u} else ∅) ∪ ((if G.Adj w v then {v} else ∅) ∪ S₀) := by
    ext z
    simp only [S₀, mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff]
    by_cases hzu : z = u <;> by_cases hzv : z = v <;> split_ifs <;> simp_all
  have hadj_wz : ∀ z : V, (G.kelmans u v).Adj w z ↔
      if z = u then (G.Adj u w ∨ G.Adj v w)
      else if z = v then (G.Adj u w ∧ G.Adj v w)
      else G.Adj w z := by
    intro z
    split_ifs with hzu hzv
    · rw [hzu]
      have hset := Set.ext_iff.mp (G.kelmans_neighborSet_u u v) w
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet] at hset
      rw [adj_comm (G.kelmans u v) w u, hset]
      simp only [hwu, not_false_eq_true, and_true]
    · rw [hzv]
      have hset := Set.ext_iff.mp (G.kelmans_neighborSet_v u v) w
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, mem_neighborSet] at hset
      rw [adj_comm (G.kelmans u v) w v, hset]
      simp only [hwu, false_or, and_comm]
    · exact G.kelmans_adj_of_ne hwu hwv hzu hzv
  have hmem_ite : ∀ (p : Prop) [Decidable p] (a x : V),
      (x ∈ if p then ({a} : Finset V) else ∅) ↔ (p ∧ x = a) := by
    intro p _ a x
    split_ifs with hp
    · simp only [Finset.mem_singleton, hp, true_and]
    · simp only [Finset.notMem_empty, hp, false_and]
  have hnbK : (G.kelmans u v).neighborFinset w =
      (if G.Adj u w ∨ G.Adj v w then {u} else ∅) ∪
        ((if G.Adj u w ∧ G.Adj v w then {v} else ∅) ∪ S₀) := by
    ext z
    simp only [S₀, mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    rw [hadj_wz z, hmem_ite, hmem_ite]
    split_ifs with hzu hzv
    · have : z ≠ v := fun h ↦ huv (hzu.symm.trans h)
      tauto
    · tauto
    · tauto
  have hcard_union : ∀ (p q : Prop) [Decidable p] [Decidable q] (T : Finset V),
      u ∉ T → v ∉ T →
      ((if p then ({u} : Finset V) else ∅) ∪ ((if q then {v} else ∅) ∪ T)).card =
        (if p then 1 else 0) + (if q then 1 else 0) + T.card := by
    intro p q _ _ T huT hvT
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
    · split_ifs <;> simp [hvT]
    · split_ifs <;> simp [huv, huT]
  have huS : u ∉ S₀ := by simp [S₀]
  have hvS : v ∉ S₀ := by simp [S₀]
  rw [← card_neighborFinset_eq_degree, hnbK, ← card_neighborFinset_eq_degree, hnbG,
    hcard_union _ _ S₀ huS hvS, hcard_union _ _ S₀ huS hvS]
  have hwu_iff : G.Adj w u ↔ G.Adj u w := adj_comm G w u
  have hwv_iff : G.Adj w v ↔ G.Adj v w := adj_comm G w v
  by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;>
    simp [hwu_iff, hwv_iff, h1, h2]

private lemma kelmans_neighborFinset_u_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.kelmans u v).Adj] :
    (G.kelmans u v).neighborFinset u \ {v} =
      (G.neighborFinset u \ {v}) ∪ (G.neighborFinset v \ {u}) := by
  classical
  ext z
  have hset := Set.ext_iff.mp (G.kelmans_neighborSet_u u v) z
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton, Finset.mem_union]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet] at hset
  rw [hset]
  by_cases hzv : z = v
  · simp [hzv]
  · simp [hzv]

private lemma kelmans_neighborFinset_v_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.kelmans u v).Adj] :
    (G.kelmans u v).neighborFinset v \ {u} =
      (G.neighborFinset u \ {v}) ∩ (G.neighborFinset v \ {u}) := by
  classical
  ext z
  have hset := Set.ext_iff.mp (G.kelmans_neighborSet_v u v) z
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton, Finset.mem_inter]
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, mem_neighborSet] at hset
  rw [hset]
  constructor
  · rintro ⟨⟨hzv, rfl | hzu⟩, hne⟩
    · exact False.elim (hne rfl)
    · exact ⟨⟨hzu, fun hzv' ↦ G.loopless.irrefl v (hzv' ▸ hzv)⟩, ⟨hzv, hne⟩⟩
  · rintro ⟨⟨hzu, _⟩, ⟨hzv, hne⟩⟩
    exact ⟨⟨hzv, Or.inr hzu⟩, hne⟩

private lemma degree_eq_card_sdiff_add_ite {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V) :
    H.degree a = (H.neighborFinset a \ {b}).card + (if H.Adj a b then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hab : H.Adj a b
  · have hmem : b ∈ H.neighborFinset a := (mem_neighborFinset H a b).mpr hab
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hmem)
    rw [Finset.card_singleton] at hcard
    split_ifs
    omega
  · have hnmem : b ∉ H.neighborFinset a := fun h ↦ hab ((mem_neighborFinset H a b).mp h)
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnmem]
    split_ifs
    omega

private lemma kelmans_degree_u_v {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    [DecidableRel (G.kelmans u v).Adj] :
    (G.kelmans u v).degree u + (G.kelmans u v).degree v = G.degree u + G.degree v ∧
      G.degree u ≤ (G.kelmans u v).degree u := by
  classical
  have hadj_uv : (G.kelmans u v).Adj u v ↔ G.Adj u v := G.kelmans_adj_u_v u v
  have hadj_vu : (G.kelmans u v).Adj v u ↔ G.Adj v u := by
    rw [adj_comm (G.kelmans u v) v u, hadj_uv, adj_comm]
  have hadj_sym : G.Adj v u ↔ G.Adj u v := adj_comm G v u
  rw [degree_eq_card_sdiff_add_ite (G.kelmans u v) u v,
    degree_eq_card_sdiff_add_ite (G.kelmans u v) v u,
    degree_eq_card_sdiff_add_ite G u v, degree_eq_card_sdiff_add_ite G v u,
    kelmans_neighborFinset_u_sdiff G, kelmans_neighborFinset_v_sdiff G]
  simp only [hadj_uv, hadj_vu, hadj_sym]
  have hunion := Finset.card_union_add_card_inter
    (G.neighborFinset u \ {v}) (G.neighborFinset v \ {u})
  have hsub : (G.neighborFinset u \ {v}).card ≤
      ((G.neighborFinset u \ {v}) ∪ (G.neighborFinset v \ {u})).card :=
    Finset.card_le_card Finset.subset_union_left
  omega

private lemma kelmans_sum_degree_sq_and_totalSigma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : u ≠ v) (hdeg : G.degree v ≤ G.degree u)
    [DecidableRel (G.kelmans u v).Adj] :
    (∑ w : V, G.degree w ^ 2) ≤ (∑ w : V, (G.kelmans u v).degree w ^ 2) ∧
      totalSigmaIndex G ≤ totalSigmaIndex (G.kelmans u v) ∧
      (¬ (G.neighborFinset v \ {u} ⊆ G.neighborFinset u \ {v}) →
        (∑ w : V, G.degree w ^ 2) < (∑ w : V, (G.kelmans u v).degree w ^ 2)) := by
  let K := G.kelmans u v
  obtain ⟨hsum_uv, hle_u⟩ := kelmans_degree_u_v G (u := u) (v := v)
  have hrest : ∀ (f : V → ℕ),
      (∑ w : V, f w) = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
    intro f
    have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase Finset.univ f hu,
      ← Finset.add_sum_erase (Finset.univ.erase u) f hv, add_assoc]
  have hsum_all : (∑ w : V, (K.degree w : ℤ)) = ∑ w : V, (G.degree w : ℤ) := by
    exact_mod_cast (by
      rw [hrest (fun w ↦ K.degree w), hrest (fun w ↦ G.degree w), hsum_uv]
      congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw1 := Finset.mem_erase.mp hw
      have hw2 := Finset.mem_erase.mp hw1.2
      exact kelmans_degree_of_ne G huv hw2.1 hw1.1)
  have hzag_diff : (∑ w : V, (K.degree w : ℤ) ^ 2) - (∑ w : V, (G.degree w : ℤ) ^ 2) =
      ((K.degree u : ℤ) ^ 2 + (K.degree v : ℤ) ^ 2) -
        ((G.degree u : ℤ) ^ 2 + (G.degree v : ℤ) ^ 2) := by
    have hnat_diff : (∑ w : V, (K.degree w : ℤ) ^ 2) =
        ((K.degree u : ℤ) ^ 2 + (K.degree v : ℤ) ^ 2) +
          ∑ w ∈ (Finset.univ.erase u).erase v, (K.degree w : ℤ) ^ 2 := by
      exact_mod_cast hrest (fun w ↦ K.degree w ^ 2)
    have hnat_diffG : (∑ w : V, (G.degree w : ℤ) ^ 2) =
        ((G.degree u : ℤ) ^ 2 + (G.degree v : ℤ) ^ 2) +
          ∑ w ∈ (Finset.univ.erase u).erase v, (G.degree w : ℤ) ^ 2 := by
      exact_mod_cast hrest (fun w ↦ G.degree w ^ 2)
    have htail : (∑ w ∈ (Finset.univ.erase u).erase v, (K.degree w : ℤ) ^ 2) =
        ∑ w ∈ (Finset.univ.erase u).erase v, (G.degree w : ℤ) ^ 2 := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw1 := Finset.mem_erase.mp hw
      have hw2 := Finset.mem_erase.mp hw1.2
      have hdeg_eq : K.degree w = G.degree w := kelmans_degree_of_ne G huv hw2.1 hw1.1
      rw [hdeg_eq]
    rw [hnat_diff, hnat_diffG, htail]
    ring
  have hsq_ge : ((G.degree u : ℤ) ^ 2 + (G.degree v : ℤ) ^ 2) ≤
      ((K.degree u : ℤ) ^ 2 + (K.degree v : ℤ) ^ 2) := by
    have h1 : (K.degree u : ℤ) + (K.degree v : ℤ) = (G.degree u : ℤ) + (G.degree v : ℤ) := by
      exact_mod_cast hsum_uv
    have h2 : (G.degree u : ℤ) ≤ (K.degree u : ℤ) := by exact_mod_cast hle_u
    have h3 : (G.degree v : ℤ) ≤ (G.degree u : ℤ) := by exact_mod_cast hdeg
    nlinarith
  have hzag_le : (∑ w : V, G.degree w ^ 2) ≤ (∑ w : V, K.degree w ^ 2) := by
    zify; linarith
  have hsig_le : totalSigmaIndex G ≤ totalSigmaIndex K := by
    have hvG := totalSigmaIndex_eq_card_mul_sum_degree_sq_sub G
    have hvK := totalSigmaIndex_eq_card_mul_sum_degree_sq_sub K
    rw [hsum_all] at hvK
    have hn : (0 : ℤ) ≤ (Fintype.card V : ℤ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hzag_le, hsig_le, fun hnsub ↦ ?_⟩
  have hstrict_card : (G.neighborFinset u \ {v}).card <
      ((G.neighborFinset u \ {v}) ∪ (G.neighborFinset v \ {u})).card := by
    refine Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub ↦ hnsub ?_⟩
    exact Finset.subset_union_right.trans hsub
  have hlt_u : G.degree u < K.degree u := by
    have hadj_uv : K.Adj u v ↔ G.Adj u v := G.kelmans_adj_u_v u v
    rw [degree_eq_card_sdiff_add_ite K u v, degree_eq_card_sdiff_add_ite G u v,
      kelmans_neighborFinset_u_sdiff G (u := u) (v := v)]
    simp only [hadj_uv]
    omega
  have h1 : (K.degree u : ℤ) + (K.degree v : ℤ) = (G.degree u : ℤ) + (G.degree v : ℤ) := by
    exact_mod_cast hsum_uv
  have h2 : (G.degree u : ℤ) < (K.degree u : ℤ) := by exact_mod_cast hlt_u
  have h3 : (G.degree v : ℤ) ≤ (G.degree u : ℤ) := by exact_mod_cast hdeg
  zify
  nlinarith

end KelmansCompression

/-! ### 2. Threshold Graph Durfee Rank and Degree-Square Decomposition -/

section ThresholdDurfee

private lemma card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private lemma card_filter_ge_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)).card = n - k := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ i.val < k)
  have heq : Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [heq]
  have hlt := card_filter_lt_fin n k hk
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma threshold_adj_of_lt_of_le_degree {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hthr : IsThresholdAdj H)
    (hanti : Antitone (fun i : Fin n ↦ H.degree i))
    {i j : Fin n} (hij : i < j) (hdj : j.val + 1 ≤ H.degree j) :
    H.Adj i j := by
  by_contra hnij
  have hsub : H.neighborFinset j ⊆ H.neighborFinset i := by
    intro r hr
    have hrj : H.Adj j r := (mem_neighborFinset H j r).mp hr
    have hr_ne_j : r ≠ j := (H.ne_of_adj hrj).symm
    have hr_ne_i : r ≠ i := fun h ↦ hnij (h ▸ hrj.symm)
    exact (mem_neighborFinset H i r).mpr
      (hthr i j (ne_of_lt hij) (hanti (le_of_lt hij)) r hr_ne_i hr_ne_j hrj)
  have hex : ∃ r ∈ H.neighborFinset j, j < r := by
    by_contra hno
    push Not at hno
    have hsub_lt : H.neighborFinset j ⊆ Finset.univ.filter (fun r : Fin n ↦ r.val < j.val) := by
      intro r hr
      have hrj : H.Adj j r := (mem_neighborFinset H j r).mp hr
      have hle := hno r hr
      have hne : r ≠ j := (H.ne_of_adj hrj).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)⟩
    have hcard_le := Finset.card_le_card hsub_lt
    rw [card_neighborFinset_eq_degree, card_filter_lt_fin n j.val (le_of_lt j.isLt)] at hcard_le
    omega
  obtain ⟨r, hr_mem, hjr⟩ := hex
  have hrj : H.Adj r j := ((mem_neighborFinset H j r).mp hr_mem).symm
  have hir : i < r := lt_trans hij hjr
  exact hnij (hthr i r (ne_of_lt hir) (hanti (le_of_lt hir)) j
    (ne_of_gt hij) (ne_of_lt hjr) hrj)

private lemma threshold_adj_downward {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hthr : IsThresholdAdj H)
    (hanti : Antitone (fun i : Fin n ↦ H.degree i))
    {i j r : Fin n} (hir : H.Adj i r) (hjr : j < r) (hji : j ≠ i) :
    H.Adj i j := by
  have hri : H.Adj r i := hir.symm
  have hij_adj : H.Adj j i :=
    hthr j r (ne_of_lt hjr) (hanti (le_of_lt hjr)) i hji.symm (H.ne_of_adj hri).symm hri
  exact hij_adj.symm

private lemma threshold_not_adj_of_lt_of_ge {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hthr : IsThresholdAdj H)
    (hanti : Antitone (fun i : Fin n ↦ H.degree i))
    {k : ℕ} (hk_iff : ∀ x : Fin n, x.val + 1 ≤ H.degree x ↔ x.val < k)
    {i j : Fin n} (hi : k ≤ i.val) (hlt : i < j) :
    ¬ H.Adj i j := by
  intro hij
  have hsub : insert j (Finset.univ.filter (fun r : Fin n ↦ r.val < i.val)) ⊆
      H.neighborFinset i := by
    intro r hr
    rcases Finset.mem_insert.mp hr with hr_eq | hr_lt
    · rw [hr_eq]
      exact (mem_neighborFinset H i j).mpr hij
    · have hr_val : r.val < i.val := (Finset.mem_filter.mp hr_lt).2
      have hr_lt_j : r < j := Fin.lt_def.mpr (lt_trans hr_val hlt)
      have hr_ne_i : r ≠ i := Fin.ne_of_val_ne (ne_of_lt hr_val)
      exact (mem_neighborFinset H i r).mpr (threshold_adj_downward H hthr hanti hij hr_lt_j hr_ne_i)
  have hnmem : j ∉ Finset.univ.filter (fun r : Fin n ↦ r.val < i.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnmem, card_filter_lt_fin n i.val (le_of_lt i.isLt),
    card_neighborFinset_eq_degree] at hcard
  have hik : i.val < k := (hk_iff i).mp (by omega)
  omega

private lemma threshold_not_adj_of_ge {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hthr : IsThresholdAdj H)
    (hanti : Antitone (fun i : Fin n ↦ H.degree i))
    {k : ℕ} (hk_iff : ∀ x : Fin n, x.val + 1 ≤ H.degree x ↔ x.val < k)
    {i j : Fin n} (hi : k ≤ i.val) (hj : k ≤ j.val) :
    ¬ H.Adj i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact threshold_not_adj_of_lt_of_ge H hthr hanti hk_iff hi hlt
  · exact H.loopless.irrefl i
  · exact fun hij ↦ threshold_not_adj_of_lt_of_ge H hthr hanti hk_iff hj hgt hij.symm

/-- Layer-cake identity $\sum_{i < k} [i < m](2i + 1) = m^2$ for $m \le k$. -/
lemma sum_ite_lt_two_mul_add_one (k m : ℕ) (hm : m ≤ k) :
    (∑ i : Fin k, if i.val < m then 2 * i.val + 1 else 0) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ i : Fin k,
        (if i.val < m + 1 then 2 * i.val + 1 else 0) =
          (if i.val < m then 2 * i.val + 1 else 0) +
            (if i = ⟨m, hm⟩ then 2 * m + 1 else 0) := by
      intro i
      by_cases hi1 : i.val < m
      · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ by simp [h] at hi1
        split_ifs <;> omega
      · by_cases hi2 : i.val = m
        · have heq : i = ⟨m, hm⟩ := Fin.ext hi2
          split_ifs <;> omega
        · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ hi2 (congrArg Fin.val h)
          split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [reduceIte]
    rw [ih (Nat.le_of_succ_le hm)]
    ring

private noncomputable def thresholdSortEquiv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) ≃ V :=
  let v₀ : Fin (Fintype.card V) → V := (Fintype.equivFin V).symm
  let f : Fin (Fintype.card V) → ℕᵒᵈ := fun i ↦ OrderDual.toDual (G.degree (v₀ i))
  (Tuple.sort f).trans (Fintype.equivFin V).symm

private lemma threshold_durfee_core {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hthr : IsThresholdAdj G) :
    let e := thresholdSortEquiv G
    let H := G.comap e
    let _ : DecidableRel H.Adj := Classical.decRel _
    ∃ k : ℕ, k ≤ Fintype.card V ∧
      (∀ i j : Fin (Fintype.card V), i.val < k → j.val < k → i ≠ j → H.Adj i j) ∧
      (∀ i j : Fin (Fintype.card V), k ≤ i.val → k ≤ j.val → ¬ H.Adj i j) ∧
      (∀ w : Fin (Fintype.card V), k ≤ w.val → ∀ i : Fin (Fintype.card V),
        i.val < k → (H.Adj w i ↔ i.val < H.degree w)) ∧
      (∀ w : Fin (Fintype.card V), k ≤ w.val → H.degree w ≤ k) ∧
      ∃ a : Fin k → ℕ, Antitone a ∧
        (∀ i : Fin k, a i ≤ Fintype.card V - k) ∧
        (∑ w ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ k ≤ j.val),
          H.degree w) = ∑ i : Fin k, a i ∧
        (∑ v : V, G.degree v) = k * (k - 1) + 2 * (∑ i : Fin k, a i) ∧
        (∑ v : V, G.degree v ^ 2) =
          k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
            (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i) := by
  classical
  set n := Fintype.card V
  let e : Fin n ≃ V := thresholdSortEquiv G
  let H : SimpleGraph (Fin n) := G.comap e
  let _ : DecidableRel H.Adj := Classical.decRel _
  let hiso : H ≃g G := Iso.comap e G
  have hdegH : ∀ i : Fin n, H.degree i = G.degree (e i) := fun i ↦
    (hiso.degree_eq i).symm.trans (congrArg (fun v ↦ G.degree v) (Iso.comap_apply e G i))
  have hanti : Antitone (fun i : Fin n ↦ H.degree i) := by
    intro i j hij
    dsimp only
    rw [hdegH i, hdegH j]
    let v₀ : Fin n → V := (Fintype.equivFin V).symm
    let f : Fin n → ℕᵒᵈ := fun r ↦ OrderDual.toDual (G.degree (v₀ r))
    exact Tuple.monotone_sort f hij
  have hthrH : IsThresholdAdj H := by
    intro i j hij hdeg r hri hrj hjr
    rw [hdegH i, hdegH j] at hdeg
    exact hthr (e i) (e j) (e.injective.ne hij) hdeg (e r)
      (e.injective.ne hri) (e.injective.ne hrj) hjr
  let Kset := Finset.univ.filter (fun i : Fin n ↦ i.val + 1 ≤ H.degree i)
  let k := Kset.card
  have hk_le : k ≤ n := by
    simpa [k, n] using Finset.card_le_univ Kset
  have hk_iff : ∀ i : Fin n, i.val + 1 ≤ H.degree i ↔ i.val < k := by
    intro i
    by_cases hi : i.val + 1 ≤ H.degree i
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hi⟩
      have hsub : insert i (Finset.univ.filter (fun r : Fin n ↦ r.val < i.val)) ⊆ Kset := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr_lt
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · have hr_val : r.val < i.val := (Finset.mem_filter.mp hr_lt).2
          have hri : r ≤ i := Fin.le_def.mpr (le_of_lt hr_val)
          have hdr : H.degree i ≤ H.degree r := hanti hri
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hnmem : i ∉ Finset.univ.filter (fun r : Fin n ↦ r.val < i.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnmem, card_filter_lt_fin n i.val (le_of_lt i.isLt)]
        at hcard
      exact hcard
    · refine ⟨fun h ↦ False.elim (hi h), fun hik ↦ False.elim ?_⟩
      have hsub : Kset ⊆ Finset.univ.filter (fun r : Fin n ↦ r.val < i.val) := by
        intro r hr
        have hdr : r.val + 1 ≤ H.degree r := (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hir : i ≤ r := Fin.le_def.mpr (not_lt.mp hge)
        have hdi : H.degree r ≤ H.degree i := hanti hir
        omega
      have hcard := Finset.card_le_card hsub
      rw [card_filter_lt_fin n i.val (le_of_lt i.isLt)] at hcard
      omega
  let A := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  let B := Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)
  have hA_card : A.card = k := card_filter_lt_fin n k hk_le
  have hB_card : B.card = n - k := card_filter_ge_fin n k hk_le
  have hA_clique : ∀ i j : Fin n, i.val < k → j.val < k → i ≠ j → H.Adj i j := by
    intro i j hi hj hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact threshold_adj_of_lt_of_le_degree H hthrH hanti hlt ((hk_iff j).mpr hj)
    · exact absurd rfl hij
    · exact (threshold_adj_of_lt_of_le_degree H hthrH hanti hgt ((hk_iff i).mpr hi)).symm
  have hB_indep : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → ¬ H.Adj i j :=
    fun i j hi hj ↦ threshold_not_adj_of_ge H hthrH hanti hk_iff hi hj
  let a : Fin k → ℕ := fun i ↦ (H.neighborFinset ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ ∩ B).card
  have ha_le : ∀ i : Fin k, a i ≤ n - k := fun i ↦
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hB_card
  have ha_anti : Antitone a := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine Finset.card_le_card fun w hw ↦ ?_
      obtain ⟨hw_nb, hw_B⟩ := Finset.mem_inter.mp hw
      have hw_ge : k ≤ w.val := (Finset.mem_filter.mp hw_B).2
      let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
      let j' : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩
      have hij' : i' < j' := Fin.lt_def.mpr hlt
      have hwi : w ≠ i' := Fin.ne_of_val_ne (by dsimp [i']; omega)
      have hwj : w ≠ j' := Fin.ne_of_val_ne (by dsimp [j']; omega)
      have hadj := hthrH i' j' (ne_of_lt hij') (hanti (le_of_lt hij')) w hwi hwj
        ((mem_neighborFinset H j' w).mp hw_nb)
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H i' w).mpr hadj, hw_B⟩
  have hdegA : ∀ i : Fin k, H.degree ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ = (k - 1) + a i := by
    intro i
    let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
    have hsplit : H.neighborFinset i' = (A.erase i') ∪ (H.neighborFinset i' ∩ B) := by
      ext w
      simp only [A, B, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro hwi
        by_cases hwk : w.val < k
        · exact Or.inl ⟨(H.ne_of_adj hwi).symm, hwk⟩
        · exact Or.inr ⟨hwi, not_lt.mp hwk⟩
      · rintro (⟨hwi, hwk⟩ | ⟨hwi, _⟩)
        · exact hA_clique i' w i.isLt hwk hwi.symm
        · exact hwi
    have hdisj : Disjoint (A.erase i') (H.neighborFinset i' ∩ B) := by
      refine Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_
      have hwk1 : w.val < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hwA).2).2
      have hwk2 : k ≤ w.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hwB).2).2
      omega
    have hiA : i' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    rw [← card_neighborFinset_eq_degree, hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem hiA, hA_card]
  have hadj_BA : ∀ w ∈ B, ∀ i : Fin k,
      H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ ↔ i.val < H.degree w := by
    intro w hw i
    have hw_ge : k ≤ w.val := (Finset.mem_filter.mp hw).2
    let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
    constructor
    · intro hwi
      have hsub : Finset.univ.filter (fun r : Fin n ↦ r.val ≤ i.val) ⊆ H.neighborFinset w := by
        intro r hr
        have hr_le : r.val ≤ i.val := (Finset.mem_filter.mp hr).2
        rcases eq_or_lt_of_le hr_le with heq | hlt
        · have hri : r = i' := Fin.ext heq
          rw [hri]
          exact (mem_neighborFinset H w i').mpr hwi
        · have hrw : r ≠ w := Fin.ne_of_val_ne (by omega)
          exact (mem_neighborFinset H w r).mpr
            (threshold_adj_downward H hthrH hanti hwi (Fin.lt_def.mpr hlt) hrw)
      have hcard := Finset.card_le_card hsub
      have heq_lt : Finset.univ.filter (fun r : Fin n ↦ r.val ≤ i.val) =
          Finset.univ.filter (fun r : Fin n ↦ r.val < i.val + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq_lt, card_filter_lt_fin n (i.val + 1)
        (Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt hk_le)),
        card_neighborFinset_eq_degree] at hcard
      omega
    · intro hidw
      by_contra hnwi
      have hsub : H.neighborFinset w ⊆ Finset.univ.filter (fun r : Fin n ↦ r.val < i.val) := by
        intro r hr
        have hwr : H.Adj w r := (mem_neighborFinset H w r).mp hr
        have hr_lt_k : r.val < k := by
          by_contra hr_ge
          exact hB_indep w r hw_ge (not_lt.mp hr_ge) hwr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hr_ge_i
        rcases eq_or_lt_of_le (not_lt.mp hr_ge_i) with heq | hlt
        · have hri : r = ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ := Fin.ext heq.symm
          rw [← hri] at hnwi
          exact hnwi hwr
        · have hiw : i' ≠ w := Fin.ne_of_val_ne (by dsimp [i']; omega)
          have hilt : i' < r := Fin.lt_def.mpr hlt
          exact hnwi (threshold_adj_downward H hthrH hanti hwr hilt hiw)
      have hcard := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree,
        card_filter_lt_fin n i.val (le_of_lt (lt_of_lt_of_le i.isLt hk_le))] at hcard
      omega
  have hdegB_le : ∀ w : Fin n, k ≤ w.val → H.degree w ≤ k := by
    intro w hw_ge
    have hsub : H.neighborFinset w ⊆ A := by
      intro r hr
      have hwr : H.Adj w r := (mem_neighborFinset H w r).mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hr_ge
      exact hB_indep w r hw_ge (not_lt.mp hr_ge) hwr
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans_eq hA_card
  have hsumA_eq : ∀ g : Fin n → ℕ,
      (∑ u ∈ A, g u) = ∑ i : Fin k, g ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ := by
    intro g
    symm
    refine Finset.sum_bij (s := Finset.univ) (t := A)
      (fun (i : Fin k) _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ : Fin n))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun u hu ↦ ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hpart_sum : ∀ g : Fin n → ℕ, (∑ u : Fin n, g u) = (∑ u ∈ A, g u) + (∑ w ∈ B, g w) := by
    intro g
    have hp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun u : Fin n ↦ u.val < k) g
    have hBeq : B = Finset.univ.filter (fun u : Fin n ↦ ¬ u.val < k) := by
      ext u; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hBeq]
    exact hp.symm
  have ha_sum_B : ∀ i : Fin k,
      a i = ∑ w ∈ B, if H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ then 1 else 0 := by
    intro i
    let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
    have hinter : H.neighborFinset i' ∩ B = B.filter (fun w ↦ H.Adj w i') := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, adj_comm, and_comm]
    change (H.neighborFinset i' ∩ B).card = ∑ w ∈ B, if H.Adj w i' then 1 else 0
    rw [hinter, Finset.card_filter]
  have hdouble : (∑ i : Fin k, a i) = ∑ w ∈ B, H.degree w := by
    have h1 : (∑ i : Fin k, a i) =
        ∑ i : Fin k, ∑ w ∈ B, if H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ ha_sum_B i
    have h2 : (∑ w ∈ B, H.degree w) =
        ∑ w ∈ B, ∑ i : Fin k, if H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ then 1 else 0 := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw_ge : k ≤ w.val := (Finset.mem_filter.mp hw).2
      simp_rw [hadj_BA w hw]
      rw [← Finset.card_filter,
        show (Finset.univ.filter (fun i : Fin k ↦ i.val < H.degree w)).card =
          (Finset.range (H.degree w)).card by
          refine Finset.card_bij (fun i _ ↦ i.val)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (hdegB_le w hw_ge)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩),
        Finset.card_range]
    rw [h1, h2, Finset.sum_comm]
  have hsum_degG : (∑ v : V, G.degree v) = ∑ u : Fin n, H.degree u := by
    rw [← Equiv.sum_comp e (fun v ↦ G.degree v)]
    exact Finset.sum_congr rfl fun u _ ↦ (hdegH u).symm
  have hzagG : (∑ v : V, G.degree v ^ 2) = ∑ u : Fin n, H.degree u ^ 2 := by
    rw [← Equiv.sum_comp e (fun v ↦ G.degree v ^ 2)]
    exact Finset.sum_congr rfl fun u _ ↦ congrArg (· ^ 2) (hdegH u).symm
  have hsumA_deg : (∑ u ∈ A, H.degree u) = k * (k - 1) + ∑ i : Fin k, a i := by
    rw [hsumA_eq]
    simp_rw [hdegA, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hsumA_sq : (∑ u ∈ A, H.degree u ^ 2) =
      k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) + ∑ i : Fin k, a i ^ 2 := by
    rw [hsumA_eq]
    have hsq : ∀ i : Fin k, ((k - 1) + a i) ^ 2 = (k - 1) ^ 2 + 2 * (k - 1) * a i + a i ^ 2 :=
      fun i ↦ by ring
    simp_rw [hdegA, hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  have hsumB_sq : (∑ w ∈ B, H.degree w ^ 2) = ∑ i : Fin k, (2 * i.val + 1) * a i := by
    have hlayer : ∀ w ∈ B, H.degree w ^ 2 =
        ∑ i : Fin k, if H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ then 2 * i.val + 1 else 0 := by
      intro w hw
      have hw_ge : k ≤ w.val := (Finset.mem_filter.mp hw).2
      simp_rw [hadj_BA w hw]
      exact (sum_ite_lt_two_mul_add_one k (H.degree w) (hdegB_le w hw_ge)).symm
    calc ∑ w ∈ B, H.degree w ^ 2
        = ∑ w ∈ B, ∑ i : Fin k,
            if H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ then 2 * i.val + 1 else 0 :=
          Finset.sum_congr rfl hlayer
      _ = ∑ i : Fin k, ∑ w ∈ B,
            if H.Adj w ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ then 2 * i.val + 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin k, (2 * i.val + 1) * a i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ha_sum_B i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> ring
  refine ⟨k, hk_le, hA_clique, hB_indep, ?_, hdegB_le, a, ha_anti, ha_le, hdouble.symm, ?_, ?_⟩
  · intro w hw i hik
    have hw_mem : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    exact hadj_BA w hw_mem ⟨i.val, hik⟩
  · rw [hsum_degG, hpart_sum, hsumA_deg, ← hdouble]
    ring
  · rw [hzagG, hpart_sum, hsumA_sq, hsumB_sq]

/-- Bridge between the vicinal threshold property `IsThresholdAdj` and canonical
`SimpleGraph.IsThresholdGraph`, constructed from the Durfee-rank degree partition via explicit
real weights. -/
theorem IsThresholdAdj.isThresholdGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hthr : IsThresholdAdj G) :
    G.IsThresholdGraph := by
  classical
  let e := thresholdSortEquiv G
  let H := G.comap e
  let _ : DecidableRel H.Adj := Classical.decRel _
  let hiso : H ≃g G := Iso.comap e G
  obtain ⟨k, _, hA_clique, hB_indep, hBA_adj, hdegB_le, _⟩ := threshold_durfee_core G hthr
  let w : Fin (Fintype.card V) → ℝ := fun i ↦
    if i.val < k then (k : ℝ) - (i.val : ℝ) - 1 / 2 else (H.degree i : ℝ) - (k : ℝ)
  have hH_eq : H = weightedThresholdGraph w 0 := by
    ext i j
    rw [weightedThresholdGraph_adj]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ne_eq, not_false_eq_true, true_and]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · have hadj : H.Adj i j := hA_clique i j hi hj hij
        have hpos : 0 < w i + w j := by
          simp only [w, hi, hj, ↓reduceIte]
          have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
          have hsum_lt : (i.val : ℝ) + (j.val : ℝ) + 1 < 2 * (k : ℝ) := by
            have hnat : i.val + j.val + 1 < 2 * k := by omega
            exact_mod_cast hnat
          linarith
        exact ⟨fun _ ↦ hpos, fun _ ↦ hadj⟩
      · have hj_ge : k ≤ j.val := not_lt.mp hj
        have hadj_iff : H.Adj i j ↔ i.val < H.degree j := by
          rw [H.adj_comm]
          exact hBA_adj j hj_ge i hi
        have hsum_eq : w i + w j = (H.degree j : ℝ) - (i.val : ℝ) - 1 / 2 := by
          simp only [w, hi, hj, ↓reduceIte]
          ring
        rw [hadj_iff, hsum_eq]
        constructor
        · intro hlt
          have h1 : (i.val : ℝ) + 1 ≤ (H.degree j : ℝ) := by exact_mod_cast hlt
          linarith
        · intro hpos
          by_contra hle
          have h1 : (H.degree j : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast not_lt.mp hle
          linarith
      · have hi_ge : k ≤ i.val := not_lt.mp hi
        have hadj_iff : H.Adj i j ↔ j.val < H.degree i := hBA_adj i hi_ge j hj
        have hsum_eq : w i + w j = (H.degree i : ℝ) - (j.val : ℝ) - 1 / 2 := by
          simp only [w, hi, hj, ↓reduceIte]
          ring
        rw [hadj_iff, hsum_eq]
        constructor
        · intro hlt
          have h1 : (j.val : ℝ) + 1 ≤ (H.degree i : ℝ) := by exact_mod_cast hlt
          linarith
        · intro hpos
          by_contra hle
          have h1 : (H.degree i : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast not_lt.mp hle
          linarith
      · have hi_ge : k ≤ i.val := not_lt.mp hi
        have hj_ge : k ≤ j.val := not_lt.mp hj
        have hnot : ¬ H.Adj i j := hB_indep i j hi_ge hj_ge
        have hle : w i + w j ≤ 0 := by
          simp only [w, hi, hj, ↓reduceIte]
          have hdi : (H.degree i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdegB_le i hi_ge
          have hdj : (H.degree j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdegB_le j hj_ge
          linarith
        exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h (not_lt.mpr hle)⟩
  have hthr_H : H.IsThresholdGraph := by
    rw [hH_eq]
    exact isThresholdGraph_weightedThresholdGraph w 0
  exact hiso.isThresholdGraph_iff.mp hthr_H

/-- Converse bridge: any canonical `SimpleGraph.IsThresholdGraph` satisfies the vicinal
threshold adjacency property `IsThresholdAdj`. -/
theorem IsThresholdGraph.isThresholdAdj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hthr : G.IsThresholdGraph) :
    IsThresholdAdj G := by
  classical
  rcases SimpleGraph.isThresholdGraph_iff.mp hthr with ⟨w, t, rfl⟩
  intro u v _ hdeg w₀ hw₀u _ hvw₀
  rcases le_or_gt (w v) (w u) with hvu | huv_w
  · exact weightedThresholdGraph_neighbor_mono hvw₀ hvu hw₀u.symm
  · have hsub : (weightedThresholdGraph w t).neighborFinset u \ {v} ⊆
        (weightedThresholdGraph w t).neighborFinset v \ {u} := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz_mem, hz_v⟩
      have hzu_adj : (weightedThresholdGraph w t).Adj u z :=
        (mem_neighborFinset _ u z).mp hz_mem
      have hzv : v ≠ z := fun h ↦ hz_v (Finset.mem_singleton.mpr h.symm)
      have hzv_adj : (weightedThresholdGraph w t).Adj v z :=
        weightedThresholdGraph_neighbor_mono hzu_adj huv_w.le hzv
      have hzu : z ≠ u := ((weightedThresholdGraph w t).ne_of_adj hzu_adj).symm
      exact Finset.mem_sdiff.mpr
        ⟨(mem_neighborFinset _ v z).mpr hzv_adj, Finset.notMem_singleton.mpr hzu⟩
    have h1 := degree_eq_card_sdiff_add_ite (weightedThresholdGraph w t) u v
    have h2 := degree_eq_card_sdiff_add_ite (weightedThresholdGraph w t) v u
    have hcard_le : ((weightedThresholdGraph w t).neighborFinset v \ {u}).card ≤
        ((weightedThresholdGraph w t).neighborFinset u \ {v}).card := by
      by_cases huv_adj : (weightedThresholdGraph w t).Adj u v
      · have hvu_adj : (weightedThresholdGraph w t).Adj v u := huv_adj.symm
        simp only [huv_adj, ↓reduceIte] at h1
        simp only [hvu_adj, ↓reduceIte] at h2
        omega
      · have hvu_adj : ¬ (weightedThresholdGraph w t).Adj v u := fun h ↦ huv_adj h.symm
        simp only [huv_adj, ↓reduceIte] at h1
        simp only [hvu_adj, ↓reduceIte] at h2
        omega
    have heq : (weightedThresholdGraph w t).neighborFinset u \ {v} =
        (weightedThresholdGraph w t).neighborFinset v \ {u} :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    have hw₀_mem : w₀ ∈ (weightedThresholdGraph w t).neighborFinset v \ {u} :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ v w₀).mpr hvw₀,
        Finset.notMem_singleton.mpr hw₀u⟩
    rw [← heq] at hw₀_mem
    exact (mem_neighborFinset _ u w₀).mp (Finset.mem_sdiff.mp hw₀_mem).1

/-- Full characterization: a finite simple graph is a threshold graph (`IsThresholdGraph`) if
and only if it satisfies the vicinal threshold adjacency property `IsThresholdAdj`. -/
theorem isThresholdGraph_iff_isThresholdAdj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsThresholdGraph ↔ IsThresholdAdj G :=
  ⟨IsThresholdGraph.isThresholdAdj, IsThresholdAdj.isThresholdGraph⟩

/-- Explicit clique-vs-independent-set Durfee partition of a finite threshold graph `G`
(`IsThresholdAdj G`), yielding an isomorphic copy `H` on `Fin (Fintype.card V)` whose first
`k` vertices form a clique and whose remaining `n - k` vertices form an independent set. -/
theorem threshold_durfee_partition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hthr : IsThresholdAdj G) :
    ∃ (H : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel H.Adj),
      Nonempty (H ≃g G) ∧
      ∃ k : ℕ, k ≤ Fintype.card V ∧
        (∀ i j : Fin (Fintype.card V), i.val < k → j.val < k → i ≠ j → H.Adj i j) ∧
        (∀ i j : Fin (Fintype.card V), k ≤ i.val → k ≤ j.val → ¬ H.Adj i j) ∧
        (∀ w : Fin (Fintype.card V), k ≤ w.val →
          ∀ i : Fin (Fintype.card V), H.Adj w i → i.val < k) ∧
        (∑ v : Fin (Fintype.card V), H.degree v) =
          k * (k - 1) + 2 * ∑ w ∈ Finset.univ.filter
            (fun j : Fin (Fintype.card V) ↦ k ≤ j.val), H.degree w := by
  classical
  let e := thresholdSortEquiv G
  let H := G.comap e
  let _ : DecidableRel H.Adj := Classical.decRel _
  let hiso : H ≃g G := Iso.comap e G
  obtain ⟨k, hk_le, hA_clique, hB_indep, _, _, a, _, _, hB_eq, hsum_deg, _⟩ :=
    threshold_durfee_core G hthr
  have hdeg_sum_H : (∑ v : Fin (Fintype.card V), H.degree v) = ∑ v : V, G.degree v := by
    rw [← Equiv.sum_comp e (fun v ↦ G.degree v)]
    exact Finset.sum_congr rfl fun u _ ↦
      (hiso.degree_eq u).symm.trans (congrArg (fun v ↦ G.degree v) (Iso.comap_apply e G u))
  refine ⟨H, inferInstance, ⟨hiso⟩, k, hk_le, hA_clique, hB_indep, ?_, ?_⟩
  · intro w hw i hwi
    by_contra hik
    exact hB_indep w i hw (not_lt.mp hik) hwi
  · rw [hdeg_sum_H, hsum_deg, hB_eq]

/-- Durfee rank and exact Zagreb degree-square decomposition of a threshold simple graph `G`:
there exist $k \le \lvert V \rvert$ and a non-increasing sequence
$a : \mathrm{Fin}\,k \to \mathbb{N}$ with $a_i \le \lvert V \rvert - k$ such that
$$\sum_{v \in V} \deg_G(v) = k(k - 1) + 2\sum_{i < k} a_i$$
and
$$\sum_{v \in V} \deg_G(v)^2 = k(k - 1)^2 + 2(k - 1)\sum_{i < k} a_i + \sum_{i < k} a_i^2
  + \sum_{i < k} (2i + 1)a_i.$$ -/
theorem threshold_firstZagreb_identity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hthr : IsThresholdAdj G) :
    ∃ (k : ℕ) (_ : k ≤ Fintype.card V) (a : Fin k → ℕ),
      Antitone a ∧
      (∀ i : Fin k, a i ≤ Fintype.card V - k) ∧
      (∑ v : V, G.degree v) = k * (k - 1) + 2 * (∑ i : Fin k, a i) ∧
      (∑ v : V, G.degree v ^ 2) =
        k * (k - 1) ^ 2 + 2 * (k - 1) * (∑ i : Fin k, a i) +
          (∑ i : Fin k, a i ^ 2) + (∑ i : Fin k, (2 * i.val + 1) * a i) := by
  obtain ⟨k, hk_le, _, _, _, _, a, ha_anti, ha_le, _, hsum_deg, hzag⟩ :=
    threshold_durfee_core G hthr
  exact ⟨k, hk_le, a, ha_anti, ha_le, hsum_deg, hzag⟩

/-- Any finite simple graph `G` admits a threshold simple graph `G'` (`IsThresholdAdj G'` and
canonical `G'.IsThresholdGraph`) on the same vertex set with identical edge count,
non-decreasing spectral radius `G.adjSpectralRadius ≤ G'.adjSpectralRadius`, and
`totalSigmaIndex G ≤ totalSigmaIndex G'`. -/
theorem exists_threshold_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      IsThresholdAdj G' ∧ G'.IsThresholdGraph ∧
      G'.edgeFinset.card = G.edgeFinset.card ∧
      G.adjSpectralRadius ≤ G'.adjSpectralRadius ∧
      totalSigmaIndex G ≤ totalSigmaIndex G' := by
  classical
  set B := Fintype.card V * Fintype.card V ^ 2
  have hbound : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], (∑ v : V, H.degree v ^ 2) ≤ B := by
    intro H _
    calc ∑ v : V, H.degree v ^ 2
        ≤ ∑ _v : V, Fintype.card V ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ Nat.pow_le_pow_left (le_of_lt (H.degree_lt_card_verts v)) 2
      _ = B := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  suffices h : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      B - (∑ v : V, H.degree v ^ 2) ≤ m →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        IsThresholdAdj G' ∧ G'.IsThresholdGraph ∧
        G'.edgeFinset.card = H.edgeFinset.card ∧
        H.adjSpectralRadius ≤ G'.adjSpectralRadius ∧
        totalSigmaIndex H ≤ totalSigmaIndex G' from
    h _ G le_rfl
  intro m
  induction m with
  | zero =>
    intro H _ hm
    have hthr : IsThresholdAdj H := by
      intro u v huv hdeg w hwu hwv hvw
      by_contra huw
      have hnsub : ¬ (H.neighborFinset v \ {u} ⊆ H.neighborFinset u \ {v}) := by
        intro hsub
        have hw_mem : w ∈ H.neighborFinset v \ {u} :=
          Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H v w).mpr hvw, Finset.notMem_singleton.mpr hwu⟩
        exact huw ((mem_neighborFinset H u w).mp (Finset.mem_sdiff.mp (hsub hw_mem)).1)
      let _ : DecidableRel (H.kelmans u v).Adj := Classical.decRel _
      obtain ⟨_, _, hstep⟩ := kelmans_sum_degree_sq_and_totalSigma H huv hdeg
      have hlt := hstep hnsub
      have hb := hbound (H.kelmans u v)
      omega
    exact ⟨H, inferInstance, hthr, hthr.isThresholdGraph, rfl, le_rfl, le_rfl⟩
  | succ m ih =>
    intro H _ hm
    by_cases hthr : IsThresholdAdj H
    · exact ⟨H, inferInstance, hthr, hthr.isThresholdGraph, rfl, le_rfl, le_rfl⟩
    · simp only [IsThresholdAdj, not_forall] at hthr
      obtain ⟨u, v, huv, hdeg, w, hwu, hwv, hvw, huw⟩ := hthr
      have hnsub : ¬ (H.neighborFinset v \ {u} ⊆ H.neighborFinset u \ {v}) := by
        intro hsub
        have hw_mem : w ∈ H.neighborFinset v \ {u} :=
          Finset.mem_sdiff.mpr ⟨(mem_neighborFinset H v w).mpr hvw, Finset.notMem_singleton.mpr hwu⟩
        exact huw ((mem_neighborFinset H u w).mp (Finset.mem_sdiff.mp (hsub hw_mem)).1)
      let _ : DecidableRel (H.kelmans u v).Adj := Classical.decRel _
      obtain ⟨_, hsig_le, hstep⟩ := kelmans_sum_degree_sq_and_totalSigma H huv hdeg
      have hlt := hstep hnsub
      have hb := hbound (H.kelmans u v)
      have hedge_step : (H.kelmans u v).edgeFinset.card = H.edgeFinset.card :=
        H.kelmans_card_edgeFinset u v
      have hspec_step : H.adjSpectralRadius ≤ (H.kelmans u v).adjSpectralRadius :=
        H.adjSpectralRadius_le_kelmans u v
      obtain ⟨G', hdec', hthr', hthrG', hedge', hspec', hsig'⟩ := ih (H.kelmans u v) (by omega)
      exact ⟨G', hdec', hthr', hthrG', hedge'.trans hedge_step,
        hspec_step.trans hspec', hsig_le.trans hsig'⟩

end ThresholdDurfee

end

end Papers.arxiv_2506_08213
