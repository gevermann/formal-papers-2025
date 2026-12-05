module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Bipartite $d$-Distance Independent Partition, Beineke–Henning Bound, and $G_{n, k, d}$

Formalization of Section 2 (`thm:bipartite-graphs-gamma_d^1-partition`,
`cor:bipartite-graphs-upper-bound-gamma_d^1`, `con:beineke-henning`, and the non-bipartite
remark $G_{n, k, d}$) of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `bipartite_partition_indepDistDom`: every connected bipartite graph on at least $d + 1$ vertices
  admits a partition into $d + 1$ independent $d$-distance dominating sets.
- `indepDistDomNum_le_of_connected_isBipartite`: $(d + 1) \gamma_d^1(G) \le |V(G)|$ for connected
  bipartite graphs of order at least $d + 1$.
- `beineke_henning_conjecture`: resolution of Conjecture 1.1 (`Beineke–Henning`) for every tree
  of order at least $d + 1$.
- `distDomNum_cliquePathGraph`, `indepDistDomNum_cliquePathGraph`,
  `cliquePathGraph_exceeds_bipartite_bound`: exact invariants for $G_{n, k, d}$ showing necessity
  of bipartiteness.

## Formalization Notes

Note that the paper's `cor:bipartite-graphs-upper-bound-gamma_d^1` omits the hypothesis
`G.Connected` (see `Papers/arxiv_2508_12804/Errata.lean` and `README.md#formalization-notes`);
this module states the sharp connected version `indepDistDomNum_le_of_connected_isBipartite`.
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Bipartite Partition into $d$-Distance Independent Dominating Sets -/

section BipartitePartition

private lemma walk_length_even_iff_coloring {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) : Even p.length ↔ c u = c v := by
  have h2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  induction p with
  | nil => simp
  | @cons a b w hab p' ih =>
      have hne : c a ≠ c b := c.valid hab
      rw [Walk.length_cons, Nat.even_add_one]
      rcases h2 (c a) with ha | ha <;> rcases h2 (c b) with hb | hb <;>
        rcases h2 (c w) with hc | hc <;> simp [ih, ha, hb, hc] at hne ⊢

private lemma dist_mod_two_ne_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (c : G.Coloring (Fin 2)) {x u v : V} (huv : G.Adj u v) :
    G.dist x u % 2 ≠ G.dist x v % 2 := by
  have h2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x u
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist x v
  have hev_p : Even (G.dist x u) ↔ c x = c u := by
    rw [← hp]; exact walk_length_even_iff_coloring c p
  have hev_q : Even (G.dist x v) ↔ c x = c v := by
    rw [← hq]; exact walk_length_even_iff_coloring c q
  have hne : c u ≠ c v := c.valid huv
  intro hmod
  have hiff : Even (G.dist x u) ↔ Even (G.dist x v) := by
    simp only [Nat.even_iff, hmod]
  have hc : c x = c u ↔ c x = c v := hev_p.symm.trans (hiff.trans hev_q)
  rcases h2 (c x) with hx | hx <;> rcases h2 (c u) with hu | hu <;>
    rcases h2 (c v) with hv | hv <;> simp_all

private lemma mod_succ_ne_of_pos {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    a % (d + 1) ≠ (a + 1) % (d + 1) := by
  have hlt : a % (d + 1) < d + 1 := Nat.mod_lt a (Nat.succ_pos d)
  rw [Nat.add_mod]
  by_cases h : a % (d + 1) < d
  · have h1 : (a % (d + 1) + 1 % (d + 1)) % (d + 1) = a % (d + 1) + 1 := by
      rw [Nat.mod_eq_of_lt (by omega : 1 < d + 1), Nat.mod_eq_of_lt (by omega)]
    omega
  · have heq : a % (d + 1) = d := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega : 1 < d + 1), Nat.mod_self]
    omega

private lemma dist_getVert_le_of_walk {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {m : ℕ} (hm : m ≤ p.length) :
    G.dist a (p.getVert m) ≤ m ∧ G.dist (p.getVert m) b ≤ p.length - m := by
  induction p generalizing m with
  | nil =>
      simp only [Walk.length_nil, Nat.le_zero] at hm
      subst hm
      simp
  | @cons u w b' huw q ih =>
      cases m with
      | zero => exact ⟨by simp, G.dist_le (Walk.cons huw q)⟩
      | succ k =>
          simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hm
          obtain ⟨h1, h2⟩ := ih hm
          refine ⟨?_, ?_⟩
          · have htri := huw.reachable.dist_triangle_left (q.getVert k)
            rw [dist_eq_one_iff_adj.mpr huw] at htri
            simpa [Walk.getVert_cons] using
              htri.trans (by omega : 1 + G.dist w (q.getVert k) ≤ k + 1)
          · simpa [Walk.getVert_cons, Nat.succ_sub_succ_eq_sub] using h2

private lemma dist_split_of_length_eq_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) {m : ℕ} (hm : m ≤ p.length) :
    G.dist a (p.getVert m) = m ∧ G.dist (p.getVert m) b = p.length - m := by
  obtain ⟨h1, h2⟩ := dist_getVert_le_of_walk p hm
  have htri : p.length ≤ G.dist a (p.getVert m) + G.dist (p.getVert m) b := by
    rw [hp]
    exact hconn.dist_triangle
  omega

private lemma exists_getVert_dist_eq_of_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x u y : V} (q : G.Walk u y) {t : ℕ} (hle : G.dist x u ≤ t) (hge : t ≤ G.dist x y) :
    ∃ k ≤ q.length, G.dist x (q.getVert k) = t := by
  revert hle hge
  induction q with
  | nil =>
      intro hle hge
      exact ⟨0, le_rfl, le_antisymm hle hge⟩
  | @cons u' w y' huw q' ih =>
      intro hle hge
      by_cases heq : G.dist x u' = t
      · exact ⟨0, Nat.zero_le _, heq⟩
      · have hlt : G.dist x u' < t := lt_of_le_of_ne hle heq
        have hw : G.dist x w ≤ G.dist x u' + 1 := by
          have htri := (hconn.dist_triangle (u := x) (v := u') (w := w))
          rwa [dist_eq_one_iff_adj.mpr huw] at htri
        obtain ⟨k, hk, hdk⟩ := ih (by omega) hge
        exact ⟨k + 1, Nat.succ_le_succ hk, by simpa [Walk.getVert_cons] using hdk⟩

private lemma exists_bipartite_partition_of_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hbip : G.IsBipartite)
    (hn : d + 1 ≤ Fintype.card V) (hdiam : G.diam ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ i : Fin (d + 1), G.IsIndepDistDominatingSet d (c ⁻¹' {i}) := by
  classical
  have h2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  obtain ⟨col⟩ := hbip
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let X : Finset V := Finset.univ.filter fun v ↦ col v = 0
  let Y : Finset V := Finset.univ.filter fun v ↦ col v = 1
  have hXY_disj : Disjoint X Y := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp_all
  have hXY_union : X ∪ Y = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, X, Y]
    exact h2 (col v)
  have hXY_card : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hXY_disj, hXY_union, Finset.card_univ]
  have hX_pos : 1 ≤ X.card := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw _ =>
        have hne : col u ≠ col w := col.valid huw
        rcases h2 (col u) with hu | hu <;> rcases h2 (col w) with hw | hw
        · exact absurd (hu.trans hw.symm) hne
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        · exact absurd (hu.trans hw.symm) hne
  have hY_pos : 1 ≤ Y.card := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw _ =>
        have hne : col u ≠ col w := col.valid huw
        rcases h2 (col u) with hu | hu <;> rcases h2 (col w) with hw | hw
        · exact absurd (hu.trans hw.symm) hne
        · exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        · exact absurd (hu.trans hw.symm) hne
  let kX : ℕ := min X.card d
  let kY : ℕ := d + 1 - kX
  have hkX_pos : 1 ≤ kX := le_min hX_pos hd
  have hkX_le_d : kX ≤ d := min_le_right _ _
  have hkX_le_X : kX ≤ X.card := min_le_left _ _
  have hkY_pos : 1 ≤ kY := by omega
  have hkY_le_Y : kY ≤ Y.card := by omega
  have hk_sum : kX + kY = d + 1 := by omega
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let c : V → Fin (d + 1) := fun v ↦
    if hv : v ∈ X then ⟨min (eX ⟨v, hv⟩).val (kX - 1), by omega⟩
    else ⟨kX + min (eY ⟨v, by
      have hvU : v ∈ X ∪ Y := hXY_union.symm ▸ Finset.mem_univ v
      exact (Finset.mem_union.mp hvU).resolve_left hv⟩).val (kY - 1), by omega⟩
  have hc_X : ∀ (u : V) (hu : u ∈ X), (c u).val = min (eX ⟨u, hu⟩).val (kX - 1) := by
    intro u hu
    dsimp only [c]
    split_ifs
    rfl
  have hc_notX : ∀ (u : V) (hu : u ∉ X),
      (c u).val = kX + min (eY ⟨u, (Finset.mem_union.mp
        (hXY_union.symm ▸ Finset.mem_univ u)).resolve_left hu⟩).val (kY - 1) := by
    intro u hu
    dsimp only [c]
    split_ifs
    rfl
  have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hediam : G.ediam ≤ d := by
    rw [← natCast_diam_eq_ediam_iff.mpr hne_top]
    exact Nat.cast_le.mpr hdiam
  refine ⟨c, fun i ↦ ⟨?_, IsDistDominatingSet.of_ediam_le hediam ?_⟩⟩
  · intro u hu v hv _ hadj
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu hv
    by_cases hiu : i.val < kX
    · have huX : u ∈ X := by
        by_contra hno
        have hge : kX ≤ (c u).val := by rw [hc_notX u hno]; omega
        rw [hu] at hge; omega
      have hvX : v ∈ X := by
        by_contra hno
        have hge : kX ≤ (c v).val := by rw [hc_notX v hno]; omega
        rw [hv] at hge; omega
      have h0u : col u = 0 := (Finset.mem_filter.mp huX).2
      have h0v : col v = 0 := (Finset.mem_filter.mp hvX).2
      exact col.valid hadj (h0u.trans h0v.symm)
    · have huY : u ∈ Y := by
        by_cases huX : u ∈ X
        · have hlt : (c u).val < kX := by rw [hc_X u huX]; omega
          rw [hu] at hlt; omega
        · exact (Finset.mem_union.mp (hXY_union.symm ▸ Finset.mem_univ u)).resolve_left huX
      have hvY : v ∈ Y := by
        by_cases hvX : v ∈ X
        · have hlt : (c v).val < kX := by rw [hc_X v hvX]; omega
          rw [hv] at hlt; omega
        · exact (Finset.mem_union.mp (hXY_union.symm ▸ Finset.mem_univ v)).resolve_left hvX
      have h1u : col u = 1 := (Finset.mem_filter.mp huY).2
      have h1v : col v = 1 := (Finset.mem_filter.mp hvY).2
      exact col.valid hadj (h1u.trans h1v.symm)
  · by_cases hi : i.val < kX
    · have hilt : i.val < Fintype.card X := by
        simpa [Fintype.card_coe] using lt_of_lt_of_le hi hkX_le_X
      let x := eX.symm ⟨i.val, hilt⟩
      have hval : (eX ⟨x.1, x.2⟩).val = i.val := by
        simp [x]
      refine ⟨x.1, ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      apply Fin.ext
      rw [hc_X x.1 x.2, hval]
      omega
    · have hilt : i.val - kX < Fintype.card Y := by
        simpa [Fintype.card_coe] using (by omega : i.val - kX < Y.card)
      let y := eY.symm ⟨i.val - kX, hilt⟩
      have hyX : y.1 ∉ X := Finset.disjoint_right.mp hXY_disj y.2
      have hval : (eY ⟨y.1, y.2⟩).val = i.val - kX := by
        simp [y]
      refine ⟨y.1, ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      apply Fin.ext
      rw [hc_notX y.1 hyX]
      have heq_mem : (⟨y.1, (Finset.mem_union.mp
          (hXY_union.symm ▸ Finset.mem_univ y.1)).resolve_left hyX⟩ : Y) = ⟨y.1, y.2⟩ := rfl
      rw [heq_mem, hval]
      omega

/-- **Theorem 2.1 (`thm:bipartite-graphs-gamma_d^1-partition`)**: If $d \ge 1$ and $G$ is a
connected bipartite graph of order at least $d + 1$, then $V(G)$ can be partitioned into $d + 1$
independent $d$-distance dominating sets. -/
theorem bipartite_partition_indepDistDom {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hbip : G.IsBipartite)
    (hn : d + 1 ≤ Fintype.card V) :
    ∃ c : V → Fin (d + 1),
      ∀ i : Fin (d + 1), G.IsIndepDistDominatingSet d (c ⁻¹' {i}) := by
  by_cases hdiam : G.diam ≤ d
  · exact exists_bipartite_partition_of_diam_le hd hconn hbip hn hdiam
  · have hZ : d + 1 ≤ G.diam := by omega
    have : Nonempty V := hconn.nonempty
    obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
    obtain ⟨col⟩ := hbip
    let c : V → Fin (d + 1) := fun u ↦ ⟨G.dist x u % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
    refine ⟨c, fun i ↦ ⟨?_, ?_⟩⟩
    · intro u hu v hv _ hadj
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c, Fin.ext_iff] at hu hv
      have hmod2 := dist_mod_two_ne_of_adj hconn col (x := x) hadj
      have hdiff := hadj.diff_dist_adj (u := x)
      rcases hdiff with heq | hplus | hminus
      · exact hmod2 (by omega)
      · exact mod_succ_ne_of_pos hd (G.dist x u) (by rw [← hplus, hu, hv])
      · have hpos : 0 < G.dist x u := by
          by_contra h0
          have h0' : G.dist x u = 0 := by omega
          rw [h0'] at hminus
          exact hmod2 (by simp [h0', hminus])
        have hsucc : G.dist x u = G.dist x v + 1 := by omega
        exact mod_succ_ne_of_pos hd (G.dist x v) (by rw [← hsucc, hv, hu])
    · intro u
      set s := G.dist x u
      have hdom_of_le :
          ∀ w : V, c w = i → G.dist u w ≤ d → ∃ v ∈ c ⁻¹' {i}, G.edist u v ≤ d := by
        intro w hw hdw
        refine ⟨w, hw, ?_⟩
        rw [← (hconn u w).coe_dist_eq_edist]
        exact Nat.cast_le.mpr hdw
      by_cases hle : i.val ≤ s % (d + 1)
      · let k := s - (s % (d + 1) - i.val)
        have hmod_le : s % (d + 1) ≤ s := Nat.mod_le s (d + 1)
        have hmod_lt : s % (d + 1) < d + 1 := Nat.mod_lt s (Nat.succ_pos d)
        obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x u
        have hk_le : k ≤ p.length := by rw [hp]; omega
        obtain ⟨hdk, hdu⟩ := dist_split_of_length_eq_dist hconn p hp (m := k) hk_le
        let w := p.getVert k
        refine hdom_of_le w ?_ ?_
        · ext
          change G.dist x w % (d + 1) = i.val
          rw [hdk]
          have hdiv : s = s / (d + 1) * (d + 1) + s % (d + 1) := (Nat.div_add_mod' s (d + 1)).symm
          have hk_eq : k = s / (d + 1) * (d + 1) + i.val := by omega
          rw [hk_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · rw [SimpleGraph.dist_comm, hdu, hp]
          omega
      · by_cases hs : d + 1 ≤ s
        · let k := (s / (d + 1) - 1) * (d + 1) + i.val
          have hq : 1 ≤ s / (d + 1) := Nat.div_pos hs (Nat.succ_pos d)
          have hdiv : s = s / (d + 1) * (d + 1) + s % (d + 1) := (Nat.div_add_mod' s (d + 1)).symm
          have hk_le_s : k ≤ s := by
            change (s / (d + 1) - 1) * (d + 1) + i.val ≤ s
            rw [Nat.sub_mul, one_mul]
            have hmul_le : d + 1 ≤ s / (d + 1) * (d + 1) := Nat.le_mul_of_pos_left _ hq
            omega
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x u
          have hkp : k ≤ p.length := by rw [hp]; exact hk_le_s
          obtain ⟨hdk, hdu⟩ := dist_split_of_length_eq_dist hconn p hp (m := k) hkp
          let w := p.getVert k
          refine hdom_of_le w ?_ ?_
          · ext
            change G.dist x w % (d + 1) = i.val
            rw [hdk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
          · rw [SimpleGraph.dist_comm, hdu, hp]
            have hmod_lt : s % (d + 1) < d + 1 := Nat.mod_lt s (Nat.succ_pos d)
            have hmul : (s / (d + 1) - 1) * (d + 1) + (d + 1) = s / (d + 1) * (d + 1) := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
              exact Nat.le_mul_of_pos_left _ hq
            omega
        · have hs_lt : s < i.val := by
            have hsm : s % (d + 1) = s := Nat.mod_eq_of_lt (by omega)
            omega
          obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist u y
          have hiy : i.val ≤ G.dist x y := by rw [hxy]; omega
          obtain ⟨k, hk_le, hdw⟩ := exists_getVert_dist_eq_of_le hconn q (le_of_lt hs_lt) hiy
          obtain ⟨hduw, hdwy⟩ := dist_split_of_length_eq_dist hconn q hq (m := k) hk_le
          have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
          have hduy_le : G.dist u y ≤ G.diam := G.dist_le_diam hne_top
          have hwy_ge : G.diam - i.val ≤ G.dist (q.getVert k) y := by
            have htri := hconn.dist_triangle (u := x) (v := q.getVert k) (w := y)
            omega
          refine hdom_of_le (q.getVert k) ?_ ?_
          · ext
            change G.dist x (q.getVert k) % (d + 1) = i.val
            rw [hdw, Nat.mod_eq_of_lt i.isLt]
          · have hsum : G.dist u (q.getVert k) + G.dist (q.getVert k) y = G.dist u y := by
              rw [hduw, hdwy, hq]
              omega
            omega

/-- **Corollary 2.2 (`cor:bipartite-graphs-upper-bound-gamma_d^1`, connected form)**: for any
$d \ge 1$ and connected bipartite graph $G$ of order $n \ge d + 1$,
$(d + 1) \gamma_d^1(G) \le n$. (See `Papers/arxiv_2508_12804/Errata.lean` for disconnected
bipartite counterexamples demonstrating that `G.Connected` is needed.) -/
theorem indepDistDomNum_le_of_connected_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hbip : G.IsBipartite)
    (hn : d + 1 ≤ Fintype.card V) :
    (d + 1) * G.indepDistDomNum d ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := bipartite_partition_indepDistDom hd hconn hbip hn
  exact mul_indepDistDomNum_le_card_of_partition c hc

/-- Natural-division form of `indepDistDomNum_le_of_connected_isBipartite`. -/
theorem indepDistDomNum_le_div_of_connected_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected) (hbip : G.IsBipartite)
    (hn : d + 1 ≤ Fintype.card V) :
    G.indepDistDomNum d ≤ Fintype.card V / (d + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr <| by
    rw [mul_comm]
    exact indepDistDomNum_le_of_connected_isBipartite hd hconn hbip hn

/-- **Conjecture 1.1 (`con:beineke-henning`, Beineke–Henning 1994)**: for any $d \ge 1$ and tree
$T$ of order $n \ge d + 1$, $(d + 1) \gamma_d^1(T) \le n$ (and hence $\gamma_d^1(T) \le n/(d+1)$).
-/
theorem beineke_henning_conjecture {V : Type*} [Fintype V] {T : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hT : T.IsTree) (hn : d + 1 ≤ Fintype.card V) :
    (d + 1) * T.indepDistDomNum d ≤ Fintype.card V :=
  indepDistDomNum_le_of_connected_isBipartite hd hT.connected hT.isBipartite hn

/-- Natural-division form of `beineke_henning_conjecture`. -/
theorem indepDistDomNum_le_div_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hT : T.IsTree) (hn : d + 1 ≤ Fintype.card V) :
    T.indepDistDomNum d ≤ Fintype.card V / (d + 1) :=
  indepDistDomNum_le_div_of_connected_isBipartite hd hT.connected hT.isBipartite hn

end BipartitePartition

/-! ### 2. Non-Bipartite Counterexample Family $G_{n, k, d}$ (`L174`) -/

section CliquePathRemark

private lemma walk_cliquePathGraph_inr_to_base {n k d : ℕ} (a : Fin n) (p : Fin k)
    (i : Fin d) :
    ∃ w : (cliquePathGraph n k d).Walk (.inl a) (.inr (a, p, i)), w.length = i.val + 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = i.val := ⟨i.val, rfl⟩
  induction m generalizing i with
  | zero =>
      have hi0 : i.val = 0 := hm.symm
      exact ⟨Walk.cons (cliquePathGraph_adj_inl_inr.mpr ⟨rfl, hi0⟩) Walk.nil, by simp [hi0]⟩
  | succ m' ih =>
      have hi_lt : m' < d := by omega
      let i' : Fin d := ⟨m', hi_lt⟩
      obtain ⟨w', hw'⟩ := ih i' rfl
      have hadj : (cliquePathGraph n k d).Adj (.inr (a, p, i')) (.inr (a, p, i)) :=
        cliquePathGraph_adj_inr_inr.mpr
          ⟨rfl, rfl, pathGraph_adj.mpr (Or.inl (by dsimp [i']; omega))⟩
      exact ⟨w'.concat hadj, by rw [Walk.length_concat, hw']; dsimp [i']; omega⟩

private lemma walk_cliquePathGraph_last_inv {n k d : ℕ} (hd : 1 ≤ d) (a : Fin n) (p : Fin k) :
    ∀ (len : ℕ), len ≤ d →
      ∀ {y : Fin n ⊕ (Fin n × Fin k × Fin d)}
        (w : (cliquePathGraph n k d).Walk y (.inr (a, p, ⟨d - 1, by omega⟩))),
        w.length = len →
        (y = .inl a ∧ len = d) ∨
          (∃ j : Fin d, y = .inr (a, p, j) ∧ d - 1 ≤ len + j.val)
  | 0, _, _, w, hw => by
      cases w with
      | nil => exact Or.inr ⟨⟨d - 1, by omega⟩, rfl, by simp⟩
      | cons _ _ => simp at hw
  | len + 1, hlen, y, w, hw => by
      cases w with
      | nil => simp at hw
      | @cons _ z _ hyz w' =>
          have hw' : w'.length = len := by simpa using hw
          rcases walk_cliquePathGraph_last_inv hd a p len (by omega) w' hw' with
            ⟨_, _⟩ | ⟨j, rfl, hbound⟩
          · omega
          · rcases y with b | ⟨b, p', i⟩
            · obtain ⟨rfl, hj0⟩ := cliquePathGraph_adj_inl_inr.mp hyz
              rw [hj0, add_zero] at hbound
              exact Or.inl ⟨rfl, by omega⟩
            · obtain ⟨rfl, rfl, hij⟩ := cliquePathGraph_adj_inr_inr.mp hyz
              rw [pathGraph_adj] at hij
              exact Or.inr ⟨i, rfl, by omega⟩

private lemma mem_block_of_edist_cliquePathGraph_last {n k d : ℕ} (hd : 1 ≤ d)
    (a : Fin n) (p : Fin k) {u : Fin n ⊕ (Fin n × Fin k × Fin d)}
    (hu : (cliquePathGraph n k d).edist (.inr (a, p, ⟨d - 1, by omega⟩)) u ≤ d) :
    u = .inl a ∨ ∃ i : Fin d, u = .inr (a, p, i) := by
  have hne_top : (cliquePathGraph n k d).edist (.inr (a, p, ⟨d - 1, by omega⟩)) u ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top d) hu
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne_top
  have hq_le : q.length ≤ d := Nat.cast_le.mp (hq.symm ▸ hu)
  rcases walk_cliquePathGraph_last_inv hd a p q.reverse.length (by simpa using hq_le)
      q.reverse rfl with ⟨rfl, _⟩ | ⟨j, rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, rfl⟩

private lemma walk_cliquePathGraph_inr_le_last {n k d : ℕ} (hd : 1 ≤ d) (a : Fin n) (p : Fin k)
    (i : Fin d) :
    (cliquePathGraph n k d).edist (.inr (a, p, i)) (.inr (a, p, ⟨d - 1, by omega⟩)) ≤ d := by
  have hadj : ∀ m : ℕ, (hm : m < d) →
      ∃ w : (cliquePathGraph n k d).Walk (.inr (a, p, ⟨m, hm⟩)) (.inr (a, p, ⟨d - 1, by omega⟩)),
        w.length = d - 1 - m := by
    intro m hm
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = d - 1 - m := ⟨d - 1 - m, rfl⟩
    induction t generalizing m with
    | zero =>
        have hmeq : m = d - 1 := by omega
        subst hmeq
        exact ⟨Walk.nil, by simp⟩
    | succ t' ih =>
        have hm1 : m + 1 < d := by omega
        obtain ⟨w', hw'⟩ := ih (m + 1) hm1 (by omega)
        have hstep : (cliquePathGraph n k d).Adj (.inr (a, p, ⟨m, hm⟩))
            (.inr (a, p, ⟨m + 1, hm1⟩)) :=
          cliquePathGraph_adj_inr_inr.mpr ⟨rfl, rfl, pathGraph_adj.mpr (Or.inl rfl)⟩
        exact ⟨Walk.cons hstep w', by simp [hw']; omega⟩
  obtain ⟨w, hw⟩ := hadj i.val i.isLt
  have hle : (cliquePathGraph n k d).edist (.inr (a, p, i))
      (.inr (a, p, ⟨d - 1, by omega⟩)) ≤ w.length := by
    simpa using (cliquePathGraph n k d).edist_le w
  exact hle.trans (Nat.cast_le.mpr (by omega))

/-- For $d, k \ge 1$, $\gamma_d(G_{n, k, d}) = n$. -/
theorem distDomNum_cliquePathGraph {n k d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (cliquePathGraph n k d).distDomNum d = n := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin n ⊕ (Fin n × Fin k × Fin d)) :=
      (Finset.univ : Finset (Fin n)).image Sum.inl
    have hdom : (cliquePathGraph n k d).IsDistDominatingSet d (S : Set _) := by
      intro v
      rcases v with a | ⟨a, p, i⟩
      · exact ⟨.inl a, by simp [S], by simp⟩
      · obtain ⟨w, hw⟩ := walk_cliquePathGraph_inr_to_base a p i
        refine ⟨.inl a, by simp [S], ?_⟩
        rw [SimpleGraph.edist_comm]
        exact ((cliquePathGraph n k d).edist_le w).trans (Nat.cast_le.mpr (by omega))
    have hcard : S.card = n := by
      simpa [S] using
        Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) Sum.inl_injective
    exact ((cliquePathGraph n k d).distDomNum_le_of_isDistDominatingSet hdom).trans_eq hcard
  · obtain ⟨D, hD, hcard⟩ := (cliquePathGraph n k d).exists_isDistDominatingSet_card_eq_distDomNum d
    rw [← hcard]
    let p₀ : Fin k := ⟨0, hk⟩
    let B : Fin n → Finset (Fin n ⊕ (Fin n × Fin k × Fin d)) := fun a ↦
      D.filter fun u ↦ u = .inl a ∨ ∃ i : Fin d, u = .inr (a, p₀, i)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) B := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u ha hb
      simp only [Finset.mem_filter, B] at ha hb
      rcases ha.2 with rfl | ⟨i, rfl⟩ <;> rcases hb.2 with h | ⟨j, h⟩ <;> simp_all
    have hnonempty : ∀ a : Fin n, 1 ≤ (B a).card := fun a ↦ by
      obtain ⟨u, hu, hdu⟩ := hD (.inr (a, p₀, ⟨d - 1, by omega⟩))
      refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
      exact mem_block_of_edist_cliquePathGraph_last hd a p₀ hdu
    calc n = ∑ _a : Fin n, 1 := by simp
      _ ≤ ∑ a : Fin n, (B a).card := Finset.sum_le_sum fun a _ ↦ hnonempty a
      _ = (Finset.univ.biUnion B).card :=
          (Finset.card_biUnion
            (fun a _ b _ h ↦ hdisj (Finset.mem_univ a) (Finset.mem_univ b) h)).symm
      _ ≤ D.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ ↦ Finset.filter_subset _ D)

/-- For $d, n, k \ge 1$, $\gamma_d^1(G_{n, k, d}) = 1 + (n - 1)k$. -/
theorem indepDistDomNum_cliquePathGraph {n k d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (cliquePathGraph n k d).indepDistDomNum d = 1 + (n - 1) * k := by
  let a₀ : Fin n := ⟨0, hn⟩
  let last : Fin d := ⟨d - 1, by omega⟩
  refine le_antisymm ?_ ?_
  · let P : Finset (Fin n ⊕ (Fin n × Fin k × Fin d)) :=
      Finset.univ.filter fun u ↦ ∃ a : Fin n, ∃ p : Fin k, a ≠ a₀ ∧ u = .inr (a, p, last)
    let S : Finset (Fin n ⊕ (Fin n × Fin k × Fin d)) := insert (.inl a₀) P
    have hind : (cliquePathGraph n k d).IsIndepSet (S : Set _) := by
      intro x hx y hy hne hadj
      simp only [Finset.coe_insert, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_insert_iff, Set.mem_ofPred_eq, S, P] at hx hy
      rcases hx with rfl | ⟨a, p, ha0, rfl⟩ <;> rcases hy with rfl | ⟨b, q, hb0, rfl⟩
      · exact hne rfl
      · exact hb0 (cliquePathGraph_adj_inl_inr.mp hadj).1.symm
      · exact ha0 (cliquePathGraph_adj_inr_inl.mp hadj).1
      · obtain ⟨rfl, rfl, hij⟩ := cliquePathGraph_adj_inr_inr.mp hadj
        exact (pathGraph d).ne_of_adj hij rfl
    have hdom : (cliquePathGraph n k d).IsDistDominatingSet d (S : Set _) := by
      intro v
      rcases v with b | ⟨b, q, j⟩
      · by_cases hb0 : b = a₀
        · subst hb0
          exact ⟨.inl a₀, by simp [S], by simp⟩
        · exact ⟨.inl a₀, by simp [S], (edist_eq_one_iff_adj.mpr (cliquePathGraph_adj_inl_inl.mpr
            hb0)).le.trans (Nat.cast_le.mpr hd)⟩
      · by_cases hb0 : b = a₀
        · subst hb0
          obtain ⟨w, hw⟩ := walk_cliquePathGraph_inr_to_base a₀ q j
          refine ⟨.inl a₀, by simp [S], ?_⟩
          rw [SimpleGraph.edist_comm]
          exact ((cliquePathGraph n k d).edist_le w).trans (Nat.cast_le.mpr (by omega))
        · refine ⟨.inr (b, q, last), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, q, hb0, rfl⟩)), ?_⟩
          exact walk_cliquePathGraph_inr_le_last hd b q j
    have hPcard : P.card = (n - 1) * k := by
      let f : {a : Fin n // a ≠ a₀} × Fin k → (Fin n ⊕ (Fin n × Fin k × Fin d)) :=
        fun ⟨⟨a, _⟩, p⟩ ↦ .inr (a, p, last)
      have hfinj : Function.Injective f := fun ⟨⟨a₁, _⟩, p₁⟩ ⟨⟨a₂, _⟩, p₂⟩ h ↦ by
        simp only [f, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _⟩ := h
        rfl
      have hPeq : P = Finset.univ.image f := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.exists, Subtype.exists, P, f]
        constructor
        · rintro ⟨a, p, ha0, rfl⟩
          exact ⟨a, ha0, p, rfl⟩
        · rintro ⟨a, ha0, p, rfl⟩
          exact ⟨a, p, ha0, rfl⟩
      rw [hPeq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      have hsub : Fintype.card {a : Fin n // a ≠ a₀} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq a₀]
      rw [hsub]
    have hnot : Sum.inl a₀ ∉ P := by simp [P]
    have hScard : S.card = 1 + (n - 1) * k := by
      rw [Finset.card_insert_of_notMem hnot, hPcard, add_comm]
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq hScard
  · obtain ⟨D, hD, hcard⟩ :=
      (cliquePathGraph n k d).exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos hd
    rw [← hcard]
    let B : Fin n × Fin k → Finset (Fin n ⊕ (Fin n × Fin k × Fin d)) := fun ⟨a, p⟩ ↦
      D.filter fun u ↦ ∃ i : Fin d, u = .inr (a, p, i)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n × Fin k)) B := by
      rintro ⟨a₁, p₁⟩ _ ⟨a₂, p₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter, B] at hu₁ hu₂
      obtain ⟨_, i, rfl⟩ := hu₁
      obtain ⟨_, j, heq⟩ := hu₂
      simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
      exact hne (Prod.ext heq.1 heq.2.1)
    by_cases hbase : ∃ a₁ : Fin n, .inl a₁ ∈ D
    · obtain ⟨a₁, ha₁⟩ := hbase
      have hne_base : ∀ b : Fin n, b ≠ a₁ → .inl b ∉ D := fun b hb hbd ↦
        hD.isIndepSet ha₁ hbd (fun h ↦ hb (Sum.inl.inj h).symm)
          (cliquePathGraph_adj_inl_inl.mpr hb.symm)
      have hB_pos : ∀ bp : Fin n × Fin k, bp.1 ≠ a₁ → 1 ≤ (B bp).card := fun ⟨b, p⟩ hb ↦ by
        obtain ⟨u, huD, hdu⟩ := hD.isDistDominatingSet (.inr (b, p, last))
        rcases mem_block_of_edist_cliquePathGraph_last hd b p hdu with rfl | ⟨i, rfl⟩
        · exact absurd huD (hne_base b hb)
        · exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨huD, i, rfl⟩⟩
      let rest : Finset (Fin n × Fin k) := Finset.univ.filter fun bp ↦ bp.1 ≠ a₁
      have ha₁_not_mem : Sum.inl a₁ ∉ rest.biUnion B := by
        simp [B]
      have hsub : insert (Sum.inl a₁) (rest.biUnion B) ⊆ D := by
        refine Finset.insert_subset_iff.mpr ⟨ha₁, Finset.biUnion_subset.mpr fun _ _ ↦
          Finset.filter_subset _ D⟩
      have hrest_card : rest.card = (n - 1) * k := by
        have hcomp : rest = ((Finset.univ.filter fun a : Fin n ↦ a ≠ a₁) ×ˢ
            (Finset.univ : Finset (Fin k))) := by
          ext ⟨b, p⟩; simp [rest]
        rw [hcomp, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have hf : (Finset.univ.filter fun a : Fin n ↦ a ≠ a₁).card = n - 1 := by
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ,
            Fintype.card_fin]
        rw [hf]
      calc 1 + (n - 1) * k = 1 + rest.card := by rw [hrest_card]
        _ = 1 + ∑ _bp ∈ rest, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ 1 + ∑ bp ∈ rest, (B bp).card :=
            Nat.add_le_add_left
              (Finset.sum_le_sum fun bp hbp ↦ hB_pos bp (Finset.mem_filter.mp hbp).2) 1
        _ = 1 + (rest.biUnion B).card := by
            rw [Finset.card_biUnion
              (fun x _ y _ h ↦ hdisj (Finset.mem_univ x) (Finset.mem_univ y) h)]
        _ = (insert (.inl a₁) (rest.biUnion B)).card := by
            rw [Finset.card_insert_of_notMem ha₁_not_mem, add_comm]
        _ ≤ D.card := Finset.card_le_card hsub
    · push Not at hbase
      have hB_pos : ∀ bp : Fin n × Fin k, 1 ≤ (B bp).card := fun ⟨b, p⟩ ↦ by
        obtain ⟨u, huD, hdu⟩ := hD.isDistDominatingSet (.inr (b, p, last))
        rcases mem_block_of_edist_cliquePathGraph_last hd b p hdu with rfl | ⟨i, rfl⟩
        · exact absurd huD (hbase b)
        · exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨huD, i, rfl⟩⟩
      have hle_nk : n * k ≤ D.card := by
        calc n * k = (Finset.univ : Finset (Fin n × Fin k)).card := by simp
          _ = ∑ _bp : Fin n × Fin k, 1 := by simp
          _ ≤ ∑ bp : Fin n × Fin k, (B bp).card := Finset.sum_le_sum fun bp _ ↦ hB_pos bp
          _ = (Finset.univ.biUnion B).card :=
              (Finset.card_biUnion
                (fun x _ y _ h ↦ hdisj (Finset.mem_univ x) (Finset.mem_univ y) h)).symm
          _ ≤ D.card :=
              Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ D)
      have hnk_ge : 1 + (n - 1) * k ≤ n * k := by
        have : n = (n - 1) + 1 := by omega
        calc 1 + (n - 1) * k ≤ k + (n - 1) * k := Nat.add_le_add_right hk _
          _ = ((n - 1) + 1) * k := by ring
          _ = n * k := by rw [← this]
      exact hnk_ge.trans hle_nk

/-- **Section 2 Remark (`L174`)**: for $d \ge 1$, $n \ge d + 2$, and $k \ge 2$, the non-bipartite
graph $G_{n, k, d}$ violates $(d + 1) \gamma_d^1(G) \le |V(G)|$. -/
theorem cliquePathGraph_exceeds_bipartite_bound {n k d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n)
    (hk : 2 ≤ k) :
    Fintype.card (Fin n ⊕ (Fin n × Fin k × Fin d)) <
      (d + 1) * (cliquePathGraph n k d).indepDistDomNum d := by
  rw [card_cliquePathGraph, indepDistDomNum_cliquePathGraph hd (by omega) (by omega)]
  set m : ℕ := n - 1
  have h1 : n = m + 1 := by omega
  have hm : d + 1 ≤ m := by omega
  rw [h1]
  nlinarith

end CliquePathRemark

end Papers.arxiv_2508_12804

