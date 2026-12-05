module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martín Matamala and Luciano
Villarroel-Sepúlveda, "Chen-Chvátal Conjecture for Graphs of Diameter 3",
arXiv:2512.12047 (v1), https://arxiv.org/abs/2512.12047v1. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12047.FamilyMPrime
public import Papers.arxiv_2512_12047.CaseR1EmptyA1

/-!
# Section 4, Part I: Setup and Claims 4.1.1--4.1.6 ($R = \emptyset$)

This module formalizes the first half of Section 4 (`main.tex:495-593`) of
`arXiv:2512.12047v1`, developing the distance-3 pair partitions $A(x, w), B(x, w),
C(x, w), D(x, w), D'(x, w)$, the matching bijection `pairMapF` between $B(x, w)$ and
$B(w, x)$, and Claims 4.1.1--4.1.6 under $R = \emptyset$.

## Main declarations

* `claim_r_empty_pairSetB_props`: Claim 4.1.1.
* `pairMapF`: matching map $f : B(x, w) \to B(w, x)$ with $\overline{wu} = \overline{xf(u)}$.
* `claim_r_empty_pairMapF_bijOn`: Claim 4.1.2.
* `claim_r_empty_no_edges_B_C_DPrime`: Claim 4.1.3.
* `claim_r_empty_six_disjoint`: Claim 4.1.4.
* `claim_r_empty_pairSetB_nonempty`: Claim 4.1.5 ($B(x, w) \neq \emptyset$).
* `claim_r_empty_seven_disjoint`: Claim 4.1.6.
-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section CaseREmptySetup

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex $v \in N^2(x)$ in a graph of diameter 3 has a common neighbor with $x$. -/
lemma exists_common_neighbor_of_mem_distSet_two (hdiam : G.diam = 3) {x v : V}
    (hv : v ∈ distSet G x 2) :
    ∃ u : V, G.Adj v u ∧ u ∈ G.neighborSet x := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist x v
  have hlen2 : q.length = 2 := hq.trans hv
  cases q with
  | nil => simp at hlen2
  | @cons _ u _ hadj1 q1 =>
    cases q1 with
    | nil => simp at hlen2
    | @cons _ _ _ hadj2 q2 =>
      cases q2 with
      | nil => exact ⟨u, hadj2.symm, hadj1⟩
      | cons _ _ =>
        simp only [Walk.length_cons] at hlen2
        omega

/-- $R = \emptyset$ means $\mathcal{L}^y_2$ and $\mathcal{L}^y_3$ are disjoint at every
vertex $y \in V$. -/
lemma disjoint_linesAtDist_of_setR_eq_empty (hR : setR G = ∅) (y : V) :
    Disjoint (linesAtDist G y 2) (linesAtDist G y 3) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hm : y ∈ setR G := Set.nonempty_iff_ne_empty.mpr hne
  rw [hR] at hm
  exact hm

/-- When $y \notin R$ (`setR G = ∅`), `fun z ↦ line G y z` is injective on the union
$N^2(y) \cup N^3(y)$. -/
lemma injOn_line_union_distSet_of_setR_eq_empty (hdiam : G.diam = 3)
    (hR : setR G = ∅) (y : V) :
    Set.InjOn (fun z ↦ line G y z) (distSet G y 2 ∪ distSet G y 3) := by
  have hdisj := disjoint_linesAtDist_of_setR_eq_empty hR y
  intro z₁ hz₁ z₂ hz₂ heq
  dsimp only at heq
  rcases hz₁ with h1_2 | h1_3
  · rcases hz₂ with h2_2 | h2_3
    · exact injOn_line_distSet hdiam y (Or.inl rfl) h1_2 h2_2 heq
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨z₁, h1_2, rfl⟩ ⟨z₂, h2_3, heq.symm⟩
  · rcases hz₂ with h2_2 | h2_3
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨z₂, h2_2, rfl⟩ ⟨z₁, h1_3, heq⟩
    · exact injOn_line_distSet hdiam y (Or.inr rfl) h1_3 h2_3 heq

/-- Disjoint decomposition of $N(x)$, $N^2(x)$, and $N^3(x)$ for $d(x, w) = 3$, along
with exact `ncard` decompositions. -/
lemma pairSet_partitions [Finite V] (hdiam : G.diam = 3) {x w : V}
    (hd : G.dist x w = 3) :
    G.neighborSet x = pairSetA G x w ∪ pairSetB G x w ∪ pairSetC G x w ∧
    distSet G x 2 = pairSetA G w x ∪ pairSetB G w x ∪ pairSetD G x w ∧
    distSet G x 3 = {w} ∪ pairSetC G w x ∪ pairSetDPrime G x w ∧
    (G.neighborSet x).ncard =
      (pairSetA G x w).ncard + (pairSetB G x w).ncard + (pairSetC G x w).ncard ∧
    (distSet G x 2).ncard =
      (pairSetA G w x).ncard + (pairSetB G w x).ncard + (pairSetD G x w).ncard ∧
    (distSet G x 3).ncard =
      1 + (pairSetC G w x).ncard + (pairSetDPrime G x w).ncard := by
  obtain ⟨hNx_u, hNx_d⟩ := neighborSet_eq_union_dist_two_three hdiam hd
  have hNx_eq : G.neighborSet x = pairSetA G x w ∪ pairSetB G x w ∪ pairSetC G x w := by
    ext u
    simp only [Set.mem_union, pairSetA_def, pairSetB_def, pairSetC_def, Set.mem_ofPred_eq]
    constructor
    · intro hux
      have hm : u ∈ G.neighborSet x := hux
      rw [hNx_u] at hm
      rcases hm with hm2 | hm3
      · by_cases hl : line G w u ∈ linesAtDist G x 2
        · exact Or.inl (Or.inr ⟨hm2, hl⟩)
        · exact Or.inl (Or.inl ⟨hm2, hl⟩)
      · exact Or.inr hm3
    · rintro ((⟨hm2, -⟩ | ⟨hm2, -⟩) | hm3)
      · exact hm2.2
      · exact hm2.2
      · exact hm3.2
  have hd_AB : Disjoint (pairSetA G x w) (pairSetB G x w) := by
    rw [Set.disjoint_left]
    rintro u ⟨-, hnot⟩ ⟨-, hin⟩
    exact hnot hin
  have hd_ABC : Disjoint (pairSetA G x w ∪ pairSetB G x w) (pairSetC G x w) := by
    rw [Set.disjoint_left]
    rintro u (⟨hm2, -⟩ | ⟨hm2, -⟩) hm3
    · exact Set.disjoint_left.mp hNx_d hm2 hm3
    · exact Set.disjoint_left.mp hNx_d hm2 hm3
  have hN2_eq : distSet G x 2 = pairSetA G w x ∪ pairSetB G w x ∪ pairSetD G x w := by
    ext v
    simp only [Set.mem_union, pairSetA_def, pairSetB_def, pairSetD_def, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · intro hv2
      by_cases hvw : v ∈ G.neighborSet w
      · by_cases hl : line G x v ∈ linesAtDist G w 2
        · exact Or.inl (Or.inr ⟨⟨hv2, hvw⟩, hl⟩)
        · exact Or.inl (Or.inl ⟨⟨hv2, hvw⟩, hl⟩)
      · exact Or.inr ⟨hv2, hvw⟩
    · rintro ((⟨⟨hv2, -⟩, -⟩ | ⟨⟨hv2, -⟩, -⟩) | ⟨hv2, -⟩)
      · exact hv2
      · exact hv2
      · exact hv2
  have hd_AB_wx : Disjoint (pairSetA G w x) (pairSetB G w x) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, hnot⟩ ⟨-, hin⟩
    exact hnot hin
  have hd_ABD : Disjoint (pairSetA G w x ∪ pairSetB G w x) (pairSetD G x w) := by
    rw [Set.disjoint_left]
    rintro v (⟨⟨-, hvw⟩, -⟩ | ⟨⟨-, hvw⟩, -⟩) ⟨-, hnvw⟩
    · exact hnvw hvw
    · exact hnvw hvw
  have hN3_eq : distSet G x 3 = {w} ∪ pairSetC G w x ∪ pairSetDPrime G x w := by
    ext w'
    simp only [Set.mem_union, Set.mem_singleton_iff, pairSetC_def, pairSetDPrime_def,
      Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · intro hw'3
      by_cases heq : w' = w
      · exact Or.inl (Or.inl heq)
      · by_cases hadj : w' ∈ G.neighborSet w
        · exact Or.inl (Or.inr ⟨hw'3, hadj⟩)
        · exact Or.inr ⟨hw'3, fun h ↦ h.elim hadj heq⟩
    · rintro ((rfl | ⟨hw'3, -⟩) | ⟨hw'3, -⟩)
      · exact hd
      · exact hw'3
      · exact hw'3
  have hd_wC : Disjoint ({w} : Set V) (pairSetC G w x) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨-, hadj⟩
    exact G.loopless.irrefl w hadj
  have hd_wCD : Disjoint ({w} ∪ pairSetC G w x) (pairSetDPrime G x w) := by
    rw [Set.disjoint_left]
    rintro w' (rfl | ⟨-, hadj⟩) ⟨-, hnot⟩
    · exact hnot (Or.inr rfl)
    · exact hnot (Or.inl hadj)
  refine ⟨hNx_eq, hN2_eq, hN3_eq, ?_, ?_, ?_⟩
  · conv_lhs => rw [hNx_eq]
    rw [Set.ncard_union_eq hd_ABC, Set.ncard_union_eq hd_AB]
  · conv_lhs => rw [hN2_eq]
    rw [Set.ncard_union_eq hd_ABD, Set.ncard_union_eq hd_AB_wx]
  · conv_lhs => rw [hN3_eq]
    rw [Set.ncard_union_eq hd_wCD, Set.ncard_union_eq hd_wC, Set.ncard_singleton]

/-- If $G$ has diameter 3, $d(x, w) = 3$, $u \in B(x, w)$, $v \in N^2(x)$, and
$\overline{wu} = \overline{xv}$, then $v \in B(w, x) \cap N(u)$ and
$(A(x, w) \cup B(x, w)) \setminus \{u\} \subseteq N^2(v)$. -/
theorem claim_r_empty_pairSetB_props (hdiam : G.diam = 3) {x w u v : V}
    (hd : G.dist x w = 3) (hu : u ∈ pairSetB G x w) (hv : v ∈ distSet G x 2)
    (hline : line G w u = line G x v) :
    v ∈ pairSetB G w x ∩ G.neighborSet u ∧
      (pairSetA G x w ∪ pairSetB G x w) \ {u} ⊆ distSet G v 2 := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨⟨hdwu, hux⟩, -⟩ := hu
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w u
  have hlen2 : q.length = 2 := hq.trans hdwu
  obtain ⟨v', hadj_wv', hadj_v'u⟩ : ∃ v', G.Adj w v' ∧ G.Adj v' u := by
    cases q with
    | nil => simp at hlen2
    | @cons _ v' _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ _ _ hadj2 q2 =>
        cases q2 with
        | nil => exact ⟨v', hadj1, hadj2⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hv'2 : v' ∈ distSet G x 2 := by
    have hle2 := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hux) (Walk.cons hadj_v'u.symm Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have htri : G.dist x w ≤ G.dist x v' + G.dist v' w := hconn.dist_triangle
    have d1 : G.dist v' w = 1 := dist_eq_one_iff_adj.mpr hadj_wv'.symm
    rw [mem_distSet_iff]
    omega
  have hwu_ne : w ≠ u := by
    intro h
    rw [mem_distSet_iff, h, SimpleGraph.dist_self] at hdwu
    omega
  have hv'_in_wu : v' ∈ line G w u := by
    rw [mem_line_iff_dist hwu_ne]
    right
    left
    have d1 : G.dist w v' = 1 := dist_eq_one_iff_adj.mpr hadj_wv'
    have d2 : G.dist v' u = 1 := dist_eq_one_iff_adj.mpr hadj_v'u
    omega
  have hv'_inter : v' ∈ line G x v ∩ distSet G x 2 := ⟨hline ▸ hv'_in_wu, hv'2⟩
  rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv] at hv'_inter
  subst hv'_inter
  have hv_Bwx : v' ∈ pairSetB G w x := ⟨⟨hv, hadj_wv'⟩, u, hdwu, hline⟩
  refine ⟨⟨hv_Bwx, hadj_v'u.symm⟩, ?_⟩
  rintro u' ⟨hu'_ab, hu'_ne⟩
  have hu'_w2 : u' ∈ distSet G w 2 ∩ G.neighborSet x := by
    rcases hu'_ab with ha | hb
    · exact ha.1
    · exact hb.1
  have hv_ne_u' : v' ≠ u' := by
    intro h
    have d2 : G.dist x v' = 2 := hv
    have d1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'_w2.2
    rw [h] at d2
    omega
  have hpos := hconn.pos_dist_of_ne hv_ne_u'
  have hle3 := dist_le_three_of_diam_eq_three hdiam v' u'
  rw [mem_distSet_iff]
  by_contra hne2
  have hu'_not_xv : u' ∉ line G x v' := by
    rw [← hline]
    exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hdwu hu'_w2.1 (Ne.symm hu'_ne)
  apply hu'_not_xv
  have hxv_ne : x ≠ v' := by
    intro h
    have d2 : G.dist x v' = 2 := hv
    rw [h, SimpleGraph.dist_self] at d2
    omega
  rw [mem_line_iff_dist hxv_ne]
  have d1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'_w2.2
  have d2 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d1
  have d3 : G.dist x v' = 2 := hv
  have dc : G.dist u' v' = G.dist v' u' := SimpleGraph.dist_comm
  omega

/-- Matching function $f_{x, w} : V \to V$ sending each $u \in B(x, w)$ to the unique
$v \in N^2(x)$ with $\overline{wu} = \overline{xv}$. -/
@[expose]
noncomputable def pairMapF (G : SimpleGraph V) (x w u : V) : V :=
  by
    classical
    exact if hu : u ∈ pairSetB G x w then hu.2.choose else u

/-- Specification of `pairMapF`: for $u \in B(x, w)$, `pairMapF G x w u ∈ N^2(x)` and
`line G w u = line G x (pairMapF G x w u)`. -/
lemma pairMapF_spec {x w u : V} (hu : u ∈ pairSetB G x w) :
    pairMapF G x w u ∈ distSet G x 2 ∧
      line G w u = line G x (pairMapF G x w u) := by
  classical
  simp only [pairMapF, hu, ↓reduceDIte]
  obtain ⟨hv2, hv_eq⟩ := hu.2.choose_spec
  exact ⟨hv2, hv_eq.symm⟩

/-- Uniqueness of `pairMapF G x w u` in $N^2(x)$. -/
lemma eq_pairMapF_of_line_eq (hdiam : G.diam = 3) {x w u v : V}
    (hu : u ∈ pairSetB G x w) (hv : v ∈ distSet G x 2)
    (hline : line G w u = line G x v) :
    v = pairMapF G x w u :=
  injOn_line_distSet hdiam x (Or.inl rfl) hv (pairMapF_spec hu).1
    (hline.symm.trans (pairMapF_spec hu).2)

/-- `pairMapF G x w` is a bijection from $B(x, w)$ onto $B(w, x)$, and both cross-edge sets
$E(B(x, w), A(w, x) \cup B(w, x))$ and $E(B(w, x), A(x, w) \cup B(x, w))$ equal
$\{\{u, f(u)\} : u \in B(x, w)\}$. -/
theorem claim_r_empty_pairMapF_bijOn (hdiam : G.diam = 3) {x w : V}
    (hd : G.dist x w = 3) :
    Set.BijOn (pairMapF G x w) (pairSetB G x w) (pairSetB G w x) ∧
    (∀ u ∈ pairSetB G x w, ∀ v ∈ pairSetA G w x ∪ pairSetB G w x,
      G.Adj u v ↔ v = pairMapF G x w u) ∧
    (∀ v ∈ pairSetB G w x, ∀ u ∈ pairSetA G x w ∪ pairSetB G x w,
      G.Adj v u ↔ ∃ u₀ ∈ pairSetB G x w, u = u₀ ∧ v = pairMapF G x w u₀) := by
  have hd_wx : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
  have hbij_aux : ∀ {a b : V}, G.dist a b = 3 →
      Set.BijOn (pairMapF G a b) (pairSetB G a b) (pairSetB G b a) ∧
      (∀ v ∈ pairSetB G b a, ∀ u ∈ pairSetA G a b ∪ pairSetB G a b,
        G.Adj v u ↔ ∃ u₀ ∈ pairSetB G a b, u = u₀ ∧ v = pairMapF G a b u₀) := by
    intro a b hab
    have hmaps : Set.MapsTo (pairMapF G a b) (pairSetB G a b) (pairSetB G b a) :=
      fun u hu ↦ (claim_r_empty_pairSetB_props hdiam hab hu
        (pairMapF_spec hu).1 (pairMapF_spec hu).2).1.1
    have hinj : Set.InjOn (pairMapF G a b) (pairSetB G a b) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hl : line G b u₁ = line G b u₂ :=
        (pairMapF_spec hu₁).2.trans ((congr_arg (line G a) heq).trans (pairMapF_spec hu₂).2.symm)
      exact injOn_line_distSet hdiam b (Or.inl rfl) hu₁.1.1 hu₂.1.1 hl
    have hsurj : Set.SurjOn (pairMapF G a b) (pairSetB G a b) (pairSetB G b a) := by
      rintro v ⟨⟨hv2, hadj_bv⟩, u₀, hu₀2, hu₀_eq⟩
      dsimp only at hu₀_eq
      obtain ⟨u, hadj_vu, hadj_au⟩ := exists_common_neighbor_of_mem_distSet_two hdiam hv2
      have hconn := connected_of_diam_eq_three hdiam
      have hd_bu : G.dist b u = 2 := by
        have hle2 := dist_le
          (Walk.cons ((G.mem_neighborSet _ _).mp hadj_bv)
            (Walk.cons hadj_vu Walk.nil))
        simp only [Walk.length_cons, Walk.length_nil] at hle2
        have htri : G.dist a b ≤ G.dist a u + G.dist u b := hconn.dist_triangle
        have d1 : G.dist a u = 1 := dist_eq_one_iff_adj.mpr hadj_au
        have dc : G.dist u b = G.dist b u := SimpleGraph.dist_comm
        omega
      have hav_ne : a ≠ v := by
        intro h
        have d2 : G.dist a v = 2 := hv2
        rw [h, SimpleGraph.dist_self] at d2
        omega
      have hu_in_av : u ∈ line G a v := by
        rw [mem_line_iff_dist hav_ne]
        right
        left
        have d1 : G.dist a u = 1 := dist_eq_one_iff_adj.mpr hadj_au
        have d2 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj_vu.symm
        have d3 : G.dist a v = 2 := hv2
        omega
      have hu_inter : u ∈ line G b u₀ ∩ distSet G b 2 := ⟨hu₀_eq.symm ▸ hu_in_av, hd_bu⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hu₀2] at hu_inter
      subst hu_inter
      have hu_B : u ∈ pairSetB G a b := ⟨⟨hd_bu, hadj_au⟩, v, hv2, hu₀_eq.symm⟩
      exact ⟨u, hu_B, (eq_pairMapF_of_line_eq hdiam hu_B hv2 hu₀_eq).symm⟩
    have hbij : Set.BijOn (pairMapF G a b) (pairSetB G a b) (pairSetB G b a) :=
      ⟨hmaps, hinj, hsurj⟩
    refine ⟨hbij, fun v hv u hu ↦ ?_⟩
    constructor
    · intro hadj_vu
      obtain ⟨u₀, hu₀, hvu₀⟩ := hsurj hv
      refine ⟨u₀, hu₀, ?_, hvu₀.symm⟩
      by_contra hne
      have hd2 := (claim_r_empty_pairSetB_props hdiam hab hu₀
        (pairMapF_spec hu₀).1 (pairMapF_spec hu₀).2).2 ⟨hu, hne⟩
      rw [hvu₀] at hd2
      exact absurd ((dist_eq_one_iff_adj.mpr hadj_vu).symm.trans hd2) (by decide)
    · rintro ⟨u₀, hu₀, rfl, rfl⟩
      exact ((G.mem_neighborSet _ _).mp (claim_r_empty_pairSetB_props hdiam hab hu₀
        (pairMapF_spec hu₀).1 (pairMapF_spec hu₀).2).1.2).symm
  obtain ⟨hbij_xw, hedge_xw⟩ := hbij_aux hd
  obtain ⟨_, hedge_wx⟩ := hbij_aux hd_wx
  refine ⟨hbij_xw, fun u hu v hv ↦ ?_, hedge_xw⟩
  constructor
  · intro hadj_uv
    rcases hv with hvA | hvB
    · exfalso
      obtain ⟨v₀, hv₀, hv_eq, _⟩ := (hedge_wx u hu v (Or.inl hvA)).mp hadj_uv
      exact hvA.2 (hv_eq ▸ hv₀).2
    · obtain ⟨u₀, _, rfl, rfl⟩ := (hedge_xw v hvB u (Or.inr hu)).mp hadj_uv.symm
      rfl
  · rintro rfl
    exact (G.mem_neighborSet _ _).mp (claim_r_empty_pairSetB_props hdiam hd hu
      (pairMapF_spec hu).1 (pairMapF_spec hu).2).1.2

/-- For $u \in A(x, w)$ and $v \in B(w, x)$, $d(u, v) = 2$. -/
lemma dist_eq_two_of_mem_pairSetA_of_mem_pairSetB (hdiam : G.diam = 3) {x w u v : V}
    (hd : G.dist x w = 3) (hu : u ∈ pairSetA G x w) (hv : v ∈ pairSetB G w x) :
    G.dist u v = 2 := by
  obtain ⟨hbij, -, -⟩ := claim_r_empty_pairMapF_bijOn hdiam hd
  obtain ⟨u₀, hu₀, rfl⟩ := hbij.surjOn hv
  have hne : u ≠ u₀ := fun h ↦ hu.2 (h ▸ hu₀.2)
  have hd2 := (claim_r_empty_pairSetB_props hdiam hd hu₀
    (pairMapF_spec hu₀).1 (pairMapF_spec hu₀).2).2 ⟨Or.inl hu, hne⟩
  exact SimpleGraph.dist_comm.trans hd2

/-- If $G$ has diameter 3 and $d(x, w) = 3$, then
$E(B(x, w), C(x, w)) = E(B(w, x), C(w, x)) = E(B(w, x), C(x, w)) = E(B(w, x), D'(x, w))
= \emptyset$. -/
theorem claim_r_empty_no_edges_B_C_DPrime (hdiam : G.diam = 3) {x w : V}
    (hd : G.dist x w = 3) :
    (∀ u ∈ pairSetB G x w, ∀ u' ∈ pairSetC G x w, ¬ G.Adj u u') ∧
    (∀ v ∈ pairSetB G w x, ∀ w' ∈ pairSetC G w x, ¬ G.Adj v w') ∧
    (∀ v ∈ pairSetB G w x, ∀ u' ∈ pairSetC G x w, ¬ G.Adj v u') ∧
    (∀ v ∈ pairSetB G w x, ∀ w' ∈ pairSetDPrime G x w, ¬ G.Adj v w') := by
  have hconn := connected_of_diam_eq_three hdiam
  have h_BC_cross : ∀ {a b : V}, G.dist a b = 3 →
      ∀ v ∈ pairSetB G b a, ∀ u' ∈ pairSetC G a b, ¬ G.Adj v u' := by
    intro a b _ v hv u' hu' hadj
    have hle2 := dist_le (Walk.cons ((G.mem_neighborSet _ _).mp hv.1.2) (Walk.cons hadj Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have d3 : G.dist b u' = 3 := hu'.1
    omega
  have h_BC_same : ∀ {a b : V}, G.dist a b = 3 →
      ∀ u ∈ pairSetB G a b, ∀ u' ∈ pairSetC G a b, ¬ G.Adj u u' := by
    intro a b hab u hu u' hu' hadj_uu'
    let v := pairMapF G a b u
    obtain ⟨hv2, hline⟩ := pairMapF_spec hu
    obtain ⟨⟨hv_B, hadj_vu⟩, -⟩ := claim_r_empty_pairSetB_props hdiam hab hu hv2 hline
    have hnot_vu' : ¬ G.Adj v u' := h_BC_cross hab v hv_B u' hu'
    have hv_ne_u' : v ≠ u' := by
      intro h
      have d2 : G.dist a v = 2 := hv2
      have d1 : G.dist a u' = 1 := dist_eq_one_iff_adj.mpr hu'.2
      rw [h] at d2
      omega
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hv_ne_u' hnot_vu'
    have hle2 := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hadj_vu).symm (Walk.cons hadj_uu' Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have hd_vu' : G.dist v u' = 2 := by
      dsimp only [v] at hge2 ⊢
      omega
    have hbu_ne : b ≠ u := by
      intro h
      have d2 : G.dist b u = 2 := hu.1.1
      rw [h, SimpleGraph.dist_self] at d2
      omega
    have hu'_in_bu : u' ∈ line G b u := by
      rw [mem_line_iff_dist hbu_ne]
      right
      right
      have d2 : G.dist b u = 2 := hu.1.1
      have d1 : G.dist u u' = 1 := dist_eq_one_iff_adj.mpr hadj_uu'
      have d3 : G.dist b u' = 3 := hu'.1
      omega
    have hu'_not_av : u' ∉ line G a v := by
      rw [mem_line_iff_dist (fun h ↦ by
        have d2 : G.dist a v = 2 := hv2
        rw [← h, SimpleGraph.dist_self] at d2
        omega)]
      have d1 : G.dist a u' = 1 := dist_eq_one_iff_adj.mpr hu'.2
      have d2 : G.dist u' a = 1 := SimpleGraph.dist_comm.trans d1
      have d3 : G.dist a v = 2 := hv2
      have d4 : G.dist u' v = 2 := SimpleGraph.dist_comm.trans hd_vu'
      omega
    exact hu'_not_av (hline ▸ hu'_in_bu)
  refine ⟨h_BC_same hd, h_BC_same (SimpleGraph.dist_comm.trans hd), h_BC_cross hd, ?_⟩
  intro v hv w' hw' hadj_vw'
  obtain ⟨hbij, -, -⟩ := claim_r_empty_pairMapF_bijOn hdiam hd
  obtain ⟨u, hu, rfl⟩ := hbij.surjOn hv
  obtain ⟨hv2, hline⟩ := pairMapF_spec hu
  have hadj_uv : G.Adj u (pairMapF G x w u) :=
    (G.mem_neighborSet _ _).mp (claim_r_empty_pairSetB_props hdiam hd hu hv2 hline).1.2
  have hd_uw' : G.dist u w' = 2 := by
    have hle2 := dist_le (Walk.cons hadj_uv (Walk.cons hadj_vw' Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have htri : G.dist x w' ≤ G.dist x u + G.dist u w' := hconn.dist_triangle
    have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hu.1.2
    have d3 : G.dist x w' = 3 := hw'.1
    omega
  have hge_ww' : 2 ≤ G.dist w' w := by
    have hnot_adj : ¬ G.Adj w' w := fun h ↦ hw'.2 (Or.inl h.symm)
    have hne_w : w' ≠ w := fun h ↦ hw'.2 (Or.inr h)
    exact hconn.one_lt_dist_of_ne_of_not_adj hne_w hnot_adj
  have hw'_not_wu : w' ∉ line G w u :=
    not_mem_line_of_dist_two_of_ge_two hdiam hu.1.1 hge_ww'
      (SimpleGraph.dist_comm.trans hd_uw' ▸ le_rfl)
  have hw'_in_xv : w' ∈ line G x (pairMapF G x w u) := by
    rw [mem_line_iff_dist (fun h ↦ by
      have d2 : G.dist x (pairMapF G x w u) = 2 := hv2
      rw [← h, SimpleGraph.dist_self] at d2
      omega)]
    right
    right
    have d2 : G.dist x (pairMapF G x w u) = 2 := hv2
    have d1 : G.dist (pairMapF G x w u) w' = 1 := dist_eq_one_iff_adj.mpr hadj_vw'
    have d3 : G.dist x w' = 3 := hw'.1
    omega
  exact hw'_not_wu (hline.symm ▸ hw'_in_xv)

/-- Line family $L_A(x, w) = \{\overline{wu} : u \in A(x, w)\}$. -/
@[expose]
def linesPairA (G : SimpleGraph V) (x w : V) : Set (Set V) :=
  (fun u ↦ line G w u) '' pairSetA G x w

/-- Line family $L_C(x, w) = \{\overline{wu} : u \in C(x, w)\}$. -/
@[expose]
def linesPairC (G : SimpleGraph V) (x w : V) : Set (Set V) :=
  (fun u ↦ line G w u) '' pairSetC G x w

/-- Line family $L_D(x, w) = \{\overline{wv} : v \in D(x, w)\}$. -/
@[expose]
def linesPairD (G : SimpleGraph V) (x w : V) : Set (Set V) :=
  (fun v ↦ line G w v) '' pairSetD G x w

/-- Line family $L_{D'}(x, w) = \{\overline{ww'} : w' \in D'(x, w)\}$. -/
@[expose]
def linesPairDPrime (G : SimpleGraph V) (x w : V) : Set (Set V) :=
  (fun w' ↦ line G w w') '' pairSetDPrime G x w

lemma linesPairA_def (G : SimpleGraph V) (x w : V) :
    linesPairA G x w = (fun u ↦ line G w u) '' pairSetA G x w :=
  rfl

lemma linesPairC_def (G : SimpleGraph V) (x w : V) :
    linesPairC G x w = (fun u ↦ line G w u) '' pairSetC G x w :=
  rfl

lemma linesPairD_def (G : SimpleGraph V) (x w : V) :
    linesPairD G x w = (fun v ↦ line G w v) '' pairSetD G x w :=
  rfl

lemma linesPairDPrime_def (G : SimpleGraph V) (x w : V) :
    linesPairDPrime G x w = (fun w' ↦ line G w w') '' pairSetDPrime G x w :=
  rfl

/-- Line family $L_B(x, w, u^*) = \{\overline{f(u^*) u} : u \in (A(x, w) \cup B(x, w))
\setminus \{u^*\}\}$. -/
@[expose]
noncomputable def linesPairB (G : SimpleGraph V) (x w uStar : V) : Set (Set V) :=
  (fun u ↦ line G (pairMapF G x w uStar) u) '' ((pairSetA G x w ∪ pairSetB G x w) \ {uStar})

/-- Structural properties of $L_A, L_C, L_D, L_{D'}$. -/
lemma linesPair_ACDDPrime_props (hdiam : G.diam = 3)
    (hR : setR G = ∅) {x w : V} (hd : G.dist x w = 3) :
    (∀ l ∈ linesPairA G x w, l ∈ graphLines G ∧ x ∈ l) ∧
    (∀ l ∈ linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w,
      l ∈ graphLines G ∧ w ∈ l ∧ x ∉ l) ∧
    (linesPairA G x w).ncard = (pairSetA G x w).ncard ∧
    (linesPairC G x w).ncard = (pairSetC G x w).ncard ∧
    (linesPairD G x w).ncard = (pairSetD G x w).ncard ∧
    (linesPairDPrime G x w).ncard = (pairSetDPrime G x w).ncard := by
  have hconn := connected_of_diam_eq_three hdiam
  have hinj_w := injOn_line_union_distSet_of_setR_eq_empty hdiam hR w
  have hZ_sub :
      pairSetC G x w ∪ pairSetD G x w ∪ pairSetDPrime G x w ⊆
        distSet G w 2 ∪ distSet G w 3 := by
    intro z hz
    have hzw_ne : w ≠ z := by
      rintro rfl
      rcases hz with (hc | hd0) | hdp
      · have d3 : G.dist w w = 3 := hc.1
        rw [SimpleGraph.dist_self] at d3
        omega
      · have d2 : G.dist x w = 2 := hd0.1
        omega
      · exact hdp.2 (Or.inr rfl)
    have hnot_wz : ¬ G.Adj w z := by
      intro hadj
      rcases hz with (hc | hd0) | hdp
      · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hc.1) (by decide)
      · exact hd0.2 hadj
      · exact hdp.2 (Or.inl hadj)
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hzw_ne hnot_wz
    have hle3 := dist_le_three_of_diam_eq_three hdiam w z
    rcases (by omega : G.dist w z = 2 ∨ G.dist w z = 3) with h2 | h3
    · exact Or.inl h2
    · exact Or.inr h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l ⟨u, ⟨⟨hdwu, hux⟩, -⟩, rfl⟩
    have hwu_ne : w ≠ u := by
      intro h
      rw [mem_distSet_iff, h, SimpleGraph.dist_self] at hdwu
      omega
    have hx_in : x ∈ line G w u := by
      rw [mem_line_iff_dist hwu_ne]
      right
      right
      have d1 : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hux.symm
      have d2 : G.dist w u = 2 := hdwu
      have d3 : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
      omega
    exact ⟨line_mem_graphLines hwu_ne, hx_in⟩
  · intro l hl
    have hex_z : ∃ z ∈ pairSetC G x w ∪ pairSetD G x w ∪ pairSetDPrime G x w,
        line G w z = l := by
      rcases hl with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · exact ⟨z, Or.inl (Or.inl hz), rfl⟩
      · exact ⟨z, Or.inl (Or.inr hz), rfl⟩
      · exact ⟨z, Or.inr hz, rfl⟩
    rcases hex_z with ⟨z, hz, rfl⟩
    have hzw_23 := hZ_sub hz
    have hwu_ne : w ≠ z := by
      rintro rfl
      rcases hzw_23 with h2 | h3
      · rw [mem_distSet_iff, SimpleGraph.dist_self] at h2
        omega
      · rw [mem_distSet_iff, SimpleGraph.dist_self] at h3
        omega
    have hx_not : x ∉ line G w z := by
      rcases hz with (hc | hd0) | hdp
      · rw [mem_line_iff_dist hwu_ne]
        have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hc.2
        have d2 : G.dist z x = 1 := SimpleGraph.dist_comm.trans d1
        have d3 : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
        have d4 : G.dist w z = 3 := hc.1
        omega
      · rcases hzw_23 with h2 | h3
        · have d2 : G.dist x z = 2 := hd0.1
          exact not_mem_line_of_dist_two_of_ge_two hdiam h2 (by omega) (by omega)
        · rw [mem_line_iff_dist hwu_ne]
          have d1 : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
          have d2 : G.dist x z = 2 := hd0.1
          have d3 : G.dist z x = 2 := SimpleGraph.dist_comm.trans d2
          have d4 : G.dist w z = 3 := h3
          have d5 : G.dist z w = 3 := SimpleGraph.dist_comm.trans d4
          omega
      · rcases hzw_23 with h2 | h3
        · have d3 : G.dist x z = 3 := hdp.1
          exact not_mem_line_of_dist_two_of_ge_two hdiam h2 (by omega) (by omega)
        · exact not_mem_line_of_dist_eq hdiam hwu_ne
            (fun h ↦ by
              rw [h, SimpleGraph.dist_self] at hd
              omega)
            (fun h ↦ by
              have d3 : G.dist x z = 3 := hdp.1
              rw [h, SimpleGraph.dist_self] at d3
              omega)
            hd hdp.1 (Or.inr rfl)
    exact ⟨line_mem_graphLines hwu_ne, left_mem_line w z, hx_not⟩
  · exact ncard_image_line_of_subset_distSet hdiam (Or.inl rfl) (fun _ hu ↦ hu.1.1)
  · exact (hinj_w.mono (fun z hz ↦ hZ_sub (Or.inl (Or.inl hz)))).ncard_image
  · exact (hinj_w.mono (fun z hz ↦ hZ_sub (Or.inl (Or.inr hz)))).ncard_image
  · exact (hinj_w.mono (fun z hz ↦ hZ_sub (Or.inr hz))).ncard_image

/-- When $G$ has diameter 3, $R = \emptyset$, and $d(x, w) = 3$, the six line families
$\mathcal{L}^x_2, \mathcal{L}^x_3, L_A, L_C, L_D, L_{D'}$ are pairwise disjoint, and
their union has size $|V| - 1 - |B(x, w)| + |D| + |D'|$. -/
theorem claim_r_empty_six_disjoint [Finite V] (hdiam : G.diam = 3)
    (hR : setR G = ∅) {x w : V} (hd : G.dist x w = 3) :
    let fam6 : List (Set (Set V)) :=
      [linesAtDist G x 2, linesAtDist G x 3, linesPairA G x w,
       linesPairC G x w, linesPairD G x w, linesPairDPrime G x w]
    let S₆ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
      linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w
    fam6.Pairwise Disjoint ∧
    S₆ ⊆ graphLines G ∧
    S₆.ncard = (distSet G x 2).ncard + (distSet G x 3).ncard +
      (pairSetA G x w).ncard + (pairSetC G x w).ncard +
      (pairSetD G x w).ncard + (pairSetDPrime G x w).ncard := by
  intro fam6 S₆
  obtain ⟨hlA_mem, hlCDD_mem, hcA, hcC, hcD, hcDP⟩ :=
    linesPair_ACDDPrime_props hdiam hR hd
  have hinj_w := injOn_line_union_distSet_of_setR_eq_empty hdiam hR w
  have hd_2_3 : Disjoint (linesAtDist G x 2) (linesAtDist G x 3) :=
    disjoint_linesAtDist_of_setR_eq_empty hR x
  have hd_2_A : Disjoint (linesAtDist G x 2) (linesPairA G x w) := by
    rw [Set.disjoint_right]
    rintro l ⟨u, ⟨-, hnot⟩, rfl⟩ hl2
    exact hnot hl2
  have hd_3_A : Disjoint (linesAtDist G x 3) (linesPairA G x w) := by
    rw [Set.disjoint_left]
    rintro l ⟨w', hw'3, rfl⟩ ⟨u, ⟨⟨hdwu, -⟩, -⟩, hu_eq⟩
    dsimp only at hu_eq
    have hw_inter : w ∈ line G x w' ∩ distSet G x 3 := ⟨hu_eq ▸ left_mem_line w u, hd⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hw'3] at hw_inter
    subst hw_inter
    have hdisj_w := disjoint_linesAtDist_of_setR_eq_empty hR w
    exact Set.disjoint_left.mp hdisj_w ⟨u, hdwu, hu_eq⟩
      ⟨x, SimpleGraph.dist_comm.trans hd, line_comm w x⟩
  have hx_mem_first3 :
      ∀ l ∈ linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w, x ∈ l := by
    rintro l ((⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) | hlA)
    · exact left_mem_line x z
    · exact left_mem_line x z
    · exact (hlA_mem l hlA).2
  have hd_first3_last3 :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w)
        (linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w) := by
    rw [Set.disjoint_left]
    intro l h1 h2
    exact (hlCDD_mem l h2).2.2 (hx_mem_first3 l h1)
  have hZ_sub :
      pairSetC G x w ∪ pairSetD G x w ∪ pairSetDPrime G x w ⊆
        distSet G w 2 ∪ distSet G w 3 := by
    have hconn := connected_of_diam_eq_three hdiam
    intro z hz
    have hzw_ne : w ≠ z := by
      rintro rfl
      rcases hz with (hc | hd0) | hdp
      · have d3 : G.dist w w = 3 := hc.1
        rw [SimpleGraph.dist_self] at d3
        omega
      · have d2 : G.dist x w = 2 := hd0.1
        omega
      · exact hdp.2 (Or.inr rfl)
    have hnot_wz : ¬ G.Adj w z := by
      intro hadj
      rcases hz with (hc | hd0) | hdp
      · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hc.1) (by decide)
      · exact hd0.2 hadj
      · exact hdp.2 (Or.inl hadj)
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hzw_ne hnot_wz
    have hle3 := dist_le_three_of_diam_eq_three hdiam w z
    rcases (by omega : G.dist w z = 2 ∨ G.dist w z = 3) with h2 | h3
    · exact Or.inl h2
    · exact Or.inr h3
  have hd_C_D : Disjoint (linesPairC G x w) (linesPairD G x w) := by
    rw [Set.disjoint_left]
    rintro l ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have huv := hinj_w (hZ_sub (Or.inl (Or.inl hu))) (hZ_sub (Or.inl (Or.inr hv))) heq.symm
    have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hu.2
    have d2 : G.dist x v = 2 := hv.1
    rw [huv] at d1
    omega
  have hd_C_DP : Disjoint (linesPairC G x w) (linesPairDPrime G x w) := by
    rw [Set.disjoint_left]
    rintro l ⟨u, hu, rfl⟩ ⟨w', hw', heq⟩
    have huw := hinj_w (hZ_sub (Or.inl (Or.inl hu))) (hZ_sub (Or.inr hw')) heq.symm
    have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hu.2
    have d3 : G.dist x w' = 3 := hw'.1
    rw [huw] at d1
    omega
  have hd_D_DP : Disjoint (linesPairD G x w) (linesPairDPrime G x w) := by
    rw [Set.disjoint_left]
    rintro l ⟨v, hv, rfl⟩ ⟨w', hw', heq⟩
    have hvw := hinj_w (hZ_sub (Or.inl (Or.inr hv))) (hZ_sub (Or.inr hw')) heq.symm
    have d2 : G.dist x v = 2 := hv.1
    have d3 : G.dist x w' = 3 := hw'.1
    rw [hvw] at d2
    omega
  have hpw : fam6.Pairwise Disjoint := by
    dsimp [fam6]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
        List.pairwise_singleton _ _⟩⟩⟩⟩⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hd_2_3
      · exact hd_2_A
      · exact hd_first3_last3.mono (Set.subset_union_of_subset_left Set.subset_union_left _)
          (Set.subset_union_of_subset_left Set.subset_union_left _)
      · exact hd_first3_last3.mono (Set.subset_union_of_subset_left Set.subset_union_left _)
          (Set.subset_union_of_subset_left Set.subset_union_right _)
      · exact hd_first3_last3.mono (Set.subset_union_of_subset_left Set.subset_union_left _)
          Set.subset_union_right
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hd_3_A
      · exact hd_first3_last3.mono (Set.subset_union_of_subset_left Set.subset_union_right _)
          (Set.subset_union_of_subset_left Set.subset_union_left _)
      · exact hd_first3_last3.mono (Set.subset_union_of_subset_left Set.subset_union_right _)
          (Set.subset_union_of_subset_left Set.subset_union_right _)
      · exact hd_first3_last3.mono (Set.subset_union_of_subset_left Set.subset_union_right _)
          Set.subset_union_right
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hd_first3_last3.mono Set.subset_union_right
          (Set.subset_union_of_subset_left Set.subset_union_left _)
      · exact hd_first3_last3.mono Set.subset_union_right
          (Set.subset_union_of_subset_left Set.subset_union_right _)
      · exact hd_first3_last3.mono Set.subset_union_right Set.subset_union_right
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hd_C_D
      · exact hd_C_DP
    · intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact hd_D_DP
  have hS6_sub : S₆ ⊆ graphLines G := by
    intro l hl
    rcases hl with ((((hl2 | hl3) | hlA) | hlC) | hlD) | hlDP
    · exact linesAtDist_subset_graphLines x (by omega) hl2
    · exact linesAtDist_subset_graphLines x (by omega) hl3
    · exact (hlA_mem l hlA).1
    · exact (hlCDD_mem l (Or.inl (Or.inl hlC))).1
    · exact (hlCDD_mem l (Or.inl (Or.inr hlD))).1
    · exact (hlCDD_mem l (Or.inr hlDP)).1
  have hd_u1 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3) (linesPairA G x w) :=
    Disjoint.union_left hd_2_A hd_3_A
  have hd_u2 :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w)
        (linesPairC G x w) :=
    hd_first3_last3.mono_right (Set.subset_union_of_subset_left Set.subset_union_left _)
  have hd_u3 :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪ linesPairC G x w)
        (linesPairD G x w) :=
    Disjoint.union_left
      (hd_first3_last3.mono_right (Set.subset_union_of_subset_left Set.subset_union_right _))
      hd_C_D
  have hd_u4 :
      Disjoint
        (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
          linesPairC G x w ∪ linesPairD G x w)
        (linesPairDPrime G x w) :=
    Disjoint.union_left
      (Disjoint.union_left (hd_first3_last3.mono_right Set.subset_union_right) hd_C_DP)
      hd_D_DP
  refine ⟨hpw, hS6_sub, ?_⟩
  dsimp [S₆]
  rw [Set.ncard_union_eq hd_u4, Set.ncard_union_eq hd_u3, Set.ncard_union_eq hd_u2,
    Set.ncard_union_eq hd_u1, Set.ncard_union_eq hd_2_3,
    ncard_linesAtDist_eq hdiam x (Or.inl rfl), ncard_linesAtDist_eq hdiam x (Or.inr rfl),
    hcA, hcC, hcD, hcDP]

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, then
$B(x, w) \neq \emptyset$. -/
theorem claim_r_empty_pairSetB_nonempty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    (pairSetB G x w).Nonempty := by
  classical
  by_contra hB_emp
  rw [Set.not_nonempty_iff_eq_empty] at hB_emp
  have hB_zero : (pairSetB G x w).ncard = 0 := by rw [hB_emp, Set.ncard_empty]
  obtain ⟨hNx_eq, -, -, hNx_card, -, -⟩ := pairSet_partitions hdiam hd
  obtain ⟨-, hS6_sub, hS6_card⟩ := claim_r_empty_six_disjoint hdiam hR hd
  let S₆ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
    linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w
  have hS6_le : S₆.ncard ≤ lineCount G := Set.ncard_le_ncard hS6_sub
  dsimp only [S₆] at hS6_le
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hD_zero : (pairSetD G x w).ncard = 0 := by omega
  have hDP_zero : (pairSetDPrime G x w).ncard = 0 := by omega
  have hD_emp : pairSetD G x w = ∅ := by rwa [Set.ncard_eq_zero] at hD_zero
  have hDP_emp : pairSetDPrime G x w = ∅ := by rwa [Set.ncard_eq_zero] at hDP_zero
  have hlD_emp : linesPairD G x w = ∅ := by simp [linesPairD, hD_emp]
  have hlDP_emp : linesPairDPrime G x w = ∅ := by simp [linesPairDPrime, hDP_emp]
  have hS4_all :
      linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪ linesPairC G x w =
        graphLines G := by
    have hS6_all : S₆ = graphLines G := by
      refine Set.eq_of_subset_of_ncard_le hS6_sub ?_
      dsimp only [S₆]
      change lineCount G ≤ _
      omega
    simpa [S₆, hlD_emp, hlDP_emp] using hS6_all
  have hN2_sub_Nw : distSet G x 2 ⊆ G.neighborSet w := by
    intro v hv2
    by_contra hnot
    have hm : v ∈ pairSetD G x w := ⟨hv2, hnot⟩
    rw [hD_emp] at hm
    exact hm
  have hconn := connected_of_diam_eq_three hdiam
  have hN2_pos : 1 ≤ (distSet G x 2).ncard := by
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist x w
    have hlen3 : q.length = 3 := hq.trans hd
    cases q with
    | nil => simp at hlen3
    | @cons _ u _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen3
      | @cons _ v _ hadj2 q2 =>
        cases q2 with
        | nil => simp at hlen3
        | @cons _ _ _ hadj3 q3 =>
          cases q3 with
          | nil =>
            have hv2 : v ∈ distSet G x 2 := by
              have hle2 := dist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil))
              simp only [Walk.length_cons, Walk.length_nil] at hle2
              have htri : G.dist x w ≤ G.dist x v + G.dist v w := hconn.dist_triangle
              have d1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj3
              rw [mem_distSet_iff]
              omega
            exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv2⟩
          | cons _ _ =>
            simp only [Walk.length_cons] at hlen3
            omega
  have hN2_eq1 : (distSet G x 2).ncard = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ (distSet G x 2).ncard := by omega
    obtain ⟨v₁, hv₁2⟩ : (distSet G x 2).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hd_s := Set.ncard_sdiff_singleton_add_one hv₁2
    obtain ⟨v₂, hv₂2, hv_ne⟩ : (distSet G x 2 \ {v₁}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hv12_ne : v₁ ≠ v₂ := fun h ↦ hv_ne (Set.mem_singleton_iff.mpr h.symm)
    have hadj_wv1 : G.Adj w v₁ := hN2_sub_Nw hv₁2
    have hadj_wv2 : G.Adj w v₂ := hN2_sub_Nw hv₂2
    let l := line G v₁ v₂
    have hx_not_l : x ∉ l :=
      not_mem_line_of_dist_eq hdiam hv12_ne
        (fun h ↦ by
          have d2 : G.dist x v₁ = 2 := hv₁2
          rw [h, SimpleGraph.dist_self] at d2
          omega)
        (fun h ↦ by
          have d2 : G.dist x v₂ = 2 := hv₂2
          rw [h, SimpleGraph.dist_self] at d2
          omega)
        hv₁2 hv₂2 (Or.inl rfl)
    have hl_in_all : l ∈ graphLines G := line_mem_graphLines hv12_ne
    rw [← hS4_all] at hl_in_all
    obtain ⟨hlA_mem, -, -, -, -, -⟩ := linesPair_ACDDPrime_props hdiam hR hd
    have hl_in_C : l ∈ linesPairC G x w := by
      rcases hl_in_all with (((hl2 | hl3) | hlA) | hlC)
      · rcases hl2 with ⟨z, -, hz_eq⟩
        dsimp only at hz_eq
        exact False.elim (hx_not_l (hz_eq ▸ left_mem_line x z))
      · rcases hl3 with ⟨z, -, hz_eq⟩
        dsimp only at hz_eq
        exact False.elim (hx_not_l (hz_eq ▸ left_mem_line x z))
      · exact False.elim (hx_not_l (hlA_mem l hlA).2)
      · exact hlC
    rcases hl_in_C with ⟨u₀, hu₀C, hu₀_eq⟩
    dsimp only at hu₀_eq
    by_cases hadj_vv : G.Adj v₁ v₂
    · have hw_not_l : w ∉ l := by
        rw [mem_line_iff_dist hv12_ne]
        have d1 : G.dist w v₁ = 1 := dist_eq_one_iff_adj.mpr hadj_wv1
        have d2 : G.dist v₁ w = 1 := SimpleGraph.dist_comm.trans d1
        have d3 : G.dist w v₂ = 1 := dist_eq_one_iff_adj.mpr hadj_wv2
        have d4 : G.dist v₂ w = 1 := SimpleGraph.dist_comm.trans d3
        have d5 : G.dist v₁ v₂ = 1 := dist_eq_one_iff_adj.mpr hadj_vv
        omega
      exact hw_not_l (hu₀_eq ▸ left_mem_line w u₀)
    · have hge := hconn.one_lt_dist_of_ne_of_not_adj hv12_ne hadj_vv
      have hle := dist_le (Walk.cons hadj_wv1.symm (Walk.cons hadj_wv2 Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at hle
      have hd_vv : G.dist v₁ v₂ = 2 := by omega
      have hge_u1 : 2 ≤ G.dist u₀ v₁ := by
        have htri : G.dist w u₀ ≤ G.dist w v₁ + G.dist v₁ u₀ := hconn.dist_triangle
        have d1 : G.dist w v₁ = 1 := dist_eq_one_iff_adj.mpr hadj_wv1
        have d3 : G.dist w u₀ = 3 := hu₀C.1
        have dc : G.dist u₀ v₁ = G.dist v₁ u₀ := SimpleGraph.dist_comm
        omega
      have hge_u2 : 2 ≤ G.dist u₀ v₂ := by
        have htri : G.dist w u₀ ≤ G.dist w v₂ + G.dist v₂ u₀ := hconn.dist_triangle
        have d1 : G.dist w v₂ = 1 := dist_eq_one_iff_adj.mpr hadj_wv2
        have d3 : G.dist w u₀ = 3 := hu₀C.1
        have dc : G.dist u₀ v₂ = G.dist v₂ u₀ := SimpleGraph.dist_comm
        omega
      have hu₀_in_vv : u₀ ∈ line G v₁ v₂ := by
        have h_eq_line : line G w u₀ = line G v₁ v₂ := hu₀_eq
        rw [← h_eq_line]
        exact right_mem_line w u₀
      exact not_mem_line_of_dist_two_of_ge_two hdiam hd_vv hge_u1 hge_u2 hu₀_in_vv
  obtain ⟨v, hN2_eq⟩ := Set.ncard_eq_one.mp hN2_eq1
  have hv2 : v ∈ distSet G x 2 := by simp [hN2_eq]
  have hadj_wv : G.Adj w v := hN2_sub_Nw hv2
  have hA_sub_Nv : pairSetA G x w ⊆ G.neighborSet v := by
    rintro u ⟨⟨hdwu, hux⟩, -⟩
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w u
    have hlen2 : q.length = 2 := hq.trans hdwu
    cases q with
    | nil => simp at hlen2
    | @cons _ z _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ _ _ hadj2 q2 =>
        cases q2 with
        | nil =>
          have hz2 : z ∈ distSet G x 2 := by
            have hle2 := dist_le
              (Walk.cons ((G.mem_neighborSet _ _).mp hux) (Walk.cons hadj2.symm Walk.nil))
            simp only [Walk.length_cons, Walk.length_nil] at hle2
            have htri : G.dist x w ≤ G.dist x z + G.dist z w := hconn.dist_triangle
            have d1 : G.dist z w = 1 := dist_eq_one_iff_adj.mpr hadj1.symm
            rw [mem_distSet_iff]
            omega
          rw [hN2_eq, Set.mem_singleton_iff] at hz2
          exact hz2 ▸ hadj2
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hC_sub_Nv2 : pairSetC G x w ⊆ distSet G v 2 := by
    rintro u ⟨hdwu, hux⟩
    have hnot_vu : ¬ G.Adj v u := by
      intro hadj
      have hle2 := dist_le (Walk.cons hadj_wv (Walk.cons hadj Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at hle2
      have d3 : G.dist w u = 3 := hdwu
      omega
    have hv_ne_u : v ≠ u := by
      intro h
      have d2 : G.dist x v = 2 := hv2
      have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      rw [h] at d2
      omega
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hv_ne_u hnot_vu
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w u
    have hlen3 : q.length = 3 := hq.trans hdwu
    have hle2 : G.dist v u ≤ 2 := by
      cases q with
      | nil => simp at hlen3
      | @cons _ a _ hadj1 q1 =>
        cases q1 with
        | nil => simp at hlen3
        | @cons _ b _ hadj2 q2 =>
          cases q2 with
          | nil => simp at hlen3
          | @cons _ _ _ hadj3 q3 =>
            cases q3 with
            | nil =>
              have hxb_le2 := dist_le
                (Walk.cons ((G.mem_neighborSet _ _).mp hux) (Walk.cons hadj3.symm Walk.nil))
              simp only [Walk.length_cons, Walk.length_nil] at hxb_le2
              have htri_b : G.dist x w ≤ G.dist x b + G.dist b w := hconn.dist_triangle
              have hbw_le2 := dist_le (Walk.cons hadj2.symm (Walk.cons hadj1.symm Walk.nil))
              simp only [Walk.length_cons, Walk.length_nil] at hbw_le2
              rcases (by omega : G.dist x b = 1 ∨ G.dist x b = 2) with hxb1 | hxb2
              · have ha2 : a ∈ distSet G x 2 := by
                  have hxa_le2 : G.dist x a ≤ G.dist x b + G.dist b a := hconn.dist_triangle
                  have dba : G.dist b a = 1 := dist_eq_one_iff_adj.mpr hadj2.symm
                  have htri_a : G.dist x w ≤ G.dist x a + G.dist a w := hconn.dist_triangle
                  have daw : G.dist a w = 1 := dist_eq_one_iff_adj.mpr hadj1.symm
                  rw [mem_distSet_iff]
                  omega
                rw [hN2_eq, Set.mem_singleton_iff] at ha2
                subst ha2
                have hle := dist_le (Walk.cons hadj2 (Walk.cons hadj3 Walk.nil))
                simp only [Walk.length_cons, Walk.length_nil] at hle
                exact hle
              · have hb2 : b ∈ distSet G x 2 := hxb2
                rw [hN2_eq, Set.mem_singleton_iff] at hb2
                subst hb2
                exact False.elim (hnot_vu hadj3)
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen3
              omega
    rw [mem_distSet_iff]
    omega
  have hex_w' : (distSet G x 3 \ {w}).Nonempty := by
    by_contra hN3_sub
    have hN3_eq : distSet G x 3 = {w} := by
      refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.singleton_subset_iff.mpr hd)
      by_contra hzw
      exact hN3_sub ⟨z, hz, hzw⟩
    have hxv_eq_xw : line G x v = line G x w := by
      have hxv_ne : x ≠ v := by
        intro h
        have d2 : G.dist x v = 2 := hv2
        rw [h, SimpleGraph.dist_self] at d2
        omega
      have hxw_ne : x ≠ w := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd
        omega
      ext z
      have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hNx_eq, hB_emp,
        Set.union_empty, hN2_eq, hN3_eq, true_iff] at huniv_z
      rcases huniv_z with ((hz | (hzA | hzC)) | hzv) | hzw
      · rw [hz]
        exact ⟨fun _ ↦ left_mem_line x w, fun _ ↦ left_mem_line x v⟩
      · have hin_xv : z ∈ line G x v := by
          rw [mem_line_iff_dist hxv_ne]
          right
          left
          have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hzA.1.2
          have d2 : G.dist z v = 1 := dist_eq_one_iff_adj.mpr (hA_sub_Nv hzA).symm
          have d3 : G.dist x v = 2 := hv2
          omega
        have hin_xw : z ∈ line G x w := by
          rw [mem_line_iff_dist hxw_ne]
          right
          left
          have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hzA.1.2
          have d2 : G.dist z w = 2 := SimpleGraph.dist_comm.trans hzA.1.1
          omega
        exact ⟨fun _ ↦ hin_xw, fun _ ↦ hin_xv⟩
      · have hnot_xv : z ∉ line G x v := by
          rw [mem_line_iff_dist hxv_ne]
          have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hzC.2
          have d2 : G.dist z x = 1 := SimpleGraph.dist_comm.trans d1
          have d3 : G.dist x v = 2 := hv2
          have d4 : G.dist v z = 2 := hC_sub_Nv2 hzC
          have d5 : G.dist z v = 2 := SimpleGraph.dist_comm.trans d4
          omega
        have hnot_xw : z ∉ line G x w := by
          rw [mem_line_iff_dist hxw_ne]
          have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hzC.2
          have d2 : G.dist z x = 1 := SimpleGraph.dist_comm.trans d1
          have d3 : G.dist w z = 3 := hzC.1
          have d4 : G.dist z w = 3 := SimpleGraph.dist_comm.trans d3
          omega
        exact ⟨fun h ↦ absurd h hnot_xv, fun h ↦ absurd h hnot_xw⟩
      · rw [hzv]
        have hin_xw : v ∈ line G x w := by
          rw [mem_line_iff_dist hxw_ne]
          right
          left
          have d2 : G.dist x v = 2 := hv2
          have d1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_wv.symm
          omega
        exact ⟨fun _ ↦ hin_xw, fun _ ↦ right_mem_line x v⟩
      · rw [hzw]
        have hin_xv : w ∈ line G x v := by
          rw [mem_line_iff_dist hxv_ne]
          right
          right
          have d2 : G.dist x v = 2 := hv2
          have d1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_wv.symm
          omega
        exact ⟨fun _ ↦ right_mem_line x w, fun _ ↦ hin_xv⟩
    exact Set.disjoint_left.mp (disjoint_linesAtDist_of_setR_eq_empty hR x)
      ⟨v, hv2, rfl⟩ ⟨w, hd, hxv_eq_xw.symm⟩
  rcases hex_w' with ⟨w', hw'3, hww'⟩
  let l := line G w w'
  have hx_not_l : x ∉ l :=
    not_mem_line_of_dist_eq hdiam (Ne.symm hww')
      (fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd
        omega)
      (fun h ↦ by
        have d3 : G.dist x w' = 3 := hw'3
        rw [h, SimpleGraph.dist_self] at d3
        omega)
      hd hw'3 (Or.inr rfl)
  have hC_disj_l : ∀ u ∈ pairSetC G x w, u ∉ l := by
    rintro u ⟨hdwu, hux⟩
    have hd_w'u : G.dist w' u = 3 := by
      obtain ⟨hN_u', -⟩ := neighborSet_eq_union_dist_two_three hdiam hw'3
      have hm : u ∈ G.neighborSet x := hux
      rw [hN_u'] at hm
      rcases hm with hm2 | hm3
      · exfalso
        obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w' u
        have hlen2 : q.length = 2 := hq.trans hm2.1
        cases q with
        | nil => simp at hlen2
        | @cons _ z _ hadj1 q1 =>
          cases q1 with
          | nil => simp at hlen2
          | @cons _ _ _ hadj2 q2 =>
            cases q2 with
            | nil =>
              have hz2 : z ∈ distSet G x 2 := by
                have hle2 := dist_le
                  (Walk.cons ((G.mem_neighborSet _ _).mp hux) (Walk.cons hadj2.symm Walk.nil))
                simp only [Walk.length_cons, Walk.length_nil] at hle2
                have htri : G.dist x w' ≤ G.dist x z + G.dist z w' := hconn.dist_triangle
                have d1 : G.dist z w' = 1 := dist_eq_one_iff_adj.mpr hadj1.symm
                have d3 : G.dist x w' = 3 := hw'3
                rw [mem_distSet_iff]
                omega
              rw [hN2_eq, Set.mem_singleton_iff] at hz2
              subst hz2
              have d2 : G.dist z u = 2 := hC_sub_Nv2 ⟨hdwu, hux⟩
              exact absurd ((dist_eq_one_iff_adj.mpr hadj2).symm.trans d2) (by decide)
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen2
              omega
      · exact hm3.1
    exact not_mem_line_of_dist_eq hdiam (Ne.symm hww')
      (fun h ↦ by
        have d3 : G.dist w u = 3 := hdwu
        rw [h, SimpleGraph.dist_self] at d3
        omega)
      (fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_w'u
        omega)
      (SimpleGraph.dist_comm.trans hdwu) (SimpleGraph.dist_comm.trans hd_w'u) (Or.inr rfl)
  have hl_in_all : l ∈ graphLines G := line_mem_graphLines (Ne.symm hww')
  rw [← hS4_all] at hl_in_all
  obtain ⟨hlA_mem, -, -, -, -, -⟩ := linesPair_ACDDPrime_props hdiam hR hd
  rcases hl_in_all with (((hl2 | hl3) | hlA) | hlC)
  · rcases hl2 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l (hz_eq ▸ left_mem_line x z)
  · rcases hl3 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l (hz_eq ▸ left_mem_line x z)
  · exact hx_not_l (hlA_mem l hlA).2
  · rcases hlC with ⟨u, huC, hu_eq⟩
    dsimp only at hu_eq
    exact hC_disj_l u huC (hu_eq ▸ right_mem_line w u)

/-- When $G$ has diameter 3, $R = \emptyset$, $d(x, w) = 3$, and $u^* \in B(x, w)$, the
seven line families $\mathcal{L}^x_2, \mathcal{L}^x_3, L_A, L_C, L_D, L_{D'}, L_B$ are
pairwise disjoint, and their union has size $|V| - 2 + |A(x, w)| + |D| + |D'|$. -/
theorem claim_r_empty_seven_disjoint [Fintype V] (hdiam : G.diam = 3)
    (hR : setR G = ∅) {x w uStar : V} (hd : G.dist x w = 3)
    (huStar : uStar ∈ pairSetB G x w) :
    let fam7 : List (Set (Set V)) :=
      [linesAtDist G x 2, linesAtDist G x 3, linesPairA G x w,
       linesPairC G x w, linesPairD G x w, linesPairDPrime G x w,
       linesPairB G x w uStar]
    let S₇ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
      linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w ∪
      linesPairB G x w uStar
    fam7.Pairwise Disjoint ∧
    S₇ ⊆ graphLines G ∧
    (∀ l ∈ linesPairB G x w uStar, l ∈ graphLines G ∧ x ∉ l ∧ w ∉ l) ∧
    (linesPairB G x w uStar).ncard + 1 =
      (pairSetA G x w).ncard + (pairSetB G x w).ncard ∧
    S₇.ncard + 2 = Fintype.card V + (pairSetA G x w).ncard +
      (pairSetD G x w).ncard + (pairSetDPrime G x w).ncard := by
  intro fam7 S₇
  let vStar := pairMapF G x w uStar
  obtain ⟨hvStar2, hvs_line⟩ := pairMapF_spec huStar
  obtain ⟨⟨hvStar_B, -⟩, hsub_vs2⟩ :=
    claim_r_empty_pairSetB_props hdiam hd huStar hvStar2 hvs_line
  have hlB_props : ∀ l ∈ linesPairB G x w uStar, l ∈ graphLines G ∧ x ∉ l ∧ w ∉ l := by
    rintro l ⟨u, hu_diff, rfl⟩
    have hd_vsu : G.dist vStar u = 2 := hsub_vs2 hu_diff
    have hvu_ne : vStar ≠ u := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd_vsu
      omega
    have hu_wx : u ∈ distSet G w 2 ∩ G.neighborSet x := by
      rcases hu_diff.1 with ha | hb
      · exact ha.1
      · exact hb.1
    have hx_not : x ∉ line G vStar u := by
      rw [mem_line_iff_dist hvu_ne]
      have d1 : G.dist x vStar = 2 := hvStar2
      have d2 : G.dist vStar x = 2 := SimpleGraph.dist_comm.trans d1
      have d3 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hu_wx.2
      have d4 : G.dist u x = 1 := SimpleGraph.dist_comm.trans d3
      have d5 : G.dist u vStar = 2 := SimpleGraph.dist_comm.trans hd_vsu
      omega
    have hw_not : w ∉ line G vStar u := by
      rw [mem_line_iff_dist hvu_ne]
      have d1 : G.dist w vStar = 1 := dist_eq_one_iff_adj.mpr hvStar_B.1.2
      have d2 : G.dist vStar w = 1 := SimpleGraph.dist_comm.trans d1
      have d3 : G.dist w u = 2 := hu_wx.1
      have d4 : G.dist u w = 2 := SimpleGraph.dist_comm.trans d3
      have d5 : G.dist u vStar = 2 := SimpleGraph.dist_comm.trans hd_vsu
      omega
    exact ⟨line_mem_graphLines hvu_ne, hx_not, hw_not⟩
  have hlB_card :
      (linesPairB G x w uStar).ncard + 1 =
        (pairSetA G x w).ncard + (pairSetB G x w).ncard := by
    rw [linesPairB, ncard_image_line_of_subset_distSet hdiam (Or.inl rfl) hsub_vs2]
    have hd_AB : Disjoint (pairSetA G x w) (pairSetB G x w) := by
      rw [Set.disjoint_left]
      rintro u ⟨-, hnot⟩ ⟨-, hin⟩
      exact hnot hin
    have hus_in : uStar ∈ pairSetA G x w ∪ pairSetB G x w := Or.inr huStar
    rw [Set.ncard_sdiff_singleton_add_one hus_in, Set.ncard_union_eq hd_AB]
  obtain ⟨hpw6, hS6_sub, hS6_card⟩ := claim_r_empty_six_disjoint hdiam hR hd
  obtain ⟨hlA_mem, hlCDD_mem, -, -, -, -⟩ := linesPair_ACDDPrime_props hdiam hR hd
  have hd_S6_B :
      Disjoint
        (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
          linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w)
        (linesPairB G x w uStar) := by
    rw [Set.disjoint_left]
    intro l hl6 hlB
    obtain ⟨-, hx_not, hw_not⟩ := hlB_props l hlB
    rcases hl6 with ((((⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) | hlA) | hlC) | hlD) | hlDP
    · exact hx_not (left_mem_line x z)
    · exact hx_not (left_mem_line x z)
    · exact hx_not (hlA_mem l hlA).2
    · exact hw_not (hlCDD_mem l (Or.inl (Or.inl hlC))).2.1
    · exact hw_not (hlCDD_mem l (Or.inl (Or.inr hlD))).2.1
    · exact hw_not (hlCDD_mem l (Or.inr hlDP)).2.1
  have hpw7 : fam7.Pairwise Disjoint := by
    have h6_append :
        fam7 = [linesAtDist G x 2, linesAtDist G x 3, linesPairA G x w,
          linesPairC G x w, linesPairD G x w, linesPairDPrime G x w] ++
          [linesPairB G x w uStar] := rfl
    rw [h6_append, List.pairwise_append]
    refine ⟨hpw6, List.pairwise_singleton _ _, ?_⟩
    intro s hs t ht
    rw [List.mem_singleton] at ht
    subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd_S6_B.mono_left
        (Set.subset_union_of_subset_left (Set.subset_union_of_subset_left
          (Set.subset_union_of_subset_left (Set.subset_union_of_subset_left
            Set.subset_union_left _) _) _) _)
    · exact hd_S6_B.mono_left
        (Set.subset_union_of_subset_left (Set.subset_union_of_subset_left
          (Set.subset_union_of_subset_left (Set.subset_union_of_subset_left
            Set.subset_union_right _) _) _) _)
    · exact hd_S6_B.mono_left
        (Set.subset_union_of_subset_left (Set.subset_union_of_subset_left
          (Set.subset_union_of_subset_left Set.subset_union_right _) _) _)
    · exact hd_S6_B.mono_left
        (Set.subset_union_of_subset_left (Set.subset_union_of_subset_left
          Set.subset_union_right _) _)
    · exact hd_S6_B.mono_left (Set.subset_union_of_subset_left Set.subset_union_right _)
    · exact hd_S6_B.mono_left Set.subset_union_right
  have hS7_sub : S₇ ⊆ graphLines G :=
    Set.union_subset hS6_sub (fun l hl ↦ (hlB_props l hl).1)
  obtain ⟨-, -, -, hNx_card, -, -⟩ := pairSet_partitions hdiam hd
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  refine ⟨hpw7, hS7_sub, hlB_props, hlB_card, ?_⟩
  dsimp [S₇]
  rw [Set.ncard_union_eq hd_S6_B, hS6_card]
  omega

end CaseREmptySetup

end

end Papers.arxiv_2512_12047
