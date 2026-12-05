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

public import Papers.arxiv_2512_12047.CaseR1Nonempty

/-!
# Subsection 3.2, Part I: $R_1 = \emptyset$ and $A_1(x) \neq \emptyset$

This module formalizes Proposition 3.3 and Claims
3.3.1--3.3.6 (`main.tex:321-437`) of `arXiv:2512.12047v1`, showing that if $G$ has
diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$ maximizes $|A(\cdot)|$ over $R$,
and $A_1(x) \neq \emptyset$, then $G$ is isomorphic to $M_{4, 2, 2}$.

## Main declarations

* `claim_r1_empty_linesLA1_ncard`: $|L_{A_1}(x)| = |A_1(x)| \cdot |N(x)| - |A_1(x)|$
  (`Claim 3.3.1`).
* `claim_r1_empty_line_notMem_of_mem_setC`: for $u^* \in C(x)$,
  $\overline{xu^*} \notin \mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_1}(x) \cup L_{A_2}(x)$
  (`\label{R1emptyC}`, `Claim 3.3.2`).
* `claim_r1_empty_setA1_ncard_ne_one`: $|A_1(x)| \neq 1$ (`Claim 3.3.3`).
* `claim_r1_empty_linesLStarB1_disjoint`: $L^*$ is disjoint from $L_{A_1}(x)$ (`Claim 3.3.4`).
* `claim_r1_empty_setA1_ncard_eq_two`: $|A_1(x)| = 2$ (`Claim 3.3.5`).
* `claim_r1_empty_distSet_two_diff_subset_line`:
  $N^2(x) \setminus \{v^*, \hat{v}\} \subseteq \overline{uu^*}$ (`Claim 3.3.6`).
* `prop_r1_empty_setA1_nonempty`: Proposition 3.3.

-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section CaseR1EmptyA1

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite graph of diameter 3 with $R_1 = \emptyset$, every vertex $y \in R$ has
degree at least 2 (`2 ≤ (G.neighborSet y).ncard`). -/
lemma two_le_ncard_neighborSet_of_mem_setR [Finite V] (hdiam : G.diam = 3)
    (hR1 : setR1 G = ∅) {y : V} (hy : y ∈ setR G) :
    2 ≤ (G.neighborSet y).ncard := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨w, hwA⟩ := mem_setR_iff_setA_nonempty.mp hy
  have hyw_ne : y ≠ w := by
    intro h
    have h3 : G.dist y w = 3 := hwA.1
    rw [h, SimpleGraph.dist_self] at h3
    omega
  obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist y w
  have hne : (G.neighborSet y).Nonempty := by
    cases p with
    | nil => exact absurd rfl hyw_ne
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  have hpos : 1 ≤ (G.neighborSet y).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hne1 : (G.neighborSet y).ncard ≠ 1 := by
    intro h1
    have hm : y ∈ setR1 G := ⟨hy, h1⟩
    rw [hR1] at hm
    exact hm
  omega

/-- Partition of $N(x)$ according to distance (2 or 3) from any $w \in N^3(x)$. -/
lemma neighborSet_eq_union_dist_two_three (hdiam : G.diam = 3) {x w : V}
    (hw : w ∈ distSet G x 3) :
    G.neighborSet x =
      (distSet G w 2 ∩ G.neighborSet x) ∪ (distSet G w 3 ∩ G.neighborSet x) ∧
    Disjoint (distSet G w 2 ∩ G.neighborSet x) (distSet G w 3 ∩ G.neighborSet x) := by
  have hconn := connected_of_diam_eq_three hdiam
  refine ⟨?_, ?_⟩
  · ext u
    simp only [Set.mem_union, Set.mem_inter_iff, mem_distSet_iff]
    constructor
    · intro hux
      have htri : G.dist x w ≤ G.dist x u + G.dist u w := hconn.dist_triangle
      have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have h3 : G.dist x w = 3 := hw
      have hle : G.dist w u ≤ 3 := dist_le_three_of_diam_eq_three hdiam w u
      have hc : G.dist u w = G.dist w u := SimpleGraph.dist_comm
      rcases (by omega : G.dist w u = 2 ∨ G.dist w u = 3) with hd2 | hd3
      · exact Or.inl ⟨hd2, hux⟩
      · exact Or.inr ⟨hd3, hux⟩
    · rintro (⟨-, hux⟩ | ⟨-, hux⟩)
      · exact hux
      · exact hux
  · rw [Set.disjoint_left]
    rintro u ⟨hu2, -⟩ ⟨hu3, -⟩
    rw [mem_distSet_iff] at hu2 hu3
    omega

/-- The subset $C(x) = \{u \in N(x) : \exists w \in A_1(x), \overline{wu} = \overline{xw}\}$. -/
@[expose]
def setC (G : SimpleGraph V) (x : V) : Set V :=
  {u : V | u ∈ G.neighborSet x ∧ ∃ w ∈ setA1 G x, line G w u = line G x w}

/-- Auxiliary line set $L^*(x, w^*) = \{\overline{w^* v} : v \in B_1(x) \setminus \{f(w^*)\}\}$. -/
@[expose]
noncomputable def linesLStarB1 (G : SimpleGraph V) (x wStar : V) : Set (Set V) :=
  (fun v ↦ line G wStar v) '' (setB1 G x \ {mapF G x wStar})

lemma linesLStarB1_def (G : SimpleGraph V) (x wStar : V) :
    linesLStarB1 G x wStar =
      (fun v ↦ line G wStar v) '' (setB1 G x \ {mapF G x wStar}) :=
  rfl

/-- Structural properties of any triple $(w, f(w), u)$ with $w \in A_1(x)$, $u \in N(x)$,
and $\overline{wu} = \overline{xw}$. -/
lemma setA1_triple_props (hdiam : G.diam = 3) {x w u : V}
    (hw : w ∈ setA1 G x) (hux : u ∈ G.neighborSet x)
    (hline : line G w u = line G x w) :
    let v := mapF G x w
    G.dist w u = 2 ∧
    x ∈ setA G w ∧
    u = mapF G w x ∧
    G.Adj v u ∧
    G.neighborSet v ∩ G.neighborSet x = {u} ∧
    distSet G w 2 ∩ G.neighborSet x = {u} ∧
    distSet G w 3 ∩ G.neighborSet x = G.neighborSet x \ {u} ∧
    (∀ u' ∈ G.neighborSet x, ¬ G.Adj u u') ∧
    G.neighborSet x \ {u} ⊆ distSet G v 2 := by
  intro v
  have hconn := connected_of_diam_eq_three hdiam
  have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1
  obtain ⟨hv2, hv_line, -⟩ := mapF_spec hwA
  have hdwu : G.dist w u = 2 := by
    obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwA.1
    have hm : u ∈ G.neighborSet x := hux
    rw [hN_u] at hm
    rcases hm with hm2 | hm3
    · exact hm2.1
    · exfalso
      have hx_w3 : x ∈ distSet G w 3 := SimpleGraph.dist_comm.trans hwA.1
      have hne_xu : x ≠ u := (hux : G.Adj x u).ne
      have hne_l := line_ne_of_mem_distSet hdiam (Or.inr rfl) hx_w3 hm3.1 hne_xu
      exact hne_l ((line_comm w x).trans hline.symm)
  have hx_Aw : x ∈ setA G w :=
    ⟨SimpleGraph.dist_comm.trans hwA.1, u, hdwu, hline.trans (line_comm x w)⟩
  have hu_map : u = mapF G w x :=
    eq_mapF_of_line_eq hdiam hx_Aw hdwu (hline.trans (line_comm x w))
  have hadj_vu : G.Adj v u :=
    (adj_mapF_and_mem_line_of_mem_setA hdiam hwA ⟨hdwu, hux⟩).1
  have hadj_wv : G.Adj w v :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwA hv2).mpr rfl
  have hNv_inter : G.neighborSet v ∩ G.neighborSet x = {u} := by
    ext u'
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun ⟨hvu', hxu'⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne_u
      have htri : G.dist x w ≤ G.dist x u' + G.dist u' w := hconn.dist_triangle
      have h1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hxu'
      have h3 : G.dist x w = 3 := hwA.1
      have hle2 := dist_le (Walk.cons hvu'.symm (Walk.cons hadj_wv.symm Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at hle2
      have hdu'w : G.dist u' w = 2 := by omega
      have hwu'2 : u' ∈ distSet G w 2 := SimpleGraph.dist_comm.trans hdu'w
      have hwx_ne : x ≠ w := by
        intro h
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hu'_in_xw : u' ∈ line G x w := by
        rw [mem_line_iff_dist hwx_ne]
        exact Or.inr (Or.inl (by omega))
      have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hdwu hwu'2 (Ne.symm hne_u)
      exact hnot (hline.symm ▸ hu'_in_xw)
    · rw [h]
      exact ⟨hadj_vu, hux⟩
  have hNw2_inter : distSet G w 2 ∩ G.neighborSet x = {u} := by
    ext u'
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hu' ↦ ?_, fun h ↦ ?_⟩
    · have hadj_vu' := (adj_mapF_and_mem_line_of_mem_setA hdiam hwA hu').1
      have hm : u' ∈ G.neighborSet v ∩ G.neighborSet x := ⟨hadj_vu', hu'.2⟩
      rw [hNv_inter, Set.mem_singleton_iff] at hm
      exact hm
    · rw [h]
      exact ⟨hdwu, hux⟩
  have hNw3_inter : distSet G w 3 ∩ G.neighborSet x = G.neighborSet x \ {u} := by
    obtain ⟨hN_u, hN_d⟩ := neighborSet_eq_union_dist_two_three hdiam hwA.1
    ext u'
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hu'3
      refine ⟨hu'3.2, ?_⟩
      rintro rfl
      have h3 : G.dist w u' = 3 := hu'3.1
      omega
    · rintro ⟨hu'x, hne⟩
      have hm : u' ∈ G.neighborSet x := hu'x
      rw [hN_u] at hm
      rcases hm with hm2 | hm3
      · rw [hNw2_inter, Set.mem_singleton_iff] at hm2
        exact absurd hm2 hne
      · exact hm3
  have hno_adj_u : ∀ u' ∈ G.neighborSet x, ¬ G.Adj u u' := by
    intro u' hu'x hadj_uu'
    have hne : u' ≠ u := hadj_uu'.ne.symm
    have hm_u' : u' ∈ G.neighborSet x \ {u} := ⟨hu'x, hne⟩
    have hu'3 : G.dist w u' = 3 := (hNw3_inter.symm ▸ hm_u').1
    have hwu_ne : w ≠ u := by
      intro h
      rw [h, SimpleGraph.dist_self] at hdwu
      omega
    have hu'_in_wu : u' ∈ line G w u := by
      rw [mem_line_iff_dist hwu_ne]
      right
      right
      have h1 : G.dist u u' = 1 := dist_eq_one_iff_adj.mpr hadj_uu'
      omega
    have hu'_in_xw : u' ∈ line G x w := hline ▸ hu'_in_wu
    have hwx_ne : x ≠ w := by
      intro h
      have h3 : G.dist x w = 3 := hwA.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    rw [mem_line_iff_dist hwx_ne] at hu'_in_xw
    have d1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
    have d2 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist x w = 3 := hwA.1
    have d4 : G.dist u' w = 3 := SimpleGraph.dist_comm.trans hu'3
    omega
  have hN_sub_v2 : G.neighborSet x \ {u} ⊆ distSet G v 2 := by
    rintro u' ⟨hu'x, hne⟩
    have hnot_vu' : ¬ G.Adj v u' := by
      intro hadj
      have hm : u' ∈ G.neighborSet v ∩ G.neighborSet x := ⟨hadj, hu'x⟩
      rw [hNv_inter, Set.mem_singleton_iff] at hm
      exact hne hm
    have hvu'_ne : v ≠ u' := by
      intro h
      have h1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
      have h2 : G.dist x v = 2 := hv2
      rw [h] at h2
      omega
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hvu'_ne hnot_vu'
    have hle3 := dist_le_three_of_diam_eq_three hdiam v u'
    rw [mem_distSet_iff]
    by_contra hne2
    have hd3 : G.dist v u' = 3 := by omega
    have hxv_ne : x ≠ v := by
      intro h
      have h2 : G.dist x v = 2 := hv2
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hu'_in_xv : u' ∈ line G x v := by
      rw [mem_line_iff_dist hxv_ne]
      left
      have d1 : G.dist u' x = 1 := dist_eq_one_iff_adj.mpr (hu'x : G.Adj x u').symm
      have d2 : G.dist x v = 2 := hv2
      have d3 : G.dist u' v = 3 := SimpleGraph.dist_comm.trans hd3
      omega
    have hu'_in_xw : u' ∈ line G x w := hv_line ▸ hu'_in_xv
    have hm_u' : u' ∈ G.neighborSet x \ {u} := ⟨hu'x, hne⟩
    have hu'3 : G.dist w u' = 3 := (hNw3_inter.symm ▸ hm_u').1
    have hwx_ne : x ≠ w := by
      intro h
      have h3 : G.dist x w = 3 := hwA.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    rw [mem_line_iff_dist hwx_ne] at hu'_in_xw
    have d1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
    have d2 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist x w = 3 := hwA.1
    have d4 : G.dist u' w = 3 := SimpleGraph.dist_comm.trans hu'3
    omega
  exact ⟨hdwu, hx_Aw, hu_map, hadj_vu, hNv_inter, hNw2_inter, hNw3_inter, hno_adj_u, hN_sub_v2⟩

/-- Every line in $L_{A_1}(x)$ belongs to `graphLines G` and misses $x$. -/
lemma mem_graphLines_and_notMem_of_mem_linesLA1 (hdiam : G.diam = 3) {x : V} {l : Set V}
    (hl : l ∈ linesLA1 G x) :
    l ∈ graphLines G ∧ x ∉ l := by
  rcases hl with ⟨w, hw1, u', ⟨hu'3, hu'x⟩, rfl⟩
  have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw1).1
  have hwu'_ne : w ≠ u' := by
    intro h
    have h3 : G.dist w u' = 3 := hu'3
    rw [h, SimpleGraph.dist_self] at h3
    omega
  have hx_not : x ∉ line G w u' := by
    rw [mem_line_iff_dist hwu'_ne]
    have d1 : G.dist x w = 3 := hwA.1
    have d2 : G.dist w x = 3 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
    have d4 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d3
    have d5 : G.dist w u' = 3 := hu'3
    have d6 : G.dist u' w = 3 := SimpleGraph.dist_comm.trans d5
    omega
  exact ⟨line_mem_graphLines hwu'_ne, hx_not⟩

/-- In a finite graph of diameter 3, $|L_{A_1}(x)| = |A_1(x)| \cdot |N(x)| - |A_1(x)|$. -/
theorem claim_r1_empty_linesLA1_ncard [Finite V] (hdiam : G.diam = 3) (x : V) :
    (linesLA1 G x).ncard = (setA1 G x).ncard * (G.neighborSet x).ncard - (setA1 G x).ncard := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hA1_emp : setA1 G x = ∅
  · have hla1_emp : linesLA1 G x = ∅ := by
      ext l
      simp [linesLA1_def, hA1_emp]
    rw [hla1_emp, hA1_emp, Set.ncard_empty]
    simp
  · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hA1_emp
    obtain ⟨_, u₀, hu₀x, _⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hw₀
    have hN_pos : 1 ≤ (G.neighborSet x).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₀, hu₀x⟩
    let PairT := Sigma (fun w : setA1 G x ↦ (distSet G w.1 3 ∩ G.neighborSet x : Set V))
    let φ : PairT → Set V := fun p ↦ line G p.1.1 p.2.1
    have hrange : Set.range φ = linesLA1 G x := by
      ext l
      simp only [Set.mem_range, linesLA1_def, Set.mem_ofPred_eq, PairT, φ]
      exact ⟨fun ⟨⟨⟨w, hw⟩, ⟨u', hu'⟩⟩, hl⟩ ↦ ⟨w, hw, u', hu', hl.symm⟩,
        fun ⟨w, hw, u', hu', hl⟩ ↦ ⟨⟨⟨w, hw⟩, ⟨u', hu'⟩⟩, hl.symm⟩⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨w, hw⟩, ⟨u', hu'⟩⟩ ⟨⟨w', hw'⟩, ⟨u'', hu''⟩⟩ heq
      dsimp only at hu' hu''
      change line G w u' = line G w' u'' at heq
      by_cases hww : w = w'
      · subst hww
        have hu_eq := injOn_line_distSet hdiam w (Or.inr rfl) hu'.1 hu''.1 heq
        subst hu_eq
        rfl
      · exfalso
        by_cases huu : u' = u''
        · subst huu
          have hw_u3 : w ∈ distSet G u' 3 := SimpleGraph.dist_comm.trans hu'.1
          have hw'_u3 : w' ∈ distSet G u' 3 := SimpleGraph.dist_comm.trans hu''.1
          have hne_l := line_ne_of_mem_distSet hdiam (Or.inr rfl) hw_u3 hw'_u3 hww
          exact hne_l ((line_comm u' w).trans (heq.trans (line_comm w' u')))
        · obtain ⟨hwA, u, hux, hwu_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hw
          obtain ⟨-, -, -, -, -, hNw2, -, hno_adj_u, -⟩ :=
            setA1_triple_props hdiam hw hux hwu_eq
          have hu''_in : u'' ∈ line G w u' := heq ▸ right_mem_line w' u''
          rw [line_eq_of_dist_eq_three hdiam hu'.1] at hu''_in
          rcases hu''_in with (heq_w | heq_u') | hbet
          · have d1 : G.dist x u'' = 1 := dist_eq_one_iff_adj.mpr hu''.2
            have d3 : G.dist x w = 3 := hwA.1
            rw [heq_w] at d1
            omega
          · exact huu heq_u'.symm
          · have hsum := hbet.2.2.2
            have d3 : G.dist w u' = 3 := hu'.1
            obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwA.1
            have hm : u'' ∈ G.neighborSet x := hu''.2
            rw [hN_u] at hm
            rcases hm with hm2 | hm3
            · have hu''_eq_u : u'' = u := by
                rw [hNw2, Set.mem_singleton_iff] at hm2
                exact hm2
              have hd2 : G.dist w u'' = 2 := hm2.1
              have hadj_uu' : G.Adj u'' u' := dist_eq_one_iff_adj.mp (by omega)
              exact hno_adj_u u' hu'.2 (hu''_eq_u ▸ hadj_uu')
            · have hd3 : G.dist w u'' = 3 := hm3.1
              have hconn := connected_of_diam_eq_three hdiam
              have hpos : 0 < G.dist u'' u' := hconn.pos_dist_of_ne (Ne.symm huu)
              omega
    have hcard_fiber : ∀ a : setA1 G x,
        Fintype.card (distSet G a.1 3 ∩ G.neighborSet x : Set V) =
          (G.neighborSet x).ncard - 1 := by
      intro a
      obtain ⟨_, u, hux, hwu_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp a.2
      obtain ⟨-, -, -, -, -, -, hNw3, -, -⟩ := setA1_triple_props hdiam a.2 hux hwu_eq
      have hc : Fintype.card (distSet G a.1 3 ∩ G.neighborSet x : Set V) =
          (distSet G a.1 3 ∩ G.neighborSet x).ncard := by
        rw [← Nat.card_eq_fintype_card]
        exact (Set.ncard_def _).symm
      rw [hc, hNw3]
      have hd := Set.ncard_sdiff_singleton_add_one hux
      omega
    have hcard_A1 : Fintype.card (setA1 G x) = (setA1 G x).ncard := by
      rw [← Nat.card_eq_fintype_card]
      exact (Set.ncard_def _).symm
    rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [hcard_fiber, Finset.sum_const, Finset.card_univ, hcard_A1, smul_eq_mul,
      Nat.mul_sub_left_distrib, mul_one]

/-- If $G$ has diameter 3, $R_1 = \emptyset$, $x \in R$, and $u^* \in C(x)$, then
$\overline{xu^*} \notin \mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_1}(x) \cup L_{A_2}(x)$. -/
theorem claim_r1_empty_line_notMem_of_mem_setC [Finite V] (hdiam : G.diam = 3)
    (hR1 : setR1 G = ∅) {x uStar : V} (hx : x ∈ setR G) (huStar : uStar ∈ setC G x) :
    line G x uStar ∉
      linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x := by
  rcases huStar with ⟨huxs, wStar, hwStar, hwus_eq⟩
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  let vStar := mapF G x wStar
  obtain ⟨hvStar2, hvs_line, -⟩ := mapF_spec hwStarA
  obtain ⟨hd_wus, -, -, hadj_vsu, -, -, hNw3, hno_adj_us, -⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus_eq
  have hxus_ne : x ≠ uStar := (huxs : G.Adj x uStar).ne
  have hvs_in : vStar ∈ line G x uStar := by
    rw [mem_line_iff_dist hxus_ne]
    right
    right
    have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
    have d2 : G.dist uStar vStar = 1 := dist_eq_one_iff_adj.mpr hadj_vsu.symm
    have d3 : G.dist x vStar = 2 := hvStar2
    omega
  have hws_in : wStar ∈ line G x uStar := by
    rw [mem_line_iff_dist hxus_ne]
    right
    right
    have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
    have d2 : G.dist uStar wStar = 2 := SimpleGraph.dist_comm.trans hd_wus
    have d3 : G.dist x wStar = 3 := hwStarA.1
    omega
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hex_u' : (G.neighborSet x \ {uStar}).Nonempty := by
    have hd := Set.ncard_sdiff_singleton_add_one huxs
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hex_u' with ⟨u', hu'x, hu'_ne⟩
  have hne_xvs : line G x uStar ≠ line G x wStar := by
    intro heq
    have hconn := connected_of_diam_eq_three hdiam
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hu'_ne (fun h ↦ hno_adj_us u' hu'x h.symm)
    have hle2 := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hu'x).symm
        (Walk.cons ((G.mem_neighborSet _ _).mp huxs) Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have hd2 : G.dist u' uStar = 2 := by omega
    have hu'_in_xus : u' ∈ line G x uStar := by
      rw [mem_line_iff_dist hxus_ne]
      left
      have d1 : G.dist u' x = 1 := dist_eq_one_iff_adj.mpr (hu'x : G.Adj x u').symm
      have d2 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
      omega
    have hu'_in_xw : u' ∈ line G x wStar := heq ▸ hu'_in_xus
    have hwx_ne : x ≠ wStar := by
      intro h
      have h3 : G.dist x wStar = 3 := hwStarA.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    rw [mem_line_iff_dist hwx_ne] at hu'_in_xw
    have hm_u' : u' ∈ G.neighborSet x \ {uStar} := ⟨hu'x, hu'_ne⟩
    have hu'3 : G.dist wStar u' = 3 := (hNw3.symm ▸ hm_u').1
    have d1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
    have d2 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist x wStar = 3 := hwStarA.1
    have d4 : G.dist u' wStar = 3 := SimpleGraph.dist_comm.trans hu'3
    omega
  rintro (((hl2 | hl3) | hla1) | hla2)
  · rcases hl2 with ⟨v', hv'2, hv'_eq⟩
    dsimp only at hv'_eq
    have hv_inter : vStar ∈ line G x v' ∩ distSet G x 2 := ⟨hv'_eq ▸ hvs_in, hvStar2⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv'2] at hv_inter
    subst hv_inter
    exact hne_xvs (hv'_eq.symm.trans hvs_line)
  · rcases hl3 with ⟨w', hw'3, hw'_eq⟩
    dsimp only at hw'_eq
    have hw_inter : wStar ∈ line G x w' ∩ distSet G x 3 := ⟨hw'_eq ▸ hws_in, hwStarA.1⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hw'3] at hw_inter
    subst hw_inter
    exact hne_xvs hw'_eq.symm
  · exact (mem_graphLines_and_notMem_of_mem_linesLA1 hdiam hla1).2 (left_mem_line x uStar)
  · rcases hla2 with ⟨w, hw2, u, hu, hwu_eq⟩
    have hw_in : w ∈ line G x uStar := hwu_eq ▸ left_mem_line w u
    rw [mem_line_iff_dist hxus_ne] at hw_in
    obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hw2.1.1
    have hm : uStar ∈ G.neighborSet x := huxs
    rw [hN_u] at hm
    have hdw_us : G.dist w uStar = 2 := by
      rcases hm with hm2 | hm3
      · exact hm2.1
      · exfalso
        have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
        have d2 : G.dist x w = 3 := hw2.1.1
        have d3 : G.dist w x = 3 := SimpleGraph.dist_comm.trans d2
        have d4 : G.dist w uStar = 3 := hm3.1
        have d5 : G.dist uStar w = 3 := SimpleGraph.dist_comm.trans d4
        omega
    have hus_inter : uStar ∈ line G w u ∩ distSet G w 2 :=
      ⟨hwu_eq ▸ right_mem_line x uStar, hdw_us⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hu.1] at hus_inter
    have hu_eq : u = uStar := hus_inter.symm
    rw [hu_eq] at hwu_eq
    have hw_u2 : w ∈ distSet G uStar 2 := SimpleGraph.dist_comm.trans hdw_us
    have hws_u2 : wStar ∈ distSet G uStar 2 := SimpleGraph.dist_comm.trans hd_wus
    have hww : w ≠ wStar := fun h ↦ hw2.2 (h ▸ hwStar)
    have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hw_u2 hws_u2 hww
    rw [line_comm uStar w, ← hwu_eq] at hnot
    exact hnot hws_in

/-- For $w^* \in A_1(x)$ paired with $u^* \in N(x)$, and any $u' \in N(x) \setminus \{u^*\}$,
$u^* \notin \overline{w^* u'}$. -/
lemma uStar_notMem_line_wStar_of_ne (hdiam : G.diam = 3) {x wStar uStar u' : V}
    (hwStar : wStar ∈ setA1 G x) (huxs : uStar ∈ G.neighborSet x)
    (hwus : line G wStar uStar = line G x wStar)
    (hu'x : u' ∈ G.neighborSet x) (hu'_ne : u' ≠ uStar) :
    uStar ∉ line G wStar u' := by
  obtain ⟨hd_wus, -, -, -, -, -, hNw3, hno_adj_us, -⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus
  have hm_u' : u' ∈ G.neighborSet x \ {uStar} := ⟨hu'x, hu'_ne⟩
  have hu'3 : G.dist wStar u' = 3 := (hNw3.symm ▸ hm_u').1
  have hwu'_ne : wStar ≠ u' := by
    intro h
    rw [h, SimpleGraph.dist_self] at hu'3
    omega
  have hconn := connected_of_diam_eq_three hdiam
  have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hu'_ne (fun h ↦ hno_adj_us u' hu'x h.symm)
  have hle2 := dist_le
    (Walk.cons ((G.mem_neighborSet _ _).mp hu'x).symm
      (Walk.cons ((G.mem_neighborSet _ _).mp huxs) Walk.nil))
  simp only [Walk.length_cons, Walk.length_nil] at hle2
  have hd_u'us : G.dist u' uStar = 2 := by omega
  rw [mem_line_iff_dist hwu'_ne]
  have hc1 : G.dist uStar wStar = 2 := SimpleGraph.dist_comm.trans hd_wus
  have hc2 : G.dist uStar u' = 2 := SimpleGraph.dist_comm.trans hd_u'us
  omega

/-- Combined five-family line set
$U_0(x, u^*) = \mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_1}(x) \cup L_{A_2}(x) \cup
\{\overline{xu^*}\}$ and its exact cardinality relation when $R_1 = \emptyset$ and
$u^* \in C(x)$. -/
lemma r1_empty_u0_ncard [Finite V] (hdiam : G.diam = 3) (hR1 : setR1 G = ∅)
    {x uStar : V} (hx : x ∈ setR G) (huStar : uStar ∈ setC G x) :
    let U₀ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x ∪
      {line G x uStar}
    U₀ ⊆ graphLines G ∧
    U₀.ncard + 2 * (setA1 G x).ncard + (setA2 G x).ncard =
      (distSet G x 2).ncard + (distSet G x 3).ncard +
        (setA1 G x).ncard * (G.neighborSet x).ncard + (linesLA2 G x).ncard + 1 := by
  intro U₀
  obtain ⟨hd_la2_2, hd_la2_3, -, hla2_ge⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  have hla1_card := claim_r1_empty_linesLA1_ncard hdiam x
  have hnot_u0 := claim_r1_empty_line_notMem_of_mem_setC hdiam hR1 hx huStar
  have hsub : U₀ ⊆ graphLines G := by
    intro l hl
    rcases hl with (((hl2 | hl3) | hla1) | hla2) | rfl
    · exact linesAtDist_subset_graphLines x (by omega) hl2
    · exact linesAtDist_subset_graphLines x (by omega) hl3
    · exact (mem_graphLines_and_notMem_of_mem_linesLA1 hdiam hla1).1
    · exact (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).1
    · exact line_mem_graphLines (huStar.1 : G.Adj x uStar).ne
  have hd_la1 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3) (linesLA1 G x) := by
    rw [Set.disjoint_left]
    rintro l (⟨v, -, rfl⟩ | ⟨w, -, rfl⟩) hla1
    · exact (mem_graphLines_and_notMem_of_mem_linesLA1 hdiam hla1).2 (left_mem_line x v)
    · exact (mem_graphLines_and_notMem_of_mem_linesLA1 hdiam hla1).2 (left_mem_line x w)
  have hd_la2 :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x) (linesLA2 G x) := by
    rw [Set.disjoint_left]
    rintro l ((hl2 | hl3) | hla1) hla2
    · exact Set.disjoint_right.mp hd_la2_2 hl2 hla2
    · exact Set.disjoint_right.mp hd_la2_3 hl3 hla2
    · exact (mem_graphLines_and_notMem_of_mem_linesLA1 hdiam hla1).2
        (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
  have hd_cus :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x)
        ({line G x uStar} : Set (Set V)) :=
    Set.disjoint_singleton_right.mpr hnot_u0
  have hc_U0 :
      U₀.ncard =
        (linesAtDist G x 2 ∪ linesAtDist G x 3).ncard + (linesLA1 G x).ncard +
          (linesLA2 G x).ncard + 1 := by
    dsimp [U₀]
    rw [Set.ncard_union_eq hd_cus, Set.ncard_singleton, Set.ncard_union_eq hd_la2,
      Set.ncard_union_eq hd_la1]
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hle_mul : (setA1 G x).ncard ≤ (setA1 G x).ncard * (G.neighborSet x).ncard :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hunion23 := ncard_union_linesAtDist_two_three hdiam x
  have hA_part := ncard_setA_eq_add hdiam x
  have hA_le : (setA G x).ncard ≤ (distSet G x 3).ncard :=
    Set.ncard_le_ncard (fun _ hw ↦ hw.1)
  refine ⟨hsub, ?_⟩
  omega

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, and $x \in R$ maximizes
$|A(\cdot)|$ over $R$, then $|A_1(x)| \neq 1$. -/
theorem claim_r1_empty_setA1_ncard_ne_one [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x : V}
    (hx : x ∈ setR G) (hmax : ∀ y ∈ setR G, (setA G y).ncard ≤ (setA G x).ncard) :
    (setA1 G x).ncard ≠ 1 := by
  classical
  intro hA1_1
  obtain ⟨wStar, hwStar_eq⟩ := Set.ncard_eq_one.mp hA1_1
  have hwStar : wStar ∈ setA1 G x := by simp [hwStar_eq]
  obtain ⟨hwStarA, uStar, huxs, hwus_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hwStar
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  obtain ⟨hd_wus, hx_Aws, hus_map, hadj_vsu, hNvs_inter, hNws2, hNws3, hno_adj_us, hN_sub_vs2⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus_eq
  have hws_R : wStar ∈ setR G := mem_setR_iff_setA_nonempty.mpr ⟨x, hx_Aws⟩
  have hdeg_ws := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hws_R
  have hex_w : (G.neighborSet wStar \ {vStar}).Nonempty := by
    have hv_mem : vStar ∈ G.neighborSet wStar := hadj_w_vs
    have hd := Set.ncard_sdiff_singleton_add_one hv_mem
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hex_w with ⟨w, hadj_ww_mem, hw_ne_vs⟩
  have hadj_ww : G.Adj wStar w := hadj_ww_mem
  have hw3 : w ∈ distSet G x 3 := by
    rcases neighbor_mem_distSet_two_or_three hdiam hwStarA.1 hadj_ww with h2 | h3
    · exfalso
      exact hw_ne_vs ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA h2).mp hadj_ww)
    · exact h3
  have hw_ne_ws : w ≠ wStar := (hadj_ww : G.Adj wStar w).ne.symm
  have hconn := connected_of_diam_eq_three hdiam
  have hdw_us : G.dist w uStar = 2 := by
    obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hw3
    have hm : uStar ∈ G.neighborSet x := huxs
    rw [hN_u] at hm
    rcases hm with hm2 | hm3
    · exact hm2.1
    · exfalso
      have hwu_ne : wStar ≠ uStar := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd_wus
        omega
      have hw_in : w ∈ line G wStar uStar := by
        rw [mem_line_iff_dist hwu_ne]
        left
        have d1 : G.dist w wStar = 1 := dist_eq_one_iff_adj.mpr hadj_ww.symm
        have d3 : G.dist w uStar = 3 := hm3.1
        omega
      have hw_in_xw : w ∈ line G x wStar := hwus_eq ▸ hw_in
      exact not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hwStarA.1 hw3 hw_ne_ws.symm hw_in_xw
  have hnot_vsw : ¬ G.Adj vStar w := by
    intro hadj
    have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
      (mapF_spec hwStarA).2.2 hw3).mp hadj
    exact hw_ne_ws ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm)
  have hvs_ne_w : vStar ≠ w := by
    intro h
    have h2 : G.dist x vStar = 2 := hvStar2
    have h3 : G.dist x w = 3 := hw3
    rw [h] at h2
    omega
  have hdw_vs : G.dist w vStar = 2 := by
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hvs_ne_w.symm (fun h ↦ hnot_vsw h.symm)
    have hle := dist_le (Walk.cons hadj_ww.symm (Walk.cons hadj_w_vs Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  let l1 := line G w vStar
  have hx_not_l1 : x ∉ l1 := by
    have d1 : G.dist x w = 3 := hw3
    have d2 : G.dist x vStar = 2 := hvStar2
    exact not_mem_line_of_dist_two_of_ge_two hdiam hdw_vs (by omega) (by omega)
  have hl1_disj_Nx : ∀ u' ∈ G.neighborSet x, u' ∉ l1 := by
    intro u' hu'x
    by_cases hu'_eq : u' = uStar
    · subst hu'_eq
      rw [mem_line_iff_dist hvs_ne_w.symm]
      have d1 : G.dist u' w = 2 := SimpleGraph.dist_comm.trans hdw_us
      have d2 : G.dist w u' = 2 := hdw_us
      have d3 : G.dist vStar u' = 1 := dist_eq_one_iff_adj.mpr hadj_vsu
      have d4 : G.dist u' vStar = 1 := SimpleGraph.dist_comm.trans d3
      omega
    · have hdv_u' : G.dist u' vStar = 2 :=
        SimpleGraph.dist_comm.trans (hN_sub_vs2 ⟨hu'x, hu'_eq⟩)
      have htri : G.dist x w ≤ G.dist x u' + G.dist u' w := hconn.dist_triangle
      have d1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
      have d3 : G.dist x w = 3 := hw3
      exact not_mem_line_of_dist_two_of_ge_two hdiam hdw_vs (by omega) (by omega)
  have huStarC : uStar ∈ setC G x := ⟨huxs, wStar, hwStar, hwus_eq⟩
  obtain ⟨hU0_sub, hU0_card⟩ := r1_empty_u0_ncard hdiam hR1 hx huStarC
  obtain ⟨-, -, hncard_la2, hla2_ge⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  let U₀ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x ∪
    {line G x uStar}
  have hl1_not_U0 : l1 ∉ U₀ := by
    rintro ((((hl2 | hl3) | hla1) | hla2) | heq_us)
    · rcases hl2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not_l1 (hz_eq ▸ left_mem_line x z)
    · rcases hl3 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not_l1 (hz_eq ▸ left_mem_line x z)
    · rcases hla1 with ⟨w₀, _, u', ⟨_, hu'x⟩, hwu'_eq⟩
      exact hl1_disj_Nx u' hu'x (hwu'_eq ▸ right_mem_line w₀ u')
    · exact hx_not_l1 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · exact hx_not_l1 (heq_us ▸ left_mem_line x uStar)
  have hins_sub : insert l1 U₀ ⊆ graphLines G := by
    intro l hl
    rcases Set.mem_insert_iff.mp hl with rfl | hl'
    · exact line_mem_graphLines hvs_ne_w.symm
    · exact hU0_sub hl'
  have hins_le : (insert l1 U₀).ncard ≤ lineCount G := Set.ncard_le_ncard hins_sub
  rw [Set.ncard_insert_of_notMem hl1_not_U0] at hins_le
  dsimp only [U₀] at hins_le
  rw [hA1_1, one_mul] at hU0_card
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hla2_eq_A2 : (linesLA2 G x).ncard = (setA2 G x).ncard := by omega
  have hAll : insert l1 U₀ = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le hins_sub ?_
    rw [Set.ncard_insert_of_notMem hl1_not_U0]
    dsimp only [U₀]
    change lineCount G ≤ _
    omega
  have hla1_eq :
      linesLA1 G x = (fun u' ↦ line G wStar u') '' (G.neighborSet x \ {uStar}) := by
    ext l
    simp only [linesLA1_def, hwStar_eq, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w', hw'_eq, u', hu', rfl⟩
      rw [hw'_eq, hNws3] at hu'
      exact ⟨u', hu', by rw [hw'_eq]⟩
    · rintro ⟨u', hu', rfl⟩
      exact ⟨wStar, rfl, u', hNws3.symm ▸ hu', rfl⟩
  have hA2_empty : setA2 G x = ∅ := by
    by_contra hne_emp
    obtain ⟨w', hw'2⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
    let F_A2 := (Set.toFinite (setA2 G x)).toFinset
    have hw'_in_F : w' ∈ F_A2 := (Set.Finite.mem_toFinset _).mpr hw'2
    have hNw'2_card1 : (distSet G w' 2 ∩ G.neighborSet x).ncard = 1 := by
      have hpos : 1 ≤ (distSet G w' 2 ∩ G.neighborSet x).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr
          (nonempty_inter_of_mem_distSet_three hdiam hw'2.1.1).2
      have hcard_F : (setA2 G x).ncard = F_A2.card := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have herase_card : (F_A2.erase w').card + 1 = F_A2.card :=
        Finset.card_erase_add_one hw'_in_F
      have hncard_la2' :
          (linesLA2 G x).ncard = ∑ z ∈ F_A2, (distSet G z 2 ∩ G.neighborSet x).ncard :=
        hncard_la2
      have hsum_split := Finset.add_sum_erase F_A2
        (fun z ↦ (distSet G z 2 ∩ G.neighborSet x).ncard) hw'_in_F
      have hsum_erase : (F_A2.erase w').card ≤
          ∑ z ∈ F_A2.erase w', (distSet G z 2 ∩ G.neighborSet x).ncard := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum (fun z hz ↦ ?_)
        have hzA2 : z ∈ setA2 G x :=
          (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hz)
        exact (Set.ncard_pos (Set.toFinite _)).mpr
          (nonempty_inter_of_mem_distSet_three hdiam hzA2.1.1).2
      omega
    have hdeg_x := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
    obtain ⟨hN_u', hN_d'⟩ := neighborSet_eq_union_dist_two_three hdiam hw'2.1.1
    have hN_card' :
        (G.neighborSet x).ncard =
          (distSet G w' 2 ∩ G.neighborSet x).ncard +
            (distSet G w' 3 ∩ G.neighborSet x).ncard := by
      conv_lhs => rw [hN_u']
      exact Set.ncard_union_eq hN_d'
    obtain ⟨u', hu'3, hu'x⟩ : (distSet G w' 3 ∩ G.neighborSet x).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    let l2 := line G w' u'
    have hwu'_ne : w' ≠ u' := by
      intro h
      have d3 : G.dist w' u' = 3 := hu'3
      rw [h, SimpleGraph.dist_self] at d3
      omega
    have hx_not_l2 : x ∉ l2 := by
      rw [mem_line_iff_dist hwu'_ne]
      have d1 : G.dist x w' = 3 := hw'2.1.1
      have d2 : G.dist w' x = 3 := SimpleGraph.dist_comm.trans d1
      have d3 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
      have d4 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d3
      have d5 : G.dist w' u' = 3 := hu'3
      have d6 : G.dist u' w' = 3 := SimpleGraph.dist_comm.trans d5
      omega
    have hl2_in_all : l2 ∈ insert l1 U₀ := by
      rw [hAll]
      exact line_mem_graphLines hwu'_ne
    have hl2_in_la1 : l2 ∈ linesLA1 G x := by
      rcases Set.mem_insert_iff.mp hl2_in_all with
          heq1 | ((((hl_2 | hl_3) | hl_a1) | hl_a2) | heq_u)
      · exact False.elim (hl1_disj_Nx u' hu'x (heq1 ▸ right_mem_line w' u'))
      · rcases hl_2 with ⟨z, -, hz_eq⟩
        dsimp only at hz_eq
        exact False.elim (hx_not_l2 (hz_eq ▸ left_mem_line x z))
      · rcases hl_3 with ⟨z, -, hz_eq⟩
        dsimp only at hz_eq
        exact False.elim (hx_not_l2 (hz_eq ▸ left_mem_line x z))
      · exact hl_a1
      · exact False.elim (hx_not_l2 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hl_a2).2)
      · exact False.elim (hx_not_l2 (heq_u ▸ left_mem_line x uStar))
    rw [hla1_eq] at hl2_in_la1
    rcases hl2_in_la1 with ⟨u'', ⟨hu''x, hu''_ne⟩, hu''_eq⟩
    dsimp only [l2] at hu''_eq
    have hus_not_l2 : uStar ∉ line G wStar u'' :=
      uStar_notMem_line_wStar_of_ne hdiam hwStar huxs hwus_eq hu''x hu''_ne
    have hu'_ne_us : u' ≠ uStar :=
      fun h ↦ hus_not_l2 (hu''_eq.symm ▸ h ▸ right_mem_line w' u')
    have hm_u' : u' ∈ G.neighborSet x \ {uStar} := ⟨hu'x, hu'_ne_us⟩
    have hd_ws_u' : G.dist wStar u' = 3 := (hNws3.symm ▸ hm_u').1
    have hww' : w' ≠ wStar := fun h ↦ hw'2.2 (h ▸ hwStar)
    have hw'_u'3 : w' ∈ distSet G u' 3 := SimpleGraph.dist_comm.trans hu'3
    have hws_u'3 : wStar ∈ distSet G u' 3 := SimpleGraph.dist_comm.trans hd_ws_u'
    have hws_not_l2 : wStar ∉ line G w' u' := by
      rw [line_comm w' u']
      exact not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hw'_u'3 hws_u'3 hww'
    exact hws_not_l2 (hu''_eq ▸ left_mem_line wStar u'')
  have hA_card1 : (setA G x).ncard = 1 := by
    have hp := ncard_setA_eq_add hdiam x
    rw [hA2_empty, Set.ncard_empty] at hp
    omega
  have hAws_eq : setA G wStar = {x} := by
    refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hx_Aws) ?_).symm
    rw [Set.ncard_singleton]
    have hm := hmax wStar hws_R
    omega
  have hBws_eq : setB G wStar = {uStar} := by
    have hbij := (mapF_bijOn_setA_setB hdiam wStar).image_eq
    rw [hAws_eq, Set.image_singleton, ← hus_map] at hbij
    exact hbij.symm
  have hdeg_x := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  obtain ⟨u, hux, hu_ne_us⟩ : (G.neighborSet x \ {uStar}).Nonempty := by
    have hd := Set.ncard_sdiff_singleton_add_one huxs
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have hdv_u : G.dist vStar u = 2 := hN_sub_vs2 ⟨hux, hu_ne_us⟩
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist vStar u
  have hlen2 : q.length = 2 := hq.trans hdv_u
  obtain ⟨v', hadj_vsv', hadj_v'u⟩ : ∃ v', G.Adj vStar v' ∧ G.Adj v' u := by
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
    have hv'_ne_x : v' ≠ x := by
      rintro rfl
      have h1 := dist_eq_one_iff_adj.mpr hadj_vsv'.symm
      have h2 : G.dist v' vStar = 2 := hvStar2
      omega
    have hpos := hconn.pos_dist_of_ne hv'_ne_x.symm
    have hnot_adj_x : ¬ G.Adj x v' := by
      intro hadj_xv'
      have hm : v' ∈ G.neighborSet vStar ∩ G.neighborSet x := ⟨hadj_vsv', hadj_xv'⟩
      rw [hNvs_inter, Set.mem_singleton_iff] at hm
      exact hno_adj_us u hux (hm ▸ hadj_v'u)
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hv'_ne_x.symm hnot_adj_x
    rw [mem_distSet_iff]
    omega
  have hv'_ne_vs : v' ≠ vStar := hadj_vsv'.ne.symm
  have hnot_wsv' : ¬ G.Adj wStar v' :=
    fun hadj ↦ hv'_ne_vs ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv'2).mp hadj)
  have hws_ne_v' : wStar ≠ v' := by
    intro h
    have d3 : G.dist x wStar = 3 := hwStarA.1
    have d2 : G.dist x v' = 2 := hv'2
    rw [h] at d3
    omega
  have hdw_v' : G.dist wStar v' = 2 := by
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hws_ne_v' hnot_wsv'
    have hle := dist_le (Walk.cons hadj_w_vs (Walk.cons hadj_vsv' Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  let l3 := line G wStar v'
  have hx_not_l3 : x ∉ l3 := by
    have d3 : G.dist x wStar = 3 := hwStarA.1
    have d2 : G.dist x v' = 2 := hv'2
    exact not_mem_line_of_dist_two_of_ge_two hdiam hdw_v' (by omega) (by omega)
  have hu_in_l3 : u ∈ l3 := by
    rw [mem_line_iff_dist hws_ne_v']
    right
    right
    have hm_u : u ∈ G.neighborSet x \ {uStar} := ⟨hux, hu_ne_us⟩
    have hu3 : G.dist wStar u = 3 := (hNws3.symm ▸ hm_u).1
    have d1 : G.dist v' u = 1 := dist_eq_one_iff_adj.mpr hadj_v'u
    omega
  have hl3_in_all : l3 ∈ insert l1 U₀ := by
    rw [hAll]
    exact line_mem_graphLines hws_ne_v'
  have hl3_in_la1 : l3 ∈ linesLA1 G x := by
    rcases Set.mem_insert_iff.mp hl3_in_all with
        heq1 | ((((hl_2 | hl_3) | hl_a1) | hl_a2) | heq_u)
    · exact False.elim (hl1_disj_Nx u hux (heq1 ▸ hu_in_l3))
    · rcases hl_2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact False.elim (hx_not_l3 (hz_eq ▸ left_mem_line x z))
    · rcases hl_3 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact False.elim (hx_not_l3 (hz_eq ▸ left_mem_line x z))
    · exact hl_a1
    · exact False.elim (hx_not_l3 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hl_a2).2)
    · exact False.elim (hx_not_l3 (heq_u ▸ left_mem_line x uStar))
  rw [hla1_eq] at hl3_in_la1
  rcases hl3_in_la1 with ⟨u'', hu'', hu''_eq⟩
  dsimp only [l3] at hu''_eq
  have hu''_3 : u'' ∈ distSet G wStar 3 := (hNws3.symm ▸ hu'').1
  have hv'_in_B : v' ∈ setB G wStar := ⟨hdw_v', u'', hu''_3, hu''_eq⟩
  rw [hBws_eq, Set.mem_singleton_iff] at hv'_in_B
  have d2 : G.dist x v' = 2 := hv'2
  have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
  rw [hv'_in_B] at d2
  omega

/-- If $G$ has diameter 3, $R_1 = \emptyset$, $x \in R$, and $w^* \in A_1(x)$, then
$L^*(x, w^*)$ is disjoint from $L_{A_1}(x)$. -/
theorem claim_r1_empty_linesLStarB1_disjoint (hdiam : G.diam = 3) {x wStar : V}
    (hwStar : wStar ∈ setA1 G x) :
    Disjoint (linesLStarB1 G x wStar) (linesLA1 G x) := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨hwStarA, uStar, huxs, hwus_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hwStar
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  obtain ⟨hd_wus, -, -, hadj_vsu, -, hNws2, hNws3, -, hN_sub_vs2⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus_eq
  rw [Set.disjoint_left]
  rintro l ⟨vHat, ⟨hvHat_B1, hvHat_ne⟩, rfl⟩ ⟨w, hw, u, ⟨hu_w3, hux⟩, hwu_eq⟩
  dsimp only at hwu_eq
  obtain ⟨wHat, hwHat, hwHat_map⟩ := (mapF_bijOn_setA1_setB1 hdiam x).surjOn hvHat_B1
  obtain ⟨hwHatA, uHat, huxh, hwuh_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hwHat
  have hvHat2 : vHat ∈ distSet G x 2 := hvHat_B1.1
  have hadj_wh_vh : G.Adj wHat vHat :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwHatA hvHat2).mpr hwHat_map.symm
  have htp_hat := setA1_triple_props hdiam hwHat huxh hwuh_eq
  rw [hwHat_map] at htp_hat
  obtain ⟨hd_whuh, -, -, hadj_vhuh, hNvh_inter, -, hNwh3, -, -⟩ := htp_hat
  have hwh_ne_ws : wHat ≠ wStar := fun h ↦ hvHat_ne (hwHat_map.symm.trans (congr_arg (mapF G x) h))
  have hnot_ws_vh : ¬ G.Adj wStar vHat :=
    fun hadj ↦ hvHat_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvHat2).mp hadj)
  have hws_ne_vh : wStar ≠ vHat := by
    intro h
    have d3 : G.dist x wStar = 3 := hwStarA.1
    have d2 : G.dist x vHat = 2 := hvHat2
    rw [h] at d3
    omega
  have hd_ws_vh_2 : G.dist wStar vHat = 2 := by
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hws_ne_vh hnot_ws_vh
    have hle3 := dist_le_three_of_diam_eq_three hdiam wStar vHat
    by_contra hne2
    have hd3 : G.dist wStar vHat = 3 := by omega
    have hnot_vh_us : ¬ G.Adj vHat uStar := by
      intro hadj
      have hwu_ne : wStar ≠ uStar := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd_wus
        omega
      have hvh_in : vHat ∈ line G wStar uStar := by
        rw [mem_line_iff_dist hwu_ne]
        right
        right
        have d1 : G.dist uStar vHat = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        omega
      have hvh_in_xvs : vHat ∈ line G x vStar :=
        (mapF_spec hwStarA).2.1.symm ▸ (hwus_eq ▸ hvh_in)
      exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hvStar2 hvHat2 (Ne.symm hvHat_ne)
        hvh_in_xvs
    have hu_in : u ∈ line G wStar vHat := hwu_eq ▸ right_mem_line w u
    rw [line_eq_of_dist_eq_three hdiam hd3] at hu_in
    rcases hu_in with (heq | heq) | hbet
    · have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have d3 : G.dist x wStar = 3 := hwStarA.1
      rw [heq] at d1
      omega
    · have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have d2 : G.dist x vHat = 2 := hvHat2
      rw [heq] at d1
      omega
    · have hsum := hbet.2.2.2
      obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwStarA.1
      have hm : u ∈ G.neighborSet x := hux
      rw [hN_u] at hm
      rcases hm with hm2 | hm3
      · have hu_eq_us : u = uStar := by
          rw [hNws2, Set.mem_singleton_iff] at hm2
          exact hm2
        have d2 : G.dist wStar u = 2 := hm2.1
        have hadj_uvh : G.Adj vHat u := (dist_eq_one_iff_adj.mp (by omega)).symm
        exact hnot_vh_us (hu_eq_us ▸ hadj_uvh)
      · have d3 : G.dist wStar u = 3 := hm3.1
        have hpos : 0 < G.dist u vHat := hconn.pos_dist_of_ne (fun h ↦ by
          have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
          have d2 : G.dist x vHat = 2 := hvHat2
          rw [h] at d1
          omega)
        omega
  have hu_in_l : u ∈ line G wStar vHat := hwu_eq ▸ right_mem_line w u
  have hadj_vhu_and_3 : G.Adj vHat u ∧ G.dist wStar u = 3 := by
    obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwStarA.1
    have hm : u ∈ G.neighborSet x := hux
    rw [hN_u] at hm
    have hnot_ge2 : ¬ (2 ≤ G.dist u vHat) := by
      intro hge_uvh
      have hge_uws : 2 ≤ G.dist u wStar := by
        rcases hm with hm2 | hm3
        · have d2 : G.dist wStar u = 2 := hm2.1
          have hc : G.dist u wStar = 2 := SimpleGraph.dist_comm.trans d2
          omega
        · have d3 : G.dist wStar u = 3 := hm3.1
          have hc : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans d3
          omega
      exact not_mem_line_of_dist_two_of_ge_two hdiam hd_ws_vh_2 hge_uws hge_uvh hu_in_l
    have huvh_ne : u ≠ vHat := by
      intro h
      have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have d2 : G.dist x vHat = 2 := hvHat2
      rw [h] at d1
      omega
    have hpos := hconn.pos_dist_of_ne huvh_ne
    have hd1 : G.dist vHat u = 1 := by
      have hc : G.dist u vHat = G.dist vHat u := SimpleGraph.dist_comm
      omega
    have hadj_vhu : G.Adj vHat u := dist_eq_one_iff_adj.mp hd1
    rw [mem_line_iff_dist hws_ne_vh] at hu_in_l
    rcases hm with hm2 | hm3
    · exfalso
      have d2 : G.dist wStar u = 2 := hm2.1
      have hc1 : G.dist u wStar = 2 := SimpleGraph.dist_comm.trans d2
      have hc2 : G.dist u vHat = 1 := SimpleGraph.dist_comm.trans hd1
      omega
    · exact ⟨hadj_vhu, hm3.1⟩
  have hu_eq_uh : u = uHat := by
    have hm : u ∈ G.neighborSet vHat ∩ G.neighborSet x := ⟨hadj_vhu_and_3.1, hux⟩
    rw [hNvh_inter, Set.mem_singleton_iff] at hm
    exact hm
  have huh_ne_us : uHat ≠ uStar := by
    rintro rfl
    have d3 : G.dist wStar u = 3 := hadj_vhu_and_3.2
    rw [hu_eq_uh] at d3
    omega
  have hnot_ws_wh : ¬ G.Adj wStar wHat := by
    intro hadj
    have hm_us : uStar ∈ G.neighborSet x \ {uHat} := ⟨huxs, huh_ne_us.symm⟩
    have hd_wh_us : G.dist wHat uStar = 3 := (hNwh3.symm ▸ hm_us).1
    have hwu_ne : wStar ≠ uStar := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd_wus
      omega
    have hwh_in : wHat ∈ line G wStar uStar := by
      rw [mem_line_iff_dist hwu_ne]
      left
      have d1 : G.dist wHat wStar = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      omega
    exact not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hwStarA.1 hwHatA.1 hwh_ne_ws.symm
      (hwus_eq ▸ hwh_in)
  have hadj_vs_vh : G.Adj vStar vHat := by
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist wStar vHat
    have hlen2 : q.length = 2 := hq.trans hd_ws_vh_2
    cases q with
    | nil => simp at hlen2
    | @cons _ z _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ _ _ hadj2 q2 =>
        cases q2 with
        | nil =>
          rcases neighbor_mem_distSet_two_or_three hdiam hwStarA.1 hadj1 with hz2 | hz3
          · have hz_eq : z = vStar := (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hz2).mp hadj1
            exact hz_eq ▸ hadj2
          · exfalso
            have hvHatB : vHat ∈ setB G x := hwHat_map ▸ (mapF_spec hwHatA).2.2
            have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam hvHatB hz3).mp hadj2.symm
            have hz_eq : z = wHat :=
              (mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwHatA (hm.2.symm.trans hwHat_map.symm)
            exact hnot_ws_wh (hz_eq ▸ hadj1)
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hvs_in_wu : vStar ∈ line G w u := by
    rw [← hwu_eq, mem_line_iff_dist hws_ne_vh]
    right
    left
    have d1 : G.dist wStar vStar = 1 := dist_eq_one_iff_adj.mpr hadj_w_vs
    have d2 : G.dist vStar vHat = 1 := dist_eq_one_iff_adj.mpr hadj_vs_vh
    omega
  have hw_eq_ws : w = wStar := by
    rw [line_eq_of_dist_eq_three hdiam hu_w3] at hvs_in_wu
    have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1
    rcases hvs_in_wu with (heq | heq) | hbet
    · have d2 : G.dist x vStar = 2 := hvStar2
      have d3 : G.dist x w = 3 := hwA.1
      rw [heq] at d2
      omega
    · have d2 : G.dist x vStar = 2 := hvStar2
      have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      rw [heq] at d2
      omega
    · have hsum := hbet.2.2.2
      have d3 : G.dist w u = 3 := hu_w3
      have hd_vs_u : G.dist vStar u = 2 := hN_sub_vs2 ⟨hux, hu_eq_uh ▸ huh_ne_us⟩
      have hadj_w_vs' : G.Adj vStar w := (dist_eq_one_iff_adj.mp (by omega)).symm
      have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
        (mapF_spec hwStarA).2.2 hwA.1).mp hadj_w_vs'
      exact (mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm
  have hline_eq : line G wStar vHat = line G wStar uHat := by
    rw [hwu_eq, hw_eq_ws, hu_eq_uh]
  have hd_ws_uh : G.dist wStar uHat = 3 := hu_eq_uh ▸ hadj_vhu_and_3.2
  have hd_ws_wh : G.dist wStar wHat = 2 := by
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hwh_ne_ws.symm hnot_ws_wh
    have hle3 := dist_le_three_of_diam_eq_three hdiam wStar wHat
    by_contra hne2
    have hd3 : G.dist wStar wHat = 3 := by omega
    have hwh_in : wHat ∈ line G wStar vHat := by
      rw [mem_line_iff_dist hws_ne_vh]
      right
      right
      have d1 : G.dist vHat wHat = 1 := dist_eq_one_iff_adj.mpr hadj_wh_vh.symm
      omega
    have hwh_ne_uh : uHat ≠ wHat := by
      intro h
      have d1 : G.dist x uHat = 1 := dist_eq_one_iff_adj.mpr huxh
      have d3 : G.dist x wHat = 3 := hwHatA.1
      rw [h] at d1
      omega
    exact not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hd_ws_uh hd3 hwh_ne_uh
      (hline_eq ▸ hwh_in)
  obtain ⟨q2, hq2⟩ := hconn.exists_walk_length_eq_dist wStar wHat
  have hlen2' : q2.length = 2 := hq2.trans hd_ws_wh
  obtain ⟨w', hadj_wsw', hadj_w'wh⟩ : ∃ w', G.Adj wStar w' ∧ G.Adj w' wHat := by
    cases q2 with
    | nil => simp at hlen2'
    | @cons _ w' _ hadj1 q3 =>
      cases q3 with
      | nil => simp at hlen2'
      | @cons _ _ _ hadj2 q4 =>
        cases q4 with
        | nil => exact ⟨w', hadj1, hadj2⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2'
          omega
  have hw'3 : w' ∈ distSet G x 3 := by
    rcases neighbor_mem_distSet_two_or_three hdiam hwStarA.1 hadj_wsw' with h2 | h3
    · exfalso
      have hw'_vs : w' = vStar := (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA h2).mp hadj_wsw'
      have hvs_eq := (adj_iff_eq_mapF_of_mem_setA hdiam hwHatA hvStar2).mp (hw'_vs ▸ hadj_w'wh.symm)
      exact hvHat_ne (hwHat_map.symm.trans hvs_eq.symm)
    · exact h3
  have hw'_ne_wh : w' ≠ wHat := hadj_w'wh.ne
  have hnot_vh_w' : ¬ G.Adj vHat w' := by
    intro hadj
    have hvHatB : vHat ∈ setB G x := hwHat_map ▸ (mapF_spec hwHatA).2.2
    have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam hvHatB hw'3).mp hadj
    exact hw'_ne_wh
      ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwHatA (hm.2.symm.trans hwHat_map.symm))
  have hw'_ne_vh : w' ≠ vHat := by
    intro h
    have d3 : G.dist x w' = 3 := hw'3
    have d2 : G.dist x vHat = 2 := hvHat2
    rw [h] at d3
    omega
  have hd_w'_vh : G.dist w' vHat = 2 := by
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hw'_ne_vh (fun h ↦ hnot_vh_w' h.symm)
    have hle := dist_le (Walk.cons hadj_w'wh (Walk.cons hadj_wh_vh Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  have hw'_not_l : w' ∉ line G wStar vHat := by
    rw [mem_line_iff_dist hws_ne_vh]
    have d1 : G.dist wStar w' = 1 := dist_eq_one_iff_adj.mpr hadj_wsw'
    have d1' : G.dist w' wStar = 1 := SimpleGraph.dist_comm.trans d1
    omega
  have hd_w'_uh : G.dist w' uHat = 3 := by
    obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hw'3
    have hm : uHat ∈ G.neighborSet x := huxh
    rw [hN_u] at hm
    rcases hm with hm2 | hm3
    · exfalso
      have hw'_in_uh : w' ∈ line G wStar uHat := by
        have hws_ne_uh : wStar ≠ uHat := by
          intro h
          rw [h, SimpleGraph.dist_self] at hd_ws_uh
          omega
        rw [mem_line_iff_dist hws_ne_uh]
        right
        left
        have d1 : G.dist wStar w' = 1 := dist_eq_one_iff_adj.mpr hadj_wsw'
        have d2 : G.dist w' uHat = 2 := hm2.1
        omega
      exact hw'_not_l (hline_eq.symm ▸ hw'_in_uh)
    · exact hm3.1
  have hw'_in_whuh : w' ∈ line G wHat uHat := by
    have hwh_ne_uh : wHat ≠ uHat := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd_whuh
      omega
    rw [mem_line_iff_dist hwh_ne_uh]
    left
    have d1 : G.dist w' wHat = 1 := dist_eq_one_iff_adj.mpr hadj_w'wh
    omega
  exact not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hwHatA.1 hw'3 hw'_ne_wh.symm
    (hwuh_eq ▸ hw'_in_whuh)

end CaseR1EmptyA1

end

end Papers.arxiv_2512_12047
