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

/-!
# Section 3 General Setup and Clique Structure of $N^2(x)$ for $R_1 \neq \emptyset$

This module formalizes the general Section 3 line-repetition machinery (`Claim 3.1`
`\label{ClaimRnonemptyfunc}` and `Claim 3.2`) together with the base line counts and
clique theorem (`Claim 3.1.1`) for Subsection 3.1 ($R_1 \neq \emptyset$) of
`arXiv:2512.12047v1`.

## Main declarations

* `mapF`: canonical map $f : V \to V$ sending $w \in A(x)$ to the unique $v \in N^2(x)$
  with $\overline{xv} = \overline{xw}$.
* `claim_mapF_bijOn_and_edges`: bijectivity of $f : A(x) \to B(x)$ and edge equality
  $E(A(x), N^2(x)) = E(B(x), N^3(x)) = \{w f(w) : w \in A(x)\}$.
* `claim_linesLA2_disjoint_and_ncard`: disjointness of $L_{A_2}(x)$ from $\mathcal{L}^x_2$
  and $\mathcal{L}^x_3$, plus exact sum formula and lower bound $|L_{A_2}(x)| \ge |A_2(x)|$
  (`Claim 3.2`).
* `claim_r1_distSet_two_isClique`: $G[N^2(x)]$ is a complete graph when $x \in R_1$ and
  $A_1(x) \neq \emptyset$ (`Claim 3.1.1`).

-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

/-! ### Section 3 general setup: Claim 3.1 and Claim 3.2 -/

/-- Canonical map $f_x : V \to V$ sending $w \in A(x)$ to a vertex $v \in N^2(x)$ satisfying
$\overline{xv} = \overline{xw}$ (and returning $w$ outside $A(x)$). -/
@[expose]
noncomputable def mapF {V : Type*} (G : SimpleGraph V) (x w : V) : V := by
  classical
  exact if h : ∃ v ∈ distSet G x 2, line G x v = line G x w then h.choose else w

section Section3General

variable {V : Type*} {G : SimpleGraph V}

lemma exists_distSet_two_line_eq_of_mem_setA {x w : V} (hw : w ∈ setA G x) :
    ∃ v ∈ distSet G x 2, line G x v = line G x w := by
  rcases hw.2 with ⟨v, hv2, hline⟩
  exact ⟨v, hv2, hline⟩

/-- For $w \in A(x)$, `mapF G x w` lies in $N^2(x)$ and satisfies
$\overline{x, f(w)} = \overline{xw}$, hence belongs to $B(x)$. -/
lemma mapF_spec {x w : V} (hw : w ∈ setA G x) :
    mapF G x w ∈ distSet G x 2 ∧
      line G x (mapF G x w) = line G x w ∧
      mapF G x w ∈ setB G x := by
  classical
  have hex := exists_distSet_two_line_eq_of_mem_setA hw
  have hdef : mapF G x w = hex.choose := by simp only [mapF, hex, ↓reduceDIte]
  rw [hdef]
  obtain ⟨hv2, hline⟩ := hex.choose_spec
  exact ⟨hv2, hline, hv2, w, hw.1, hline.symm⟩

/-- Uniqueness of `mapF G x w`: if $w \in A(x)$, $v \in N^2(x)$, and
$\overline{xv} = \overline{xw}$, then $v = f(w)$. -/
lemma eq_mapF_of_line_eq (hdiam : G.diam = 3) {x w v : V}
    (hw : w ∈ setA G x) (hv : v ∈ distSet G x 2) (hline : line G x v = line G x w) :
    v = mapF G x w := by
  obtain ⟨hf2, hf_line, -⟩ := mapF_spec hw
  exact injOn_line_distSet hdiam x (Or.inl rfl) hv hf2 (hline.trans hf_line.symm)

/-- `mapF G x` maps $A(x)$ bijectively onto $B(x)$. -/
theorem mapF_bijOn_setA_setB (hdiam : G.diam = 3) (x : V) :
    Set.BijOn (mapF G x) (setA G x) (setB G x) := by
  refine ⟨fun w hw ↦ (mapF_spec hw).2.2, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨-, hl1, -⟩ := mapF_spec hw₁
    obtain ⟨-, hl2, -⟩ := mapF_spec hw₂
    have hline : line G x w₁ = line G x w₂ :=
      hl1.symm.trans ((congr_arg (line G x) heq).trans hl2)
    exact injOn_line_distSet hdiam x (Or.inr rfl) hw₁.1 hw₂.1 hline
  · intro v hv
    rcases hv with ⟨hv2, w, hw3, hvw⟩
    have hwA : w ∈ setA G x := ⟨hw3, v, hv2, hvw.symm⟩
    exact ⟨w, hwA, (eq_mapF_of_line_eq hdiam hwA hv2 hvw.symm).symm⟩

/-- `mapF G x` restricts to a bijection from $A_1(x)$ onto $B_1(x)$. -/
theorem mapF_bijOn_setA1_setB1 (hdiam : G.diam = 3) (x : V) :
    Set.BijOn (mapF G x) (setA1 G x) (setB1 G x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw1
    have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw1).1
    obtain ⟨hf2, hf_line, -⟩ := mapF_spec hwA
    exact ⟨hf2, w, hw1, hf_line⟩
  · exact (mapF_bijOn_setA_setB hdiam x).injOn.mono
      (fun _ hw ↦ ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1)
  · rintro v ⟨hv2, w, hw1, hline⟩
    have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw1).1
    exact ⟨w, hw1, (eq_mapF_of_line_eq hdiam hwA hv2 hline).symm⟩

/-- `mapF G x` restricts to a bijection from $A_2(x)$ onto $B_2(x)$. -/
theorem mapF_bijOn_setA2_setB2 (hdiam : G.diam = 3) (x : V) :
    Set.BijOn (mapF G x) (setA2 G x) (setB2 G x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw2
    obtain ⟨hf2, hf_line, -⟩ := mapF_spec hw2.1
    exact ⟨hf2, w, hw2, hf_line⟩
  · exact (mapF_bijOn_setA_setB hdiam x).injOn.mono Set.sdiff_subset
  · rintro v ⟨hv2, w, hw2, hline⟩
    exact ⟨w, hw2, (eq_mapF_of_line_eq hdiam hw2.1 hv2 hline).symm⟩

/-- For $w \in A(x)$ and $v \in N^2(x)$, $w$ and $v$ are adjacent iff $v = f(w)$. -/
lemma adj_iff_eq_mapF_of_mem_setA (hdiam : G.diam = 3) {x w v : V}
    (hw : w ∈ setA G x) (hv : v ∈ distSet G x 2) :
    G.Adj w v ↔ v = mapF G x w := by
  obtain ⟨hf2, hf_line, -⟩ := mapF_spec hw
  constructor
  · intro hadj
    have hxw : G.dist x w = 3 := hw.1
    have hxv : G.dist x v = 2 := hv
    have hvw : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have hwx_ne : x ≠ w := by
      intro h
      rw [h, SimpleGraph.dist_self] at hxw
      omega
    have hv_in : v ∈ line G x w := by
      rw [mem_line_iff_dist hwx_ne]
      exact Or.inr (Or.inl (by omega))
    have hv_inter : v ∈ line G x (mapF G x w) ∩ distSet G x 2 := by
      rw [hf_line]
      exact ⟨hv_in, hv⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hf2] at hv_inter
    exact hv_inter
  · rintro rfl
    have hf_in : mapF G x w ∈ line G x w := by
      rw [← hf_line]
      exact right_mem_line x (mapF G x w)
    rw [line_eq_of_dist_eq_three hdiam hw.1] at hf_in
    have hxw : G.dist x w = 3 := hw.1
    have hxf : G.dist x (mapF G x w) = 2 := hf2
    rcases hf_in with (heq | heq) | hbet
    · rw [heq, SimpleGraph.dist_self] at hxf
      omega
    · rw [heq] at hxf
      omega
    · have hsum := hbet.2.2.2
      have hfw : G.dist w (mapF G x w) = 1 := by
        have hc : G.dist (mapF G x w) w = G.dist w (mapF G x w) := SimpleGraph.dist_comm
        omega
      exact dist_eq_one_iff_adj.mp hfw

/-- Dual edge characterization: for $v \in B(x)$ and $w \in N^3(x)$, $v$ and $w$ are
adjacent iff $w \in A(x)$ and $v = f(w)$. -/
lemma adj_iff_mem_setA_and_mapF_of_mem_setB (hdiam : G.diam = 3) {x v w : V}
    (hv : v ∈ setB G x) (hw : w ∈ distSet G x 3) :
    G.Adj v w ↔ w ∈ setA G x ∧ v = mapF G x w := by
  obtain ⟨w₀, hw₀A, rfl⟩ := (mapF_bijOn_setA_setB hdiam x).surjOn hv
  obtain ⟨hf2, hf_line, -⟩ := mapF_spec hw₀A
  constructor
  · intro hadj
    have hxv : G.dist x (mapF G x w₀) = 2 := hf2
    have hxw : G.dist x w = 3 := hw
    have hvw : G.dist (mapF G x w₀) w = 1 := dist_eq_one_iff_adj.mpr hadj
    have hxv_ne : x ≠ mapF G x w₀ := by
      intro h
      rw [← h, SimpleGraph.dist_self] at hxv
      omega
    have hw_in : w ∈ line G x (mapF G x w₀) := by
      rw [mem_line_iff_dist hxv_ne]
      exact Or.inr (Or.inr (by omega))
    have hw_inter : w ∈ line G x w₀ ∩ distSet G x 3 := by
      rw [← hf_line]
      exact ⟨hw_in, hw⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hw₀A.1] at hw_inter
    subst hw_inter
    exact ⟨hw₀A, rfl⟩
  · rintro ⟨hwA, heq⟩
    exact ((adj_iff_eq_mapF_of_mem_setA hdiam hwA hf2).mpr heq).symm

/-- For every vertex $x$ in a graph of diameter 3, $f : A(x) \to B(x)$ is bijective and
$E(A(x), N^2(x)) = E(B(x), N^3(x)) = \{w f(w) : w \in A(x)\}$. -/
theorem claim_mapF_bijOn_and_edges (hdiam : G.diam = 3) (x : V) :
    Set.BijOn (mapF G x) (setA G x) (setB G x) ∧
      {e : Sym2 V | ∃ w ∈ setA G x, ∃ v ∈ distSet G x 2, G.Adj w v ∧ e = s(w, v)} =
        (fun w ↦ s(w, mapF G x w)) '' setA G x ∧
      {e : Sym2 V | ∃ v ∈ setB G x, ∃ w ∈ distSet G x 3, G.Adj v w ∧ e = s(w, v)} =
        (fun w ↦ s(w, mapF G x w)) '' setA G x := by
  refine ⟨mapF_bijOn_setA_setB hdiam x, ?_, ?_⟩
  · ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w, hwA, v, hv2, hadj, rfl⟩
      have hv := (adj_iff_eq_mapF_of_mem_setA hdiam hwA hv2).mp hadj
      exact ⟨w, hwA, hv ▸ rfl⟩
    · rintro ⟨w, hwA, rfl⟩
      exact ⟨w, hwA, mapF G x w, (mapF_spec hwA).1,
        (adj_iff_eq_mapF_of_mem_setA hdiam hwA (mapF_spec hwA).1).mpr rfl, rfl⟩
  · ext e
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hvB, w, hw3, hadj, rfl⟩
      obtain ⟨hwA, rfl⟩ := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam hvB hw3).mp hadj
      exact ⟨w, hwA, rfl⟩
    · rintro ⟨w, hwA, rfl⟩
      exact ⟨mapF G x w, (mapF_spec hwA).2.2, w, hwA.1,
        ((adj_iff_eq_mapF_of_mem_setA hdiam hwA (mapF_spec hwA).1).mpr rfl).symm, rfl⟩

/-- Every vertex $w \in N^3(x)$ has at least one neighbor in $N^2(x)$ and at least one
vertex in $N^2(w) \cap N(x)$. -/
lemma nonempty_inter_of_mem_distSet_three (hdiam : G.diam = 3) {x w : V}
    (hw : w ∈ distSet G x 3) :
    (G.neighborSet w ∩ distSet G x 2).Nonempty ∧
      (distSet G w 2 ∩ G.neighborSet x).Nonempty := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x w
  rw [mem_distSet_iff] at hw
  have hlen3 : p.length = 3 := hp.trans hw
  cases p with
  | nil => simp at hlen3
  | @cons _ u _ hadj_xu q1 =>
    cases q1 with
    | nil => simp at hlen3
    | @cons _ v _ hadj_uv q2 =>
      cases q2 with
      | nil => simp at hlen3
      | @cons _ _ _ hadj_vw' q3 =>
        cases q3 with
        | nil =>
          have hdv_le : G.dist x v ≤ 2 :=
            dist_le (Walk.cons hadj_xu (Walk.cons hadj_uv Walk.nil))
          have htri_xv : G.dist x w ≤ G.dist x v + G.dist v w := hconn.dist_triangle
          have hdvw : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_vw'
          have hdv : G.dist x v = 2 := by omega
          have hwu_le : G.dist w u ≤ 2 :=
            dist_le (Walk.cons hadj_vw'.symm (Walk.cons hadj_uv.symm Walk.nil))
          have htri_xu : G.dist x w ≤ G.dist x u + G.dist u w := hconn.dist_triangle
          have hdxu : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
          have hduw : G.dist u w = G.dist w u := SimpleGraph.dist_comm
          have hwu : G.dist w u = 2 := by omega
          exact ⟨⟨v, hadj_vw'.symm, hdv⟩, ⟨u, hwu, hadj_xu⟩⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen3
          omega

/-- Every neighbor of $w \in N^3(x)$ lies in $N^2(x) \cup N^3(x)$. -/
lemma neighbor_mem_distSet_two_or_three (hdiam : G.diam = 3) {x w z : V}
    (hw : w ∈ distSet G x 3) (hadj : G.Adj w z) :
    z ∈ distSet G x 2 ∨ z ∈ distSet G x 3 := by
  have hconn := connected_of_diam_eq_three hdiam
  have htri : G.dist x w ≤ G.dist x z + G.dist z w := hconn.dist_triangle
  have hdzw : G.dist z w = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  have hle : G.dist x z ≤ 3 := dist_le_three_of_diam_eq_three hdiam x z
  have hxw : G.dist x w = 3 := hw
  simp only [mem_distSet_iff]
  omega

/-- For $w \in A(x)$ and $u \in N^2(w) \cap N(x)$, we have $f(w) u \in E$,
$f(w) \in \overline{wu}$, and $x \in \overline{wu}$. -/
lemma adj_mapF_and_mem_line_of_mem_setA (hdiam : G.diam = 3) {x w u : V}
    (hw : w ∈ setA G x) (hu : u ∈ distSet G w 2 ∩ G.neighborSet x) :
    G.Adj (mapF G x w) u ∧ mapF G x w ∈ line G w u ∧ x ∈ line G w u := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w u
  have hwu : G.dist w u = 2 := hu.1
  have hlen2 : q.length = 2 := hq.trans hwu
  have hadj_fu : G.Adj (mapF G x w) u := by
    cases q with
    | nil => simp at hlen2
    | @cons _ z _ hadj_wz q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ u' _ hadj_zu q2 =>
        cases q2 with
        | nil =>
          have hdz_le : G.dist x z ≤ 2 :=
            dist_le (Walk.cons hu.2 (Walk.cons hadj_zu.symm Walk.nil))
          have htri : G.dist x w ≤ G.dist x z + G.dist z w := hconn.dist_triangle
          have hdzw : G.dist z w = 1 := dist_eq_one_iff_adj.mpr hadj_wz.symm
          have hxw : G.dist x w = 3 := hw.1
          have hz2 : z ∈ distSet G x 2 := by
            rw [mem_distSet_iff]
            omega
          have hz_eq := (adj_iff_eq_mapF_of_mem_setA hdiam hw hz2).mp hadj_wz
          exact hz_eq ▸ hadj_zu
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hwu_ne : w ≠ u := by
    intro h
    rw [h, SimpleGraph.dist_self] at hwu
    omega
  have hadj_wf : G.Adj w (mapF G x w) :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hw (mapF_spec hw).1).mpr rfl
  have hf_in : mapF G x w ∈ line G w u := by
    rw [mem_line_iff_dist hwu_ne]
    right
    left
    have h1 : G.dist w (mapF G x w) = 1 := dist_eq_one_iff_adj.mpr hadj_wf
    have h2 : G.dist (mapF G x w) u = 1 := dist_eq_one_iff_adj.mpr hadj_fu
    omega
  have hx_in : x ∈ line G w u := by
    rw [mem_line_iff_dist hwu_ne]
    right
    right
    have hwx : G.dist w x = 3 := SimpleGraph.dist_comm.trans hw.1
    have hux : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hu.2.symm
    omega
  exact ⟨hadj_fu, hf_in, hx_in⟩

/-- Every line in $L_{A_2}(x)$ belongs to `graphLines G` and contains $x$. -/
lemma mem_graphLines_and_mem_of_mem_linesLA2 (hdiam : G.diam = 3) {x : V} {l : Set V}
    (hl : l ∈ linesLA2 G x) :
    l ∈ graphLines G ∧ x ∈ l := by
  rcases hl with ⟨w, hw2, u, hu, rfl⟩
  have hwu : G.dist w u = 2 := hu.1
  have hne : w ≠ u := by
    intro h
    rw [h, SimpleGraph.dist_self] at hwu
    omega
  exact ⟨line_mem_graphLines hne, (adj_mapF_and_mem_line_of_mem_setA hdiam hw2.1 hu).2.2⟩

/-- Exact cardinality of $\mathcal{L}^x_2 \cup \mathcal{L}^x_3$:
$|\mathcal{L}^x_2 \cup \mathcal{L}^x_3| + |A(x)| = |N^2(x)| + |N^3(x)|$. -/
lemma ncard_union_linesAtDist_two_three [Finite V] (hdiam : G.diam = 3) (x : V) :
    (linesAtDist G x 2 ∪ linesAtDist G x 3).ncard + (setA G x).ncard =
      (distSet G x 2).ncard + (distSet G x 3).ncard := by
  have hinter : linesAtDist G x 2 ∩ linesAtDist G x 3 = (fun w ↦ line G x w) '' setA G x := by
    ext l
    simp only [Set.mem_inter_iff, linesAtDist_def, Set.mem_image]
    constructor
    · rintro ⟨hl2, w, hw3, rfl⟩
      exact ⟨w, ⟨hw3, hl2⟩, rfl⟩
    · rintro ⟨w, ⟨hw3, hl2⟩, rfl⟩
      exact ⟨hl2, w, hw3, rfl⟩
  have hunion := Set.ncard_union_add_ncard_inter (linesAtDist G x 2) (linesAtDist G x 3)
  have hsubA : setA G x ⊆ distSet G x 3 := fun _ hw ↦ hw.1
  rw [hinter, ncard_image_line_of_subset_distSet hdiam (Or.inr rfl) hsubA,
    ncard_linesAtDist_eq hdiam x (Or.inl rfl),
    ncard_linesAtDist_eq hdiam x (Or.inr rfl)] at hunion
  exact hunion

/-- Partition cardinality $|A(x)| = |A_1(x)| + |A_2(x)|$. -/
lemma ncard_setA_eq_add [Finite V] (hdiam : G.diam = 3) (x : V) :
    (setA G x).ncard = (setA1 G x).ncard + (setA2 G x).ncard := by
  have hsub : setA1 G x ⊆ setA G x :=
    fun _ hw ↦ ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1
  have hunion : setA1 G x ∪ setA2 G x = setA G x := Set.union_sdiff_cancel hsub
  have hdisj : Disjoint (setA1 G x) (setA2 G x) := disjoint_sdiff_self_right
  rw [← hunion, Set.ncard_union_eq hdisj]

/-- For every vertex $x$ in a finite graph of diameter 3, $L_{A_2}(x)$ is disjoint from
$\mathcal{L}^x_2$ and $\mathcal{L}^x_3$, and
$|L_{A_2}(x)| = \sum_{w \in A_2(x)} |N^2(w) \cap N(x)| \ge |A_2(x)|$. -/
theorem claim_linesLA2_disjoint_and_ncard [Finite V] (hdiam : G.diam = 3) (x : V) :
    Disjoint (linesLA2 G x) (linesAtDist G x 2) ∧
      Disjoint (linesLA2 G x) (linesAtDist G x 3) ∧
      (linesLA2 G x).ncard =
        ∑ w ∈ (Set.toFinite (setA2 G x)).toFinset,
          (distSet G w 2 ∩ G.neighborSet x).ncard ∧
      (setA2 G x).ncard ≤ (linesLA2 G x).ncard := by
  classical
  let _ := Fintype.ofFinite V
  have hconn := connected_of_diam_eq_three hdiam
  have hdisj2 : Disjoint (linesLA2 G x) (linesAtDist G x 2) := by
    rw [Set.disjoint_left]
    rintro l ⟨w, hw2, u, hu, rfl⟩ ⟨v', hv'2, hv'_eq⟩
    dsimp only at hv'_eq
    obtain ⟨hf2, hf_line, -⟩ := mapF_spec hw2.1
    have hf_in_wu : mapF G x w ∈ line G w u :=
      (adj_mapF_and_mem_line_of_mem_setA hdiam hw2.1 hu).2.1
    have hf_inter : mapF G x w ∈ line G x v' ∩ distSet G x 2 := by
      rw [hv'_eq]
      exact ⟨hf_in_wu, hf2⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv'2] at hf_inter
    subst hf_inter
    have hline_eq : line G w u = line G x w := hv'_eq.symm.trans hf_line
    exact hw2.2 ((mem_setA1_iff_exists_neighbor hdiam).mpr ⟨hw2.1, u, hu.2, hline_eq⟩)
  have hdisj3 : Disjoint (linesLA2 G x) (linesAtDist G x 3) := by
    rw [Set.disjoint_left]
    rintro l ⟨w, hw2, u, hu, rfl⟩ ⟨w', hw'3, hw'_eq⟩
    dsimp only at hw'_eq
    have hw_inter : w ∈ line G x w' ∩ distSet G x 3 := by
      rw [hw'_eq]
      exact ⟨left_mem_line w u, hw2.1.1⟩
    rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hw'3] at hw_inter
    subst hw_inter
    exact hw2.2 ((mem_setA1_iff_exists_neighbor hdiam).mpr ⟨hw2.1, u, hu.2, hw'_eq.symm⟩)
  let PairT := Sigma (fun w : setA2 G x ↦ (distSet G w.1 2 ∩ G.neighborSet x : Set V))
  let φ : PairT → Set V := fun p ↦ line G p.1.1 p.2.1
  have hrange : Set.range φ = linesLA2 G x := by
    ext l
    simp only [Set.mem_range, linesLA2_def, Set.mem_ofPred_eq, PairT, φ]
    constructor
    · rintro ⟨⟨⟨w, hw2⟩, ⟨u, hu⟩⟩, rfl⟩
      exact ⟨w, hw2, u, hu, rfl⟩
    · rintro ⟨w, hw2, u, hu, rfl⟩
      exact ⟨⟨⟨w, hw2⟩, ⟨u, hu⟩⟩, rfl⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨w, hw2⟩, ⟨u, hu⟩⟩ ⟨⟨w', hw'2⟩, ⟨u', hu'⟩⟩ heq
    dsimp [φ] at heq
    by_cases hww : w = w'
    · subst hww
      have hu_eq : u = u' :=
        injOn_line_distSet hdiam w (Or.inl rfl) hu.1 hu'.1 heq
      subst hu_eq
      rfl
    · exfalso
      have htri : G.dist x w' ≤ G.dist x u + G.dist u w' := hconn.dist_triangle
      have hdxu : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hu.2
      have hxw' : G.dist x w' = 3 := hw'2.1.1
      have hle : G.dist w' u ≤ 3 := dist_le_three_of_diam_eq_three hdiam w' u
      have hc : G.dist u w' = G.dist w' u := SimpleGraph.dist_comm
      rcases (by omega : G.dist w' u = 2 ∨ G.dist w' u = 3) with hd2 | hd3
      · have hw_u2 : w ∈ distSet G u 2 := SimpleGraph.dist_comm.trans hu.1
        have hw'_u2 : w' ∈ distSet G u 2 := SimpleGraph.dist_comm.trans hd2
        have hnot : w' ∉ line G u w :=
          not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hw_u2 hw'_u2 hww
        rw [line_comm u w, heq] at hnot
        exact hnot (left_mem_line w' u')
      · let v' := mapF G x w'
        have hv'_in : v' ∈ line G w' u' :=
          (adj_mapF_and_mem_line_of_mem_setA hdiam hw'2.1 hu').2.1
        have hadj_w'v' : G.Adj w' v' :=
          (adj_iff_eq_mapF_of_mem_setA hdiam hw'2.1 (mapF_spec hw'2.1).1).mpr rfl
        have hnot_wv' : ¬ G.Adj w v' := by
          intro hadj_wv'
          have hv'_eq : v' = mapF G x w :=
            (adj_iff_eq_mapF_of_mem_setA hdiam hw2.1 (mapF_spec hw'2.1).1).mp hadj_wv'
          exact hww ((mapF_bijOn_setA_setB hdiam x).injOn hw2.1 hw'2.1 hv'_eq.symm)
        have hnot_uv' : ¬ G.Adj u v' := by
          intro hadj_uv'
          have hle2 : G.dist w' u ≤ 2 :=
            dist_le (Walk.cons hadj_w'v' (Walk.cons hadj_uv'.symm Walk.nil))
          omega
        have hnot_wu : ¬ G.Adj w u := by
          intro hadj_wu
          have h1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hadj_wu
          have h2 : G.dist w u = 2 := hu.1
          omega
        have hindep : G.IsIndepSet ({w, u, v'} : Set V) := by
          intro a ha b hb hab
          rcases ha with rfl | rfl | rfl
          · rcases hb with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact hnot_wu
            · exact hnot_wv'
          · rcases hb with rfl | rfl | rfl
            · exact fun h ↦ hnot_wu h.symm
            · exact absurd rfl hab
            · exact hnot_uv'
          · rcases hb with rfl | rfl | rfl
            · exact fun h ↦ hnot_wv' h.symm
            · exact fun h ↦ hnot_uv' h.symm
            · exact absurd rfl hab
        have hwu_ne : w ≠ u := by
          intro h
          have h2 : G.dist w u = 2 := hu.1
          rw [h, SimpleGraph.dist_self] at h2
          omega
        have hinter := line_inter_eq_pair_of_isIndepSet_or_isClique hdiam (Or.inl hindep)
          (Set.mem_insert w _) (Set.mem_insert_of_mem w (Set.mem_insert u _)) hwu_ne
        have hv'_mem : v' ∈ line G w u ∩ ({w, u, v'} : Set V) := by
          rw [heq]
          exact ⟨hv'_in,
            Set.mem_insert_of_mem w (Set.mem_insert_of_mem u (Set.mem_singleton v'))⟩
        rw [hinter] at hv'_mem
        have hxv' : G.dist x v' = 2 := (mapF_spec hw'2.1).1
        rcases hv'_mem with h_eq | h_eq
        · have hxw : G.dist x w = 3 := hw2.1.1
          rw [h_eq] at hxv'
          omega
        · rw [h_eq] at hxv'
          omega
  have hncard_range :
      (linesLA2 G x).ncard =
        ∑ w ∈ (Set.toFinite (setA2 G x)).toFinset,
          (distSet G w 2 ∩ G.neighborSet x).ncard := by
    rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hsum_subtype :
        (∑ a : setA2 G x, Fintype.card (distSet G a.1 2 ∩ G.neighborSet x : Set V)) =
          ∑ w ∈ (Set.toFinite (setA2 G x)).toFinset,
            (distSet G w 2 ∩ G.neighborSet x).ncard := by
      have heq_f : ∀ w : V,
          Fintype.card (distSet G w 2 ∩ G.neighborSet x : Set V) =
            (distSet G w 2 ∩ G.neighborSet x).ncard := by
        intro w
        rw [← Nat.card_eq_fintype_card]
        exact (Set.ncard_def _).symm
      simp_rw [heq_f]
      let eSub : setA2 G x ≃ (Set.toFinite (setA2 G x)).toFinset :=
        { toFun := fun a ↦ ⟨a.1, (Set.Finite.mem_toFinset _).mpr a.2⟩
          invFun := fun a ↦ ⟨a.1, (Set.Finite.mem_toFinset _).mp a.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv eSub (fun a : setA2 G x ↦
        (distSet G a.1 2 ∩ G.neighborSet x).ncard)
        (fun a : (Set.toFinite (setA2 G x)).toFinset ↦
        (distSet G a.1 2 ∩ G.neighborSet x).ncard) (fun _ ↦ rfl)]
      exact Finset.sum_coe_sort (Set.toFinite (setA2 G x)).toFinset
        (fun w ↦ (distSet G w 2 ∩ G.neighborSet x).ncard)
    exact hsum_subtype
  have hge : (setA2 G x).ncard ≤ (linesLA2 G x).ncard := by
    rw [hncard_range]
    have hcard_finset : (setA2 G x).ncard = (Set.toFinite (setA2 G x)).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hcard_finset, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun w hw ↦ ?_)
    have hwA2 : w ∈ setA2 G x := (Set.Finite.mem_toFinset _).mp hw
    have hne := (nonempty_inter_of_mem_distSet_three hdiam hwA2.1.1).2
    exact (Set.ncard_pos (Set.toFinite _)).mpr hne
  exact ⟨hdisj2, hdisj3, hncard_range, hge⟩

end Section3General

/-! ### Subsection 3.1 base counts and Claim 3.1.1 ($G[N^2(x)]$ is complete) -/

section CaseR1Clique

variable {V : Type*} {G : SimpleGraph V}

/-- When $N(x) = \{u\}$, every vertex $z \neq x$ satisfies $d(x, z) = 1 + d(u, z)$, and
$\overline{xu} = V$. -/
lemma dist_eq_one_add_and_line_univ_of_neighborSet_singleton (hdiam : G.diam = 3)
    {x u : V} (hu : G.neighborSet x = {u}) :
    (∀ z : V, z ≠ x → G.dist x z = 1 + G.dist u z) ∧ line G x u = Set.univ := by
  have hconn := connected_of_diam_eq_three hdiam
  have hadj_xu : G.Adj x u := by
    have hmem : u ∈ G.neighborSet x := by simp [hu]
    exact hmem
  have hdxu : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
  have hdist : ∀ z : V, z ≠ x → G.dist x z = 1 + G.dist u z := by
    intro z hzx
    have hle : G.dist x z ≤ 1 + G.dist u z := by
      have htri : G.dist x z ≤ G.dist x u + G.dist u z := hconn.dist_triangle
      omega
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x z
    cases p with
    | nil => exact absurd rfl hzx
    | @cons _ u' _ hadj_xu' q =>
      have hu'_mem : u' ∈ G.neighborSet x := hadj_xu'
      rw [hu, Set.mem_singleton_iff] at hu'_mem
      have hq_le : G.dist u z ≤ q.length := hu'_mem ▸ dist_le q
      simp only [Walk.length_cons] at hp
      omega
  refine ⟨hdist, ?_⟩
  ext z
  simp only [Set.mem_univ, iff_true]
  by_cases hzx : z = x
  · subst hzx
    exact left_mem_line z u
  · by_cases hzu : z = u
    · subst hzu
      exact right_mem_line x z
    · rw [mem_line_iff_dist hadj_xu.ne]
      right
      right
      have hd := hdist z hzx
      omega

/-- Auxiliary line family
$L^*(x, w^*) = \{\overline{w^* v} : v \in N^2(x) \setminus \{f(w^*)\}\}$. -/
@[expose]
noncomputable def linesLStar (G : SimpleGraph V) (x wStar : V) : Set (Set V) :=
  (fun v ↦ line G wStar v) '' (distSet G x 2 \ {mapF G x wStar})

lemma linesLStar_def (G : SimpleGraph V) (x wStar : V) :
    linesLStar G x wStar = (fun v ↦ line G wStar v) '' (distSet G x 2 \ {mapF G x wStar}) :=
  rfl

/-- Properties of $L^*(x, w^*)$ when $x \in R_1$ and $w^* \in A(x)$: every line in
$L^*(x, w^*)$ misses $x$, and $|L^*(x, w^*)| = |N^2(x)| - 1$. -/
lemma linesLStar_props [Finite V] (hdiam : G.diam = 3) {x u wStar : V}
    (hu : G.neighborSet x = {u}) (hwStar : wStar ∈ setA G x) :
    (∀ l ∈ linesLStar G x wStar, l ∈ graphLines G ∧ x ∉ l) ∧
      (linesLStar G x wStar).ncard + 1 = (distSet G x 2).ncard := by
  obtain ⟨hdist_u, -⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  have hwx_ne : wStar ≠ x := by
    intro h
    have h3 : G.dist x wStar = 3 := hwStar.1
    rw [h, SimpleGraph.dist_self] at h3
    omega
  have hduw : G.dist u wStar = 2 := by
    have hd := hdist_u wStar hwx_ne
    have h3 : G.dist x wStar = 3 := hwStar.1
    omega
  have hdwu : G.dist wStar u = 2 := SimpleGraph.dist_comm.trans hduw
  have hv_props : ∀ v ∈ distSet G x 2 \ {mapF G x wStar},
      wStar ≠ v ∧ x ∉ line G wStar v ∧
        (G.dist wStar v = 2 ∨ G.dist wStar v = 3) ∧
        (u ∈ line G wStar v ↔ G.dist wStar v = 3) := by
    rintro v ⟨hv2, hv_ne⟩
    have hnot_adj : ¬ G.Adj wStar v :=
      fun hadj ↦ hv_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwStar hv2).mp hadj)
    have hconn := connected_of_diam_eq_three hdiam
    have hwv_ne : wStar ≠ v := by
      intro h
      have h3 : G.dist x wStar = 3 := hwStar.1
      have h2 : G.dist x v = 2 := hv2
      rw [h] at h3
      omega
    have hge2 : 2 ≤ G.dist wStar v := hconn.one_lt_dist_of_ne_of_not_adj hwv_ne hnot_adj
    have hle3 : G.dist wStar v ≤ 3 := dist_le_three_of_diam_eq_three hdiam wStar v
    have hd_cases : G.dist wStar v = 2 ∨ G.dist wStar v = 3 := by omega
    have hx_not : x ∉ line G wStar v := by
      rw [mem_line_iff_dist hwv_ne]
      have h1 : G.dist x wStar = 3 := hwStar.1
      have h2 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans h1
      have h3 : G.dist x v = 2 := hv2
      have h4 : G.dist v wStar = G.dist wStar v := SimpleGraph.dist_comm
      have h5 : G.dist v x = 2 := SimpleGraph.dist_comm.trans h3
      rintro (ha | hb | hc)
      · omega
      · omega
      · omega
    have hvx_ne : v ≠ x := by
      intro h
      have h2 : G.dist x v = 2 := hv2
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hduv : G.dist u v = 1 := by
      have hd := hdist_u v hvx_ne
      have h2 : G.dist x v = 2 := hv2
      omega
    have hu_iff : u ∈ line G wStar v ↔ G.dist wStar v = 3 := by
      rw [mem_line_iff_dist hwv_ne]
      have hvu : G.dist v u = 1 := SimpleGraph.dist_comm.trans hduv
      constructor
      · rintro (ha | hb | hc)
        · omega
        · omega
        · omega
      · intro hd3
        exact Or.inr (Or.inl (by omega))
    exact ⟨hwv_ne, hx_not, hd_cases, hu_iff⟩
  refine ⟨?_, ?_⟩
  · rintro l ⟨v, hv, rfl⟩
    obtain ⟨hwv_ne, hx_not, -, -⟩ := hv_props v hv
    exact ⟨line_mem_graphLines hwv_ne, hx_not⟩
  · have hinj : Set.InjOn (fun v ↦ line G wStar v) (distSet G x 2 \ {mapF G x wStar}) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      obtain ⟨-, -, hd1, hu1⟩ := hv_props v₁ hv₁
      obtain ⟨-, -, hd2, hu2⟩ := hv_props v₂ hv₂
      have hu_iff : u ∈ line G wStar v₁ ↔ u ∈ line G wStar v₂ := by rw [heq]
      have hd_eq : G.dist wStar v₁ = G.dist wStar v₂ := by
        rcases hd1 with h2 | h3
        · rcases hd2 with h2' | h3'
          · exact h2.trans h2'.symm
          · exfalso
            have hin : u ∈ line G wStar v₁ := hu_iff.mpr (hu2.mpr h3')
            have h3_1 := hu1.mp hin
            omega
        · rcases hd2 with h2' | h3'
          · exfalso
            have hin : u ∈ line G wStar v₂ := hu_iff.mp (hu1.mpr h3)
            have h3_2 := hu2.mp hin
            omega
          · exact h3.trans h3'.symm
      have hwv1 : v₁ ∈ distSet G wStar (G.dist wStar v₁) := rfl
      have hwv2 : v₂ ∈ distSet G wStar (G.dist wStar v₁) := hd_eq.symm
      exact injOn_line_distSet hdiam wStar hd1 hwv1 hwv2 heq
    rw [linesLStar, hinj.ncard_image]
    exact Set.ncard_sdiff_singleton_add_one (mapF_spec hwStar).1

/-- Combined four-family line set
$\mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_2}(x) \cup L^*(x, w^*)$ and its exact
cardinality $|V| - 3 + |N^2(x)| - |A_1(x)|$ when $x \in R_1$. -/
lemma r1_base_lines_ncard [Fintype V] (hdiam : G.diam = 3) {x u wStar : V}
    (hu : G.neighborSet x = {u}) (hwStar : wStar ∈ setA G x) :
    let S := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesLStar G x wStar
    S ⊆ graphLines G ∧
      S.ncard + 3 + (setA1 G x).ncard = Fintype.card V + (distSet G x 2).ncard := by
  intro S
  obtain ⟨hdist_u, -⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  obtain ⟨hd_la2_2, hd_la2_3, hncard_la2, -⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  obtain ⟨hlstar_mem, hlstar_card⟩ := linesLStar_props hdiam hu hwStar
  have hla2_eq : (linesLA2 G x).ncard = (setA2 G x).ncard := by
    rw [hncard_la2]
    have hcard_f : (setA2 G x).ncard = (Set.toFinite (setA2 G x)).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hcard_f, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun w hw ↦ ?_)
    have hwA2 : w ∈ setA2 G x := (Set.Finite.mem_toFinset _).mp hw
    have h_inter : distSet G w 2 ∩ G.neighborSet x = {u} := by
      ext z
      simp only [Set.mem_inter_iff, hu, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.2, ?_⟩
      intro hzu
      rw [hzu]
      refine ⟨?_, rfl⟩
      rw [mem_distSet_iff]
      have hwx_ne : w ≠ x := by
        intro h
        have h3 : G.dist x w = 3 := hwA2.1.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hd := hdist_u w hwx_ne
      have h3 : G.dist x w = 3 := hwA2.1.1
      have hc : G.dist w u = G.dist u w := SimpleGraph.dist_comm
      omega
    rw [h_inter, Set.ncard_singleton]
  have hsub : S ⊆ graphLines G := by
    intro l hl
    rcases hl with ((hl2 | hl3) | hla2) | hlstar
    · exact linesAtDist_subset_graphLines x (by omega) hl2
    · exact linesAtDist_subset_graphLines x (by omega) hl3
    · exact (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).1
    · exact (hlstar_mem l hlstar).1
  have hdisj_la2 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3) (linesLA2 G x) :=
    Disjoint.union_left hd_la2_2.symm hd_la2_3.symm
  have hdisj_lstar :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x)
        (linesLStar G x wStar) := by
    rw [Set.disjoint_left]
    intro l hl hlstar
    have hx_not := (hlstar_mem l hlstar).2
    have hx_in : x ∈ l := by
      rcases hl with (⟨v, -, rfl⟩ | ⟨w, -, rfl⟩) | hla2
      · exact left_mem_line x v
      · exact left_mem_line x w
      · exact (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    exact hx_not hx_in
  have hc_S :
      S.ncard =
        (linesAtDist G x 2 ∪ linesAtDist G x 3).ncard + (setA2 G x).ncard +
          (linesLStar G x wStar).ncard := by
    dsimp [S]
    rw [Set.ncard_union_eq hdisj_lstar, Set.ncard_union_eq hdisj_la2, hla2_eq]
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hcard_N1 : (G.neighborSet x).ncard = 1 := by rw [hu, Set.ncard_singleton]
  have hunion23 := ncard_union_linesAtDist_two_three hdiam x
  have hA_part := ncard_setA_eq_add hdiam x
  refine ⟨hsub, ?_⟩
  omega

/-- For $x \in R_1$, $w \in A_1(x)$, and $v \in N^2(x) \setminus \{f(w)\}$, we have
$d(w, v) = 2$. -/
lemma dist_eq_two_of_mem_setA1_of_ne_mapF (hdiam : G.diam = 3) {x u w v : V}
    (hu : G.neighborSet x = {u}) (hw : w ∈ setA1 G x)
    (hv : v ∈ distSet G x 2) (hv_ne : v ≠ mapF G x w) :
    G.dist w v = 2 := by
  obtain ⟨hdist_u, -⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  obtain ⟨hwA, u', hu'_mem, hwu_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hw
  rw [hu, Set.mem_singleton_iff] at hu'_mem
  rw [hu'_mem] at hwu_eq
  have hnot_adj : ¬ G.Adj w v :=
    fun hadj ↦ hv_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwA hv).mp hadj)
  have hwv_ne : w ≠ v := by
    intro h
    have h3 : G.dist x w = 3 := hwA.1
    have h2 : G.dist x v = 2 := hv
    rw [h] at h3
    omega
  have hconn := connected_of_diam_eq_three hdiam
  have hge2 : 2 ≤ G.dist w v := hconn.one_lt_dist_of_ne_of_not_adj hwv_ne hnot_adj
  have hle3 : G.dist w v ≤ 3 := dist_le_three_of_diam_eq_three hdiam w v
  by_contra hne2
  have hd3 : G.dist w v = 3 := by omega
  have hwx_ne : w ≠ x := by
    intro h
    have h3 : G.dist x w = 3 := hwA.1
    rw [h, SimpleGraph.dist_self] at h3
    omega
  have hvx_ne : v ≠ x := by
    intro h
    have h2 : G.dist x v = 2 := hv
    rw [h, SimpleGraph.dist_self] at h2
    omega
  have hdwu : G.dist w u = 2 := by
    have hd := hdist_u w hwx_ne
    have h3 : G.dist x w = 3 := hwA.1
    have hc : G.dist w u = G.dist u w := SimpleGraph.dist_comm
    omega
  have hduv : G.dist u v = 1 := by
    have hd := hdist_u v hvx_ne
    have h2 : G.dist x v = 2 := hv
    omega
  have hwu_ne : w ≠ u := by
    intro h
    rw [h, SimpleGraph.dist_self] at hdwu
    omega
  have hv_in : v ∈ line G w u := by
    rw [mem_line_iff_dist hwu_ne]
    exact Or.inr (Or.inr (by omega))
  rw [hwu_eq, ← (mapF_spec hwA).2.1] at hv_in
  have hv_inter : v ∈ line G x (mapF G x w) ∩ distSet G x 2 := ⟨hv_in, hv⟩
  rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) (mapF_spec hwA).1] at hv_inter
  exact hv_ne hv_inter

/-- When $|N^2(x)| \ge 2$, $x \in R_1$, and $w^* \in A_1(x)$, the universal line
`Set.univ` does not belong to
$\mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_2}(x) \cup L^*(x, w^*)$. -/
lemma univ_notMem_r1_base_lines [Finite V] (hdiam : G.diam = 3) {x u wStar : V}
    (hu : G.neighborSet x = {u}) (hwStar : wStar ∈ setA1 G x)
    (hN2 : 2 ≤ (distSet G x 2).ncard) :
    (Set.univ : Set V) ∉
      linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesLStar G x wStar := by
  obtain ⟨hdist_u, -⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  have huniv_not_2 : (Set.univ : Set V) ∉ linesAtDist G x 2 := by
    rintro ⟨v, hv2, hv_eq⟩
    dsimp only at hv_eq
    have hex : ∃ v' ∈ distSet G x 2, v' ≠ v := by
      by_contra! hall
      have hsub : distSet G x 2 ⊆ {v} := fun v' hv' ↦ hall v' hv'
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨v', hv'2, hne⟩ := hex
    have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hv2 hv'2 hne.symm
    rw [hv_eq] at hnot
    exact hnot trivial
  rintro (((hl2 | hl3) | hla2) | hlstar)
  · exact huniv_not_2 hl2
  · rcases hl3 with ⟨w', hw'3, hw'_eq⟩
    dsimp only at hw'_eq
    by_cases hww : w' = wStar
    · subst hww
      apply huniv_not_2
      rw [← hw'_eq, ← (mapF_spec hwStarA).2.1]
      exact ⟨mapF G x w', (mapF_spec hwStarA).1, rfl⟩
    · have hnot := not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hw'3 hwStarA.1 hww
      rw [hw'_eq] at hnot
      exact hnot trivial
  · rcases hla2 with ⟨w', hw'2, u', hu', hwu_eq⟩
    have hu'_eq : u' = u := by
      have hm : u' ∈ G.neighborSet x := hu'.2
      rw [hu, Set.mem_singleton_iff] at hm
      exact hm
    have hdw'u : G.dist w' u = 2 := hu'_eq ▸ hu'.1
    rw [hu'_eq] at hwu_eq
    have hww : w' ≠ wStar := fun h ↦ hw'2.2 (h ▸ hwStar)
    have hw'_u2 : w' ∈ distSet G u 2 := SimpleGraph.dist_comm.trans hdw'u
    have hwStar_u2 : wStar ∈ distSet G u 2 := by
      rw [mem_distSet_iff]
      have hwx_ne : wStar ≠ x := by
        intro h
        have h3 : G.dist x wStar = 3 := hwStarA.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hd := hdist_u wStar hwx_ne
      have h3 : G.dist x wStar = 3 := hwStarA.1
      omega
    have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hw'_u2 hwStar_u2 hww
    rw [line_comm u w', ← hwu_eq] at hnot
    exact hnot trivial
  · have hx_not := ((linesLStar_props hdiam hu hwStarA).1 Set.univ hlstar).2
    exact hx_not trivial

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $x \in R_1$, and $A_1(x) \neq \emptyset$,
then $G[N^2(x)]$ is a complete graph (`G.IsClique (distSet G x 2)`). -/
theorem claim_r1_distSet_two_isClique [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR1 G)
    (hA1 : (setA1 G x).Nonempty) :
    G.IsClique (distSet G x 2) := by
  intro v₁ hv₁ v₂ hv₂ hv_ne
  by_contra hnot_adj
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hx.2
  obtain ⟨hdist_u, huniv_xu⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  have hN2_ge2 : 2 ≤ (distSet G x 2).ncard := by
    have hsub : ({v₁, v₂} : Set V) ⊆ distSet G x 2 := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hv₁
      · exact hv₂
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_pair hv_ne] at hle
    exact hle
  have hdv1v2 : G.dist v₁ v₂ = 2 := by
    have hconn := connected_of_diam_eq_three hdiam
    have hge2 : 2 ≤ G.dist v₁ v₂ := hconn.one_lt_dist_of_ne_of_not_adj hv_ne hnot_adj
    have hv1x : v₁ ≠ x := by
      intro h
      have h2 : G.dist x v₁ = 2 := hv₁
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hv2x : v₂ ≠ x := by
      intro h
      have h2 : G.dist x v₂ = 2 := hv₂
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hduv1 : G.dist u v₁ = 1 := by
      have hd := hdist_u v₁ hv1x
      have h2 : G.dist x v₁ = 2 := hv₁
      omega
    have hduv2 : G.dist u v₂ = 1 := by
      have hd := hdist_u v₂ hv2x
      have h2 : G.dist x v₂ = 2 := hv₂
      omega
    have hadj1 : G.Adj v₁ u := (dist_eq_one_iff_adj.mp hduv1).symm
    have hadj2 : G.Adj u v₂ := dist_eq_one_iff_adj.mp hduv2
    have hle2 : G.dist v₁ v₂ ≤ 2 := dist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil))
    omega
  have hx_not_l1 : x ∉ line G v₁ v₂ := by
    have hv1x : v₁ ≠ x := by
      intro h
      have h2 : G.dist x v₁ = 2 := hv₁
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hv2x : v₂ ≠ x := by
      intro h
      have h2 : G.dist x v₂ = 2 := hv₂
      rw [h, SimpleGraph.dist_self] at h2
      omega
    exact not_mem_line_of_dist_eq hdiam hv_ne hv1x hv2x hv₁ hv₂ (Or.inl rfl)
  have hw_not_l1 : ∀ w ∈ setA1 G x, w ∉ line G v₁ v₂ := by
    intro w hw
    rw [mem_line_iff_dist hv_ne]
    by_cases hv1f : v₁ = mapF G x w
    · have hv2f : v₂ ≠ mapF G x w := fun h ↦ hv_ne (hv1f.trans h.symm)
      have hd2 : G.dist w v₂ = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hw hv₂ hv2f
      have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1
      have hadj1 : G.Adj w v₁ := (adj_iff_eq_mapF_of_mem_setA hdiam hwA hv₁).mpr hv1f
      have hd1 : G.dist w v₁ = 1 := dist_eq_one_iff_adj.mpr hadj1
      have hc1 : G.dist v₁ w = 1 := SimpleGraph.dist_comm.trans hd1
      have hc2 : G.dist v₂ w = 2 := SimpleGraph.dist_comm.trans hd2
      omega
    · by_cases hv2f : v₂ = mapF G x w
      · have hd1 : G.dist w v₁ = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hw hv₁ hv1f
        have hwA : w ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1
        have hadj2 : G.Adj w v₂ := (adj_iff_eq_mapF_of_mem_setA hdiam hwA hv₂).mpr hv2f
        have hd2 : G.dist w v₂ = 1 := dist_eq_one_iff_adj.mpr hadj2
        have hc1 : G.dist v₁ w = 2 := SimpleGraph.dist_comm.trans hd1
        have hc2 : G.dist v₂ w = 1 := SimpleGraph.dist_comm.trans hd2
        omega
      · have hd1 : G.dist w v₁ = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hw hv₁ hv1f
        have hd2 : G.dist w v₂ = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hw hv₂ hv2f
        have hc1 : G.dist v₁ w = 2 := SimpleGraph.dist_comm.trans hd1
        have hc2 : G.dist v₂ w = 2 := SimpleGraph.dist_comm.trans hd2
        omega
  have hl1_not_in : ∀ w ∈ setA1 G x,
      line G v₁ v₂ ∉
        insert Set.univ
          (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesLStar G x w) := by
    intro w hw hmem
    rcases Set.mem_insert_iff.mp hmem with heq_univ | (((hl2 | hl3) | hla2) | hlstar)
    · have hw_in : w ∈ line G v₁ v₂ := by
        rw [heq_univ]
        trivial
      exact hw_not_l1 w hw hw_in
    · rcases hl2 with ⟨v, -, hv_eq⟩
      exact hx_not_l1 (hv_eq ▸ left_mem_line x v)
    · rcases hl3 with ⟨w', -, hw'_eq⟩
      exact hx_not_l1 (hw'_eq ▸ left_mem_line x w')
    · exact hx_not_l1 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · rcases hlstar with ⟨v', -, hv'_eq⟩
      exact hw_not_l1 w hw (hv'_eq ▸ left_mem_line w v')
  have hcard_eq : (setA1 G x).ncard = (distSet G x 2).ncard := by
    rcases hA1 with ⟨w₀, hw₀⟩
    have hw₀A : w₀ ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw₀).1
    obtain ⟨hS_sub, hS_card⟩ := r1_base_lines_ncard hdiam hu hw₀A
    let S₀ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesLStar G x w₀
    have huniv_not := univ_notMem_r1_base_lines hdiam hu hw₀ hN2_ge2
    have hl1_not := hl1_not_in w₀ hw₀
    have hsub2 : insert (line G v₁ v₂) (insert Set.univ S₀) ⊆ graphLines G := by
      intro l hl
      rcases Set.mem_insert_iff.mp hl with rfl | hl'
      · exact line_mem_graphLines hv_ne
      · rcases Set.mem_insert_iff.mp hl' with rfl | hl''
        · rw [← huniv_xu]
          have hadj_xu : G.Adj x u := by
            have hm : u ∈ G.neighborSet x := by simp [hu]
            exact hm
          exact line_mem_graphLines hadj_xu.ne
        · exact hS_sub hl''
    have hle := Set.ncard_le_ncard hsub2
    rw [Set.ncard_insert_of_notMem hl1_not, Set.ncard_insert_of_notMem huniv_not] at hle
    have hle_A1 : (setA1 G x).ncard ≤ (distSet G x 2).ncard := by
      rw [(mapF_bijOn_setA1_setB1 hdiam x).ncard_eq]
      exact Set.ncard_le_ncard (fun _ hv ↦ hv.1)
    change _ ≤ lineCount G at hle
    omega
  have hB1_eq : setB1 G x = distSet G x 2 := by
    refine Set.eq_of_subset_of_ncard_le (fun _ hv ↦ hv.1) ?_
    rw [← (mapF_bijOn_setA1_setB1 hdiam x).ncard_eq, hcard_eq]
  have hN3_eq : distSet G x 3 = setA1 G x := by
    have hA_le : (setA G x).ncard ≤ (distSet G x 2).ncard := by
      rw [(mapF_bijOn_setA_setB hdiam x).ncard_eq]
      exact Set.ncard_le_ncard (fun _ hv ↦ hv.1)
    have hA1_eq_A : setA1 G x = setA G x := by
      refine Set.eq_of_subset_of_ncard_le
        (fun _ hw ↦ ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1) ?_
      omega
    ext w
    constructor
    · intro hw3
      obtain ⟨v, hvw, hv2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw3).1
      have hvB : v ∈ setB G x := by
        have hvB1 : v ∈ setB1 G x := hB1_eq ▸ hv2
        rcases hvB1 with ⟨hv2', w', hw'1, hl⟩
        exact ⟨hv2', w', (((mem_setA1_iff_exists_neighbor hdiam).mp hw'1).1).1, hl.symm⟩
      have hwA := ((adj_iff_mem_setA_and_mapF_of_mem_setB hdiam hvB hw3).mp hvw.symm).1
      exact hA1_eq_A.symm ▸ hwA
    · intro hw1
      exact (((mem_setA1_iff_exists_neighbor hdiam).mp hw1).1).1
  obtain ⟨wStar, hwStar, hwStar_eq⟩ := (mapF_bijOn_setA1_setB1 hdiam x).surjOn (hB1_eq ▸ hv₁)
  obtain ⟨w2, hw2, hw2_eq⟩ := (mapF_bijOn_setA1_setB1 hdiam x).surjOn (hB1_eq ▸ hv₂)
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  have hw2A : w2 ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw2).1
  obtain ⟨hS_sub, hS_card⟩ := r1_base_lines_ncard hdiam hu hwStarA
  let SStar := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesLStar G x wStar
  have huniv_not := univ_notMem_r1_base_lines hdiam hu hwStar hN2_ge2
  have hl1_not := hl1_not_in wStar hwStar
  have hAll_lines : insert (line G v₁ v₂) (insert Set.univ SStar) = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro l hl
      rcases Set.mem_insert_iff.mp hl with rfl | hl'
      · exact line_mem_graphLines hv_ne
      · rcases Set.mem_insert_iff.mp hl' with rfl | hl''
        · rw [← huniv_xu]
          have hadj_xu : G.Adj x u := by
            have hm : u ∈ G.neighborSet x := by simp [hu]
            exact hm
          exact line_mem_graphLines hadj_xu.ne
        · exact hS_sub hl''
    · rw [Set.ncard_insert_of_notMem hl1_not, Set.ncard_insert_of_notMem huniv_not]
      change lineCount G ≤ _
      omega
  have hdwStar_v2 : G.dist wStar v₂ = 2 :=
    dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hwStar hv₂ (hwStar_eq ▸ hv_ne.symm)
  have hadj_wStar_w2 : G.Adj wStar w2 := by
    have hconn := connected_of_diam_eq_three hdiam
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist wStar v₂
    have hlen2 : q.length = 2 := hq.trans hdwStar_v2
    cases q with
    | nil => simp at hlen2
    | @cons _ z _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ v₂' _ hadj2 q2 =>
        cases q2 with
        | nil =>
          rcases neighbor_mem_distSet_two_or_three hdiam hwStarA.1 hadj1 with hz2 | hz3
          · have hz_eq := (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hz2).mp hadj1
            rw [hwStar_eq] at hz_eq
            subst hz_eq
            exact absurd hadj2 hnot_adj
          · have hzA : z ∈ setA G x :=
              ((mem_setA1_iff_exists_neighbor hdiam).mp (hN3_eq ▸ hz3)).1
            have hv2_eq := (adj_iff_eq_mapF_of_mem_setA hdiam hzA hv₂).mp hadj2
            have hz_w2 : z = w2 :=
              (mapF_bijOn_setA_setB hdiam x).injOn hzA hw2A (hv2_eq.symm.trans hw2_eq.symm)
            exact hz_w2 ▸ hadj1
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hw_ne : wStar ≠ w2 := hadj_wStar_w2.ne
  let l2 := line G wStar w2
  have hx_not_l2 : x ∉ l2 := by
    have h1 : wStar ≠ x := by
      intro h
      have h3 : G.dist x wStar = 3 := hwStarA.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have h2 : w2 ≠ x := by
      intro h
      have h3 : G.dist x w2 = 3 := hw2A.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    exact not_mem_line_of_dist_eq hdiam hw_ne h1 h2 hwStarA.1 hw2A.1 (Or.inr rfl)
  have hu_not_l2 : u ∉ l2 := by
    have h1 : wStar ≠ x := by
      intro h
      have h3 : G.dist x wStar = 3 := hwStarA.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have h2 : w2 ≠ x := by
      intro h
      have h3 : G.dist x w2 = 3 := hw2A.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have hdu1 : G.dist u wStar = 2 := by
      have hd := hdist_u wStar h1
      have h3 : G.dist x wStar = 3 := hwStarA.1
      omega
    have hdu2 : G.dist u w2 = 2 := by
      have hd := hdist_u w2 h2
      have h3 : G.dist x w2 = 3 := hw2A.1
      omega
    have hu1 : wStar ≠ u := by
      intro h
      rw [h, SimpleGraph.dist_self] at hdu1
      omega
    have hu2 : w2 ≠ u := by
      intro h
      rw [h, SimpleGraph.dist_self] at hdu2
      omega
    exact not_mem_line_of_dist_eq hdiam hw_ne hu1 hu2 hdu1 hdu2 (Or.inl rfl)
  have hu_in_l1 : u ∈ line G v₁ v₂ := by
    rw [mem_line_iff_dist hv_ne]
    right
    left
    have hv1x : v₁ ≠ x := by
      intro h
      have h2 : G.dist x v₁ = 2 := hv₁
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hv2x : v₂ ≠ x := by
      intro h
      have h2 : G.dist x v₂ = 2 := hv₂
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hduv1 : G.dist u v₁ = 1 := by
      have hd := hdist_u v₁ hv1x
      have h2 : G.dist x v₁ = 2 := hv₁
      omega
    have hduv2 : G.dist u v₂ = 1 := by
      have hd := hdist_u v₂ hv2x
      have h2 : G.dist x v₂ = 2 := hv₂
      omega
    have hc1 : G.dist v₁ u = 1 := SimpleGraph.dist_comm.trans hduv1
    omega
  have hv1_in_l2 : v₁ ∈ l2 := by
    rw [mem_line_iff_dist hw_ne]
    left
    have hadj1 : G.Adj wStar v₁ :=
      (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv₁).mpr hwStar_eq.symm
    have hd1 : G.dist v₁ wStar = 1 := dist_eq_one_iff_adj.mpr hadj1.symm
    have hd12 : G.dist wStar w2 = 1 := dist_eq_one_iff_adj.mpr hadj_wStar_w2
    have hd2 : G.dist w2 v₁ = 2 :=
      dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hw2 hv₁ (hw2_eq ▸ hv_ne)
    have hc2 : G.dist v₁ w2 = 2 := SimpleGraph.dist_comm.trans hd2
    omega
  have hv2_in_l2 : v₂ ∈ l2 := by
    rw [mem_line_iff_dist hw_ne]
    right
    right
    have hadj2 : G.Adj w2 v₂ :=
      (adj_iff_eq_mapF_of_mem_setA hdiam hw2A hv₂).mpr hw2_eq.symm
    have hd2 : G.dist w2 v₂ = 1 := dist_eq_one_iff_adj.mpr hadj2
    have hd12 : G.dist wStar w2 = 1 := dist_eq_one_iff_adj.mpr hadj_wStar_w2
    omega
  have hl2_mem : l2 ∈ insert (line G v₁ v₂) (insert Set.univ SStar) := by
    rw [hAll_lines]
    exact line_mem_graphLines hw_ne
  have hl2_in_LStar : l2 ∈ linesLStar G x wStar := by
    rcases Set.mem_insert_iff.mp hl2_mem with heq1 | hl'
    · exact absurd (heq1 ▸ hu_in_l1) hu_not_l2
    · rcases Set.mem_insert_iff.mp hl' with heq_u | (((hl_2 | hl_3) | hl_a2) | hl_st)
      · exact False.elim (hu_not_l2 (heq_u ▸ trivial))
      · rcases hl_2 with ⟨v, -, hv_eq⟩
        dsimp only at hv_eq
        exact absurd (hv_eq ▸ left_mem_line x v) hx_not_l2
      · rcases hl_3 with ⟨w', -, hw'_eq⟩
        dsimp only at hw'_eq
        exact absurd (hw'_eq ▸ left_mem_line x w') hx_not_l2
      · exact absurd (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hl_a2).2 hx_not_l2
      · exact hl_st
  rcases hl2_in_LStar with ⟨v', ⟨hv'2, hv'_ne⟩, hv'_eq⟩
  dsimp only at hv'_eq
  have hdv' : G.dist wStar v' = 2 :=
    dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hwStar hv'2 hv'_ne
  have hv2_inter : v₂ ∈ line G wStar v' ∩ distSet G wStar 2 := by
    rw [hv'_eq]
    exact ⟨hv2_in_l2, hdwStar_v2⟩
  rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hdv'] at hv2_inter
  subst hv2_inter
  have hv1_in_wv2 : v₁ ∈ line G wStar v₂ := by
    rw [hv'_eq]
    exact hv1_in_l2
  have hwStar_v2_ne : wStar ≠ v₂ := by
    intro h
    rw [h, SimpleGraph.dist_self] at hdwStar_v2
    omega
  rw [mem_line_iff_dist hwStar_v2_ne] at hv1_in_wv2
  have hadj1 : G.Adj wStar v₁ :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv₁).mpr hwStar_eq.symm
  have hd1 : G.dist wStar v₁ = 1 := dist_eq_one_iff_adj.mpr hadj1
  have hc1 : G.dist v₁ wStar = 1 := SimpleGraph.dist_comm.trans hd1
  rcases hv1_in_wv2 with ha | hb | hc
  · omega
  · omega
  · omega

/-- Line family $L_2(x) = \{\overline{vv'} : v, v' \in N^2(x), v \neq v'\}$. -/
@[expose]
def linesL2 (G : SimpleGraph V) (x : V) : Set (Set V) :=
  {l : Set V | ∃ v ∈ distSet G x 2, ∃ v' ∈ distSet G x 2, v ≠ v' ∧ l = line G v v'}

/-- When $G[N^2(x)]$ is a clique, every line $\overline{vv'}$ in $L_2(x)$ misses $x$,
satisfies $\overline{vv'} \cap N^2(x) = \{v, v'\}$, and $|L_2(x)| = \binom{|N^2(x)|}{2}$. -/
lemma linesL2_props [Finite V] (hdiam : G.diam = 3) {x : V}
    (hclique : G.IsClique (distSet G x 2)) :
    (∀ l ∈ linesL2 G x, l ∈ graphLines G ∧ x ∉ l ∧ l ≠ Set.univ) ∧
      (linesL2 G x).ncard = Nat.choose (distSet G x 2).ncard 2 := by
  classical
  let _ := Fintype.ofFinite V
  have hl_props : ∀ v ∈ distSet G x 2, ∀ v' ∈ distSet G x 2, v ≠ v' →
      x ∉ line G v v' ∧ line G v v' ∩ distSet G x 2 = {v, v'} := by
    intro v hv v' hv' hne
    have hvx : v ≠ x := by
      intro h
      have h2 : G.dist x v = 2 := hv
      rw [h, SimpleGraph.dist_self] at h2
      omega
    have hv'x : v' ≠ x := by
      intro h
      have h2 : G.dist x v' = 2 := hv'
      rw [h, SimpleGraph.dist_self] at h2
      omega
    exact ⟨not_mem_line_of_dist_eq hdiam hne hvx hv'x hv hv' (Or.inl rfl),
      line_inter_eq_pair_of_isIndepSet_or_isClique hdiam (Or.inr hclique) hv hv' hne⟩
  refine ⟨?_, ?_⟩
  · rintro l ⟨v, hv, v', hv', hne, rfl⟩
    obtain ⟨hx_not, -⟩ := hl_props v hv v' hv' hne
    exact ⟨line_mem_graphLines hne, hx_not, fun hu ↦ hx_not (hu ▸ trivial)⟩
  · let F2 := (Set.toFinite (distSet G x 2)).toFinset
    let P2 : Set (Finset V) := (F2.powersetCard 2 : Set (Finset V))
    let ψ : Finset V → Set V := fun s ↦
      if hs : s.card = 2 then
        line G (Finset.card_eq_two.mp hs).choose
          (Finset.card_eq_two.mp hs).choose_spec.choose
      else ∅
    have himg : ψ '' P2 = linesL2 G x := by
      ext l
      simp only [Set.mem_image, P2, Finset.mem_coe, Finset.mem_powersetCard]
      constructor
      · rintro ⟨s, ⟨hs_sub, hs2⟩, rfl⟩
        simp only [ψ, hs2, ↓reduceDIte]
        set a := (Finset.card_eq_two.mp hs2).choose
        set b := (Finset.card_eq_two.mp hs2).choose_spec.choose
        obtain ⟨hab, hs_eq⟩ := (Finset.card_eq_two.mp hs2).choose_spec.choose_spec
        have ha : a ∈ distSet G x 2 := by
          have hm : a ∈ F2 := hs_sub (hs_eq ▸ Finset.mem_insert_self a {b})
          exact (Set.Finite.mem_toFinset _).mp hm
        have hb : b ∈ distSet G x 2 := by
          have hm : b ∈ F2 :=
            hs_sub (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          exact (Set.Finite.mem_toFinset _).mp hm
        exact ⟨a, ha, b, hb, hab, rfl⟩
      · rintro ⟨v, hv, v', hv', hne, rfl⟩
        refine ⟨{v, v'}, ⟨?_, Finset.card_pair hne⟩, ?_⟩
        · intro z hz
          rw [Set.Finite.mem_toFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hv
          · rw [Finset.mem_singleton.mp hz']
            exact hv'
        · have hs2 : ({v, v'} : Finset V).card = 2 := Finset.card_pair hne
          simp only [ψ, hs2, ↓reduceDIte]
          set a := (Finset.card_eq_two.mp hs2).choose
          set b := (Finset.card_eq_two.mp hs2).choose_spec.choose
          obtain ⟨hab, hs_eq⟩ := (Finset.card_eq_two.mp hs2).choose_spec.choose_spec
          have ha_mem : a ∈ ({v, v'} : Set V) := by
            have hm : a ∈ ({v, v'} : Finset V) := hs_eq ▸ Finset.mem_insert_self a {b}
            simpa using hm
          have hb_mem : b ∈ ({v, v'} : Set V) := by
            have hm : b ∈ ({v, v'} : Finset V) :=
              hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            simpa using hm
          change line G a b = line G v v'
          rcases ha_mem with ha_eq | ha_eq
          · rcases hb_mem with hb_eq | hb_eq
            · exact absurd (ha_eq.trans hb_eq.symm) hab
            · rw [ha_eq, Set.mem_singleton_iff.mp hb_eq]
          · rcases hb_mem with hb_eq | hb_eq
            · rw [Set.mem_singleton_iff.mp ha_eq, hb_eq]
              exact line_comm v' v
            · exact absurd ((Set.mem_singleton_iff.mp ha_eq).trans
                (Set.mem_singleton_iff.mp hb_eq).symm) hab
    have hinj : Set.InjOn ψ P2 := by
      intro s₁ hs₁ s₂ hs₂ heq
      simp only [P2, Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
      obtain ⟨hs1_sub, hs1_2⟩ := hs₁
      obtain ⟨hs2_sub, hs2_2⟩ := hs₂
      simp only [ψ, hs1_2, hs2_2, ↓reduceDIte] at heq
      set a₁ := (Finset.card_eq_two.mp hs1_2).choose
      set b₁ := (Finset.card_eq_two.mp hs1_2).choose_spec.choose
      obtain ⟨hab1, hs1_eq⟩ := (Finset.card_eq_two.mp hs1_2).choose_spec.choose_spec
      set a₂ := (Finset.card_eq_two.mp hs2_2).choose
      set b₂ := (Finset.card_eq_two.mp hs2_2).choose_spec.choose
      obtain ⟨hab2, hs2_eq⟩ := (Finset.card_eq_two.mp hs2_2).choose_spec.choose_spec
      have ha1 : a₁ ∈ distSet G x 2 :=
        (Set.Finite.mem_toFinset _).mp (hs1_sub (hs1_eq ▸ Finset.mem_insert_self a₁ {b₁}))
      have hb1 : b₁ ∈ distSet G x 2 :=
        (Set.Finite.mem_toFinset _).mp
          (hs1_sub (hs1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)))
      have ha2 : a₂ ∈ distSet G x 2 :=
        (Set.Finite.mem_toFinset _).mp (hs2_sub (hs2_eq ▸ Finset.mem_insert_self a₂ {b₂}))
      have hb2 : b₂ ∈ distSet G x 2 :=
        (Set.Finite.mem_toFinset _).mp
          (hs2_sub (hs2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))
      have hi1 := (hl_props a₁ ha1 b₁ hb1 hab1).2
      have hi2 := (hl_props a₂ ha2 b₂ hb2 hab2).2
      have hpair_eq : ({a₁, b₁} : Set V) = {a₂, b₂} := by
        rw [← hi1, ← hi2, heq]
      rw [hs1_eq, hs2_eq]
      ext z
      have hz := Set.ext_iff.mp hpair_eq z
      simpa using hz
    rw [← himg, hinj.ncard_image]
    rw [Set.ncard_coe_finset, Finset.card_powersetCard]
    have hF2 : F2.card = (distSet G x 2).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hF2]

/-- Line count using $L_2(x)$ when $x \in R_1$, $A_1(x) \neq \emptyset$, and $|N^2(x)| \ge 2$:
$\mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_2}(x) \cup L_2(x) \cup \{V\}$ has size
$|V| - 1 - |A_1(x)| + \binom{|N^2(x)|}{2}$. -/
lemma r1_clique_lines_ncard [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x u : V}
    (hx : x ∈ setR1 G) (hu : G.neighborSet x = {u})
    (hA1 : (setA1 G x).Nonempty) (hN2 : 2 ≤ (distSet G x 2).ncard) :
    let T := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL2 G x ∪ {Set.univ}
    T ⊆ graphLines G ∧
      T.ncard + 1 + (setA1 G x).ncard =
        Fintype.card V + Nat.choose (distSet G x 2).ncard 2 := by
  intro T
  have hclique := claim_r1_distSet_two_isClique hdiam hlt hx hA1
  obtain ⟨hl2_mem, hl2_card⟩ := linesL2_props hdiam hclique
  obtain ⟨hdist_u, huniv_xu⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  rcases hA1 with ⟨wStar, hwStar⟩
  obtain ⟨hd_la2_2, hd_la2_3, hncard_la2, -⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  have hla2_eq : (linesLA2 G x).ncard = (setA2 G x).ncard := by
    rw [hncard_la2]
    have hcard_f : (setA2 G x).ncard = (Set.toFinite (setA2 G x)).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hcard_f, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun w hw ↦ ?_)
    have hwA2 : w ∈ setA2 G x := (Set.Finite.mem_toFinset _).mp hw
    have h_inter : distSet G w 2 ∩ G.neighborSet x = {u} := by
      ext z
      simp only [Set.mem_inter_iff, hu, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.2, ?_⟩
      intro hzu
      rw [hzu]
      refine ⟨?_, rfl⟩
      rw [mem_distSet_iff]
      have hwx_ne : w ≠ x := by
        intro h
        have h3 : G.dist x w = 3 := hwA2.1.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hd := hdist_u w hwx_ne
      have h3 : G.dist x w = 3 := hwA2.1.1
      have hc : G.dist w u = G.dist u w := SimpleGraph.dist_comm
      omega
    rw [h_inter, Set.ncard_singleton]
  have huniv_not_base := univ_notMem_r1_base_lines hdiam hu hwStar hN2
  have huniv_not_L2 : (Set.univ : Set V) ∉ linesL2 G x :=
    fun hm ↦ (hl2_mem Set.univ hm).2.2 rfl
  have hsub : T ⊆ graphLines G := by
    intro l hl
    rcases hl with (((hl2 | hl3) | hla2) | hll2) | rfl
    · exact linesAtDist_subset_graphLines x (by omega) hl2
    · exact linesAtDist_subset_graphLines x (by omega) hl3
    · exact (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).1
    · exact (hl2_mem l hll2).1
    · rw [← huniv_xu]
      have hadj_xu : G.Adj x u := by
        have hm : u ∈ G.neighborSet x := by simp [hu]
        exact hm
      exact line_mem_graphLines hadj_xu.ne
  have hd1 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3) (linesLA2 G x) :=
    Disjoint.union_left hd_la2_2.symm hd_la2_3.symm
  have hd2 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x) (linesL2 G x) := by
    rw [Set.disjoint_left]
    intro l hl hll2
    have hx_not := (hl2_mem l hll2).2.1
    rcases hl with (⟨v, -, rfl⟩ | ⟨w, -, rfl⟩) | hla2
    · exact hx_not (left_mem_line x v)
    · exact hx_not (left_mem_line x w)
    · exact hx_not (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
  have hd3 :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL2 G x)
        ({Set.univ} : Set (Set V)) := by
    rw [Set.disjoint_singleton_right]
    rintro (hl | hll2)
    · exact huniv_not_base (Or.inl hl)
    · exact huniv_not_L2 hll2
  have hc_T :
      T.ncard =
        (linesAtDist G x 2 ∪ linesAtDist G x 3).ncard + (setA2 G x).ncard +
          Nat.choose (distSet G x 2).ncard 2 + 1 := by
    dsimp [T]
    rw [Set.ncard_union_eq hd3, Set.ncard_singleton, Set.ncard_union_eq hd2,
      Set.ncard_union_eq hd1, hla2_eq, hl2_card]
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hcard_N1 : (G.neighborSet x).ncard = 1 := by rw [hu, Set.ncard_singleton]
  have hunion23 := ncard_union_linesAtDist_two_three hdiam x
  have hA_part := ncard_setA_eq_add hdiam x
  refine ⟨hsub, ?_⟩
  omega

end CaseR1Clique

end

end Papers.arxiv_2512_12047
