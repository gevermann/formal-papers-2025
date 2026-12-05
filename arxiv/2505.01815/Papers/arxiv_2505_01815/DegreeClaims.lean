module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01815.DesirableSet

/-!
# Amber and Beige Maximum-Degree Bounds

Iterative degree-reduction bounds on the colored graph $G_D$ of a graph $G$ whose vertices of
degree at least $5$ form an independent set, assuming $G[D]$ admits a perfect matching and $G$
contains no $D$-desirable augmenting set:
- $\Delta_A(A) \le 4$ (`maxAmberDegreeAmber_le_four`),
- $\Delta_A(A) \le 3$ (`maxAmberDegreeAmber_le_three`),
- $\Delta_A(B) \le 4$ (`maxAmberDegreeBeige_le_four`),
and under the additional minimum-degree hypothesis $\delta(G) \ge 4$:
- $\Delta_A(A) \le 2$ (`maxAmberDegreeAmber_le_two`),
- $\Delta_A(B) \le 3$ (`maxAmberDegreeBeige_le_three`).

## Main declarations

- `maxAmberDegreeAmber_le_four`: $\Delta_A(A) \le 4$ when $\{v \mid \deg_G(v) \ge 5\}$ is
  independent, $G[D]$ has a perfect matching, and no $D$-desirable set exists.
- `maxAmberDegreeAmber_le_three`: $\Delta_A(A) \le 3$ under the same hypotheses.
- `maxAmberDegreeBeige_le_four`: $\Delta_A(B) \le 4$ under the same hypotheses.
- `maxAmberDegreeAmber_le_two`: $\Delta_A(A) \le 2$ when additionally $4 \le \delta(G)$.
- `maxAmberDegreeBeige_le_three`: $\Delta_A(B) \le 3$ when additionally $4 \le \delta(G)$.

## Source correspondence

Corresponds to `main.tex` (Section 4, proof of
`\label{f:fact1}`):
- `\label{c:claim1}` ($\Delta_A(A) \le 4$): `maxAmberDegreeAmber_le_four`.
- `\label{c:claim2}` ($\Delta_A(A) \le 3$): `maxAmberDegreeAmber_le_three`.
- `\label{c:claim3}` ($\Delta_A(B) \le 4$): `maxAmberDegreeBeige_le_four`.
- `\label{c:claim4}` ($\Delta_A(A) \le 2$): `maxAmberDegreeAmber_le_two`.
- `\label{c:claim5}` ($\Delta_A(B) \le 3$): `maxAmberDegreeBeige_le_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### Private Combinatorial and Potential-Drop Helpers -/

section Helpers

private lemma degree_le_four_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v}) {v z : V}
    (hv : 5 ≤ G.degree v) (hadj : G.Adj v z) : G.degree z ≤ 4 := by
  by_contra h
  exact hindep hv (show 5 ≤ G.degree z by omega) hadj.ne hadj

private lemma amberDegree_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {v : V} (hv : v ∈ amberSet G D) : amberDegree G D v ≤ G.degree v := by
  have h := amberDegree_add_beigeDegree_eq_degree hD hv
  omega

private lemma mul_card_le_sum {α : Type*} {T : Finset α} {f : α → ℕ} {c : ℕ}
    (h : ∀ x ∈ T, c ≤ f x) : c * T.card ≤ ∑ x ∈ T, f x := by
  calc c * T.card = ∑ _ ∈ T, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ T, f x := Finset.sum_le_sum h

private lemma exists_isPerfectMatching_union_pair {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching) {a b : V}
    (hadj : G.Adj a b) (ha : a ∉ D) (hb : b ∉ D) :
    ∃ M : (G.induce (D ∪ ({a, b} : Set V))).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_induce_union (by simp [Set.disjoint_right, ha, hb]) hD
    (exists_isPerfectMatching_induce_pair hadj)

private lemma pair_union_erase_eq_amberClosedNeighborFinset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {D : Set V} {u u' : V}
    (hu' : u' ∈ amberNeighborFinset G D u) :
    ({u, u'} : Finset V) ∪ (amberNeighborFinset G D u).erase u' =
      amberClosedNeighborFinset G D u := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
    amberClosedNeighborFinset_eq_insert]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | ⟨-, hx⟩)
    · exact Or.inl rfl
    · exact Or.inr hu'
    · exact Or.inr hx
  · rintro (rfl | hx)
    · exact Or.inl (Or.inl rfl)
    · by_cases hxu' : x = u'
      · exact Or.inl (Or.inr hxu')
      · exact Or.inr ⟨hxu', hx⟩

private lemma false_of_pair_bounds {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) {u u' : V}
    (huD : u ∉ D) (hu' : u' ∈ amberNeighborFinset G D u)
    {B₀ : Finset V} (hB₀ : B₀ ⊆ beigeFinset G D) (huB₀ : u ∉ B₀)
    (hle : 153 ≤ pdVertexWeight G D u + 45 +
      (∑ z ∈ (amberNeighborFinset G D u).erase u',
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ ({u, u'} : Set V)) z)) +
      (∑ y ∈ (amberBoundary G D u).filter (G.Adj u'),
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ ({u, u'} : Set V)) y)) +
      (∑ b ∈ B₀,
        (pdVertexWeight G D b - pdVertexWeight G (D ∪ ({u, u'} : Set V)) b))) :
    False := by
  obtain ⟨hadj, hu'A⟩ := mem_amberNeighborFinset.mp hu'
  have hu'D : u' ∉ D := notMem_of_mem_amberSet hD hu'A
  have hD' := exists_isPerfectMatching_union_pair hD hadj huD hu'D
  let R := (amberNeighborFinset G D u).erase u'
  let T := (amberBoundary G D u).filter (G.Adj u')
  have hd1 : Disjoint ({u, u'} : Finset V) R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact notMem_amberNeighborFinset_self G D x (Finset.erase_subset u' _ hxR)
    · rw [Finset.mem_singleton.mp hx'] at hxR
      exact Finset.notMem_erase u' _ hxR
  have hcl : ({u, u'} : Finset V) ∪ R = amberClosedNeighborFinset G D u :=
    pair_union_erase_eq_amberClosedNeighborFinset hu'
  have hd2 : Disjoint (({u, u'} : Finset V) ∪ R) T := by
    rw [hcl]
    exact (disjoint_amberClosedNeighborFinset_amberBoundary G D u).mono_right
      (Finset.filter_subset _ _)
  have hd3 : Disjoint (({u, u'} : Finset V) ∪ R ∪ T) B₀ := by
    rw [hcl, Finset.disjoint_left]
    intro x hx hxB₀
    have hxB : x ∈ beigeFinset G D := hB₀ hxB₀
    rcases Finset.mem_union.mp hx with hxcl | hxT
    · rcases mem_amberClosedNeighborFinset.mp hxcl with rfl | ⟨-, hxA⟩
      · exact huB₀ hxB₀
      · exact Finset.disjoint_left.mp (disjoint_amberFinset_beigeFinset G D)
          (mem_amberFinset.mpr hxA) hxB
    · have hxA : x ∈ amberSet G D := (mem_amberBoundary.mp (Finset.filter_subset _ _ hxT)).1
      exact Finset.disjoint_left.mp (disjoint_amberFinset_beigeFinset G D)
        (mem_amberFinset.mpr hxA) hxB
  refine hno ⟨{u, u'}, isDesirableSet_pair_of_sum_le hD hadj huD hu'D
    (({u, u'} : Finset V) ∪ R ∪ T ∪ B₀) ?_⟩
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_pair hadj.ne,
    pdVertexWeight_sub_eq_self_of_mem_right hD' (Or.inl rfl),
    pdVertexWeight_sub_eq_of_mem_amberSet_of_mem_right hD' hu'A (Or.inr rfl)]
  exact hle

private lemma amberBoundary_filter_drop_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Set V} {u u' y : V} (hu' : u' ∈ amberNeighborFinset G D u)
    (hy : y ∈ amberBoundary G D u) (hadj : G.Adj u' y) :
    y ∈ amberSet G D ∧ (∃ s ∈ ({u, u'} : Set V), G.Adj s y) ∧
      amberDegree G (D ∪ ({u, u'} : Set V)) y + 1 ≤ amberDegree G D y := by
  obtain ⟨huu', hu'A⟩ := mem_amberNeighborFinset.mp hu'
  exact ⟨(mem_amberBoundary.mp hy).1, ⟨u', Or.inr rfl, hadj⟩,
    amberDegree_union_add_one_le_of_adj_mem (exists_isPerfectMatching_induce_pair huu')
      hadj.symm hu'A (Or.inr rfl)⟩

private lemma amberNeighbor_drop_aux {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Set V}
    {u u' z : V} (hu' : u' ∈ amberNeighborFinset G D u) (hz : z ∈ amberNeighborFinset G D u) :
    z ∈ amberSet G D ∧ (∃ s ∈ ({u, u'} : Set V), G.Adj s z) ∧
      amberDegree G (D ∪ ({u, u'} : Set V)) z ≤ setDegree G (amberBoundary G D u) z := by
  obtain ⟨huu', -⟩ := mem_amberNeighborFinset.mp hu'
  obtain ⟨huz, hzA⟩ := mem_amberNeighborFinset.mp hz
  exact ⟨hzA, ⟨u, Or.inl rfl, huz⟩,
    amberDegree_union_le_setDegree_amberBoundary (exists_isPerfectMatching_induce_pair huu')
      (Or.inl rfl) hz⟩

private lemma setDegree_singleton_symm {V : Type*} (G : SimpleGraph V) (x y : V) :
    setDegree G {y} x = setDegree G {x} y := by
  simpa using sum_setDegree_comm G {x} {y}

private lemma setDegree_singleton_self {V : Type*} (G : SimpleGraph V) (x : V) :
    setDegree G {x} x = 0 :=
  setDegree_eq_zero_iff.mpr fun _ hy ↦ Finset.mem_singleton.mp hy ▸ G.irrefl

private lemma setDegree_singleton_le_one {V : Type*} (G : SimpleGraph V) (x y : V) :
    setDegree G {y} x ≤ 1 := by
  classical
  rw [setDegree_def G]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_singleton y)

private lemma setDegree_triple {V : Type*} [DecidableEq V] (G : SimpleGraph V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : V) :
    setDegree G {a, b, c} w =
      setDegree G {a} w + setDegree G {b} w + setDegree G {c} w := by
  have heq : ({a, b, c} : Finset V) = ({a} : Finset V) ∪ (({b} : Finset V) ∪ {c}) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  have hd1 : Disjoint ({a} : Finset V) (({b} : Finset V) ∪ {c}) := by
    simp [hab, hac]
  have hd2 : Disjoint ({b} : Finset V) ({c} : Finset V) := by
    simp [hbc]
  rw [heq, setDegree_union hd1, setDegree_union hd2, add_assoc]

private lemma exists_setDegree_amberBoundary_eq_zero_of_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {D : Set V} {v v' : V}
    (hvA : v ∈ amberSet G D) (hvdeg : amberDegree G D v = 3)
    (hv' : v' ∈ amberNeighborFinset G D v)
    (hv'X : setDegree G (amberBoundary G D v) v' = 1)
    (hv'max : ∀ z ∈ amberNeighborFinset G D v,
      setDegree G (amberBoundary G D v) z ≤ setDegree G (amberBoundary G D v) v')
    (hdeg3 : ∀ w ∈ amberNeighborFinset G D v, amberDegree G D w = 3) :
    ∃ z ∈ (amberNeighborFinset G D v).erase v',
      setDegree G (amberBoundary G D v) z = 0 := by
  classical
  let N := amberNeighborFinset G D v
  let X := amberBoundary G D v
  have hsum_w : ∀ w ∈ N, 1 + setDegree G N w + setDegree G X w = 3 := by
    intro w hw
    have hfilt : amberNeighborFinset G D w =
        (amberClosedNeighborFinset G D v ∪ X).filter (G.Adj w) := by
      ext x
      simp only [mem_amberNeighborFinset, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hwx, hxA⟩ ↦
        ⟨mem_amberClosedNeighborFinset_or_mem_amberBoundary hw
          (mem_amberNeighborFinset.mpr ⟨hwx, hxA⟩), hwx⟩, ?_⟩
      rintro ⟨hxcl | hxX, hwx⟩
      · exact ⟨hwx, mem_amberFinset.mp (amberClosedNeighborFinset_subset_amberFinset hvA hxcl)⟩
      · exact ⟨hwx, (mem_amberBoundary.mp hxX).1⟩
    have hcard : amberDegree G D w = setDegree G (amberClosedNeighborFinset G D v ∪ X) w := by
      rw [amberDegree_def, hfilt, setDegree_def G]
    have hcl_eq : amberClosedNeighborFinset G D v = ({v} : Finset V) ∪ N := by
      ext x; simp [N, amberClosedNeighborFinset_eq_insert]
    have hd_vN : Disjoint ({v} : Finset V) N :=
      Finset.disjoint_singleton_left.mpr (notMem_amberNeighborFinset_self G D v)
    have hdeg_v : setDegree G {v} w = 1 := by
      rw [setDegree_def G]
      have hvw : G.Adj w v := (mem_amberNeighborFinset.mp hw).1.symm
      have hsub : ({v} : Finset V).filter (G.Adj w) = {v} :=
        Finset.filter_true_of_mem fun _ hx ↦ Finset.mem_singleton.mp hx ▸ hvw
      rw [hsub, Finset.card_singleton]
    rw [setDegree_union (disjoint_amberClosedNeighborFinset_amberBoundary G D v),
      hcl_eq, setDegree_union hd_vN, hdeg_v, hdeg3 w hw] at hcard
    exact hcard.symm
  have hRcard : (N.erase v').card = 2 := by
    have h1 := Finset.card_erase_add_one hv'
    change (N.erase v').card + 1 = N.card at h1
    rw [← amberDegree_def, hvdeg] at h1
    omega
  obtain ⟨z₁, z₂, hz₁₂, hR⟩ := Finset.card_eq_two.mp hRcard
  have hz₁R : z₁ ∈ N.erase v' := by rw [hR]; simp
  have hz₂R : z₂ ∈ N.erase v' := by rw [hR]; simp
  have hv'z₁ : v' ≠ z₁ := (Finset.mem_erase.mp hz₁R).1.symm
  have hv'z₂ : v' ≠ z₂ := (Finset.mem_erase.mp hz₂R).1.symm
  have hN : N = {v', z₁, z₂} := by
    have hins := Finset.insert_erase hv'
    change insert v' (N.erase v') = N at hins
    rw [← hins, hR]
  have hz₁N : z₁ ∈ N := Finset.erase_subset v' N hz₁R
  have hz₂N : z₂ ∈ N := Finset.erase_subset v' N hz₂R
  have eq0 := hsum_w v' hv'
  have eq1 := hsum_w z₁ hz₁N
  have eq2 := hsum_w z₂ hz₂N
  have le1 : setDegree G X z₁ ≤ 1 := (hv'max z₁ hz₁N).trans_eq hv'X
  have le2 : setDegree G X z₂ ≤ 1 := (hv'max z₂ hz₂N).trans_eq hv'X
  have hv'X' : setDegree G X v' = 1 := hv'X
  have s01 : setDegree G {z₁} v' ≤ 1 := setDegree_singleton_le_one G v' z₁
  have s02 : setDegree G {z₂} v' ≤ 1 := setDegree_singleton_le_one G v' z₂
  have s12 : setDegree G {z₂} z₁ ≤ 1 := setDegree_singleton_le_one G z₁ z₂
  rw [hN, setDegree_triple G hv'z₁ hv'z₂ hz₁₂ v', setDegree_singleton_self G] at eq0
  rw [hN, setDegree_triple G hv'z₁ hv'z₂ hz₁₂ z₁, setDegree_singleton_self G,
    setDegree_singleton_symm G z₁ v'] at eq1
  rw [hN, setDegree_triple G hv'z₁ hv'z₂ hz₁₂ z₂, setDegree_singleton_self G,
    setDegree_singleton_symm G z₂ v', setDegree_singleton_symm G z₂ z₁] at eq2
  obtain h0 | h0 : setDegree G X z₁ = 0 ∨ setDegree G X z₂ = 0 := by omega
  · exact ⟨z₁, hz₁R, h0⟩
  · exact ⟨z₂, hz₂R, h0⟩

end Helpers

/-! ### Maximum Amber-Degree Bounds on $A$ and $B$ -/

/-- When $\{v \mid 5 \le \deg_G(v)\}$ is independent in `G`, `G[D]` admits a perfect matching,
and `G` contains no $D$-desirable set, every amber vertex in $G_D$ has amber-degree at most `4`
($\Delta_A(A) \le 4$). -/
theorem maxAmberDegreeAmber_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeAmber G D ≤ 4 := by
  classical
  by_contra hlt
  obtain ⟨v, hvF, hvdeg⟩ := exists_mem_amberFinset_amberDegree_eq_of_one_le (G := G) (S := D)
    (by omega)
  have hvA : v ∈ amberSet G D := mem_amberFinset.mp hvF
  have hvD : v ∉ D := notMem_of_mem_amberSet hD hvA
  have hv5 : 5 ≤ amberDegree G D v := by omega
  have hvG5 : 5 ≤ G.degree v := hv5.trans (amberDegree_le_degree hD hvA)
  have hdeg_nb : ∀ x ∈ amberNeighborFinset G D v, amberDegree G D x ≤ 4 := fun x hx ↦ by
    obtain ⟨hvx, hxA⟩ := mem_amberNeighborFinset.mp hx
    exact (amberDegree_le_degree hD hxA).trans (degree_le_four_of_adj hindep hvG5 hvx)
  obtain ⟨z, hz⟩ := Finset.one_le_card.mp (show 1 ≤ (amberNeighborFinset G D v).card by
    rw [← amberDegree_def]; omega)
  let X := amberBoundary G D v
  by_cases hzX : setDegree G X z = 0
  · have hzcl : (amberClosedNeighborFinset G D z).card <
        (amberClosedNeighborFinset G D v).card := by
      rw [card_amberClosedNeighborFinset G D z, card_amberClosedNeighborFinset G D v]
      have hz4 := hdeg_nb z hz
      omega
    have hne : (amberClosedNeighborFinset G D v \ amberClosedNeighborFinset G D z).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hzcl.not_ge (Finset.card_le_card hemp)
    obtain ⟨z', hz'diff⟩ := hne
    obtain ⟨hz'cl, hz'not⟩ := Finset.mem_sdiff.mp hz'diff
    have hz' : z' ∈ amberNeighborFinset G D v := by
      rcases mem_amberClosedNeighborFinset.mp hz'cl with rfl | ⟨hvz', hz'A⟩
      · exact (hz'not (mem_amberClosedNeighborFinset.mpr
          (Or.inr ⟨(mem_amberNeighborFinset.mp hz).1.symm, hvA⟩))).elim
      · exact mem_amberNeighborFinset.mpr ⟨hvz', hz'A⟩
    obtain ⟨hvz', hz'A⟩ := mem_amberNeighborFinset.mp hz'
    have hD' := exists_isPerfectMatching_union_pair hD hvz' hvD (notMem_of_mem_amberSet hD hz'A)
    let S : Set V := {v, z'}
    let R := (amberNeighborFinset G D v).erase z'
    have hzR : z ∈ R := Finset.mem_erase.mpr
      ⟨fun hzz' ↦ hz'not (hzz' ▸ self_mem_amberClosedNeighborFinset G D z), hz⟩
    have hzdeg0 : amberDegree G (D ∪ S) z = 0 := by
      refine amberDegree_eq_zero_iff.mpr fun w hwA hzw ↦ ?_
      obtain ⟨hwD, hwS⟩ := amberSet_union G D S ▸ hwA
      rw [mem_amberSet_iff] at hwS
      rcases mem_amberClosedNeighborFinset_or_mem_amberBoundary hz
          (mem_amberNeighborFinset.mpr ⟨hzw, hwD⟩) with hwcl | hwX
      · rcases mem_amberClosedNeighborFinset.mp hwcl with rfl | ⟨hvw, -⟩
        · exact hwS z' (Or.inr rfl) hvz'.symm
        · exact hwS v (Or.inl rfl) hvw
      · exact setDegree_eq_zero_iff.mp hzX w hwX hzw
    have hfz : pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z = 45 :=
      pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' (mem_amberNeighborFinset.mp hz).2
        ⟨v, Or.inl rfl, (mem_amberNeighborFinset.mp hz).1⟩ hzdeg0
    have hRcard : 3 ≤ (R.erase z).card := by
      have hc1 : R.card + 1 = (amberNeighborFinset G D v).card := Finset.card_erase_add_one hz'
      have hc2 : (R.erase z).card + 1 = R.card := Finset.card_erase_add_one hzR
      rw [← amberDegree_def] at hc1
      omega
    have hRsum : 14 * (R.erase z).card ≤ ∑ x ∈ R.erase z,
        (pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x) := by
      refine mul_card_le_sum fun x hx ↦ ?_
      have hxN : x ∈ amberNeighborFinset G D v :=
        Finset.erase_subset z' _ (Finset.erase_subset z _ hx)
      obtain ⟨hvx, hxA⟩ := mem_amberNeighborFinset.mp hxN
      have hxle := amberDegree_union_add_one_le_of_adj_mem
        (exists_isPerfectMatching_induce_pair hvz') hvx.symm hvA (Or.inl rfl)
      have hx4 := hdeg_nb x hxN
      exact fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three hD' hxA
        ⟨v, Or.inl rfl, hvx⟩ (by omega)
    have hRsplit := (Finset.add_sum_erase R
      (fun x ↦ pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x) hzR).symm
    refine false_of_pair_bounds hD hno hvD hz' (Finset.empty_subset _) (Finset.notMem_empty v) ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ x ∈ R, (pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x)) +
      (∑ y ∈ (amberBoundary G D v).filter (G.Adj z'),
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · obtain ⟨hvz, hzA⟩ := mem_amberNeighborFinset.mp hz
    have hD' := exists_isPerfectMatching_union_pair hD hvz hvD (notMem_of_mem_amberSet hD hzA)
    let S : Set V := {v, z}
    let R := (amberNeighborFinset G D v).erase z
    let T := X.filter (G.Adj z)
    have hRcard : 4 ≤ R.card := by
      have hc : R.card + 1 = (amberNeighborFinset G D v).card := Finset.card_erase_add_one hz
      rw [← amberDegree_def] at hc
      omega
    have hTcard : 1 ≤ T.card := by
      rw [← setDegree_def G X z]; omega
    have hRsum : 14 * R.card ≤ ∑ x ∈ R,
        (pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x) := by
      refine mul_card_le_sum fun x hx ↦ ?_
      have hxN : x ∈ amberNeighborFinset G D v := Finset.erase_subset z _ hx
      obtain ⟨hvx, hxA⟩ := mem_amberNeighborFinset.mp hxN
      have hxle := amberDegree_union_add_one_le_of_adj_mem
        (exists_isPerfectMatching_induce_pair hvz) hvx.symm hvA (Or.inl rfl)
      have hx4 := hdeg_nb x hxN
      exact fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three hD' hxA
        ⟨v, Or.inl rfl, hvx⟩ (by omega)
    have hTsum : 12 * T.card ≤ ∑ y ∈ T,
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
      refine mul_card_le_sum fun y hy ↦ ?_
      obtain ⟨hyX, hzy⟩ := Finset.mem_filter.mp hy
      exact twelve_le_pdVertexWeight_sub_of_mem_amberSet hD' (mem_amberBoundary.mp hyX).1
        ⟨z, Or.inr rfl, hzy⟩
    refine false_of_pair_bounds hD hno hvD hz (Finset.empty_subset _) (Finset.notMem_empty v) ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ x ∈ R, (pdVertexWeight G D x - pdVertexWeight G (D ∪ S) x)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega

/-- When $\{v \mid 5 \le \deg_G(v)\}$ is independent in `G`, `G[D]` admits a perfect matching,
and `G` contains no $D$-desirable set, every amber vertex in $G_D$ has amber-degree at most `3`
($\Delta_A(A) \le 3$). -/
theorem maxAmberDegreeAmber_le_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeAmber G D ≤ 3 := by
  classical
  have hΔA := maxAmberDegreeAmber_le_four hindep hD hno
  by_contra hlt
  obtain ⟨v, hvF, hvdeg⟩ := exists_mem_amberFinset_amberDegree_eq_of_one_le (G := G) (S := D)
    (by omega)
  have hvA : v ∈ amberSet G D := mem_amberFinset.mp hvF
  have hvD : v ∉ D := notMem_of_mem_amberSet hD hvA
  have hv4 : amberDegree G D v = 4 := by omega
  let X := amberBoundary G D v
  obtain ⟨v', hv', hv'max⟩ := exists_mem_amberNeighborFinset_max_setDegree X
    (by omega : 1 ≤ amberDegree G D v)
  obtain ⟨hvv', hv'A⟩ := mem_amberNeighborFinset.mp hv'
  have hD' := exists_isPerfectMatching_union_pair hD hvv' hvD (notMem_of_mem_amberSet hD hv'A)
  let S : Set V := {v, v'}
  let R := (amberNeighborFinset G D v).erase v'
  let T := X.filter (G.Adj v')
  have hRcard : R.card = 3 := by
    have hc : R.card + 1 = (amberNeighborFinset G D v).card := Finset.card_erase_add_one hv'
    rw [← amberDegree_def, hv4] at hc
    omega
  have hTcard : T.card = setDegree G X v' := (setDegree_def G X v').symm
  have hTsum : 14 * T.card ≤ ∑ y ∈ T,
      (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
    refine mul_card_le_sum fun y hy ↦ ?_
    obtain ⟨hyX, hv'y⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyA, hyS, hyle⟩ := amberBoundary_filter_drop_aux hv' hyX hv'y
    have hy4 := (amberDegree_le_maxAmberDegreeAmber hyA).trans hΔA
    exact fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three hD' hyA hyS (by omega)
  obtain h0 | h1 | h2 :
      setDegree G X v' = 0 ∨ setDegree G X v' = 1 ∨ 2 ≤ setDegree G X v' := by omega
  · have hRsum : 45 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset v' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hv' hzN
      have hzX := hv'max z hzN
      have hzdeg0 : amberDegree G (D ∪ S) z = 0 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G X z at hzle
        omega
      rw [pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hzA hzS hzdeg0]
    refine false_of_pair_bounds hD hno hvD hv' (Finset.empty_subset _) (Finset.notMem_empty v) ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · have hRsum : 18 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset v' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hv' hzN
      have hzX := hv'max z hzN
      have hzdeg1 : amberDegree G (D ∪ S) z ≤ 1 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G X z at hzle
        omega
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' hzA hzS hzdeg1
    refine false_of_pair_bounds hD hno hvD hv' (Finset.empty_subset _) (Finset.notMem_empty v) ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · have hRsum : 14 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset v' _ hz
      obtain ⟨hvz, hzA⟩ := mem_amberNeighborFinset.mp hzN
      have hzle := amberDegree_union_add_one_le_of_adj_mem
        (exists_isPerfectMatching_induce_pair hvv') hvz.symm hvA (Or.inl rfl)
      have hz4 := (amberDegree_le_maxAmberDegreeAmber hzA).trans hΔA
      exact fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three hD' hzA
        ⟨v, Or.inl rfl, hvz⟩ (by omega)
    refine false_of_pair_bounds hD hno hvD hv' (Finset.empty_subset _) (Finset.notMem_empty v) ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega

/-- When $\{v \mid 5 \le \deg_G(v)\}$ is independent in `G`, `G[D]` admits a perfect matching,
and `G` contains no $D$-desirable set, every beige vertex in $G_D$ has amber-degree at most `4`
($\Delta_A(B) \le 4$). -/
theorem maxAmberDegreeBeige_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeBeige G D ≤ 4 := by
  classical
  have hΔA := maxAmberDegreeAmber_le_three hindep hD hno
  by_contra hlt
  obtain ⟨w, hwF, hwdeg⟩ := exists_mem_beigeFinset_amberDegree_eq_of_one_le (G := G) (S := D)
    (by omega)
  have hwB : w ∈ beigeSet G D := mem_beigeFinset.mp hwF
  have hwD : w ∉ D := notMem_of_mem_beigeSet hwB
  have hw5 : 5 ≤ amberDegree G D w := by omega
  have hwwt : pdVertexWeight G D w = 33 :=
    pdVertexWeight_of_mem_beigeGeFour (mem_beigeGeFour.mpr ⟨hwB, by omega⟩)
  let Y := amberBoundary G D w
  obtain ⟨w', hw', hw'max⟩ := exists_mem_amberNeighborFinset_max_setDegree Y
    (by omega : 1 ≤ amberDegree G D w)
  obtain ⟨hww', hw'A⟩ := mem_amberNeighborFinset.mp hw'
  have hD' := exists_isPerfectMatching_union_pair hD hww' hwD (notMem_of_mem_amberSet hD hw'A)
  let S : Set V := {w, w'}
  let R := (amberNeighborFinset G D w).erase w'
  let T := Y.filter (G.Adj w')
  have hRcard : 4 ≤ R.card := by
    have hc : R.card + 1 = (amberNeighborFinset G D w).card := Finset.card_erase_add_one hw'
    rw [← amberDegree_def] at hc
    omega
  have hTcard : T.card = setDegree G Y w' := (setDegree_def G Y w').symm
  have hTsum : 16 * T.card ≤ ∑ y ∈ T,
      (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
    refine mul_card_le_sum fun y hy ↦ ?_
    obtain ⟨hyY, hw'y⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyA, hyS, hyle⟩ := amberBoundary_filter_drop_aux hw' hyY hw'y
    have hy3 := (amberDegree_le_maxAmberDegreeAmber hyA).trans hΔA
    exact sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two hD' hyA hyS (by omega)
  obtain h0 | h1 | h2 :
      setDegree G Y w' = 0 ∨ setDegree G Y w' = 1 ∨ 2 ≤ setDegree G Y w' := by omega
  · have hRsum : 45 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset w' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hw' hzN
      have hzY := hw'max z hzN
      have hzdeg0 : amberDegree G (D ∪ S) z = 0 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G Y z at hzle
        omega
      rw [pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hzA hzS hzdeg0]
    refine false_of_pair_bounds hD hno hwD hw' (Finset.empty_subset _) (Finset.notMem_empty w) ?_
    rw [hwwt]
    change 153 ≤ 33 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · have hRsum : 18 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset w' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hw' hzN
      have hzY := hw'max z hzN
      have hzdeg1 : amberDegree G (D ∪ S) z ≤ 1 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G Y z at hzle
        omega
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' hzA hzS hzdeg1
    refine false_of_pair_bounds hD hno hwD hw' (Finset.empty_subset _) (Finset.notMem_empty w) ?_
    rw [hwwt]
    change 153 ≤ 33 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · have hRsum : 14 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset w' _ hz
      obtain ⟨hwz, hzA⟩ := mem_amberNeighborFinset.mp hzN
      have hzle := (amberDegree_anti (G := G) (T := D ∪ S) Set.subset_union_left z).trans
        ((amberDegree_le_maxAmberDegreeAmber hzA).trans hΔA)
      exact fourteen_le_pdVertexWeight_sub_of_amberDegree_le_three hD' hzA
        ⟨w, Or.inl rfl, hwz⟩ hzle
    refine false_of_pair_bounds hD hno hwD hw' (Finset.empty_subset _) (Finset.notMem_empty w) ?_
    rw [hwwt]
    change 153 ≤ 33 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega

/-- When `4 ≤ G.minDegree`, $\{v \mid 5 \le \deg_G(v)\}$ is independent in `G`, `G[D]` admits a
perfect matching, and `G` contains no $D$-desirable set, every amber vertex in $G_D$ has
amber-degree at most `2` ($\Delta_A(A) \le 2$). -/
theorem maxAmberDegreeAmber_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeAmber G D ≤ 2 := by
  classical
  have hΔA := maxAmberDegreeAmber_le_three hindep hD hno
  have hΔB := maxAmberDegreeBeige_le_four hindep hD hno
  by_contra hlt
  obtain ⟨v, hvF, hvdeg⟩ := exists_mem_amberFinset_amberDegree_eq_of_one_le (G := G) (S := D)
    (by omega)
  have hvA : v ∈ amberSet G D := mem_amberFinset.mp hvF
  have hvD : v ∉ D := notMem_of_mem_amberSet hD hvA
  have hvnotB : v ∉ beigeFinset G D :=
    Finset.disjoint_left.mp (disjoint_amberFinset_beigeFinset G D) hvF
  have hv3 : amberDegree G D v = 3 := by omega
  have hbeige1 : ∀ u ∈ amberSet G D, 1 ≤ setDegree G (beigeFinset G D) u := fun u huA ↦ by
    rw [setDegree_beigeFinset_of_mem_amberSet huA]
    have hsum := amberDegree_add_beigeDegree_eq_degree hD huA
    have hu3 := (amberDegree_le_maxAmberDegreeAmber huA).trans hΔA
    have hu4 := hδ.trans (G.minDegree_le_degree u)
    omega
  let X := amberBoundary G D v
  obtain ⟨v', hv', hv'max⟩ := exists_mem_amberNeighborFinset_max_setDegree X
    (by omega : 1 ≤ amberDegree G D v)
  obtain ⟨hvv', hv'A⟩ := mem_amberNeighborFinset.mp hv'
  have hD' := exists_isPerfectMatching_union_pair hD hvv' hvD (notMem_of_mem_amberSet hD hv'A)
  let S : Set V := {v, v'}
  let R := (amberNeighborFinset G D v).erase v'
  let T := X.filter (G.Adj v')
  let U := amberClosedNeighborFinset G D v ∪ T
  have hRcard : R.card = 2 := by
    have hc : R.card + 1 = (amberNeighborFinset G D v).card := Finset.card_erase_add_one hv'
    rw [← amberDegree_def, hv3] at hc
    omega
  have hTcard : T.card = setDegree G X v' := (setDegree_def G X v').symm
  have hUcard : U.card = 4 + T.card := by
    have hd := (disjoint_amberClosedNeighborFinset_amberBoundary G D v).mono_right
      (Finset.filter_subset (G.Adj v') X)
    rw [Finset.card_union_of_disjoint hd, card_amberClosedNeighborFinset G D v, hv3]
  have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
    intro u hu
    rcases Finset.mem_union.mp hu with hucl | huT
    · rcases mem_amberClosedNeighborFinset.mp hucl with rfl | ⟨hvu, huA⟩
      · exact ⟨hvA, (G.mem_setNeighborSet S u).mpr ⟨v', Or.inr rfl, hvv'.symm⟩⟩
      · exact ⟨huA, (G.mem_setNeighborSet S u).mpr ⟨v, Or.inl rfl, hvu⟩⟩
    · obtain ⟨huX, hv'u⟩ := Finset.mem_filter.mp huT
      exact ⟨(mem_amberBoundary.mp huX).1, (G.mem_setNeighborSet S u).mpr ⟨v', Or.inr rfl, hv'u⟩⟩
  have hBdrop : 2 * ∑ u ∈ U, setDegree G (beigeFinset G D) u ≤
      ∑ b ∈ beigeFinset G D, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b) :=
    two_mul_sum_setDegree_le_sum_pdVertexWeight_sub hD hD' hΔB hUsub (Finset.Subset.refl _)
  have hUsum_ge : U.card ≤ ∑ u ∈ U, setDegree G (beigeFinset G D) u := by
    simpa only [one_mul] using mul_card_le_sum (T := U) fun u hu ↦ hbeige1 u (hUsub hu).1
  have hTsum : 16 * T.card ≤ ∑ y ∈ T,
      (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
    refine mul_card_le_sum fun y hy ↦ ?_
    obtain ⟨hyX, hv'y⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyA, hyS, hyle⟩ := amberBoundary_filter_drop_aux hv' hyX hv'y
    have hy3 := (amberDegree_le_maxAmberDegreeAmber hyA).trans hΔA
    exact sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two hD' hyA hyS (by omega)
  obtain h0 | h1 | h2 :
      setDegree G X v' = 0 ∨ setDegree G X v' = 1 ∨ 2 ≤ setDegree G X v' := by omega
  · have hRsum : 45 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset v' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hv' hzN
      have hzX := hv'max z hzN
      have hzdeg0 : amberDegree G (D ∪ S) z = 0 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G X z at hzle
        omega
      rw [pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hzA hzS hzdeg0]
    refine false_of_pair_bounds hD hno hvD hv' (Finset.empty_subset _) (Finset.notMem_empty v) ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · have hRge18 : ∀ z ∈ R, 18 ≤ pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z :=
        fun z hz ↦ by
      have hzN := Finset.erase_subset v' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hv' hzN
      have hzX := hv'max z hzN
      have hzdeg1 : amberDegree G (D ∪ S) z ≤ 1 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G X z at hzle
        omega
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' hzA hzS hzdeg1
    by_cases h6 : 6 ≤ ∑ u ∈ U, setDegree G (beigeFinset G D) u
    · have hRsum : 18 * R.card ≤ ∑ z ∈ R,
          (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := mul_card_le_sum hRge18
      refine false_of_pair_bounds hD hno hvD hv' (Finset.Subset.refl _) hvnotB ?_
      rw [pdVertexWeight_of_mem_amberSet hvA]
      change 153 ≤ 45 + 45 +
        (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
        (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) +
        (∑ b ∈ beigeFinset G D, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b))
      omega
    · have hl5 : ∑ u ∈ U, setDegree G (beigeFinset G D) u = 5 := by omega
      have hdeg3 : ∀ w ∈ amberNeighborFinset G D v, amberDegree G D w = 3 := fun w hw ↦ by
        have hwU : w ∈ U := Finset.mem_union_left T
          (amberNeighborFinset_subset_amberClosedNeighborFinset G D v hw)
        have hwB1 : setDegree G (beigeFinset G D) w ≤ 1 := by
          by_contra hwgt
          have her := (Finset.add_sum_erase U (setDegree G (beigeFinset G D)) hwU).symm
          have hersum : 1 * (U.erase w).card ≤
              ∑ u ∈ U.erase w, setDegree G (beigeFinset G D) u :=
            mul_card_le_sum fun u hu ↦ hbeige1 u (hUsub (Finset.erase_subset w U hu)).1
          have herc : (U.erase w).card + 1 = U.card := Finset.card_erase_add_one hwU
          omega
        have hwA : w ∈ amberSet G D := (mem_amberNeighborFinset.mp hw).2
        rw [setDegree_beigeFinset_of_mem_amberSet hwA] at hwB1
        have hsum := amberDegree_add_beigeDegree_eq_degree hD hwA
        have hw3 := (amberDegree_le_maxAmberDegreeAmber hwA).trans hΔA
        have hw4 := hδ.trans (G.minDegree_le_degree w)
        omega
      obtain ⟨z₀, hz₀R, hz₀X⟩ :=
        exists_setDegree_amberBoundary_eq_zero_of_three hvA hv3 hv' h1 hv'max hdeg3
      obtain ⟨hz₀A, hz₀S, hz₀le⟩ := amberNeighbor_drop_aux hv' (Finset.erase_subset v' _ hz₀R)
      have hz₀deg0 : amberDegree G (D ∪ S) z₀ = 0 := by
        have hz₀X' : setDegree G X z₀ = 0 := hz₀X
        change amberDegree G (D ∪ S) z₀ ≤ setDegree G X z₀ at hz₀le
        omega
      have hfz₀ : pdVertexWeight G D z₀ - pdVertexWeight G (D ∪ S) z₀ = 45 :=
        pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hz₀A hz₀S hz₀deg0
      have hRsplit := (Finset.add_sum_erase R
        (fun z ↦ pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) hz₀R).symm
      have hRer : 18 * (R.erase z₀).card ≤ ∑ z ∈ R.erase z₀,
          (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) :=
        mul_card_le_sum fun z hz ↦ hRge18 z (Finset.erase_subset z₀ R hz)
      have hRerc : (R.erase z₀).card + 1 = R.card := Finset.card_erase_add_one hz₀R
      refine false_of_pair_bounds hD hno hvD hv' (Finset.Subset.refl _) hvnotB ?_
      rw [pdVertexWeight_of_mem_amberSet hvA]
      change 153 ≤ 45 + 45 +
        (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
        (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) +
        (∑ b ∈ beigeFinset G D, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b))
      omega
  · have hRsum : 16 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset v' _ hz
      obtain ⟨hvz, hzA⟩ := mem_amberNeighborFinset.mp hzN
      have hzle := amberDegree_union_add_one_le_of_adj_mem
        (exists_isPerfectMatching_induce_pair hvv') hvz.symm hvA (Or.inl rfl)
      have hz3 := (amberDegree_le_maxAmberDegreeAmber hzA).trans hΔA
      exact sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two hD' hzA
        ⟨v, Or.inl rfl, hvz⟩ (by omega)
    refine false_of_pair_bounds hD hno hvD hv' (Finset.Subset.refl _) hvnotB ?_
    rw [pdVertexWeight_of_mem_amberSet hvA]
    change 153 ≤ 45 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) +
      (∑ b ∈ beigeFinset G D, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b))
    omega

/-- When `4 ≤ G.minDegree`, $\{v \mid 5 \le \deg_G(v)\}$ is independent in `G`, `G[D]` admits a
perfect matching, and `G` contains no $D$-desirable set, every beige vertex in $G_D$ has
amber-degree at most `3` ($\Delta_A(B) \le 3$). -/
theorem maxAmberDegreeBeige_le_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V}
    (hδ : 4 ≤ G.minDegree)
    (hindep : G.IsIndepSet {v : V | 5 ≤ G.degree v})
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hno : ¬ ∃ S, IsDesirableSet G D S) :
    maxAmberDegreeBeige G D ≤ 3 := by
  classical
  have hΔB := maxAmberDegreeBeige_le_four hindep hD hno
  have hΔA := maxAmberDegreeAmber_le_two hδ hindep hD hno
  by_contra hlt
  obtain ⟨w, hwF, hwdeg⟩ := exists_mem_beigeFinset_amberDegree_eq_of_one_le (G := G) (S := D)
    (by omega)
  have hwB : w ∈ beigeSet G D := mem_beigeFinset.mp hwF
  have hwD : w ∉ D := notMem_of_mem_beigeSet hwB
  have hw4 : amberDegree G D w = 4 := by omega
  have hwwt : pdVertexWeight G D w = 33 :=
    pdVertexWeight_of_mem_beigeOfDeg_four (mem_beigeOfDeg.mpr ⟨hwB, hw4⟩)
  have hbeige2 : ∀ u ∈ amberSet G D, 2 ≤ setDegree G (beigeFinset G D) u := fun u huA ↦ by
    rw [setDegree_beigeFinset_of_mem_amberSet huA]
    have hsum := amberDegree_add_beigeDegree_eq_degree hD huA
    have hu2 := (amberDegree_le_maxAmberDegreeAmber huA).trans hΔA
    have hu4 := hδ.trans (G.minDegree_le_degree u)
    omega
  let Y := amberBoundary G D w
  obtain ⟨w', hw', hw'max⟩ := exists_mem_amberNeighborFinset_max_setDegree Y
    (by omega : 1 ≤ amberDegree G D w)
  obtain ⟨hww', hw'A⟩ := mem_amberNeighborFinset.mp hw'
  have hD' := exists_isPerfectMatching_union_pair hD hww' hwD (notMem_of_mem_amberSet hD hw'A)
  let S : Set V := {w, w'}
  let R := (amberNeighborFinset G D w).erase w'
  let T := Y.filter (G.Adj w')
  have hRcard : R.card = 3 := by
    have hc : R.card + 1 = (amberNeighborFinset G D w).card := Finset.card_erase_add_one hw'
    rw [← amberDegree_def, hw4] at hc
    omega
  have hTcard : T.card = setDegree G Y w' := (setDegree_def G Y w').symm
  by_cases hY0 : setDegree G Y w' = 0
  · have hRsum : 45 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset w' _ hz
      obtain ⟨hzA, hzS, hzle⟩ := amberNeighbor_drop_aux hw' hzN
      have hzY := hw'max z hzN
      have hzdeg0 : amberDegree G (D ∪ S) z = 0 := by
        change amberDegree G (D ∪ S) z ≤ setDegree G Y z at hzle
        omega
      rw [pdVertexWeight_sub_eq_of_amberDegree_eq_zero hD' hzA hzS hzdeg0]
    refine false_of_pair_bounds hD hno hwD hw' (Finset.empty_subset _) (Finset.notMem_empty w) ?_
    rw [hwwt]
    change 153 ≤ 33 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) + 0
    omega
  · let B₀ := (beigeFinset G D).erase w
    let U := amberNeighborFinset G D w ∪ T
    have hBeq : beigeFinset G D = ({w} : Finset V) ∪ B₀ := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, B₀, Finset.mem_erase]
      exact ⟨fun hx ↦ by by_cases hxw : x = w <;> simp [hx, hxw],
        fun h ↦ h.elim (fun hxw ↦ hxw ▸ hwF) And.right⟩
    have hd_wB₀ : Disjoint ({w} : Finset V) B₀ :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase w _)
    have hd_NT : Disjoint (amberNeighborFinset G D w) T :=
      (disjoint_amberClosedNeighborFinset_amberBoundary G D w).mono
        (amberNeighborFinset_subset_amberClosedNeighborFinset G D w) (Finset.filter_subset _ _)
    have hUsub : (U : Set V) ⊆ amberSet G D ∩ G.setNeighborSet S := by
      intro u hu
      rcases Finset.mem_union.mp hu with huN | huT
      · obtain ⟨hwu, huA⟩ := mem_amberNeighborFinset.mp huN
        exact ⟨huA, (G.mem_setNeighborSet S u).mpr ⟨w, Or.inl rfl, hwu⟩⟩
      · obtain ⟨huY, hw'u⟩ := Finset.mem_filter.mp huT
        exact ⟨(mem_amberBoundary.mp huY).1,
          (G.mem_setNeighborSet S u).mpr ⟨w', Or.inr rfl, hw'u⟩⟩
    have hBdrop : 2 * ∑ u ∈ U, setDegree G B₀ u ≤
        ∑ b ∈ B₀, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b) :=
      two_mul_sum_setDegree_le_sum_pdVertexWeight_sub hD hD' hΔB hUsub (Finset.erase_subset w _)
    have hN_B₀ : 1 * (amberNeighborFinset G D w).card ≤
        ∑ u ∈ amberNeighborFinset G D w, setDegree G B₀ u := by
      refine mul_card_le_sum fun u hu ↦ ?_
      have hu2 := hbeige2 u (mem_amberNeighborFinset.mp hu).2
      rw [hBeq, setDegree_union hd_wB₀] at hu2
      have hle1 := setDegree_singleton_le_one G u w
      omega
    have hT_B₀ : 2 * T.card ≤ ∑ y ∈ T, setDegree G B₀ y := by
      refine mul_card_le_sum fun y hy ↦ ?_
      obtain ⟨hyY, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyA, hynotcl, -⟩ := mem_amberBoundary.mp hyY
      have hy2 := hbeige2 y hyA
      have hwy0 : setDegree G {w} y = 0 := setDegree_eq_zero_iff.mpr fun x hx hyx ↦ by
        rw [Finset.mem_singleton.mp hx] at hyx
        exact hynotcl (mem_amberClosedNeighborFinset.mpr (Or.inr ⟨hyx.symm, hyA⟩))
      rw [hBeq, setDegree_union hd_wB₀, hwy0, zero_add] at hy2
      exact hy2
    have hU_B₀ : ∑ u ∈ U, setDegree G B₀ u =
        (∑ u ∈ amberNeighborFinset G D w, setDegree G B₀ u) + (∑ y ∈ T, setDegree G B₀ y) :=
      Finset.sum_union hd_NT
    have hNcard : (amberNeighborFinset G D w).card = 4 := by rw [← amberDegree_def, hw4]
    have hRsum : 16 * R.card ≤ ∑ z ∈ R,
        (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z) := by
      refine mul_card_le_sum fun z hz ↦ ?_
      have hzN := Finset.erase_subset w' _ hz
      obtain ⟨hwz, hzA⟩ := mem_amberNeighborFinset.mp hzN
      have hzle := (amberDegree_anti (G := G) (T := D ∪ S) Set.subset_union_left z).trans
        ((amberDegree_le_maxAmberDegreeAmber hzA).trans hΔA)
      exact sixteen_le_pdVertexWeight_sub_of_amberDegree_le_two hD' hzA
        ⟨w, Or.inl rfl, hwz⟩ hzle
    have hTsum : 18 * T.card ≤ ∑ y ∈ T,
        (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y) := by
      refine mul_card_le_sum fun y hy ↦ ?_
      obtain ⟨hyY, hw'y⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyA, hyS, hyle⟩ := amberBoundary_filter_drop_aux hw' hyY hw'y
      have hy2 := (amberDegree_le_maxAmberDegreeAmber hyA).trans hΔA
      exact eighteen_le_pdVertexWeight_sub_of_amberDegree_le_one hD' hyA hyS (by omega)
    refine false_of_pair_bounds hD hno hwD hw' (Finset.erase_subset w _)
      (Finset.notMem_erase w _) ?_
    rw [hwwt]
    change 153 ≤ 33 + 45 +
      (∑ z ∈ R, (pdVertexWeight G D z - pdVertexWeight G (D ∪ S) z)) +
      (∑ y ∈ T, (pdVertexWeight G D y - pdVertexWeight G (D ∪ S) y)) +
      (∑ b ∈ B₀, (pdVertexWeight G D b - pdVertexWeight G (D ∪ S) b))
    omega

end Papers.arxiv_2505_01815
