module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kinkar Chandra Das, Akbar Ali, "On the
   Augmented Sombor Index of Graphs", arXiv:2512.00618, https://arxiv.org/abs/2512.00618.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00618.ExtremalJoin

import Papers.arxiv_2512_00618.ConnectivityBounds
import Papers.arxiv_2512_00618.EdgeDeletion

/-!
# Extremal Augmented Sombor Index by Vertex and Edge Connectivity

Sharp upper bounds and equality characterizations for the augmented Sombor (ASO) index
`SimpleGraph.augmentedSomborIndex` of connected finite graphs of order $n \ge 4$ with prescribed
vertex connectivity $k$ or edge connectivity $k'$, together with structural connectivity bridges,
joint intended-domain witnesses, and counterexamples to proof-step inequalities from the source.

## Main declarations

- **Connectivity structural bridges**:
  - `Papers.arxiv_2512_00618.Connected.one_le_vertexConnectivity`
  - `Papers.arxiv_2512_00618.Connected.one_le_edgeConnectivity`
  - `Papers.arxiv_2512_00618.IsVertexConnected.eq_top_of_card_sub_one`
  - `Papers.arxiv_2512_00618.minDegree_eq_card_sub_one_iff_eq_top`
  - `Papers.arxiv_2512_00618.exists_two_comp_partition_of_vertexConnectivity_le`
- **Extremal bound for vertex connectivity**:
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_le_of_vertexConnectivity`
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity`
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_le`
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_eq`
- **Extremal bound for edge connectivity**:
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_le_of_edgeConnectivity`
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity`
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity_le`
  - `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity_eq`
- **Joint intended-domain witnesses and proof-step counterexamples**:
  - `Papers.arxiv_2512_00618.connMaxAsoGraph_five_two_witness`
  - `Papers.arxiv_2512_00618.cycleGraph_five_witness`
  - `Papers.arxiv_2512_00618.completeGraph_four_witness`
  - `Papers.arxiv_2512_00618.not_augmentedSomborRatio_sub_two_self_gt_sub_four_sub_one_at_seven`
  - `Papers.arxiv_2512_00618.not_augmentedSomborRatio_sub_two_self_gt_sub_four_sub_one_at_eight`
  - `Papers.arxiv_2512_00618.not_phi_deriv_denom_replace_at_seven`

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Section 4,
line 493 and lines 498–659):
- Lines 500–598 (`\label{k0}`, `\eqref{1k2}`):
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_le_of_vertexConnectivity`,
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity`,
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_le`,
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_eq`.
- Lines 604–658 (`\label{1k2-e}`, `\eqref{1k2-e}`):
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_le_of_edgeConnectivity`,
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity`,
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity_le`,
  `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity_eq`.

## Source discrepancies

1. **Comparison $\sqrt{h(n - 2, n - 2)} > \sqrt{h(n - 4, n - 1)}$ at $n = 7, 8$
   (`arXiv:2512.00618v1`, `arXiv_version.tex`, lines 588–589, `\eqref{Eq-con-last}`)**: Citing
   `\label{ee1}` (stated for $n > 8$), the step $\sqrt{h(n - 2, n - 2)} > \sqrt{h(n - 4, n - 1)}$
   in lines 588–589 reverses at $n = 7$ ($h(5, 5) = 25 / 4 < 45 / 7 = h(3, 6)$, witnessed by
   `Papers.arxiv_2512_00618.not_augmentedSomborRatio_sub_two_self_gt_sub_four_sub_one_at_seven`)
   and at $n = 8$ ($h(6, 6) = 36 / 5 < 65 / 9 = h(4, 7)$, witnessed by
   `Papers.arxiv_2512_00618.not_augmentedSomborRatio_sub_two_self_gt_sub_four_sub_one_at_eight`).
   The endpoint positivity $\phi(n - 4) > 0$ nevertheless holds for all $n \ge 7$
   (`Papers.arxiv_2512_00618.conn_ineq_connectivity_01`).
2. **Denominator and numerator replacements at $n = 7$ (`arXiv:2512.00618v1`, `arXiv_version.tex`,
   lines 581, 583)**:
   Replacing $(2n - 7)^{3/2}$ by $(2n - 8)^{3/2}$ in line 581 (and $\sqrt{2(n - 3)}$ by
   $2\sqrt{n - 4}$ in line 583) reverses the strict inequality at $n = 7$ because
   $2n^2 - 20n + 39 = -3 < 0$ when $n = 7$ (witnessed by
   `Papers.arxiv_2512_00618.not_phi_deriv_denom_replace_at_seven`); $\phi'(n - 4) < 0$ remains
   true for all $n \ge 7$ (`Papers.arxiv_2512_00618.conn_ineq_connectivity_01`).
-/

public section

namespace Papers.arxiv_2512_00618

open scoped Finset
open SimpleGraph

/-! ### 1. Connectivity Structural Bridges -/

section ConnectivityBridges

/-- Every connected finite graph on at least `2` vertices has vertex connectivity at least `1`. -/
theorem Connected.one_le_vertexConnectivity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCard : 2 ≤ Fintype.card V) : 1 ≤ G.vertexConnectivity := by
  have : Nonempty V := hConn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (isVertexConnected_iff_le_vertexConnectivity 1).mp
    (isVertexConnected_one.mpr ⟨hConn, inferInstance⟩)

/-- Every connected finite graph on at least `2` vertices has edge connectivity at least `1`. -/
theorem Connected.one_le_edgeConnectivity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCard : 2 ≤ Fintype.card V) : 1 ≤ G.edgeConnectivity :=
  (Connected.one_le_vertexConnectivity hConn hCard).trans vertexConnectivity_le_edgeConnectivity

/-- Any `(Fintype.card V - 1)`-vertex-connected finite graph on at least `2` vertices is
complete. -/
theorem IsVertexConnected.eq_top_of_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hCard : 2 ≤ Fintype.card V) (hConn : G.IsVertexConnected (Fintype.card V - 1)) :
    G = ⊤ := by
  classical
  ext u v
  refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
  let S : Finset V := Finset.univ \ {u, v}
  have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hScard : S.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hpair]
  have hs_lt : (S : Set V).encard < ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, hScard]
    exact_mod_cast (by omega : Fintype.card V - 2 < Fintype.card V - 1)
  have hpre := (isVertexConnected_iff.mp hConn).2 hs_lt
  have hu : u ∈ (S : Set V)ᶜ := by simp [S]
  have hv : v ∈ (S : Set V)ᶜ := by simp [S]
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
  have hp_ne : ¬ p.Nil := Walk.not_nil_of_ne (fun h ↦ huv (congrArg Subtype.val h))
  have hadj := p.adj_snd hp_ne
  have hp_mem : p.snd.1 = u ∨ p.snd.1 = v := by
    have hm : p.snd.1 ∉ S := p.snd.2
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_not] at hm
    exact hm
  rcases hp_mem with hpu | hpv
  · exact absurd (Subtype.ext hpu.symm) hadj.ne
  · exact hpv ▸ hadj

/-- A finite nonempty graph has minimum degree `Fintype.card V - 1` if and only if it is
complete. -/
theorem minDegree_eq_card_sub_one_iff_eq_top {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.minDegree = Fintype.card V - 1 ↔ G = ⊤ := by
  constructor
  · intro hmin
    ext u v
    refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
    have hle : Fintype.card V - 1 ≤ G.degree u := hmin ▸ G.minDegree_le_degree u
    have hlt : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    have hdeg : G.degree u = Fintype.card V - 1 := by omega
    exact (G.degree_eq_card_sub_one u).mp hdeg huv
  · rintro rfl
    refine le_antisymm (Nat.le_sub_one_of_lt (minDegree_lt_card _)) ?_
    refine le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
    have hdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 :=
      ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ hvw ↦ hvw
    omega

/-- A finite graph on at least `4` vertices with vertex connectivity `k ≤ Fintype.card V - 2`
admits a partition `V = A ∪ B ∪ S` into pairwise disjoint finsets with `1 ≤ A.card ≤ B.card`,
`S.card = k`, and no edges between `A` and `B`. -/
theorem exists_two_comp_partition_of_vertexConnectivity_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hCard : 4 ≤ Fintype.card V)
    {k : ℕ} (hk_eq : G.vertexConnectivity = (k : ℕ∞)) (hk_le : k ≤ Fintype.card V - 2) :
    ∃ A B S : Finset V,
      Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ 1 ≤ A.card ∧ A.card ≤ B.card ∧ S.card = k ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hk_conn : G.IsVertexConnected k :=
    (isVertexConnected_iff_le_vertexConnectivity k).mpr hk_eq.symm.le
  have hnot_conn : ¬ G.IsVertexConnected ((k + 1 : ℕ) : ℕ∞) := by
    rw [isVertexConnected_iff_le_vertexConnectivity (k + 1), hk_eq]
    exact_mod_cast (by omega : ¬ (k + 1 ≤ k))
  rw [isVertexConnected_iff] at hnot_conn
  have hcard_enat : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : k + 1 + 1 ≤ Fintype.card V)
  have hnot_pre :
      ∃ s : Set V, s.encard < ((k + 1 : ℕ) : ℕ∞) ∧ ¬ (G.induce sᶜ).Preconnected := by
    push Not at hnot_conn
    exact hnot_conn hcard_enat
  obtain ⟨s, hs_lt, hs_not_pre⟩ := hnot_pre
  let S : Finset V := s.toFinset
  have hS_coe : (S : Set V) = s := Set.coe_toFinset s
  have hS_lt : S.card < k + 1 := by
    have : (S.card : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, hS_coe]
    exact_mod_cast this
  have hS_ge : k ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hs_lt_k : s.encard < (k : ℕ∞) := by
      rw [← hS_coe, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    exact hs_not_pre ((isVertexConnected_iff.mp hk_conn).2 hs_lt_k)
  have hS_card : S.card = k := by omega
  let G' := G.induce (S : Set V)ᶜ
  have hG'_not_pre : ¬ G'.Preconnected := fun h ↦
    hs_not_pre ((congrArg (fun t : Set V ↦ (G.induce tᶜ).Preconnected) hS_coe).mp h)
  obtain ⟨x, y, hxy_not_reach⟩ : ∃ x y : ↑(S : Set V)ᶜ, ¬ G'.Reachable x y := by
    simpa [Preconnected] using hG'_not_pre
  let cx := G'.connectedComponentMk x
  let cy := G'.connectedComponentMk y
  have hcx_ne_cy : cx ≠ cy := fun heq ↦ hxy_not_reach (ConnectedComponent.exact heq)
  let _instFintypeCC : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  have hneCC : Nonempty G'.ConnectedComponent := ⟨cx⟩
  let comp : G'.ConnectedComponent → Finset V := fun c ↦
    Finset.univ.filter fun v ↦ ∃ hv : v ∈ (S : Set V)ᶜ, G'.connectedComponentMk ⟨v, hv⟩ = c
  have hcomp_sub : ∀ c, comp c ⊆ Finset.univ \ S := fun c v hv ↦ by
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hv_compl, _⟩ := hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_compl⟩
  have hcomp_ne : ∀ c, (comp c).Nonempty := fun c ↦ by
    obtain ⟨u, hu⟩ := c.nonempty_supp
    refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2, ?_⟩⟩
    exact (ConnectedComponent.mem_supp_iff c u).mp hu
  have hcomp_disj : ∀ {c₁ c₂}, c₁ ≠ c₂ → Disjoint (comp c₁) (comp c₂) := fun hne ↦ by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨_, hc1⟩ := hv₁
    obtain ⟨_, hc2⟩ := hv₂
    exact hne (hc1.symm.trans hc2)
  obtain ⟨c₁, -, hc₁_min⟩ := Finset.univ.exists_min_image (fun c ↦ (comp c).card)
    (Finset.univ_nonempty (α := G'.ConnectedComponent))
  obtain ⟨c₂, hc₂_ne⟩ : ∃ c₂ : G'.ConnectedComponent, c₂ ≠ c₁ := by
    by_cases h : cx = c₁
    · exact ⟨cy, fun heq ↦ hcx_ne_cy (h.trans heq.symm)⟩
    · exact ⟨cx, h⟩
  let A : Finset V := comp c₁
  let B : Finset V := (Finset.univ \ S) \ A
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ hvA hvB ↦ (Finset.mem_sdiff.mp hvB).2 hvA
  have hAS_disj : Disjoint A S :=
    Finset.disjoint_left.mpr fun v hvA hvS ↦ (Finset.mem_sdiff.mp (hcomp_sub c₁ hvA)).2 hvS
  have hBS_disj : Disjoint B S :=
    Finset.disjoint_left.mpr fun v hvB hvS ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).2 hvS
  have hUnion : A ∪ B ∪ S = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, B, Finset.mem_sdiff]
    by_cases hvS : v ∈ S
    · exact Or.inr hvS
    · by_cases hvA : v ∈ A
      · exact Or.inl (Or.inl hvA)
      · exact Or.inl (Or.inr ⟨⟨trivial, hvS⟩, hvA⟩)
  have hA_ge : 1 ≤ A.card := Finset.one_le_card.mpr (hcomp_ne c₁)
  have hc2_sub_B : comp c₂ ⊆ B := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨hcomp_sub c₂ hv, ?_⟩
    exact Finset.disjoint_left.mp (hcomp_disj hc₂_ne) hv
  have hA_le_B : A.card ≤ B.card :=
    (hc₁_min c₂ (Finset.mem_univ c₂)).trans (Finset.card_le_card hc2_sub_B)
  refine ⟨A, B, S, hAB_disj, hAS_disj, hBS_disj, hUnion, hA_ge, hA_le_B, hS_card, ?_⟩
  intro a ha b hb hadj
  simp only [A, comp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨ha_compl, hca⟩ := ha
  have hb_compl : b ∈ (S : Set V)ᶜ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
  have hb_notA : b ∉ A := (Finset.mem_sdiff.mp hb).2
  have hreach : G'.Adj ⟨a, ha_compl⟩ ⟨b, hb_compl⟩ := hadj
  have hcb : G'.connectedComponentMk ⟨b, hb_compl⟩ = c₁ :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj hreach).symm.trans hca
  exact hb_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_compl, hcb⟩)

private def twoCompJoinGraphOn {V : Type*} (A B : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
  symm.symm _ _ h := ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma le_twoCompJoinGraphOn {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G ≤ twoCompJoinGraphOn A B := by
  intro u v huv
  refine ⟨huv.ne, ?_⟩
  rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
  · exact hno u hu v hv huv
  · exact hno v hv u hu huv.symm

private noncomputable def twoCompJoinGraphOnIso {V : Type*} [Fintype V] [DecidableEq V]
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hUnion : A ∪ B ∪ S = Finset.univ) :
    twoCompJoinGraphOn A B ≃g connTwoCompJoinGraph A.card B.card S.card := by
  classical
  let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hinv_A : ∀ i : Fin A.card, (eA.symm i).1 ∈ A := fun i ↦ (eA.symm i).2
  have hinv_B : ∀ j : Fin B.card, (eB.symm j).1 ∈ B := fun j ↦ (eB.symm j).2
  have hinv_S : ∀ m : Fin S.card, (eS.symm m).1 ∈ S := fun m ↦ (eS.symm m).2
  let inv : (Fin A.card ⊕ Fin B.card) ⊕ Fin S.card → V
    | .inl (.inl i) => (eA.symm i).1
    | .inl (.inr j) => (eB.symm j).1
    | .inr m => (eS.symm m).1
  let fwd : V → (Fin A.card ⊕ Fin B.card) ⊕ Fin S.card := fun v ↦
    if hvA : v ∈ A then .inl (.inl (eA ⟨v, hvA⟩))
    else if hvB : v ∈ B then .inl (.inr (eB ⟨v, hvB⟩))
    else .inr (eS ⟨v, by
      have huniv : v ∈ A ∪ B ∪ S := hUnion ▸ Finset.mem_univ v
      simp only [Finset.mem_union] at huniv
      rcases huniv with (h | h) | h
      · exact (hvA h).elim
      · exact (hvB h).elim
      · exact h⟩)
  let eqv : (Fin A.card ⊕ Fin B.card) ⊕ Fin S.card ≃ V :=
    { toFun := inv
      invFun := fwd
      left_inv := fun x ↦ by
        rcases x with (i | j) | m
        · have hA := hinv_A i
          simp only [fwd, inv, hA, ↓reduceDIte, Subtype.coe_eta, eA.apply_symm_apply]
        · have hB := hinv_B j
          have hnA : (eB.symm j).1 ∉ A := Finset.disjoint_right.mp hAB hB
          simp only [fwd, inv, hnA, ↓reduceDIte, hB, Subtype.coe_eta, eB.apply_symm_apply]
        · have hS := hinv_S m
          have hnA : (eS.symm m).1 ∉ A := Finset.disjoint_right.mp hAS hS
          have hnB : (eS.symm m).1 ∉ B := Finset.disjoint_right.mp hBS hS
          simp only [fwd, inv, hnA, ↓reduceDIte, hnB, Subtype.coe_eta, eS.apply_symm_apply]
      right_inv := fun v ↦ by
        by_cases hvA : v ∈ A
        · simp [fwd, inv, hvA]
        · by_cases hvB : v ∈ B
          · simp [fwd, inv, hvA, hvB]
          · simp [fwd, inv, hvA, hvB] }
  refine Iso.symm ⟨eqv, ?_⟩
  intro x y
  rcases x with (i | j) | m <;> rcases y with (i' | j') | m'
  · have hi := hinv_A i
    have hi' := hinv_A i'
    have hni : (eA.symm i).1 ∉ B := Finset.disjoint_left.mp hAB hi
    have hni' : (eA.symm i').1 ∉ B := Finset.disjoint_left.mp hAB hi'
    simp only [twoCompJoinGraphOn, eqv, Equiv.coe_fn_mk, inv, hni, hni', and_false, or_self,
      not_false_eq_true, and_true, connTwoCompJoinGraph_adj_inl_inl]
    exact ⟨fun h hEq ↦ h (congrArg (fun z ↦ (eA.symm z).1) hEq),
      fun h hEq ↦ h (eA.symm.injective (Subtype.ext hEq))⟩
  · have hi := hinv_A i
    have hj' := hinv_B j'
    simp [twoCompJoinGraphOn, eqv, inv, hi, hj']
  · have hi := hinv_A i
    have hm' := hinv_S m'
    have hnm'A : (eS.symm m').1 ∉ A := Finset.disjoint_right.mp hAS hm'
    have hnm'B : (eS.symm m').1 ∉ B := Finset.disjoint_right.mp hBS hm'
    have hne : (eA.symm i).1 ≠ (eS.symm m').1 := fun h ↦ hnm'A (h ▸ hi)
    simp [twoCompJoinGraphOn, eqv, inv, hnm'A, hnm'B, hne]
  · have hj := hinv_B j
    have hi' := hinv_A i'
    simp [twoCompJoinGraphOn, eqv, inv, hj, hi']
  · have hj := hinv_B j
    have hj' := hinv_B j'
    have hnj : (eB.symm j).1 ∉ A := Finset.disjoint_right.mp hAB hj
    have hnj' : (eB.symm j').1 ∉ A := Finset.disjoint_right.mp hAB hj'
    simp only [twoCompJoinGraphOn, eqv, Equiv.coe_fn_mk, inv, hnj, hnj', false_and, or_self,
      not_false_eq_true, and_true, connTwoCompJoinGraph_adj_inl_inr]
    exact ⟨fun h hEq ↦ h (congrArg (fun z ↦ (eB.symm z).1) hEq),
      fun h hEq ↦ h (eB.symm.injective (Subtype.ext hEq))⟩
  · have hj := hinv_B j
    have hm' := hinv_S m'
    have hnm'A : (eS.symm m').1 ∉ A := Finset.disjoint_right.mp hAS hm'
    have hnm'B : (eS.symm m').1 ∉ B := Finset.disjoint_right.mp hBS hm'
    have hne : (eB.symm j).1 ≠ (eS.symm m').1 := fun h ↦ hnm'B (h ▸ hj)
    simp [twoCompJoinGraphOn, eqv, inv, hnm'A, hnm'B, hne]
  · have hm := hinv_S m
    have hi' := hinv_A i'
    have hnmA : (eS.symm m).1 ∉ A := Finset.disjoint_right.mp hAS hm
    have hnmB : (eS.symm m).1 ∉ B := Finset.disjoint_right.mp hBS hm
    have hne : (eS.symm m).1 ≠ (eA.symm i').1 := fun h ↦ hnmA (h.symm ▸ hi')
    simp [twoCompJoinGraphOn, eqv, inv, hnmA, hnmB, hne]
  · have hm := hinv_S m
    have hj' := hinv_B j'
    have hnmA : (eS.symm m).1 ∉ A := Finset.disjoint_right.mp hAS hm
    have hnmB : (eS.symm m).1 ∉ B := Finset.disjoint_right.mp hBS hm
    have hne : (eS.symm m).1 ≠ (eB.symm j').1 := fun h ↦ hnmB (h.symm ▸ hj')
    simp [twoCompJoinGraphOn, eqv, inv, hnmA, hnmB, hne]
  · have hm := hinv_S m
    have hm' := hinv_S m'
    have hnmA : (eS.symm m).1 ∉ A := Finset.disjoint_right.mp hAS hm
    have hnm'A : (eS.symm m').1 ∉ A := Finset.disjoint_right.mp hAS hm'
    have hnmB : (eS.symm m).1 ∉ B := Finset.disjoint_right.mp hBS hm
    have hnm'B : (eS.symm m').1 ∉ B := Finset.disjoint_right.mp hBS hm'
    simp only [twoCompJoinGraphOn, eqv, Equiv.coe_fn_mk, inv, hnmA, hnm'A, hnmB, hnm'B,
      false_and, or_self, not_false_eq_true, and_true, connTwoCompJoinGraph_adj_inr]
    exact ⟨fun h hEq ↦ h (congrArg (fun z ↦ (eS.symm z).1) hEq),
      fun h hEq ↦ h (eS.symm.injective (Subtype.ext hEq))⟩

private def connTwoCompJoinGraphCongr {t₁ t₂ s₁ s₂ k₁ k₂ : ℕ}
    (ht : t₁ = t₂) (hs : s₁ = s₂) (hk : k₁ = k₂) :
    connTwoCompJoinGraph t₁ s₁ k₁ ≃g connTwoCompJoinGraph t₂ s₂ k₂ := by
  subst ht hs hk
  exact Iso.refl

private lemma nonempty_iso_connMaxAsoGraph {V : Type*} {G : SimpleGraph V} {t s k' n k : ℕ}
    (e : G ≃g connTwoCompJoinGraph t s k') (ht : t = 1) (hs : s = n - k - 1) (hk : k' = k) :
    Nonempty (G ≃g connMaxAsoGraph n k) := by
  rw [connMaxAsoGraph_def]
  exact ⟨e.trans (connTwoCompJoinGraphCongr ht hs hk)⟩

private lemma nonempty_iso_top_fin_of_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G = ⊤) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  subst hG
  exact ⟨⟨Fintype.equivFin V, by simp⟩⟩

private lemma iso_connMaxAsoGraph_augmentedSomborIndex_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hCard : 4 ≤ Fintype.card V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 2)
    (e : G ≃g connMaxAsoGraph (Fintype.card V) k) :
    G.augmentedSomborIndex = connAsoUpperBound (Fintype.card V) k :=
  e.augmentedSomborIndex_eq.trans (augmentedSomborIndex_connMaxAsoGraph hCard hk1 hk2)

private lemma iso_top_augmentedSomborIndex_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hCard : 4 ≤ Fintype.card V)
    (e : G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) :
    G.augmentedSomborIndex = connAsoUpperBound (Fintype.card V) (Fintype.card V - 1) :=
  e.augmentedSomborIndex_eq.trans (augmentedSomborIndex_top_eq_connAsoUpperBound hCard)

end ConnectivityBridges

/-! ### 2. Extremal Bound for Vertex Connectivity -/

section VertexConnectivityTheorem

private lemma vertexConnectivity_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V) {k : ℕ}
    (hk : G.vertexConnectivity = (k : ℕ∞)) :
    1 ≤ k ∧ k ≤ Fintype.card V - 1 := by
  have hge : 1 ≤ k := by
    have := Connected.one_le_vertexConnectivity hConn (by omega)
    rw [hk] at this
    exact_mod_cast this
  have hle : k ≤ Fintype.card V - 1 := by
    have := G.vertexConnectivity_le_card_sub_one
    rw [hk, ENat.card_eq_coe_fintype_card, ← Nat.cast_one, ← ENat.natCast_sub] at this
    exact_mod_cast this
  exact ⟨hge, hle⟩

private lemma augmentedSomborIndex_dichotomy_of_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k : ℕ} (hk : G.vertexConnectivity = (k : ℕ∞)) :
    G.augmentedSomborIndex ≤ connAsoUpperBound (Fintype.card V) k ∧
      (G.augmentedSomborIndex = connAsoUpperBound (Fintype.card V) k →
        (k ≤ Fintype.card V - 2 ∧ Nonempty (G ≃g connMaxAsoGraph (Fintype.card V) k)) ∨
          (k = Fintype.card V - 1 ∧
            Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))))) := by
  have hneV : Nonempty V := hConn.nonempty
  obtain ⟨hk1, hk_le⟩ := vertexConnectivity_bounds hConn hCard hk
  rcases Nat.eq_or_lt_of_le hk_le with rfl | hk_lt
  · have hvc : G.IsVertexConnected (Fintype.card V - 1) :=
      (isVertexConnected_iff_le_vertexConnectivity (Fintype.card V - 1)).mpr hk.symm.le
    obtain ⟨e⟩ :=
      nonempty_iso_top_fin_of_eq_top (IsVertexConnected.eq_top_of_card_sub_one (by omega) hvc)
    have heq := iso_top_augmentedSomborIndex_eq hCard e
    exact ⟨heq.le, fun _ ↦ Or.inr ⟨rfl, ⟨e⟩⟩⟩
  · have hk2 : k ≤ Fintype.card V - 2 := by omega
    classical
    obtain ⟨A, B, S, hAB, hAS, hBS, hUnion, hA1, hAB_card, hS_card, hno⟩ :=
      exists_two_comp_partition_of_vertexConnectivity_le hCard hk hk2
    have hsum_card : A.card + B.card + S.card = Fintype.card V := by
      have hu : (A ∪ B ∪ S).card = Fintype.card V := by rw [hUnion, Finset.card_univ]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAS, hBS⟩),
        Finset.card_union_of_disjoint hAB] at hu
      exact hu
    have hB_eq : B.card = Fintype.card V - k - A.card := by omega
    let H := twoCompJoinGraphOn A B
    have hGH : G ≤ H := le_twoCompJoinGraphOn hno
    let eH : H ≃g connTwoCompJoinGraph A.card B.card S.card :=
      twoCompJoinGraphOnIso hAB hAS hBS hUnion
    have hle_H : G.augmentedSomborIndex ≤ H.augmentedSomborIndex :=
      Connected.augmentedSomborIndex_le_of_le hGH hConn (by omega)
    have hH_eq : H.augmentedSomborIndex =
        (connTwoCompJoinGraph A.card (Fintype.card V - k - A.card) k).augmentedSomborIndex := by
      have heq := eH.augmentedSomborIndex_eq
      have hcongr :=
        (connTwoCompJoinGraphCongr (t₁ := A.card) rfl hB_eq hS_card).augmentedSomborIndex_eq
      exact heq.trans hcongr
    rcases Nat.eq_or_lt_of_le hA1 with hA_eq | hA2
    · have hmax_eq :
          (connTwoCompJoinGraph A.card (Fintype.card V - k - A.card) k).augmentedSomborIndex =
            connAsoUpperBound (Fintype.card V) k := by
        have hcongr := (connTwoCompJoinGraphCongr (k₁ := k) hA_eq.symm
          (by rw [← hA_eq] : Fintype.card V - k - A.card = Fintype.card V - k - 1) rfl)
        rw [← connMaxAsoGraph_def] at hcongr
        exact hcongr.augmentedSomborIndex_eq.trans
          (augmentedSomborIndex_connMaxAsoGraph hCard hk1 hk2)
      have hle_bound : G.augmentedSomborIndex ≤ connAsoUpperBound (Fintype.card V) k := by
        linarith
      refine ⟨hle_bound, fun heq ↦ Or.inl ⟨hk2, ?_⟩⟩
      have hGH_eq : G = H := by
        by_contra hne
        have hlt_GH : G < H := lt_of_le_of_ne hGH hne
        have hlt_index := Connected.augmentedSomborIndex_lt_of_lt hlt_GH hConn (by omega)
        linarith
      subst hGH_eq
      exact nonempty_iso_connMaxAsoGraph eH hA_eq.symm (by rw [hB_eq, hA_eq]) hS_card
    · have ht_le : 2 * A.card ≤ Fintype.card V - k := by omega
      have hn5 : 5 ≤ Fintype.card V := by omega
      have hk4 : k ≤ Fintype.card V - 4 := by omega
      have hlt_bound : H.augmentedSomborIndex < connAsoUpperBound (Fintype.card V) k := by
        rw [hH_eq]
        exact augmentedSomborIndex_connTwoCompJoinGraph_lt hn5 hk1 hk4 (by omega) ht_le
      have hlt_G : G.augmentedSomborIndex < connAsoUpperBound (Fintype.card V) k :=
        hle_H.trans_lt hlt_bound
      exact ⟨hlt_G.le, fun heq ↦ absurd heq hlt_G.ne⟩

/-- Upper bound on the augmented Sombor index of a connected finite graph of order `n ≥ 4` with
vertex connectivity `k`. -/
theorem Connected.augmentedSomborIndex_le_of_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k : ℕ} (hk : G.vertexConnectivity = (k : ℕ∞)) :
    G.augmentedSomborIndex ≤
      (k : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) /
          ((Fintype.card V : ℝ) + (k : ℝ) - 3)) +
        ((k.choose 2 : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
        (k : ℝ) * ((Fintype.card V - k - 1 : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 + 5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
        (((Fintype.card V - k - 1).choose 2 : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) := by
  rw [← connAsoUpperBound_def]
  exact (augmentedSomborIndex_dichotomy_of_vertexConnectivity hConn hCard hk).1

/-- Equality characterization for the vertex-connectivity upper bound on the augmented Sombor index
of a connected finite graph of order `n ≥ 4`. -/
theorem Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k : ℕ} (hk : G.vertexConnectivity = (k : ℕ∞)) :
    G.augmentedSomborIndex =
        (k : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) /
            ((Fintype.card V : ℝ) + (k : ℝ) - 3)) +
          ((k.choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
          (k : ℝ) * ((Fintype.card V - k - 1 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 +
              5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
          (((Fintype.card V - k - 1).choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) ↔
      (k ≤ Fintype.card V - 2 ∧ Nonempty (G ≃g connMaxAsoGraph (Fintype.card V) k)) ∨
        (k = Fintype.card V - 1 ∧ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) := by
  rw [← connAsoUpperBound_def]
  constructor
  · exact (augmentedSomborIndex_dichotomy_of_vertexConnectivity hConn hCard hk).2
  · obtain ⟨hk1, _⟩ := vertexConnectivity_bounds hConn hCard hk
    rintro (⟨hk2, ⟨e⟩⟩ | ⟨rfl, ⟨e⟩⟩)
    · exact iso_connMaxAsoGraph_augmentedSomborIndex_eq hCard hk1 hk2 e
    · exact iso_top_augmentedSomborIndex_eq hCard e

/-- Equality characterization for the vertex-connectivity upper bound when `k ≤ Fintype.card V - 2`.
-/
theorem Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k : ℕ} (hk : G.vertexConnectivity = (k : ℕ∞))
    (hk_le : k ≤ Fintype.card V - 2) :
    G.augmentedSomborIndex =
        (k : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) /
            ((Fintype.card V : ℝ) + (k : ℝ) - 3)) +
          ((k.choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
          (k : ℝ) * ((Fintype.card V - k - 1 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 +
              5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
          (((Fintype.card V - k - 1).choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) ↔
      Nonempty (G ≃g connMaxAsoGraph (Fintype.card V) k) := by
  rw [Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity hConn hCard hk]
  constructor
  · rintro (⟨_, h⟩ | ⟨heq, _⟩)
    · exact h
    · omega
  · exact fun h ↦ Or.inl ⟨hk_le, h⟩

/-- Equality characterization for the vertex-connectivity upper bound when
`k = Fintype.card V - 1`. -/
theorem Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k : ℕ} (hk : G.vertexConnectivity = (k : ℕ∞))
    (hk_eq : k = Fintype.card V - 1) :
    G.augmentedSomborIndex =
        (k : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k : ℝ) ^ 2) /
            ((Fintype.card V : ℝ) + (k : ℝ) - 3)) +
          ((k.choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
          (k : ℝ) * ((Fintype.card V - k - 1 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 +
              5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
          (((Fintype.card V - k - 1).choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity hConn hCard hk]
  constructor
  · rintro (⟨hle, _⟩ | ⟨_, h⟩)
    · omega
    · exact h
  · exact fun h ↦ Or.inr ⟨hk_eq, h⟩

end VertexConnectivityTheorem

/-! ### 3. Extremal Bound for Edge Connectivity -/

section EdgeConnectivityTheorem

private lemma edgeConnectivity_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCard : 4 ≤ Fintype.card V) {k' : ℕ}
    (hk' : G.edgeConnectivity = (k' : ℕ∞)) :
    1 ≤ k' ∧ k' ≤ Fintype.card V - 1 := by
  classical
  have : Nonempty V := hConn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hge : 1 ≤ k' := by
    have := Connected.one_le_edgeConnectivity hConn (by omega)
    rw [hk'] at this
    exact_mod_cast this
  have hle : k' ≤ Fintype.card V - 1 := by
    have hdeg := G.edgeConnectivity_le_minDegree
    have hlt := G.minDegree_lt_card
    rw [hk'] at hdeg
    have hk_le_deg : k' ≤ G.minDegree := by exact_mod_cast hdeg
    omega
  exact ⟨hge, hle⟩

private lemma augmentedSomborIndex_dichotomy_of_edgeConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k' : ℕ} (hk' : G.edgeConnectivity = (k' : ℕ∞)) :
    G.augmentedSomborIndex ≤ connAsoUpperBound (Fintype.card V) k' ∧
      (G.augmentedSomborIndex = connAsoUpperBound (Fintype.card V) k' →
        (k' ≤ Fintype.card V - 2 ∧ Nonempty (G ≃g connMaxAsoGraph (Fintype.card V) k')) ∨
          (k' = Fintype.card V - 1 ∧
            Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))))) := by
  obtain ⟨_, hk'_le⟩ := edgeConnectivity_bounds hConn hCard hk'
  rcases Nat.eq_or_lt_of_le hk'_le with rfl | hk'_lt
  · have : Nonempty V := hConn.nonempty
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hec : G.IsEdgeConnected (Fintype.card V - 1) :=
      isEdgeConnected_iff_le_edgeConnectivity.mpr hk'.symm.le
    have hdeg_ge : Fintype.card V - 1 ≤ G.minDegree := by
      exact_mod_cast hec.le_minDegree
    have hdeg_lt : G.minDegree < Fintype.card V := G.minDegree_lt_card
    have htop : G = ⊤ := minDegree_eq_card_sub_one_iff_eq_top.mp (by omega)
    obtain ⟨e⟩ := nonempty_iso_top_fin_of_eq_top htop
    have heq := iso_top_augmentedSomborIndex_eq hCard e
    exact ⟨heq.le, fun _ ↦ Or.inr ⟨rfl, ⟨e⟩⟩⟩
  · have hk'2 : k' ≤ Fintype.card V - 2 := by omega
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
    have hk_eq : G.vertexConnectivity = (k : ℕ∞) := hk.symm
    obtain ⟨hk1, _⟩ := vertexConnectivity_bounds hConn hCard hk_eq
    have hk_le_k' : k ≤ k' := by
      have hwh : (k : ℕ∞) ≤ (k' : ℕ∞) := by
        rw [← hk_eq, ← hk']
        exact vertexConnectivity_le_edgeConnectivity
      exact_mod_cast hwh
    have hle_k : G.augmentedSomborIndex ≤ connAsoUpperBound (Fintype.card V) k := by
      rw [connAsoUpperBound_def]
      exact Connected.augmentedSomborIndex_le_of_vertexConnectivity hConn hCard hk_eq
    rcases Nat.eq_or_lt_of_le hk_le_k' with rfl | hkk'
    · refine ⟨hle_k, fun heq ↦ Or.inl ⟨hk'2, ?_⟩⟩
      rw [connAsoUpperBound_def] at heq
      exact
        (Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity_le hConn hCard hk_eq hk'2).mp
          heq
    · have hlt_bound : connAsoUpperBound (Fintype.card V) k <
          connAsoUpperBound (Fintype.card V) k' :=
        connAsoUpperBound_lt_of_lt hCard hk1 hkk' hk'2
      have hlt_G : G.augmentedSomborIndex < connAsoUpperBound (Fintype.card V) k' :=
        hle_k.trans_lt hlt_bound
      exact ⟨hlt_G.le, fun heq ↦ absurd heq hlt_G.ne⟩

/-- Upper bound on the augmented Sombor index of a connected finite graph of order `n ≥ 4` with
edge connectivity `k'`. -/
theorem Connected.augmentedSomborIndex_le_of_edgeConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k' : ℕ} (hk' : G.edgeConnectivity = (k' : ℕ∞)) :
    G.augmentedSomborIndex ≤
      (k' : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k' : ℝ) ^ 2) /
          ((Fintype.card V : ℝ) + (k' : ℝ) - 3)) +
        ((k'.choose 2 : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
        (k' : ℝ) * ((Fintype.card V - k' - 1 : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 + 5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
        (((Fintype.card V - k' - 1).choose 2 : ℕ) : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) := by
  rw [← connAsoUpperBound_def]
  exact (augmentedSomborIndex_dichotomy_of_edgeConnectivity hConn hCard hk').1

/-- Equality characterization for the edge-connectivity upper bound on the augmented Sombor index of
a connected finite graph of order `n ≥ 4`. -/
theorem Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k' : ℕ} (hk' : G.edgeConnectivity = (k' : ℕ∞)) :
    G.augmentedSomborIndex =
        (k' : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k' : ℝ) ^ 2) /
            ((Fintype.card V : ℝ) + (k' : ℝ) - 3)) +
          ((k'.choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
          (k' : ℝ) * ((Fintype.card V - k' - 1 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 +
              5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
          (((Fintype.card V - k' - 1).choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) ↔
      (k' ≤ Fintype.card V - 2 ∧ Nonempty (G ≃g connMaxAsoGraph (Fintype.card V) k')) ∨
        (k' = Fintype.card V - 1 ∧ Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))))) := by
  rw [← connAsoUpperBound_def]
  constructor
  · exact (augmentedSomborIndex_dichotomy_of_edgeConnectivity hConn hCard hk').2
  · obtain ⟨hk'1, _⟩ := edgeConnectivity_bounds hConn hCard hk'
    rintro (⟨hk'2, ⟨e⟩⟩ | ⟨rfl, ⟨e⟩⟩)
    · exact iso_connMaxAsoGraph_augmentedSomborIndex_eq hCard hk'1 hk'2 e
    · exact iso_top_augmentedSomborIndex_eq hCard e

/-- Equality characterization for the edge-connectivity upper bound when
`k' ≤ Fintype.card V - 2`. -/
theorem Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k' : ℕ} (hk' : G.edgeConnectivity = (k' : ℕ∞))
    (hk'_le : k' ≤ Fintype.card V - 2) :
    G.augmentedSomborIndex =
        (k' : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k' : ℝ) ^ 2) /
            ((Fintype.card V : ℝ) + (k' : ℝ) - 3)) +
          ((k'.choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
          (k' : ℝ) * ((Fintype.card V - k' - 1 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 +
              5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
          (((Fintype.card V - k' - 1).choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) ↔
      Nonempty (G ≃g connMaxAsoGraph (Fintype.card V) k') := by
  rw [Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity hConn hCard hk']
  constructor
  · rintro (⟨_, h⟩ | ⟨heq, _⟩)
    · exact h
    · omega
  · exact fun h ↦ Or.inl ⟨hk'_le, h⟩

/-- Equality characterization for the edge-connectivity upper bound when
`k' = Fintype.card V - 1`. -/
theorem Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hCard : 4 ≤ Fintype.card V) {k' : ℕ} (hk' : G.edgeConnectivity = (k' : ℕ∞))
    (hk'_eq : k' = Fintype.card V - 1) :
    G.augmentedSomborIndex =
        (k' : ℝ) * Real.sqrt ((((Fintype.card V : ℝ) - 1) ^ 2 + (k' : ℝ) ^ 2) /
            ((Fintype.card V : ℝ) + (k' : ℝ) - 3)) +
          ((k'.choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) + 1 / ((Fintype.card V : ℝ) - 2)) +
          (k' : ℝ) * ((Fintype.card V - k' - 1 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 / 2 +
              5 / (2 * (2 * (Fintype.card V : ℝ) - 5))) +
          (((Fintype.card V - k' - 1).choose 2 : ℕ) : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) - 1 + 1 / ((Fintype.card V : ℝ) - 3)) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [Connected.augmentedSomborIndex_eq_iff_of_edgeConnectivity hConn hCard hk']
  constructor
  · rintro (⟨hle, _⟩ | ⟨_, h⟩)
    · omega
    · exact h
  · exact fun h ↦ Or.inr ⟨hk'_eq, h⟩

end EdgeConnectivityTheorem

/-! ### 4. Joint Intended-Domain Witnesses and Proof-Step Counterexamples -/

section Witnesses

/-- Joint intended-domain equality witness: `connMaxAsoGraph 5 2` is connected of order `5`, has
vertex connectivity `2` and edge connectivity `2`, and attains equality in both the vertex- and
edge-connectivity extremal bounds. -/
theorem connMaxAsoGraph_five_two_witness :
    (connMaxAsoGraph 5 2).Connected ∧
      Fintype.card ((Fin 1 ⊕ Fin (5 - 2 - 1)) ⊕ Fin 2) = 5 ∧
      (connMaxAsoGraph 5 2).vertexConnectivity = 2 ∧
      (connMaxAsoGraph 5 2).edgeConnectivity = 2 ∧
      (connMaxAsoGraph 5 2).augmentedSomborIndex = connAsoUpperBound 5 2 := by
  have hConn : (connMaxAsoGraph 5 2).Connected := connected_connMaxAsoGraph (by decide)
  have hCard : Fintype.card ((Fin 1 ⊕ Fin (5 - 2 - 1)) ⊕ Fin 2) = 5 := by
    simp [Fintype.card_sum]
  have hKappa : (connMaxAsoGraph 5 2).vertexConnectivity = 2 :=
    vertexConnectivity_connMaxAsoGraph (by decide) (by decide) (by decide)
  have hEdge : (connMaxAsoGraph 5 2).edgeConnectivity = 2 :=
    edgeConnectivity_connMaxAsoGraph (by decide) (by decide) (by decide)
  have hEqV := (Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity hConn
      (hCard ▸ (by decide : 4 ≤ 5)) hKappa).mpr
    (Or.inl ⟨hCard ▸ (by decide : 2 ≤ 5 - 2), ⟨by rw [hCard]⟩⟩)
  rw [← connAsoUpperBound_def, hCard] at hEqV
  exact ⟨hConn, hCard, hKappa, hEdge, hEqV⟩

/-- Strict-gap witness on `Fin 5`: `cycleGraph 5` is connected of order `5`, has vertex
connectivity `2` and edge connectivity `2`, and has strictly smaller augmented Sombor index than
`connMaxAsoGraph 5 2`. -/
theorem cycleGraph_five_witness :
    (cycleGraph 5).Connected ∧
      Fintype.card (Fin 5) = 5 ∧
      (cycleGraph 5).vertexConnectivity = 2 ∧
      (cycleGraph 5).edgeConnectivity = 2 ∧
      (cycleGraph 5).augmentedSomborIndex < (connMaxAsoGraph 5 2).augmentedSomborIndex := by
  have hConn : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have hCard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hEdge_le : (cycleGraph 5).edgeConnectivity ≤ 2 := by
    have hdeg := (cycleGraph 5).edgeConnectivity_le_degree 0
    rwa [cycleGraph_degree_three_le (n := 2)] at hdeg
  have hIsV2 : (cycleGraph 5).IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, hCard]
      norm_num
    · have hs1 : s.encard ≤ 1 := Order.le_of_lt_succ hs
      have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hs1
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · intro ⟨u, _⟩ ⟨v, _⟩
        obtain ⟨p⟩ := hConn u v
        exact ⟨p.induce _ fun z _ ↦ by simp⟩
      · have hs_eq : s = {x} := hsub.eq_singleton_of_mem hx
        have hadj12 : (cycleGraph 5).Adj (x + 1) (x + 2) := by
          rw [cycleGraph_adj]; right; rw [sub_eq_iff_eq_add]; abel
        have hadj23 : (cycleGraph 5).Adj (x + 2) (x + 3) := by
          rw [cycleGraph_adj]; right; rw [sub_eq_iff_eq_add]; abel
        have hadj34 : (cycleGraph 5).Adj (x + 3) (x + 4) := by
          rw [cycleGraph_adj]; right; rw [sub_eq_iff_eq_add]; abel
        have hx1 : x + 1 ∉ s := by
          rw [hs_eq, Set.mem_singleton_iff, add_eq_left]; decide
        have hx2 : x + 2 ∉ s := by
          rw [hs_eq, Set.mem_singleton_iff, add_eq_left]; decide
        have hx3 : x + 3 ∉ s := by
          rw [hs_eq, Set.mem_singleton_iff, add_eq_left]; decide
        have hx4 : x + 4 ∉ s := by
          rw [hs_eq, Set.mem_singleton_iff, add_eq_left]; decide
        let base : ↑(sᶜ : Set (Fin 5)) := ⟨x + 1, hx1⟩
        have r21 : ((cycleGraph 5).induce sᶜ).Reachable ⟨x + 2, hx2⟩ base :=
          (induce_adj.mpr hadj12.symm).reachable
        have r32 : ((cycleGraph 5).induce sᶜ).Reachable ⟨x + 3, hx3⟩ ⟨x + 2, hx2⟩ :=
          (induce_adj.mpr hadj23.symm).reachable
        have r43 : ((cycleGraph 5).induce sᶜ).Reachable ⟨x + 4, hx4⟩ ⟨x + 3, hx3⟩ :=
          (induce_adj.mpr hadj34.symm).reachable
        have hreach_base : ∀ w : ↑(sᶜ : Set (Fin 5)),
            ((cycleGraph 5).induce sᶜ).Reachable w base := by
          intro ⟨w, hw⟩
          have hne : w - x ≠ 0 := fun h ↦ hw (by
            rw [hs_eq, Set.mem_singleton_iff]
            exact sub_eq_zero.mp h)
          have hne0 : (w - x).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          have hlt : (w - x).val < 5 := (w - x).isLt
          have hcases : (w - x).val = 1 ∨ (w - x).val = 2 ∨
              (w - x).val = 3 ∨ (w - x).val = 4 := by
            omega
          rcases hcases with h1 | h2 | h3 | h4
          · have hweq : w = x + 1 := eq_add_of_sub_eq' (Fin.ext h1)
            subst hweq
            exact Reachable.rfl
          · have hweq : w = x + 2 := eq_add_of_sub_eq' (Fin.ext h2)
            subst hweq
            exact r21
          · have hweq : w = x + 3 := eq_add_of_sub_eq' (Fin.ext h3)
            subst hweq
            exact r32.trans r21
          · have hweq : w = x + 4 := eq_add_of_sub_eq' (Fin.ext h4)
            subst hweq
            exact r43.trans (r32.trans r21)
        intro a b
        exact (hreach_base a).trans (hreach_base b).symm
  have hκ_ge : (2 : ℕ∞) ≤ (cycleGraph 5).vertexConnectivity :=
    (isVertexConnected_iff_le_vertexConnectivity 2).mp hIsV2
  have hκ : (cycleGraph 5).vertexConnectivity = 2 :=
    le_antisymm (vertexConnectivity_le_edgeConnectivity.trans hEdge_le) hκ_ge
  have hEdge : (cycleGraph 5).edgeConnectivity = 2 :=
    le_antisymm hEdge_le (hκ_ge.trans vertexConnectivity_le_edgeConnectivity)
  have hC5_aso : (cycleGraph 5).augmentedSomborIndex = 10 := by
    rw [SimpleGraph.augmentedSomborIndex_cycleGraph (by decide)]
    norm_num
  have hMax_gt : (10 : ℝ) < (connMaxAsoGraph 5 2).augmentedSomborIndex := by
    rw [augmentedSomborIndex_connMaxAsoGraph (by decide) (by decide) (by decide),
      connAsoUpperBound_def]
    have hs5 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs16 : 2 < Real.sqrt (16 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs9 : 2 < Real.sqrt (9 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hnum1 : (((5 : ℝ) - 1) ^ 2 + (2 : ℝ) ^ 2) / ((5 : ℝ) + (2 : ℝ) - 3) = 5 := by norm_num
    have hnum2 : (5 : ℝ) + 1 / ((5 : ℝ) - 2) = 16 / 3 := by norm_num
    have hnum3 : (5 : ℝ) - 1 / 2 + 5 / (2 * (2 * (5 : ℝ) - 5)) = 5 := by norm_num
    have hnum4 : (5 : ℝ) - 1 + 1 / ((5 : ℝ) - 3) = 9 / 2 := by norm_num
    have hch : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
    have hnum5 : (((5 - 2 - 1 : ℕ) : ℝ)) = 2 := by norm_num
    rw [hch, hnum5]
    push_cast
    rw [hnum1, hnum2, hnum3, hnum4]
    linarith
  exact ⟨hConn, hCard, hκ, hEdge, hC5_aso ▸ hMax_gt⟩

/-- Complete-graph equality witness on `Fin 4`: `⊤ : SimpleGraph (Fin 4)` is connected, has
`vertexConnectivity = 3 = 4 - 1` and `edgeConnectivity = 3 = 4 - 1`, and attains equality in both
the vertex- and edge-connectivity extremal bounds. -/
theorem completeGraph_four_witness :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (⊤ : SimpleGraph (Fin 4)).vertexConnectivity = ((4 - 1 : ℕ) : ℕ∞) ∧
      (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = ((4 - 1 : ℕ) : ℕ∞) ∧
      (⊤ : SimpleGraph (Fin 4)).augmentedSomborIndex = connAsoUpperBound 4 (4 - 1) := by
  have hConn : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  have hKappa : (⊤ : SimpleGraph (Fin 4)).vertexConnectivity = ((4 - 1 : ℕ) : ℕ∞) := by
    rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  have hEdge_le : (⊤ : SimpleGraph (Fin 4)).edgeConnectivity ≤ ((4 - 1 : ℕ) : ℕ∞) := by
    have hdeg := (⊤ : SimpleGraph (Fin 4)).edgeConnectivity_le_degree 0
    rwa [complete_graph_degree, Fintype.card_fin] at hdeg
  have hEdge : (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = ((4 - 1 : ℕ) : ℕ∞) :=
    le_antisymm hEdge_le (hKappa.symm.trans_le vertexConnectivity_le_edgeConnectivity)
  have hEqV :=
    (Connected.augmentedSomborIndex_eq_iff_of_vertexConnectivity hConn (by decide) hKappa).mpr
      (Or.inr ⟨by decide, ⟨Iso.refl⟩⟩)
  rw [← connAsoUpperBound_def, Fintype.card_fin] at hEqV
  exact ⟨hConn, hKappa, hEdge, hEqV⟩

/-- Numerical counterexample at `n = 7`: the inequality `h(n - 2, n - 2) > h(n - 4, n - 1)` fails
at `n = 7` (`25 / 4 < 45 / 7`). -/
theorem not_augmentedSomborRatio_sub_two_self_gt_sub_four_sub_one_at_seven :
    ¬ (augmentedSomborRatio ((7 : ℝ) - 2) ((7 : ℝ) - 2) >
        augmentedSomborRatio ((7 : ℝ) - 4) ((7 : ℝ) - 1)) := by
  rw [augmentedSomborRatio_def, augmentedSomborRatio_def]
  norm_num

/-- Numerical counterexample at `n = 8`: the inequality `h(n - 2, n - 2) > h(n - 4, n - 1)` fails
at `n = 8` (`36 / 5 < 65 / 9`). -/
theorem not_augmentedSomborRatio_sub_two_self_gt_sub_four_sub_one_at_eight :
    ¬ (augmentedSomborRatio ((8 : ℝ) - 2) ((8 : ℝ) - 2) >
        augmentedSomborRatio ((8 : ℝ) - 4) ((8 : ℝ) - 1)) := by
  rw [augmentedSomborRatio_def, augmentedSomborRatio_def]
  norm_num

/-- Numerical counterexample at `n = 7`: replacing `(2 * n - 7) ^ (3 / 2)` by
`(2 * n - 8) ^ (3 / 2)` in the derivative endpoint expression reverses the strict inequality at
`n = 7` because the numerator `2 * n ^ 2 - 20 * n + 39 = -3 < 0`. -/
theorem not_phi_deriv_denom_replace_at_seven :
    ¬ (((7 : ℝ) - 4) * (2 * (7 : ℝ) ^ 2 - 20 * 7 + 39) /
          (2 * (2 * (7 : ℝ) - 7) ^ ((3 : ℝ) / 2) *
            Real.sqrt (2 * (7 : ℝ) ^ 2 - 10 * 7 + 17)) -
          Real.sqrt ((7 : ℝ) - 1 + 1 / ((7 : ℝ) - 3)) <
        ((7 : ℝ) - 4) * (2 * (7 : ℝ) ^ 2 - 20 * 7 + 39) /
          (2 * (2 * (7 : ℝ) - 8) ^ ((3 : ℝ) / 2) *
            Real.sqrt (2 * (7 : ℝ) * ((7 : ℝ) - 5) + 17)) -
          Real.sqrt ((7 : ℝ) - 1 + 1 / ((7 : ℝ) - 3))) := by
  have h1 : (7 : ℝ) - 4 = 3 := by norm_num
  have h2 : 2 * (7 : ℝ) ^ 2 - 20 * 7 + 39 = -3 := by norm_num
  have h3 : 2 * (7 : ℝ) - 7 = 7 := by norm_num
  have h4 : 2 * (7 : ℝ) - 8 = 6 := by norm_num
  have h5 : 2 * (7 : ℝ) ^ 2 - 10 * 7 + 17 = 45 := by norm_num
  have h6 : 2 * (7 : ℝ) * ((7 : ℝ) - 5) + 17 = 45 := by norm_num
  rw [h1, h2, h3, h4, h5, h6]
  have hrpow : (6 : ℝ) ^ ((3 : ℝ) / 2) < (7 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hs45_pos : 0 < Real.sqrt 45 := Real.sqrt_pos.mpr (by norm_num)
  have hden_lt : 2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45 <
      2 * (7 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45 := by
    nlinarith
  have hden6_pos : 0 < 2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45 := by positivity
  have hinv_lt : 1 / (2 * (7 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45) <
      1 / (2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45) :=
    one_div_lt_one_div_of_lt hden6_pos hden_lt
  have hneg : 3 * (-3 : ℝ) / (2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45) <
      3 * (-3 : ℝ) / (2 * (7 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45) := by
    have hmul : (-9 : ℝ) * (1 / (2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45)) <
        (-9 : ℝ) * (1 / (2 * (7 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45)) :=
      mul_lt_mul_of_neg_left hinv_lt (by norm_num)
    have hr6 : 3 * (-3 : ℝ) / (2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45) =
        (-9 : ℝ) * (1 / (2 * (6 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45)) := by ring
    have hr7 : 3 * (-3 : ℝ) / (2 * (7 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45) =
        (-9 : ℝ) * (1 / (2 * (7 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt 45)) := by ring
    linarith
  linarith

end Witnesses

end Papers.arxiv_2512_00618
