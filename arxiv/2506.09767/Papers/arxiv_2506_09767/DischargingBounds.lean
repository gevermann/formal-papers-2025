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

public import Papers.arxiv_2506_09767.DischargingFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.CyclePaths

/-!
# Discharging Bounds for Positive Trees

Formalizes under standard Lean axioms the discharging bounds for positive trees in
`C_{2ℓ}`-saturated graphs (`14 ≤ ℓ`): disjointness of `𝒵_u`, separation between `ℱ` and `𝒢`,
Lemma `\ref{gammalemma}`, and residual overweight bounds on `ℱ`.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.connectedNullTrees_disjoint_of_ne`: disjointness of `𝒵_u`.
* `Papers.arxiv_2506_09767.CoreSetup.notMem_familyG_of_mem_familyF`: `ℱ ∩ 𝒢 = ∅`.
* `Papers.arxiv_2506_09767.CoreSetup.gammaInit_add_sum_connectedNullTrees_le_treeBeta`:
  `γ(T_u) + ∑_{T_o ∈ 𝒵_u} γ(T_o) ≤ β(T_u)` for `T_u ∉ 𝒢 ∪ ℱ`.
* `Papers.arxiv_2506_09767.CoreSetup.sum_gammaInit_connectedNullTrees_le_treeBeta_of_mem_familyF`,
  `Papers.arxiv_2506_09767.CoreSetup.treeBeta_nonneg_of_mem_familyF`: bounds on `ℱ`.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2, Lemma 4.11 (`\label{gammalemma}`, `\eqref{Ggamma}`, lines 1295–1372).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Walk-Peeling, Disjointness, Separation, and Accounting Helpers -/

private lemma peel_head_of_isPath {V : Type*} {G : SimpleGraph V} {a b a' : V}
    (P : G.Walk a b) (hP : P.IsPath) (hlen : 1 ≤ P.length) (hsnd : P.snd = a') :
    ∃ Q : G.Walk a' b, Q.IsPath ∧ Q.length + 1 = P.length ∧ a ∉ Q.support ∧
      (2 ≤ P.length → Q.penultimate = P.penultimate) ∧ ∀ z ∈ Q.support, z ∈ P.support := by
  subst a'; have hPnil : ¬P.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hpair :=
    (Walk.cons_isPath_iff (P.adj_snd hPnil) P.tail).mp ((P.cons_tail_eq hPnil).symm ▸ hP)
  refine ⟨P.tail, hpair.1, P.length_tail_add_one hPnil, hpair.2, fun h2 ↦ ?_,
    fun z hz ↦ mem_support_of_mem_tail_support hPnil hz⟩
  have hlen_tail := P.length_tail_add_one hPnil
  rw [Walk.penultimate, Walk.penultimate, show P.tail.length - 1 = P.length - 2 by omega,
    show P.length - 1 = P.length - 2 + 1 by omega]
  have hcon : P.getVert (P.length - 2 + 1) =
      (Walk.cons (P.adj_snd hPnil) P.tail).getVert (P.length - 2 + 1) := by
    rw [P.cons_tail_eq hPnil]
  rw [hcon]; exact (Walk.getVert_cons_succ P.tail (P.adj_snd hPnil)).symm

private lemma false_of_two_grayEdges_to_subtreeGray_one (cs : CoreSetup ℓ G)
    {X₁ X₂ Y : Finset V} (hX : Disjoint X₁ X₂) (hYX₂ : Disjoint Y X₂)
    (hY : ∑ z ∈ Y, cs.grayDeg z = 1) {a₁ b₁ a₂ b₂ : V} (ha₁ : a₁ ∈ X₁) (hb₁ : b₁ ∈ Y)
    (he₁ : s(a₁, b₁) ∈ cs.grayEdges) (ha₂ : a₂ ∈ X₂) (hb₂ : b₂ ∈ Y)
    (he₂ : s(a₂, b₂) ∈ cs.grayEdges) : False := by
  have he₁₂ : s(a₁, b₁) ≠ s(a₂, b₂) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp hX ha₁ (h1 ▸ ha₂)
    · exact Finset.disjoint_left.mp hYX₂ hb₁ (h2 ▸ ha₂)
  by_cases hb : b₁ = b₂
  · subst b₂
    have hsub : ({s(a₁, b₁), s(a₂, b₁)} : Finset (Sym2 V)) ⊆ cs.grayEdges.filter (b₁ ∈ ·) :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨he₁, Sym2.mem_mk_right _ _⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨he₂, Sym2.mem_mk_right _ _⟩)⟩
    have hgb : 2 ≤ cs.grayDeg b₁ := by rw [grayDeg_apply, ← card_pair he₁₂]; exact card_le_card hsub
    have := Finset.single_le_sum (f := cs.grayDeg) (fun _ _ ↦ Nat.zero_le _) hb₁; omega
  · have := cs.pos_grayDeg_of_mem_grayEdges he₁ (Sym2.mem_mk_right _ _)
    have := cs.pos_grayDeg_of_mem_grayEdges he₂ (Sym2.mem_mk_right _ _)
    have := Finset.add_le_sum (s := Y) (f := cs.grayDeg) (fun _ _ ↦ Nat.zero_le _) hb₁ hb₂ hb; omega

/-- Adjacent null-tree families `𝒵_{u₁}` and `𝒵_{u₂}` are disjoint for distinct
`u₁, u₂ ∈ D_1`. -/
theorem connectedNullTrees_disjoint_of_ne (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u₁ u₂ : V} (hu₁ : u₁ ∈ cs.layerD 1)
    (hu₂ : u₂ ∈ cs.layerD 1) (hne : u₁ ≠ u₂) :
    Disjoint (cs.connectedNullTrees u₁) (cs.connectedNullTrees u₂) := by
  rw [Finset.disjoint_left]; intro o ho₁ ho₂
  obtain ⟨ho, a₁, ha₁, b₁, hb₁, he₁⟩ := cs.mem_connectedNullTrees.mp ho₁
  obtain ⟨_, a₂, ha₂, b₂, hb₂, he₂⟩ := cs.mem_connectedNullTrees.mp ho₂
  have ho1 := (cs.isNullTree_iff.mp ho).1
  have hsg1 := cs.subtreeGray_of_isFigOneTree ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp ho)
  rw [subtreeGray_def] at hsg1
  exact cs.false_of_two_grayEdges_to_subtreeGray_one
    (cs.subtreeVerts_disjoint_of_layerD_one hu₁ hu₂ hne) (cs.subtreeVerts_disjoint_of_layerD_one
    ho1 hu₂ (cs.ne_of_mem_connectedNullTrees hℓ hG hu₂ ho₂)) hsg1 ha₁ hb₁ he₁ ha₂ hb₂ he₂

/-- No tree belongs to both `ℱ` and `𝒢`. -/
theorem notMem_familyG_of_mem_familyF (cs : CoreSetup ℓ G) {u : V} (hu : u ∈ cs.familyF) :
    u ∉ cs.familyG := fun huG ↦ by
  obtain ⟨_, _, c₁, c₂, hne, hch4, _⟩ := cs.isFigFourShape_iff.mp (cs.mem_familyF.mp hu).2.1
  have hcard2 : (cs.treeChildren u).card = 2 := by rw [hch4, card_pair hne]
  obtain ⟨huD, w, _, hwu, hch, _⟩ :=
    cs.isLeafGrayChain_iff.mp (cs.isFigTwoOne_iff.mp (cs.mem_familyG.mp huG).2.1)
  have := (cs.isBlackChain_iff.mp hch).2.2 u (cs.self_mem_subtreeVerts huD) hwu.symm; omega

private lemma treeBeta_eq_sub_eps_add_children (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.setD) (hu2 : 2 ≤ G.degree u) :
    (cs.vertexWeight u - (epsVal G u : ℝ) * alphaVal ℓ) +
        ∑ v ∈ cs.treeChildren u, (if G.degree v = 1 then 0 else cs.treeBeta v) =
      cs.treeBeta u := by
  rw [cs.treeBeta_eq_sum_sub_eps hℓ hG hu hu2]
  obtain ⟨heq, hu_not, hdisj⟩ := cs.subtreeVerts_eq_insert_biUnion hu
  rw [heq, sum_insert hu_not, sum_biUnion hdisj]; congr 1; refine sum_congr rfl fun v hv ↦ ?_
  have hvD := (cs.mem_treeChildren.mp hv).2.1; split_ifs with hv1
  · obtain ⟨hemp, hgv0⟩ := (cs.degree_eq_one_iff_of_mem_setD hvD).mp hv1
    have hs := (cs.subtreeVerts_eq_singleton_iff hvD).mpr hemp
    have hsg0 : cs.subtreeGray v = 0 := by rw [subtreeGray_def, hs, sum_singleton, hgv0]
    have heps0 : epsVal G v = 0 := by simp [epsVal_apply, hv1]
    rw [hs, sum_singleton, vertexWeight_def, hsg0, hgv0, heps0]; simp
  · exact cs.treeBeta_eq_sum_sub_eps hℓ hG hvD
      (by have := cs.one_le_degree_of_mem_setD hvD; omega)

private lemma card_connectedNullTrees_le_subtreeGray (cs : CoreSetup ℓ G) (u : V) :
    (cs.connectedNullTrees u).card ≤ cs.subtreeGray u :=
  (cs.card_connectedNullTrees_add_le_subtreeGray (A := ∅) (empty_subset _) (by simp)).trans_eq
    (add_zero _)

private lemma sum_gammaInit_connectedNullTrees_le (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ) (u : V) :
    ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o ≤
      ((cs.connectedNullTrees u).card : ℝ) * alphaVal ℓ :=
  (sum_le_card_nsmul _ _ _ fun _ ho ↦ cs.gammaInit_le_alpha_of_isNullTree (by omega)
    (cs.mem_connectedNullTrees.mp ho).1).trans_eq (nsmul_eq_mul _ _)

private lemma child_treeBeta_le_of_zero_grayDeg (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v : V} (hu : cs.IsPositiveTree u)
    (hgu0 : cs.grayDeg u = 0) (hvC : v ∈ cs.treeChildren u) (hv2 : 2 ≤ G.degree v) :
    ((cs.subtreeGray u : ℝ) - (epsVal G u : ℝ) + (cs.treeBetaNat v : ℝ)) * alphaVal ℓ ≤
      cs.treeBeta u := by
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) (cs.isPositiveTree_iff.mp hu).1
  have hvD := (cs.mem_treeChildren.mp hvC).2.1
  have hsum_eq := cs.treeBeta_eq_sub_eps_add_children hℓ hG huD
    (cs.two_le_degree_of_isPositiveTree hℓ hu)
  have hvw_eq : cs.vertexWeight u - (epsVal G u : ℝ) * alphaVal ℓ =
      ((cs.subtreeGray u : ℝ) - (epsVal G u : ℝ)) * alphaVal ℓ := by
    have hle := cs.epsVal_le_wtNat hℓ hG huD; rw [hgu0, mul_zero, add_zero] at hle
    rw [cs.vertexWeight_sub_eps_eq hℓ hG huD, vertexExcessNat_apply, hgu0, mul_zero, add_zero,
      Nat.cast_sub hle]
  have hv_le_sum : cs.treeBeta v ≤
      ∑ x ∈ cs.treeChildren u, (if G.degree x = 1 then 0 else cs.treeBeta x) := by
    rw [← (ite_eq_right_iff (x := (0 : ℝ)).mpr fun h ↦ absurd h (by omega) :
      (if G.degree v = 1 then (0 : ℝ) else cs.treeBeta v) = cs.treeBeta v)]
    refine Finset.single_le_sum
      (f := fun x ↦ if G.degree x = 1 then (0 : ℝ) else cs.treeBeta x) (fun x hx ↦ ?_) hvC
    split_ifs; · exact le_rfl
    · exact cs.treeBeta_nonneg_of_two_le_degree hℓ hG (cs.mem_treeChildren.mp hx).2.1
        (by have := cs.one_le_degree_of_mem_setD (cs.mem_treeChildren.mp hx).2.1; omega)
  rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hvD hv2] at hv_le_sum; linarith

private lemma child_treeBetaNat_le_two (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v : V} (hu : cs.IsPositiveTree u)
    (hgu0 : cs.grayDeg u = 0) (hvC : v ∈ cs.treeChildren u) (hv2 : 2 ≤ G.degree v)
    (hlt : cs.treeBeta u < cs.gammaInit u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o) :
    cs.treeBetaNat v ≤ 2 := by
  by_contra hge3; have hα := alphaVal_pos (by omega : 3 ≤ ℓ)
  have hm_le := cs.card_connectedNullTrees_le_subtreeGray u
  have hγu_le := cs.gammaInit_le_three_sub_epsVal hℓ hG hu
  have hsumγ_le := cs.sum_gammaInit_connectedNullTrees_le hℓ u
  have hbeta_lb := cs.child_treeBeta_le_of_zero_grayDeg hℓ hG hu hgu0 hvC hv2
  have hbn : (3 : ℝ) ≤ cs.treeBetaNat v := by exact_mod_cast (by omega : 3 ≤ cs.treeBetaNat v)
  have hlt_r := lt_of_mul_lt_mul_right (by nlinarith :
    ((cs.subtreeGray u : ℝ) - (epsVal G u : ℝ) + 3) * alphaVal ℓ <
      (3 - (epsVal G u : ℝ) + ((cs.connectedNullTrees u).card : ℝ)) * alphaVal ℓ) hα.le
  have : cs.subtreeGray u + 3 < 3 + (cs.connectedNullTrees u).card := by
    exact_mod_cast (by linarith :
      (cs.subtreeGray u : ℝ) + 3 < 3 + ((cs.connectedNullTrees u).card : ℝ))
  omega

private lemma leaf_spec_of_isLeafGrayChain (cs : CoreSetup ℓ G) {c : V} {tc : ℕ}
    (hc : cs.IsLeafGrayChain c tc) :
    ∃ w ∈ cs.subtreeVerts c, w ∈ cs.layerD tc ∧ cs.grayDeg w = 1 ∧ cs.treeChildren w = ∅ ∧
      ∀ x ∈ cs.subtreeVerts c, x ≠ w → cs.grayDeg x = 0 := by
  obtain ⟨_, w, hwL, _, hch, hgw1, hrest⟩ := cs.isLeafGrayChain_iff.mp hc
  exact ⟨w, (cs.isBlackChain_iff.mp hch).1, hwL, hgw1, (cs.isBlackChain_iff.mp hch).2.1, hrest⟩

private lemma notMem_child_subtreeVerts_of_ne (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {u y o : V} (hu1 : u ∈ cs.layerD 1) (hy_sub : y ∈ cs.subtreeVerts u)
    (ho1 : o ∈ cs.layerD 1) (hou : o ≠ u) :
    ∀ x ∈ cs.treeChildren y, o ∉ cs.subtreeVerts x := fun x hx ho_mem ↦
  Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu1 ho1 hou.symm)
    (cs.subtreeVerts_trans hy_sub (cs.exists_subtreeVerts_mem_of_mem_child
      (cs.mem_subtreeVerts.mp hy_sub).2.1 hx ho_mem))
    (cs.self_mem_subtreeVerts (cs.mem_setD_of_mem_layerD_one (by omega) ho1))

private lemma card_connectedNullTrees_add_card_le_subtreeGray_of_leaves (cs : CoreSetup ℓ G)
    {u w : V} (hwD : w ∈ cs.setD) (hw_sub : cs.subtreeVerts w ⊆ cs.subtreeVerts u)
    {S : Finset V} (hS_sub : S ⊆ cs.treeChildren w)
    (hS_leaf : ∀ c ∈ S, ∃ x ∈ cs.subtreeVerts c, cs.grayDeg x = 1 ∧
      ¬∃ o ∈ cs.connectedNullTrees u, ∃ b ∈ cs.subtreeVerts o, s(x, b) ∈ cs.grayEdges) :
    (cs.connectedNullTrees u).card + S.card ≤ cs.subtreeGray u := by
  classical
  have hdisj := (cs.subtreeVerts_eq_insert_biUnion hwD).2.2
  have hA_card : (S.attach.image fun c ↦ (hS_leaf c.1 c.2).choose).card = S.card := by
    rw [← card_attach (s := S)]; refine card_image_of_injOn fun c₁ _ c₂ _ heq ↦ ?_
    ext; by_contra hne
    exact Finset.disjoint_left.mp (hdisj (hS_sub c₁.2) (hS_sub c₂.2) hne)
      (hS_leaf c₁.1 c₁.2).choose_spec.1 (heq ▸ (hS_leaf c₂.1 c₂.2).choose_spec.1)
  rw [← hA_card]; refine cs.card_connectedNullTrees_add_le_subtreeGray (fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hx
    exact hw_sub (cs.exists_subtreeVerts_mem_of_mem_child hwD (hS_sub c.2)
      (hS_leaf c.1 c.2).choose_spec.1)) fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hx; exact (hS_leaf c.1 c.2).choose_spec.2

private lemma sum_gammaInit_le_of_branch_gray (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u w : V} (hu : cs.IsPositiveTree u)
    (hwD : w ∈ cs.setD) (hw_sub : cs.subtreeVerts w ⊆ cs.subtreeVerts u)
    {P : Finset V} (hP_sub : P ⊆ cs.treeChildren w) (hP_ne : P.Nonempty)
    (hP_spec : ∀ c ∈ P, ∃ o ∈ cs.connectedNullTrees u,
      (∃ a ∈ cs.subtreeVerts c, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges) ∧
      s(cs.rootOf u, cs.rootOf o) ∈ cs.grayEdges) :
    cs.gammaInit u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o ≤
      ((1 + (P.card : ℝ)) / 3 +
        (((cs.connectedNullTrees u).card : ℝ) - (P.card : ℝ))) * alphaVal ℓ := by
  classical
  have hu1 := (cs.isPositiveTree_iff.mp hu).1; let Z := cs.connectedNullTrees u
  let O := P.attach.image fun c ↦ (hP_spec c.1 c.2).choose
  have hO_sub : O ⊆ Z := fun o ho ↦ by
    obtain ⟨c, _, rfl⟩ := mem_image.mp ho; exact (hP_spec c.1 c.2).choose_spec.1
  have hO_card : O.card = P.card := by
    rw [← card_attach (s := P)]; refine card_image_of_injOn fun c₁ _ c₂ _ heq ↦ ?_
    ext; by_contra hne
    have hoZ := (hP_spec c₁.1 c₁.2).choose_spec.1
    have ho1 := (cs.isNullTree_iff.mp (cs.mem_connectedNullTrees.mp hoZ).1).1
    have hsg1 := cs.subtreeGray_of_isFigOneTree
      ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp (cs.mem_connectedNullTrees.mp hoZ).1)
    rw [subtreeGray_def] at hsg1
    obtain ⟨a₁, ha₁, b₁, hb₁, he₁⟩ := (hP_spec c₁.1 c₁.2).choose_spec.2.1
    obtain ⟨a₂, ha₂, b₂, hb₂, he₂⟩ := (hP_spec c₂.1 c₂.2).choose_spec.2.1
    exact cs.false_of_two_grayEdges_to_subtreeGray_one
      ((cs.subtreeVerts_eq_insert_biUnion hwD).2.2 (hP_sub c₁.2) (hP_sub c₂.2) hne)
      ((cs.subtreeVerts_disjoint_of_layerD_one ho1 hu1
        (cs.ne_of_mem_connectedNullTrees hℓ hG hu1 hoZ)).mono_right
        (hw_sub.trans' (cs.exists_subtreeVerts_mem_of_mem_child hwD (hP_sub c₂.2))))
      hsg1 ha₁ hb₁ he₁ ha₂ (heq ▸ hb₂) he₂
  obtain ⟨c₀, hc₀⟩ := hP_ne
  have hγu := cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg (Or.inl hu)
    (cs.pos_grayDeg_of_mem_grayEdges (hP_spec c₀ hc₀).choose_spec.2.2 (Sym2.mem_mk_left _ _))
  have hsum_O : ∑ o ∈ O, cs.gammaInit o = (P.card : ℝ) * (alphaVal ℓ / 3) := by
    rw [← hO_card, ← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun o ho ↦ ?_
    obtain ⟨c, _, rfl⟩ := mem_image.mp ho
    exact cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg
      (Or.inr (cs.mem_connectedNullTrees.mp (hP_spec c.1 c.2).choose_spec.1).1)
      (cs.pos_grayDeg_of_mem_grayEdges (hP_spec c.1 c.2).choose_spec.2.2 (Sym2.mem_mk_right _ _))
  have hsum_rest : ∑ o ∈ Z \ O, cs.gammaInit o ≤ (((Z.card - P.card : ℕ) : ℝ)) * alphaVal ℓ := by
    rw [← hO_card, ← card_sdiff_of_subset hO_sub]
    exact (sum_le_card_nsmul _ _ _ fun o ho ↦ cs.gammaInit_le_alpha_of_isNullTree (by omega)
      (cs.mem_connectedNullTrees.mp (mem_sdiff.mp ho).1).1).trans_eq (nsmul_eq_mul _ _)
  rw [← sum_sdiff hO_sub, hsum_O, hγu, Nat.cast_sub (hO_card ▸ card_le_card hO_sub)] at *; linarith

/-! ### 2. Lemma `\ref{gammalemma}`: Discharging Lower Bound Outside `𝒢 ∪ ℱ` -/

private lemma walk_snd_eq_rootOf_of_length_three (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u o : V} (hu1 : u ∈ cs.layerD 1)
    (hgu0 : cs.grayDeg u = 0) (ho : cs.IsNullTree o) (hou : o ≠ u) {Q : G.Walk u o}
    (hQ : Q.IsPath) (hQlen : Q.length = 3) : Q.snd = cs.rootOf u := by
  have hQnil : ¬Q.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have ho1 := (cs.isNullTree_iff.mp ho).1; have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hpen := cs.walk_penultimate_eq_rootOf_of_isFigOneTree hℓ ho1
    ((cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp ho)
    (Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu1 ho1 hou.symm)
      (cs.self_mem_subtreeVerts huD)) hQ hQnil (by omega)
  have hadj_ro : G.Adj Q.snd (cs.rootOf o) := by
    have hadj := Q.adj_getVert_succ (by omega : 1 < Q.length)
    have hv2 : Q.getVert 2 = Q.penultimate := by
      rw [Walk.penultimate, show Q.length - 1 = 2 by omega]
    change G.Adj (Q.getVert 1) (Q.getVert 2) at hadj; rwa [hv2, hpen] at hadj
  rcases (cs.adj_iff_of_grayDeg_eq_zero huD (cs.blackParent_eq_some_rootOf (by omega) hu1).1
      hgu0 Q.snd).mp (Q.adj_snd hQnil) with h | hC
  · exact h
  · exfalso; have hd2 : cs.distToRoots Q.snd = 2 := by
      rw [cs.distToRoots_of_mem_treeChildren hC, (cs.mem_layerD.mp hu1).2.2.2]
    have hd_le := (cs.distToRoots_le_of_reachable (cs.rootOf_mem_roots (by omega) ho1)
      (Walk.cons hadj_ro Walk.nil).reachable).trans (G.dist_le (Walk.cons hadj_ro Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hd_le; omega

private lemma hstep_at_child (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v o : V} (hu1 : u ∈ cs.layerD 1)
    (hgu0 : cs.grayDeg u = 0) (hvC : v ∈ cs.treeChildren u) (hgv0 : cs.grayDeg v = 0)
    (hch_v : ∀ x ∈ cs.treeChildren v, ∃ t ≥ ℓ - 4, cs.IsLeafGrayChain x t)
    (ho : cs.IsNullTree o) (hou : o ≠ u) {R : G.Walk v o} (hR : R.IsPath)
    (hRlen : R.length = cs.distToRoots v + 2) :
    ∃ Q : G.Walk u o, Q.IsPath ∧ Q.length = 3 ∧ Q.snd = cs.rootOf u := by
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hvD := (cs.mem_treeChildren.mp hvC).2.1
  have hdv : cs.distToRoots v = 2 := by
    rw [cs.distToRoots_of_mem_treeChildren hvC, (cs.mem_layerD.mp hu1).2.2.2]
  have hRnil : ¬R.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hRsnd : R.snd = u := cs.walk_snd_eq_parent_of_children_chains hℓ hvD (by omega)
    (cs.mem_treeChildren.mp hvC).2.2 hgv0
    (cs.notMem_child_subtreeVerts_of_ne hℓ hu1 (cs.exists_subtreeVerts_mem_of_mem_child huD hvC
      (cs.self_mem_subtreeVerts hvD)) (cs.isNullTree_iff.mp ho).1 hou)
    hR hRnil (by omega) (fun x hx _ ↦ hch_v x hx)
  obtain ⟨Q, hQ, hQlen, _⟩ := peel_head_of_isPath R hR (by omega) hRsnd
  exact ⟨Q, hQ, by omega, cs.walk_snd_eq_rootOf_of_length_three hℓ hG hu1 hgu0 ho hou hQ (by omega)⟩

private lemma hstep_at_grandchild (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v w o : V} (hu1 : u ∈ cs.layerD 1)
    (hgu0 : cs.grayDeg u = 0) (hvC : v ∈ cs.treeChildren u) (hgv0 : cs.grayDeg v = 0)
    (hwC : w ∈ cs.treeChildren v) (hgw0 : cs.grayDeg w = 0)
    (hv_ch : cs.treeChildren v = {w} ∨ ∃ p, p ≠ w ∧ cs.treeChildren v = {p, w} ∧ G.degree p = 1)
    (hch_w : ∀ x ∈ cs.treeChildren w, ∃ t ≥ ℓ - 4, cs.IsLeafGrayChain x t)
    (ho : cs.IsNullTree o) (hou : o ≠ u) {R : G.Walk w o} (hR : R.IsPath)
    (hRlen : R.length = cs.distToRoots w + 2) :
    ∃ Q : G.Walk u o, Q.IsPath ∧ Q.length = 3 ∧ Q.snd = cs.rootOf u := by
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hvD := (cs.mem_treeChildren.mp hvC).2.1; have hwD := (cs.mem_treeChildren.mp hwC).2.1
  have hdw : cs.distToRoots w = 3 := by
    rw [cs.distToRoots_of_mem_treeChildren hwC, cs.distToRoots_of_mem_treeChildren hvC,
      (cs.mem_layerD.mp hu1).2.2.2]
  have hRnil : ¬R.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hRsnd : R.snd = v := cs.walk_snd_eq_parent_of_children_chains hℓ hwD (by omega)
    (cs.mem_treeChildren.mp hwC).2.2 hgw0
    (cs.notMem_child_subtreeVerts_of_ne hℓ hu1 (cs.exists_subtreeVerts_mem_of_mem_child huD hvC
      (cs.exists_subtreeVerts_mem_of_mem_child hvD hwC (cs.self_mem_subtreeVerts hwD)))
      (cs.isNullTree_iff.mp ho).1 hou) hR hRnil (by omega) (fun x hx _ ↦ hch_w x hx)
  obtain ⟨R₁, hR₁, hR₁len, hw_not_R₁, _⟩ := peel_head_of_isPath R hR (by omega) hRsnd
  have hR₁nil : ¬R₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hR₁snd : R₁.snd = u := by
    rcases (cs.adj_iff_of_grayDeg_eq_zero hvD (cs.mem_treeChildren.mp hvC).2.2 hgv0
        R₁.snd).mp (R₁.adj_snd hR₁nil) with hu_eq | hsnd_ch
    · exact hu_eq
    · exfalso
      have hp_or : R₁.snd = w ∨ ∃ p, R₁.snd = p ∧ cs.treeChildren v = {p, w} ∧ G.degree p = 1 := by
        rcases hv_ch with hs | ⟨p, _, hp, hp1⟩
        · left; simpa [hs] using hsnd_ch
        · rw [hp, mem_insert, mem_singleton] at hsnd_ch
          exact hsnd_ch.elim (fun h ↦ Or.inr ⟨p, h, hp, hp1⟩) Or.inl
      rcases hp_or with hsnd_w | ⟨p, hsnd_p, hpair, hp1⟩
      · exact hw_not_R₁ (hsnd_w ▸ R₁.getVert_mem_support 1)
      · have hpC : p ∈ cs.treeChildren v := hpair ▸ mem_insert_self p {w}
        obtain ⟨R₂, _, hR₂len, hv_not_R₂, _⟩ := peel_head_of_isPath R₁ hR₁ (by omega) hsnd_p
        have hR₂nil : ¬R₂.Nil := fun h ↦ by have := h.length_eq_zero; omega
        have hR₂snd := (adj_iff_of_degree_eq_one hp1
          (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hpC).2.2) R₂.snd).mp
          (R₂.adj_snd hR₂nil)
        exact hv_not_R₂ (hR₂snd ▸ R₂.getVert_mem_support 1)
  obtain ⟨Q, hQ, hQlen, _⟩ := peel_head_of_isPath R₁ hR₁ (by omega) hR₁snd
  exact ⟨Q, hQ, by omega, cs.walk_snd_eq_rootOf_of_length_three hℓ hG hu1 hgu0 ho hou hQ (by omega)⟩

private lemma false_of_starlike_branch_bound (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v w : V} (hu : cs.IsPositiveTree u)
    (hgu0 : cs.grayDeg u = 0) (hvC : v ∈ cs.treeChildren u) (hv2 : 2 ≤ G.degree v)
    (hbn_ge1 : 1 ≤ cs.treeBetaNat v) (hbn_le2 : cs.treeBetaNat v ≤ 2)
    (hlt : cs.treeBeta u < cs.gammaInit u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o)
    (hw_sub : w ∈ cs.subtreeVerts u) (hdw : cs.distToRoots w ≤ 3)
    (hcard2 : 2 ≤ (cs.treeChildren w).card)
    (hchains : ∀ c ∈ cs.treeChildren w, ∃ t ≥ ℓ - 3, cs.IsLeafGrayChain c t)
    (L2 : Finset V) (hL2_sub : L2 ⊆ cs.treeChildren w) (hL2_fig : ∀ c ∈ L2, cs.IsFigOneTree c)
    (hL2_ge : 3 ≤ L2.card + cs.treeBetaNat v)
    (hstep : ∀ {o : V}, cs.IsNullTree o → o ≠ u → ∀ {c : V}, c ∈ cs.treeChildren w →
      cs.IsFigOneTree c → ∀ (R : G.Walk w o), R.IsPath → R.length = cs.distToRoots w + 2 →
      c ∉ R.support → ∃ Q : G.Walk u o, Q.IsPath ∧ Q.length = 3 ∧ Q.snd = cs.rootOf u) :
    False := by
  classical
  have hu1 := (cs.isPositiveTree_iff.mp hu).1; have hwD := (cs.mem_subtreeVerts.mp hw_sub).2.1
  have hα := alphaVal_pos (by omega : 3 ≤ ℓ); let Z := cs.connectedNullTrees u
  let P_br := L2.filter fun c ↦
    ∃ o ∈ Z, ∃ a ∈ cs.subtreeVerts c, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges
  let Q_br := L2.filter fun c ↦
    ¬∃ o ∈ Z, ∃ a ∈ cs.subtreeVerts c, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges
  have hPQ : P_br.card + Q_br.card = L2.card := Finset.card_filter_add_card_filter_not _
  have hmQ_le : Z.card + Q_br.card ≤ cs.subtreeGray u :=
    cs.card_connectedNullTrees_add_card_le_subtreeGray_of_leaves hwD (cs.subtreeVerts_trans hw_sub)
      (fun _ hcQ ↦ hL2_sub (mem_filter.mp hcQ).1) fun c hcQ ↦ by
        obtain ⟨x, hx_sub, _, hgx1, _, _⟩ :=
          cs.leaf_spec_of_isLeafGrayChain (cs.isFigOneTree_iff.mp (hL2_fig c (mem_filter.mp hcQ).1))
        exact ⟨x, hx_sub, hgx1, fun ⟨o, hoZ, b, hb, hab⟩ ↦
          (mem_filter.mp hcQ).2 ⟨o, hoZ, x, hx_sub, b, hb, hab⟩⟩
  have hbeta_lb := cs.child_treeBeta_le_of_zero_grayDeg hℓ hG hu hgu0 hvC hv2
  by_cases hp0 : P_br.card = 0
  · have hm_le : Z.card ≤ cs.subtreeGray u := hmQ_le.trans' (Nat.le_add_right _ _)
    have hγu_le := cs.gammaInit_le_three_sub_epsVal hℓ hG hu
    have hsumγ_le := cs.sum_gammaInit_connectedNullTrees_le hℓ u
    have hlt_mul := lt_of_mul_lt_mul_right (by linarith :
      ((cs.subtreeGray u : ℝ) - (epsVal G u : ℝ) + (cs.treeBetaNat v : ℝ)) * alphaVal ℓ <
        (3 - (epsVal G u : ℝ) + (Z.card : ℝ)) * alphaVal ℓ) hα.le
    have : cs.subtreeGray u + cs.treeBetaNat v < 3 + Z.card := by
      exact_mod_cast (by linarith :
        (cs.subtreeGray u : ℝ) + (cs.treeBetaNat v : ℝ) < 3 + (Z.card : ℝ))
    omega
  · have hP_spec : ∀ c ∈ P_br, ∃ o ∈ Z,
        (∃ a ∈ cs.subtreeVerts c, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges) ∧
        s(cs.rootOf u, cs.rootOf o) ∈ cs.grayEdges := fun c hcP ↦ by
      have hcC := hL2_sub (mem_filter.mp hcP).1; have hc_fig := hL2_fig c (mem_filter.mp hcP).1
      obtain ⟨o, hoZ, a, ha, b, hb, hab⟩ := (mem_filter.mp hcP).2
      have ho_null := (cs.mem_connectedNullTrees.mp hoZ).1
      have hou := cs.ne_of_mem_connectedNullTrees hℓ hG hu1 hoZ
      obtain ⟨c', hc'_er⟩ := card_pos.mp (by rw [card_erase_of_mem hcC]; omega :
        0 < ((cs.treeChildren w).erase c).card)
      obtain ⟨_, _, hc'_chain⟩ := hchains c' (mem_of_mem_erase hc'_er)
      have hsub_w := cs.subtreeVerts_trans hw_sub
      exact ⟨o, hoZ, ⟨a, ha, b, hb, hab⟩, cs.leafGrayChain_branch_root_adj hℓ hG hu1 ho_null hou
        ((cs.subtreeVerts_eq_insert_biUnion hwD).2.2 hcC (mem_of_mem_erase hc'_er)
          (ne_of_mem_erase hc'_er).symm)
        ((cs.exists_subtreeVerts_mem_of_mem_child hwD hcC).trans hsub_w)
        ((cs.exists_subtreeVerts_mem_of_mem_child hwD (mem_of_mem_erase hc'_er)).trans hsub_w)
        (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hcC).2.2).symm
        (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp (mem_of_mem_erase hc'_er)).2.2).symm
        rfl (by have := cs.distToRoots_of_mem_treeChildren (mem_of_mem_erase hc'_er); omega)
        (cs.isFigOneTree_iff.mp hc_fig) hc'_chain hdw (cs.distToRoots_of_mem_treeChildren hcC)
        ha hb hab (fun R hR hRlen hc_not ↦ hstep ho_null hou hcC hc_fig R hR hRlen hc_not)⟩
    have hsumZ_ub := cs.sum_gammaInit_le_of_branch_gray hℓ hG hu hwD (cs.subtreeVerts_trans hw_sub)
      (fun _ hcP ↦ hL2_sub (mem_filter.mp hcP).1) (card_pos.mp (Nat.pos_of_ne_zero hp0)) hP_spec
    have heps_le2 : (epsVal G u : ℝ) ≤ 2 := by exact_mod_cast epsVal_le_two (G := G) u
    have hm_le_real : (Z.card : ℝ) ≤ (cs.subtreeGray u : ℝ) - (Q_br.card : ℝ) := by
      have : (Z.card : ℝ) + (Q_br.card : ℝ) ≤ (cs.subtreeGray u : ℝ) := by exact_mod_cast hmQ_le
      linarith
    have hlt_simp := lt_of_mul_lt_mul_right (by
      have h1 : ((cs.subtreeGray u : ℝ) - 2 + (cs.treeBetaNat v : ℝ)) * alphaVal ℓ ≤
          ((cs.subtreeGray u : ℝ) - (epsVal G u : ℝ) + (cs.treeBetaNat v : ℝ)) * alphaVal ℓ :=
        mul_le_mul_of_nonneg_right (by linarith) hα.le
      have h2 : ((1 + (P_br.card : ℝ)) / 3 + ((Z.card : ℝ) - (P_br.card : ℝ))) * alphaVal ℓ ≤
          ((1 + (P_br.card : ℝ)) / 3 +
            ((cs.subtreeGray u : ℝ) - (Q_br.card : ℝ) - (P_br.card : ℝ))) * alphaVal ℓ :=
        mul_le_mul_of_nonneg_right (by linarith) hα.le
      linarith : ((cs.subtreeGray u : ℝ) - 2 + (cs.treeBetaNat v : ℝ)) * alphaVal ℓ <
        ((1 + (P_br.card : ℝ)) / 3 +
          ((cs.subtreeGray u : ℝ) - (Q_br.card : ℝ) - (P_br.card : ℝ))) * alphaVal ℓ) hα.le
    have : 3 * cs.treeBetaNat v + 2 * P_br.card + 3 * Q_br.card < 7 := by
      exact_mod_cast (by linarith :
        3 * (cs.treeBetaNat v : ℝ) + 2 * (P_br.card : ℝ) + 3 * (Q_br.card : ℝ) < 7)
    omega

private lemma false_of_child_two_le_subtreeGray (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v : V} (hu : cs.IsPositiveTree u)
    (hgu0 : cs.grayDeg u = 0) (hvC : v ∈ cs.treeChildren u) (hsg_ge2 : 2 ≤ cs.subtreeGray v)
    (hlt : cs.treeBeta u < cs.gammaInit u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o) :
    False := by
  have hu1 := (cs.isPositiveTree_iff.mp hu).1
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hvD := (cs.mem_treeChildren.mp hvC).2.1
  have hdv : cs.distToRoots v = 2 := by
    rw [cs.distToRoots_of_mem_treeChildren hvC, (cs.mem_layerD.mp hu1).2.2.2]
  have hvL2 : v ∈ cs.layerD 2 := hdv ▸ (cs.mem_layerD_distToRoots_of_mem_setD hvD).2
  have hv_ge2 : 2 ≤ G.degree v := by
    by_contra hlt2; have := (cs.subtreeGray_eq_zero_iff hℓ hG hvD).mpr
      (by have := cs.one_le_degree_of_mem_setD hvD; omega); omega
  have hbn_le2 := cs.child_treeBetaNat_le_two hℓ hG hu hgu0 hvC hv_ge2 hlt
  have hbn_ne0 : cs.treeBetaNat v ≠ 0 := fun h0 ↦ by
    have hb0 : cs.treeBeta v = 0 := by
      rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hvD hv_ge2, h0, Nat.cast_zero, zero_mul]
    have := cs.subtreeGray_of_isFigOneTree (cs.isFigOneTree_of_treeBeta_eq_zero hℓ hG
      (mem_union_left _ (mem_union_left _ (mem_union_right _ hvL2))) hb0); omega
  let StepProp (w : V) : Prop := ∀ {o : V}, cs.IsNullTree o → o ≠ u → ∀ {c : V},
    c ∈ cs.treeChildren w → cs.IsFigOneTree c → ∀ (R : G.Walk w o), R.IsPath →
    R.length = cs.distToRoots w + 2 → c ∉ R.support →
    ∃ Q : G.Walk u o, Q.IsPath ∧ Q.length = 3 ∧ Q.snd = cs.rootOf u
  have run : ∀ (w : V), w ∈ cs.subtreeVerts u → cs.distToRoots w ≤ 3 →
      2 ≤ (cs.treeChildren w).card →
      (∀ c ∈ cs.treeChildren w, ∃ t ≥ ℓ - 3, cs.IsLeafGrayChain c t) →
      ∀ L2 : Finset V, L2 ⊆ cs.treeChildren w → (∀ c ∈ L2, cs.IsFigOneTree c) →
      3 ≤ L2.card + cs.treeBetaNat v → StepProp w → False :=
    fun w hw_sub hdw hcard2 hch L2 hL2s hL2f hL2g hstep ↦ cs.false_of_starlike_branch_bound hℓ hG
      hu hgu0 hvC hv_ge2 (by omega) hbn_le2 hlt hw_sub hdw hcard2 hch L2 hL2s hL2f hL2g hstep
  have hv_sub := cs.exists_subtreeVerts_mem_of_mem_child huD hvC (cs.self_mem_subtreeVerts hvD)
  have child_info : ∀ {w : V}, w ∈ cs.treeChildren v →
      w ∈ cs.subtreeVerts u ∧ cs.distToRoots w ≤ 3 := fun hwC ↦
    ⟨cs.exists_subtreeVerts_mem_of_mem_child huD hvC (cs.exists_subtreeVerts_mem_of_mem_child hvD
      hwC (cs.self_mem_subtreeVerts (cs.mem_treeChildren.mp hwC).2.1)),
      by have := cs.distToRoots_of_mem_treeChildren hwC; omega⟩
  have run_twoTwo : ∀ (w : V), w ∈ cs.subtreeVerts u → cs.distToRoots w ≤ 3 →
      cs.IsFigTwoTwo w → StepProp w → False := fun w hw_sub hdw hw22 hstep ↦ by
    obtain ⟨_, c₁, c₂, hne, hch, hf₁, hf₂⟩ := cs.isFigTwoTwo_iff.mp hw22
    exact run w hw_sub hdw (by rw [hch, card_pair hne]) (fun c hc ↦ by
        rw [hch, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp ‹_›⟩)
      {c₁, c₂} (by rw [hch])
      (fun c hc ↦ by rw [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> assumption)
      (by rw [card_pair hne]; omega) hstep
  have run_threeThree : ∀ (w : V), 2 ≤ cs.treeBetaNat v → w ∈ cs.subtreeVerts u →
      cs.distToRoots w ≤ 3 → cs.IsFigThreeThree w → StepProp w → False :=
    fun w hbn2 hw_sub hdw hw33 hstep ↦ by
    obtain ⟨_, c₁, c₂, hne, hch, hf₁, hf₂⟩ := cs.isFigThreeThree_iff.mp hw33
    exact run w hw_sub hdw (by rw [hch, card_pair hne]) (fun c hc ↦ by
        rw [hch, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
        · exact ⟨ℓ - 3, le_rfl, cs.isFigTwoOne_iff.mp hf₁⟩
        · exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp hf₂⟩)
      {c₂} (singleton_subset_iff.mpr (hch ▸ mem_insert_of_mem (mem_singleton_self _)))
      (fun _ hc ↦ (mem_singleton.mp hc) ▸ hf₂) (by rw [card_singleton]; omega) hstep
  have step_v : cs.grayDeg v = 0 →
      (∀ x ∈ cs.treeChildren v, ∃ t ≥ ℓ - 3, cs.IsLeafGrayChain x t) → StepProp v :=
    fun hgv0 hch {o} ho hou {c} _ _ R hR hRlen _ ↦ cs.hstep_at_child hℓ hG hu1 hgu0 hvC hgv0
      (fun x hx ↦ let ⟨t, ht, hc⟩ := hch x hx; ⟨t, by omega, hc⟩) ho hou hR hRlen
  have step_w : ∀ (w : V), cs.grayDeg v = 0 → w ∈ cs.treeChildren v → cs.grayDeg w = 0 →
      (cs.treeChildren v = {w} ∨ ∃ p, p ≠ w ∧ cs.treeChildren v = {p, w} ∧ G.degree p = 1) →
      (∀ x ∈ cs.treeChildren w, ∃ t ≥ ℓ - 3, cs.IsLeafGrayChain x t) → StepProp w :=
    fun w hgv0 hwC hgw0 hvch hch {o} ho hou {c} _ _ R hR hRlen _ ↦ cs.hstep_at_grandchild hℓ hG hu1
      hgu0 hvC hgv0 hwC hgw0 hvch (fun x hx ↦ let ⟨t, ht, hc⟩ := hch x hx; ⟨t, by omega, hc⟩)
      ho hou hR hRlen
  rcases (by omega : cs.treeBetaNat v = 1 ∨ cs.treeBetaNat v = 2) with hbn1 | hbn2
  · have hbeta_v : cs.treeBeta v = alphaVal ℓ := by
      rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hvD hv_ge2, hbn1, Nat.cast_one, one_mul]
    rcases cs.isFigTwo_of_treeBeta_eq_alpha hℓ hG (mem_union_left _ hvL2) hbeta_v with
        h21 | h22 | h23
    · have := cs.subtreeGray_of_isFigTwoOne h21; omega
    · obtain ⟨hgv0, _, _, _, hch, hf₁, hf₂⟩ := cs.isFigTwoTwo_iff.mp h22
      exact run_twoTwo v hv_sub (by omega) h22 (step_v hgv0 fun c hc ↦ by
        rw [hch, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp ‹_›⟩)
    · obtain ⟨hgv0, p, w, hpw, hch_v, hp1, hw22⟩ := cs.isFigTwoThree_iff.mp h23
      obtain ⟨hgw0, _, _, _, hch_w, hf₁, hf₂⟩ := cs.isFigTwoTwo_iff.mp hw22
      have hwC : w ∈ cs.treeChildren v := hch_v ▸ mem_insert_of_mem (mem_singleton_self w)
      exact run_twoTwo w (child_info hwC).1 (child_info hwC).2 hw22
        (step_w w hgv0 hwC hgw0 (Or.inr ⟨p, hpw, hch_v, hp1⟩) fun c hc ↦ by
          rw [hch_w, mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl <;> exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp ‹_›⟩)
  · have hbeta_v : cs.treeBeta v = 2 * alphaVal ℓ := by
      rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hvD hv_ge2, hbn2, Nat.cast_ofNat]
    rcases cs.isFigThree_of_treeBeta_eq_two_mul_alpha hℓ hG hvL2 hbeta_v with
        h31 | h32 | h33 | h34 | h35
    · have := cs.subtreeGray_of_isLeafGrayChain (cs.isFigThreeOne_iff.mp h31); omega
    · obtain ⟨hgv0, c₁, c₂, c₃, h12, h13, h23, hch, hf₁, hf₂, hf₃⟩ := cs.isFigThreeTwo_iff.mp h32
      have hchains : ∀ c ∈ cs.treeChildren v, ∃ t ≥ ℓ - 3, cs.IsLeafGrayChain c t := fun c hc ↦ by
        rw [hch, mem_insert, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp ‹_›⟩
      exact run v hv_sub (by omega)
        (by rw [hch, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]; omega)
        hchains {c₁} (singleton_subset_iff.mpr (hch ▸ mem_insert_self _ _))
        (fun _ hc ↦ (mem_singleton.mp hc) ▸ hf₁) (by rw [card_singleton]; omega)
        (step_v hgv0 hchains)
    · obtain ⟨hgv0, _, _, _, hch, hf₁, hf₂⟩ := cs.isFigThreeThree_iff.mp h33
      exact run_threeThree v (by omega) hv_sub (by omega) h33 (step_v hgv0 fun c hc ↦ by
        rw [hch, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
        · exact ⟨ℓ - 3, le_rfl, cs.isFigTwoOne_iff.mp hf₁⟩
        · exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp hf₂⟩)
    · obtain ⟨hgv0, w, hch_v, hw22⟩ := cs.isFigThreeFour_iff.mp h34
      obtain ⟨hgw0, _, _, _, hch_w, hf₁, hf₂⟩ := cs.isFigTwoTwo_iff.mp hw22
      have hwC : w ∈ cs.treeChildren v := hch_v ▸ mem_singleton_self w
      exact run_twoTwo w (child_info hwC).1 (child_info hwC).2 hw22
        (step_w w hgv0 hwC hgw0 (Or.inl hch_v) fun c hc ↦ by
          rw [hch_w, mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl <;> exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp ‹_›⟩)
    · obtain ⟨hgv0, p, w, hpw, hch_v, hp1, hw33⟩ := cs.isFigThreeFive_iff.mp h35
      obtain ⟨hgw0, _, _, _, hch_w, hf₁, hf₂⟩ := cs.isFigThreeThree_iff.mp hw33
      have hwC : w ∈ cs.treeChildren v := hch_v ▸ mem_insert_of_mem (mem_singleton_self w)
      exact run_threeThree w (by omega) (child_info hwC).1 (child_info hwC).2 hw33
        (step_w w hgv0 hwC hgw0 (Or.inr ⟨p, hpw, hch_v, hp1⟩) fun c hc ↦ by
          rw [hch_w, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
          · exact ⟨ℓ - 3, le_rfl, cs.isFigTwoOne_iff.mp hf₁⟩
          · exact ⟨ℓ - 2, by omega, cs.isFigOneTree_iff.mp hf₂⟩)

/-- Discharging charge inequality for positive trees outside `𝒢 ∪ ℱ`: every positive tree
`T_u ∉ 𝒢 ∪ ℱ` satisfies `γ(T_u) + ∑_{T_o ∈ 𝒵_u} γ(T_o) ≤ β(T_u)`. -/
theorem gammaInit_add_sum_connectedNullTrees_le_treeBeta (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : cs.IsPositiveTree u)
    (hnotG : u ∉ cs.familyG) (hnotF : u ∉ cs.familyF) :
    cs.gammaInit u + ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o ≤ cs.treeBeta u := by
  classical
  have hu1 := (cs.isPositiveTree_iff.mp hu).1
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hdu1 : cs.distToRoots u = 1 := (cs.mem_layerD.mp hu1).2.2.2
  have hu_ge2 := cs.two_le_degree_of_isPositiveTree hℓ hu
  have hα := alphaVal_pos (by omega : 3 ≤ ℓ)
  have hm_le := cs.card_connectedNullTrees_le_subtreeGray u
  have hγu_le := cs.gammaInit_le_three_sub_epsVal hℓ hG hu
  have hsumγ_le := cs.sum_gammaInit_connectedNullTrees_le hℓ u
  by_cases hgu : 0 < cs.grayDeg u
  · have hsum_eq := cs.treeBeta_eq_sub_eps_add_children hℓ hG huD hu_ge2
    have hch_nn : 0 ≤ ∑ v ∈ cs.treeChildren u, (if G.degree v = 1 then 0 else cs.treeBeta v) :=
      sum_nonneg fun v hv ↦ by
        split_ifs; · exact le_rfl
        · exact cs.treeBeta_nonneg_of_two_le_degree hℓ hG (cs.mem_treeChildren.mp hv).2.1
            (by have := cs.one_le_degree_of_mem_setD (cs.mem_treeChildren.mp hv).2.1; omega)
    have hvw_lb : ((cs.subtreeGray u : ℝ) + 11 - (epsVal G u : ℝ)) * alphaVal ℓ ≤
        cs.vertexWeight u - (epsVal G u : ℝ) * alphaVal ℓ := by
      rw [vertexWeight_apply, hdu1]
      have h1 : (11 : ℝ) ≤ ((ℓ - 2 - 1 : ℕ) : ℝ) * (cs.grayDeg u : ℝ) := by
        exact_mod_cast (show 11 ≤ (ℓ - 2 - 1) * 1 by omega).trans (Nat.mul_le_mul_left _ hgu)
      nlinarith
    have : ((cs.connectedNullTrees u).card : ℝ) ≤ cs.subtreeGray u := by exact_mod_cast hm_le
    nlinarith
  · have hgu0 : cs.grayDeg u = 0 := by omega
    by_contra hlt_opp; have hlt := lt_of_not_ge hlt_opp
    have hch_sg_le1 : ∀ v ∈ cs.treeChildren u, cs.subtreeGray v ≤ 1 := fun v hvC ↦ by
      by_contra hgt1; exact cs.false_of_child_two_le_subtreeGray hℓ hG hu hgu0 hvC (by omega) hlt
    have hcard_ge1 : 1 ≤ (cs.treeChildren u).card := by
      have := cs.degree_eq_of_mem_setD huD; rw [hgu0] at this; omega
    have heps_u : epsVal G u = 1 := by
      by_cases hpend : ∀ z : V, G.Adj u z → G.degree z ≠ 1
      · exact epsVal_eq_one_of_no_pendant hu_ge2 hpend
      · exfalso; obtain ⟨_, _, p, hpC, hp1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG
          huD (epsVal_eq_two_of_not_no_pendant hu_ge2 hpend)
        have hcard_ge2 : 2 ≤ (cs.treeChildren u).card := by
          have := cs.degree_eq_of_mem_setD huD; rw [hgu0] at this; omega
        obtain ⟨x, hx_er⟩ := card_pos.mp (by rw [card_erase_of_mem hpC]; omega :
          0 < ((cs.treeChildren u).erase p).card)
        have := cs.two_le_subtreeGray_of_adj_pendant hℓ hG huD hpC hp1
          (mem_of_mem_erase hx_er) (ne_of_mem_erase hx_er)
        have := hch_sg_le1 x (mem_of_mem_erase hx_er); omega
    have hch_prop : ∀ v ∈ cs.treeChildren u, 2 ≤ G.degree v ∧ cs.subtreeGray v = 1 ∧
        cs.treeBetaNat v ≤ 2 ∧ cs.IsLeafGrayChain v (ℓ - 2 - cs.treeBetaNat v) := fun v hvC ↦ by
      have hvD := (cs.mem_treeChildren.mp hvC).2.1
      have hv_ge2 : 2 ≤ G.degree v := by
        have := cs.one_le_degree_of_mem_setD hvD
        have := degree_ne_one_of_epsVal_eq_one heps_u
          (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hvC).2.2).symm; omega
      have hsg1 : cs.subtreeGray v = 1 := by
        have hne0 : cs.subtreeGray v ≠ 0 :=
          fun h0 ↦ absurd ((cs.subtreeGray_eq_zero_iff hℓ hG hvD).mp h0) (by omega)
        have := hch_sg_le1 v hvC; omega
      have hbn_le2 := cs.child_treeBetaNat_le_two hℓ hG hu hgu0 hvC hv_ge2 hlt
      have hdv : cs.distToRoots v = 2 := by rw [cs.distToRoots_of_mem_treeChildren hvC, hdu1]
      have hgv0 : cs.grayDeg v = 0 := by
        by_contra hgv_pos; have hbn := cs.treeBetaNat_eq hvD; have := epsVal_le_two (G := G) v
        have hmult : ℓ - 4 ≤ (ℓ - 2 - cs.distToRoots v) * cs.grayDeg v := by
          rw [hdv]; exact (show ℓ - 4 = (ℓ - 2 - 2) * 1 by omega).trans_le
            (Nat.mul_le_mul_left _ (by omega))
        rw [vertexExcessNat_apply] at hbn; omega
      refine ⟨hv_ge2, hsg1, hbn_le2, ?_⟩
      rcases cs.isPathTree_of_subtreeGray_eq_one hℓ hG hvD hsg1 with
          ⟨_, _⟩ | ⟨_, w, hw_sub, hwu, hch, hgw1, hrest, _, hb_eq⟩
      · omega
      · rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hvD hv_ge2] at hb_eq
        have hsub_nat : cs.treeBetaNat v = ℓ - 2 - cs.distToRoots w := by
          exact_mod_cast mul_right_cancel₀ hα.ne' hb_eq
        obtain ⟨_, hwL⟩ := cs.mem_layerD_distToRoots_of_mem_setD (cs.mem_subtreeVerts.mp hw_sub).2.1
        exact cs.isLeafGrayChain_iff.mpr
          ⟨hvD, w, (show cs.distToRoots w = ℓ - 2 - cs.treeBetaNat v by omega) ▸ hwL,
            hwu, hch, hgw1, hrest⟩
    have hsg_u_eq : cs.subtreeGray u = (cs.treeChildren u).card := by
      rw [cs.subtreeGray_eq huD, hgu0, zero_add,
        sum_congr rfl (fun v hv ↦ (hch_prop v hv).2.1), sum_const, smul_eq_mul, mul_one]
    have hbeta_u_eq : cs.treeBeta u = (((cs.treeChildren u).card - 1 : ℕ) : ℝ) * alphaVal ℓ +
        ∑ v ∈ cs.treeChildren u, (cs.treeBetaNat v : ℝ) * alphaVal ℓ := by
      rw [← cs.treeBeta_eq_sub_eps_add_children hℓ hG huD hu_ge2]
      have hvw_eq : cs.vertexWeight u - (epsVal G u : ℝ) * alphaVal ℓ =
          (((cs.treeChildren u).card - 1 : ℕ) : ℝ) * alphaVal ℓ := by
        rw [cs.vertexWeight_sub_eps_eq hℓ hG huD, vertexExcessNat_apply, hgu0, mul_zero, add_zero,
          hsg_u_eq, heps_u]
      rw [hvw_eq]; congr 1; refine sum_congr rfl fun v hv ↦ ?_
      rw [ite_eq_right_iff.mpr (by have := (hch_prop v hv).1; omega),
        cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG (cs.mem_treeChildren.mp hv).2.1
          (hch_prop v hv).1]
    by_cases hcard1 : (cs.treeChildren u).card = 1
    · obtain ⟨v, hv_eq⟩ := card_eq_one.mp hcard1
      obtain ⟨_, _, _, hchain_v⟩ := hch_prop v (hv_eq ▸ mem_singleton_self v)
      have hu_deg2 : G.degree u = 2 := by
        rw [cs.degree_eq_of_mem_setD huD, hv_eq, card_singleton, hgu0]
      have heps_root : epsVal G (cs.rootOf u) = 1 :=
        epsVal_eq_one_of_no_pendant (cs.two_le_degree_of_mem_roots hℓ
          (cs.rootOf_mem_roots (by omega) hu1)) fun z hxz hz1 ↦ by
          have := three_le_degree_of_adj_degree_eq_one (by omega)
            (cs.card_ge_three_of_mem_setD hℓ hG huD) hG hz1 hxz.symm
            (Or.inr (cs.adj_rootOf (by omega) hu1).symm) (fun h ↦ by subst z; omega); omega
      have hγu_le1 : cs.gammaInit u ≤ alphaVal ℓ := by
        by_cases hg : 0 < cs.grayDeg (cs.rootOf u)
        · rw [cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg (Or.inl hu) hg]; linarith
        · rw [cs.gammaInit_eq_alpha_of_isPositiveTree hu (by omega) (by omega)]
      have hbeta_u_v : cs.treeBeta u = (cs.treeBetaNat v : ℝ) * alphaVal ℓ := by
        rw [hbeta_u_eq, hv_eq, card_singleton, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
          sum_singleton]
      have hbn_pos : 1 ≤ cs.treeBetaNat v := by
        by_contra h0; have h0' : cs.treeBetaNat v = 0 := by omega
        rw [h0', Nat.cast_zero, zero_mul] at hbeta_u_v; linarith [(cs.isPositiveTree_iff.mp hu).2]
      have hlt_nat : cs.treeBetaNat v < 1 + (cs.connectedNullTrees u).card := by
        exact_mod_cast lt_of_mul_lt_mul_right (by linarith :
          (cs.treeBetaNat v : ℝ) * alphaVal ℓ <
            (1 + ((cs.connectedNullTrees u).card : ℝ)) * alphaVal ℓ) hα.le
      have hm1 : (cs.connectedNullTrees u).card = 1 := by omega
      have hbn1 : cs.treeBetaNat v = 1 := by omega
      rw [hbn1, show ℓ - 2 - 1 = ℓ - 3 by omega] at hchain_v
      obtain ⟨_, w, hwL, _, hch_v, hgw1, hrest_v⟩ := cs.isLeafGrayChain_iff.mp hchain_v
      have hwu : w ≠ u := fun h ↦ by subst w; have := (cs.mem_layerD.mp hwL).2.2.2; omega
      have hrest_u : ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0 := fun x hx hne ↦ by
        obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
        rw [hv_eq, singleton_biUnion] at heq; rw [heq, mem_insert] at hx
        rcases hx with rfl | hx_v <;> [exact hgu0; exact hrest_v x hx_v hne]
      exact hnotG (cs.mem_familyG.mpr ⟨hu, cs.isFigTwoOne_iff.mpr (cs.isLeafGrayChain_iff.mpr
        ⟨huD, w, hwL, hwu, cs.isBlackChain_step_iff.mpr (Or.inr ⟨huD, v, hv_eq, hch_v⟩),
          hgw1, hrest_u⟩), card_pos.mp (by omega)⟩)
    · have hcard_ge2 : 2 ≤ (cs.treeChildren u).card := by omega
      let Z := cs.connectedNullTrees u; let Fig1 := (cs.treeChildren u).filter cs.IsFigOneTree
      let R_ch := Fig1.filter fun v ↦
        ∃ o ∈ Z, ∃ a ∈ cs.subtreeVerts v, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges
      let S_ch := Fig1.filter fun v ↦
        ¬∃ o ∈ Z, ∃ a ∈ cs.subtreeVerts v, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges
      let T_ch := (cs.treeChildren u).filter fun v ↦ ¬cs.IsFigOneTree v
      have hfig1_iff : ∀ v ∈ cs.treeChildren u, cs.IsFigOneTree v ↔ cs.treeBetaNat v = 0 :=
        fun v hvC ↦ ⟨fun h ↦ by
          have hb0 := cs.treeBeta_of_isFigOneTree h
          rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG (cs.mem_treeChildren.mp hvC).2.1
            (hch_prop v hvC).1] at hb0
          exact Nat.cast_eq_zero.mp (mul_eq_zero.mp hb0 |>.resolve_right hα.ne'), fun h0 ↦ by
          have hch := (hch_prop v hvC).2.2.2; rw [h0, Nat.sub_zero] at hch
          exact cs.isFigOneTree_iff.mpr hch⟩
      have hRST_card : R_ch.card + S_ch.card + T_ch.card = (cs.treeChildren u).card := by
        rw [Finset.card_filter_add_card_filter_not]; exact Finset.card_filter_add_card_filter_not _
      have hS_leaf_spec : ∀ v ∈ S_ch, ∃ x ∈ cs.subtreeVerts v, cs.grayDeg x = 1 ∧
          ¬∃ o ∈ Z, ∃ b ∈ cs.subtreeVerts o, s(x, b) ∈ cs.grayEdges := fun v hvS ↦ by
        obtain ⟨x, hx_sub, _, hgx1, _, _⟩ := cs.leaf_spec_of_isLeafGrayChain
          (cs.isFigOneTree_iff.mp (mem_filter.mp (mem_filter.mp hvS).1).2)
        exact ⟨x, hx_sub, hgx1, fun ⟨o, hoZ, b, hb, hab⟩ ↦
          (mem_filter.mp hvS).2 ⟨o, hoZ, x, hx_sub, b, hb, hab⟩⟩
      have hS_card_bound : Z.card + S_ch.card ≤ cs.subtreeGray u :=
        cs.card_connectedNullTrees_add_card_le_subtreeGray_of_leaves huD Subset.rfl
          (fun _ hvS ↦ (mem_filter.mp (mem_filter.mp hvS).1).1) hS_leaf_spec
      have hT_sum_ge : T_ch.card ≤ ∑ v ∈ T_ch, cs.treeBetaNat v :=
        (card_eq_sum_ones T_ch).trans_le (sum_le_sum fun v hv ↦ by
          by_contra h0
          exact (mem_filter.mp hv).2 ((hfig1_iff v (mem_filter.mp hv).1).mpr (by omega)))
      have hsum_all_eq : ∑ v ∈ cs.treeChildren u, (cs.treeBetaNat v : ℝ) =
          ∑ v ∈ T_ch, (cs.treeBetaNat v : ℝ) := by
        exact_mod_cast by
          rw [← sum_filter_add_sum_filter_not (cs.treeChildren u) cs.IsFigOneTree,
            sum_eq_zero (fun v hv ↦ (hfig1_iff v (mem_filter.mp hv).1).mp (mem_filter.mp hv).2),
            zero_add]
      have mul_alpha_lt : ∀ a b : ℕ, (a : ℝ) * alphaVal ℓ < (b : ℝ) * alphaVal ℓ → a < b :=
        fun _ _ h ↦ by exact_mod_cast lt_of_mul_lt_mul_right h hα.le
      by_cases hr0 : R_ch.card = 0
      · have hR_emp : R_ch = ∅ := card_eq_zero.mp hr0
        have hm_le_t : Z.card ≤ T_ch.card := by omega
        have hT_real : (T_ch.card : ℝ) ≤ ∑ v ∈ T_ch, (cs.treeBetaNat v : ℝ) := by
          exact_mod_cast hT_sum_ge
        have hmt_r : (Z.card : ℝ) * alphaVal ℓ ≤ (T_ch.card : ℝ) * alphaVal ℓ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_t) hα.le
        have hst_lt3 : S_ch.card + T_ch.card < 3 := by
          have h1 : (((S_ch.card + T_ch.card - 1 + T_ch.card : ℕ) : ℝ)) * alphaVal ℓ ≤
              cs.treeBeta u := by
            rw [hbeta_u_eq, ← sum_mul, hsum_all_eq, show (cs.treeChildren u).card =
              S_ch.card + T_ch.card by omega]; push_cast; nlinarith
          have h2 : cs.gammaInit u + ∑ o ∈ Z, cs.gammaInit o ≤
              ((2 + T_ch.card : ℕ) : ℝ) * alphaVal ℓ := by
            have := cs.gammaInit_le_two_mul_alpha (by omega : 3 ≤ ℓ) u; push_cast; nlinarith
          have := mul_alpha_lt _ _ (h1.trans_lt (hlt.trans_le h2)); omega
        have hcard2 : (cs.treeChildren u).card = 2 := by omega
        have hbeta_u_simp : cs.treeBeta u =
            (1 + ∑ v ∈ T_ch, (cs.treeBetaNat v : ℝ)) * alphaVal ℓ := by
          rw [hbeta_u_eq, hcard2, show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one, one_mul, ← sum_mul,
            hsum_all_eq]; ring
        have hγu_gt : alphaVal ℓ < cs.gammaInit u := by
          have : (1 + (T_ch.card : ℝ)) * alphaVal ℓ ≤ cs.treeBeta u := by
            rw [hbeta_u_simp]; nlinarith
          linarith
        have hroot_prop : cs.grayDeg (cs.rootOf u) = 0 ∧ epsVal G (cs.rootOf u) = 2 ∧
            G.degree (cs.rootOf u) = 3 := by
          by_cases hg : 0 < cs.grayDeg (cs.rootOf u)
          · have := cs.gammaInit_eq_alpha_div_three_of_pos_grayDeg (Or.inl hu) hg; linarith
          · by_contra hnot; have := cs.gammaInit_eq_alpha_of_isPositiveTree hu (by omega)
              (fun ⟨h1, h2⟩ ↦ hnot ⟨by omega, h1, h2⟩); linarith
        have hγu_eq2 := cs.gammaInit_eq_two_mul_alpha_of_zero_grayDeg hu
          hroot_prop.1 hroot_prop.2.1 hroot_prop.2.2
        have hT_sum_le : ∑ v ∈ T_ch, cs.treeBetaNat v ≤ T_ch.card := by
          have := mul_alpha_lt (1 + ∑ v ∈ T_ch, cs.treeBetaNat v) (2 + T_ch.card) (by
            push_cast; rw [hbeta_u_simp] at hlt; nlinarith); omega
        have hT_each1 : ∀ v ∈ T_ch, cs.treeBetaNat v = 1 := fun v hv ↦ by
          by_contra hne1
          have hne0 : cs.treeBetaNat v ≠ 0 :=
            fun h0 ↦ (mem_filter.mp hv).2 ((hfig1_iff v (mem_filter.mp hv).1).mpr h0)
          have hrest : (T_ch.erase v).card ≤ ∑ x ∈ T_ch.erase v, cs.treeBetaNat x :=
            (card_eq_sum_ones _).trans_le (sum_le_sum fun x hx ↦ by
              have hxm := mem_of_mem_erase hx
              have hx0 : cs.treeBetaNat x ≠ 0 :=
                fun h0 ↦ (mem_filter.mp hxm).2 ((hfig1_iff x (mem_filter.mp hxm).1).mpr h0)
              omega)
          rw [← sum_erase_add _ _ hv, ← card_erase_add_one hv] at hT_sum_le; omega
        have hm_eq_t : Z.card = T_ch.card := by
          have h1 : ((1 + T_ch.card : ℕ) : ℝ) * alphaVal ℓ = cs.treeBeta u := by
            rw [hbeta_u_simp, sum_congr rfl (fun v hv ↦ by rw [hT_each1 v hv]), sum_const,
              nsmul_eq_mul]; push_cast; ring
          have := mul_alpha_lt (1 + T_ch.card) (2 + Z.card) (by push_cast; nlinarith); omega
        have hT_joined : ∀ v₀ ∈ T_ch, ∃ x ∈ cs.subtreeVerts v₀, cs.treeChildren x = ∅ ∧
            x ∈ cs.layerD (ℓ - 3) ∧
            ∃ o ∈ Z, ∃ b ∈ cs.subtreeVerts o, s(x, b) ∈ cs.grayEdges := fun v₀ hv₀ ↦ by
          have hch := (hch_prop v₀ (mem_filter.mp hv₀).1).2.2.2
          rw [hT_each1 v₀ hv₀, show ℓ - 2 - 1 = ℓ - 3 by omega] at hch
          obtain ⟨x, hx_sub, hxL, hgx1, hx_ch, _⟩ := cs.leaf_spec_of_isLeafGrayChain hch
          refine ⟨x, hx_sub, hx_ch, hxL, ?_⟩; by_contra hnot_join
          have hv₀_not : v₀ ∉ S_ch :=
            fun hvS ↦ (mem_filter.mp hv₀).2 (mem_filter.mp (mem_filter.mp hvS).1).2
          have hA'_bound := cs.card_connectedNullTrees_add_card_le_subtreeGray_of_leaves huD
            Subset.rfl (insert_subset_iff.mpr ⟨(mem_filter.mp hv₀).1, fun _ hvS ↦
              (mem_filter.mp (mem_filter.mp hvS).1).1⟩) fun v hv ↦ by
                rcases mem_insert.mp hv with rfl | hvS
                · exact ⟨x, hx_sub, hgx1, hnot_join⟩
                · exact hS_leaf_spec v hvS
          change Z.card + (insert v₀ S_ch).card ≤ cs.subtreeGray u at hA'_bound
          rw [card_insert_of_notMem hv₀_not, hsg_u_eq, hcard2] at hA'_bound; omega
        obtain ⟨c₁, c₂, h12, hch_u⟩ := card_eq_two.mp hcard2
        have hc_or : ∀ c ∈ cs.treeChildren u,
            cs.IsLeafGrayChain c (ℓ - 2) ∨ cs.IsLeafGrayChain c (ℓ - 3) := fun c hc ↦ by
          by_cases hfig : cs.IsFigOneTree c
          · exact Or.inl (cs.isFigOneTree_iff.mp hfig)
          · have hch := (hch_prop c hc).2.2.2
            rw [hT_each1 c (mem_filter.mpr ⟨hc, hfig⟩), show ℓ - 2 - 1 = ℓ - 3 by omega] at hch
            exact Or.inr hch
        have hfig4 : cs.IsFigFourShape u := cs.isFigFourShape_iff.mpr
          ⟨hu1, hgu0, c₁, c₂, h12, hch_u, hc_or c₁ (hch_u ▸ mem_insert_self _ _),
            hc_or c₂ (hch_u ▸ mem_insert_of_mem (mem_singleton_self _))⟩
        have hleaf_iff : ∀ w ∈ cs.subtreeVerts u, cs.treeChildren w = ∅ →
            ((∃ o ∈ Z, ∃ b ∈ cs.subtreeVerts o, s(w, b) ∈ cs.grayEdges) ↔
              w ∈ cs.layerD (ℓ - 3)) := fun w hw_sub hw_ch ↦ by
          obtain ⟨heq_u, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion huD
          rw [heq_u, mem_insert, mem_biUnion] at hw_sub
          rcases hw_sub with rfl | ⟨v, hvC, hw_v⟩
          · rw [hw_ch, card_empty] at hcard2; omega
          · obtain ⟨_, w₀, hw₀L, _, hch_bw₀, _, _⟩ :=
              cs.isLeafGrayChain_iff.mp (hch_prop v hvC).2.2.2
            have hw_eq : w = w₀ := by
              by_contra hne; have := (cs.isBlackChain_iff.mp hch_bw₀).2.2 w hw_v hne
              rw [hw_ch, card_empty] at this; omega
            subst w₀; by_cases hvT : v ∈ T_ch
            · obtain ⟨x, hx_sub, hx_ch, hxL, hex⟩ := hT_joined v hvT
              have hxw : x = w := by
                by_contra hne; have := (cs.isBlackChain_iff.mp hch_bw₀).2.2 x hx_sub hne
                rw [hx_ch, card_empty] at this; omega
              exact ⟨fun _ ↦ hxw ▸ hxL, fun _ ↦ hxw ▸ hex⟩
            · have hv_fig1 : cs.IsFigOneTree v := by
                by_contra hnot; exact hvT (mem_filter.mpr ⟨hvC, hnot⟩)
              have hvS : v ∈ S_ch := mem_filter.mpr ⟨mem_filter.mpr ⟨hvC, hv_fig1⟩, fun hR_mem ↦
                by have hvR : v ∈ R_ch := mem_filter.mpr ⟨mem_filter.mpr ⟨hvC, hv_fig1⟩, hR_mem⟩
                   rw [hR_emp] at hvR; simp at hvR⟩
              have hwL2 : w ∈ cs.layerD (ℓ - 2) := by
                rwa [(hfig1_iff v hvC).mp hv_fig1, Nat.sub_zero] at hw₀L
              exact ⟨fun ⟨o, hoZ, b, hb, hab⟩ ↦
                  absurd ⟨o, hoZ, w, hw_v, b, hb, hab⟩ (mem_filter.mp hvS).2,
                fun h ↦ absurd h (Finset.disjoint_left.mp (cs.pairwiseDisjoint_layerD
                  (Set.mem_univ (ℓ - 2)) (Set.mem_univ (ℓ - 3)) (by omega)) hwL2)⟩
        exact hnotF (cs.mem_familyF.mpr
          ⟨hu, hfig4, hroot_prop.2.2, hroot_prop.1, hroot_prop.2.1, hleaf_iff⟩)
      · have hR_spec : ∀ v ∈ R_ch, ∃ o ∈ Z,
            (∃ a ∈ cs.subtreeVerts v, ∃ b ∈ cs.subtreeVerts o, s(a, b) ∈ cs.grayEdges) ∧
            s(cs.rootOf u, cs.rootOf o) ∈ cs.grayEdges := fun v hvR ↦ by
          have hvC := (mem_filter.mp (mem_filter.mp hvR).1).1
          obtain ⟨o, hoZ, a, ha, b, hb, hab⟩ := (mem_filter.mp hvR).2
          have ho_null := (cs.mem_connectedNullTrees.mp hoZ).1
          have hou := cs.ne_of_mem_connectedNullTrees hℓ hG hu1 hoZ
          obtain ⟨v', hv'_er⟩ := card_pos.mp (by rw [card_erase_of_mem hvC]; omega :
            0 < ((cs.treeChildren u).erase v).card)
          have hv'C := mem_of_mem_erase hv'_er
          exact ⟨o, hoZ, ⟨a, ha, b, hb, hab⟩, cs.leafGrayChain_branch_root_adj hℓ hG hu1 ho_null hou
            ((cs.subtreeVerts_eq_insert_biUnion huD).2.2 hvC hv'C (ne_of_mem_erase hv'_er).symm)
            (cs.exists_subtreeVerts_mem_of_mem_child huD hvC)
            (cs.exists_subtreeVerts_mem_of_mem_child huD hv'C)
            (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hvC).2.2).symm
            (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hv'C).2.2).symm
            rfl (by have := (hch_prop v' hv'C).2.2.1
                    have := cs.distToRoots_of_mem_treeChildren hv'C; omega)
            (cs.isFigOneTree_iff.mp (mem_filter.mp (mem_filter.mp hvR).1).2)
            (hch_prop v' hv'C).2.2.2 (by omega)
            (by rw [cs.distToRoots_of_mem_treeChildren hvC, hdu1]) ha hb hab
            (fun R hR _ _ ↦ ⟨R, hR, by omega,
              cs.walk_snd_eq_parent_of_children_chains hℓ huD (by omega)
                (cs.blackParent_eq_some_rootOf (by omega) hu1).1 hgu0
                (cs.notMem_child_subtreeVerts_of_ne hℓ hu1 (cs.self_mem_subtreeVerts huD)
                  (cs.isNullTree_iff.mp ho_null).1 hou)
                hR (fun h ↦ by have := h.length_eq_zero; omega) (by omega) fun c hc _ ↦
                  ⟨ℓ - 2 - cs.treeBetaNat c, by have := (hch_prop c hc).2.2.1; omega,
                    (hch_prop c hc).2.2.2⟩⟩)⟩
        have hsumZ_ub := cs.sum_gammaInit_le_of_branch_gray hℓ hG hu huD Subset.rfl
          (fun _ hvR ↦ (mem_filter.mp (mem_filter.mp hvR).1).1)
          (card_pos.mp (Nat.pos_of_ne_zero hr0)) hR_spec
        have hmR_le_t : (Z.card : ℝ) - (R_ch.card : ℝ) ≤ T_ch.card := by
          have hZ_le : Z.card ≤ R_ch.card + T_ch.card := by
            rw [hsg_u_eq, ← hRST_card] at hS_card_bound; omega
          have hcast : (Z.card : ℝ) ≤ (R_ch.card : ℝ) + (T_ch.card : ℝ) := by exact_mod_cast hZ_le
          linarith
        have hbeta_lb : (((cs.treeChildren u).card - 1 : ℕ) : ℝ) * alphaVal ℓ +
            (T_ch.card : ℝ) * alphaVal ℓ ≤ cs.treeBeta u := by
          rw [hbeta_u_eq, ← sum_mul, hsum_all_eq]
          have : (T_ch.card : ℝ) ≤ ∑ v ∈ T_ch, (cs.treeBetaNat v : ℝ) := by
            exact_mod_cast hT_sum_ge
          nlinarith
        have hlt_simp := lt_of_mul_lt_mul_right (by
          have h2 : ((1 + (R_ch.card : ℝ)) / 3 + ((Z.card : ℝ) - (R_ch.card : ℝ))) * alphaVal ℓ ≤
              ((1 + (R_ch.card : ℝ)) / 3 + (T_ch.card : ℝ)) * alphaVal ℓ :=
            mul_le_mul_of_nonneg_right (by linarith) hα.le
          linarith : ((((cs.treeChildren u).card - 1 : ℕ) : ℝ) + (T_ch.card : ℝ)) * alphaVal ℓ <
            ((1 + (R_ch.card : ℝ)) / 3 + (T_ch.card : ℝ)) * alphaVal ℓ) hα.le
        have hcard_cast : (((cs.treeChildren u).card - 1 : ℕ) : ℝ) =
            (R_ch.card : ℝ) + (S_ch.card : ℝ) + (T_ch.card : ℝ) - 1 := by
          rw [← hRST_card, Nat.cast_sub (by omega)]; push_cast; rfl
        have : 2 * R_ch.card + 3 * S_ch.card + 3 * T_ch.card < 4 := by
          exact_mod_cast (by linarith :
            2 * (R_ch.card : ℝ) + 3 * (S_ch.card : ℝ) + 3 * (T_ch.card : ℝ) < 4)
        omega

/-- Residual null-tree charge bound `∑_{T_o ∈ 𝒵_u} γ(T_o) ≤ β(T_u)` for `T_u ∈ ℱ`. -/
theorem sum_gammaInit_connectedNullTrees_le_treeBeta_of_mem_familyF (cs : CoreSetup ℓ G)
    (hℓ : 14 ≤ ℓ) (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.familyF) :
    ∑ o ∈ cs.connectedNullTrees u, cs.gammaInit o ≤ cs.treeBeta u := by
  classical
  obtain ⟨hu_pos, hfig4, _, _, _, hleaf_iff⟩ := cs.mem_familyF.mp hu
  obtain ⟨hu1, hgu0, c₁, c₂, h12, hch_u, hc₁, hc₂⟩ := cs.isFigFourShape_iff.mp hfig4
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hu_ge2 := cs.two_le_degree_of_isPositiveTree hℓ hu_pos
  have hα := alphaVal_pos (by omega : 3 ≤ ℓ)
  have hch_mem : ∀ c ∈ cs.treeChildren u,
      cs.IsLeafGrayChain c (ℓ - 2) ∨ cs.IsLeafGrayChain c (ℓ - 3) := fun c hc ↦ by
    rw [hch_u, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> assumption
  have hc_deg2 : ∀ c ∈ cs.treeChildren u, G.degree c = 2 := fun c hc ↦ by
    rcases hch_mem c hc with h | h <;>
      exact cs.degree_eq_two_of_isLeafGrayChain h c
        (cs.self_mem_subtreeVerts (cs.mem_treeChildren.mp hc).2.1)
  have heps_u : epsVal G u = 1 := epsVal_eq_one_of_no_pendant hu_ge2 fun z huz ↦ by
    rcases (cs.adj_iff_of_grayDeg_eq_zero huD
      (cs.blackParent_eq_some_rootOf (by omega) hu1).1 hgu0 z).mp huz with rfl | hzC
    · omega
    · rw [hc_deg2 z hzC]; omega
  have hsg_u : cs.subtreeGray u = 2 := by
    have hsg_c : ∀ c ∈ cs.treeChildren u, cs.subtreeGray c = 1 := fun c hc ↦ by
      rcases hch_mem c hc with h | h <;> exact cs.subtreeGray_of_isLeafGrayChain h
    rw [cs.subtreeGray_eq huD, hgu0, zero_add, sum_congr rfl hsg_c, sum_const, smul_eq_mul,
      mul_one, hch_u, card_pair h12]
  let S_ch := (cs.treeChildren u).filter fun c ↦ cs.IsLeafGrayChain c (ℓ - 2)
  let T_ch := (cs.treeChildren u).filter fun c ↦ ¬cs.IsLeafGrayChain c (ℓ - 2)
  have hST_card : S_ch.card + T_ch.card = 2 := by
    rw [Finset.card_filter_add_card_filter_not, hch_u, card_pair h12]
  have hmS_le : (cs.connectedNullTrees u).card + S_ch.card ≤ 2 := by
    rw [← hsg_u]
    refine cs.card_connectedNullTrees_add_card_le_subtreeGray_of_leaves huD Subset.rfl
      (filter_subset _ _) fun c hcS ↦ ?_
    obtain ⟨x, hx_sub, hxL, hgx1, hx_ch, _⟩ := cs.leaf_spec_of_isLeafGrayChain (mem_filter.mp hcS).2
    exact ⟨x, hx_sub, hgx1, fun hex ↦ Finset.disjoint_left.mp
      (cs.pairwiseDisjoint_layerD (Set.mem_univ (ℓ - 2)) (Set.mem_univ (ℓ - 3)) (by omega))
      hxL ((hleaf_iff _ (cs.exists_subtreeVerts_mem_of_mem_child huD (mem_filter.mp hcS).1
        hx_sub) hx_ch).mp hex)⟩
  have hbeta_eq : cs.treeBeta u = ((1 + T_ch.card : ℕ) : ℝ) * alphaVal ℓ := by
    rw [← cs.treeBeta_eq_sub_eps_add_children hℓ hG huD hu_ge2]
    have hvw_eq : cs.vertexWeight u - (epsVal G u : ℝ) * alphaVal ℓ = alphaVal ℓ := by
      rw [cs.vertexWeight_sub_eps_eq hℓ hG huD, vertexExcessNat_apply, hgu0, mul_zero, add_zero,
        hsg_u, heps_u]; simp
    have hch_sum : ∑ v ∈ cs.treeChildren u, (if G.degree v = 1 then 0 else cs.treeBeta v) =
        (T_ch.card : ℝ) * alphaVal ℓ := by
      rw [← sum_filter_add_sum_filter_not (cs.treeChildren u)
        (fun c ↦ cs.IsLeafGrayChain c (ℓ - 2))]
      have hS_sum : ∑ v ∈ S_ch, (if G.degree v = 1 then 0 else cs.treeBeta v) = 0 :=
        sum_eq_zero fun v hv ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hc_deg2 v (mem_filter.mp hv).1]; omega)]
          simpa [Nat.sub_self] using cs.treeBeta_of_isLeafGrayChain (mem_filter.mp hv).2
      have hT_sum : ∑ v ∈ T_ch, (if G.degree v = 1 then 0 else cs.treeBeta v) =
          (T_ch.card : ℝ) * alphaVal ℓ := by
        calc ∑ v ∈ T_ch, (if G.degree v = 1 then 0 else cs.treeBeta v)
            = ∑ _v ∈ T_ch, alphaVal ℓ := sum_congr rfl fun v hv ↦ by
                have hvC := (mem_filter.mp hv).1
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hc_deg2 v hvC]; omega)]
                have := cs.treeBeta_of_isLeafGrayChain
                  ((hch_mem v hvC).resolve_left (mem_filter.mp hv).2)
                rwa [show ℓ - 2 - (ℓ - 3) = 1 by omega, Nat.cast_one, one_mul] at this
          _ = (T_ch.card : ℝ) * alphaVal ℓ := by rw [sum_const, nsmul_eq_mul]
      rw [hS_sum, zero_add, hT_sum]
    rw [hvw_eq, hch_sum]; push_cast; ring
  rw [hbeta_eq]; exact (cs.sum_gammaInit_connectedNullTrees_le hℓ u).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
      (cs.connectedNullTrees u).card ≤ 1 + T_ch.card)) hα.le)

/-- Every tree in `ℱ` has nonnegative overweight `0 ≤ β(T_u)`. -/
theorem treeBeta_nonneg_of_mem_familyF (cs : CoreSetup ℓ G) (_hℓ : 14 ≤ ℓ)
    (_hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.familyF) :
    0 ≤ cs.treeBeta u :=
  (cs.isPositiveTree_iff.mp (cs.mem_familyF.mp hu).1).2.le

end CoreSetup

end Papers.arxiv_2506_09767
