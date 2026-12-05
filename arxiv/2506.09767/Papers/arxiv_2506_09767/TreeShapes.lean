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

public import Papers.arxiv_2506_09767.TreeWeights

import Mathlib.Tactic.Linarith
import Papers.arxiv_2506_09767.CycleNeighbors

/-!
# Low-Overweight Tree-Shape Classifications

Formalizes under standard Lean axioms the explicit shape predicates and complete structural
classifications for rooted black subtrees `T_u` with low overweight `β(T_u) ∈ {0, α, 2α}` in
`C_{2ℓ}`-saturated graphs (`14 ≤ ℓ`): downward degree-two leaf-gray chains `IsLeafGrayChain`,
Figures 1–4 shape predicates (`IsFigOneTree`, `IsFigTwoOne`..`IsFigTwoThree`,
`IsFigThreeOne`..`IsFigThreeFive`, `IsFigFourShape`), and the classification theorems for
`β(T_u) = 0`, `β(T_u) = α`, and `β(T_u) = 2α`.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.IsLeafGrayChain`,
  `Papers.arxiv_2506_09767.CoreSetup.exists_walk_of_isLeafGrayChain`: downward degree-two
  black chains terminating at a leaf gray half-edge.
* `Papers.arxiv_2506_09767.CoreSetup.IsFigOneTree`,
  `Papers.arxiv_2506_09767.CoreSetup.IsFigTwoOne`..`IsFigTwoThree`,
  `Papers.arxiv_2506_09767.CoreSetup.IsFigThreeOne`..`IsFigThreeFive`,
  `Papers.arxiv_2506_09767.CoreSetup.IsFigFourShape`: explicit tree-shape predicates.
* `Papers.arxiv_2506_09767.CoreSetup.isFigOneTree_of_treeBeta_eq_zero`,
  `Papers.arxiv_2506_09767.CoreSetup.isFigTwo_of_treeBeta_eq_alpha`,
  `Papers.arxiv_2506_09767.CoreSetup.isFigThree_of_treeBeta_eq_two_mul_alpha`: complete shape
  classifications for `β(T_u) = 0`, `β(T_u) = α`, and `β(T_u) = 2α`.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2, Lemma 4.8 & Figure 1 (`\label{beta0}`, lines 694–742):
  `IsFigOneTree`, `isFigOneTree_of_treeBeta_eq_zero`.
* Section 4.2, Lemma 4.9 & Figure 2 (`\label{beta1}`, lines 752–909):
  `IsFigTwoOne`..`IsFigTwoThree`, `isFigTwo_of_treeBeta_eq_alpha`.
* Section 4.2, Lemma 4.10 & Figure 3 (`\label{beta2}`, lines 919–1204):
  `IsFigThreeOne`..`IsFigThreeFive`, `isFigThree_of_treeBeta_eq_two_mul_alpha`.
* Section 4.2, Figure 4 (`\label{FFamily}`, lines 1209–1261): `IsFigFourShape`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Explicit Tree-Shape Predicates and Classifications for `β(T_u) ∈ {0, α, 2α}` -/

/-- `cs.IsLeafGrayChain u targetLvl` holds when `T_u` (`u ∈ D`) is a nontrivial downward black
chain ending at a leaf `w ∈ D_{targetLvl}` (`w ≠ u`) carrying the unique gray half-edge of `T_u`. -/
def IsLeafGrayChain (cs : CoreSetup ℓ G) (u : V) (targetLvl : ℕ) : Prop :=
  u ∈ cs.setD ∧ ∃ w ∈ cs.layerD targetLvl, w ≠ u ∧ cs.IsBlackChain u w ∧
    cs.grayDeg w = 1 ∧ ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0

theorem isLeafGrayChain_def (cs : CoreSetup ℓ G) (u : V) (targetLvl : ℕ) :
    cs.IsLeafGrayChain u targetLvl =
      (u ∈ cs.setD ∧ ∃ w ∈ cs.layerD targetLvl, w ≠ u ∧ cs.IsBlackChain u w ∧
        cs.grayDeg w = 1 ∧ ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0) := by rfl

@[grind =]
theorem isLeafGrayChain_iff (cs : CoreSetup ℓ G) {u : V} {targetLvl : ℕ} :
    cs.IsLeafGrayChain u targetLvl ↔
      u ∈ cs.setD ∧ ∃ w ∈ cs.layerD targetLvl, w ≠ u ∧ cs.IsBlackChain u w ∧
        cs.grayDeg w = 1 ∧ ∀ x ∈ cs.subtreeVerts u, x ≠ w → cs.grayDeg x = 0 := by rfl

/-- Every vertex in `V(T_u)` for `cs.IsLeafGrayChain u targetLvl` has degree `2` in `G`. -/
theorem degree_eq_two_of_isLeafGrayChain (cs : CoreSetup ℓ G) {u : V} {targetLvl : ℕ}
    (h : cs.IsLeafGrayChain u targetLvl) : ∀ x ∈ cs.subtreeVerts u, G.degree x = 2 := by
  obtain ⟨_, w, _, _, hch, hgw, hrest⟩ := cs.isLeafGrayChain_iff.mp h
  exact cs.degree_eq_two_of_isBlackChain_grayDeg hch hgw hrest

/-- If `cs.IsLeafGrayChain u targetLvl`, then `g(u) = 0`. -/
theorem grayDeg_eq_zero_of_isLeafGrayChain (cs : CoreSetup ℓ G) {u : V} {targetLvl : ℕ}
    (h : cs.IsLeafGrayChain u targetLvl) : cs.grayDeg u = 0 := by
  obtain ⟨huD, w, _, hwu, _, _, hrest⟩ := cs.isLeafGrayChain_iff.mp h
  exact hrest u (cs.self_mem_subtreeVerts huD) hwu.symm

/-- If `cs.IsLeafGrayChain u targetLvl`, then `g(T_u) = 1`. -/
theorem subtreeGray_of_isLeafGrayChain (cs : CoreSetup ℓ G) {u : V} {targetLvl : ℕ}
    (h : cs.IsLeafGrayChain u targetLvl) : cs.subtreeGray u = 1 := by
  obtain ⟨_, w, _, _, hch, hgw, hrest⟩ := cs.isLeafGrayChain_iff.mp h
  exact cs.subtreeGray_of_isBlackChain_grayDeg hch hgw hrest

/-- If `cs.IsLeafGrayChain u targetLvl`, then `β(T_u) = (ℓ - 2 - targetLvl) α`. -/
theorem treeBeta_of_isLeafGrayChain (cs : CoreSetup ℓ G) {u : V} {targetLvl : ℕ}
    (h : cs.IsLeafGrayChain u targetLvl) :
    cs.treeBeta u = ((ℓ - 2 - targetLvl : ℕ) : ℝ) * alphaVal ℓ := by
  obtain ⟨_, w, hwL, _, hch, hgw, hrest⟩ := cs.isLeafGrayChain_iff.mp h
  rw [cs.treeBeta_of_isBlackChain_grayDeg hch hgw hrest, (cs.mem_layerD.mp hwL).2.2.2]

/-- Extracts from `cs.IsLeafGrayChain u targetLvl` the leaf `w ∈ D_{targetLvl}` and simple path
`p : G.Walk u w` of length `targetLvl - distToRoots u` on degree-two vertices of `G` spanning
`V(T_u)`. -/
theorem exists_walk_of_isLeafGrayChain (cs : CoreSetup ℓ G) {u : V} {targetLvl : ℕ}
    (h : cs.IsLeafGrayChain u targetLvl) :
    ∃ w ∈ cs.layerD targetLvl, w ≠ u ∧ cs.grayDeg w = 1 ∧
      ∃ p : G.Walk u w, p.IsPath ∧ p.length = targetLvl - cs.distToRoots u ∧
        p.support.toFinset = cs.subtreeVerts u ∧ ∀ z ∈ p.support, G.degree z = 2 := by
  have hdeg2 := cs.degree_eq_two_of_isLeafGrayChain h
  obtain ⟨_, w, hwL, hwu, hch, hgw, _⟩ := cs.isLeafGrayChain_iff.mp h
  obtain ⟨p, hp_path, hp_len, hp_sup⟩ := cs.exists_walk_of_isBlackChain hch
  rw [(cs.mem_layerD.mp hwL).2.2.2] at hp_len
  refine ⟨w, hwL, hwu, hgw, p, hp_path, hp_len, hp_sup, fun z hz ↦ hdeg2 z ?_⟩
  rw [← hp_sup]; exact List.mem_toFinset.mpr hz

/-- Null-tree shape: a nontrivial downward degree-two chain from `u` to a leaf `w ∈ D_{ℓ - 2}`
with a single gray half-edge at `w`. -/
def IsFigOneTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.IsLeafGrayChain u (ℓ - 2)

theorem isFigOneTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigOneTree u = cs.IsLeafGrayChain u (ℓ - 2) := by rfl

@[grind =]
theorem isFigOneTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigOneTree u ↔ cs.IsLeafGrayChain u (ℓ - 2) := by rfl

theorem degree_of_isFigOneTree (cs : CoreSetup ℓ G) {u : V} (h : cs.IsFigOneTree u) :
    G.degree u = 2 :=
  cs.degree_eq_two_of_isLeafGrayChain h u (cs.self_mem_subtreeVerts h.1)

theorem subtreeGray_of_isFigOneTree (cs : CoreSetup ℓ G) {u : V} (h : cs.IsFigOneTree u) :
    cs.subtreeGray u = 1 :=
  cs.subtreeGray_of_isLeafGrayChain h

theorem treeBeta_of_isFigOneTree (cs : CoreSetup ℓ G) {u : V} (h : cs.IsFigOneTree u) :
    cs.treeBeta u = 0 := by
  have hb := cs.treeBeta_of_isLeafGrayChain h
  rw [Nat.sub_self, Nat.cast_zero, zero_mul] at hb; exact hb

private lemma treeBetaNat_eq_of_treeBeta_eq_nat_mul_alpha (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.setD) {m : ℕ}
    (hbeta : cs.treeBeta u = (m : ℝ) * alphaVal ℓ) :
    2 ≤ G.degree u ∧ cs.treeBetaNat u = m := by
  have halpha_pos := alphaVal_pos (by omega : 3 ≤ ℓ)
  have hu_ge2 : 2 ≤ G.degree u := by
    by_contra hlt2
    have hd1 : G.degree u = 1 := by have := cs.one_le_degree_of_mem_setD hu; omega
    have hb1 := cs.treeBeta_of_degree_eq_one hu hd1
    have hnn : 0 ≤ (m : ℝ) * alphaVal ℓ := mul_nonneg (Nat.cast_nonneg _) halpha_pos.le
    linarith
  have heq := cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hu hu_ge2
  rw [hbeta] at heq
  have hcast : (m : ℝ) = (cs.treeBetaNat u : ℝ) := mul_right_cancel₀ halpha_pos.ne' heq
  exact ⟨hu_ge2, by exact_mod_cast hcast.symm⟩

private lemma isLeafGrayChain_of_subtreeGray_eq_one_of_treeBeta (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.setD)
    (hsg1 : cs.subtreeGray u = 1) (hgu0 : cs.grayDeg u = 0) {k : ℕ}
    (hbeta : cs.treeBeta u = (k : ℝ) * alphaVal ℓ) : cs.IsLeafGrayChain u (ℓ - 2 - k) := by
  rcases cs.isPathTree_of_subtreeGray_eq_one hℓ hG hu hsg1 with
      ⟨hgu1, _⟩ | ⟨_, w, hw_sub, hwu, hch, hgw1, hrest, _, hb_eq⟩
  · omega
  · rw [hbeta] at hb_eq
    have hsub_cast : (k : ℝ) = ((ℓ - 2 - cs.distToRoots w : ℕ) : ℝ) :=
      mul_right_cancel₀ (alphaVal_pos (by omega : 3 ≤ ℓ)).ne' hb_eq
    have hsub_nat : ℓ - 2 - cs.distToRoots w = k := by exact_mod_cast hsub_cast.symm
    have hwD := (cs.mem_subtreeVerts.mp hw_sub).2.1
    obtain ⟨⟨_, hw_le⟩, hwL⟩ := cs.mem_layerD_distToRoots_of_mem_setD hwD
    have hdw_eq : cs.distToRoots w = ℓ - 2 - k := by omega
    exact cs.isLeafGrayChain_iff.mpr ⟨hu, w, hdw_eq ▸ hwL, hwu, hch, hgw1, hrest⟩

private lemma grayDeg_eq_zero_of_vertexExcessNat_le (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {u : V} (hdu : cs.distToRoots u ≤ ℓ - 7) (hex : cs.vertexExcessNat u ≤ 2) :
    cs.grayDeg u = 0 := by
  by_contra hne0
  have heps_le2 := epsVal_le_two (G := G) u
  have hmult : 5 ≤ (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u := by
    calc 5 ≤ (ℓ - 2 - cs.distToRoots u) * 1 := by omega
      _ ≤ (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u := Nat.mul_le_mul_left _ (by omega)
  have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u - epsVal G u ≤ 2 :=
    vertexExcessNat_def cs u ▸ hex
  omega

/-- Every subtree `T_u` (`u ∈ D`, `distToRoots u ≤ ℓ - 4`) with `β(T_u) = 0` is a degree-two
black chain ending at a leaf in `D_{ℓ - 2}` carrying a single gray half-edge. -/
theorem isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.setD)
    (hdu : cs.distToRoots u ≤ ℓ - 4) (hbeta : cs.treeBeta u = 0) : cs.IsFigOneTree u := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hu
  obtain ⟨hu_ge2, hbnat0⟩ := cs.treeBetaNat_eq_of_treeBeta_eq_nat_mul_alpha hℓ hG hu (m := 0)
    (by rw [hbeta, Nat.cast_zero, zero_mul])
  have hall_ex0 : ∀ x ∈ cs.subtreeVerts u, cs.vertexExcessNat x = 0 :=
    sum_eq_zero_iff.mp (treeBetaNat_def cs u ▸ hbnat0)
  have hall_wt : ∀ x ∈ cs.subtreeVerts u,
      cs.subtreeGray x + (ℓ - 2 - cs.distToRoots x) * cs.grayDeg x = epsVal G x := fun x hx ↦ by
    have hxD := (cs.mem_subtreeVerts.mp hx).2.1
    have hle := cs.epsVal_le_wtNat hℓ hG hxD
    have hex : cs.subtreeGray x + (ℓ - 2 - cs.distToRoots x) * cs.grayDeg x - epsVal G x = 0 :=
      vertexExcessNat_def cs x ▸ hall_ex0 x hx
    omega
  have hall_db : ∀ x ∈ cs.subtreeVerts u, (G.degree x - epsVal G x) * epsVal G x ≤ epsVal G x :=
    fun x hx ↦ by
      have hxD := (cs.mem_subtreeVerts.mp hx).2.1
      have hnat := (cs.wtNat_ge_degree_sub_eps hℓ hG hxD).2; rwa [hall_wt x hx] at hnat
  have hno_eps2 : ∀ v ∈ cs.subtreeVerts u, epsVal G v ≠ 2 := by
    intro v hv heps_v
    have hvD := (cs.mem_subtreeVerts.mp hv).2.1
    obtain ⟨hv_ge3, _, v', hv'C, hv'1, _⟩ :=
      cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hvD heps_v
    have hdb := hall_db v hv; rw [heps_v] at hdb
    have hv_deg3 : G.degree v = 3 := by omega
    have hv'v : G.Adj v' v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hv'C).2.2
    have hdv' := cs.distToRoots_of_mem_treeChildren hv'C
    by_cases hvu : v = u
    · subst v
      have hu_sub : cs.treeChildren u = {v'} := by
        ext z; rw [mem_singleton]; refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hv'C⟩
        by_contra hzv'
        have hzD := (cs.mem_treeChildren.mp hz).2.1
        have hzu_sub : z ∈ cs.subtreeVerts u := by
          obtain ⟨heq, _, _⟩ := cs.subtreeVerts_eq_insert_biUnion hu
          rw [heq]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨z, hz, cs.self_mem_subtreeVerts hzD⟩)
        have hzu : G.Adj z u := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz).2.2
        have hz_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hv'1 hv'v
          (Or.inr hzu.symm) hzv'
        have hz_db := hall_db z hzu_sub; have := epsVal_le_two (G := G) z
        have hz_nz := epsVal_ne_zero_of_two_le_degree (by omega : 2 ≤ G.degree z)
        have heps_z : epsVal G z = 2 := by
          by_contra hne2
          have hz1 : epsVal G z = 1 := by omega
          rw [hz1] at hz_db; omega
        obtain ⟨_, _, z', hz'C, hz'1, _⟩ :=
          cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hzD heps_z
        have hz'z : G.Adj z' z := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hz'C).2.2
        have hdz := cs.distToRoots_of_mem_treeChildren hz
        have hdz' := cs.distToRoots_of_mem_treeChildren hz'C
        have hv'z'_ne : v' ≠ z' := fun h ↦ by subst z'; omega
        have hu_ge4 := (degree_ge_of_degree_eq_one_pair (by omega) hV hG hv'z'_ne hv'1 hz'1
          (neighborFinset_eq_singleton_of_degree_eq_one hv'1 hv'v)
          (neighborFinset_eq_singleton_of_degree_eq_one hz'1 hz'z)).2 hzu.symm
        omega
      have hgu1 : cs.grayDeg u = 1 := by
        have := cs.degree_eq_of_mem_setD hu; rw [hu_sub, card_singleton] at this; omega
      have hsg_v' := (cs.subtreeGray_eq_zero_iff hℓ hG (cs.mem_treeChildren.mp hv'C).2.1).mpr hv'1
      have hsg_u : cs.subtreeGray u = 1 := by
        rw [cs.subtreeGray_eq hu, hu_sub, sum_singleton, hgu1, hsg_v']
      have hwt_u := hall_wt u (cs.self_mem_subtreeVerts hu)
      rw [hsg_u, hgu1, heps_v] at hwt_u; omega
    · obtain ⟨p, hp_sub, hvpC⟩ := cs.exists_parent_mem_subtreeVerts_of_ne hv hvu
      have hpD := (cs.mem_subtreeVerts.mp hp_sub).2.1
      have hvp : G.Adj v p := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hvpC).2.2
      have hdv := cs.distToRoots_of_mem_treeChildren hvpC
      have hpv'_ne : p ≠ v' := fun h ↦ by subst p; omega
      have hp_ge3 :=
        three_le_degree_of_adj_degree_eq_one (by omega) hV hG hv'1 hv'v (Or.inr hvp) hpv'_ne
      have hp_db := hall_db p hp_sub; have := epsVal_le_two (G := G) p
      have hp_nz := epsVal_ne_zero_of_two_le_degree (by omega : 2 ≤ G.degree p)
      have heps_p : epsVal G p = 2 := by
        by_contra hne2
        have hp1 : epsVal G p = 1 := by omega
        rw [hp1] at hp_db; omega
      obtain ⟨_, _, p', hp'C, hp'1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hpD heps_p
      have hp'p : G.Adj p' p := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hp'C).2.2
      have hdp' := cs.distToRoots_of_mem_treeChildren hp'C
      have hv'p'_ne : v' ≠ p' := fun h ↦ by subst p'; omega
      have hv_ge4 := (degree_ge_of_degree_eq_one_pair (by omega) hV hG hv'p'_ne hv'1 hp'1
        (neighborFinset_eq_singleton_of_degree_eq_one hv'1 hv'v)
        (neighborFinset_eq_singleton_of_degree_eq_one hp'1 hp'p)).2 hvp
      omega
  have hu_eps1 : epsVal G u = 1 := by
    have hne2 := hno_eps2 u (cs.self_mem_subtreeVerts hu); have := epsVal_le_two (G := G) u
    have hu_nz := epsVal_ne_zero_of_two_le_degree hu_ge2; omega
  have hwt_u := hall_wt u (cs.self_mem_subtreeVerts hu); rw [hu_eps1] at hwt_u
  have hsg_ne0 : cs.subtreeGray u ≠ 0 :=
    fun h0 ↦ absurd (cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hu h0) (by omega)
  have hmult_ge2 : 2 ≤ ℓ - 2 - cs.distToRoots u := by omega
  have hgu0 : cs.grayDeg u = 0 := by
    by_contra hne0
    have : 2 ≤ (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u := by
      calc 2 ≤ (ℓ - 2 - cs.distToRoots u) * 1 := by omega
        _ ≤ (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsg1 : cs.subtreeGray u = 1 := by rw [hgu0] at hwt_u; omega
  have hchain := cs.isLeafGrayChain_of_subtreeGray_eq_one_of_treeBeta hℓ hG hu hsg1 hgu0
    (k := 0) (by rw [hbeta, Nat.cast_zero, zero_mul])
  rw [Nat.sub_zero] at hchain
  exact cs.isFigOneTree_iff.mpr hchain

/-- Classification of subtrees `T_u` with `u ∈ D_1 ∪ D_2 ∪ D_3 ∪ D_4` and `β(T_u) = 0`. -/
theorem isFigOneTree_of_treeBeta_eq_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hu : u ∈ cs.layerD 1 ∪ cs.layerD 2 ∪ cs.layerD 3 ∪ cs.layerD 4)
    (hbeta : cs.treeBeta u = 0) : cs.IsFigOneTree u := by
  simp only [mem_union] at hu
  rcases hu with ((h | h) | h) | h
  · exact cs.isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le hℓ hG
      (cs.mem_setD.mpr ⟨1, ⟨le_rfl, by omega⟩, h⟩) (by have := (cs.mem_layerD.mp h).2.2.2; omega)
      hbeta
  · exact cs.isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le hℓ hG
      (cs.mem_setD.mpr ⟨2, ⟨by omega, by omega⟩, h⟩) (by have := (cs.mem_layerD.mp h).2.2.2; omega)
      hbeta
  · exact cs.isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le hℓ hG
      (cs.mem_setD.mpr ⟨3, ⟨by omega, by omega⟩, h⟩) (by have := (cs.mem_layerD.mp h).2.2.2; omega)
      hbeta
  · exact cs.isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le hℓ hG
      (cs.mem_setD.mpr ⟨4, ⟨by omega, by omega⟩, h⟩) (by have := (cs.mem_layerD.mp h).2.2.2; omega)
      hbeta

/-- First `β(T_u) = α` tree shape: a nontrivial downward degree-two chain from `u` to a leaf
`w ∈ D_{ℓ - 3}` carrying a single gray half-edge. -/
def IsFigTwoOne (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.IsLeafGrayChain u (ℓ - 3)

theorem isFigTwoOne_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigTwoOne u = cs.IsLeafGrayChain u (ℓ - 3) := by rfl

@[grind =]
theorem isFigTwoOne_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigTwoOne u ↔ cs.IsLeafGrayChain u (ℓ - 3) := by rfl

/-- Second `β(T_u) = α` tree shape: `g(u) = 0` and `u` has two black children `c₁ ≠ c₂`, each
rooting a degree-two black chain to `D_{ℓ - 2}` with one leaf gray half-edge. -/
def IsFigTwoTwo (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.grayDeg u = 0 ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren u = {c₁, c₂} ∧
    cs.IsFigOneTree c₁ ∧ cs.IsFigOneTree c₂

theorem isFigTwoTwo_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigTwoTwo u =
      (cs.grayDeg u = 0 ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren u = {c₁, c₂} ∧
        cs.IsFigOneTree c₁ ∧ cs.IsFigOneTree c₂) := by rfl

@[grind =]
theorem isFigTwoTwo_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigTwoTwo u ↔
      cs.grayDeg u = 0 ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren u = {c₁, c₂} ∧
        cs.IsFigOneTree c₁ ∧ cs.IsFigOneTree c₂ := by rfl

/-- Third `β(T_u) = α` tree shape: `g(u) = 0` and `u` has two black children `v ≠ w`, where
`deg_G(v) = 1` and `T_w` has shape `IsFigTwoTwo`. -/
def IsFigTwoThree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
    G.degree v = 1 ∧ cs.IsFigTwoTwo w

theorem isFigTwoThree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigTwoThree u =
      (cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
        G.degree v = 1 ∧ cs.IsFigTwoTwo w) := by rfl

@[grind =]
theorem isFigTwoThree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigTwoThree u ↔
      cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
        G.degree v = 1 ∧ cs.IsFigTwoTwo w := by rfl

/-- Disjunction of the three `β(T_u) = α` tree shapes. -/
def IsFigTwoTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.IsFigTwoOne u ∨ cs.IsFigTwoTwo u ∨ cs.IsFigTwoThree u

theorem isFigTwoTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigTwoTree u = (cs.IsFigTwoOne u ∨ cs.IsFigTwoTwo u ∨ cs.IsFigTwoThree u) := by rfl

@[grind =]
theorem isFigTwoTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigTwoTree u ↔ cs.IsFigTwoOne u ∨ cs.IsFigTwoTwo u ∨ cs.IsFigTwoThree u := by rfl

theorem subtreeGray_of_isFigTwoOne (cs : CoreSetup ℓ G) {u : V} (h : cs.IsFigTwoOne u) :
    cs.subtreeGray u = 1 :=
  cs.subtreeGray_of_isLeafGrayChain h

theorem subtreeGray_of_isFigTwoTwo (cs : CoreSetup ℓ G) {u : V} (h : cs.IsFigTwoTwo u) :
    cs.subtreeGray u = 2 := by
  obtain ⟨hgu, c₁, c₂, hne, hch, hf₁, hf₂⟩ := cs.isFigTwoTwo_iff.mp h
  have huD : u ∈ cs.setD := (cs.mem_treeChildren.mp (hch ▸ mem_insert_self c₁ {c₂})).1
  rw [cs.subtreeGray_eq huD, hgu, hch, sum_pair hne,
    cs.subtreeGray_of_isFigOneTree hf₁, cs.subtreeGray_of_isFigOneTree hf₂]; omega

theorem subtreeGray_of_isFigTwoThree (cs : CoreSetup ℓ G) {u : V} (h : cs.IsFigTwoThree u) :
    cs.subtreeGray u = 2 := by
  obtain ⟨hgu, v, w, hne, hch, hv1, hw⟩ := cs.isFigTwoThree_iff.mp h
  have hvC : v ∈ cs.treeChildren u := hch ▸ mem_insert_self v {w}
  obtain ⟨huD, hvD, _⟩ := cs.mem_treeChildren.mp hvC
  obtain ⟨hemp, hgv0⟩ := (cs.degree_eq_one_iff_of_mem_setD hvD).mp hv1
  have hsg_v : cs.subtreeGray v = 0 := by
    rw [cs.subtreeGray_eq hvD, hemp, hgv0, sum_empty, add_zero]
  rw [cs.subtreeGray_eq huD, hgu, hch, sum_pair hne, hsg_v, cs.subtreeGray_of_isFigTwoTwo hw]; omega

private lemma forall_isFigOneTree_of_treeBetaNat_eq_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (hdu : cs.distToRoots u ≤ ℓ - 5) (heps1 : epsVal G u = 1) {S : Finset V}
    (hS : S ⊆ cs.treeChildren u) (hb0 : ∀ c ∈ S, cs.treeBetaNat c = 0) :
    ∀ c ∈ S, cs.IsFigOneTree c := by
  intro c hcS
  have hcC := hS hcS; have hcD := (cs.mem_treeChildren.mp hcC).2.1
  have hdc := cs.distToRoots_of_mem_treeChildren hcC
  have huc := (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hcC).2.2).symm
  have hc_ge2 : 2 ≤ G.degree c := by
    have := cs.one_le_degree_of_mem_setD hcD
    have := degree_ne_one_of_epsVal_eq_one heps1 huc; omega
  have hc_beta0 : cs.treeBeta c = 0 := by
    rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hcD hc_ge2, hb0 c hcS, Nat.cast_zero, zero_mul]
  exact cs.isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le hℓ hG hcD (by omega) hc_beta0

private lemma false_of_epsVal_eq_two_child_beta_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u p x : V} (hu : u ∈ cs.setD)
    (hdu : cs.distToRoots u ≤ ℓ - 5) (hpC : p ∈ cs.treeChildren u) (hp1 : G.degree p = 1)
    (hxC : x ∈ cs.treeChildren u) (hxp : x ≠ p) (hxb : cs.treeBetaNat x = 0) : False := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hu
  have hpu : G.Adj p u := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hpC).2.2
  have hxD := (cs.mem_treeChildren.mp hxC).2.1
  have hdx := cs.distToRoots_of_mem_treeChildren hxC
  have hxu := (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hxC).2.2).symm
  have hx_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hp1 hpu (Or.inr hxu) hxp
  have hx_b0 : cs.treeBeta x = 0 := by
    rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hxD (by omega), hxb, Nat.cast_zero, zero_mul]
  have := cs.degree_of_isFigOneTree
    (cs.isFigOneTree_of_treeBeta_eq_zero_of_distToRoots_le hℓ hG hxD (by omega) hx_b0)
  omega

private lemma pendant_pair_of_vertexExcessNat_eq_zero (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (hu : u ∈ cs.setD)
    (hgu0 : cs.grayDeg u = 0) (hsg_ge2 : 2 ≤ cs.subtreeGray u)
    (hex0 : cs.vertexExcessNat u = 0) :
    ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧ G.degree v = 1 ∧ w ∈ cs.treeChildren u ∧
      3 ≤ G.degree w ∧ epsVal G w = 1 ∧ cs.subtreeGray w = 2 ∧
      cs.treeBetaNat w = cs.treeBetaNat u := by
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hu
  have hle_wt := cs.epsVal_le_wtNat hℓ hG hu; have := epsVal_le_two (G := G) u
  have hex_eq : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u - epsVal G u = 0 :=
    vertexExcessNat_def cs u ▸ hex0
  rw [hgu0] at hex_eq hle_wt
  have hsg2 : cs.subtreeGray u = 2 := by omega
  have heps2 : epsVal G u = 2 := by omega
  obtain ⟨_, _, v, hvC, hv1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hu heps2
  have hvD := (cs.mem_treeChildren.mp hvC).2.1
  have hvu : G.Adj v u := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hvC).2.2
  have hsg_v := (cs.subtreeGray_eq_zero_iff hℓ hG hvD).mpr hv1
  have hbn_v := cs.treeBetaNat_eq_zero_of_degree_eq_one hvD hv1
  have hch_ge2 : ∀ x ∈ (cs.treeChildren u).erase v, 2 ≤ cs.subtreeGray x := fun x hx ↦
    cs.two_le_subtreeGray_of_adj_pendant hℓ hG hu hvC hv1 (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hsum_er : ∑ x ∈ (cs.treeChildren u).erase v, cs.subtreeGray x = 2 := by
    have hrec := cs.subtreeGray_eq hu
    rw [hsg2, hgu0, zero_add, ← sum_erase_add _ _ hvC, hsg_v, add_zero] at hrec; exact hrec.symm
  have her_card1 : ((cs.treeChildren u).erase v).card = 1 := by
    have hge : 2 * ((cs.treeChildren u).erase v).card ≤
        ∑ x ∈ (cs.treeChildren u).erase v, cs.subtreeGray x := by
      have := Finset.sum_le_sum hch_ge2; simpa [mul_comm] using this
    have hne : (cs.treeChildren u).erase v ≠ ∅ := fun h ↦ by rw [h, sum_empty] at hsum_er; omega
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); omega
  obtain ⟨w, hw_er_eq⟩ := card_eq_one.mp her_card1
  have hw_er : w ∈ (cs.treeChildren u).erase v := hw_er_eq ▸ mem_singleton_self w
  have hwC := mem_of_mem_erase hw_er; have hwv_ne := ne_of_mem_erase hw_er
  have hwD := (cs.mem_treeChildren.mp hwC).2.1
  have hwu : G.Adj w u := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hwC).2.2
  have hch_pair : cs.treeChildren u = {v, w} := by rw [← insert_erase hvC, hw_er_eq]
  have hu_deg3 : G.degree u = 3 := by
    rw [cs.degree_eq_of_mem_setD hu, hch_pair, card_pair hwv_ne.symm, hgu0]
  have hw_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hv1 hvu
    (Or.inr hwu.symm) hwv_ne
  have heps_w : epsVal G w = 1 := by
    by_cases hpend_w : ∀ z : V, G.Adj w z → G.degree z ≠ 1
    · exact epsVal_eq_one_of_no_pendant (by omega) hpend_w
    · exfalso
      obtain ⟨_, _, w', hw'C, hw'1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hwD
        (epsVal_eq_two_of_not_no_pendant (by omega) hpend_w)
      have hw'w : G.Adj w' w := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hw'C).2.2
      have hdv := cs.distToRoots_of_mem_treeChildren hvC
      have hdw := cs.distToRoots_of_mem_treeChildren hwC
      have hdw' := cs.distToRoots_of_mem_treeChildren hw'C
      have hvw'_ne : v ≠ w' := fun h ↦ by subst w'; omega
      have hu_ge4 := (degree_ge_of_degree_eq_one_pair (by omega) hV hG hvw'_ne hv1 hw'1
        (neighborFinset_eq_singleton_of_degree_eq_one hv1 hvu)
        (neighborFinset_eq_singleton_of_degree_eq_one hw'1 hw'w)).2 hwu.symm
      omega
  have hsg_w : cs.subtreeGray w = 2 := by rw [hw_er_eq, sum_singleton] at hsum_er; exact hsum_er
  have hbn_eq : cs.treeBetaNat w = cs.treeBetaNat u := by
    have hrec := cs.treeBetaNat_eq hu
    rw [hex0, zero_add, hch_pair, sum_pair hwv_ne.symm, hbn_v, zero_add] at hrec
    exact hrec.symm
  exact ⟨v, w, hwv_ne.symm, hch_pair, hv1, hwC, hw_ge3, heps_w, hsg_w, hbn_eq⟩

private lemma children_eq_pair_of_two_figOne (cs : CoreSetup ℓ G) {w : V} (hwD : w ∈ cs.setD)
    (hgw0 : cs.grayDeg w = 0) (hsg_w : cs.subtreeGray w = 2)
    (hall : ∀ c ∈ cs.treeChildren w, cs.IsFigOneTree c) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren w = {c₁, c₂} := by
  have hcard2 : (cs.treeChildren w).card = 2 := by
    have hrec := cs.subtreeGray_eq hwD
    rw [hsg_w, hgw0, zero_add,
      sum_congr rfl (fun c hc ↦ cs.subtreeGray_of_isFigOneTree (hall c hc)),
      sum_const, smul_eq_mul, mul_one] at hrec
    exact hrec.symm
  exact card_eq_two.mp hcard2

/-- Classification of subtrees `T_u` with `u ∈ D_2 ∪ D_3` and `β(T_u) = α`. -/
theorem isFigTwo_of_treeBeta_eq_alpha (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V}
    (huL : u ∈ cs.layerD 2 ∪ cs.layerD 3) (hbeta : cs.treeBeta u = alphaVal ℓ) :
    cs.IsFigTwoOne u ∨ cs.IsFigTwoTwo u ∨ cs.IsFigTwoThree u := by
  have hu : u ∈ cs.setD := by
    rcases mem_union.mp huL with h2 | h3
    · exact cs.mem_setD.mpr ⟨2, ⟨by omega, by omega⟩, h2⟩
    · exact cs.mem_setD.mpr ⟨3, ⟨by omega, by omega⟩, h3⟩
  have hdu_le3 : cs.distToRoots u ≤ 3 := by
    rcases mem_union.mp huL with h2 | h3 <;>
      [have := (cs.mem_layerD.mp h2).2.2.2; have := (cs.mem_layerD.mp h3).2.2.2] <;> omega
  obtain ⟨hu_ge2, hbnat1⟩ := cs.treeBetaNat_eq_of_treeBeta_eq_nat_mul_alpha hℓ hG hu (m := 1)
    (by rw [hbeta, Nat.cast_one, one_mul])
  have hbn_rec := cs.treeBetaNat_eq hu; rw [hbnat1] at hbn_rec
  have hsg_ge1 : 1 ≤ cs.subtreeGray u := by
    have h0 : cs.subtreeGray u ≠ 0 :=
      fun h ↦ absurd (cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hu h) (by omega)
    omega
  have hgu0 := cs.grayDeg_eq_zero_of_vertexExcessNat_le hℓ (u := u) (by omega) (by omega)
  by_cases hsg1 : cs.subtreeGray u = 1
  · left
    have hch := cs.isLeafGrayChain_of_subtreeGray_eq_one_of_treeBeta hℓ hG hu hsg1 hgu0
      (k := 1) (by rw [hbeta, Nat.cast_one, one_mul])
    exact cs.isFigTwoOne_iff.mpr (by rwa [show ℓ - 2 - 1 = ℓ - 3 by omega] at hch)
  · have hsg_ge2 : 2 ≤ cs.subtreeGray u := by omega
    by_cases hex1 : cs.vertexExcessNat u = 1
    · right; left
      have hch_b0 : ∀ c ∈ cs.treeChildren u, cs.treeBetaNat c = 0 :=
        sum_eq_zero_iff.mp (by omega)
      have heps1 : epsVal G u = 1 := by
        by_cases hpend : ∀ z : V, G.Adj u z → G.degree z ≠ 1
        · exact epsVal_eq_one_of_no_pendant hu_ge2 hpend
        · exfalso
          obtain ⟨_, _, p, hpC, hp1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hu
            (epsVal_eq_two_of_not_no_pendant hu_ge2 hpend)
          have hsg_p := (cs.subtreeGray_eq_zero_iff hℓ hG (cs.mem_treeChildren.mp hpC).2.1).mpr hp1
          have hsg3 : cs.subtreeGray u = 3 := by
            have := cs.epsVal_le_wtNat hℓ hG hu
            have h2 := epsVal_eq_two_of_not_no_pendant hu_ge2 hpend
            have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u -
                epsVal G u = 1 := vertexExcessNat_def cs u ▸ hex1
            rw [hgu0, h2] at hex'; rw [hgu0] at this; omega
          have her_ne : (cs.treeChildren u).erase p ≠ ∅ := fun hemp ↦ by
            have hrec := cs.subtreeGray_eq hu
            rw [hgu0, zero_add, ← sum_erase_add _ _ hpC, hemp, sum_empty, hsg_p] at hrec; omega
          obtain ⟨x, hx_er⟩ := nonempty_iff_ne_empty.mpr her_ne
          exact cs.false_of_epsVal_eq_two_child_beta_zero hℓ hG hu (by omega) hpC hp1
            (mem_of_mem_erase hx_er) (ne_of_mem_erase hx_er) (hch_b0 x (mem_of_mem_erase hx_er))
      have hall_fig1 := cs.forall_isFigOneTree_of_treeBetaNat_eq_zero hℓ hG (by omega) heps1
        (Subset.refl _) hch_b0
      have hsg2 : cs.subtreeGray u = 2 := by
        have hle := cs.epsVal_le_wtNat hℓ hG hu
        have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u -
            epsVal G u = 1 := vertexExcessNat_def cs u ▸ hex1
        rw [hgu0, heps1] at hex'; rw [hgu0] at hle; omega
      obtain ⟨c₁, c₂, hc_ne, hc_eq⟩ := cs.children_eq_pair_of_two_figOne hu hgu0 hsg2 hall_fig1
      exact cs.isFigTwoTwo_iff.mpr ⟨hgu0, c₁, c₂, hc_ne, hc_eq,
        hall_fig1 c₁ (hc_eq ▸ mem_insert_self c₁ {c₂}),
        hall_fig1 c₂ (hc_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩
    · right; right
      obtain ⟨v, w, hvw_ne, hch_pair, hv1, hwC, _, heps_w, hsg_w, hbn_w⟩ :=
        cs.pendant_pair_of_vertexExcessNat_eq_zero hℓ hG hu hgu0 hsg_ge2 (by omega)
      rw [hbnat1] at hbn_w
      have hwD := (cs.mem_treeChildren.mp hwC).2.1
      have hdw := cs.distToRoots_of_mem_treeChildren hwC
      have hbn_w_rec := cs.treeBetaNat_eq hwD; rw [hbn_w] at hbn_w_rec
      have hgw0 := cs.grayDeg_eq_zero_of_vertexExcessNat_le hℓ (u := w) (by omega) (by omega)
      have hw_ch_b0 : ∀ c ∈ cs.treeChildren w, cs.treeBetaNat c = 0 := by
        have hex_w1 : cs.vertexExcessNat w = 1 := by
          rw [vertexExcessNat_def, hsg_w, hgw0, heps_w]; simp
        exact sum_eq_zero_iff.mp (by omega)
      have hall_w := cs.forall_isFigOneTree_of_treeBetaNat_eq_zero hℓ hG (by omega) heps_w
        (Subset.refl _) hw_ch_b0
      obtain ⟨c₁, c₂, hc_ne, hc_eq⟩ := cs.children_eq_pair_of_two_figOne hwD hgw0 hsg_w hall_w
      exact cs.isFigTwoThree_iff.mpr ⟨hgu0, v, w, hvw_ne, hch_pair, hv1,
        cs.isFigTwoTwo_iff.mpr ⟨hgw0, c₁, c₂, hc_ne, hc_eq,
          hall_w c₁ (hc_eq ▸ mem_insert_self c₁ {c₂}),
          hall_w c₂ (hc_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩⟩

/-- First `β(T_u) = 2α` tree shape: a nontrivial downward degree-two chain from `u` to a leaf
`w ∈ D_{ℓ - 4}` carrying a single gray half-edge. -/
def IsFigThreeOne (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.IsLeafGrayChain u (ℓ - 4)

theorem isFigThreeOne_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigThreeOne u = cs.IsLeafGrayChain u (ℓ - 4) := by rfl

@[grind =]
theorem isFigThreeOne_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigThreeOne u ↔ cs.IsLeafGrayChain u (ℓ - 4) := by rfl

/-- Second `β(T_u) = 2α` tree shape: `g(u) = 0` and `u` has three distinct black children, each
rooting an `IsFigOneTree` chain to `D_{ℓ - 2}`. -/
def IsFigThreeTwo (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.grayDeg u = 0 ∧ ∃ c₁ c₂ c₃, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
    cs.treeChildren u = {c₁, c₂, c₃} ∧
    cs.IsFigOneTree c₁ ∧ cs.IsFigOneTree c₂ ∧ cs.IsFigOneTree c₃

theorem isFigThreeTwo_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigThreeTwo u =
      (cs.grayDeg u = 0 ∧ ∃ c₁ c₂ c₃, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
        cs.treeChildren u = {c₁, c₂, c₃} ∧
        cs.IsFigOneTree c₁ ∧ cs.IsFigOneTree c₂ ∧ cs.IsFigOneTree c₃) := by rfl

@[grind =]
theorem isFigThreeTwo_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigThreeTwo u ↔
      cs.grayDeg u = 0 ∧ ∃ c₁ c₂ c₃, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
        cs.treeChildren u = {c₁, c₂, c₃} ∧
        cs.IsFigOneTree c₁ ∧ cs.IsFigOneTree c₂ ∧ cs.IsFigOneTree c₃ := by rfl

/-- Third `β(T_u) = 2α` tree shape: `g(u) = 0` and `u` has two black children `v ≠ w` with
`IsFigTwoOne v` (chain to `D_{ℓ - 3}`) and `IsFigOneTree w` (chain to `D_{ℓ - 2}`). -/
def IsFigThreeThree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
    cs.IsFigTwoOne v ∧ cs.IsFigOneTree w

theorem isFigThreeThree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigThreeThree u =
      (cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
        cs.IsFigTwoOne v ∧ cs.IsFigOneTree w) := by rfl

@[grind =]
theorem isFigThreeThree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigThreeThree u ↔
      cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
        cs.IsFigTwoOne v ∧ cs.IsFigOneTree w := by rfl

/-- Fourth `β(T_u) = 2α` tree shape: `g(u) = 0` and `u` has a single black child `v` whose
subtree `T_v` has shape `IsFigTwoTwo`. -/
def IsFigThreeFour (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.grayDeg u = 0 ∧ ∃ v, cs.treeChildren u = {v} ∧ cs.IsFigTwoTwo v

theorem isFigThreeFour_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigThreeFour u = (cs.grayDeg u = 0 ∧ ∃ v, cs.treeChildren u = {v} ∧ cs.IsFigTwoTwo v) := by
  rfl

@[grind =]
theorem isFigThreeFour_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigThreeFour u ↔ cs.grayDeg u = 0 ∧ ∃ v, cs.treeChildren u = {v} ∧ cs.IsFigTwoTwo v := by
  rfl

/-- Fifth `β(T_u) = 2α` tree shape: `g(u) = 0` and `u` has two black children `v ≠ w`, where
`deg_G(v) = 1` and `T_w` has shape `IsFigThreeThree`. -/
def IsFigThreeFive (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
    G.degree v = 1 ∧ cs.IsFigThreeThree w

theorem isFigThreeFive_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigThreeFive u =
      (cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
        G.degree v = 1 ∧ cs.IsFigThreeThree w) := by rfl

@[grind =]
theorem isFigThreeFive_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigThreeFive u ↔
      cs.grayDeg u = 0 ∧ ∃ v w, v ≠ w ∧ cs.treeChildren u = {v, w} ∧
        G.degree v = 1 ∧ cs.IsFigThreeThree w := by rfl

/-- Disjunction of the five `β(T_u) = 2α` tree shapes. -/
def IsFigThreeTree (cs : CoreSetup ℓ G) (u : V) : Prop :=
  cs.IsFigThreeOne u ∨ cs.IsFigThreeTwo u ∨ cs.IsFigThreeThree u ∨
    cs.IsFigThreeFour u ∨ cs.IsFigThreeFive u

theorem isFigThreeTree_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigThreeTree u =
      (cs.IsFigThreeOne u ∨ cs.IsFigThreeTwo u ∨ cs.IsFigThreeThree u ∨
        cs.IsFigThreeFour u ∨ cs.IsFigThreeFive u) := by rfl

@[grind =]
theorem isFigThreeTree_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigThreeTree u ↔
      cs.IsFigThreeOne u ∨ cs.IsFigThreeTwo u ∨ cs.IsFigThreeThree u ∨
        cs.IsFigThreeFour u ∨ cs.IsFigThreeFive u := by rfl

/-- Classification of subtrees `T_u` with `u ∈ D_2` and `β(T_u) = 2α`. -/
theorem isFigThree_of_treeBeta_eq_two_mul_alpha (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u : V} (huL : u ∈ cs.layerD 2)
    (hbeta : cs.treeBeta u = 2 * alphaVal ℓ) :
    cs.IsFigThreeOne u ∨ cs.IsFigThreeTwo u ∨ cs.IsFigThreeThree u ∨
      cs.IsFigThreeFour u ∨ cs.IsFigThreeFive u := by
  have hu : u ∈ cs.setD := cs.mem_setD.mpr ⟨2, ⟨by omega, by omega⟩, huL⟩
  have hdu2 : cs.distToRoots u = 2 := (cs.mem_layerD.mp huL).2.2.2
  have hV := cs.card_ge_three_of_mem_setD hℓ hG hu
  obtain ⟨hu_ge2, hbnat2⟩ := cs.treeBetaNat_eq_of_treeBeta_eq_nat_mul_alpha hℓ hG hu (m := 2)
    (by rw [hbeta, Nat.cast_ofNat])
  have hbn_rec := cs.treeBetaNat_eq hu; rw [hbnat2] at hbn_rec
  have hsg_ge1 : 1 ≤ cs.subtreeGray u := by
    have h0 : cs.subtreeGray u ≠ 0 :=
      fun h ↦ absurd (cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hu h) (by omega)
    omega
  have hgu0 := cs.grayDeg_eq_zero_of_vertexExcessNat_le hℓ (u := u) (by omega) (by omega)
  by_cases hsg1 : cs.subtreeGray u = 1
  · left
    have hch := cs.isLeafGrayChain_of_subtreeGray_eq_one_of_treeBeta hℓ hG hu hsg1 hgu0
      (k := 2) (by rw [hbeta, Nat.cast_ofNat])
    exact cs.isFigThreeOne_iff.mpr (by rwa [show ℓ - 2 - 2 = ℓ - 4 by omega] at hch)
  · have hsg_ge2 : 2 ≤ cs.subtreeGray u := by omega
    by_cases hex2 : cs.vertexExcessNat u = 2
    · right; left
      have hch_b0 : ∀ c ∈ cs.treeChildren u, cs.treeBetaNat c = 0 :=
        sum_eq_zero_iff.mp (by omega)
      have heps1 : epsVal G u = 1 := by
        by_cases hpend : ∀ z : V, G.Adj u z → G.degree z ≠ 1
        · exact epsVal_eq_one_of_no_pendant hu_ge2 hpend
        · exfalso
          obtain ⟨_, _, p, hpC, hp1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hu
            (epsVal_eq_two_of_not_no_pendant hu_ge2 hpend)
          have hsg_p := (cs.subtreeGray_eq_zero_iff hℓ hG (cs.mem_treeChildren.mp hpC).2.1).mpr hp1
          have hsg4 : cs.subtreeGray u = 4 := by
            have := cs.epsVal_le_wtNat hℓ hG hu
            have h2 := epsVal_eq_two_of_not_no_pendant hu_ge2 hpend
            have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u -
                epsVal G u = 2 := vertexExcessNat_def cs u ▸ hex2
            rw [hgu0, h2] at hex'; rw [hgu0] at this; omega
          have her_ne : (cs.treeChildren u).erase p ≠ ∅ := fun hemp ↦ by
            have hrec := cs.subtreeGray_eq hu
            rw [hgu0, zero_add, ← sum_erase_add _ _ hpC, hemp, sum_empty, hsg_p] at hrec; omega
          obtain ⟨x, hx_er⟩ := nonempty_iff_ne_empty.mpr her_ne
          exact cs.false_of_epsVal_eq_two_child_beta_zero hℓ hG hu (by omega) hpC hp1
            (mem_of_mem_erase hx_er) (ne_of_mem_erase hx_er) (hch_b0 x (mem_of_mem_erase hx_er))
      have hall_fig1 := cs.forall_isFigOneTree_of_treeBetaNat_eq_zero hℓ hG (by omega) heps1
        (Subset.refl _) hch_b0
      have hsg3 : cs.subtreeGray u = 3 := by
        have hle := cs.epsVal_le_wtNat hℓ hG hu
        have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u -
            epsVal G u = 2 := vertexExcessNat_def cs u ▸ hex2
        rw [hgu0, heps1] at hex'; rw [hgu0] at hle; omega
      have hcard3 : (cs.treeChildren u).card = 3 := by
        have hrec := cs.subtreeGray_eq hu
        rw [hsg3, hgu0, zero_add,
          sum_congr rfl (fun c hc ↦ cs.subtreeGray_of_isFigOneTree (hall_fig1 c hc)),
          sum_const, smul_eq_mul, mul_one] at hrec; exact hrec.symm
      obtain ⟨c₁, c₂, c₃, h12, h13, h23, hc_eq⟩ := card_eq_three.mp hcard3
      exact cs.isFigThreeTwo_iff.mpr ⟨hgu0, c₁, c₂, c₃, h12, h13, h23, hc_eq,
        hall_fig1 c₁ (hc_eq ▸ mem_insert_self c₁ {c₂, c₃}),
        hall_fig1 c₂ (hc_eq ▸ mem_insert_of_mem (mem_insert_self c₂ {c₃})),
        hall_fig1 c₃ (hc_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c₃)))⟩
    · by_cases hex1 : cs.vertexExcessNat u = 1
      · have hsum_ch1 : ∑ x ∈ cs.treeChildren u, cs.treeBetaNat x = 1 := by omega
        obtain ⟨v, hvC, hbn_v1, hrest_b0⟩ := sum_nat_eq_one_iff.mp hsum_ch1
        have hvD := (cs.mem_treeChildren.mp hvC).2.1
        have hdv3 : cs.distToRoots v = 3 := by
          have := cs.distToRoots_of_mem_treeChildren hvC; omega
        have hvL3 : v ∈ cs.layerD 3 := hdv3 ▸ (cs.mem_layerD_distToRoots_of_mem_setD hvD).2
        have hv_ge2 : 2 ≤ G.degree v := by
          by_contra hlt2
          have hd1 : G.degree v = 1 := by have := cs.one_le_degree_of_mem_setD hvD; omega
          have := cs.treeBetaNat_eq_zero_of_degree_eq_one hvD hd1; omega
        have hv_beta : cs.treeBeta v = alphaVal ℓ := by
          rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hvD hv_ge2, hbn_v1, Nat.cast_one, one_mul]
        have hv_fig2 := cs.isFigTwo_of_treeBeta_eq_alpha hℓ hG (mem_union_right _ hvL3) hv_beta
        have hsg_v_le2 : cs.subtreeGray v ≤ 2 := by
          rcases hv_fig2 with h21 | h22 | h23
          · rw [cs.subtreeGray_of_isFigTwoOne h21]; omega
          · rw [cs.subtreeGray_of_isFigTwoTwo h22]
          · rw [cs.subtreeGray_of_isFigTwoThree h23]
        have heps1 : epsVal G u = 1 := by
          by_cases hpend : ∀ z : V, G.Adj u z → G.degree z ≠ 1
          · exact epsVal_eq_one_of_no_pendant hu_ge2 hpend
          · exfalso
            obtain ⟨_, _, p, hpC, hp1, _⟩ := cs.existsUnique_pendant_of_epsVal_eq_two hℓ hG hu
              (epsVal_eq_two_of_not_no_pendant hu_ge2 hpend)
            have hsg_p :=
              (cs.subtreeGray_eq_zero_iff hℓ hG (cs.mem_treeChildren.mp hpC).2.1).mpr hp1
            have hpv_ne : p ≠ v := fun h ↦ by subst p; omega
            have hsg3 : cs.subtreeGray u = 3 := by
              have := cs.epsVal_le_wtNat hℓ hG hu
              have h2 := epsVal_eq_two_of_not_no_pendant hu_ge2 hpend
              have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u -
                  epsVal G u = 1 := vertexExcessNat_def cs u ▸ hex1
              rw [hgu0, h2] at hex'; rw [hgu0] at this; omega
            have her_sum : 1 ≤ ∑ x ∈ ((cs.treeChildren u).erase v).erase p, cs.subtreeGray x := by
              have hrec := cs.subtreeGray_eq hu
              have hp_er : p ∈ (cs.treeChildren u).erase v := mem_erase.mpr ⟨hpv_ne, hpC⟩
              rw [hsg3, hgu0, zero_add, ← sum_erase_add _ _ hvC, ← sum_erase_add _ _ hp_er,
                hsg_p, add_zero] at hrec
              omega
            have her_ne : ((cs.treeChildren u).erase v).erase p ≠ ∅ :=
              fun hemp ↦ by rw [hemp, sum_empty] at her_sum; omega
            obtain ⟨v', hv'_er⟩ := nonempty_iff_ne_empty.mpr her_ne
            have hv'_er1 := mem_of_mem_erase hv'_er; have hv'C := mem_of_mem_erase hv'_er1
            exact cs.false_of_epsVal_eq_two_child_beta_zero hℓ hG hu (by omega) hpC hp1 hv'C
              (ne_of_mem_erase hv'_er) (hrest_b0 v' hv'C (ne_of_mem_erase hv'_er1))
        have hall_er := cs.forall_isFigOneTree_of_treeBetaNat_eq_zero hℓ hG (by omega) heps1
          (erase_subset v (cs.treeChildren u))
          (fun c hc ↦ hrest_b0 c (mem_of_mem_erase hc) (ne_of_mem_erase hc))
        have hsg2 : cs.subtreeGray u = 2 := by
          have hle := cs.epsVal_le_wtNat hℓ hG hu
          have hex' : cs.subtreeGray u + (ℓ - 2 - cs.distToRoots u) * cs.grayDeg u -
              epsVal G u = 1 := vertexExcessNat_def cs u ▸ hex1
          rw [hgu0, heps1] at hex'; rw [hgu0] at hle; omega
        have hsum_er_eq : ((cs.treeChildren u).erase v).card + cs.subtreeGray v = 2 := by
          have hrec := cs.subtreeGray_eq hu
          rw [hsg2, hgu0, zero_add, ← sum_erase_add _ _ hvC,
            sum_congr rfl (fun c hc ↦ cs.subtreeGray_of_isFigOneTree (hall_er c hc)),
            sum_const, smul_eq_mul, mul_one] at hrec; exact hrec.symm
        rcases hv_fig2 with h21 | h22 | h23
        · right; right; left
          have hsg_v1 := cs.subtreeGray_of_isFigTwoOne h21
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by omega : ((cs.treeChildren u).erase v).card = 1)
          have hw_er : w ∈ (cs.treeChildren u).erase v := hw_eq ▸ mem_singleton_self w
          have hch_pair : cs.treeChildren u = {v, w} := by rw [← insert_erase hvC, hw_eq]
          exact cs.isFigThreeThree_iff.mpr
            ⟨hgu0, v, w, (ne_of_mem_erase hw_er).symm, hch_pair, h21, hall_er w hw_er⟩
        · right; right; right; left
          have hsg_v2 := cs.subtreeGray_of_isFigTwoTwo h22
          have her_emp : (cs.treeChildren u).erase v = ∅ := card_eq_zero.mp (by omega)
          have hch_single : cs.treeChildren u = {v} := by rw [← insert_erase hvC, her_emp]; simp
          exact cs.isFigThreeFour_iff.mpr ⟨hgu0, v, hch_single, h22⟩
        · exfalso
          have hsg_v2 := cs.subtreeGray_of_isFigTwoThree h23
          have her_emp : (cs.treeChildren u).erase v = ∅ := card_eq_zero.mp (by omega)
          have hch_single : cs.treeChildren u = {v} := by rw [← insert_erase hvC, her_emp]; simp
          have hu_deg2 : G.degree u = 2 := by
            rw [cs.degree_eq_of_mem_setD hu, hch_single, card_singleton, hgu0]
          obtain ⟨_, p', _, _, hp'_pair, hp'1, _⟩ := cs.isFigTwoThree_iff.mp h23
          have hp'C : p' ∈ cs.treeChildren v := hp'_pair ▸ mem_insert_self p' _
          have hp'v : G.Adj p' v := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hp'C).2.2
          have hvu : G.Adj v u := cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hvC).2.2
          have hdp' := cs.distToRoots_of_mem_treeChildren hp'C
          have hup'_ne : u ≠ p' := fun h ↦ by subst p'; omega
          have hu_ge3 := three_le_degree_of_adj_degree_eq_one (by omega) hV hG hp'1 hp'v
            (Or.inr hvu) hup'_ne
          omega
      · right; right; right; right
        obtain ⟨v, w, hvw_ne, hch_pair, hv1, hwC, _, heps_w, hsg_w, hbn_w⟩ :=
          cs.pendant_pair_of_vertexExcessNat_eq_zero hℓ hG hu hgu0 hsg_ge2 (by omega)
        rw [hbnat2] at hbn_w
        have hwD := (cs.mem_treeChildren.mp hwC).2.1
        have hdw3 : cs.distToRoots w = 3 := by
          have := cs.distToRoots_of_mem_treeChildren hwC; omega
        have hbn_w_rec := cs.treeBetaNat_eq hwD; rw [hbn_w] at hbn_w_rec
        have hgw0 := cs.grayDeg_eq_zero_of_vertexExcessNat_le hℓ (u := w) (by omega) (by omega)
        have hex_w1 : cs.vertexExcessNat w = 1 := by
          rw [vertexExcessNat_def, hsg_w, hgw0, heps_w]; simp
        have hsum_w1 : ∑ c ∈ cs.treeChildren w, cs.treeBetaNat c = 1 := by omega
        obtain ⟨c₁, hc₁C, hbn_c₁, hrest_w0⟩ := sum_nat_eq_one_iff.mp hsum_w1
        have hc₁D := (cs.mem_treeChildren.mp hc₁C).2.1
        have hdc₁4 : cs.distToRoots c₁ = 4 := by
          have := cs.distToRoots_of_mem_treeChildren hc₁C; omega
        have hall_w_er := cs.forall_isFigOneTree_of_treeBetaNat_eq_zero hℓ hG (by omega) heps_w
          (erase_subset c₁ (cs.treeChildren w))
          (fun c hc ↦ hrest_w0 c (mem_of_mem_erase hc) (ne_of_mem_erase hc))
        have hw_card_ge2 : 2 ≤ (cs.treeChildren w).card := by
          have := cs.degree_eq_of_mem_setD hwD; rw [hgw0] at this; omega
        have hc₁_ge2 : 2 ≤ G.degree c₁ := by
          have := cs.one_le_degree_of_mem_setD hc₁D
          have := degree_ne_one_of_epsVal_eq_one heps_w
            (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hc₁C).2.2).symm
          omega
        have hsg_c₁_ge1 : 1 ≤ cs.subtreeGray c₁ := by
          have h0 : cs.subtreeGray c₁ ≠ 0 :=
            fun h ↦ absurd (cs.degree_eq_one_of_subtreeGray_eq_zero hℓ hG hc₁D h) (by omega)
          omega
        have hsum_er_w : ((cs.treeChildren w).erase c₁).card + cs.subtreeGray c₁ = 2 := by
          have hrec := cs.subtreeGray_eq hwD
          rw [hsg_w, hgw0, zero_add, ← sum_erase_add _ _ hc₁C,
            sum_congr rfl (fun c hc ↦ cs.subtreeGray_of_isFigOneTree (hall_w_er c hc)),
            sum_const, smul_eq_mul, mul_one] at hrec; exact hrec.symm
        have her_w_card_eq := card_erase_add_one hc₁C
        have her_w_card1 : ((cs.treeChildren w).erase c₁).card = 1 := by omega
        have hsg_c₁1 : cs.subtreeGray c₁ = 1 := by omega
        obtain ⟨c₂, hc₂_eq⟩ := card_eq_one.mp her_w_card1
        have hc₂_er : c₂ ∈ (cs.treeChildren w).erase c₁ := hc₂_eq ▸ mem_singleton_self c₂
        have hw_ch_pair : cs.treeChildren w = {c₁, c₂} := by rw [← insert_erase hc₁C, hc₂_eq]
        have hgc₁0 : cs.grayDeg c₁ = 0 := by
          have hc₁_rec := cs.treeBetaNat_eq hc₁D; rw [hbn_c₁] at hc₁_rec
          exact cs.grayDeg_eq_zero_of_vertexExcessNat_le hℓ (u := c₁) (by omega) (by omega)
        have hc₁_beta : cs.treeBeta c₁ = alphaVal ℓ := by
          rw [cs.treeBeta_eq_treeBetaNat_mul_alpha hℓ hG hc₁D hc₁_ge2, hbn_c₁,
            Nat.cast_one, one_mul]
        have hc₁_fig21 : cs.IsFigTwoOne c₁ := by
          have hch := cs.isLeafGrayChain_of_subtreeGray_eq_one_of_treeBeta hℓ hG hc₁D hsg_c₁1 hgc₁0
            (k := 1) (by rw [hc₁_beta, Nat.cast_one, one_mul])
          exact cs.isFigTwoOne_iff.mpr (by rwa [show ℓ - 2 - 1 = ℓ - 3 by omega] at hch)
        exact cs.isFigThreeFive_iff.mpr ⟨hgu0, v, w, hvw_ne, hch_pair, hv1,
          cs.isFigThreeThree_iff.mpr ⟨hgw0, c₁, c₂, (ne_of_mem_erase hc₂_er).symm, hw_ch_pair,
            hc₁_fig21, hall_w_er c₂ hc₂_er⟩⟩

/-- Discharging family `ℱ` tree shape at `u ∈ D_1`: `g(u) = 0` and `u` has two black children
`c₁ ≠ c₂`, each rooting a downward degree-two black chain to a leaf in `D_{ℓ - 2} ∪ D_{ℓ - 3}`
carrying a single gray half-edge. -/
def IsFigFourShape (cs : CoreSetup ℓ G) (u : V) : Prop :=
  u ∈ cs.layerD 1 ∧ cs.grayDeg u = 0 ∧
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren u = {c₁, c₂} ∧
      (cs.IsLeafGrayChain c₁ (ℓ - 2) ∨ cs.IsLeafGrayChain c₁ (ℓ - 3)) ∧
      (cs.IsLeafGrayChain c₂ (ℓ - 2) ∨ cs.IsLeafGrayChain c₂ (ℓ - 3))

theorem isFigFourShape_def (cs : CoreSetup ℓ G) (u : V) :
    cs.IsFigFourShape u =
      (u ∈ cs.layerD 1 ∧ cs.grayDeg u = 0 ∧
        ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren u = {c₁, c₂} ∧
          (cs.IsLeafGrayChain c₁ (ℓ - 2) ∨ cs.IsLeafGrayChain c₁ (ℓ - 3)) ∧
          (cs.IsLeafGrayChain c₂ (ℓ - 2) ∨ cs.IsLeafGrayChain c₂ (ℓ - 3))) := by rfl

@[grind =]
theorem isFigFourShape_iff (cs : CoreSetup ℓ G) {u : V} :
    cs.IsFigFourShape u ↔
      u ∈ cs.layerD 1 ∧ cs.grayDeg u = 0 ∧
        ∃ c₁ c₂, c₁ ≠ c₂ ∧ cs.treeChildren u = {c₁, c₂} ∧
          (cs.IsLeafGrayChain c₁ (ℓ - 2) ∨ cs.IsLeafGrayChain c₁ (ℓ - 3)) ∧
          (cs.IsLeafGrayChain c₂ (ℓ - 2) ∨ cs.IsLeafGrayChain c₂ (ℓ - 3)) := by rfl

end CoreSetup

end Papers.arxiv_2506_09767
