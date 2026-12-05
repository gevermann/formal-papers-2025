module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Böckenhauer, Melvin Jahn,
   Dennis Komm, Moritz Stocker, "Forbidden Subgraph Problems with Predictions",
   arXiv:2501.14537, https://arxiv.org/abs/2501.14537. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2501_14537.Gadgets
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Cross-Gadget Copy Exclusion and Untrusted-to-Trusted Expansion

This module proves that induced copies of `H` cannot span multiple gadgets in each of the three
gadget-combination modes used in Sections 4–5 of arXiv:2501.14537, and formalizes Lemma 5, which
expands any advice-covered online graph to one where the advice is
the unique optimal solution.

## Main results

* `noCrossGadgetCopy_disjoint`: for any connected `H`, no induced copy of `H` crosses disjoint
  gadgets (`CombineMode.disjoint`).
* `noCrossGadgetCopy_shareNoEdges_of_card_eq_two`: for connected `H` on `Fin 2` (i.e., `P_2`), no
  induced copy crosses `shareNoEdges` gadgets.
* `noCrossGadgetCopy_shareNoEdges_of_isVertexConnected_two`: for `2`-vertex-connected `H`, no
  induced copy crosses `shareNoEdges` gadgets (key ingredient of Theorem 3).
* `noCrossGadgetCopy_shareComplete_pathGraph`: for `pathGraph k` with `5 ≤ k`, no induced copy
  crosses `shareComplete` gadgets in true-twin mode (key ingredient of Lemma 6).
* `exists_expansion_unique_correct_advice` (Lemma 5): expanding an
  advice-covered graph `G` to `G'` of size `n + 2 |adviceSet u| (|H| - 1)` where `u'` is the
  unique correct advice, together with the deletion-count lower bound
  `alg.cost G u + (adviceSet u \ alg.run G u).card ≤ alg.cost G' u'`.
-/

public section

namespace Papers.arxiv_2501_14537

open SimpleGraph

/-! ### Disjoint and `shareNoEdges` cross-gadget exclusion -/

section DisjointAndShareNoEdges

private theorem exists_shared_gadget_of_adj {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode} (hmode : mode ≠ .shareComplete)
    {G : SimpleGraph (Fin n)} {gs : List (GadgetData n k)}
    (hgeom : ChainGeom H trueTwinMode mode G gs) {x y : Fin n} (hadj : G.Adj x y) :
    ∃ i : Fin gs.length, x ∈ (gs.get i).verts ∧ y ∈ (gs.get i).verts := by
  by_contra hno
  have hce := hgeom.cross_edge x y (G.ne_of_adj hadj) hno
  simp only [hmode, ↓reduceIte] at hce
  exact hce hadj

private theorem walk_exists_crossing {W : Type*} {H : SimpleGraph W} (P : W → Prop)
    {u v : W} (p : H.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : W, a ∈ p.support ∧ b ∈ p.support ∧ H.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hadj q ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hx, hy, hxy, hPx, hPy⟩ := ih hb hv
      exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, hPx, hPy⟩
    · exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem _ q.start_mem_support, hadj, hu, hb⟩

/-- For any connected graph `H` on `Fin k` (`0 < k`), no induced copy of `H` can span multiple
gadgets in `disjoint` mode. -/
theorem noCrossGadgetCopy_disjoint {k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin k)}
    (hconn : H.Connected) (trueTwinMode : Bool) :
    HasNoCrossGadgetCopy H trueTwinMode .disjoint := by
  rw [hasNoCrossGadgetCopy_iff]
  intro n G gs hgeom f
  obtain ⟨i₀, hi₀⟩ := hgeom.cover (f ⟨0, hk⟩)
  refine ⟨i₀, fun x ↦ ?_⟩
  obtain ⟨p⟩ := hconn x ⟨0, hk⟩
  generalize hv₀ : (⟨0, hk⟩ : Fin k) = v₀ at p hi₀
  induction p with
  | nil => exact hi₀
  | @cons a b c hadj _ ih =>
    have hfb : f b ∈ (gs.get i₀).verts := ih hv₀ hi₀
    obtain ⟨i, hfa, hfb'⟩ :=
      exists_shared_gadget_of_adj (by decide) hgeom (f.map_rel_iff.mpr hadj)
    have hieq : i = i₀ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hgeom.disjoint_mode rfl i i₀ hne) hfb' hfb
    exact hieq ▸ hfa

/-- For any connected graph `H` on `Fin 2` (i.e. `P_2`), no induced copy of `H` can span multiple
gadgets in `shareNoEdges` mode. -/
theorem noCrossGadgetCopy_shareNoEdges_of_card_eq_two {H : SimpleGraph (Fin 2)}
    (hconn : H.Connected) (trueTwinMode : Bool) :
    HasNoCrossGadgetCopy H trueTwinMode .shareNoEdges := by
  rw [hasNoCrossGadgetCopy_iff]
  intro n G gs hgeom f
  have h01 : H.Adj 0 1 := by
    obtain ⟨p⟩ := hconn 0 1
    cases p with
    | @cons _ b _ hadj _ =>
      fin_cases b
      · exact (H.loopless.irrefl 0 hadj).elim
      · exact hadj
  obtain ⟨i, h0, h1⟩ := exists_shared_gadget_of_adj (by decide) hgeom (f.map_rel_iff.mpr h01)
  refine ⟨i, fun x ↦ ?_⟩
  fin_cases x
  · exact h0
  · exact h1

/-- For any `2`-vertex-connected graph `H` on `Fin k`, no induced copy of `H` can span multiple
gadgets in `shareNoEdges` mode (key ingredient of Theorem 3). -/
theorem noCrossGadgetCopy_shareNoEdges_of_isVertexConnected_two {k : ℕ}
    {H : SimpleGraph (Fin k)} (h2 : H.IsVertexConnected 2) (trueTwinMode : Bool) :
    HasNoCrossGadgetCopy H trueTwinMode .shareNoEdges := by
  classical
  rw [hasNoCrossGadgetCopy_iff]
  intro n G gs hgeom f
  have hk_card : 3 ≤ k := by
    have h := h2.add_one_le_natCard
    simpa using h
  have hk0 : 0 < k := by omega
  let I : Fin k → Finset (Fin gs.length) :=
    fun x ↦ Finset.univ.filter fun i ↦ f x ∈ (gs.get i).verts
  have hI_ne : ∀ x : Fin k, (I x).Nonempty := fun x ↦ by
    obtain ⟨i, hi⟩ := hgeom.cover (f x)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hI_diam : ∀ x : Fin k, ∀ i ∈ I x, ∀ j ∈ I x, i.1 ≤ j.1 + 1 := by
    intro x i hi j hj
    by_contra hlt
    have hfar : j.1 + 1 < i.1 := by omega
    exact Finset.disjoint_left.mp (hgeom.disjoint_far j i hfar)
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  let hi : Fin k → Fin gs.length := fun x ↦ (I x).max' (hI_ne x)
  have hhi_mem : ∀ x : Fin k, f x ∈ (gs.get (hi x)).verts :=
    fun x ↦ (Finset.mem_filter.mp (Finset.max'_mem (I x) (hI_ne x))).2
  have hhi_max : ∀ x : Fin k, ∀ i : Fin gs.length, f x ∈ (gs.get i).verts → i ≤ hi x :=
    fun x i h ↦ Finset.le_max' (I x) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have himg_ne : (Finset.univ.image hi).Nonempty :=
    ⟨hi ⟨0, hk0⟩, Finset.mem_image_of_mem hi (Finset.mem_univ _)⟩
  set i₀ : Fin gs.length := (Finset.univ.image hi).min' himg_ne
  obtain ⟨a, _, ha_hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
  change hi a = i₀ at ha_hi
  have hi₀_le : ∀ x : Fin k, i₀ ≤ hi x :=
    fun x ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem hi (Finset.mem_univ x))
  by_cases hall : ∀ x : Fin k, f x ∈ (gs.get i₀).verts
  · exact ⟨i₀, hall⟩
  · exfalso
    push Not at hall
    obtain ⟨b, hb_not⟩ := hall
    have hb_gt : ∀ j : Fin gs.length, f b ∈ (gs.get j).verts → i₀.1 < j.1 := by
      intro j hj
      by_contra hle
      have hj_le : j.1 ≤ i₀.1 := by omega
      have hj_ne : j ≠ i₀ := fun h ↦ hb_not (h ▸ hj)
      have hji : j.1 < i₀.1 := Nat.lt_of_le_of_ne hj_le (fun h ↦ hj_ne (Fin.ext h))
      have hdiam := hI_diam b (hi b) (Finset.max'_mem _ _) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hle2 : i₀.1 ≤ (hi b).1 := hi₀_le b
      have hi_eq : hi b = i₀ := Fin.ext (by omega)
      exact hb_not (hi_eq ▸ hhi_mem b)
    have hsucc_lt : i₀.1 + 1 < gs.length := by
      have := hb_gt (hi b) (hhi_mem b)
      have := (hi b).2
      omega
    let i₁ : Fin gs.length := ⟨i₀.1 + 1, hsucc_lt⟩
    let S : Set (Fin k) := {x : Fin k | f x ∈ (gs.get i₀).verts ∧ f x ∈ (gs.get i₁).verts}
    have hS_sub : S.Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      obtain ⟨_, heq1, _, _⟩ := hgeom.share_adj i₀ i₁ rfl (f x₁) hx₁.1 hx₁.2
      obtain ⟨_, heq2, _, _⟩ := hgeom.share_adj i₀ i₁ rfl (f x₂) hx₂.1 hx₂.2
      exact f.injective (heq1.trans heq2.symm)
    have hS_card : S.encard < (2 : ℕ∞) :=
      lt_of_le_of_lt (Set.encard_le_one_iff_subsingleton.mpr hS_sub) (by norm_num)
    have ha_notS : a ∉ S := by
      intro haS
      have hle : i₁ ≤ hi a := hhi_max a i₁ haS.2
      rw [ha_hi] at hle
      exact Nat.not_succ_le_self i₀.1 hle
    have hb_notS : b ∉ S := fun hbS ↦ hb_not hbS.1
    obtain ⟨p, hp⟩ :=
      (isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable a b)) hS_card ha_notS hb_notS
    let P : Fin k → Prop := fun x ↦ ∃ j : Fin gs.length, j.1 ≤ i₀.1 ∧ f x ∈ (gs.get j).verts
    have hPa : P a := ⟨i₀, le_rfl, ha_hi ▸ hhi_mem a⟩
    have hPb : ¬ P b := by
      rintro ⟨j, hj_le, hj_mem⟩
      have := hb_gt j hj_mem
      omega
    obtain ⟨u, w, hu_sup, _, hadj, hPu, hPw⟩ := walk_exists_crossing P p hPa hPb
    obtain ⟨j₁, hj1_le, hfu1⟩ := hPu
    obtain ⟨j₂, hfu2, hfw2⟩ :=
      exists_shared_gadget_of_adj (by decide) hgeom (f.map_rel_iff.mpr hadj)
    have hj2_gt : i₀.1 < j₂.1 := by
      by_contra hle
      exact hPw ⟨j₂, by omega, hfw2⟩
    have hdiam := hI_diam u j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hfu2⟩)
      j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hfu1⟩)
    have hj1_eq : j₁ = i₀ := Fin.ext (by omega)
    have hj2_eq : j₂ = i₁ := Fin.ext (by dsimp only [i₁]; omega)
    exact hp u hu_sup ⟨hj1_eq ▸ hfu1, hj2_eq ▸ hfu2⟩

end DisjointAndShareNoEdges

/-! ### Complete-join cross-gadget exclusion for paths `P_k` (`5 ≤ k`) -/

section ShareCompletePaths

private theorem pathGraph_not_triangle {k : ℕ} {u v w : Fin k}
    (h1 : (pathGraph k).Adj u v) (h2 : (pathGraph k).Adj v w)
    (h3 : (pathGraph k).Adj u w) : False := by
  rw [pathGraph_adj] at h1 h2 h3
  omega

private theorem pathGraph_not_three_neighbors {k : ℕ} {u v₁ v₂ v₃ : Fin k}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha1 : (pathGraph k).Adj u v₁) (ha2 : (pathGraph k).Adj u v₂)
    (ha3 : (pathGraph k).Adj u v₃) : False := by
  rw [pathGraph_adj] at ha1 ha2 ha3
  have hv12 : v₁.1 ≠ v₂.1 := Fin.val_ne_of_ne h12
  have hv13 : v₁.1 ≠ v₃.1 := Fin.val_ne_of_ne h13
  have hv23 : v₂.1 ≠ v₃.1 := Fin.val_ne_of_ne h23
  omega

private theorem pathGraph_not_k22 {k : ℕ} {a₁ a₂ b₁ b₂ : Fin k}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : (pathGraph k).Adj a₁ b₁) (h12 : (pathGraph k).Adj a₁ b₂)
    (h21 : (pathGraph k).Adj a₂ b₁) (h22 : (pathGraph k).Adj a₂ b₂) : False := by
  rw [pathGraph_adj] at h11 h12 h21 h22
  have hva : a₁.1 ≠ a₂.1 := Fin.val_ne_of_ne ha
  have hvb : b₁.1 ≠ b₂.1 := Fin.val_ne_of_ne hb
  omega

private theorem exists_three_of_three_le_card {α : Type*} {S : Finset α}
    (hS : 3 ≤ S.card) :
    ∃ a b c : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 1 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
  have hb' := Finset.mem_erase.mp hb
  have hc' := Finset.mem_erase.mp hc
  exact ⟨a, b, c, ha, hb'.2, hc'.2, hb'.1.symm, hc'.1.symm, hbc⟩

/-- For `H = pathGraph k` with `5 ≤ k`, no induced copy of `H` can span multiple gadgets in
`shareComplete` mode under true-twin blow-ups (key ingredient of Lemma 6). -/
theorem noCrossGadgetCopy_shareComplete_pathGraph {k : ℕ} (hk : 5 ≤ k) :
    HasNoCrossGadgetCopy (pathGraph k) true .shareComplete := by
  classical
  rw [hasNoCrossGadgetCopy_iff]
  intro n G gs hgeom f
  have hk0 : 0 < k := by omega
  let I : Fin k → Finset (Fin gs.length) :=
    fun x ↦ Finset.univ.filter fun i ↦ f x ∈ (gs.get i).verts
  have hI_mem : ∀ x i, i ∈ I x ↔ f x ∈ (gs.get i).verts := fun x i ↦ by
    simp [I]
  have hI_ne : ∀ x : Fin k, (I x).Nonempty := fun x ↦ by
    obtain ⟨i, hi⟩ := hgeom.cover (f x)
    exact ⟨i, (hI_mem x i).mpr hi⟩
  have hI_diam : ∀ x : Fin k, ∀ i ∈ I x, ∀ j ∈ I x, i.1 ≤ j.1 + 1 := by
    intro x i hi j hj
    by_contra hlt
    exact Finset.disjoint_left.mp (hgeom.disjoint_far j i (by omega))
      ((hI_mem x j).mp hj) ((hI_mem x i).mp hi)
  let lo : Fin k → Fin gs.length := fun x ↦ (I x).min' (hI_ne x)
  let hi : Fin k → Fin gs.length := fun x ↦ (I x).max' (hI_ne x)
  have hlo_mem : ∀ x, lo x ∈ I x := fun x ↦ Finset.min'_mem (I x) (hI_ne x)
  have hhi_mem : ∀ x, hi x ∈ I x := fun x ↦ Finset.max'_mem (I x) (hI_ne x)
  have hI_between : ∀ x i, lo x ≤ i → i ≤ hi x → i ∈ I x := by
    intro x i h1 h2
    have hdiam := hI_diam x (hi x) (hhi_mem x) (lo x) (hlo_mem x)
    by_cases h : i.1 = (lo x).1
    · exact (Fin.ext h : i = lo x) ▸ hlo_mem x
    · have : i = hi x :=
        Fin.ext (by have : (lo x).1 ≤ i.1 := h1; have : i.1 ≤ (hi x).1 := h2; omega)
      exact this ▸ hhi_mem x
  have hhi_img_ne : (Finset.univ.image hi).Nonempty :=
    ⟨hi ⟨0, hk0⟩, Finset.mem_image_of_mem hi (Finset.mem_univ _)⟩
  have hlo_img_ne : (Finset.univ.image lo).Nonempty :=
    ⟨lo ⟨0, hk0⟩, Finset.mem_image_of_mem lo (Finset.mem_univ _)⟩
  set xIdx : Fin gs.length := (Finset.univ.image hi).min' hhi_img_ne
  set yIdx : Fin gs.length := (Finset.univ.image lo).max' hlo_img_ne
  obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hhi_img_ne)
  obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ hlo_img_ne)
  change hi a₀ = xIdx at ha₀
  change lo b₀ = yIdx at hb₀
  have hx_le_hi : ∀ v, xIdx ≤ hi v :=
    fun v ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem hi (Finset.mem_univ v))
  have hlo_le_y : ∀ v, lo v ≤ yIdx :=
    fun v ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem lo (Finset.mem_univ v))
  by_cases hxy : yIdx ≤ xIdx
  · refine ⟨xIdx, fun v ↦ (hI_mem v xIdx).mp ?_⟩
    exact hI_between v xIdx ((hlo_le_y v).trans hxy) (hx_le_hi v)
  · exfalso
    have hx_lt_y : xIdx.1 < yIdx.1 := by
      have : ¬ yIdx.1 ≤ xIdx.1 := hxy
      omega
    have hadj_of_disj : ∀ u v : Fin k, u ≠ v →
        (∀ i : Fin gs.length, ¬ (i ∈ I u ∧ i ∈ I v)) → (pathGraph k).Adj u v := by
      intro u v hne hno
      have hce := hgeom.cross_edge (f u) (f v) (f.injective.ne hne) (by
        rintro ⟨i, hu, hv⟩
        exact hno i ⟨(hI_mem u i).mpr hu, (hI_mem v i).mpr hv⟩)
      simp only [↓reduceIte] at hce
      exact f.map_rel_iff.mp hce
    have ha₀b₀_disj : ∀ i : Fin gs.length, ¬ (i ∈ I a₀ ∧ i ∈ I b₀) := by
      rintro i ⟨h1, h2⟩
      have h1' : i.1 ≤ xIdx.1 := by rw [← ha₀]; exact Finset.le_max' _ _ h1
      have h2' : yIdx.1 ≤ i.1 := by rw [← hb₀]; exact Finset.min'_le _ _ h2
      omega
    have ha₀_ne_b₀ : a₀ ≠ b₀ := fun h ↦ ha₀b₀_disj (hi a₀) ⟨hhi_mem a₀, h ▸ hhi_mem a₀⟩
    have ha₀b₀_adj : (pathGraph k).Adj a₀ b₀ := hadj_of_disj a₀ b₀ ha₀_ne_b₀ ha₀b₀_disj
    have hcover_xy : ∀ v : Fin k, xIdx ∈ I v ∨ yIdx ∈ I v := by
      intro v
      by_contra hneither
      push Not at hneither
      obtain ⟨hvx, hvy⟩ := hneither
      have ha₀v_disj : ∀ i : Fin gs.length, ¬ (i ∈ I a₀ ∧ i ∈ I v) := by
        rintro i ⟨h1, h2⟩
        have hi_le_x : i ≤ xIdx := by rw [← ha₀]; exact Finset.le_max' _ _ h1
        have hlo_le_i : lo v ≤ i := Finset.min'_le _ _ h2
        exact hvx (hI_between v xIdx (hlo_le_i.trans hi_le_x) (hx_le_hi v))
      have hb₀v_disj : ∀ i : Fin gs.length, ¬ (i ∈ I b₀ ∧ i ∈ I v) := by
        rintro i ⟨h1, h2⟩
        have hy_le_i : yIdx ≤ i := by rw [← hb₀]; exact Finset.min'_le _ _ h1
        have hi_le_hi : i ≤ hi v := Finset.le_max' _ _ h2
        exact hvy (hI_between v yIdx (hlo_le_y v) (hy_le_i.trans hi_le_hi))
      have ha₀v_ne : a₀ ≠ v := fun h ↦ hvx (h ▸ ha₀ ▸ hhi_mem a₀)
      have hb₀v_ne : b₀ ≠ v := fun h ↦ hvy (h ▸ hb₀ ▸ hlo_mem b₀)
      exact pathGraph_not_triangle ha₀b₀_adj
        (hadj_of_disj b₀ v hb₀v_ne hb₀v_disj)
        (hadj_of_disj a₀ v ha₀v_ne ha₀v_disj)
    let A : Finset (Fin k) := Finset.univ.filter fun v ↦ xIdx ∈ I v ∧ yIdx ∉ I v
    let B : Finset (Fin k) := Finset.univ.filter fun v ↦ yIdx ∈ I v ∧ xIdx ∉ I v
    let C : Finset (Fin k) := Finset.univ.filter fun v ↦ xIdx ∈ I v ∧ yIdx ∈ I v
    have ha₀_memA : a₀ ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀ ▸ hhi_mem a₀, ?_⟩
      intro hy
      have : yIdx.1 ≤ xIdx.1 := by rw [← ha₀]; exact Finset.le_max' _ _ hy
      omega
    have hb₀_memB : b₀ ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀ ▸ hlo_mem b₀, ?_⟩
      intro hx
      have : yIdx.1 ≤ xIdx.1 := by rw [← hb₀]; exact Finset.min'_le _ _ hx
      omega
    have hC_le_one : C.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      have hadj_xy : yIdx.1 = xIdx.1 + 1 := by
        have := hI_diam c₁ yIdx h1.2 xIdx h1.1
        omega
      obtain ⟨_, heq1, _, _⟩ := hgeom.share_adj xIdx yIdx hadj_xy (f c₁)
        ((hI_mem c₁ xIdx).mp h1.1) ((hI_mem c₁ yIdx).mp h1.2)
      obtain ⟨_, heq2, _, _⟩ := hgeom.share_adj xIdx yIdx hadj_xy (f c₂)
        ((hI_mem c₂ xIdx).mp h2.1) ((hI_mem c₂ yIdx).mp h2.2)
      exact f.injective (heq1.trans heq2.symm)
    have hAB_adj : ∀ u ∈ A, ∀ v ∈ B, (pathGraph k).Adj u v := by
      intro u hu v hv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have huv_ne : u ≠ v := fun h ↦ hv'.2 (h ▸ hu'.1)
      by_cases hshare : ∃ j : Fin gs.length, j ∈ I u ∧ j ∈ I v
      · obtain ⟨j, hju, hjv⟩ := hshare
        have hx_lt_j : xIdx.1 < j.1 := by
          by_contra hle
          have hj_le_x : j ≤ xIdx := by change j.1 ≤ xIdx.1; omega
          exact hv'.2 (hI_between v xIdx ((Finset.min'_le _ _ hjv).trans hj_le_x)
            (le_trans (le_of_lt hx_lt_y) (Finset.le_max' _ _ hv'.1)))
        have hj_lt_y : j.1 < yIdx.1 := by
          by_contra hle
          have hy_le_j : yIdx ≤ j := by change yIdx.1 ≤ j.1; omega
          exact hu'.2 (hI_between u yIdx
            (le_trans (Finset.min'_le _ _ hu'.1) (le_of_lt hx_lt_y))
            (hy_le_j.trans (Finset.le_max' _ _ hju)))
        have hj_eq1 : j.1 = xIdx.1 + 1 := by
          have := hI_diam u j hju xIdx hu'.1
          omega
        have hj_eq2 : yIdx.1 = j.1 + 1 := by
          have := hI_diam v yIdx hv'.1 j hjv
          omega
        obtain ⟨hk1, _, _, hcu⟩ := hgeom.share_adj xIdx j hj_eq1 (f u)
          ((hI_mem u xIdx).mp hu'.1) ((hI_mem u j).mp hju)
        obtain ⟨hk2, _, hcv, _⟩ := hgeom.share_adj j yIdx hj_eq2 (f v)
          ((hI_mem v j).mp hjv) ((hI_mem v yIdx).mp hv'.1)
        have hcls_eq : (gs.get j).cls (f u) = (gs.get j).cls (f v) := by
          rw [hcu, hcv]
        have hGadj : G.Adj (f u) (f v) := by
          rw [(isGadgetBlowup_iff ..).mp (hgeom.blowup j) _ ((hI_mem u j).mp hju) _
            ((hI_mem v j).mp hjv)]
          exact ⟨f.injective.ne huv_ne, Or.inr ⟨rfl, hcls_eq⟩⟩
        exact f.map_rel_iff.mp hGadj
      · push Not at hshare
        exact hadj_of_disj u v huv_ne (fun i hi ↦ hshare i hi.1 hi.2)
    have hdisj_AB : Disjoint A B :=
      Finset.disjoint_left.mpr fun v hvA hvB ↦ (Finset.mem_filter.mp hvB).2.2
        (Finset.mem_filter.mp hvA).2.1
    have hdisj_ABC : Disjoint (A ∪ B) C :=
      Finset.disjoint_left.mpr fun v hvAB hvC ↦ by
        have hC := (Finset.mem_filter.mp hvC).2
        rcases Finset.mem_union.mp hvAB with hvA | hvB
        · exact (Finset.mem_filter.mp hvA).2.2 hC.2
        · exact (Finset.mem_filter.mp hvB).2.2 hC.1
    have hunion : A ∪ B ∪ C = Finset.univ := by
      ext v
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hcover_xy v with hx | hy
      · by_cases hy : yIdx ∈ I v
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inl (Or.inl ⟨hx, hy⟩)
      · by_cases hx : xIdx ∈ I v
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inl (Or.inr ⟨hy, hx⟩)
    have hsum : A.card + B.card + C.card = k := by
      have h1 := Finset.card_union_of_disjoint hdisj_ABC
      have h2 := Finset.card_union_of_disjoint hdisj_AB
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, ha₀_memA⟩
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀_memB⟩
    by_cases hB3 : 3 ≤ B.card
    · obtain ⟨v₁, v₂, v₃, hv1, hv2, hv3, h12, h13, h23⟩ := exists_three_of_three_le_card hB3
      exact pathGraph_not_three_neighbors h12 h13 h23
        (hAB_adj a₀ ha₀_memA v₁ hv1) (hAB_adj a₀ ha₀_memA v₂ hv2) (hAB_adj a₀ ha₀_memA v₃ hv3)
    · by_cases hA3 : 3 ≤ A.card
      · obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23⟩ := exists_three_of_three_le_card hA3
        exact pathGraph_not_three_neighbors h12 h13 h23
          (hAB_adj u₁ hu1 b₀ hb₀_memB).symm (hAB_adj u₂ hu2 b₀ hb₀_memB).symm
          (hAB_adj u₃ hu3 b₀ hb₀_memB).symm
      · have hA2 : 1 < A.card := by omega
        have hB2 : 1 < B.card := by omega
        obtain ⟨u₁, hu1, u₂, hu2, hu12⟩ := Finset.one_lt_card.mp hA2
        obtain ⟨v₁, hv1, v₂, hv2, hv12⟩ := Finset.one_lt_card.mp hB2
        exact pathGraph_not_k22 hu12 hv12
          (hAB_adj u₁ hu1 v₁ hv1) (hAB_adj u₁ hu1 v₂ hv2)
          (hAB_adj u₂ hu2 v₁ hv1) (hAB_adj u₂ hu2 v₂ hv2)

end ShareCompletePaths

/-! ### Lemma 5: Untrusted-to-Trusted Expansion -/

section UntrustedToTrusted

/-- **Lemma 5:** Let `H` be a connected graph with `1 < |H|`. Given any
online graph `G` on `Fin n` and advice `u : Fin n → Bool` such that `adviceSet u` hits every
induced copy of `H` in `G`, there exists an extension `G'` on `n' = n + 2 |adviceSet u| (|H| - 1)`
vertices with advice `u'` such that:
1. `prefixGraph G' hn = G`,
2. `u'` agrees with `u` on the first `n` vertices and is `false` on all newly added vertices,
3. `u'` is the unique correct advice for `G'`,
4. `optCost H G' = (adviceSet u).card`, and
5. every `H`-hitting set `S'` of `G'` satisfies
   `(restrictFinset hn S').card + 2 * (adviceSet u \ restrictFinset hn S').card ≤ S'.card`. -/
theorem exists_expansion_unique_correct_advice {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 1 < Fintype.card W) {n : ℕ} (G : SimpleGraph (Fin n))
    (u : Fin n → Bool) (hhit : IsHittingSet H G (adviceSet u)) :
    ∃ (n' : ℕ) (hn : n ≤ n') (G' : SimpleGraph (Fin n')) (u' : Fin n' → Bool),
      n' = n + 2 * (adviceSet u).card * (Fintype.card W - 1) ∧
      prefixGraph G' hn = G ∧
      (∀ v : Fin n, u' (Fin.castLE hn v) = u v) ∧
      (∀ v : Fin n', n ≤ v.1 → u' v = false) ∧
      IsCorrectAdvice H G' u' ∧
      (∀ u'' : Fin n' → Bool, IsCorrectAdvice H G' u'' → u'' = u') ∧
      optCost H G' = (adviceSet u).card ∧
      (∀ S' : Finset (Fin n'), IsHittingSet H G' S' →
        (restrictFinset hn S').card + 2 * (adviceSet u \ restrictFinset hn S').card ≤ S'.card) := by
  classical
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let w₀ : W := Classical.arbitrary W
  let A : Finset (Fin n) := adviceSet u
  let Extra := {v : Fin n // v ∈ A} × Bool × {w : W // w ≠ w₀}
  let m : ℕ := Fintype.card Extra
  have hcard_other : Fintype.card {w : W // w ≠ w₀} = Fintype.card W - 1 := by
    have h1 : Fintype.card {w : W // w = w₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨w₀, rfl⟩, fun ⟨w, hw⟩ ↦ Subtype.ext hw⟩
    rw [Fintype.card_subtype_compl (fun w : W ↦ w = w₀), h1]
  have hm_eq : m = 2 * A.card * (Fintype.card W - 1) := by
    simp only [m, Extra, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hcard_other]
    ring
  let eExtra : Extra ≃ Fin m := Fintype.equivFin Extra
  let e : Fin n ⊕ Extra ≃ Fin (n + m) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) eExtra).trans finSumFinEquiv
  have hn : n ≤ n + m := Nat.le_add_right n m
  have he_inl : ∀ v : Fin n, e (Sum.inl v) = Fin.castLE hn v := fun v ↦ by
    apply Fin.ext
    simp [e]
  have he_inr_ge : ∀ x : Extra, n ≤ (e (Sum.inr x)).1 := fun x ↦ by
    simp [e]
  let G₀ : SimpleGraph (Fin n ⊕ Extra) :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl v₁, Sum.inl v₂ => G.Adj v₁ v₂
        | Sum.inl v, Sum.inr (a, _, w) => v = a.1 ∧ H.Adj w₀ w.1
        | Sum.inr (a, _, w), Sum.inl v => v = a.1 ∧ H.Adj w.1 w₀
        | Sum.inr (a₁, b₁, w₁), Sum.inr (a₂, b₂, w₂) =>
            a₁ = a₂ ∧ b₁ = b₂ ∧ H.Adj w₁.1 w₂.1
      symm := ⟨by
        rintro (v₁ | ⟨a₁, b₁, w₁⟩) (v₂ | ⟨a₂, b₂, w₂⟩) h
        · exact h.symm
        · exact ⟨h.1, h.2.symm⟩
        · exact ⟨h.1, h.2.symm⟩
        · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
      loopless := ⟨by
        rintro (v | ⟨a, b, w⟩) h
        · exact G.loopless.irrefl v h
        · exact H.loopless.irrefl w.1 h.2.2⟩ }
  let G' : SimpleGraph (Fin (n + m)) := G₀.comap e.symm
  let u' : Fin (n + m) → Bool := fun v ↦
    match e.symm v with
    | Sum.inl w => u w
    | Sum.inr _ => false
  have hu'_castLE : ∀ v : Fin n, u' (Fin.castLE hn v) = u v := fun v ↦ by
    rw [← he_inl v]
    simp [u']
  have hu'_ge : ∀ v : Fin (n + m), n ≤ v.1 → u' v = false := by
    intro v hv
    cases h : e.symm v with
    | inl w =>
      have hv' : v = Fin.castLE hn w := by
        rw [← he_inl w, ← h, Equiv.apply_symm_apply]
      have : v.1 < n := by rw [hv']; exact w.2
      omega
    | inr x =>
      simp [u', h]
  have hprefix : prefixGraph G' hn = G := by
    ext v₁ v₂
    rw [prefixGraph_adj, ← he_inl v₁, ← he_inl v₂]
    simp [G', G₀]
  have hadvice_u' : adviceSet u' = A.map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩ := by
    ext v
    rw [mem_adviceSet, Finset.mem_map]
    constructor
    · intro hv
      have hlt : v.1 < n := by
        by_contra hge
        have := hu'_ge v (by omega)
        rw [hv] at this
        exact Bool.false_ne_true this.symm
      let w : Fin n := ⟨v.1, hlt⟩
      have hwv : Fin.castLE hn w = v := Fin.ext rfl
      refine ⟨w, (mem_adviceSet u w).mpr ?_, hwv⟩
      rw [← hu'_castLE w, hwv]
      exact hv
    · rintro ⟨w, hw, rfl⟩
      simp only [Function.Embedding.coeFn_mk]
      rw [hu'_castLE w]
      exact (mem_adviceSet u w).mp hw
  have hcard_u' : (adviceSet u').card = A.card := by
    rw [hadvice_u', Finset.card_map]
  -- Define the `2 * |A|` pendant copies of `H` in `G'`.
  let copy : {v : Fin n // v ∈ A} → Bool → H ↪g G' := fun a b ↦
    { toFun := fun w ↦
        if hw : w = w₀ then Fin.castLE hn a.1 else e (Sum.inr (a, b, ⟨w, hw⟩))
      inj' := by
        intro w₁ w₂ heq
        by_cases h1 : w₁ = w₀ <;> by_cases h2 : w₂ = w₀
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceDIte, ← he_inl] at heq
          exact nomatch e.injective heq
        · simp only [h1, h2, ↓reduceDIte, ← he_inl] at heq
          exact nomatch e.injective heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hpair := Sum.inr.inj (e.injective heq)
          exact congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj hpair).2).2
      map_rel_iff' := by
        intro w₁ w₂
        by_cases h1 : w₁ = w₀ <;> by_cases h2 : w₂ = w₀
        · subst h1; subst h2; simp [G', G₀, ← he_inl]
        · subst h1; simp [h2, G', G₀, ← he_inl]
        · subst h2; simp [h1, G', G₀, ← he_inl]
        · simp [h1, h2, G', G₀] }
  -- Step 1: Every hitting set `S'` of `G'` satisfies the 2-copy lower bound.
  have hS'_bound : ∀ S' : Finset (Fin (n + m)), IsHittingSet H G' S' →
      (restrictFinset hn S').card + 2 * (A \ restrictFinset hn S').card ≤ S'.card := by
    intro S' hS'
    let S_old : Finset (Fin (n + m)) := S'.filter fun v ↦ v.1 < n
    let S_new : Finset (Fin (n + m)) := S'.filter fun v ↦ ¬ v.1 < n
    have hsplit : S_old.card + S_new.card = S'.card :=
      Finset.card_filter_add_card_filter_not (fun v : Fin (n + m) ↦ v.1 < n)
    have hS_old_card : S_old.card = (restrictFinset hn S').card := by
      have hmap : S_old = (restrictFinset hn S').map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩ := by
        ext v
        simp only [S_old, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hv, hlt⟩
          refine ⟨⟨v.1, hlt⟩, (mem_restrictFinset hn S' ⟨v.1, hlt⟩).mpr ?_, Fin.ext rfl⟩
          exact hv
        · rintro ⟨w, hw, rfl⟩
          exact ⟨(mem_restrictFinset hn S' w).mp hw, w.2⟩
      rw [hmap, Finset.card_map]
    let Miss := {v : Fin n // v ∈ A \ restrictFinset hn S'} × Bool
    have hpick : ∀ p : Miss, ∃ w : {w : W // w ≠ w₀},
        e (Sum.inr (⟨p.1.1, (Finset.mem_sdiff.mp p.1.2).1⟩, p.2, w)) ∈ S_new := by
      intro p
      let a : {v : Fin n // v ∈ A} := ⟨p.1.1, (Finset.mem_sdiff.mp p.1.2).1⟩
      obtain ⟨w, hwS⟩ := (isHittingSet_iff_forall_embedding H G' S').mp hS' (copy a p.2)
      by_cases hw0 : w = w₀
      · exfalso
        have hv : copy a p.2 w = Fin.castLE hn a.1 := by simp [copy, hw0]
        rw [hv] at hwS
        exact (Finset.mem_sdiff.mp p.1.2).2 ((mem_restrictFinset hn S' a.1).mpr hwS)
      · refine ⟨⟨w, hw0⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · simpa [copy, hw0] using hwS
        · have := he_inr_ge (a, p.2, ⟨w, hw0⟩)
          dsimp only [a] at this
          omega
    let g : Miss → Fin (n + m) := fun p ↦
      e (Sum.inr (⟨p.1.1, (Finset.mem_sdiff.mp p.1.2).1⟩, p.2, Classical.choose (hpick p)))
    have hg_inj : Function.Injective g := by
      intro p₁ p₂ heq
      have hpair := Sum.inr.inj (e.injective heq)
      have ha_eq : p₁.1.1 = p₂.1.1 :=
        congrArg (Subtype.val : {v : Fin n // v ∈ A} → Fin n) (Prod.mk.inj hpair).1
      have hb_eq : p₁.2 = p₂.2 := (Prod.mk.inj (Prod.mk.inj hpair).2).1
      exact Prod.ext (Subtype.ext ha_eq) hb_eq
    have hS_new_ge : 2 * (A \ restrictFinset hn S').card ≤ S_new.card := by
      calc 2 * (A \ restrictFinset hn S').card
          = (Finset.univ : Finset Miss).card := by
              simp only [Finset.card_univ, Miss, Fintype.card_prod, Fintype.card_coe,
                Fintype.card_bool]
              ring
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ S_new.card := Finset.card_le_card (by
            intro v hv
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
            exact Classical.choose_spec (hpick p))
    omega
  -- Step 2: `adviceSet u'` is an `H`-hitting set of `G'`.
  have hhit_u' : IsHittingSet H G' (adviceSet u') := by
    rw [isHittingSet_iff_forall_embedding]
    intro f
    by_contra hno
    push Not at hno
    by_cases hex_new : ∃ x : W, ∃ a b w, f x = e (Sum.inr (a, b, w))
    · obtain ⟨x₀, a, b, w, hx₀⟩ := hex_new
      have hall_in_block : ∀ y : W, ∃ w' : {w : W // w ≠ w₀}, f y = e (Sum.inr (a, b, w')) := by
        intro y
        obtain ⟨p⟩ := hconn y x₀
        induction p with
        | nil => exact ⟨w, hx₀⟩
        | @cons c d _ hadj _ ih =>
          obtain ⟨wd, hfd⟩ := ih hx₀
          have hGadj : G'.Adj (f c) (f d) := f.map_rel_iff.mpr hadj
          rw [hfd] at hGadj
          cases hc : e.symm (f c) with
          | inl v =>
            have hfc : f c = Fin.castLE hn v := by
              rw [← he_inl v, ← hc, Equiv.apply_symm_apply]
            have hadj0 : G₀.Adj (Sum.inl v) (Sum.inr (a, b, wd)) := by
              simpa [G', hc] using hGadj
            have hva : v = a.1 := hadj0.1
            have hmem : f c ∈ adviceSet u' := by
              rw [hfc, hva, hadvice_u']
              exact Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩
            exact (hno c hmem).elim
          | inr x =>
            obtain ⟨a', b', wc⟩ := x
            have hadj0 : G₀.Adj (Sum.inr (a', b', wc)) (Sum.inr (a, b, wd)) := by
              simpa [G', hc] using hGadj
            obtain ⟨rfl, rfl, _⟩ := hadj0
            refine ⟨wc, ?_⟩
            rw [← hc, Equiv.apply_symm_apply]
      let φ : W → {w : W // w ≠ w₀} := fun y ↦ Classical.choose (hall_in_block y)
      have hφ_inj : Function.Injective φ := by
        intro y₁ y₂ heq
        have h1 := Classical.choose_spec (hall_in_block y₁)
        have h2 := Classical.choose_spec (hall_in_block y₂)
        change f y₁ = e (Sum.inr (a, b, φ y₁)) at h1
        change f y₂ = e (Sum.inr (a, b, φ y₂)) at h2
        exact f.injective (by rw [h1, h2, heq])
      have hle := Fintype.card_le_of_injective φ hφ_inj
      rw [hcard_other] at hle
      omega
    · push Not at hex_new
      have hall_old : ∀ x : W, ∃ v : Fin n, f x = Fin.castLE hn v := by
        intro x
        cases h : e.symm (f x) with
        | inl v => exact ⟨v, by rw [← he_inl v, ← h, Equiv.apply_symm_apply]⟩
        | inr y =>
          obtain ⟨a, b, w⟩ := y
          exact (hex_new x a b w (by rw [← h, Equiv.apply_symm_apply])).elim
      let gFun : W → Fin n := fun x ↦ Classical.choose (hall_old x)
      have hg_spec : ∀ x : W, f x = Fin.castLE hn (gFun x) :=
        fun x ↦ Classical.choose_spec (hall_old x)
      let fOld : H ↪g G :=
        { toFun := gFun
          inj' := fun x₁ x₂ heq ↦
            f.injective (by rw [hg_spec x₁, hg_spec x₂, heq])
          map_rel_iff' := by
            intro x₁ x₂
            change G.Adj (gFun x₁) (gFun x₂) ↔ H.Adj x₁ x₂
            rw [← hprefix, prefixGraph_adj, ← hg_spec x₁, ← hg_spec x₂]
            exact f.map_rel_iff }
      obtain ⟨x, hx⟩ := (isHittingSet_iff_forall_embedding H G A).mp hhit fOld
      have hmem : f x ∈ adviceSet u' := by
        rw [hg_spec x, hadvice_u']
        exact Finset.mem_map.mpr ⟨gFun x, hx, rfl⟩
      exact hno x hmem
  -- Step 3: `optCost H G' = A.card` and uniqueness of optimal solution.
  have hopt_ge : A.card ≤ optCost H G' := by
    obtain ⟨S', hS'_opt⟩ := exists_isOptimalSolution H G'
    obtain ⟨hS'_hit, hS'_card⟩ := (isOptimalSolution_iff H G' S').mp hS'_opt
    have hbd := hS'_bound S' hS'_hit
    have hsplitA := Finset.card_sdiff_add_card_inter A (restrictFinset hn S')
    have hinter : (A ∩ restrictFinset hn S').card ≤ (restrictFinset hn S').card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hopt_le : optCost H G' ≤ A.card := by
    rw [← hcard_u']
    exact optCost_le_of_isHittingSet hhit_u'
  have hopt_eq : optCost H G' = A.card := by omega
  have hcorr_u' : IsCorrectAdvice H G' u' := by
    rw [isCorrectAdvice_iff, isOptimalSolution_iff]
    exact ⟨hhit_u', hcard_u'.trans hopt_eq.symm⟩
  have huniq : ∀ u'' : Fin (n + m) → Bool, IsCorrectAdvice H G' u'' → u'' = u' := by
    intro u'' hu''
    obtain ⟨hS_hit, hS_card⟩ := (isOptimalSolution_iff ..).mp ((isCorrectAdvice_iff ..).mp hu'')
    have hbd := hS'_bound (adviceSet u'') hS_hit
    have hsplitA := Finset.card_sdiff_add_card_inter A (restrictFinset hn (adviceSet u''))
    have hinter : (A ∩ restrictFinset hn (adviceSet u'')).card ≤
        (restrictFinset hn (adviceSet u'')).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hsdiff0 : (A \ restrictFinset hn (adviceSet u'')).card = 0 := by omega
    have hsubA : A ⊆ restrictFinset hn (adviceSet u'') :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff0)
    have hsub : adviceSet u' ⊆ adviceSet u'' := by
      intro v hv
      rw [hadvice_u', Finset.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact (mem_restrictFinset hn (adviceSet u'') w).mp (hsubA hw)
    have hset_eq : adviceSet u' = adviceSet u'' :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    funext v
    have hiff : u'' v = true ↔ u' v = true := by
      rw [← mem_adviceSet, ← mem_adviceSet, hset_eq]
    cases h1 : u'' v <;> cases h2 : u' v <;> simp_all
  exact ⟨n + m, hn, G', u', by rw [hm_eq], hprefix, hu'_castLE, hu'_ge, hcorr_u', huniq,
    hopt_eq, hS'_bound⟩

/-- Quantitative corollary of Lemma 5 for any online prediction algorithm `alg`: on the expanded
graph `(G', u')`, `alg` makes at least `alg.cost G u + (adviceSet u \ alg.run G u).card`
deletions. -/
theorem alg_cost_ge_of_expansion {W : Type*} {H : SimpleGraph W}
    (alg : OnlinePredictionAlg H) {n n' : ℕ} {hn : n ≤ n'}
    {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin n')}
    {u : Fin n → Bool} {u' : Fin n' → Bool}
    (hprefix : prefixGraph G' hn = G) (hu : ∀ v : Fin n, u' (Fin.castLE hn v) = u v)
    (hbound : ∀ S' : Finset (Fin n'), IsHittingSet H G' S' →
      (restrictFinset hn S').card + 2 * (adviceSet u \ restrictFinset hn S').card ≤ S'.card) :
    alg.cost G u + (adviceSet u \ alg.run G u).card ≤ alg.cost G' u' := by
  classical
  have hcomp : u' ∘ Fin.castLE hn = u := funext hu
  have hsub : alg.run G u ⊆ restrictFinset hn (alg.run G' u') := by
    intro v hv
    rw [mem_restrictFinset]
    have hmono := alg.mono hn G' u' v
    rw [hprefix, hcomp] at hmono
    exact hmono hv
  have h1 : (alg.run G u).card + (adviceSet u \ alg.run G u).card =
      (alg.run G u ∪ adviceSet u).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have h2 : (restrictFinset hn (alg.run G' u')).card +
      (adviceSet u \ restrictFinset hn (alg.run G' u')).card =
      (restrictFinset hn (alg.run G' u') ∪ adviceSet u).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have h3 : (alg.run G u ∪ adviceSet u).card ≤
      (restrictFinset hn (alg.run G' u') ∪ adviceSet u).card :=
    Finset.card_le_card (Finset.union_subset_union hsub Finset.Subset.rfl)
  have h4 := hbound (alg.run G' u') (alg.isHittingSet G' u')
  rw [OnlinePredictionAlg.cost_eq, OnlinePredictionAlg.cost_eq]
  omega

end UntrustedToTrusted

end Papers.arxiv_2501_14537
