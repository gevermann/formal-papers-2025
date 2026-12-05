module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23121.DSTGraph

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colorful-Layer and Connectivity Helpers for Directed Spanning Tree (`arXiv:2512.23121`)

This module proves strengthened Claim 6.3 (`dst_rect_colorful_strong`), the pure-`Finset` 2-layer
`(3/4)` survival bound (`card_surviving_layer_pair_le`, `card_tuples_avoiding_nonadj`), and the
undirected connectivity criterion `mul_mem_twoCyclePerms_of_connected` for `DST.lean`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat Cslib.Algorithms.Lean.Arborescence

/-! ### Strengthened Claim 6.3 (`clm:dst_rect_colorful`) -/

/-- A rectangle `g * h ⊆ dstPoly (dstGraph n k)` covers a nice cycle `d : NiceCycleData n k` iff
some monomial of `g * h` encodes a nice Hamiltonian path obtained by deleting one `E_0`-arc of
`niceCyclePerm hn d` (`st.tex:90`). -/
@[expose] def CoversNiceCycle {n k : ℕ} (hn : 2 ≤ n)
    (g h : TropicalPoly (DSTVertex n k × DSTVertex n k)) (d : NiceCycleData n k) : Prop :=
  ∃ r : Fin (2 * k), r ∉ d.H₀ ∧
    finsetMonomial ((permEdgeSet (niceCyclePerm hn d)).erase
      ((⟨0, by omega⟩, r), (⟨0, by omega⟩, d.ρL r))) ∈ TropicalPoly.mul g h

lemma coversNiceCycle_comm {n k : ℕ} (hn : 2 ≤ n)
    (g h : TropicalPoly (DSTVertex n k × DSTVertex n k)) (d : NiceCycleData n k) :
    CoversNiceCycle hn h g d ↔ CoversNiceCycle hn g h d := by
  simp only [CoversNiceCycle, TropicalPoly.mul_comm]

lemma dst_rect_disjoint_support {n k : ℕ}
    {g h : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dstPoly (dstGraph n k)) :
    Disjoint g.support h.support := by
  rw [Finset.disjoint_left]
  intro e hg hh
  obtain ⟨a, ha, hea⟩ := TropicalPoly.mem_support.mp hg
  obtain ⟨b, hb, heb⟩ := TropicalPoly.mem_support.mp hh
  have hml := isMultilinearMonomial_iff.mp
    (TropicalPoly.isMultilinear_iff.mp (dstPoly_isMultilinear _) _
      (hsub (TropicalPoly.add_mem_mul ha hb))) e
  have h1 : 1 ≤ a e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hea)
  have h2 : 1 ≤ b e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp heb)
  simp only [Finsupp.add_apply] at hml; omega

lemma dst_rect_same_head {n k : ℕ}
    {g h : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dstPoly (dstGraph n k))
    {u w v : DSTVertex n k} (h1 : (u, v) ∈ g.support) (h2 : (w, v) ∈ h.support) : False := by
  obtain ⟨a, ha, hea⟩ := TropicalPoly.mem_support.mp h1
  obtain ⟨b, hb, heb⟩ := TropicalPoly.mem_support.mp h2
  obtain ⟨r, p, _, heq⟩ := mem_dstPoly.mp (hsub (TropicalPoly.add_mem_mul ha hb))
  have hmem : ∀ e, e ∈ a.support ∨ e ∈ b.support → e ∈ outTreeEdgeSet r p := by
    intro e he
    have hsup : (a + b).support = a.support ∪ b.support := by
      ext x; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
    rw [← support_finsetMonomial (outTreeEdgeSet r p), ← heq, hsup, Finset.mem_union]; exact he
  have huw : u = w :=
    outTreeEdgeSet_inDeg_le_one (hmem _ (Or.inl hea)) (hmem _ (Or.inr heb))
  subst huw
  exact Finset.disjoint_left.mp (dst_rect_disjoint_support hsub) h1 h2

lemma dst_rect_anti_parallel {n k : ℕ}
    {g h : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dstPoly (dstGraph n k))
    {u v : DSTVertex n k} (h1 : (u, v) ∈ g.support) (h2 : (v, u) ∈ h.support) : False := by
  obtain ⟨a, ha, hea⟩ := TropicalPoly.mem_support.mp h1
  obtain ⟨b, hb, heb⟩ := TropicalPoly.mem_support.mp h2
  obtain ⟨r, p, hp, heq⟩ := mem_dstPoly.mp (hsub (TropicalPoly.add_mem_mul ha hb))
  have hmem : ∀ e, e ∈ a.support ∨ e ∈ b.support → e ∈ outTreeEdgeSet r p := by
    intro e he
    have hsup : (a + b).support = a.support ∪ b.support := by
      ext x; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]; omega
    rw [← support_finsetMonomial (outTreeEdgeSet r p), ← heq, hsup, Finset.mem_union]; exact he
  exact outTreeEdgeSet_no_twoCycle hp (hmem _ (Or.inl hea)) (hmem _ (Or.inr heb))

/-- Strengthened Claim 6.3 (`clm:dst_rect_colorful`): in any non-monochromatic layer `i` of a
rectangle `g * h ⊆ dstPoly (dstGraph n k)`, either some vertex `u* ∈ V_i` or some vertex
`w* ∈ V_{i+1}` has at least `k` forbidden incident directed arcs in `E_i` (counting both
directions `(u, w)` and `(w, u)`). -/
theorem dst_rect_colorful_strong {n k : ℕ} (hk : 1 ≤ k)
    {g h : TropicalPoly (DSTVertex n k × DSTVertex n k)}
    (hsub : TropicalPoly.mul g h ⊆ dstPoly (dstGraph n k)) (i : Fin (n - 1))
    (hg_nm : ¬ Disjoint (dstLayerEdges n k i) g.support)
    (hh_nm : ¬ Disjoint (dstLayerEdges n k i) h.support) :
    let c₁ : Fin n := ⟨i.val, by omega⟩
    let c₂ : Fin n := ⟨i.val + 1, by omega⟩
    let forbid (e : DSTVertex n k × DSTVertex n k) : Prop := e ∉ g.support ∧ e ∉ h.support
    (∃ u : Fin (2 * k),
      k ≤ (Finset.univ.filter fun w : Fin (2 * k) => forbid ((c₁, u), (c₂, w))).card +
          (Finset.univ.filter fun w : Fin (2 * k) => forbid ((c₂, w), (c₁, u))).card) ∨
    (∃ w : Fin (2 * k),
      k ≤ (Finset.univ.filter fun u : Fin (2 * k) => forbid ((c₁, u), (c₂, w))).card +
          (Finset.univ.filter fun u : Fin (2 * k) => forbid ((c₂, w), (c₁, u))).card) := by
  classical
  intro c₁ c₂ forbid
  let Ug : Finset (Fin (2 * k)) := Finset.univ.filter fun u =>
    ∃ w : Fin (2 * k), ((c₂, w), (c₁, u)) ∈ g.support
  let Uh : Finset (Fin (2 * k)) := Finset.univ.filter fun u =>
    ∃ w : Fin (2 * k), ((c₂, w), (c₁, u)) ∈ h.support
  let Wg : Finset (Fin (2 * k)) := Finset.univ.filter fun w =>
    ∃ u : Fin (2 * k), ((c₁, u), (c₂, w)) ∈ g.support
  let Wh : Finset (Fin (2 * k)) := Finset.univ.filter fun w =>
    ∃ u : Fin (2 * k), ((c₁, u), (c₂, w)) ∈ h.support
  have hU_disj : Disjoint Ug Uh := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨w₁, hw₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨w₂, hw₂⟩ := (Finset.mem_filter.mp h2).2
    exact dst_rect_same_head hsub hw₁ hw₂
  have hW_disj : Disjoint Wg Wh := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨u₁, hu₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨u₂, hu₂⟩ := (Finset.mem_filter.mp h2).2
    exact dst_rect_same_head hsub hu₁ hu₂
  -- If some `u ∉ Ug ∪ Uh`, all `2k` incoming arcs `(w, u)` are forbidden!
  by_cases hU0 : ∃ u : Fin (2 * k), u ∉ Ug ∧ u ∉ Uh
  · obtain ⟨u, hu1, hu2⟩ := hU0
    left; refine ⟨u, ?_⟩
    have hall : (Finset.univ.filter fun w : Fin (2 * k) => forbid ((c₂, w), (c₁, u))) =
      Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, forbid]
      exact ⟨fun hg => hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hg⟩),
             fun hh => hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hh⟩)⟩
    rw [hall, Finset.card_univ, Fintype.card_fin]; omega
  -- If some `w ∉ Wg ∪ Wh`, all `2k` incoming arcs `(u, w)` are forbidden!
  by_cases hW0 : ∃ w : Fin (2 * k), w ∉ Wg ∧ w ∉ Wh
  · obtain ⟨w, hw1, hw2⟩ := hW0
    right; refine ⟨w, ?_⟩
    have hall : (Finset.univ.filter fun u : Fin (2 * k) => forbid ((c₁, u), (c₂, w))) =
      Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, forbid]
      exact ⟨fun hg => hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hg⟩),
             fun hh => hw2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hh⟩)⟩
    rw [hall, Finset.card_univ, Fintype.card_fin]; omega
  -- Otherwise `Ug ∪ Uh = univ` and `Wg ∪ Wh = univ`!
  push Not at hU0 hW0
  have hU_sum : Ug.card + Uh.card = 2 * k := by
    rw [← Finset.card_union_of_disjoint hU_disj]
    have hun : Ug ∪ Uh = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h : u ∈ Ug
      · exact Or.inl h
      · exact Or.inr (hU0 u h)
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hW_sum : Wg.card + Wh.card = 2 * k := by
    rw [← Finset.card_union_of_disjoint hW_disj]
    have hun : Wg ∪ Wh = Finset.univ := by
      ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h : w ∈ Wg
      · exact Or.inl h
      · exact Or.inr (hW0 w h)
    rw [hun, Finset.card_univ, Fintype.card_fin]
  -- Key pair property: for `(u, w) ∈ Ug × Wh` (or `Uh × Wg`), at least one of `(u, w)` or `(w, u)`
  -- is forbidden!
  have hpair_gh : ∀ u ∈ Ug, ∀ w ∈ Wh, forbid ((c₁, u), (c₂, w)) ∨ forbid ((c₂, w), (c₁, u)) := by
    intro u hu w hw
    obtain ⟨w', hw'⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨u', hu'⟩ := (Finset.mem_filter.mp hw).2
    by_cases h1 : ((c₁, u), (c₂, w)) ∈ h.support
    · right
      exact ⟨fun hg => dst_rect_anti_parallel hsub hg h1,
             fun hh => dst_rect_same_head hsub hw' hh⟩
    · left
      exact ⟨fun hg => dst_rect_same_head hsub hg hu', h1⟩
  have hpair_hg : ∀ u ∈ Uh, ∀ w ∈ Wg, forbid ((c₁, u), (c₂, w)) ∨ forbid ((c₂, w), (c₁, u)) := by
    intro u hu w hw
    obtain ⟨w', hw'⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨u', hu'⟩ := (Finset.mem_filter.mp hw).2
    by_cases h1 : ((c₁, u), (c₂, w)) ∈ g.support
    · right
      exact ⟨fun hg => dst_rect_same_head hsub hg hw',
             fun hh => dst_rect_anti_parallel hsub h1 hh⟩
    · left
      exact ⟨h1, fun hh => dst_rect_same_head hsub hu' hh⟩
  -- Helper: covering a Finset `S` by two filtered sets gives `S.card ≤ F1.card + F2.card`!
  have hcov_u : ∀ (u : Fin (2 * k)) (S : Finset (Fin (2 * k))),
      (∀ w ∈ S, forbid ((c₁, u), (c₂, w)) ∨ forbid ((c₂, w), (c₁, u))) →
      S.card ≤ (Finset.univ.filter fun w : Fin (2 * k) => forbid ((c₁, u), (c₂, w))).card +
               (Finset.univ.filter fun w : Fin (2 * k) => forbid ((c₂, w), (c₁, u))).card := by
    intro u S hS
    have hsubS : S ⊆ (Finset.univ.filter fun w => forbid ((c₁, u), (c₂, w))) ∪
        (Finset.univ.filter fun w => forbid ((c₂, w), (c₁, u))) := by
      intro w hw; simp [hS w hw]
    exact (Finset.card_le_card hsubS).trans (Finset.card_union_le _ _)
  have hcov_w : ∀ (w : Fin (2 * k)) (S : Finset (Fin (2 * k))),
      (∀ u ∈ S, forbid ((c₁, u), (c₂, w)) ∨ forbid ((c₂, w), (c₁, u))) →
      S.card ≤ (Finset.univ.filter fun u : Fin (2 * k) => forbid ((c₁, u), (c₂, w))).card +
               (Finset.univ.filter fun u : Fin (2 * k) => forbid ((c₂, w), (c₁, u))).card := by
    intro w S hS
    have hsubS : S ⊆ (Finset.univ.filter fun u => forbid ((c₁, u), (c₂, w))) ∪
        (Finset.univ.filter fun u => forbid ((c₂, w), (c₁, u))) := by
      intro u hu; simp [hS u hu]
    exact (Finset.card_le_card hsubS).trans (Finset.card_union_le _ _)
  -- Non-monochromaticity implies `(Ug ∪ Wg)` nonempty and `(Uh ∪ Wh)` nonempty!
  have hg_ne : Ug.Nonempty ∨ Wg.Nonempty := by
    rw [Finset.not_disjoint_iff] at hg_nm
    obtain ⟨e, heL, heg⟩ := hg_nm
    rcases (mem_dstLayerEdges_iff i e).mp heL with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨e.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2, ?_⟩⟩
      have heq : ((c₁, e.1.2), (c₂, e.2.2)) = e :=
        Prod.ext (Prod.ext (Fin.ext h1.symm) rfl) (Prod.ext (Fin.ext h2.symm) rfl)
      rwa [heq]
    · left
      refine ⟨e.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2, ?_⟩⟩
      have heq : ((c₂, e.1.2), (c₁, e.2.2)) = e :=
        Prod.ext (Prod.ext (Fin.ext h1.symm) rfl) (Prod.ext (Fin.ext h2.symm) rfl)
      rwa [heq]
  have hh_ne : Uh.Nonempty ∨ Wh.Nonempty := by
    rw [Finset.not_disjoint_iff] at hh_nm
    obtain ⟨e, heL, heh⟩ := hh_nm
    rcases (mem_dstLayerEdges_iff i e).mp heL with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨e.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2, ?_⟩⟩
      have heq : ((c₁, e.1.2), (c₂, e.2.2)) = e :=
        Prod.ext (Prod.ext (Fin.ext h1.symm) rfl) (Prod.ext (Fin.ext h2.symm) rfl)
      rwa [heq]
    · left
      refine ⟨e.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2, ?_⟩⟩
      have heq : ((c₂, e.1.2), (c₁, e.2.2)) = e :=
        Prod.ext (Prod.ext (Fin.ext h1.symm) rfl) (Prod.ext (Fin.ext h2.symm) rfl)
      rwa [heq]
  by_cases ha : k ≤ Ug.card
  · by_cases hWh : Wh.Nonempty
    · obtain ⟨w, hw⟩ := hWh
      right; exact ⟨w, ha.trans (hcov_w w Ug fun u hu => hpair_gh u hu w hw)⟩
    · have hWh0 : Wh.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hWh)
      have hUh : Uh.Nonempty := hh_ne.resolve_right hWh
      obtain ⟨u, hu⟩ := hUh
      left; exact ⟨u, (by omega : k ≤ Wg.card).trans (hcov_u u Wg fun w hw => hpair_hg u hu w hw)⟩
  · have hUh_ge : k ≤ Uh.card := by omega
    by_cases hWg : Wg.Nonempty
    · obtain ⟨w, hw⟩ := hWg
      right; exact ⟨w, hUh_ge.trans (hcov_w w Uh fun u hu => hpair_hg u hu w hw)⟩
    · have hWg0 : Wg.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hWg)
      have hUg : Ug.Nonempty := hg_ne.resolve_right hWg
      obtain ⟨u, hu⟩ := hUg
      left; exact ⟨u, (by omega : k ≤ Wh.card).trans (hcov_u u Wh fun w hw => hpair_gh u hu w hw)⟩

/-- Pure-`Finset` 2-layer survival bound: for any `k`-subset `S ⊆ Fin (2k)`, any pair of
forbidden sets `F_out, F_in ⊆ Fin (2k)` with `|F_out| + |F_in| ≥ k`, at most
`3/4 * ((2k)!)^2` pairs `(σ, τ) ∈ S_{2k} × S_{2k}` avoid the forbidden incidence at a fixed vertex
(in either column `i` or column `i + 1`). -/
lemma card_surviving_layer_pair_le {k : ℕ} (hk : 1 ≤ k)
    (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (F_fwd F_bwd : Finset (Fin (2 * k))) (hF : k ≤ F_fwd.card + F_bwd.card) :
    (∀ u : Fin (2 * k),
      4 * (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
        ¬ (p.1⁻¹ u ∈ S ∧ p.2 u ∈ F_fwd) ∧ ¬ (p.1⁻¹ u ∉ S ∧ p.2 u ∈ F_bwd)).card ≤
      3 * ((2 * k)! * (2 * k)!)) ∧
    (∀ w : Fin (2 * k),
      4 * (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
        ¬ (p.1⁻¹ (p.2⁻¹ w) ∈ S ∧ p.2⁻¹ w ∈ F_fwd) ∧
        ¬ (p.1⁻¹ (p.2⁻¹ w) ∉ S ∧ p.2⁻¹ w ∈ F_bwd)).card ≤
      3 * ((2 * k)! * (2 * k)!)) := by
  classical
  have hfact : (2 * k)! = 2 * k * (2 * k - 1)! := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
    congr 1; omega
  -- Helper: number of `σ : Perm (Fin (2k))` sending a fixed `x` into a set `T` is `|T| * (2k -
  -- 1)!`.
  have hcard_map : ∀ (x : Fin (2 * k)) (T : Finset (Fin (2 * k))),
      (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x ∈ T).card = T.card * (2 * k - 1)! := by
    intro x T
    have hsingle : ∀ y : Fin (2 * k),
        (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y).card = (2 * k - 1)! := by
      have heq_y : ∀ y₁ y₂ : Fin (2 * k),
          (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y₁).card =
          (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y₂).card := by
        intro y₁ y₂
        let s := Equiv.swap y₁ y₂
        refine Finset.card_bij (fun σ _ => s * σ) ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          simp [s, hσ]
        · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          refine ⟨s * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s, hσ]⟩, ?_⟩
          rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      intro y
      have htot : (2 * k) * (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y).card =
          (2 * k)! := by
        have hbi : (Finset.univ : Finset (Perm (Fin (2 * k)))) =
            Finset.univ.biUnion fun y' : Fin (2 * k) =>
              Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y' := by
          ext σ; simp
        have hcard : (Finset.univ : Finset (Perm (Fin (2 * k)))).card =
            ∑ y' : Fin (2 * k),
              (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y').card := by
          conv_lhs => rw [hbi]
          rw [Finset.card_biUnion]
          intro a _ b _ hab
          change _root_.Disjoint _ _; rw [Finset.disjoint_left]
          intro σ h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
        rw [hcard]
        trans ∑ _y' : Fin (2 * k), (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y).card
        · simp [Finset.sum_const, smul_eq_mul]
        · exact Finset.sum_congr rfl fun y' _ => heq_y y y'
      rw [hfact] at htot
      exact Nat.eq_of_mul_eq_mul_left (by omega) htot
    have hbi : (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x ∈ T) =
        T.biUnion fun y => Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ x = y := by
      ext σ; simp
    rw [hbi, Finset.card_biUnion]
    · simp [hsingle]
    · intro y₁ _ y₂ _ hne
      change _root_.Disjoint _ _; rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_inv_map : ∀ (x : Fin (2 * k)) (T : Finset (Fin (2 * k))),
      (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ x ∈ T).card =
        T.card * (2 * k - 1)! := by
    intro x T
    rw [← hcard_map x T]
    refine Finset.card_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_
    · intro σ hσ; simpa using hσ
    · intro σ₁ _ σ₂ _ h; exact inv_injective h
    · intro σ hσ; exact ⟨σ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [inv_inv]; exact (Finset.mem_filter.mp hσ).2⟩, inv_inv σ⟩
  have hS_compl : Sᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  -- Helper: total `(2k)! * (2k)!` minus bad pairs (`≥ k^2 * ((2k-1)!)^2 = (1/4) * ((2k)!)^2`).
  have hquarter : (2 * k)! * (2 * k)! = 4 * (k * k * ((2 * k - 1)! * (2 * k - 1)!)) := by
    rw [hfact]; ring
  constructor
  · intro u
    -- Count the bad pairs: `(σ⁻¹ u ∈ S ∧ τ u ∈ F_fwd) ∨ (σ⁻¹ u ∉ S ∧ τ u ∈ F_bwd)`!
    let Bad1 := (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ u ∈ S) ×ˢ
                (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ u ∈ F_fwd)
    let Bad2 := (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ u ∈ Sᶜ) ×ˢ
                (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ u ∈ F_bwd)
    have hdisj : Disjoint Bad1 Bad2 := by
      rw [Finset.disjoint_left]
      intro ⟨σ, τ⟩ h1 h2
      simp only [Bad1, Bad2, Finset.mem_product, Finset.mem_filter, Finset.mem_compl] at h1 h2
      exact h2.1.2 h1.1.2
    have hbad_card : (Bad1 ∪ Bad2).card =
        (F_fwd.card + F_bwd.card) * k * ((2 * k - 1)! * (2 * k - 1)!) := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        hcard_inv_map u S, hcard_map u F_fwd, hcard_inv_map u Sᶜ, hcard_map u F_bwd, hS, hS_compl]
      ring
    let Surv := Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
      ¬ (p.1⁻¹ u ∈ S ∧ p.2 u ∈ F_fwd) ∧ ¬ (p.1⁻¹ u ∉ S ∧ p.2 u ∈ F_bwd)
    have hdisj_surv : Disjoint Surv (Bad1 ∪ Bad2) := by
      rw [Finset.disjoint_left]
      intro ⟨σ, τ⟩ hs hb
      simp only [Surv, Bad1, Bad2, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
        Finset.mem_compl, Finset.mem_univ, true_and] at hs hb
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hs.1 ⟨h1, h2⟩
      · exact hs.2 ⟨h1, h2⟩
    have hsum_le : Surv.card + (Bad1 ∪ Bad2).card ≤ (2 * k)! * (2 * k)! := by
      rw [← Finset.card_union_of_disjoint hdisj_surv]
      exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_perm, Fintype.card_fin])
    have hbad_ge : k * k * ((2 * k - 1)! * (2 * k - 1)!) ≤ (Bad1 ∪ Bad2).card := by
      rw [hbad_card]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)
    change 4 * Surv.card ≤ 3 * ((2 * k)! * (2 * k)!)
    omega
  · intro w
    -- Count bad pairs fibered by `u = τ⁻¹ w`:
    -- For each `u ∈ F_fwd`, `σ⁻¹ u ∈ S` (`k * (2k - 1)!` choices) and `τ⁻¹ w = u` (`(2k - 1)!`
    -- choices).
    -- For each `u ∈ F_bwd`, `σ⁻¹ u ∉ S` (`k * (2k - 1)!` choices) and `τ⁻¹ w = u` (`(2k - 1)!`
    -- choices).
    let Bad1 : Finset (Perm (Fin (2 * k)) × Perm (Fin (2 * k))) :=
      F_fwd.biUnion fun u =>
        (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ u ∈ S) ×ˢ
        (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ⁻¹ w = u)
    let Bad2 : Finset (Perm (Fin (2 * k)) × Perm (Fin (2 * k))) :=
      F_bwd.biUnion fun u =>
        (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ u ∈ Sᶜ) ×ˢ
        (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ⁻¹ w = u)
    have hdisj : Disjoint Bad1 Bad2 := by
      rw [Finset.disjoint_left]
      intro ⟨σ, τ⟩ h1 h2
      rw [Finset.mem_biUnion] at h1 h2
      obtain ⟨u₁, _, hp1⟩ := h1
      obtain ⟨u₂, _, hp2⟩ := h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_compl] at hp1 hp2
      have hu : u₁ = u₂ := hp1.2.2.symm.trans hp2.2.2
      subst hu
      exact hp2.1.2 hp1.1.2
    have hpw1 : Set.PairwiseDisjoint (F_fwd : Set (Fin (2 * k))) fun u =>
        (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ u ∈ S) ×ˢ
        (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ⁻¹ w = u) := by
      intro u₁ _ u₂ _ hne
      change _root_.Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨σ, τ⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    have hpw2 : Set.PairwiseDisjoint (F_bwd : Set (Fin (2 * k))) fun u =>
        (Finset.univ.filter fun σ : Perm (Fin (2 * k)) => σ⁻¹ u ∈ Sᶜ) ×ˢ
        (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ⁻¹ w = u) := by
      intro u₁ _ u₂ _ hne
      change _root_.Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨σ, τ⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
    have hinv_sing : ∀ u : Fin (2 * k),
        (Finset.univ.filter fun τ : Perm (Fin (2 * k)) => τ⁻¹ w = u).card = (2 * k - 1)! := by
      intro u
      have := hcard_inv_map w {u}
      simpa using this
    have hbad1_card : Bad1.card = F_fwd.card * k * ((2 * k - 1)! * (2 * k - 1)!) := by
      rw [Finset.card_biUnion hpw1]
      simp_rw [Finset.card_product, hcard_inv_map _ S, hinv_sing, hS]
      rw [Finset.sum_const, smul_eq_mul]; ring
    have hbad2_card : Bad2.card = F_bwd.card * k * ((2 * k - 1)! * (2 * k - 1)!) := by
      rw [Finset.card_biUnion hpw2]
      simp_rw [Finset.card_product, hcard_inv_map _ Sᶜ, hinv_sing, hS_compl]
      rw [Finset.sum_const, smul_eq_mul]; ring
    have hbad_card : (Bad1 ∪ Bad2).card =
        (F_fwd.card + F_bwd.card) * k * ((2 * k - 1)! * (2 * k - 1)!) := by
      rw [Finset.card_union_of_disjoint hdisj, hbad1_card, hbad2_card]; ring
    let Surv := Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
      ¬ (p.1⁻¹ (p.2⁻¹ w) ∈ S ∧ p.2⁻¹ w ∈ F_fwd) ∧
      ¬ (p.1⁻¹ (p.2⁻¹ w) ∉ S ∧ p.2⁻¹ w ∈ F_bwd)
    have hdisj_surv : Disjoint Surv (Bad1 ∪ Bad2) := by
      rw [Finset.disjoint_left]
      intro ⟨σ, τ⟩ hs hb
      simp only [Surv, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · rw [Finset.mem_biUnion] at hb1
        obtain ⟨u, hu, hp⟩ := hb1
        simp only [Finset.mem_product, Finset.mem_filter] at hp
        rw [← hp.2.2] at hu hp
        exact hs.1 ⟨hp.1.2, hu⟩
      · rw [Finset.mem_biUnion] at hb2
        obtain ⟨u, hu, hp⟩ := hb2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_compl] at hp
        rw [← hp.2.2] at hu hp
        exact hs.2 ⟨hp.1.2, hu⟩
    have hsum_le : Surv.card + (Bad1 ∪ Bad2).card ≤ (2 * k)! * (2 * k)! := by
      rw [← Finset.card_union_of_disjoint hdisj_surv]
      exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_perm, Fintype.card_fin])
    have hbad_ge : k * k * ((2 * k - 1)! * (2 * k - 1)!) ≤ (Bad1 ∪ Bad2).card := by
      rw [hbad_card]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)
    change 4 * Surv.card ≤ 3 * ((2 * k)! * (2 * k)!)
    omega

/-- Given any subset `I ⊆ Fin (n - 1)` of non-adjacent indices `≥ 1` (i.e. `∀ i ∈ I, 1 ≤ i.val` and
`∀ i j ∈ I, i ≠ j → i.val + 1 ≠ j.val`), if each `i ∈ I` carries a forbidden-incidence predicate
satisfying the 2-layer `3/4` bound, then the number of `ρ : Fin (n - 1) → Perm (Fin (2k))` avoiding
all forbidden incidences on `I` is at most `(3/4)^{|I|} * ((2k)!)^{n - 1}`. -/
lemma card_tuples_avoiding_nonadj {n k : ℕ} (_hk : 1 ≤ k)
    (H₀ : Finset (Fin (2 * k))) (hH₀ : H₀.card = k)
    (I : Finset (Fin (n - 1)))
    (hI_pos : ∀ i ∈ I, 1 ≤ i.val)
    (hI_sep : ∀ i ∈ I, ∀ j ∈ I, i.val < j.val → i.val + 1 < j.val)
    (good : ∀ i : Fin (n - 1), Finset (Fin (2 * k)) → Perm (Fin (2 * k)) → Prop)
    [∀ i S, DecidablePred (good i S)]
    (hgood_bound : ∀ i ∈ I, ∀ S : Finset (Fin (2 * k)), S.card = k →
      4 * (Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
        good i (S.image p.1) p.2).card ≤ 3 * ((2 * k)! * (2 * k)!)) :
    4 ^ I.card *
      (Finset.univ.filter fun ρ : Fin (n - 1) → Perm (Fin (2 * k)) =>
        ∀ i ∈ I, good i (H₀.image (prefixProd ρ i.val (by have := i.isLt; omega))) (ρ i)).card ≤
    3 ^ I.card * ((2 * k)!) ^ (n - 1) := by
  classical
  -- Prove by strong induction on `t ≤ n - 1` for prefixes `Fin t → Perm (Fin (2k))`!
  suffices hpref : ∀ (t : ℕ) (ht : t ≤ n - 1),
      let It := I.filter fun i => i.val < t
      4 ^ It.card *
        (Finset.univ.filter fun ρ : Fin t → Perm (Fin (2 * k)) =>
          ∀ (i : Fin (n - 1)) (hi : i ∈ It),
            let hlt : i.val < t := (Finset.mem_filter.mp hi).2
            good i (H₀.image (prefixProd ρ i.val (le_of_lt hlt))) (ρ ⟨i.val, hlt⟩)).card ≤
      3 ^ It.card * ((2 * k)!) ^ t by
    have hfull := hpref (n - 1) le_rfl
    have hIfull : I.filter (fun i : Fin (n - 1) => i.val < n - 1) = I := by
      ext i; simp
    convert hfull using 2
    · rw [hIfull]
    · congr 1; ext ρ; simp
    · rw [hIfull]
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    let It := I.filter fun i => i.val < t
    cases t with
    | zero =>
      dsimp only
      have hcard : (I.filter fun i : Fin (n - 1) => i.val < 0).card = 0 := by
        rw [Finset.card_eq_zero]; ext i; simp
      rw [hcard, pow_zero, pow_zero, pow_zero, one_mul, mul_one]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    | succ t' =>
      by_cases hmem : (⟨t', by omega⟩ : Fin (n - 1)) ∈ I
      · -- `t' ∈ I`: since `1 ≤ t'`, write `t' = t'' + 1` and advance 2 steps from `t'' = t' - 1`!
        have ht'1 : 1 ≤ t' := hI_pos ⟨t', by omega⟩ hmem
        set t'' := t' - 1
        have ht''_eq : t'' + 2 = t' + 1 := by omega
        have ht''_lt : t'' < t' + 1 := by omega
        -- `It = insert ⟨t', _⟩ It''` because `t'' ∉ I` (by `hI_sep`)!
        let It'' := I.filter fun i => i.val < t''
        have hnot_t'' : (⟨t'', by omega⟩ : Fin (n - 1)) ∉ I := fun h => by
          have := hI_sep ⟨t'', by omega⟩ h ⟨t', by omega⟩ hmem (by dsimp; omega)
          dsimp at this; omega
        have hIt_eq : It = insert ⟨t', by omega⟩ It'' := by
          ext i
          simp only [It, It'', Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨hi, hlt⟩
            by_cases he : i.val = t'
            · left; exact Fin.ext he
            · by_cases he2 : i.val = t''
              · exfalso
                have hfin : i = ⟨t'', by omega⟩ := Fin.ext he2
                exact hnot_t'' (hfin ▸ hi)
              · right; exact ⟨hi, by omega⟩
          · rintro (rfl | ⟨hi, hlt⟩)
            · exact ⟨hmem, by dsimp; omega⟩
            · exact ⟨hi, by omega⟩
        have hnot_in : (⟨t', by omega⟩ : Fin (n - 1)) ∉ It'' := by
          simp only [It'', Finset.mem_filter]; omega
        have hIt_card : It.card = It''.card + 1 := by
          rw [hIt_eq, Finset.card_insert_of_notMem hnot_in]
        -- Partition surviving `(t'' + 2)`-prefixes by their `t''`-prefix `ρ₀`!
        let S_big := Finset.univ.filter fun ρ : Fin (t' + 1) → Perm (Fin (2 * k)) =>
          ∀ (i : Fin (n - 1)) (hi : i ∈ It),
            let hlt : i.val < t' + 1 := (Finset.mem_filter.mp hi).2
            good i (H₀.image (prefixProd ρ i.val (le_of_lt hlt))) (ρ ⟨i.val, hlt⟩)
        let S_small := Finset.univ.filter fun ρ₀ : Fin t'' → Perm (Fin (2 * k)) =>
          ∀ (i : Fin (n - 1)) (hi : i ∈ It''),
            let hlt : i.val < t'' := (Finset.mem_filter.mp hi).2
            good i (H₀.image (prefixProd ρ₀ i.val (le_of_lt hlt))) (ρ₀ ⟨i.val, hlt⟩)
        let restr (ρ : Fin (t' + 1) → Perm (Fin (2 * k))) : Fin t'' → Perm (Fin (2 * k)) :=
          fun j => ρ ⟨j.val, by omega⟩
        have hS_sub : S_big.card ≤ ∑ ρ₀ ∈ S_small, (S_big.filter fun ρ => restr ρ = ρ₀).card := by
          have hcov : S_big ⊆ S_small.biUnion fun ρ₀ => S_big.filter fun ρ => restr ρ = ρ₀ := by
            intro ρ hρ
            rw [Finset.mem_biUnion]
            refine ⟨restr ρ, ?_, Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
            have hlt'' : i.val < t'' := (Finset.mem_filter.mp hi).2
            have hi_big : i ∈ It := by rw [hIt_eq]; exact Finset.mem_insert_of_mem hi
            have hg := (Finset.mem_filter.mp hρ).2 i hi_big
            have hpf_all : ∀ (m : ℕ) (hm1 : m ≤ t'') (hm2 : m ≤ t' + 1),
                prefixProd (restr ρ) m hm1 = prefixProd ρ m hm2 := by
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                intro hm1 hm2
                rw [prefixProd_succ, prefixProd_succ]
                simp only [restr]
                rw [ihm (by omega) (by omega)]
            dsimp only at hg ⊢
            rw [hpf_all i.val (le_of_lt hlt'') (by omega)]
            exact hg
          exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        -- For every fixed `ρ₀ ∈ S_small`, bound `4 * |fiber| ≤ 3 * (2k)! * (2k)!`!
        have hfib : ∀ ρ₀ ∈ S_small,
            4 * (S_big.filter fun ρ => restr ρ = ρ₀).card ≤ 3 * ((2 * k)! * (2 * k)!) := by
          intro ρ₀ _
          set S₀ := H₀.image (prefixProd ρ₀ t'' le_rfl)
          have hS₀_card : S₀.card = k := by
            rw [Finset.card_image_of_injective _ (prefixProd ρ₀ t'' le_rfl).injective, hH₀]
          let ext2 (ρ : Fin (t' + 1) → Perm (Fin (2 * k))) :
              Perm (Fin (2 * k)) × Perm (Fin (2 * k)) :=
            (ρ ⟨t'', by omega⟩, ρ ⟨t', by omega⟩)
          have hinj : Set.InjOn ext2 (S_big.filter fun ρ => restr ρ = ρ₀) := by
            intro ρ₁ h₁ ρ₂ h₂ heq
            have hr1 := (Finset.mem_filter.mp h₁).2
            have hr2 := (Finset.mem_filter.mp h₂).2
            funext j
            by_cases hj1 : j.val < t''
            · exact (congrFun hr1 ⟨j.val, hj1⟩).trans (congrFun hr2 ⟨j.val, hj1⟩).symm
            · by_cases hj2 : j.val = t''
              · have : j = ⟨t'', by omega⟩ := Fin.ext hj2
                rw [this]; exact (Prod.mk.inj heq).1
              · have : j = ⟨t', by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
                rw [this]; exact (Prod.mk.inj heq).2
          have hsub_pair : (S_big.filter fun ρ => restr ρ = ρ₀).image ext2 ⊆
              Finset.univ.filter fun p : Perm (Fin (2 * k)) × Perm (Fin (2 * k)) =>
                good ⟨t', by omega⟩ (S₀.image p.1) p.2 := by
            intro p hp
            rw [Finset.mem_image] at hp
            obtain ⟨ρ, hρ, rfl⟩ := hp
            have hρb := (Finset.mem_filter.mp hρ).1
            have hρr : restr ρ = ρ₀ := (Finset.mem_filter.mp hρ).2
            have ht'_in : (⟨t', by omega⟩ : Fin (n - 1)) ∈ It := by
              rw [hIt_eq]; exact Finset.mem_insert_self _ _
            have hg := (Finset.mem_filter.mp hρb).2 ⟨t', by omega⟩ ht'_in
            have hpf_eq : prefixProd ρ t' (by omega) =
              ρ ⟨t'', by omega⟩ * prefixProd ρ₀ t'' le_rfl := by
              have hstep : ∀ (a b : ℕ) (ha : a ≤ t' + 1) (hb : b + 1 ≤ t' + 1), a = b + 1 →
                  prefixProd ρ a ha = ρ ⟨b, hb⟩ * prefixProd ρ b (by omega) := by
                rintro _ b ha hb rfl; rfl
              have h1 := hstep t' t'' (by omega) (by omega) (by omega)
              have h2 : prefixProd ρ t'' (by omega) = prefixProd ρ₀ t'' le_rfl := by
                rw [← hρr]
                have hgen : ∀ (m : ℕ) (hm1 : m ≤ t' + 1) (hm2 : m ≤ t''),
                    prefixProd ρ m hm1 = prefixProd (restr ρ) m hm2 := by
                  intro m; induction m with
                  | zero => intro _ _; rfl
                  | succ m ihm =>
                    intro hm1 hm2
                    rw [prefixProd_succ, prefixProd_succ]
                    simp only [restr]
                    rw [ihm (by omega) (by omega)]
                exact hgen t'' (by omega) le_rfl
              rw [h1, h2]
            have himg_eq : H₀.image (prefixProd ρ t' (by omega)) =
              S₀.image (ρ ⟨t'', by omega⟩) := by
              rw [hpf_eq, Finset.image_image]
              rfl
            dsimp only at hg
            rw [himg_eq] at hg
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
          rw [← Finset.card_image_of_injOn hinj]
          have hbnd := hgood_bound ⟨t', by omega⟩ hmem S₀ hS₀_card
          refine (Nat.mul_le_mul_left 4 (Finset.card_le_card hsub_pair)).trans ?_
          convert hbnd using 2
        have hih := ih t'' ht''_lt (by omega)
        calc 4 ^ It.card * S_big.card
            = 4 ^ It''.card * (4 * S_big.card) := by rw [hIt_card, pow_succ]; ring
          _ ≤ 4 ^ It''.card * ∑ ρ₀ ∈ S_small, (4 * (S_big.filter fun ρ => restr ρ = ρ₀).card) := by
              rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hS_sub)
          _ ≤ 4 ^ It''.card * ∑ _ρ₀ ∈ S_small, (3 * ((2 * k)! * (2 * k)!)) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum hfib)
          _ = (4 ^ It''.card * S_small.card) * (3 * ((2 * k)! * (2 * k)!)) := by
              rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ (3 ^ It''.card * ((2 * k)!) ^ t'') * (3 * ((2 * k)! * (2 * k)!)) :=
              Nat.mul_le_mul_right _ hih
          _ = 3 ^ It.card * ((2 * k)!) ^ (t' + 1) := by
              rw [hIt_card, pow_succ, ← ht''_eq, pow_add, sq]; ring
      · -- `t' ∉ I`: advance 1 step from `t'` with factor `(2k)!`!
        let It' := I.filter fun i => i.val < t'
        have hIt_eq : It = It' := by
          ext i
          simp only [It, It', Finset.mem_filter]
          constructor
          · rintro ⟨hi, hlt⟩
            by_cases he : i.val = t'
            · exfalso
              have hfin : i = ⟨t', by omega⟩ := Fin.ext he
              exact hmem (hfin ▸ hi)
            · exact ⟨hi, by omega⟩
          · rintro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩
        let S_big := Finset.univ.filter fun ρ : Fin (t' + 1) → Perm (Fin (2 * k)) =>
          ∀ (i : Fin (n - 1)) (hi : i ∈ It),
            let hlt : i.val < t' + 1 := (Finset.mem_filter.mp hi).2
            good i (H₀.image (prefixProd ρ i.val (le_of_lt hlt))) (ρ ⟨i.val, hlt⟩)
        let S_small := Finset.univ.filter fun ρ₀ : Fin t' → Perm (Fin (2 * k)) =>
          ∀ (i : Fin (n - 1)) (hi : i ∈ It'),
            let hlt : i.val < t' := (Finset.mem_filter.mp hi).2
            good i (H₀.image (prefixProd ρ₀ i.val (le_of_lt hlt))) (ρ₀ ⟨i.val, hlt⟩)
        have hcard_le : S_big.card ≤ S_small.card * (2 * k)! := by
          let split (ρ : Fin (t' + 1) → Perm (Fin (2 * k))) :
              (Fin t' → Perm (Fin (2 * k))) × Perm (Fin (2 * k)) :=
            (fun j => ρ ⟨j.val, by omega⟩, ρ ⟨t', by omega⟩)
          have hinj : Function.Injective split := by
            intro ρ₁ ρ₂ h
            funext j
            by_cases hj : j.val < t'
            · exact congrFun (Prod.mk.inj h).1 ⟨j.val, hj⟩
            · have : j = ⟨t', by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
              rw [this]; exact (Prod.mk.inj h).2
          have hsub_prod : S_big.image split ⊆ S_small ×ˢ Finset.univ := by
            intro p hp
            rw [Finset.mem_image] at hp
            obtain ⟨ρ, hρ, rfl⟩ := hp
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun i hi => ?_⟩,
              Finset.mem_univ _⟩
            have hlt' : i.val < t' := (Finset.mem_filter.mp hi).2
            have hi_big : i ∈ It := hIt_eq.symm ▸ hi
            have hg := (Finset.mem_filter.mp hρ).2 i hi_big
            have hpf_all : ∀ (m : ℕ) (hm1 : m ≤ t') (hm2 : m ≤ t' + 1),
                prefixProd (fun j : Fin t' => ρ ⟨j.val, by omega⟩) m hm1 =
                  prefixProd ρ m hm2 := by
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                intro hm1 hm2
                rw [prefixProd_succ, prefixProd_succ, ihm (by omega) (by omega)]
            dsimp only [split] at hg ⊢
            rw [hpf_all i.val (le_of_lt hlt') (by omega)]
            exact hg
          calc S_big.card = (S_big.image split).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (S_small ×ˢ (Finset.univ : Finset (Perm (Fin (2 * k))))).card :=
                Finset.card_le_card hsub_prod
            _ = S_small.card * (2 * k)! := by
                rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        have hih := ih t' (Nat.lt_succ_self t') (by omega)
        calc 4 ^ It.card * S_big.card
            ≤ 4 ^ It'.card * (S_small.card * (2 * k)!) := by
              rw [hIt_eq]; exact Nat.mul_le_mul_left _ hcard_le
          _ = (4 ^ It'.card * S_small.card) * (2 * k)! := by ring
          _ ≤ (3 ^ It'.card * ((2 * k)!) ^ t') * (2 * k)! := Nat.mul_le_mul_right _ hih
          _ = 3 ^ It.card * ((2 * k)!) ^ (t' + 1) := by rw [hIt_eq, pow_succ]; ring

/-- Helper: given any `S ⊆ Fin (n - 1)`, we can extract a non-adjacent subset `I ⊆ S` with
`∀ i ∈ I, 1 ≤ i.val` and `2 * I.card ≥ S.card - 1`. -/
lemma exists_nonadj_subset_pos {m : ℕ} (S : Finset (Fin m)) :
    ∃ I ⊆ S, (∀ i ∈ I, 1 ≤ i.val) ∧
      (∀ i ∈ I, ∀ j ∈ I, i.val < j.val → i.val + 1 < j.val) ∧
      S.card - 1 ≤ 2 * I.card := by
  classical
  let S' := S.filter fun i : Fin m => 1 ≤ i.val
  have hS'_card : S.card - 1 ≤ S'.card := by
    have hsub : S ⊆ S' ∪ (Finset.univ.filter fun i : Fin m => i.val = 0) := by
      intro i hi
      by_cases h0 : i.val = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, by omega⟩)
    have h0card : (Finset.univ.filter fun i : Fin m => i.val = 0).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let EvenS := S'.filter fun i : Fin m => i.val % 2 = 0
  let OddS := S'.filter fun i : Fin m => i.val % 2 = 1
  have hpart : EvenS.card + OddS.card = S'.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S') (p := fun i : Fin m => i.val % 2 = 0)
    have hodd : OddS = S'.filter fun i : Fin m => ¬ i.val % 2 = 0 := by
      ext i; simp only [OddS, Finset.mem_filter]
      exact and_congr_right fun _ => by omega
    rw [hodd]; exact h
  by_cases hge : OddS.card ≤ EvenS.card
  · refine ⟨EvenS, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      fun i hi => (Finset.mem_filter.mp (Finset.filter_subset _ _ hi)).2,
      fun i hi j hj hlt => by
        have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2; omega,
      by omega⟩
  · refine ⟨OddS, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      fun i hi => (Finset.mem_filter.mp (Finset.filter_subset _ _ hi)).2,
      fun i hi j hj hlt => by
        have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2; omega,
      by omega⟩

/-! ### Undirected Connectivity Criterion for `twoCyclePerms` -/

/-- If `σL, σR ∈ matchingPerms k` have a connected union (every two elements of `Fin (2k)` are
connected by a sequence of steps in `σL` and `σR`),
  then `σL * σR ∈ twoCyclePerms k` (`st.tex:53`). -/
lemma mul_mem_twoCyclePerms_of_connected {k : ℕ} (hk : 1 ≤ k)
    {σL σR : Perm (Fin (2 * k))} (hL : σL ∈ matchingPerms k) (hR : σR ∈ matchingPerms k)
    (hconn : ∀ x y : Fin (2 * k),
      Relation.ReflTransGen (fun a b => b = σL a ∨ b = σR a) x y) :
    σL * σR ∈ twoCyclePerms k := by
  classical
  have : NeZero (2 * k) := ⟨by omega⟩
  have hL_sq : ∀ x, σL (σL x) = x := fun x => by
    change (σL * σL) x = x; rw [matchingPerms_sq_eq_one hL]; rfl
  have hR_sq : ∀ x, σR (σR x) = x := fun x => by
    change (σR * σR) x = x; rw [matchingPerms_sq_eq_one hR]; rfl
  have hL_inv : σL⁻¹ = σL := inv_eq_of_mul_eq_one_right (matchingPerms_sq_eq_one hL)
  have hR_inv : σR⁻¹ = σR := inv_eq_of_mul_eq_one_right (matchingPerms_sq_eq_one hR)
  set g := σL * σR
  -- Every `y` is in the `g`-cycle of `0` OR in the `g`-cycle of `σR 0`!
  have hall_two : ∀ y : Fin (2 * k), g.SameCycle 0 y ∨ g.SameCycle (σR 0) y := by
    intro y
    have h0y := hconn 0 y
    induction h0y with
    | refl => left; exact Equiv.Perm.SameCycle.rfl
    | @tail b c _ hbc ih =>
      -- Note `σR ((g ^ z) x) = (g ^ (-z)) (σR x)` and `σL ((g ^ z) x) = (g ^ (1 - z)) (σR x)`!
      have hconj_R : ∀ (z : ℤ) (x : Fin (2 * k)), σR ((g ^ z) x) = (g ^ (-z)) (σR x) := by
        have hstep : σR * g * σR⁻¹ = g⁻¹ := by
          dsimp only [g]; rw [mul_inv_rev, hR_inv, hL_inv]
          calc σR * (σL * σR) * σR = σR * σL * (σR * σR) := by group
            _ = σR * σL := by rw [matchingPerms_sq_eq_one hR, mul_one]
        intro z x
        have hpow : σR * g ^ z * σR⁻¹ = (g ^ z)⁻¹ := by
          rw [← conj_zpow, hstep, inv_zpow]
        have := congrArg (fun π => π (σR x)) hpow
        simpa [hR_inv, hR_sq, zpow_neg] using this
      have hconj_L : ∀ (z : ℤ) (x : Fin (2 * k)), σL ((g ^ z) x) = (g ^ (1 - z)) (σR x) := by
        intro z x
        have h1 : σL ((g ^ z) x) = g (σR ((g ^ z) x)) := by
          simp only [g, Equiv.Perm.mul_apply, hR_sq]
        rw [h1, hconj_R z x, show (1 - z : ℤ) = 1 + (-z) by ring, zpow_one_add]; rfl
      rcases ih with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rcases hbc with rfl | rfl
        · right; exact ⟨1 - z, (hconj_L z 0).symm⟩
        · right; exact ⟨-z, (hconj_R z 0).symm⟩
      · rcases hbc with rfl | rfl
        · left; exact ⟨1 - z, by rw [hconj_L z (σR 0), hR_sq]⟩
        · left; exact ⟨-z, by rw [hconj_R z (σR 0), hR_sq]⟩
  -- Define `O₀ = {y | g.SameCycle 0 y}` and `O₁ = {y | g.SameCycle (σR 0) y}`.
  let O₀ := Finset.univ.filter fun y => g.SameCycle 0 y
  let O₁ := Finset.univ.filter fun y => g.SameCycle (σR 0) y
  have hO₁_eq : O₁ = O₀.image σR := by
    ext y
    simp only [O₀, O₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have hconj_R : ∀ (z : ℤ) (x : Fin (2 * k)), σR ((g ^ z) x) = (g ^ (-z)) (σR x) := by
      have hstep : σR * g * σR⁻¹ = g⁻¹ := by
        dsimp only [g]; rw [mul_inv_rev, hR_inv, hL_inv]
        calc σR * (σL * σR) * σR = σR * σL * (σR * σR) := by group
          _ = σR * σL := by rw [matchingPerms_sq_eq_one hR, mul_one]
      intro z x
      have hpow : σR * g ^ z * σR⁻¹ = (g ^ z)⁻¹ := by rw [← conj_zpow, hstep, inv_zpow]
      have := congrArg (fun π => π (σR x)) hpow
      simpa [hR_inv, hR_sq, zpow_neg] using this
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(g ^ (-z)) 0, ⟨-z, rfl⟩, by rw [hconj_R (-z) 0, neg_neg]⟩
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨-z, (hconj_R z 0).symm⟩
  -- Wait: could `O₀ = O₁` (i.e. `g.SameCycle 0 (σR 0)`)?
  -- NO! If `g.SameCycle 0 (σR 0)`, then `O₀ = Finset.univ` (size `2k`), so `g` is a `2k`-cycle (odd
  -- perm!),
  -- contradicting `sign g = sign σL * sign σR = (-1)^k * (-1)^k = 1` (even perm!)!
  have hdisj : Disjoint O₀ O₁ := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have h01 : g.SameCycle 0 (σR 0) :=
      (Finset.mem_filter.mp hy0).2.trans (Finset.mem_filter.mp hy1).2.symm
    have hsc : g ∈ singleCyclePerms (2 * k) := by
      rw [mem_singleCyclePerms_iff_sameCycle (by omega)]
      intro a b
      have ha : g.SameCycle 0 a := (hall_two a).elim id (fun h => h01.trans h)
      have hb : g.SameCycle 0 b := (hall_two b).elim id (fun h => h01.trans h)
      exact ha.symm.trans hb
    have hsign_g : Equiv.Perm.sign g = 1 := by
      have hsign_m : ∀ {σ : Perm (Fin (2 * k))}, σ ∈ matchingPerms k →
          Equiv.Perm.sign σ = (-1 : ℤˣ) ^ k := by
        intro σ hσ
        rw [Equiv.Perm.sign_of_cycleType, (mem_matchingPerms_iff_cycleType).mp hσ]
        simp only [Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate]
        rw [pow_add, mul_comm k 2, pow_mul]
        simp
      rw [map_mul, hsign_m hL, hsign_m hR, ← pow_add, show k + k = 2 * k by omega, pow_mul]
      simp
    have hsign_sc : Equiv.Perm.sign g = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, (mem_singleCyclePerms_iff_cycleType (by omega)).mp hsc]
      simp only [Multiset.sum_singleton, Multiset.card_singleton]
      rw [pow_succ, pow_mul]
      simp
    rw [hsign_g] at hsign_sc
    exact absurd hsign_sc (by decide)
  have hcard_O₀ : O₀.card = k := by
    have hun : O₀ ∪ O₁ = Finset.univ := by
      ext y; simp [O₀, O₁, hall_two y]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hO₁_eq,
      Finset.card_image_of_injective _ σR.injective] at hsum
    omega
  -- Now `g` decomposes into two disjoint `k`-cycles on `O₀` and `O₁`!
  -- Show `g ∈ twoCyclePerms k` via `mem_twoCyclePerms_iff_cycleType` (for `k ≥ 2`) or `k = 1`!
  by_cases hk2 : 2 ≤ k
  · rw [mem_twoCyclePerms_iff_cycleType hk2]
    have hne0 : g 0 ≠ 0 := by
      intro h0
      have hsub : O₀ ⊆ {0} := by
        intro y hy
        obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hy).2
        have hfix : ∀ z' : ℤ, (g ^ z') 0 = 0 := by
          intro z'; induction z' using Int.induction_on with
          | zero => rfl
          | succ m ih =>
            rw [add_comm (m : ℤ) 1, zpow_one_add]
            change g ((g ^ (m : ℤ)) 0) = 0; rw [ih, h0]
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
            change g⁻¹ ((g ^ (-(m : ℤ))) 0) = 0; rw [ih]; apply g.injective; rw [perm_apply_inv, h0]
        simp [hfix z]
      have := Finset.card_le_card hsub
      rw [hcard_O₀, Finset.card_singleton] at this; omega
    have hne1 : g (σR 0) ≠ σR 0 := by
      intro h1
      have hsub : O₁ ⊆ {σR 0} := by
        intro y hy
        obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hy).2
        have hfix : ∀ z' : ℤ, (g ^ z') (σR 0) = σR 0 := by
          intro z'; induction z' using Int.induction_on with
          | zero => rfl
          | succ m ih =>
            rw [add_comm (m : ℤ) 1, zpow_one_add]
            change g ((g ^ (m : ℤ)) (σR 0)) = σR 0; rw [ih, h1]
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
            change g⁻¹ ((g ^ (-(m : ℤ))) (σR 0)) = σR 0
            rw [ih]; apply g.injective; rw [perm_apply_inv, h1]
        simp [hfix z]
      have := Finset.card_le_card hsub
      rw [hO₁_eq, Finset.card_image_of_injective _ σR.injective, hcard_O₀,
        Finset.card_singleton] at this; omega
    have hcf0 : g.cycleOf 0 ∈ g.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hne0)
    have hcf1 : g.cycleOf (σR 0) ∈ g.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hne1)
    have hsupp0 : (g.cycleOf 0).support = O₀ := by
      ext y; simp [O₀, Equiv.Perm.mem_support_cycleOf_iff' hne0]
    have hsupp1 : (g.cycleOf (σR 0)).support = O₁ := by
      ext y; simp [O₁, Equiv.Perm.mem_support_cycleOf_iff' hne1]
    have hcf_ne : g.cycleOf 0 ≠ g.cycleOf (σR 0) := by
      intro heq
      have h0in : 0 ∈ O₁ := by
        rw [← hsupp1, ← heq, hsupp0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩) h0in
    have hcf_eq : g.cycleFactorsFinset = {g.cycleOf 0, g.cycleOf (σR 0)} := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        have hne_c := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        obtain ⟨x, hx⟩ := hne_c.nonempty_support
        have hgx : g x ≠ x := by
          have h1 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx
          rw [← h1]; exact Equiv.Perm.mem_support.mp hx
        have hcfx : g.cycleOf x ∈ g.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hgx)
        have hcx : c = g.cycleOf x := by
          by_contra hne
          have hdj := g.cycleFactorsFinset_pairwise_disjoint hc hcfx hne
          rcases hdj x with h1 | h2
          · exact Equiv.Perm.mem_support.mp hx h1
          · rw [Equiv.Perm.cycleOf_apply_self] at h2; exact hgx h2
        rcases hall_two x with h0x | h1x
        · left; rw [hcx, h0x.cycleOf_eq.symm]
        · right; rw [hcx, h1x.cycleOf_eq.symm]
      · rintro (rfl | rfl); exacts [hcf0, hcf1]
    have hnd : g.cycleOf 0 ∉ ({g.cycleOf (σR 0)} : Multiset _) := by
      simp [hcf_ne]
    rw [Equiv.Perm.cycleType_def, hcf_eq]
    change Multiset.map (fun x => x.support.card)
      (Multiset.ndinsert (g.cycleOf 0) {g.cycleOf (σR 0)}) = {k, k}
    rw [Multiset.ndinsert_of_notMem hnd, Multiset.map_cons, Multiset.map_singleton,
      hsupp0, hsupp1, hcard_O₀, hO₁_eq, Finset.card_image_of_injective _ σR.injective, hcard_O₀]
    rfl
  · have hk1 : k = 1 := by omega
    subst hk1
    have h01 : σL 0 = 1 := by
      have hne := matchingPerms_ne_self hL 0
      have hlt := (σL 0).isLt
      have hne' : (σL 0).val ≠ 0 := fun h => hne (Fin.ext h)
      exact Fin.ext (by dsimp; omega)
    have h01' : σR 0 = 1 := by
      have hne := matchingPerms_ne_self hR 0
      have hlt := (σR 0).isLt
      have hne' : (σR 0).val ≠ 0 := fun h => hne (Fin.ext h)
      exact Fin.ext (by dsimp; omega)
    have hL1 : σL 1 = 0 := by rw [← h01, hL_sq]
    have hR1 : σR 1 = 0 := by rw [← h01', hR_sq]
    have hg1 : g = 1 := by
      apply Equiv.ext; intro x
      fin_cases x
      · simp [g, h01', hL1]
      · simp [g, hR1, h01]
    simpa [hg1] using (mem_twoCyclePerms_one_iff).mpr rfl


end Papers.arxiv_2512_23121
