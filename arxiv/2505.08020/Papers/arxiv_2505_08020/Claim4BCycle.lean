module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
public import Papers.arxiv_2505_08020.Cycles
public import Papers.arxiv_2505_08020.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2505_08020.Claim4BClique
import Papers.arxiv_2505_08020.ClawPaw
import Papers.arxiv_2505_08020.KeyLemma
import Papers.arxiv_2505_08020.P3AndCliques

/-!
# `4^+`-Cycle Endblock Reduction (Claim `clm4B`, part 2)

Formalizes the `4^+`-cycle endblock case of Claim `clm4B` from Section 4.2
of `arXiv:2505.08020`, reducing an endblock that induces a cycle of length at least `4` (whose
non-cut vertices share a common `3`-list) to smaller graphs with maximum degree at least `3`, a
three-vertex path, or a subdivided claw, under standard Lean axioms only.

## Main declarations

- `endblock_cycle_step`: inductive step reducing an endblock that induces a cycle of length at
  least `4` (whose non-cut vertices share a common `3`-list) to a recolouring sequence of length
  at most `10 * |V|^2`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Section 4.2, Claim `\label{clm4B}` (lines 1344-1353): `endblock_cycle_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section CycleEndblock

variable {V W α : Type*}

private noncomputable def fin3EquivOfTriple {U : Set V} {x y z : V}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z) : Fin 3 ≃ U := by
  classical
  exact ⟨fun | ⟨0, _⟩ => ⟨x, hx⟩ | ⟨1, _⟩ => ⟨y, hy⟩ | ⟨2, _⟩ => ⟨z, hz⟩,
    fun u ↦ if u.1 = x then 0 else if u.1 = y then 1 else 2,
    fun i ↦ by fin_cases i <;> simp [hxy.symm, hxz.symm, hyz.symm], fun ⟨u, hu⟩ ↦ by
      rcases hcover u hu with rfl | rfl | rfl <;> simp [hxy.symm, hxz.symm, hyz.symm]⟩

private lemma p3_induce_exists_seq {G : SimpleGraph V} {U : Set V} [Fintype U]
    [DecidableRel (G.induce U).Adj] {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hne_xz : x ≠ z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z) {L' : U → Finset α}
    (hplus : IsPlusList (G.induce U) L' 1) {a b : (G.induce U).Coloring α}
    (ha : a.RespectsList L') (hb : b.RespectsList L')
    (hua : IsColoringUnfrozen (G.induce U) L' a) (hub : IsColoringUnfrozen (G.induce U) L' b) :
    ∃ seq : List ((G.induce U).Coloring α),
      IsListRecoloringSeqFrom L' a b seq ∧ seq.length - 1 ≤ 12 := by
  classical
  let e : pathGraph 3 ≃g G.induce U :=
    ⟨fin3EquivOfTriple hx hy hz hxy.ne hyz.ne hne_xz hcover, fun {i j} ↦ by
      have hzx : ¬ G.Adj z x := fun h ↦ hxz h.symm
      fin_cases i <;> fin_cases j <;>
        simp [fin3EquivOfTriple, pathGraph_adj, hxy, hxy.symm, hyz, hyz.symm, hxz, hzx]⟩
  obtain ⟨u₁, hu₁⟩ := hua; obtain ⟨u₂, hu₂⟩ := hub
  obtain ⟨seq, hseq, hlen⟩ := pathGraph_three_exists_seq (isoColoring_isPlusList e hplus)
    (isoColoring_respectsList e ha) (isoColoring_respectsList e hb)
    ⟨e.symm u₁, isoColoring_isVertexUnfrozen e hu₁⟩
    ⟨e.symm u₂, isoColoring_isVertexUnfrozen e hu₂⟩
  exact ⟨seq.map (isoColoring e.symm), seq_of_iso e hseq, by simpa using hlen⟩

private lemma card_eq_length_add_one_of_spanning_path [Fintype W] {H : SimpleGraph W}
    {x y : W} {Q : H.Walk x y} (hQ : Q.IsPath) (hcov : ∀ z : W, z ∈ Q.support) :
    Fintype.card W = Q.length + 1 := by
  classical
  have hto : Q.support.toFinset = Finset.univ := by ext z; simp [hcov z]
  rw [← Finset.card_univ, ← hto, List.toFinset_card_of_nodup hQ.support_nodup,
    Walk.length_support]

private lemma cycleGraph_four_le_neighbors {G : SimpleGraph V} {B : Set V} [Fintype B]
    [DecidableRel (G.induce B).Adj] {v : V} (hvB : v ∈ B)
    {m : ℕ} (hm : 4 ≤ m) (e : G.induce B ≃g cycleGraph m) :
    Fintype.card B = m ∧
    (∀ x : B, (G.induce B).degree x = 2) ∧
    ∃ z₁ z₂ y₁ y₂ : B,
      G.Adj v z₁.1 ∧ G.Adj v z₂.1 ∧ G.Adj z₁.1 y₁.1 ∧ G.Adj z₂.1 y₂.1 ∧
      z₁.1 ≠ z₂.1 ∧ ¬ G.Adj z₁.1 z₂.1 ∧
      y₁.1 ≠ v ∧ y₁.1 ≠ z₁.1 ∧ y₁.1 ≠ z₂.1 ∧
      y₂.1 ≠ v ∧ y₂.1 ≠ z₁.1 ∧ y₂.1 ≠ z₂.1 ∧
      (∀ x : B, G.Adj v x.1 → x = z₁ ∨ x = z₂) ∧
      (∀ x : B, G.Adj z₁.1 x.1 → x.1 = v ∨ x = y₁) ∧
      (∀ x : B, G.Adj z₂.1 x.1 → x.1 = v ∨ x = y₂) := by
  classical
  have hcardB : Fintype.card B = m := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin m)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hdeg_cyc : ∀ i : Fin (r + 4), (cycleGraph (r + 4)).degree i = 2 := fun i ↦
    cycleGraph_degree_three_le (n := r + 1) (v := i)
  have hdegB : ∀ x : B, (G.induce B).degree x = 2 := fun x ↦
    (e.degree_eq x).symm.trans (hdeg_cyc (e x))
  let i₀ : Fin (r + 4) := e ⟨v, hvB⟩
  have hval1 : (1 : Fin (r + 4)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < r + 4)
  have hval2 : (2 : Fin (r + 4)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < r + 4)
  have h2_eq : (2 : Fin (r + 4)) = 1 + 1 :=
    Fin.ext (by rw [Fin.val_add, hval2, hval1, Nat.mod_eq_of_lt (by omega)])
  have hne20 : (2 : Fin (r + 4)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [hval2] at hv; simp at hv
  have hne21 : (2 : Fin (r + 4)) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [hval2, hval1] at hv; omega
  have hne30 : (2 + 1 : Fin (r + 4)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_add, hval2, hval1, Nat.mod_eq_of_lt (by omega)] at hv
    simp at hv
  have hadj_step : ∀ j : Fin (r + 4), (cycleGraph (r + 4)).Adj j (j + 1) := fun j ↦ by
    rw [cycleGraph_adj]; right; abel
  let z₁ := e.symm (i₀ + 1); let z₂ := e.symm (i₀ - 1)
  let y₁ := e.symm (i₀ + 2); let y₂ := e.symm (i₀ - 2)
  have hv_z₁ : (G.induce B).Adj ⟨v, hvB⟩ z₁ :=
    e.map_adj_iff.mp (by simpa [z₁, i₀] using hadj_step i₀)
  have hv_z₂ : (G.induce B).Adj ⟨v, hvB⟩ z₂ :=
    e.map_adj_iff.mp (by
      have h := (hadj_step (i₀ - 1)).symm
      simpa [z₂, i₀, sub_add_cancel] using h)
  have hz₁_y₁ : (G.induce B).Adj z₁ y₁ :=
    e.map_adj_iff.mp (by
      have h := hadj_step (i₀ + 1)
      have heq : i₀ + 1 + 1 = i₀ + 2 := by rw [h2_eq]; abel
      simpa [z₁, y₁, heq] using h)
  have hz₂_y₂ : (G.induce B).Adj z₂ y₂ :=
    e.map_adj_iff.mp (by
      have h := (hadj_step (i₀ - 2)).symm
      have heq : i₀ - 2 + 1 = i₀ - 1 := by rw [h2_eq]; abel
      simpa [z₂, y₂, heq] using h)
  have hz₁₂_ne : z₁ ≠ z₂ := fun h ↦ hne20 <| by
    have h' : i₀ + 1 = i₀ - 1 := e.symm.injective h
    have h'' : (i₀ + 1) - (i₀ - 1) = 0 := sub_eq_zero.mpr h'
    have h2 : (i₀ + 1) - (i₀ - 1) = (2 : Fin (r + 4)) := by rw [h2_eq]; abel
    exact h2 ▸ h''
  have hz₁₂_nadj : ¬ G.Adj z₁.1 z₂.1 := fun h ↦ by
    have hc : (cycleGraph (r + 4)).Adj (i₀ + 1) (i₀ - 1) := by
      simpa [z₁, z₂] using e.map_adj_iff.mpr h
    rw [cycleGraph_adj] at hc
    rcases hc with h1 | h2
    · exact hne21 (by rw [← h1, h2_eq]; abel)
    · have h3 : (2 + 1 : Fin (r + 4)) = 0 := by
        have hsub : (i₀ - 1) - (i₀ + 1) - 1 = 0 := sub_eq_zero.mpr h2
        have hneg : -((i₀ - 1) - (i₀ + 1) - 1) = (2 + 1 : Fin (r + 4)) := by rw [h2_eq]; abel
        rw [← hneg, hsub, neg_zero]
      exact hne30 h3
  have hy₁_ne_v : y₁ ≠ ⟨v, hvB⟩ := fun h ↦ hne20 <| by
    have h' : i₀ + 2 = i₀ := by simpa [y₁, i₀] using congrArg e h
    have hsub : (i₀ + 2) - i₀ = 0 := sub_eq_zero.mpr h'
    simpa [add_sub_cancel_left] using hsub
  have hy₁_ne_z₁ : y₁ ≠ z₁ := hz₁_y₁.ne'
  have hy₁_ne_z₂ : y₁ ≠ z₂ := fun h ↦ hne30 <| by
    have h' : i₀ + 2 = i₀ - 1 := e.symm.injective h
    have hsub : (i₀ + 2) - (i₀ - 1) = 0 := sub_eq_zero.mpr h'
    have hEq : (i₀ + 2) - (i₀ - 1) = (2 + 1 : Fin (r + 4)) := by abel
    exact hEq ▸ hsub
  have hy₂_ne_v : y₂ ≠ ⟨v, hvB⟩ := fun h ↦ hne20 <| by
    have h' : i₀ - 2 = i₀ := by simpa [y₂, i₀] using congrArg e h
    have hsub : i₀ - (i₀ - 2) = 0 := sub_eq_zero.mpr h'.symm
    simpa [sub_sub_cancel] using hsub
  have hy₂_ne_z₁ : y₂ ≠ z₁ := fun h ↦ hne30 <| by
    have h' : i₀ - 2 = i₀ + 1 := e.symm.injective h
    have hsub : (i₀ + 1) - (i₀ - 2) = 0 := sub_eq_zero.mpr h'.symm
    have hEq : (i₀ + 1) - (i₀ - 2) = (2 + 1 : Fin (r + 4)) := by abel
    exact hEq ▸ hsub
  have hy₂_ne_z₂ : y₂ ≠ z₂ := hz₂_y₂.ne'
  refine ⟨hcardB, hdegB, z₁, z₂, y₁, y₂, hv_z₁, hv_z₂, hz₁_y₁, hz₂_y₂,
    fun h ↦ hz₁₂_ne (Subtype.ext h), hz₁₂_nadj,
    fun h ↦ hy₁_ne_v (Subtype.ext h), fun h ↦ hy₁_ne_z₁ (Subtype.ext h),
    fun h ↦ hy₁_ne_z₂ (Subtype.ext h), fun h ↦ hy₂_ne_v (Subtype.ext h),
    fun h ↦ hy₂_ne_z₁ (Subtype.ext h), fun h ↦ hy₂_ne_z₂ (Subtype.ext h),
    fun x hx ↦ adj_eq_or_of_deg_two (hdegB ⟨v, hvB⟩) hv_z₁ hv_z₂ hz₁₂_ne hx,
    fun x hx ↦ (adj_eq_or_of_deg_two (hdegB z₁) hv_z₁.symm hz₁_y₁
      (fun h ↦ hy₁_ne_v h.symm) hx).imp (congrArg Subtype.val) id,
    fun x hx ↦ (adj_eq_or_of_deg_two (hdegB z₂) hv_z₂.symm hz₂_y₂
      (fun h ↦ hy₂_ne_v h.symm) hx).imp (congrArg Subtype.val) id⟩

private lemma cycle_recolor_u_for_extra_color [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj] {v w u : V}
    (hvB : v ∈ B) (hdeg_vB : (G.induce B).degree ⟨v, hvB⟩ = 2)
    (hL_card : (L w).card = 3) (huB : u ∉ B) (hvu : G.Adj v u)
    {a₁ : G.Coloring α} (ha₁ : a₁.RespectsList L) (hu₁ : IsVertexUnfrozen G L a₁ u) :
    ∃ (a₂ : G.Coloring α) (s₂ : List (G.Coloring α)) (cstar : α),
      IsListRecoloringSeqFrom L a₁ a₂ s₂ ∧ a₂.RespectsList L ∧ s₂.length - 1 ≤ 1 ∧
      cstar ∈ listRestrict G L a₂ B ⟨v, hvB⟩ ∧ cstar ∉ L w := by
  classical
  by_cases hsub : ¬ listRestrict G L a₁ B ⟨v, hvB⟩ ⊆ L w
  · obtain ⟨cstar, hc1, hc2⟩ := Finset.not_subset.mp hsub
    exact ⟨a₁, [a₁], cstar, IsListRecoloringSeqFrom.refl ha₁, ha₁, by simp, hc1, hc2⟩
  push Not at hsub
  have hge3 : 3 ≤ (listRestrict G L a₁ B ⟨v, hvB⟩).card := by
    have hp := isPlusListAt_listRestrict a₁ B (v := ⟨v, hvB⟩) (hplus v)
    rw [isPlusListAt_iff, hdeg_vB] at hp; omega
  have hEq : listRestrict G L a₁ B ⟨v, hvB⟩ = L w :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hno_drop : ¬ (a₁ u ∈ L v →
      ∃ u' : V, u' ≠ u ∧ G.Adj v u' ∧ u' ∉ B ∧ a₁ u' = a₁ u) := fun hdrop ↦ by
    have h2 := isPlusListAt_listRestrict_plusTwo_of_drop a₁ B (v := ⟨v, hvB⟩)
      (hplus v) hvu huB hdrop
    rw [isPlusListAt_iff, hdeg_vB, hEq, hL_card] at h2; omega
  push Not at hno_drop
  obtain ⟨hau_Lv, huniq_out⟩ := hno_drop
  have hau_notLw : a₁ u ∉ L w := by
    rw [← hEq]; exact fun h ↦ (mem_listRestrict_iff.mp h).2 u hvu huB rfl
  obtain ⟨a₂, s₂, hs₂, ha₂u, ha₂_o, hl₂⟩ := recolor_step_from_unfrozen ha₁ u hu₁
  have ha₂L := hs₂.2 a₂ (List.mem_of_getLast? hs₂.1.2.2)
  have hau_a₂ : a₁ u ∈ listRestrict G L a₂ B ⟨v, hvB⟩ := by
    refine mem_listRestrict_iff.mpr ⟨hau_Lv, fun z hvz hzB ↦ ?_⟩
    by_cases hzu : z = u
    · exact hzu ▸ ha₂u
    · rw [ha₂_o z hzu]; exact huniq_out z hzu hvz hzB
  exact ⟨a₂, s₂, a₁ u, hs₂, ha₂L, by omega, hau_a₂, hau_notLw⟩

private lemma cycle_unfrozen_v_or_z₁ [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {B : Set V} {v w : V} (hB : G.IsBlock B) (hvB : v ∈ B)
    (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    (hL_eq : ∀ x ∈ B, x ≠ v → L x = L w) (hL_card : (L w).card = 3)
    {z₁ y₁ : B} (hz₁v : z₁.1 ≠ v)
    (hnbr_z₁ : ∀ x : B, G.Adj z₁.1 x.1 → x.1 = v ∨ x = y₁)
    {a₂ : G.Coloring α} {cstar : α}
    (hcstar_in : cstar ∈ listRestrict G L a₂ B ⟨v, hvB⟩) (hcstar_not : cstar ∉ L w)
    {f : (G.induce B).Coloring α} (hf : f.RespectsList (listRestrict G L a₂ B)) :
    IsVertexUnfrozen (G.induce B) (listRestrict G L a₂ B) f ⟨v, hvB⟩ ∨
    IsVertexUnfrozen (G.induce B) (listRestrict G L a₂ B) f z₁ := by
  classical
  by_cases hfv : f ⟨v, hvB⟩ ≠ cstar
  · left
    refine ⟨cstar, hcstar_in, hfv.symm, fun x hx heq ↦ ?_⟩
    have hxv : x.1 ≠ v := (show G.Adj v x.1 from hx).ne'
    have hfx : f x ∈ L w := hL_eq x.1 x.2 hxv ▸ (mem_listRestrict_iff.mp (hf x)).1
    exact hcstar_not (heq ▸ hfx)
  · push Not at hfv
    right
    obtain ⟨c', hc'L, hc'_not⟩ := exists_mem_notMem_finset (S := L w) (T := {f z₁, f y₁})
      (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'_not
    have hz₁_list : listRestrict G L a₂ B z₁ = L w :=
      (listRestrict_eq_of_no_outside_nbr (L := L) a₂ fun x hx ↦
        no_adj_outside_endblock hB huniq z₁.2 hz₁v hx).trans (hL_eq z₁.1 z₁.2 hz₁v)
    refine ⟨c', hz₁_list ▸ hc'L, hc'_not.1, fun x hx heq ↦ ?_⟩
    rcases hnbr_z₁ x hx with hxv | rfl
    · have hxeq : x = ⟨v, hvB⟩ := Subtype.ext hxv
      rw [hxeq, hfv] at heq; exact hcstar_not (heq ▸ hc'L)
    · exact hc'_not.2 heq.symm

private lemma cycle_long_path_arith_bound {n d : ℕ} (hd1 : 1 ≤ d) (hnd : d + 5 ≤ n) :
    2 * (n - 1) + ((3 * (d + 4) ^ 2 + 9 * (d + 4)) / 2 + 35) +
      10 * (n - d) ^ 2 ≤ 10 * n ^ 2 := by
  have hdiv := Nat.div_mul_le_self (3 * (d + 4) ^ 2 + 9 * (d + 4)) 2
  zify [show d ≤ n by omega, show 1 ≤ n by omega] at hdiv ⊢
  nlinarith

private lemma cycle_ih_arith_bound {n m : ℕ} (hm4 : 4 ≤ m) (hmn : m + 1 ≤ n) :
    2 * (n - 1) + 1 + (3 * m ^ 2 + 6 * m) + 10 * (n - (m - 2)) ^ 2 ≤ 10 * n ^ 2 := by
  set d := m - 2
  have hm_d : m = d + 2 := by omega
  have hd2 : 2 ≤ d := by omega
  have hnd : d + 3 ≤ n := by omega
  zify [show d ≤ n by omega, show 1 ≤ n by omega]
  nlinarith

private lemma cycle_p3_arith_bound {n m : ℕ} (hm4 : 4 ≤ m) (hnm : n = m + 1) :
    2 * (n - 1) + 1 + (3 * m ^ 2 + 6 * m) + 12 ≤ 10 * n ^ 2 := by
  have hsub : n - 1 = m := by omega
  nlinarith

private lemma cycle_subcase_long_path [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {B : Set V} [Fintype B] {v u : V}
    (hB : G.IsBlock B) (hvB : v ∈ B) (huniq : ∀ w ∈ B, G.IsCutVertex w → w = v)
    (huB : u ∉ B) (hvu : G.Adj v u)
    {m : ℕ} (hm : 4 ≤ m) (hcardB : Fintype.card B = m)
    {z₁ z₂ y₁ y₂ : B} (hv_z₁ : G.Adj v z₁.1) (hv_z₂ : G.Adj v z₂.1)
    (hz₁₂_ne : z₁.1 ≠ z₂.1)
    (hy₁_ne_v : y₁.1 ≠ v) (hy₁_ne_z₁ : y₁.1 ≠ z₁.1) (hy₁_ne_z₂ : y₁.1 ≠ z₂.1)
    (hy₂_ne_v : y₂.1 ≠ v) (hy₂_ne_z₁ : y₂.1 ≠ z₁.1) (hy₂_ne_z₂ : y₂.1 ≠ z₂.1)
    (hnbr_z₁ : ∀ x : B, G.Adj z₁.1 x.1 → x.1 = v ∨ x = y₁)
    (hnbr_z₂ : ∀ x : B, G.Adj z₂.1 x.1 → x.1 = v ∨ x = y₂)
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (hS_def : S = (B \ ({v, z₁.1} : Set V))ᶜ)
    (hconnS : (G.induce S).Connected) (hcardS : Fintype.card S = Fintype.card V - (m - 2))
    (hcardS4 : 4 ≤ Fintype.card S)
    (hvS : v ∈ S) (hz₁S : z₁.1 ∈ S) (huS : u ∈ S)
    (hdeg_vS : (G.induce S).degree ⟨v, hvS⟩ = 2)
    {y_end : S} {P₀ : (G.induce S).Walk ⟨v, hvS⟩ y_end}
    (hP₀_path : P₀.IsPath) (hy_degS : (G.induce S).degree y_end = 1)
    (hQ_cov : ∀ z : S, z = ⟨z₁.1, hz₁S⟩ ∨ z ∈ P₀.support)
    (hz₁_notP₀ : ⟨z₁.1, hz₁S⟩ ∉ P₀.support)
    (hQ_deg : ∀ z : S, z ≠ ⟨z₁.1, hz₁S⟩ → z ≠ y_end → (G.induce S).degree z = 2)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (T : Set V) [Fintype T] [DecidableRel (G.induce T).Adj],
      Fintype.card T < Fintype.card V →
      (G.induce T).Connected →
      (∃ w : T, 3 ≤ (G.induce T).degree w) →
      ∀ (L' : T → Finset α), IsPlusList (G.induce T) L' 1 →
      ∀ (a' b' : (G.induce T).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce T) L' a' →
        IsColoringUnfrozen (G.induce T) L' b' →
        ∃ seq : List ((G.induce T).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card T ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  have hP₀_len2 : 2 ≤ P₀.length := by
    have hcovQ : ∀ z : S,
        z ∈ (Walk.cons (show (G.induce S).Adj ⟨z₁.1, hz₁S⟩ ⟨v, hvS⟩ from hv_z₁.symm) P₀).support :=
      fun z ↦ by rw [Walk.support_cons, List.mem_cons]; exact hQ_cov z
    have hcard := card_eq_length_add_one_of_spanning_path (hP₀_path.cons hz₁_notP₀) hcovQ
    rw [Walk.length_cons] at hcard; omega
  -- Decompose `P₀ = v - u - u₂ - ... - y_end`.
  obtain ⟨P₁, hP₁_path, hP₁_len, hv_notP₁, hP₀_supp⟩ :
      ∃ P₁ : (G.induce S).Walk ⟨u, huS⟩ y_end,
        P₁.IsPath ∧ 1 ≤ P₁.length ∧ ⟨v, hvS⟩ ∉ P₁.support ∧
        P₀.support = ⟨v, hvS⟩ :: P₁.support := by
    cases P₀ with
    | nil => simp at hP₀_len2
    | @cons _ w _ h₁ r =>
      have hu_eq : w = (⟨u, huS⟩ : S) := by
        have hne : w ≠ (⟨z₁.1, hz₁S⟩ : S) := fun h ↦ hz₁_notP₀ (h ▸ List.mem_cons_of_mem _
          r.start_mem_support)
        exact (adj_eq_or_of_deg_two hdeg_vS
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨z₁.1, hz₁S⟩ from hv_z₁)
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨u, huS⟩ from hvu)
          (fun h ↦ huB (Subtype.mk.inj h ▸ z₁.2)) h₁).resolve_left hne
      subst hu_eq
      have hnd := hP₀_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact ⟨r, hP₀_path.of_cons, by rw [Walk.length_cons] at hP₀_len2; omega, hnd.1, rfl⟩
  obtain ⟨u₂, hu_u₂, hu₂_ne_v, hu₂_ne_u⟩ :
      ∃ u₂ : S, G.Adj u u₂.1 ∧ u₂.1 ≠ v ∧ u₂.1 ≠ u := by
    cases P₁ with
    | nil => simp at hP₁_len
    | cons h₁ r =>
      exact ⟨_, h₁,
        fun h ↦ hv_notP₁ (List.mem_cons_of_mem _ ((Subtype.ext h : _ = (⟨v, hvS⟩ : S)) ▸
          r.start_mem_support)),
        (show G.Adj u _ from h₁).ne'⟩
  have hmem_P₀_iff : ∀ z : V, (z ∉ B ∨ z = v) ↔ ∃ hzS : z ∈ S, ⟨z, hzS⟩ ∈ P₀.support := fun z ↦ by
    constructor
    · intro h
      have hzS : z ∈ S := by
        rw [hS_def]; rintro ⟨hzB, hz⟩
        exact h.elim (fun h1 ↦ h1 hzB) (fun h2 ↦ hz (Set.mem_insert_iff.mpr (Or.inl h2)))
      have hnez₁ : z ≠ z₁.1 := fun h1 ↦ h.elim (fun h2 ↦ h2 (h1 ▸ z₁.2))
        (fun h2 ↦ hv_z₁.ne (h2.symm.trans h1))
      exact ⟨hzS, (hQ_cov ⟨z, hzS⟩).resolve_left fun h1 ↦ hnez₁ (Subtype.mk.inj h1)⟩
    · rintro ⟨hzS, hzP⟩
      by_cases hzv : z = v
      · exact Or.inr hzv
      · left; intro hzB
        have hnez₁ : z ≠ z₁.1 := fun h1 ↦
          hz₁_notP₀ ((Subtype.ext h1 : (⟨z, hzS⟩ : S) = ⟨z₁.1, hz₁S⟩) ▸ hzP)
        rw [hS_def] at hzS; exact hzS ⟨hzB, by simp [hzv, hnez₁]⟩
  have hnotB_nbr_in_S : ∀ z w : V, z ∉ B → G.Adj z w → w ∈ S := fun z w hzB hzw ↦ by
    rw [hS_def]; rintro ⟨hwB, hw⟩
    have hwv : w ≠ v := fun h ↦ hw (Set.mem_insert_iff.mpr (Or.inl h))
    exact hzB (no_adj_outside_endblock hB huniq hwB hwv hzw.symm)
  have hdeg_notB_eq : ∀ z : V, (hzB : z ∉ B) → (hzS : z ∈ S) →
      G.degree z = (G.induce S).degree ⟨z, hzS⟩ := fun z hzB hzS ↦ by
    have h0 : ((G.neighborFinset z).filter (· ∉ S)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw ↦ by
        obtain ⟨hzw, hwS⟩ := Finset.mem_filter.mp hw
        exact hwS (hnotB_nbr_in_S z w hzB ((G.mem_neighborFinset z w).mp hzw)))
    have hd := degree_eq_induce_add_outside (G := G) S ⟨z, hzS⟩
    change G.degree z = (G.induce S).degree ⟨z, hzS⟩ + ((G.neighborFinset z).filter (· ∉ S)).card
      at hd
    omega
  have hu_ne_yend : (⟨u, huS⟩ : S) ≠ y_end := fun h ↦ by
    cases P₁ with
    | nil => simp at hP₁_len
    | cons _ r =>
      have hnd := hP₁_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (h ▸ r.end_mem_support)
  have hdeg_uG : G.degree u = 2 := by
    rw [hdeg_notB_eq u huB huS]
    exact hQ_deg ⟨u, huS⟩ (fun h ↦ huB (Subtype.mk.inj h ▸ z₁.2)) hu_ne_yend
  -- Build the subdivided claw `J = G[J_set]` where `J_set = insert z₂.1 S`.
  have hz₂S : z₂.1 ∉ S := by rw [hS_def]; simp [z₂.2, hv_z₂.ne', hz₁₂_ne.symm]
  let J_set : Set V := insert z₂.1 S
  have hvJ : v ∈ J_set := Set.mem_insert_of_mem _ hvS
  have hz₁J : z₁.1 ∈ J_set := Set.mem_insert_of_mem _ hz₁S
  have hz₂J : z₂.1 ∈ J_set := Set.mem_insert _ _
  have hconnJ : (G.induce J_set).Connected := connected_induce_insert_of_adj hconnS hvS hv_z₂.symm
  have hnot_adj_z₂ : ∀ z : V, z ∉ B → ¬ G.Adj z z₂.1 := fun z hzB h ↦
    hzB (no_adj_outside_endblock hB huniq z₂.2 hv_z₂.ne' h.symm)
  have hdeg_vJ : (G.induce J_set).degree ⟨v, hvJ⟩ = 3 := by
    rw [degree_induce_insert_of_adj hz₂S hvS hv_z₂, hdeg_vS]
  have hdeg_z₁J : (G.induce J_set).degree ⟨z₁.1, hz₁J⟩ = 1 := by
    have hs : (G.induce J_set).neighborFinset ⟨z₁.1, hz₁J⟩ = {⟨v, hvJ⟩} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ show G.Adj z₁.1 z.1 from h.symm ▸ hv_z₁.symm⟩
      have hzB := no_adj_outside_endblock hB huniq z₁.2 hv_z₁.ne' h
      rcases hnbr_z₁ ⟨z.1, hzB⟩ h with hzv | hzy
      · exact hzv
      · exfalso
        have hzy' : z.1 = y₁.1 := Subtype.mk.inj hzy
        rcases Set.mem_insert_iff.mp z.2 with h1 | h2
        · exact hy₁_ne_z₂ (hzy'.symm.trans h1)
        · rw [hS_def] at h2; exact h2 ⟨hzB, by simp [hzy', hy₁_ne_v, hy₁_ne_z₁]⟩
    rw [← (G.induce J_set).card_neighborFinset_eq_degree, hs, Finset.card_singleton]
  have hdeg_z₂J : (G.induce J_set).degree ⟨z₂.1, hz₂J⟩ = 1 := by
    have hs : (G.induce J_set).neighborFinset ⟨z₂.1, hz₂J⟩ = {⟨v, hvJ⟩} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ show G.Adj z₂.1 z.1 from h.symm ▸ hv_z₂.symm⟩
      have hzB := no_adj_outside_endblock hB huniq z₂.2 hv_z₂.ne' h
      rcases hnbr_z₂ ⟨z.1, hzB⟩ h with hzv | hzy
      · exact hzv
      · exfalso
        have hzy' : z.1 = y₂.1 := Subtype.mk.inj hzy
        rcases Set.mem_insert_iff.mp z.2 with h1 | h2
        · exact hy₂_ne_z₂ (hzy'.symm.trans h1)
        · rw [hS_def] at h2; exact h2 ⟨hzB, by simp [hzy', hy₂_ne_v, hy₂_ne_z₁]⟩
    rw [← (G.induce J_set).card_neighborFinset_eq_degree, hs, Finset.card_singleton]
  let fJ : G.induce S →g G.induce J_set :=
    ⟨fun z ↦ ⟨z.1, Set.mem_insert_of_mem _ z.2⟩, fun h ↦ h⟩
  have hfJ_inj : Function.Injective fJ := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  let PJ := P₀.map fJ
  have hy_end_notB : y_end.1 ∉ B := by
    have hv_ne : y_end.1 ≠ v := fun h ↦ by
      have : y_end = ⟨v, hvS⟩ := Subtype.ext h; rw [this, hdeg_vS] at hy_degS; omega
    exact ((hmem_P₀_iff y_end.1).mpr ⟨y_end.2, P₀.end_mem_support⟩).resolve_right hv_ne
  have hdeg_yendJ : (G.induce J_set).degree (fJ y_end) = 1 := by
    change (G.induce (insert z₂.1 S)).degree ⟨y_end.1, Set.mem_insert_of_mem _ y_end.2⟩ = 1
    rw [degree_induce_insert_of_not_adj y_end.2 (hnot_adj_z₂ y_end.1 hy_end_notB), hy_degS]
  -- Move unfrozenness to `z₁.1` in `a` and `b`.
  obtain ⟨a₀, sa, hsa, hua₀, hla⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua z₁.1
  obtain ⟨b₀, sb, hsb, hub₀, hlb⟩ :=
    exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub z₁.1
  have ha₀L := hsa.2 a₀ (List.mem_of_getLast? hsa.1.2.2)
  have hb₀L := hsb.2 b₀ (List.mem_of_getLast? hsb.1.2.2)
  -- Build `a*` on `J` agreeing with `a₀` on `{v, z₁, z₂}` and with `b₀` on `Bᶜ \ {u}`.
  have hLu3 : 3 ≤ (L u).card := by have := isPlusListAt_iff.mp (hplus u); omega
  obtain ⟨col_u, hcol_uL, hcol_u_not⟩ :=
    exists_mem_notMem_finset (S := L u) (T := {a₀ v, b₀ u₂.1})
      (Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcol_u_not
  let fJ_col : J_set → α := fun x ↦
    if x.1 ∈ B then a₀ x.1 else if x.1 = u then col_u else b₀ x.1
  have hv_nbr_J : ∀ x : J_set, G.Adj v x.1 → x.1 ∈ B ∨ x.1 = u := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp x.2 with h1 | h2
    · exact Or.inl (h1 ▸ z₂.2)
    · have hadjS : (G.induce S).Adj ⟨v, hvS⟩ ⟨x.1, h2⟩ := hx
      rcases adj_eq_or_of_deg_two hdeg_vS
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨z₁.1, hz₁S⟩ from hv_z₁)
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨u, huS⟩ from hvu)
          (fun h ↦ huB (Subtype.mk.inj h ▸ z₁.2)) hadjS with h | h
      · exact Or.inl (Subtype.mk.inj h ▸ z₁.2)
      · exact Or.inr (Subtype.mk.inj h)
  have hfJ_val : ∀ {x y : J_set}, (G.induce J_set).Adj x y → fJ_col x ≠ fJ_col y := fun {x y} h ↦ by
    dsimp only [fJ_col]
    by_cases hxB : x.1 ∈ B <;> by_cases hyB : y.1 ∈ B
    · simp only [hxB, hyB, ↓reduceIte]; exact a₀.valid h
    · simp only [hxB, hyB, ↓reduceIte]
      have hxv : x.1 = v := by_contra fun hne ↦
        hyB (no_adj_outside_endblock hB huniq hxB hne h)
      have hyu : y.1 = u := (hv_nbr_J y (hxv ▸ h)).resolve_left hyB
      simp only [hxv, hyu, ↓reduceIte]; exact Ne.symm hcol_u_not.1
    · simp only [hxB, hyB, ↓reduceIte]
      have hyv : y.1 = v := by_contra fun hne ↦
        hxB (no_adj_outside_endblock hB huniq hyB hne h.symm)
      have hxu : x.1 = u := (hv_nbr_J x (hyv ▸ h.symm)).resolve_left hxB
      simp only [hyv, hxu, ↓reduceIte]; exact hcol_u_not.1
    · simp only [hxB, hyB, ↓reduceIte]
      by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
      · exact absurd (hxu.trans hyu.symm) (show G.Adj x.1 y.1 from h).ne
      · simp only [hxu, hyu, ↓reduceIte]
        have hyu₂ : y.1 = u₂.1 := (adj_eq_or_of_deg_two hdeg_uG hvu.symm hu_u₂
          hu₂_ne_v.symm (hxu ▸ h)).resolve_left fun h1 ↦ hyB (h1 ▸ hvB)
        exact hyu₂ ▸ hcol_u_not.2
      · simp only [hxu, hyu, ↓reduceIte]
        have hxu₂ : x.1 = u₂.1 := (adj_eq_or_of_deg_two hdeg_uG hvu.symm hu_u₂
          hu₂_ne_v.symm (hyu ▸ h.symm)).resolve_left fun h1 ↦ hxB (h1 ▸ hvB)
        exact hxu₂ ▸ Ne.symm hcol_u_not.2
      · simp only [hxu, hyu, ↓reduceIte]; exact b₀.valid h
  let astar : (G.induce J_set).Coloring α := Coloring.mk fJ_col hfJ_val
  have hastarL : astar.RespectsList (listRestrict G L a₀ J_set) := fun x ↦ by
    change fJ_col x ∈ listRestrict G L a₀ J_set x; dsimp only [fJ_col]
    by_cases hxB : x.1 ∈ B
    · simp only [hxB, ↓reduceIte]
      exact induce_respectsList_listRestrict ha₀L J_set x
    · simp only [hxB, ↓reduceIte]
      rw [listRestrict_eq_of_no_outside_nbr a₀ fun w hw ↦
        Set.mem_insert_of_mem _ (hnotB_nbr_in_S x.1 w hxB hw)]
      split_ifs with hxu
      · exact hxu ▸ hcol_uL
      · exact hb₀L x.1
  have hu_astar :
      IsVertexUnfrozen (G.induce J_set) (listRestrict G L a₀ J_set) astar ⟨z₁.1, hz₁J⟩ := by
    refine isVertexUnfrozen_of_agree_closedNbr
      (isVertexUnfrozen_induce_of_isVertexUnfrozen hz₁J hua₀)
      (by change fJ_col ⟨z₁.1, hz₁J⟩ = a₀ z₁.1; simp [fJ_col, z₁.2]) fun x hx ↦ ?_
    have hxv : x = ⟨v, hvJ⟩ := adj_eq_of_deg_one hdeg_z₁J hv_z₁.symm hx
    subst hxv; change fJ_col ⟨v, hvJ⟩ = a₀ v; simp [fJ_col, hvB]
  obtain ⟨sJ_sub, hsJ_sub, hlJ_sub⟩ := claw_subdiv_exists_seq hconnJ
    (isPlusList_listRestrict hplus a₀ J_set) (v := ⟨v, hvJ⟩) (w₁ := ⟨z₁.1, hz₁J⟩)
    (w₂ := ⟨z₂.1, hz₂J⟩) (y := fJ y_end) hdeg_vJ hdeg_z₁J hdeg_z₂J hv_z₁ hv_z₂
    (fun h ↦ hz₁₂_ne (Subtype.mk.inj h)) PJ (hP₀_path.map hfJ_inj)
    (by simpa [PJ] using (show 1 ≤ P₀.length by omega)) hdeg_yendJ
    (fun h ↦ by
      rw [Walk.support_map, List.mem_map] at h
      obtain ⟨z, hz, hzx⟩ := h
      have hzx' : z = ⟨z₁.1, hz₁S⟩ := Subtype.ext (congrArg (Subtype.val : J_set → V) hzx)
      exact hz₁_notP₀ (hzx' ▸ hz))
    (fun h ↦ by
      rw [Walk.support_map, List.mem_map] at h
      obtain ⟨z, _, hzy⟩ := h
      have hzy' : z.1 = z₂.1 := congrArg (Subtype.val : J_set → V) hzy
      exact hz₂S (hzy' ▸ z.2))
    (fun z hz hzv hzy ↦ by
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      have hz₀_notB : z₀.1 ∉ B := ((hmem_P₀_iff z₀.1).mpr ⟨z₀.2, hz₀⟩).resolve_right
        fun h ↦ hzv (Subtype.ext h)
      change (G.induce (insert z₂.1 S)).degree ⟨z₀.1, Set.mem_insert_of_mem _ z₀.2⟩ = 2
      rw [degree_induce_insert_of_not_adj z₀.2 (hnot_adj_z₂ z₀.1 hz₀_notB)]
      exact hQ_deg z₀ (fun h ↦ hz₁_notP₀ (h ▸ hz₀)) fun h ↦ hzy (congrArg fJ h))
    (fun z ↦ by
      rcases Set.mem_insert_iff.mp z.2 with h1 | h2
      · exact Or.inr (Or.inl (Subtype.ext h1))
      · rcases hQ_cov ⟨z.1, h2⟩ with h3 | h4
        · exact Or.inl (Subtype.ext (Subtype.mk.inj h3))
        · exact Or.inr (Or.inr (Walk.support_map fJ P₀ ▸
            List.mem_map.mpr ⟨⟨z.1, h2⟩, h4, Subtype.ext rfl⟩)))
    (induce_respectsList_listRestrict ha₀L J_set) hastarL
    ⟨⟨z₁.1, hz₁J⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hz₁J hua₀⟩
    ⟨⟨z₁.1, hz₁J⟩, hu_astar⟩
  obtain ⟨hastarL', sJ, hsJ, hlJ, _⟩ := lift_listRecoloringSeq_of_induce ha₀L hsJ_sub
  let a_mid := overrideColoring a₀ J_set astar hastarL'
  have ha_midL : a_mid.RespectsList L := overrideColoring_respectsList ha₀L astar hastarL'
  have hu_mid : IsVertexUnfrozen G L a_mid z₁.1 :=
    isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen a₀ hastarL' hz₁J hu_astar
  -- Apply `hIH` to `S' = insert u B`.
  let S' : Set V := insert u B
  have hvS' : v ∈ S' := Set.mem_insert_of_mem u hvB
  have hz₁S' : z₁.1 ∈ S' := Set.mem_insert_of_mem u z₁.2
  have hz₂S' : z₂.1 ∈ S' := Set.mem_insert_of_mem u z₂.2
  have huS' : u ∈ S' := Set.mem_insert u B
  have hconnS' : (G.induce S').Connected :=
    connected_induce_insert_of_adj hB.connected hvB hvu.symm
  have hdeg_vS' : 3 ≤ (G.induce S').degree ⟨v, hvS'⟩ := by
    have hsub : ({⟨z₁.1, hz₁S'⟩, ⟨z₂.1, hz₂S'⟩, ⟨u, huS'⟩} : Finset S') ⊆
        (G.induce S').neighborFinset ⟨v, hvS'⟩ := by
      simp [Finset.insert_subset_iff, hv_z₁, hv_z₂, hvu]
    have hc := Finset.card_le_card hsub
    have hne_z₂u : (⟨z₂.1, hz₂S'⟩ : S') ≠ ⟨u, huS'⟩ := fun h ↦ huB (Subtype.mk.inj h ▸ z₂.2)
    have hne_z₁u : z₁.1 ≠ u := fun h ↦ huB (h ▸ z₁.2)
    rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hz₁₂_ne, hne_z₁u]),
      Finset.card_pair hne_z₂u, (G.induce S').card_neighborFinset_eq_degree] at hc
    exact hc
  have hcardS' : Fintype.card S' = m + 1 := by rw [card_insert_set huB, hcardB]
  have hcardJ : Fintype.card J_set = Fintype.card S + 1 := card_insert_set hz₂S
  have hcard_le : m + 1 ≤ Fintype.card V := hcardB ▸ card_lt_of_notMem huB
  have hagreeS' : ∀ z : V, z ∉ S' → a_mid z = b₀ z := fun z hzS' ↦ by
    have hzB : z ∉ B := fun h ↦ hzS' (Set.mem_insert_of_mem u h)
    have hzu : z ≠ u := fun h ↦ hzS' (h ▸ Set.mem_insert u B)
    have hzJ : z ∈ J_set :=
      Set.mem_insert_of_mem _ ((hmem_P₀_iff z).mp (Or.inl hzB)).choose
    rw [overrideColoring_apply_mem a₀ astar hastarL' hzJ]
    change fJ_col ⟨z, hzJ⟩ = b₀ z; simp [fJ_col, hzB, hzu]
  obtain ⟨sS'_sub, hsS'_sub, hlS'_sub⟩ := hIH S' (by omega) hconnS' ⟨⟨v, hvS'⟩, hdeg_vS'⟩
    (listRestrict G L a_mid S') (isPlusList_listRestrict hplus a_mid S')
    (a_mid.induce S') (b₀.induce S')
    (induce_respectsList_listRestrict ha_midL S') (induce_respectsList_agree_outside hb₀L hagreeS')
    ⟨⟨z₁.1, hz₁S'⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hz₁S' hu_mid⟩
    ⟨⟨z₁.1, hz₁S'⟩, listRestrict_congr_outside hagreeS' ▸
      isVertexUnfrozen_induce_of_isVertexUnfrozen hz₁S' hub₀⟩
  obtain ⟨sS', hsS', hlS'⟩ := lift_seq_agree_outside ha_midL hagreeS' hsS'_sub
  refine ⟨((sa ++ sJ.tail) ++ sS'.tail) ++ sb.reverse.tail,
    ((hsa.append hsJ).append hsS').append hsb.reverse, ?_⟩
  rw [hcardJ] at hlJ_sub
  rw [hcardS'] at hlS'_sub
  rw [claim4B_append_length_sub_one ((hsa.append hsJ).append hsS').1.ne_nil
      hsb.reverse.1.ne_nil,
    claim4B_append_length_sub_one (hsa.append hsJ).1.ne_nil hsS'.1.ne_nil,
    claim4B_append_length_sub_one hsa.1.ne_nil hsJ.1.ne_nil, List.length_reverse, hlJ, hlS']
  set n := Fintype.card V
  set d := Fintype.card S - 3
  have hS_eq : Fintype.card S + 1 = d + 4 := by omega
  have hm_eq : m + 1 = n - d := by omega
  rw [hS_eq] at hlJ_sub
  rw [hm_eq] at hlS'_sub
  have hbound := cycle_long_path_arith_bound (n := n) (d := d) (by omega) (by omega)
  omega

/-- Cycle endblock reduction: if an endblock `B` induces a cycle of length `m ≥ 4` with unique
cut vertex `v` whose non-cut vertices share a common `3`-list `L w`, then any two unfrozen
`+1`-list colourings are connected by an `L`-recolouring sequence of length at most `10 * |V|^2`
(given the strong induction hypothesis on smaller connected induced subgraphs of maximum degree
at least `3`). -/
theorem endblock_cycle_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {B : Set V} {v w : V}
    (hB : G.IsBlock B) (hvB : v ∈ B) (hv_cut : G.IsCutVertex v)
    (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    (hL_eq : ∀ x ∈ B, x ≠ v → L x = L w) (hL_card : (L w).card = 3)
    {m : ℕ} (hm : 4 ≤ m) (e : G.induce B ≃g cycleGraph m)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V →
      (G.induce S).Connected →
      (∃ w : S, 3 ≤ (G.induce S).degree w) →
      ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
      ∀ (a' b' : (G.induce S).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce S) L' a' →
        IsColoringUnfrozen (G.induce S) L' b' →
        ∃ seq : List ((G.induce S).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  obtain ⟨hcardB, hdegB, z₁, z₂, y₁, y₂, hv_z₁, hv_z₂, _, _, hz₁₂_ne, _,
    hy₁_ne_v, hy₁_ne_z₁, hy₁_ne_z₂, hy₂_ne_v, hy₂_ne_z₁, hy₂_ne_z₂,
    hnbr_v, hnbr_z₁, hnbr_z₂⟩ := cycleGraph_four_le_neighbors hvB hm e
  obtain ⟨u, huB, hvu⟩ := exists_adj_notMem_of_isCutVertex hB hvB hv_cut
  have hcard_le : m + 1 ≤ Fintype.card V := hcardB ▸ card_lt_of_notMem huB
  obtain ⟨a₁, s₁, hs₁, hua₁, hl₁⟩ := exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua u
  obtain ⟨b₁, sb, hsb, hub₁, hlb⟩ := exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub u
  have ha₁L := hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)
  have hb₁L := hsb.2 b₁ (List.mem_of_getLast? hsb.1.2.2)
  obtain ⟨a₂, s₂, cstar, hs₂, ha₂L, hl₂, hcstar_in, hcstar_not⟩ :=
    cycle_recolor_u_for_extra_color hplus hvB (hdegB ⟨v, hvB⟩) hL_card huB hvu ha₁L hua₁
  -- Build `a'` on `G.induce B` agreeing with `b₁` on `B \ {v}`.
  have hLv_card : 3 ≤ (listRestrict G L a₂ B ⟨v, hvB⟩).card := by
    have hp := isPlusListAt_listRestrict a₂ B (v := ⟨v, hvB⟩) (hplus v)
    rw [isPlusListAt_iff, hdegB ⟨v, hvB⟩] at hp; omega
  obtain ⟨col_v, hcol_vL, hcol_v_not⟩ := exists_mem_notMem_finset
    (S := listRestrict G L a₂ B ⟨v, hvB⟩) (T := {b₁ z₁.1, b₁ z₂.1})
    (Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcol_v_not
  let fB : B → α := fun x ↦ if x.1 = v then col_v else b₁ x.1
  have hfB_val : ∀ {x y : B}, (G.induce B).Adj x y → fB x ≠ fB y := fun {x y} h ↦ by
    dsimp only [fB]
    split_ifs with hxv hyv hyv'
    · exact absurd (hxv.trans hyv.symm) (show G.Adj x.1 y.1 from h).ne
    · rcases hnbr_v y (hxv ▸ h) with rfl | rfl
      · exact hcol_v_not.1
      · exact hcol_v_not.2
    · rcases hnbr_v x (hyv' ▸ h.symm) with rfl | rfl
      · exact Ne.symm hcol_v_not.1
      · exact Ne.symm hcol_v_not.2
    · exact b₁.valid h
  let a' : (G.induce B).Coloring α := Coloring.mk fB hfB_val
  have ha'L : a'.RespectsList (listRestrict G L a₂ B) := fun x ↦ by
    change fB x ∈ listRestrict G L a₂ B x; dsimp only [fB]
    split_ifs with hxv
    · have hxeq : x = ⟨v, hvB⟩ := Subtype.ext hxv
      rw [hxeq]; exact hcol_vL
    · rw [listRestrict_eq_of_no_outside_nbr a₂ fun y hy ↦
        no_adj_outside_endblock hB huniq x.2 hxv hy]
      exact hb₁L x.1
  -- Transport `cycleGraph_exists_seq` along `e.symm : cycleGraph m ≃g G.induce B`.
  have hnotid : ¬ ∀ i j : Fin m,
      listRestrict G L a₂ B (e.symm i) = listRestrict G L a₂ B (e.symm j) := fun hall ↦ by
    have heq := hall (e ⟨v, hvB⟩) (e z₁)
    simp only [RelIso.symm_apply_apply] at heq
    have hz₁L : listRestrict G L a₂ B z₁ = L w :=
      (listRestrict_eq_of_no_outside_nbr (L := L) a₂ fun y hy ↦
        no_adj_outside_endblock hB huniq z₁.2 hv_z₁.ne' hy).trans (hL_eq z₁.1 z₁.2 hv_z₁.ne')
    exact hcstar_not (hz₁L ▸ heq ▸ hcstar_in)
  have hua₂B : IsColoringUnfrozen (G.induce B) (listRestrict G L a₂ B) (a₂.induce B) :=
    (cycle_unfrozen_v_or_z₁ hB hvB huniq hL_eq hL_card hv_z₁.ne' hnbr_z₁ hcstar_in hcstar_not
      (induce_respectsList_listRestrict ha₂L B)).elim (fun h ↦ ⟨⟨v, hvB⟩, h⟩) fun h ↦ ⟨z₁, h⟩
  have hua'B_disj := cycle_unfrozen_v_or_z₁ hB hvB huniq hL_eq hL_card hv_z₁.ne' hnbr_z₁
    hcstar_in hcstar_not ha'L
  have hua'B : IsColoringUnfrozen (G.induce B) (listRestrict G L a₂ B) a' :=
    hua'B_disj.elim (fun h ↦ ⟨⟨v, hvB⟩, h⟩) fun h ↦ ⟨z₁, h⟩
  obtain ⟨u₁B, hu₁B⟩ := hua₂B; obtain ⟨u₂B, hu₂B⟩ := hua'B
  obtain ⟨sC, hsC, hlC⟩ := cycleGraph_exists_seq (by omega : 3 ≤ m)
    (isoColoring_isPlusList e.symm (isPlusList_listRestrict hplus a₂ B)) hnotid
    (a := isoColoring e.symm (a₂.induce B)) (b := isoColoring e.symm a')
    (isoColoring_respectsList e.symm (induce_respectsList_listRestrict ha₂L B))
    (isoColoring_respectsList e.symm ha'L)
    ⟨e u₁B, isoColoring_isVertexUnfrozen e.symm hu₁B⟩
    ⟨e u₂B, isoColoring_isVertexUnfrozen e.symm hu₂B⟩
  obtain ⟨ha'L', s₃, hs₃, hl₃, _⟩ :=
    lift_listRecoloringSeq_of_induce ha₂L (seq_of_iso e.symm hsC)
  let a₃ := overrideColoring a₂ B a' ha'L'
  have ha₃L : a₃.RespectsList L := overrideColoring_respectsList ha₂L a' ha'L'
  have hua₃_disj : IsVertexUnfrozen G L a₃ v ∨ IsVertexUnfrozen G L a₃ z₁.1 :=
    hua'B_disj.imp
      (isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen a₂ ha'L' hvB)
      (isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen a₂ ha'L' z₁.2)
  -- Restrict to `S = (B \ {v, z₁})ᶜ`.
  let S : Set V := (B \ ({v, z₁.1} : Set V))ᶜ
  have hvS : v ∈ S := fun h ↦ h.2 (Set.mem_insert v _)
  have hz₁S : z₁.1 ∈ S := fun h ↦ h.2 (Set.mem_insert_of_mem v rfl)
  have huS : u ∈ S := fun h ↦ huB h.1
  have hS_eq : S = insert z₁.1 ((B \ ({v} : Set V))ᶜ) := by
    ext z
    simp only [S, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hzB : z ∈ B <;> by_cases hzv : z = v <;> by_cases hzz₁ : z = z₁.1 <;>
      simp [hzB, hzv, hzz₁]
  have hconnS : (G.induce S).Connected := by
    rw [hS_eq]
    exact connected_induce_insert_of_adj (connected_induce_compl_endblock_noncut hconn hB hvB huniq)
      (fun h ↦ h.2 rfl) hv_z₁.symm
  have hcardS : Fintype.card S = Fintype.card V - (m - 2) := by
    rw [← hcardB]; exact card_compl_sdiff_pair hvB z₁.2 hv_z₁.ne
  have hagreeS : ∀ z : V, z ∉ S → a₃ z = b₁ z := fun z hzS ↦ by
    have hz : z ∈ B ∧ z ≠ v ∧ z ≠ z₁.1 := by simpa [S, not_or] using hzS
    rw [overrideColoring_apply_mem a₂ a' ha'L' hz.1]
    change fB ⟨z, hz.1⟩ = b₁ z; simp [fB, hz.2.1]
  have hua₃S : IsColoringUnfrozen (G.induce S) (listRestrict G L a₃ S) (a₃.induce S) :=
    hua₃_disj.elim
      (fun h ↦ ⟨⟨v, hvS⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hvS h⟩)
      (fun h ↦ ⟨⟨z₁.1, hz₁S⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hz₁S h⟩)
  have hub₁S : IsColoringUnfrozen (G.induce S) (listRestrict G L a₃ S) (b₁.induce S) :=
    ⟨⟨u, huS⟩, listRestrict_congr_outside hagreeS ▸
      isVertexUnfrozen_induce_of_isVertexUnfrozen huS hub₁⟩
  -- Case 1: `Δ(G[S]) ≥ 3`.
  by_cases hdeg3 : ∃ w' : S, 3 ≤ (G.induce S).degree w'
  · obtain ⟨sS, hsS, hlS⟩ := hIH S (by omega) hconnS hdeg3 (listRestrict G L a₃ S)
      (isPlusList_listRestrict hplus a₃ S) (a₃.induce S) (b₁.induce S)
      (induce_respectsList_listRestrict ha₃L S) (induce_respectsList_agree_outside hb₁L hagreeS)
      hua₃S hub₁S
    obtain ⟨s₄, hs₄, hl₄⟩ := lift_seq_agree_outside ha₃L hagreeS hsS
    refine ⟨(((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail) ++ sb.reverse.tail,
      (((hs₁.append hs₂).append hs₃).append hs₄).append hsb.reverse, ?_⟩
    rw [hcardS] at hlS
    rw [claim4B_append_length_sub_one (((hs₁.append hs₂).append hs₃).append hs₄).1.ne_nil
        hsb.reverse.1.ne_nil,
      claim4B_append_length_sub_one ((hs₁.append hs₂).append hs₃).1.ne_nil hs₄.1.ne_nil,
      claim4B_append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
      claim4B_append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, List.length_reverse, hl₃, hl₄,
      List.length_map]
    have hbound := cycle_ih_arith_bound hm hcard_le
    omega
  -- Case 2: `Δ(G[S]) ≤ 2`.
  · push Not at hdeg3
    have hmaxS : ∀ w' : S, (G.induce S).degree w' ≤ 2 := fun w' ↦ by have := hdeg3 w'; omega
    have hdeg_z₁S : (G.induce S).degree ⟨z₁.1, hz₁S⟩ = 1 := by
      have hs : (G.induce S).neighborFinset ⟨z₁.1, hz₁S⟩ = {⟨v, hvS⟩} := by
        ext z; simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ show G.Adj z₁.1 z.1 from h.symm ▸ hv_z₁.symm⟩
        have hzB := no_adj_outside_endblock hB huniq z₁.2 hv_z₁.ne' h
        rcases hnbr_z₁ ⟨z.1, hzB⟩ h with hzv | hzy
        · exact hzv
        · exfalso; have hzy' : z.1 = y₁.1 := Subtype.mk.inj hzy
          exact z.2 ⟨hzB, by simp [hzy', hy₁_ne_v, hy₁_ne_z₁]⟩
      rw [← (G.induce S).card_neighborFinset_eq_degree, hs, Finset.card_singleton]
    have hdeg_vS : (G.induce S).degree ⟨v, hvS⟩ = 2 := by
      have h2 : ({⟨z₁.1, hz₁S⟩, ⟨u, huS⟩} : Finset S) ⊆ (G.induce S).neighborFinset ⟨v, hvS⟩ := by
        simp [Finset.insert_subset_iff, hv_z₁, hvu]
      have hc := Finset.card_le_card h2
      have hne_z₁u : (⟨z₁.1, hz₁S⟩ : S) ≠ ⟨u, huS⟩ := fun h ↦ huB (Subtype.mk.inj h ▸ z₁.2)
      rw [Finset.card_pair hne_z₁u, (G.induce S).card_neighborFinset_eq_degree] at hc
      have := hmaxS ⟨v, hvS⟩; omega
    obtain ⟨y_end, Q, hQ_path, hQ_len, hy_degS, _, hQ_cov, hQ_deg⟩ :=
      path_of_connected_deg_le_two_of_deg_one hconnS hmaxS hdeg_z₁S
    obtain ⟨P₀, hP₀_path, hP₀_supp, hz₁_notP₀⟩ :
        ∃ P₀ : (G.induce S).Walk ⟨v, hvS⟩ y_end,
          P₀.IsPath ∧ Q.support = ⟨z₁.1, hz₁S⟩ :: P₀.support ∧ ⟨z₁.1, hz₁S⟩ ∉ P₀.support := by
      cases Q with
      | nil => simp at hQ_len
      | cons h₁ r =>
        have hv_eq : _ = (⟨v, hvS⟩ : S) := adj_eq_of_deg_one hdeg_z₁S hv_z₁.symm h₁
        subst hv_eq
        have hnd := hQ_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact ⟨r, hQ_path.of_cons, rfl, hnd.1⟩
    by_cases hcardS3 : Fintype.card S = 3
    -- Subcase 2a: `|S| = 3`, so `G[S] ≃g P_3`.
    · have hcov3 : ∀ z : V, z ∈ S → z = z₁.1 ∨ z = v ∨ z = u := fun z hzS ↦ by
        have hne_vu : (⟨v, hvS⟩ : S) ≠ ⟨u, huS⟩ := fun h ↦ huB (Subtype.mk.inj h ▸ hvB)
        have hne_z₁u : z₁.1 ≠ u := fun h ↦ huB (h ▸ z₁.2)
        have h3 : ({⟨z₁.1, hz₁S⟩, ⟨v, hvS⟩, ⟨u, huS⟩} : Finset S) = Finset.univ :=
          Finset.eq_univ_of_card _ (by
            rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hv_z₁.ne', hne_z₁u]),
              Finset.card_pair hne_vu, hcardS3])
        have hm : (⟨z, hzS⟩ : S) ∈ ({⟨z₁.1, hz₁S⟩, ⟨v, hvS⟩, ⟨u, huS⟩} : Finset S) :=
          h3.symm ▸ Finset.mem_univ _
        simpa [Subtype.ext_iff] using hm
      have hnot_adj_z₁u : ¬ G.Adj z₁.1 u := fun h ↦
        huB (no_adj_outside_endblock hB huniq z₁.2 hv_z₁.ne' h)
      obtain ⟨sS, hsS, hlS⟩ := p3_induce_exists_seq hz₁S hvS huS hv_z₁.symm hvu hnot_adj_z₁u
        (fun h ↦ huB (h ▸ z₁.2)) hcov3 (isPlusList_listRestrict hplus a₃ S)
        (induce_respectsList_listRestrict ha₃L S) (induce_respectsList_agree_outside hb₁L hagreeS)
        hua₃S hub₁S
      obtain ⟨s₄, hs₄, hl₄⟩ := lift_seq_agree_outside ha₃L hagreeS hsS
      refine ⟨(((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail) ++ sb.reverse.tail,
        (((hs₁.append hs₂).append hs₃).append hs₄).append hsb.reverse, ?_⟩
      rw [claim4B_append_length_sub_one (((hs₁.append hs₂).append hs₃).append hs₄).1.ne_nil
          hsb.reverse.1.ne_nil,
        claim4B_append_length_sub_one ((hs₁.append hs₂).append hs₃).1.ne_nil hs₄.1.ne_nil,
        claim4B_append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
        claim4B_append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, List.length_reverse, hl₃, hl₄,
        List.length_map]
      have hbound := cycle_p3_arith_bound hm (by omega : Fintype.card V = m + 1)
      omega
    -- Subcase 2b: `|S| ≥ 4`, use subdivided claw `J` + `hIH` on `insert u B`.
    · have hcardS4 : 4 ≤ Fintype.card S := by rw [hcardS] at hcardS3 ⊢; omega
      exact cycle_subcase_long_path hconn hplus hB hvB huniq huB hvu hm hcardB
        hv_z₁ hv_z₂ hz₁₂_ne hy₁_ne_v hy₁_ne_z₁ hy₁_ne_z₂ hy₂_ne_v hy₂_ne_z₁ hy₂_ne_z₂
        hnbr_z₁ hnbr_z₂ rfl hconnS hcardS hcardS4 hvS hz₁S huS hdeg_vS hP₀_path hy_degS
        (fun z ↦ by have := hQ_cov z; rwa [hP₀_supp, List.mem_cons] at this)
        hz₁_notP₀ hQ_deg ha hb hua hub hIH

end CycleEndblock

end Papers.arxiv_2505_08020
