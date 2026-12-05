module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Properties of `(4, r)`-Graphs and the `k = 4` Circulant Obstruction (`sec:conc`)

This module formalizes Section 6 (`sec:conc`) of Skottova and Steiner (*Critical edge sets in
vertex-critical graphs*, `arXiv:2508.08703`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

1. **The `k = 4` circulant obstruction (line 824)**:
   - `Papers.arxiv_2508_08703.distSet_four_eq`: for `m ≥ 2`, `distSet 4 m q = distSet1 m`
     (both `distSet2 4 m q` and `distSet3 4 m q` are empty).
   - `Papers.arxiv_2508_08703.critCirculant_four_colorable`: for `m ≥ 2` and even `q ≥ 2`,
     `critCirculant 4 m q` is `3`-colorable via an explicit 3-block parity coloring.
   - `Papers.arxiv_2508_08703.critCirculant_four_chromaticNumber`: for `m ≥ 2` and even `q ≥ 2`,
     `(critCirculant 4 m q).chromaticNumber = 3`.
2. **Properties of `(4, r)`-graphs (Proposition `4-r-properties`)**:
   - `Papers.arxiv_2508_08703.isKRGraph_four_isEdgeConnected`,
     `Papers.arxiv_2508_08703.isKRGraph_four_edgeConnectivity`,
     `Papers.arxiv_2508_08703.isKRGraph_four_minDegree`: every `(4, r)`-graph has
     edge-connectivity and minimum degree at least `3 * r + 3`.
   - `Papers.arxiv_2508_08703.isKRGraph_four_maxDegree_le`: for `r ≥ 1`, every `(4, r)`-graph
     on a finite vertex type `V` has maximum degree at most `Fintype.card V - (2 * r + 3)`.
   - `Papers.arxiv_2508_08703.isKRGraph_four_card_ge`: for `r ≥ 1`, every `(4, r)`-graph on a
     finite vertex type `V` has order at least `5 * r + 6`.
   - `Papers.arxiv_2508_08703.fourRProperties`: combined summary statement matching Proposition
     `4-r-properties`.

## Source correspondence

Corresponds to Section 6 (`sec:conc`), lines 824–834 (Remark on `k = 4, m ≥ 2` and Proposition
`4-r-properties`), of `main.tex` (`arXiv:2508.08703`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph

/-! ### 1. The `k = 4` Circulant Obstruction -/

section FourCirculant

/-- For `m ≥ 2`, the distance set `distSet 4 m q` equals `distSet1 m` (`distSet2 4 m q` and
`distSet3 4 m q` are empty). -/
theorem distSet_four_eq {m : ℕ} (hm : 2 ≤ m) (q : ℕ) : distSet 4 m q = distSet1 m := by
  ext d
  simp only [mem_distSet_iff, mem_distSet2_iff, mem_distSet3_iff]
  constructor
  · rintro (h1 | ⟨q', _, h2⟩ | ⟨_, q', _, h3⟩)
    · exact h1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at h2
      simp only [Nat.sub_self, zero_mul, zero_add] at h2
      omega
    · omega
  · exact Or.inl

/-- Three-block parity color assignment on `ZMod (orderN 4 m q)` for `critCirculant 4 m q`. -/
def critCirculantFourColorFun (m q : ℕ) (x : ZMod (orderN 4 m q)) : Fin 3 :=
  if x.val < 4 * m then
    if x.val % 2 = 0 then 0 else 1
  else if x.val < 8 * m then
    if x.val % 2 = 0 then 0 else 2
  else
    if x.val % 2 = 0 then 1 else 2

/-- Definitional expansion of `critCirculantFourColorFun`. -/
lemma critCirculantFourColorFun_def (m q : ℕ) (x : ZMod (orderN 4 m q)) :
    critCirculantFourColorFun m q x =
      if x.val < 4 * m then
        if x.val % 2 = 0 then 0 else 1
      else if x.val < 8 * m then
        if x.val % 2 = 0 then 0 else 2
      else
        if x.val % 2 = 0 then 1 else 2 :=
  rfl

private lemma orderN_four_spec (m q : ℕ) (hq2 : 2 ≤ q) (hq : Even q) :
    12 * m + 1 ≤ orderN 4 m q ∧ Odd (orderN 4 m q) := by
  have hper : periodLen 4 m = 6 * m := periodLen_of_even (by decide)
  have hN_eq : orderN 4 m q = q * (6 * m) + 1 := by
    rw [orderN_def, hper]
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨t, rfl⟩ := hq
  refine ⟨t * (6 * m), ?_⟩
  rw [hN_eq]
  ring

private lemma critCirculantFourColorFun_ne_of_lt {m q : ℕ} (hq2 : 2 ≤ q) (hq : Even q)
    {u v : ZMod (orderN 4 m q)} (huv : u.val < v.val)
    (hcd : ZMod.cyclicDist u v ∈ distSet1 m) :
    critCirculantFourColorFun m q u ≠ critCirculantFourColorFun m q v := by
  obtain ⟨hN_ge, hN_odd⟩ := orderN_four_spec m q hq2 hq
  have hbN : v.val < orderN 4 m q := ZMod.val_lt v
  have hN_mod : orderN 4 m q % 2 = 1 := Nat.odd_iff.mp hN_odd
  have hcd_eq : ZMod.cyclicDist u v =
      min (v.val - u.val) (orderN 4 m q - (v.val - u.val)) := by
    have hsub : v = u + ((v.val - u.val : ℕ) : ZMod (orderN 4 m q)) := by
      rw [Nat.cast_sub huv.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    conv_lhs => rw [ZMod.cyclicDist_comm, hsub]
    exact ZMod.cyclicDist_add_natCast_right u (by omega)
  rw [mem_distSet1_iff] at hcd
  rcases hcd with ⟨hodd, hlt⟩
  have hmod1 : ZMod.cyclicDist u v % 2 = 1 := Nat.odd_iff.mp hodd
  rw [hcd_eq] at hlt hmod1
  dsimp only [critCirculantFourColorFun]
  by_cases hwrap : v.val - u.val ≤ orderN 4 m q - (v.val - u.val)
  · rw [min_eq_left hwrap] at hlt hmod1
    split_ifs <;> omega
  · have hwrap' : orderN 4 m q - (v.val - u.val) ≤ v.val - u.val := le_of_not_ge hwrap
    rw [min_eq_right hwrap'] at hlt hmod1
    split_ifs <;> omega

/-- For `m ≥ 2` and even `q ≥ 2`, the circulant graph `critCirculant 4 m q` is `3`-colorable. -/
theorem critCirculant_four_colorable {m q : ℕ} (hm : 2 ≤ m) (hq2 : 2 ≤ q) (hq : Even q) :
    (critCirculant 4 m q).Colorable 3 := by
  refine ⟨Coloring.mk (critCirculantFourColorFun m q) fun {x y} hadj ↦ ?_⟩
  rw [critCirculant_adj_iff (by decide) (by omega) hq2 hq, distSet_four_eq hm q] at hadj
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact critCirculantFourColorFun_ne_of_lt hq2 hq hlt hadj
  · have hxy : x = y := ZMod.val_injective (orderN 4 m q) heq
    rw [hxy, ZMod.cyclicDist_self, mem_distSet1_iff] at hadj
    exact absurd hadj.1 (by decide)
  · rw [ZMod.cyclicDist_comm] at hadj
    exact (critCirculantFourColorFun_ne_of_lt hq2 hq hgt hadj).symm

/-- For `m ≥ 2` and even `q ≥ 2`, the circulant graph `critCirculant 4 m q` has chromatic
number `3`. -/
theorem critCirculant_four_chromaticNumber {m q : ℕ} (hm : 2 ≤ m) (hq2 : 2 ≤ q) (hq : Even q) :
    (critCirculant 4 m q).chromaticNumber = 3 := by
  apply le_antisymm
  · exact (critCirculant_four_colorable hm hq2 hq).chromaticNumber_le
  · obtain ⟨hN_ge12, hN_odd⟩ := orderN_four_spec m q hq2 hq
    have hN_ge : 3 ≤ orderN 4 m q := by omega
    have h1_mem : 1 ∈ distSet 4 m q := by
      rw [distSet_four_eq hm q, mem_distSet1_iff]
      exact ⟨by decide, by omega⟩
    let f : cycleGraph (orderN 4 m q) →g critCirculant 4 m q :=
      { toFun := fun i ↦ (i.val : ZMod (orderN 4 m q))
        map_rel' := by
          intro u v hadj
          have h1_val : (1 : Fin (orderN 4 m q)).val = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          have hadj_succ : ∀ a b : Fin (orderN 4 m q), b = a + 1 →
              (b.val : ZMod (orderN 4 m q)) - (a.val : ZMod (orderN 4 m q)) = 1 := by
            intro a b rfl
            have hb_cast : ((a + 1).val : ZMod (orderN 4 m q)) =
                (a.val : ZMod (orderN 4 m q)) + 1 := by
              rw [Fin.val_add, h1_val, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
            rw [hb_cast, add_sub_cancel_left]
          rw [critCirculant_adj_iff (by decide) (by omega) hq2 hq]
          have hcd_one : ZMod.cyclicDist (u.val : ZMod (orderN 4 m q))
              (v.val : ZMod (orderN 4 m q)) = 1 := by
            rw [cyclicDist_eq_iff_sub (by omega : 1 ≤ orderN 4 m q / 2), Nat.cast_one]
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hvu | huv
            · exact Or.inr (hadj_succ u v hvu)
            · exact Or.inl (hadj_succ v u huv)
          exact hcd_one ▸ h1_mem }
    have hcyc : (cycleGraph (orderN 4 m q)).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd (orderN 4 m q) (by omega) hN_odd
    simpa [hcyc] using chromaticNumber_mono_of_hom f

end FourCirculant

/-! ### 2. Properties of `(4, r)`-Graphs -/

section FourRProperties

private def permFixEquiv (a b : Fin 3) :
    {π : Equiv.Perm (Fin 3) // π a = b} ≃ Equiv.Perm (Fin 2) where
  toFun π := (Equiv.Perm.decomposeFin (Equiv.swap 0 b * π.1 * Equiv.swap 0 a)).2
  invFun e :=
    ⟨Equiv.swap 0 b * Equiv.Perm.decomposeFin.symm (0, e) * Equiv.swap 0 a, by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_apply_left]⟩
  left_inv π := by
    apply Subtype.ext
    set π₀ := Equiv.swap 0 b * π.1 * Equiv.swap 0 a
    have hπ₀_zero : π₀ 0 = 0 := by simp [π₀, π.2]
    have hf : (Equiv.Perm.decomposeFin π₀).1 = 0 := by
      set d := Equiv.Perm.decomposeFin π₀
      have h0 : Equiv.Perm.decomposeFin.symm (d.1, d.2) 0 = 0 := by
        rw [Prod.mk.eta, Equiv.Perm.decomposeFin.symm_apply_apply, hπ₀_zero]
      rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
      exact h0
    have hsymm : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin π₀).2) = π₀ := by
      conv_lhs => rw [← hf]
      exact Equiv.Perm.decomposeFin.symm_apply_apply π₀
    dsimp only
    rw [hsymm]
    ext x
    simp [π₀, mul_assoc]
  right_inv e := by
    dsimp only
    have hmul : Equiv.swap 0 b * (Equiv.swap 0 b * Equiv.Perm.decomposeFin.symm (0, e) *
        Equiv.swap 0 a) * Equiv.swap 0 a = Equiv.Perm.decomposeFin.symm (0, e) := by
      ext x
      simp [mul_assoc]
    rw [hmul, Equiv.Perm.decomposeFin.apply_symm_apply]

private lemma sum_ite_perm_fin_three_eq (a b : Fin 3) :
    (∑ π : Equiv.Perm (Fin 3), if π a = b then (1 : ℕ) else 0) = 2 := by
  classical
  have h1 : (∑ π : Equiv.Perm (Fin 3), if π a = b then (1 : ℕ) else 0) =
      Fintype.card {π : Equiv.Perm (Fin 3) // π a = b} := by
    rw [Fintype.card_subtype, Finset.card_filter]
  rw [h1, Fintype.card_congr (permFixEquiv a b), Fintype.card_perm, Fintype.card_fin]
  decide

/-- Every `(4, r)`-graph is `(3 * r + 3)`-edge-connected. -/
theorem isKRGraph_four_isEdgeConnected {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hG : IsKRGraph G 4 r) : G.IsEdgeConnected (3 * r + 3) := by
  classical
  rw [SimpleGraph.isEdgeConnected_iff]
  intro s hs
  by_contra hnp
  rw [SimpleGraph.Preconnected] at hnp
  push Not at hnp
  obtain ⟨u₀, v₀, huv⟩ := hnp
  let H := G.deleteEdges s
  let X : Set V := {w : V | H.Reachable u₀ w}
  have hu₀X : u₀ ∈ X := Reachable.refl u₀
  have hv₀X : v₀ ∉ X := huv
  obtain ⟨_, hvc⟩ := isVertexCritical_succ_iff_colorable.mp hG.1
  obtain ⟨cX⟩ := hvc v₀
  obtain ⟨cY⟩ := hvc u₀
  let col (π : Equiv.Perm (Fin 3)) (w : V) : Fin 3 :=
    if hw : w ∈ X then cX ⟨w, fun h ↦ hv₀X (h ▸ hw)⟩
    else π (cY ⟨w, fun h ↦ hw (h ▸ hu₀X)⟩)
  have hs_le : s.encard ≤ ((3 * r + 3 : ℕ) : ℕ∞) := hs.le.trans (by norm_cast)
  have hs_fin : s.Finite := Set.finite_of_encard_le_coe hs_le
  let sFin : Finset (Sym2 V) := hs_fin.toFinset
  let E_XY : Finset (Sym2 V) :=
    sFin.filter fun e ↦ e ∈ G.edgeSet ∧ ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)
  have hs_card : sFin.card ≤ 3 * r + 2 := by
    have hlt : (sFin.card : ℕ∞) < ((3 * r + 3 : ℕ) : ℕ∞) := by
      rw [← hs_fin.encard_eq_coe_toFinset_card]
      exact by simpa using hs
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
  have hE_card : E_XY.card ≤ 3 * r + 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hs_card
  have hmem_E_XY : ∀ {u v : V}, G.Adj u v → u ∈ X → v ∉ X → s(u, v) ∈ E_XY := by
    intro u v huv_G huX hvX
    have hs_mem : s(u, v) ∈ s := by
      by_contra hns
      exact hvX (huX.trans (deleteEdges_adj.mpr ⟨huv_G, hns⟩).reachable)
    exact Finset.mem_filter.mpr ⟨hs_fin.mem_toFinset.mpr hs_mem, huv_G, u, huX, v, hvX, rfl⟩
  let isMono (π : Equiv.Perm (Fin 3)) : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v ↦ col π u = col π v, fun _ _ ↦ propext eq_comm⟩
  let bad (π : Equiv.Perm (Fin 3)) : Finset (Sym2 V) := E_XY.filter (isMono π)
  have hr_le : ∀ π : Equiv.Perm (Fin 3), r + 1 ≤ (bad π).card := by
    intro π
    by_contra hlt
    have hcol : (G.deleteEdges (bad π : Set (Sym2 V))).Colorable 3 := by
      refine ⟨Coloring.mk (col π) fun {u v} huv heq ↦ ?_⟩
      obtain ⟨huv_G, hn_bad⟩ := deleteEdges_adj.mp huv
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · have heq' : cX ⟨u, fun h ↦ hv₀X (h ▸ hu)⟩ = cX ⟨v, fun h ↦ hv₀X (h ▸ hv)⟩ := by
          simpa [col, hu, hv] using heq
        exact cX.valid (induce_adj.mpr huv_G) heq'
      · apply hn_bad
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hmem_E_XY huv_G hu hv, by simpa [isMono] using heq⟩
      · apply hn_bad
        rw [Finset.mem_coe, Finset.mem_filter, Sym2.eq_swap]
        exact ⟨hmem_E_XY huv_G.symm hv hu, by simpa [isMono, Sym2.eq_swap] using heq⟩
      · have heq' : π (cY ⟨u, fun h ↦ hu (h ▸ hu₀X)⟩) = π (cY ⟨v, fun h ↦ hv (h ▸ hu₀X)⟩) := by
          simpa [col, hu, hv] using heq
        exact cY.valid (induce_adj.mpr huv_G) (π.injective heq')
    exact (isKRGraph_iff_finset (by omega)).mp hG |>.2 (bad π) (by omega) hcol
  have hsum_lo : 6 * (r + 1) ≤ ∑ π : Equiv.Perm (Fin 3), (bad π).card := by
    calc 6 * (r + 1)
        = ∑ _π : Equiv.Perm (Fin 3), (r + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, show Nat.factorial 3 = 6 by decide]
      _ ≤ ∑ π : Equiv.Perm (Fin 3), (bad π).card :=
          Finset.sum_le_sum fun π _ ↦ hr_le π
  have hsum_eq : ∑ π : Equiv.Perm (Fin 3), (bad π).card = 2 * E_XY.card := by
    simp only [bad, Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ e ∈ E_XY, ∑ π : Equiv.Perm (Fin 3), (if isMono π e then 1 else 0)
        = ∑ e ∈ E_XY, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          obtain ⟨_, _, u, huX, v, hvX, rfl⟩ := Finset.mem_filter.mp he
          let a := cY ⟨v, fun h ↦ hvX (h ▸ hu₀X)⟩
          let b := cX ⟨u, fun h ↦ hv₀X (h ▸ huX)⟩
          have h_if : ∀ π : Equiv.Perm (Fin 3),
              (if isMono π s(u, v) then (1 : ℕ) else 0) = if π a = b then 1 else 0 := by
            intro π
            simp only [isMono, Sym2.lift_mk, col, huX, hvX, ↓reduceDIte]
            congr 1
            exact propext eq_comm
          simp_rw [h_if]
          exact sum_ite_perm_fin_three_eq a b
      _ = 2 * E_XY.card := by simp [Nat.mul_comm]
  omega

/-- Every `(4, r)`-graph has edge-connectivity at least `3 * r + 3`. -/
theorem isKRGraph_four_edgeConnectivity {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hG : IsKRGraph G 4 r) : ((3 * r + 3 : ℕ) : ℕ∞) ≤ G.edgeConnectivity :=
  isEdgeConnected_iff_le_edgeConnectivity.mp (isKRGraph_four_isEdgeConnected hG)

/-- Every `(4, r)`-graph on a finite vertex type has minimum degree at least `3 * r + 3`. -/
theorem isKRGraph_four_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : IsKRGraph G 4 r) : 3 * r + 3 ≤ G.minDegree := by
  have hcard : 2 ≤ Fintype.card V := (hG.succ_mul_pred_le_card_sub_one (by decide)).1
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : ((3 * r + 3 : ℕ) : ℕ∞) ≤ (G.minDegree : ℕ∞) :=
    (isKRGraph_four_isEdgeConnected hG).le_minDegree
  exact Nat.cast_le.mp hle

private def adjChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => G.Adj a b ∧ adjChain G (b :: t)

private lemma adjChain_tail {V : Type*} {G : SimpleGraph V} {a b : V} {t : List V}
    (h : adjChain G (a :: b :: t)) : adjChain G t := by
  cases t with
  | nil => trivial
  | cons _ _ => exact h.2.2

private lemma adjChain_append_singleton {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) {z : V},
      adjChain G L → G.Adj (L.getLast hL) z → adjChain G (L ++ [z])
  | [], hL, _, _, _ => absurd rfl hL
  | [_], _, _, _, hadj => ⟨hadj, trivial⟩
  | _ :: b :: t, _, _, hchain, hadj =>
    ⟨hchain.1, adjChain_append_singleton (b :: t) (List.cons_ne_nil _ _) hchain.2 hadj⟩

private lemma adjChain_dropLast {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V), adjChain G L → adjChain G L.dropLast
  | [] => fun _ ↦ trivial
  | [_] => fun _ ↦ trivial
  | [_, _] => fun _ ↦ trivial
  | _ :: b :: c :: t => fun h ↦ ⟨h.1, adjChain_dropLast (b :: c :: t) h.2⟩

private lemma two_mul_card_le_length_add_one_of_adjChain {V : Type*} {G : SimpleGraph V}
    (L : List V) (hchain : adjChain G L) (I : Finset V) (hsub : ∀ z ∈ I, z ∈ L)
    (hindep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : 2 * I.card ≤ L.length + 1 := by
  classical
  let rec go : ∀ (L : List V), adjChain G L → ∀ (I : Finset V),
      (∀ z ∈ I, z ∈ L) → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 2 * I.card ≤ L.length + 1
    | [], _, I, hsub, _ => by
      have hI : I = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by simpa using hsub z hz
      simp [hI]
    | [a], _, I, hsub, _ => by
      have hI : I ⊆ {a} := fun z hz ↦ Finset.mem_singleton.mpr (by simpa using hsub z hz)
      have hle : I.card ≤ 1 := (Finset.card_le_card hI).trans (Finset.card_singleton a).le
      simp only [List.length_singleton]
      omega
    | a :: b :: t, hchain, I, hsub, hindep => by
      have hsub_t : ∀ z ∈ (I \ {a, b}), z ∈ t := fun z hz ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
        have hmem := hsub z hz.1
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | rfl | ht
        · exact absurd rfl (fun h ↦ hz.2 (Or.inl h))
        · exact absurd rfl (fun h ↦ hz.2 (Or.inr h))
        · exact ht
      have hindep_t : ∀ x ∈ (I \ {a, b}), ∀ y ∈ (I \ {a, b}), ¬ G.Adj x y :=
        fun x hx y hy ↦ hindep x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
      have ih := go t (adjChain_tail hchain) (I \ {a, b}) hsub_t hindep_t
      have hinter : (I ∩ {a, b}).card ≤ 1 := by
        by_contra hgt
        have ha : a ∈ I := by
          by_contra hna
          have hsub1 : I ∩ {a, b} ⊆ {b} := by
            intro z hz
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz.2 with rfl | rfl
            · exact absurd hz.1 hna
            · rfl
          have := (Finset.card_le_card hsub1).trans (Finset.card_singleton b).le
          omega
        have hb : b ∈ I := by
          by_contra hnb
          have hsub1 : I ∩ {a, b} ⊆ {a} := by
            intro z hz
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz.2 with rfl | rfl
            · rfl
            · exact absurd hz.1 hnb
          have := (Finset.card_le_card hsub1).trans (Finset.card_singleton a).le
          omega
        exact hindep a ha b hb hchain.1
      have hcard : I.card = (I ∩ {a, b}).card + (I \ {a, b}).card :=
        (Finset.card_inter_add_card_sdiff I {a, b}).symm
      simp only [List.length_cons]
      omega
  exact go L hchain I hsub hindep

/-- Every `(4, r)`-graph with `r ≥ 1` on a finite vertex type `V` has maximum degree at most
`Fintype.card V - (2 * r + 3)`. -/
theorem isKRGraph_four_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hG : IsKRGraph G 4 r) :
    G.maxDegree ≤ Fintype.card V - (2 * r + 3) := by
  classical
  by_contra hgt
  obtain ⟨_, hbound⟩ := hG.succ_mul_pred_le_card_sub_one (by decide)
  have hcard_ge : 3 * r + 4 ≤ Fintype.card V := by
    have : (r + 1) * (4 - 1) = 3 * r + 3 := by ring
    omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hntV : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀_deg⟩ := G.exists_maximal_degree_vertex
  have hv₀_ge : Fintype.card V ≤ G.degree v₀ + (2 * r + 2) := by omega
  let W : Finset V := Finset.univ.filter fun w ↦ w ≠ v₀ ∧ ¬ G.Adj v₀ w
  have hW_card : W.card ≤ 2 * r + 1 := by
    have hpart : Finset.univ = insert v₀ (G.neighborFinset v₀ ∪ W) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, mem_neighborFinset,
        Finset.mem_filter, true_and, true_iff, W]
      tauto
    have hdisj1 : v₀ ∉ G.neighborFinset v₀ ∪ W := by
      simp [G.notMem_neighborFinset_self, W]
    have hdisj2 : Disjoint (G.neighborFinset v₀) W := by
      rw [Finset.disjoint_left]
      intro w hwN hwW
      simp only [mem_neighborFinset] at hwN
      simp only [Finset.mem_filter, W] at hwW
      exact hwW.2.2 hwN
    have hsum_card : Fintype.card V = 1 + G.degree v₀ + W.card := by
      rw [← Finset.card_univ, hpart, Finset.card_insert_of_notMem hdisj1,
        Finset.card_union_of_disjoint hdisj2, card_neighborFinset_eq_degree]
      omega
    omega
  obtain ⟨_, hvc⟩ := isVertexCritical_succ_iff_colorable.mp hG.1
  have hW_ne : W.Nonempty := by
    by_contra hW_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hW_empty
    obtain ⟨u, hu⟩ := exists_ne v₀
    obtain ⟨C⟩ := hvc u
    let col' (x : V) : Fin 3 := if hx : x = u then C ⟨v₀, hu.symm⟩ else C ⟨x, hx⟩
    let R : Finset (Sym2 V) := {s(u, v₀)}
    have hcolR : (G.deleteEdges (R : Set (Sym2 V))).Colorable 3 := by
      refine ⟨Coloring.mk col' fun {x y} hxy heq ↦ ?_⟩
      obtain ⟨hxy_G, hns⟩ := deleteEdges_adj.mp hxy
      rw [Finset.mem_coe, Finset.mem_singleton] at hns
      dsimp only [col'] at heq
      split_ifs at heq with hx hy hy
      · exact G.ne_of_adj hxy_G (hx.trans hy.symm)
      · have hy_v₀ : y ≠ v₀ := fun h ↦ hns (by simp [hx, h])
        have hadj_v₀ : G.Adj v₀ y := by
          by_contra hnadj
          have hyW : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_v₀, hnadj⟩
          rw [hW_empty] at hyW
          exact Finset.notMem_empty _ hyW
        exact C.valid (induce_adj.mpr hadj_v₀) heq
      · have hx_v₀ : x ≠ v₀ := fun h ↦ hns (by simp [hy, h, Sym2.eq_swap])
        have hadj_v₀ : G.Adj v₀ x := by
          by_contra hnadj
          have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_v₀, hnadj⟩
          rw [hW_empty] at hxW
          exact Finset.notMem_empty _ hxW
        exact C.valid (induce_adj.mpr hadj_v₀.symm) heq
      · exact C.valid (induce_adj.mpr hxy_G) heq
    exact (isKRGraph_iff_finset (by omega)).mp hG |>.2 R (by simp [R, hr]) hcolR
  have hW_indep : ∀ w ∈ W, ∃ I : Finset V,
      I ⊆ W ∧ (∀ z ∈ I, G.Adj w z) ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ r + 1 ≤ I.card := by
    intro w hw
    have hw_ne : w ≠ v₀ := (Finset.mem_filter.mp hw).2.1
    have hw_nadj : ¬ G.Adj v₀ w := (Finset.mem_filter.mp hw).2.2
    obtain ⟨C⟩ := hvc w
    let c₀ : Fin 3 := C ⟨v₀, hw_ne.symm⟩
    let I : Finset V := Finset.univ.filter fun z ↦ ∃ hz : z ≠ w, G.Adj w z ∧ C ⟨z, hz⟩ = c₀
    refine ⟨I, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨_, hz_ne, hwz, hcol⟩ := Finset.mem_filter.mp hz
      have hzv₀ : z ≠ v₀ := fun h ↦ hw_nadj (h ▸ hwz.symm)
      have hnadj_v₀ : ¬ G.Adj v₀ z := fun hadj ↦ C.valid (induce_adj.mpr hadj) hcol.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv₀, hnadj_v₀⟩
    · intro z hz
      exact (Finset.mem_filter.mp hz).2.2.1
    · intro x hx y hy hxy
      obtain ⟨_, hx_ne, _, hx_col⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hy_ne, _, hy_col⟩ := Finset.mem_filter.mp hy
      exact C.valid (induce_adj.mpr hxy) (hx_col.trans hy_col.symm)
    · let R : Finset (Sym2 V) := I.image fun z ↦ s(w, z)
      have hR_le : R.card ≤ I.card := Finset.card_image_le
      have hcolR : (G.deleteEdges (R : Set (Sym2 V))).Colorable 3 := by
        let col' (z : V) : Fin 3 := if hz : z = w then c₀ else C ⟨z, hz⟩
        refine ⟨Coloring.mk col' fun {x y} hxy heq ↦ ?_⟩
        obtain ⟨hxy_G, hns⟩ := deleteEdges_adj.mp hxy
        dsimp only [col'] at heq
        split_ifs at heq with hx hy hy
        · exact G.ne_of_adj hxy_G (hx.trans hy.symm)
        · apply hns
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx ▸ hxy_G, heq.symm⟩, ?_⟩
          simp [hx]
        · apply hns
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy ▸ hxy_G.symm, heq⟩, ?_⟩
          simp [hy, Sym2.eq_swap]
        · exact C.valid (induce_adj.mpr hxy_G) heq
      by_contra hlt
      exact (isKRGraph_iff_finset (by omega)).mp hG |>.2 R (by omega) hcolR
  let S : Set ℕ := {n : ℕ | ∃ L : List V,
    L.Nodup ∧ (∀ v ∈ L, v ∈ W) ∧ adjChain G L ∧ L.length = n}
  have hS_ne : S.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    refine ⟨1, [w₀], List.nodup_singleton w₀, ?_, trivial, rfl⟩
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact hw₀
  have hS_bdd : BddAbove S := by
    refine ⟨W.card, ?_⟩
    rintro n ⟨L, hnodup, hL_W, _, rfl⟩
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun v hv ↦ hL_W v (List.mem_toFinset.mp hv)
  obtain ⟨L, hnodup, hL_W, hchain, hlen⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hL_pos : 1 ≤ L.length := by
    rw [hlen]
    obtain ⟨w₀, hw₀⟩ := hW_ne
    exact le_csSup hS_bdd ⟨[w₀], List.nodup_singleton w₀, fun v hv ↦ by
      rw [List.mem_singleton.mp hv]; exact hw₀, trivial, rfl⟩
  have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  let w := L.getLast hneL
  have hwW : w ∈ W := hL_W w (List.getLast_mem hneL)
  obtain ⟨I, hIW, hI_adj, hI_indep, hI_card⟩ := hW_indep w hwW
  have hI_sub_dropLast : ∀ z ∈ I, z ∈ L.dropLast := by
    intro z hz
    have hzL : z ∈ L := by
      by_contra hnz
      let L' := L ++ [z]
      have hnodup' : L'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton z, fun x hx y hy heq ↦ ?_⟩
        rw [List.mem_singleton.mp hy] at heq
        exact hnz (heq ▸ hx)
      have hL'_W : ∀ v ∈ L', v ∈ W := by
        intro v hv
        rcases List.mem_append.mp hv with hvL | hvz
        · exact hL_W v hvL
        · rw [List.mem_singleton.mp hvz]
          exact hIW hz
      have hchain' : adjChain G L' := adjChain_append_singleton L hneL hchain (hI_adj z hz)
      have hmem' : L.length + 1 ∈ S := ⟨L', hnodup', hL'_W, hchain', by simp [L']⟩
      have hle' : L.length + 1 ≤ sSup S := le_csSup hS_bdd hmem'
      omega
    have hzw : z ≠ w := (G.ne_of_adj (hI_adj z hz)).symm
    have hsplit : L = L.dropLast ++ [w] := (List.dropLast_append_getLast hneL).symm
    have hz_app : z ∈ L.dropLast ++ [w] := hsplit ▸ hzL
    rcases List.mem_append.mp hz_app with hdl | hlast
    · exact hdl
    · exact absurd (List.mem_singleton.mp hlast) hzw
  have hind_bound : 2 * I.card ≤ L.dropLast.length + 1 :=
    two_mul_card_le_length_add_one_of_adjChain L.dropLast (adjChain_dropLast L hchain)
      I hI_sub_dropLast hI_indep
  have hL_le_W : L.length ≤ W.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun v hv ↦ hL_W v (List.mem_toFinset.mp hv)
  have hdrop_len : L.dropLast.length = L.length - 1 := List.length_dropLast
  omega

/-- Every `(4, r)`-graph with `r ≥ 1` on a finite vertex type `V` has order at least `5 * r + 6`. -/
theorem isKRGraph_four_card_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hG : IsKRGraph G 4 r) : 5 * r + 6 ≤ Fintype.card V := by
  classical
  have hmin : 3 * r + 3 ≤ G.minDegree := isKRGraph_four_minDegree hG
  have hminmax : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hmax : G.maxDegree ≤ Fintype.card V - (2 * r + 3) := isKRGraph_four_maxDegree_le hr hG
  omega

/-- Properties of `(4, r)`-graphs: for every `r ≥ 1` and every `(4, r)`-graph `G` on a finite
vertex type `V`, `G` has edge-connectivity and minimum degree at least `3 * r + 3`, maximum degree
at most `Fintype.card V - (2 * r + 3)`, and order at least `5 * r + 6`. -/
theorem fourRProperties {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) (hG : IsKRGraph G 4 r) :
    ((3 * r + 3 : ℕ) : ℕ∞) ≤ G.edgeConnectivity ∧
      G.IsEdgeConnected (3 * r + 3) ∧
      3 * r + 3 ≤ G.minDegree ∧
      G.maxDegree ≤ Fintype.card V - (2 * r + 3) ∧
      5 * r + 6 ≤ Fintype.card V :=
  ⟨isKRGraph_four_edgeConnectivity hG,
    isKRGraph_four_isEdgeConnected hG,
    isKRGraph_four_minDegree hG,
    isKRGraph_four_maxDegree_le hr hG,
    isKRGraph_four_card_ge hr hG⟩

end FourRProperties

end Papers.arxiv_2508_08703
