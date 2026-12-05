module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, Tithi Dwary, K. V.
   Krishna, "Line Graphs of Non-Word-Representable Graphs are Not Always
   Non-Word-Representable", arXiv:2509.03339, https://arxiv.org/abs/2509.03339. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Mycielski.Basic
public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.WordRepresentable.Orientation
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.WordRepresentable.Characterization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Mycielski Graphs of Odd Cycles: Non-Word-Representability and Line-Graph Orientation Setup

Formalization of the non-word-representability of $\mu(C_{2n+1})$ and the Section 3 edge
decomposition, level cliques, and orientation setup from Mozhui, Dwary, and Krishna
(`arXiv:2509.03339v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `not_isWordRepresentable_mycielski_odd_cycle`: non-word-representability of $\mu(C_{2n+1})$
  ($n \ge 1$).
* `mycielskiOddCycleOrig`, `mycielskiOddCycleBipartite`, `IsBipartiteEdge`, `IsCycleEdge`,
  `edgeA`, `edgeCStep`, `edgeCWrap`: spanning subgraph decomposition and edge constructors.
* `levelL`, `levelLPrime`, `levelL_zero_eq`, `levelL_one_eq`, `levelL_interior_eq`,
  `levelL_last_eq`, `levelLPrime_eq`: row and column level cliques (`Remark \ref{level}`).
* `mycielskiOddCycleLineOrientation`, `mycielskiOddCycleLineOrientation_isOrientationOf`,
  `mycielskiOddCycleLineOrientation_induce_bipartite_isSemiTransitive`,
  `mycielskiOddCycleLineOrientation_induce_cycle_isSemiTransitive`,
  `mycielskiOddCycleLineOrientation_two_sanity`: Steps I–III orientation $D$ and concrete $n = 2$
  (`Fig. \ref{l_mu_c5}`) checks.

## Source correspondence

* `\cite[Theorem 4]{kitaev_mycielski}` (`Line_Graphs_arxiv.tex:372`):
  `not_isWordRepresentable_mycielski_odd_cycle`.
* Section 3, pp. 6–9 (`L474–487`, `L772–800`, `Remark \ref{level}`, `Fig. \ref{l_mu_c5}`):
  subgraph decomposition, level cliques, orientation $D$, Steps I–II semi-transitivity.

## Formalization Notes

None (see `MycielskiCycleSemiTransitive.lean` and `README.md#formalization-notes` for
`Remark \ref{rem:step1}`(iv)).
-/

public section

namespace Papers.arxiv_2509_03339

open SimpleGraph
open PaperLib.SimpleGraph

abbrev _root_.SimpleGraph.mycielski {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (MycielskiVert V) :=
  PaperLib.SimpleGraph.mycielski G

/-! ### 1. Kitaev–Pyatkin Non-Word-Representability of `μ(C_{2n+1})` -/

private lemma fin_val_one_of_pos {k : ℕ} [NeZero k] (hk : 2 ≤ k) : (1 : Fin k).val = 1 := by
  rcases k with _ | _ | k <;> [omega; omega; exact Fin.val_one k]

private lemma cycleGraph_odd_adj_succ {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj i (i + 1) := by
  rw [cycleGraph_adj']
  right
  have h1 : (i + 1 : Fin (2 * n + 1)) - i = 1 := by abel
  rw [h1, fin_val_one_of_pos (by omega)]

private lemma cycleGraph_odd_adj_pred {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj i (i - 1) := by
  have hadj := cycleGraph_odd_adj_succ hn (i - 1)
  have heq : i - 1 + 1 = i := by abel
  rw [heq] at hadj
  exact hadj.symm

private lemma cycleGraph_odd_adj_iff {n : ℕ} (hn : 1 ≤ n) (u v : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  rw [cycleGraph_adj']
  have hone : (1 : Fin (2 * n + 1)).val = 1 := fin_val_one_of_pos (by omega)
  constructor
  · rintro (h | h)
    · left
      have huv : u - v = 1 := Fin.ext (h.trans hone.symm)
      have h1 : u = v + 1 := (sub_eq_iff_eq_add.mp huv).trans (add_comm 1 v)
      exact eq_sub_iff_add_eq.mpr h1.symm
    · right
      have hvu : v - u = 1 := Fin.ext (h.trans hone.symm)
      exact (sub_eq_iff_eq_add.mp hvu).trans (add_comm 1 u)
  · rintro (rfl | rfl)
    · left
      have hsub : u - (u - 1) = 1 := by abel
      rw [hsub, hone]
    · right
      have hsub : u + 1 - u = 1 := by abel
      rw [hsub, hone]

private lemma fin_last_add_one_eq_zero (m : ℕ) : Fin.last m + (1 : Fin (m + 1)) = 0 := by
  rcases m with _ | m
  · ext; simp
  · ext; rw [Fin.val_add, Fin.val_last, fin_val_one_of_pos (by omega), Fin.val_zero, Nat.mod_self]

private lemma fin_zero_sub_one_eq_last (m : ℕ) : (0 : Fin (m + 1)) - 1 = Fin.last m := by
  symm; rw [eq_sub_iff_add_eq]; exact fin_last_add_one_eq_zero m

/-- For every `n ≥ 1`, the Mycielski graph `μ(C_{2n+1})` of an odd cycle is not
word-representable. -/
theorem not_isWordRepresentable_mycielski_odd_cycle {n : ℕ} (hn : 1 ≤ n) :
    ¬ (cycleGraph (2 * n + 1)).mycielski.IsWordRepresentable := by
  classical
  intro hwr
  obtain ⟨k, hk, w, hunif, hw⟩ := hwr
  let w' : List (MycielskiVert (Fin (2 * n + 1))) := w.rotate (w.idxOf .apex)
  have hunif' : w'.IsKUniform k := (List.isKUniform_rotate_iff k _ w).mpr hunif
  have hw' : (cycleGraph (2 * n + 1)).mycielski.WordRepresents w' :=
    (wordRepresents_rotate_iff_of_isKUniform _ hunif _).mpr hw
  have hapex_mem : (.apex : MycielskiVert (Fin (2 * n + 1))) ∈ w := by
    have hcnt : w.count .apex = k := (List.isKUniform_iff_count.mp hunif) .apex
    exact List.count_pos_iff.mp (by omega)
  have hidx_lt : w.idxOf .apex < w.length := List.idxOf_lt_length_iff.mpr hapex_mem
  have hw0 : w'[0]? = some .apex := by
    dsimp only [w']
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hidx_lt,
      List.getElem?_idxOf hapex_mem]
  let C : SimpleGraph (Fin (2 * n + 1)) := cycleGraph (2 * n + 1)
  let G : SimpleGraph (MycielskiVert (Fin (2 * n + 1))) := C.mycielski
  let D : Digraph (MycielskiVert (Fin (2 * n + 1))) := Digraph.firstOccurrenceOrientation G w'
  have hD : D.IsSemiTransitiveOrientationOf G :=
    hw'.isSemiTransitiveOrientationOf_firstOccurrenceOrientation hunif' hk
  have hapex : ∀ j : Fin (2 * n + 1), D.Adj .apex (.shadow j) := by
    intro j
    rw [Digraph.firstOccurrenceOrientation_adj]
    refine ⟨mycielski_adj_apex_shadow, ?_⟩
    cases hw'_cons : w' with
    | nil => rw [hw'_cons] at hw0; cases hw0
    | cons a tl =>
      rw [hw'_cons] at hw0
      obtain rfl : a = .apex := Option.some.inj hw0
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by intro h; cases h)]
      exact Nat.succ_pos _
  have hF1 : ∀ (v a b : Fin (2 * n + 1)),
      D.Adj (.shadow a) (.orig v) → ¬ D.Adj (.orig v) (.shadow b) := by
    intro v a b ha hb
    have h4 := hD.eq_of_four_cycle (hapex a) ha (hD.1.adj_of_adj hb)
      (mycielski_adj_apex_shadow.symm)
      (Or.inl (not_mycielski_adj_apex_orig (G := C) (u := v)))
    exact hD.1.isOriented hb h4.2
  let isPlus : Fin (2 * n + 1) → Bool := fun v ↦
    decide (∀ y : Fin (2 * n + 1), C.Adj v y → D.Adj (.shadow y) (.orig v))
  have hplus_true : ∀ {v y : Fin (2 * n + 1)},
      isPlus v = true → C.Adj v y → D.Adj (.shadow y) (.orig v) :=
    fun hv hvy ↦ (of_decide_eq_true hv) _ hvy
  have hplus_false : ∀ {v y : Fin (2 * n + 1)},
      isPlus v = false → C.Adj v y → D.Adj (.orig v) (.shadow y) := by
    intro v y hv hvy
    have hall : ¬ ∀ z : Fin (2 * n + 1), C.Adj v z → D.Adj (.shadow z) (.orig v) :=
      of_decide_eq_false hv
    push Not at hall
    obtain ⟨z, hvz, hnot⟩ := hall
    have hz_dir : D.Adj (.orig v) (.shadow z) :=
      (hD.1.adj_or_adj_of_adj (mycielski_adj_orig_shadow.mpr hvz)).resolve_right hnot
    refine (hD.1.adj_or_adj_of_adj (mycielski_adj_orig_shadow.mpr hvy)).resolve_right ?_
    exact fun hvy_dir ↦ hF1 v y z hvy_dir hz_dir
  have hnot_os : ∀ v : Fin (2 * n + 1), ¬ G.Adj (.orig v) (.shadow v) :=
    fun v h ↦ C.loopless.irrefl v (mycielski_adj_orig_shadow.mp h)
  have hnot_so : ∀ v : Fin (2 * n + 1), ¬ G.Adj (.shadow v) (.orig v) :=
    fun v h ↦ C.loopless.irrefl v (mycielski_adj_shadow_orig.mp h)
  have hF3 : ∀ {u v z : Fin (2 * n + 1)},
      D.Adj (.orig u) (.orig v) → D.Adj (.orig v) (.orig z) → isPlus u ≠ isPlus z := by
    intro u v z huv hvz heq
    have huvC : C.Adj u v := hD.1.adj_of_adj huv
    have hvzC : C.Adj v z := hD.1.adj_of_adj hvz
    cases hzu : isPlus z with
    | false =>
      have hu0 : isPlus u = false := heq.trans hzu
      have hz_sh : D.Adj (.orig z) (.shadow v) := hplus_false hzu hvzC.symm
      have hu_sh : D.Adj (.orig u) (.shadow v) := hplus_false hu0 huvC
      have h4 := hD.eq_of_four_cycle huv hvz (mycielski_adj_orig_shadow.mpr hvzC.symm)
        (mycielski_adj_orig_shadow.mpr huvC).symm (Or.inr (hnot_os v))
      exact hD.1.isOriented hz_sh h4.2
    | true =>
      have hu1 : isPlus u = true := heq.trans hzu
      have hu_sh : D.Adj (.shadow v) (.orig u) := hplus_true hu1 huvC
      have hz_sh : D.Adj (.shadow v) (.orig z) := hplus_true hzu hvzC.symm
      have h4 := hD.eq_of_four_cycle hu_sh huv (hD.1.adj_of_adj hvz)
        (mycielski_adj_orig_shadow.mpr hvzC.symm) (Or.inl (hnot_so v))
      exact hD.1.isOriented hvz h4.2
  have hF5 : ∀ {v a b : Fin (2 * n + 1)},
      D.Adj (.orig v) (.orig a) → D.Adj (.orig v) (.orig b) → isPlus a = isPlus b := by
    intro v a b hva hvb
    have hvaC : C.Adj v a := hD.1.adj_of_adj hva
    have hvbC : C.Adj v b := hD.1.adj_of_adj hvb
    cases hb : isPlus b with
    | false =>
      have hb_sh : D.Adj (.orig b) (.shadow v) := hplus_false hb hvbC.symm
      have h4 := hD.eq_of_four_cycle hvb hb_sh (mycielski_adj_orig_shadow.mpr hvaC.symm).symm
        (hD.1.adj_of_adj hva).symm (Or.inl (hnot_os v))
      cases ha : isPlus a with
      | false => rfl
      | true =>
        have ha_sh : D.Adj (.shadow v) (.orig a) := hplus_true ha hvaC.symm
        exact False.elim (hD.1.isOriented ha_sh h4.2)
    | true =>
      have hb_sh : D.Adj (.shadow v) (.orig b) := hplus_true hb hvbC.symm
      cases ha : isPlus a with
      | true => rfl
      | false =>
        have ha_sh : D.Adj (.orig a) (.shadow v) := hplus_false ha hvaC.symm
        have h4 := hD.eq_of_four_cycle hva ha_sh (mycielski_adj_orig_shadow.mpr hvbC.symm).symm
          (hD.1.adj_of_adj hvb).symm (Or.inl (hnot_os v))
        exact False.elim (hD.1.isOriented hb_sh h4.2)
  have hF6 : ∀ {v a b : Fin (2 * n + 1)},
      D.Adj (.orig a) (.orig v) → D.Adj (.orig b) (.orig v) → isPlus a = isPlus b := by
    intro v a b hav hbv
    have havC : C.Adj a v := hD.1.adj_of_adj hav
    have hbvC : C.Adj b v := hD.1.adj_of_adj hbv
    cases ha : isPlus a with
    | false =>
      have ha_sh : D.Adj (.orig a) (.shadow v) := hplus_false ha havC
      cases hb : isPlus b with
      | false => rfl
      | true =>
        have hb_sh : D.Adj (.shadow v) (.orig b) := hplus_true hb hbvC
        have h4 := hD.eq_of_four_cycle ha_sh hb_sh (hD.1.adj_of_adj hbv)
          (hD.1.adj_of_adj hav).symm (Or.inr (hnot_so v))
        exact False.elim (hD.1.isOriented hbv h4.2)
    | true =>
      have ha_sh : D.Adj (.shadow v) (.orig a) := hplus_true ha havC
      cases hb : isPlus b with
      | true => rfl
      | false =>
        have hb_sh : D.Adj (.orig b) (.shadow v) := hplus_false hb hbvC
        have h4 := hD.eq_of_four_cycle hb_sh ha_sh (hD.1.adj_of_adj hav)
          (hD.1.adj_of_adj hbv).symm (Or.inr (hnot_so v))
        exact False.elim (hD.1.isOriented hav h4.2)
  let e : Fin (2 * n + 1) → ZMod 2 := fun i ↦ if D.Adj (.orig i) (.orig (i + 1)) then 1 else 0
  let q : Fin (2 * n + 1) → ZMod 2 := fun i ↦ if isPlus i then 1 else 0
  have hlocal : ∀ i : Fin (2 * n + 1),
      (e (i - 1) + e i) + (q (i - 1) + q (i + 1)) = (1 : ZMod 2) := by
    intro i
    have hpi : i - 1 + 1 = i := by abel
    have h1 := hD.1.adj_or_adj_of_adj (mycielski_adj_orig_orig.mpr (cycleGraph_odd_adj_pred hn i))
    have h2 := hD.1.adj_or_adj_of_adj (mycielski_adj_orig_orig.mpr (cycleGraph_odd_adj_succ hn i))
    rcases h1 with hip | hpi_dir <;> rcases h2 with his | hsi
    · have heq : isPlus (i - 1) = isPlus (i + 1) := hF5 hip his
      have he1 : e (i - 1) = 0 := ite_eq_right_iff.mpr fun h ↦ by
        rw [hpi] at h; exact False.elim (hD.1.isOriented hip h)
      have he2 : e i = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h his)
      have hq : q (i - 1) + q (i + 1) = 0 := by
        dsimp only [q]; rw [heq]; cases isPlus (i + 1) <;> decide
      rw [he1, he2, hq]; decide
    · have hne : isPlus (i - 1) ≠ isPlus (i + 1) := (hF3 hsi hip).symm
      have he1 : e (i - 1) = 0 := ite_eq_right_iff.mpr fun h ↦ by
        rw [hpi] at h; exact False.elim (hD.1.isOriented hip h)
      have he2 : e i = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hD.1.isOriented h hsi)
      have hq : q (i - 1) + q (i + 1) = 1 := by
        cases hq1 : isPlus (i - 1) <;> cases hq2 : isPlus (i + 1) <;> simp_all [q]
      rw [he1, he2, hq]; decide
    · have hne : isPlus (i - 1) ≠ isPlus (i + 1) := hF3 hpi_dir his
      have he1 : e (i - 1) = 1 := ite_eq_left_iff.mpr fun h ↦ by
        rw [hpi] at h; exact False.elim (h hpi_dir)
      have he2 : e i = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h his)
      have hq : q (i - 1) + q (i + 1) = 1 := by
        cases hq1 : isPlus (i - 1) <;> cases hq2 : isPlus (i + 1) <;> simp_all [q]
      rw [he1, he2, hq]; decide
    · have heq : isPlus (i - 1) = isPlus (i + 1) := hF6 hpi_dir hsi
      have he1 : e (i - 1) = 1 := ite_eq_left_iff.mpr fun h ↦ by
        rw [hpi] at h; exact False.elim (h hpi_dir)
      have he2 : e i = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hD.1.isOriented h hsi)
      have hq : q (i - 1) + q (i + 1) = 0 := by
        dsimp only [q]; rw [heq]; cases isPlus (i + 1) <;> decide
      rw [he1, he2, hq]; decide
  have hsum :
      (∑ i : Fin (2 * n + 1), ((e (i - 1) + e i) + (q (i - 1) + q (i + 1)))) =
        ∑ _i : Fin (2 * n + 1), (1 : ZMod 2) :=
    Finset.sum_congr rfl fun i _ ↦ hlocal i
  have hsum_ep : (∑ i : Fin (2 * n + 1), e (i - 1)) = ∑ i : Fin (2 * n + 1), e i :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin (2 * n + 1))) e
  have hsum_qp : (∑ i : Fin (2 * n + 1), q (i - 1)) = ∑ i : Fin (2 * n + 1), q i :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin (2 * n + 1))) q
  have hsum_qs : (∑ i : Fin (2 * n + 1), q (i + 1)) = ∑ i : Fin (2 * n + 1), q i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * n + 1))) q
  have hlhs :
      (∑ i : Fin (2 * n + 1), ((e (i - 1) + e i) + (q (i - 1) + q (i + 1)))) = 0 := by
    simp only [Finset.sum_add_distrib, hsum_ep, hsum_qp, hsum_qs]
    generalize (∑ i : Fin (2 * n + 1), e i) = se
    generalize (∑ i : Fin (2 * n + 1), q i) = sq
    fin_cases se <;> fin_cases sq <;> decide
  have hrhs : (∑ _i : Fin (2 * n + 1), (1 : ZMod 2)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  rw [hlhs, hrhs] at hsum
  exact zero_ne_one hsum

/-! ### 2. Spanning Subgraphs `C_{2n+1}` and `B_{2n+1}` and Edge Decomposition -/

/-- Spanning subgraph of `(cycleGraph (2 * n + 1)).mycielski` consisting of the original cycle
edges `c_{ij}` on `.orig` vertices. -/
@[expose] def mycielskiOddCycleOrig (n : ℕ) : SimpleGraph (MycielskiVert (Fin (2 * n + 1))) where
  Adj
    | .orig u, .orig v => (cycleGraph (2 * n + 1)).Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | orig u => exact (cycleGraph (2 * n + 1)).loopless.irrefl u h
    | shadow _ => exact h
    | apex => exact h⟩

/-- Definitional equation for `mycielskiOddCycleOrig`. -/
lemma mycielskiOddCycleOrig_def (n : ℕ) :
    mycielskiOddCycleOrig n =
      { Adj := fun
          | .orig u, .orig v => (cycleGraph (2 * n + 1)).Adj u v
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
        loopless := ⟨fun x h ↦ by
          cases x with
          | orig u => exact (cycleGraph (2 * n + 1)).loopless.irrefl u h
          | shadow _ => exact h
          | apex => exact h⟩ } :=
  rfl

@[simp, grind =]
theorem mycielskiOddCycleOrig_adj_orig_orig (n : ℕ) (u v : Fin (2 * n + 1)) :
    (mycielskiOddCycleOrig n).Adj (.orig u) (.orig v) ↔ (cycleGraph (2 * n + 1)).Adj u v :=
  Iff.rfl
@[simp, grind .]
theorem not_mycielskiOddCycleOrig_adj_orig_shadow (n : ℕ) (u v : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleOrig n).Adj (.orig u) (.shadow v) := not_false
@[simp, grind .]
theorem not_mycielskiOddCycleOrig_adj_shadow_orig (n : ℕ) (u v : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleOrig n).Adj (.shadow u) (.orig v) := not_false
@[simp, grind .]
theorem not_mycielskiOddCycleOrig_adj_shadow_shadow (n : ℕ) (u v : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleOrig n).Adj (.shadow u) (.shadow v) := not_false
@[simp, grind .]
theorem not_mycielskiOddCycleOrig_adj_apex (n : ℕ) (x : MycielskiVert (Fin (2 * n + 1))) :
    ¬ (mycielskiOddCycleOrig n).Adj .apex x := by cases x <;> exact not_false
@[simp, grind .]
theorem not_mycielskiOddCycleOrig_adj_apex_right (n : ℕ) (x : MycielskiVert (Fin (2 * n + 1))) :
    ¬ (mycielskiOddCycleOrig n).Adj x .apex := by cases x <;> exact not_false

/-- Spanning bipartite subgraph `B_{2n+1}` of `(cycleGraph (2 * n + 1)).mycielski` consisting of
all edges `a_{rj'}` incident to shadow vertices. -/
@[expose] def mycielskiOddCycleBipartite (n : ℕ) :
    SimpleGraph (MycielskiVert (Fin (2 * n + 1))) where
  Adj
    | .orig u, .shadow v => (cycleGraph (2 * n + 1)).Adj u v
    | .shadow u, .orig v => (cycleGraph (2 * n + 1)).Adj u v
    | .apex, .shadow _ => True
    | .shadow _, .apex => True
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Definitional equation for `mycielskiOddCycleBipartite`. -/
lemma mycielskiOddCycleBipartite_def (n : ℕ) :
    mycielskiOddCycleBipartite n =
      { Adj := fun
          | .orig u, .shadow v => (cycleGraph (2 * n + 1)).Adj u v
          | .shadow u, .orig v => (cycleGraph (2 * n + 1)).Adj u v
          | .apex, .shadow _ => True
          | .shadow _, .apex => True
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
        loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ } :=
  rfl

@[simp, grind =]
theorem mycielskiOddCycleBipartite_adj_orig_shadow (n : ℕ) (u v : Fin (2 * n + 1)) :
    (mycielskiOddCycleBipartite n).Adj (.orig u) (.shadow v) ↔ (cycleGraph (2 * n + 1)).Adj u v :=
  Iff.rfl
@[simp, grind =]
theorem mycielskiOddCycleBipartite_adj_shadow_orig (n : ℕ) (u v : Fin (2 * n + 1)) :
    (mycielskiOddCycleBipartite n).Adj (.shadow u) (.orig v) ↔ (cycleGraph (2 * n + 1)).Adj u v :=
  Iff.rfl
@[simp, grind .]
theorem mycielskiOddCycleBipartite_adj_apex_shadow (n : ℕ) (v : Fin (2 * n + 1)) :
    (mycielskiOddCycleBipartite n).Adj .apex (.shadow v) := trivial
@[simp, grind .]
theorem mycielskiOddCycleBipartite_adj_shadow_apex (n : ℕ) (v : Fin (2 * n + 1)) :
    (mycielskiOddCycleBipartite n).Adj (.shadow v) .apex := trivial
@[simp, grind .]
theorem not_mycielskiOddCycleBipartite_adj_orig_orig (n : ℕ) (u v : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleBipartite n).Adj (.orig u) (.orig v) := not_false
@[simp, grind .]
theorem not_mycielskiOddCycleBipartite_adj_shadow_shadow (n : ℕ) (u v : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleBipartite n).Adj (.shadow u) (.shadow v) := not_false
@[simp, grind .]
theorem not_mycielskiOddCycleBipartite_adj_orig_apex (n : ℕ) (u : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleBipartite n).Adj (.orig u) .apex := not_false
@[simp, grind .]
theorem not_mycielskiOddCycleBipartite_adj_apex_orig (n : ℕ) (u : Fin (2 * n + 1)) :
    ¬ (mycielskiOddCycleBipartite n).Adj .apex (.orig u) := not_false

/-- `mycielskiOddCycleOrig n` is a spanning subgraph of `(cycleGraph (2 * n + 1)).mycielski`. -/
theorem mycielskiOddCycleOrig_le (n : ℕ) :
    mycielskiOddCycleOrig n ≤ (cycleGraph (2 * n + 1)).mycielski := by
  intro x y h; cases x <;> cases y <;> first | exact h | exact False.elim h

/-- `mycielskiOddCycleBipartite n` is a spanning subgraph of `(cycleGraph (2 * n + 1)).mycielski`.
-/
theorem mycielskiOddCycleBipartite_le (n : ℕ) :
    mycielskiOddCycleBipartite n ≤ (cycleGraph (2 * n + 1)).mycielski := by
  intro x y h; cases x <;> cases y <;> first | exact h | exact False.elim h

/-- The edge sets of `mycielskiOddCycleOrig n` and `mycielskiOddCycleBipartite n` partition the
edge set of `(cycleGraph (2 * n + 1)).mycielski`. -/
theorem mycielskiOddCycleOrig_sup_bipartite (n : ℕ) :
    mycielskiOddCycleOrig n ⊔ mycielskiOddCycleBipartite n =
      (cycleGraph (2 * n + 1)).mycielski := by
  ext x y; cases x <;> cases y <;> simp

/-- `mycielskiOddCycleOrig n` and `mycielskiOddCycleBipartite n` are edge-disjoint. -/
theorem mycielskiOddCycleOrig_inf_bipartite (n : ℕ) :
    mycielskiOddCycleOrig n ⊓ mycielskiOddCycleBipartite n = ⊥ := by
  ext x y; cases x <;> cases y <;> simp

/-- `mycielskiOddCycleBipartite n` is bipartite with parts `{.apex} ∪ {.orig i}` and
`{.shadow j}`. -/
theorem mycielskiOddCycleBipartite_isBipartite (n : ℕ) :
    (mycielskiOddCycleBipartite n).IsBipartite := by
  refine ⟨fun | .shadow _ => 1 | _ => 0, fun {x y} h ↦ ?_⟩
  cases x <;> cases y <;> simp at h ⊢

/-- Predicate on vertices of `(cycleGraph (2 * n + 1)).mycielski.lineGraph` characterizing edges
belonging to the spanning bipartite subgraph `B_{2n+1}`. -/
@[expose] def IsBipartiteEdge (n : ℕ) (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) : Prop :=
  e.1 ∈ (mycielskiOddCycleBipartite n).edgeSet

/-- Definitional equation for `IsBipartiteEdge`. -/
lemma isBipartiteEdge_def (n : ℕ) (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    IsBipartiteEdge n e = (e.1 ∈ (mycielskiOddCycleBipartite n).edgeSet) := rfl

/-- Characterization of `IsBipartiteEdge`. -/
@[grind =]
theorem isBipartiteEdge_iff (n : ℕ) (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    IsBipartiteEdge n e ↔ e.1 ∈ (mycielskiOddCycleBipartite n).edgeSet := Iff.rfl

/-- Predicate on vertices of `(cycleGraph (2 * n + 1)).mycielski.lineGraph` characterizing edges
belonging to the original odd cycle `C_{2n+1}`. -/
@[expose] def IsCycleEdge (n : ℕ) (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) : Prop :=
  e.1 ∈ (mycielskiOddCycleOrig n).edgeSet

/-- Definitional equation for `IsCycleEdge`. -/
lemma isCycleEdge_def (n : ℕ) (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    IsCycleEdge n e = (e.1 ∈ (mycielskiOddCycleOrig n).edgeSet) := rfl

/-- Characterization of `IsCycleEdge`. -/
@[grind =]
theorem isCycleEdge_iff (n : ℕ) (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    IsCycleEdge n e ↔ e.1 ∈ (mycielskiOddCycleOrig n).edgeSet := Iff.rfl

/-- Every edge of `(cycleGraph (2 * n + 1)).mycielski` is either a bipartite edge (`B_{2n+1}`) or a
cycle edge (`C_{2n+1}`). -/
theorem isBipartiteEdge_or_isCycleEdge (n : ℕ)
    (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    IsBipartiteEdge n e ∨ IsCycleEdge n e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ x y =>
  cases x <;> cases y <;> first | exact Or.inl hs | exact Or.inr hs

/-- No edge of `(cycleGraph (2 * n + 1)).mycielski` is both a bipartite edge and a cycle edge. -/
theorem not_isBipartiteEdge_and_isCycleEdge (n : ℕ)
    (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    ¬ (IsBipartiteEdge n e ∧ IsCycleEdge n e) := by
  rw [isBipartiteEdge_iff, isCycleEdge_iff]
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ x y =>
  cases x <;> cases y <;> simp

/-- An edge of `(cycleGraph (2 * n + 1)).mycielski` is a cycle edge iff it is not a bipartite
edge. -/
theorem isCycleEdge_iff_not_isBipartiteEdge (n : ℕ)
    (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    IsCycleEdge n e ↔ ¬ IsBipartiteEdge n e :=
  ⟨fun hc hb ↦ not_isBipartiteEdge_and_isCycleEdge n e ⟨hb, hc⟩,
    fun hnb ↦ (isBipartiteEdge_or_isCycleEdge n e).resolve_left hnb⟩

/-! ### 3. Explicit Edge Constructors `edgeA`, `edgeCStep`, `edgeCWrap` and Adjacency API -/

/-- Left-part vertex of `B_{2n+1}` indexed by `r : Fin (2 * n + 2)`: `r = 0` maps to `.apex`,
while `r = i.succ` (`i : Fin (2 * n + 1)`) maps to `.orig i`. -/
@[expose] def bipartiteLeftVert (n : ℕ) (r : Fin (2 * n + 2)) :
    MycielskiVert (Fin (2 * n + 1)) :=
  Fin.cases .apex MycielskiVert.orig r

/-- Definitional equation for `bipartiteLeftVert`. -/
lemma bipartiteLeftVert_def (n : ℕ) (r : Fin (2 * n + 2)) :
    bipartiteLeftVert n r = Fin.cases .apex MycielskiVert.orig r := rfl

@[simp, grind =]
theorem bipartiteLeftVert_zero (n : ℕ) : bipartiteLeftVert n 0 = .apex := rfl

@[simp, grind =]
theorem bipartiteLeftVert_succ (n : ℕ) (i : Fin (2 * n + 1)) :
    bipartiteLeftVert n i.succ = .orig i := rfl

/-- `bipartiteLeftVert n` is injective. -/
theorem bipartiteLeftVert_injective (n : ℕ) : Function.Injective (bipartiteLeftVert n) := by
  rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
  · rfl
  · cases h
  · cases h
  · have h' : bipartiteLeftVert n (⟨i, by omega⟩ : Fin (2 * n + 1)).succ =
        bipartiteLeftVert n (⟨j, by omega⟩ : Fin (2 * n + 1)).succ := h
    rw [bipartiteLeftVert_succ, bipartiteLeftVert_succ] at h'
    obtain ⟨hij⟩ := MycielskiVert.orig.inj h'
    rfl

@[simp, grind .]
theorem bipartiteLeftVert_ne_shadow (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) :
    bipartiteLeftVert n r ≠ .shadow j := by
  refine Fin.cases ?_ ?_ r <;> simp

/-- Predicate asserting that row `r : Fin (2 * n + 2)` and shadow column `j : Fin (2 * n + 1)`
form an edge `a_{rj'}` of `B_{2n+1}`. -/
@[expose] def BipartitePairAdj (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) : Prop :=
  Fin.cases True (fun i ↦ (cycleGraph (2 * n + 1)).Adj i j) r

/-- Definitional equation for `BipartitePairAdj`. -/
lemma bipartitePairAdj_def (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) :
    BipartitePairAdj n r j = Fin.cases True (fun i ↦ (cycleGraph (2 * n + 1)).Adj i j) r := rfl

/-- Decidability of `BipartitePairAdj`. -/
instance instDecidableBipartitePairAdj (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) :
    Decidable (BipartitePairAdj n r j) :=
  match r with
  | ⟨0, _⟩ => isTrue trivial
  | ⟨i + 1, hi⟩ =>
    inferInstanceAs (Decidable ((cycleGraph (2 * n + 1)).Adj ⟨i, by omega⟩ j))

@[simp, grind =]
theorem bipartitePairAdj_zero (n : ℕ) (j : Fin (2 * n + 1)) :
    BipartitePairAdj n 0 j ↔ True := Iff.rfl

@[simp, grind =]
theorem bipartitePairAdj_succ (n : ℕ) (i j : Fin (2 * n + 1)) :
    BipartitePairAdj n i.succ j ↔ (cycleGraph (2 * n + 1)).Adj i j := Iff.rfl

/-- Row `0` (`apex`) is adjacent to every shadow column `j`. -/
theorem bipartitePairAdj_zero_of_all (n : ℕ) (j : Fin (2 * n + 1)) :
    BipartitePairAdj n 0 j := trivial

/-- Row `i.succ` is adjacent to shadow column `i + 1` when `1 ≤ n`. -/
theorem bipartitePairAdj_succ_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    BipartitePairAdj n i.succ (i + 1) := cycleGraph_odd_adj_succ hn i

/-- Row `i.succ` is adjacent to shadow column `i - 1` when `1 ≤ n`. -/
theorem bipartitePairAdj_succ_sub_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    BipartitePairAdj n i.succ (i - 1) := cycleGraph_odd_adj_pred hn i

/-- `BipartitePairAdj n r j` coincides with adjacency of `bipartiteLeftVert n r` and `.shadow j`
in `mycielskiOddCycleBipartite n` (and hence in `(cycleGraph (2 * n + 1)).mycielski`). -/
theorem bipartitePairAdj_iff_adj (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) :
    BipartitePairAdj n r j ↔
      (mycielskiOddCycleBipartite n).Adj (bipartiteLeftVert n r) (.shadow j) := by
  refine Fin.cases ?_ ?_ r <;> simp

/-- Explicit bipartite edge `a_{rj'}` in `(cycleGraph (2 * n + 1)).mycielski.edgeSet`. -/
@[expose] def edgeA (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) : (cycleGraph (2 * n + 1)).mycielski.edgeSet :=
  ⟨s(bipartiteLeftVert n r, .shadow j),
    (cycleGraph (2 * n + 1)).mycielski.mem_edgeSet.mpr
      (mycielskiOddCycleBipartite_le n ((bipartitePairAdj_iff_adj n r j).mp h))⟩

/-- Underlying unordered pair of `edgeA n r j h`. -/
lemma edgeA_val (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) :
    (edgeA n r j h : Sym2 (MycielskiVert (Fin (2 * n + 1)))) =
      s(bipartiteLeftVert n r, .shadow j) := rfl

@[simp, grind .]
theorem isBipartiteEdge_edgeA (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) :
    IsBipartiteEdge n (edgeA n r j h) :=
  (bipartitePairAdj_iff_adj n r j).mp h

@[simp, grind .]
theorem not_isCycleEdge_edgeA (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) :
    ¬ IsCycleEdge n (edgeA n r j h) :=
  fun hc ↦ not_isBipartiteEdge_and_isCycleEdge n _ ⟨isBipartiteEdge_edgeA n r j h, hc⟩

@[simp, grind =]
theorem edgeA_eq_edgeA_iff (n : ℕ) (r₁ r₂ : Fin (2 * n + 2)) (j₁ j₂ : Fin (2 * n + 1))
    (h₁ : BipartitePairAdj n r₁ j₁) (h₂ : BipartitePairAdj n r₂ j₂) :
    edgeA n r₁ j₁ h₁ = edgeA n r₂ j₂ h₂ ↔ r₁ = r₂ ∧ j₁ = j₂ := by
  constructor
  · intro heq
    have hsym : s(bipartiteLeftVert n r₁, .shadow j₁) = s(bipartiteLeftVert n r₂, .shadow j₂) :=
      Subtype.mk.inj heq
    rcases Sym2.eq_iff.mp hsym with ⟨hr, hj⟩ | ⟨hr, _⟩
    · exact ⟨bipartiteLeftVert_injective n hr, MycielskiVert.shadow.inj hj⟩
    · exact False.elim (bipartiteLeftVert_ne_shadow n r₁ j₂ hr)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Explicit step cycle edge `c_{(k+1)(k+2)}` (`k : Fin (2 * n)`) in
`(cycleGraph (2 * n + 1)).mycielski.edgeSet`. -/
@[expose] def edgeCStep (n : ℕ) (k : Fin (2 * n)) :
    (cycleGraph (2 * n + 1)).mycielski.edgeSet :=
  ⟨s(.orig k.castSucc, .orig k.succ),
    (cycleGraph (2 * n + 1)).mycielski.mem_edgeSet.mpr <|
      mycielski_adj_orig_orig.mpr <| by
        have hk := k.2
        have hk1 : k.succ = k.castSucc + 1 := by
          ext; rw [Fin.val_succ, Fin.val_add, Fin.val_castSucc, fin_val_one_of_pos (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [hk1]
        exact cycleGraph_odd_adj_succ (by omega) k.castSucc⟩

/-- Underlying unordered pair of `edgeCStep n k`. -/
lemma edgeCStep_val (n : ℕ) (k : Fin (2 * n)) :
    (edgeCStep n k : Sym2 (MycielskiVert (Fin (2 * n + 1)))) =
      s(.orig k.castSucc, .orig k.succ) := rfl

@[simp, grind .]
theorem isCycleEdge_edgeCStep (n : ℕ) (k : Fin (2 * n)) :
    IsCycleEdge n (edgeCStep n k) := by
  have hk := k.2
  change (mycielskiOddCycleOrig n).Adj (.orig k.castSucc) (.orig k.succ)
  rw [mycielskiOddCycleOrig_adj_orig_orig]
  have hk1 : k.succ = k.castSucc + 1 := by
    ext; rw [Fin.val_succ, Fin.val_add, Fin.val_castSucc, fin_val_one_of_pos (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hk1]
  exact cycleGraph_odd_adj_succ (by omega) k.castSucc

@[simp, grind .]
theorem not_isBipartiteEdge_edgeCStep (n : ℕ) (k : Fin (2 * n)) :
    ¬ IsBipartiteEdge n (edgeCStep n k) :=
  fun hb ↦ not_isBipartiteEdge_and_isCycleEdge n _ ⟨hb, isCycleEdge_edgeCStep n k⟩

@[simp, grind =]
theorem edgeCStep_eq_edgeCStep_iff (n : ℕ) (k₁ k₂ : Fin (2 * n)) :
    edgeCStep n k₁ = edgeCStep n k₂ ↔ k₁ = k₂ := by
  constructor
  · intro heq
    have hsym : s((.orig k₁.castSucc : MycielskiVert (Fin (2 * n + 1))), .orig k₁.succ) =
        s(.orig k₂.castSucc, .orig k₂.succ) := Subtype.mk.inj heq
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_inj.mp (MycielskiVert.orig.inj h1)
    · have hv1 : k₁.val = k₂.val + 1 := congrArg Fin.val (MycielskiVert.orig.inj h1)
      have hv2 : k₁.val + 1 = k₂.val := congrArg Fin.val (MycielskiVert.orig.inj h2)
      omega
  · rintro rfl; rfl

/-- Explicit wrap-around cycle edge `c_{1(2n+1)}` (`1 ≤ n`) in
`(cycleGraph (2 * n + 1)).mycielski.edgeSet`. -/
@[expose] def edgeCWrap (n : ℕ) (hn : 1 ≤ n) : (cycleGraph (2 * n + 1)).mycielski.edgeSet :=
  ⟨s(.orig 0, .orig (Fin.last (2 * n))),
    (cycleGraph (2 * n + 1)).mycielski.mem_edgeSet.mpr <|
      mycielski_adj_orig_orig.mpr <| by
        rw [← fin_zero_sub_one_eq_last (2 * n)]
        exact cycleGraph_odd_adj_pred hn 0⟩

/-- Underlying unordered pair of `edgeCWrap n hn`. -/
lemma edgeCWrap_val (n : ℕ) (hn : 1 ≤ n) :
    (edgeCWrap n hn : Sym2 (MycielskiVert (Fin (2 * n + 1)))) =
      s(.orig 0, .orig (Fin.last (2 * n))) := rfl

@[simp, grind .]
theorem isCycleEdge_edgeCWrap (n : ℕ) (hn : 1 ≤ n) :
    IsCycleEdge n (edgeCWrap n hn) := by
  change (mycielskiOddCycleOrig n).Adj (.orig 0) (.orig (Fin.last (2 * n)))
  rw [mycielskiOddCycleOrig_adj_orig_orig, ← fin_zero_sub_one_eq_last (2 * n)]
  exact cycleGraph_odd_adj_pred hn 0

@[simp, grind .]
theorem not_isBipartiteEdge_edgeCWrap (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsBipartiteEdge n (edgeCWrap n hn) :=
  fun hb ↦ not_isBipartiteEdge_and_isCycleEdge n _ ⟨hb, isCycleEdge_edgeCWrap n hn⟩

@[simp, grind .]
theorem edgeCStep_ne_edgeCWrap (n : ℕ) (k : Fin (2 * n)) (hn : 1 ≤ n) :
    edgeCStep n k ≠ edgeCWrap n hn := by
  intro heq
  have hsym : s((.orig k.castSucc : MycielskiVert (Fin (2 * n + 1))), .orig k.succ) =
      s(.orig 0, .orig (Fin.last (2 * n))) := Subtype.mk.inj heq
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have hv1 : k.val = 0 := congrArg Fin.val (MycielskiVert.orig.inj h1)
    have hv2 : k.val + 1 = 2 * n := congrArg Fin.val (MycielskiVert.orig.inj h2)
    omega
  · have hv1 : k.val = 2 * n := congrArg Fin.val (MycielskiVert.orig.inj h1)
    omega

@[simp, grind .]
theorem edgeCWrap_ne_edgeCStep (n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n)) :
    edgeCWrap n hn ≠ edgeCStep n k := (edgeCStep_ne_edgeCWrap n k hn).symm

@[simp, grind .]
theorem edgeA_ne_edgeCStep (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) (k : Fin (2 * n)) :
    edgeA n r j h ≠ edgeCStep n k :=
  fun heq ↦ not_isCycleEdge_edgeA n r j h (heq ▸ isCycleEdge_edgeCStep n k)

@[simp, grind .]
theorem edgeCStep_ne_edgeA (n : ℕ) (k : Fin (2 * n)) (r : Fin (2 * n + 2))
    (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j) :
    edgeCStep n k ≠ edgeA n r j h := (edgeA_ne_edgeCStep n r j h k).symm

@[simp, grind .]
theorem edgeA_ne_edgeCWrap (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) (hn : 1 ≤ n) :
    edgeA n r j h ≠ edgeCWrap n hn :=
  fun heq ↦ not_isCycleEdge_edgeA n r j h (heq ▸ isCycleEdge_edgeCWrap n hn)

@[simp, grind .]
theorem edgeCWrap_ne_edgeA (n : ℕ) (hn : 1 ≤ n) (r : Fin (2 * n + 2))
    (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j) :
    edgeCWrap n hn ≠ edgeA n r j h := (edgeA_ne_edgeCWrap n r j h hn).symm

/-- Complete classification of bipartite edges: every bipartite edge has the form `edgeA n r j h`.
-/
theorem exists_edgeA_of_isBipartiteEdge (n : ℕ)
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (he : IsBipartiteEdge n e) :
    ∃ (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j),
      e = edgeA n r j h := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ x y =>
  rw [isBipartiteEdge_iff, mem_edgeSet] at he
  cases x with
  | orig u =>
    cases y with
    | orig v => simp at he
    | shadow j =>
      have hadj : BipartitePairAdj n u.succ j := he
      exact ⟨u.succ, j, hadj, rfl⟩
    | apex => simp at he
  | shadow j =>
    cases y with
    | orig u =>
      have hadj : BipartitePairAdj n u.succ j :=
        (mycielskiOddCycleBipartite_adj_shadow_orig n j u).mp he |>.symm
      exact ⟨u.succ, j, hadj, Subtype.ext Sym2.eq_swap⟩
    | shadow _ => simp at he
    | apex => exact ⟨0, j, trivial, Subtype.ext Sym2.eq_swap⟩
  | apex =>
    cases y with
    | orig _ => simp at he
    | shadow j => exact ⟨0, j, trivial, rfl⟩
    | apex => simp at he

/-- Complete classification of cycle edges: every cycle edge is either `edgeCStep n k` or
`edgeCWrap n hn`. -/
theorem exists_edgeC_of_isCycleEdge (n : ℕ)
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (he : IsCycleEdge n e) :
    (∃ k : Fin (2 * n), e = edgeCStep n k) ∨ (∃ hn : 1 ≤ n, e = edgeCWrap n hn) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ x y =>
  rw [isCycleEdge_iff, SimpleGraph.mem_edgeSet] at he
  match x, y with
  | .orig _, .shadow _ | .shadow _, .orig _ | .shadow _, .shadow _
  | .apex, _ | _, .apex => exact False.elim (by simp at he)
  | .orig u, .orig v =>
  rw [mycielskiOddCycleOrig_adj_orig_orig] at he
  have hn : 1 ≤ n := by
    rcases n with _ | n <;> [exact (cycleGraph_one_adj he).elim; exact Nat.succ_pos n]
  have haux : ∀ {a b : Fin (2 * n + 1)}
      (hmem : s(.orig a, .orig b) ∈ (cycleGraph (2 * n + 1)).mycielski.edgeSet),
      (b - a).val = 1 →
      (∃ k : Fin (2 * n), (⟨s(.orig a, .orig b), hmem⟩ :
        (cycleGraph (2 * n + 1)).mycielski.edgeSet) = edgeCStep n k) ∨
      (∃ hn : 1 ≤ n, (⟨s(.orig a, .orig b), hmem⟩ :
        (cycleGraph (2 * n + 1)).mycielski.edgeSet) = edgeCWrap n hn) := by
    intro a b hmem hba
    rcases lt_or_ge a.val (2 * n) with ha_lt | ha_ge
    · left
      have hb_eq : b = (⟨a.val, ha_lt⟩ : Fin (2 * n)).succ := by
        have hle : a ≤ b := by
          by_contra hlt
          rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hlt)] at hba
          omega
        rw [Fin.coe_sub_iff_le.mpr hle] at hba
        ext; simp; omega
      subst hb_eq
      exact ⟨⟨a.val, ha_lt⟩, rfl⟩
    · right
      have ha_eq : a = Fin.last (2 * n) := by ext; simp; omega
      have hb_eq : b = 0 := by
        subst ha_eq
        by_cases hbl : b = Fin.last (2 * n)
        · subst hbl; simp at hba
        · rw [Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne (Fin.le_last b) hbl), Fin.val_last] at hba
          ext; rw [Fin.val_zero]; omega
      subst ha_eq hb_eq
      exact ⟨hn, Subtype.ext Sym2.eq_swap⟩
  rw [cycleGraph_adj'] at he
  rcases he with hab | hba
  · have hmem' : s(.orig v, .orig u) ∈ (cycleGraph (2 * n + 1)).mycielski.edgeSet :=
      Sym2.eq_swap ▸ hs
    have hswap : (⟨s(.orig u, .orig v), hs⟩ :
        (cycleGraph (2 * n + 1)).mycielski.edgeSet) = ⟨s(.orig v, .orig u), hmem'⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [hswap]; exact haux hmem' hab
  · exact haux hs hba

/-- Line-graph adjacency between two bipartite edges `edgeA n r₁ j₁ h₁` and `edgeA n r₂ j₂ h₂`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeA_edgeA (n : ℕ) (r₁ r₂ : Fin (2 * n + 2)) (j₁ j₂ : Fin (2 * n + 1))
    (h₁ : BipartitePairAdj n r₁ j₁) (h₂ : BipartitePairAdj n r₂ j₂) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeA n r₁ j₁ h₁) (edgeA n r₂ j₂ h₂) ↔
      (r₁ = r₂ ∧ j₁ ≠ j₂) ∨ (j₁ = j₂ ∧ r₁ ≠ r₂) := by
  rw [lineGraph_adj_iff_exists, ne_eq, edgeA_eq_edgeA_iff, edgeA_val, edgeA_val]
  simp only [Sym2.mem_iff, not_and]
  constructor
  · rintro ⟨hne, w, hw₁, hw₂⟩
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
    · have hr : r₁ = r₂ := bipartiteLeftVert_injective n h
      exact Or.inl ⟨hr, hne hr⟩
    · exact False.elim (bipartiteLeftVert_ne_shadow n r₁ j₂ h)
    · exact False.elim (bipartiteLeftVert_ne_shadow n r₂ j₁ h.symm)
    · have hj : j₁ = j₂ := MycielskiVert.shadow.inj h
      exact Or.inr ⟨hj, fun hr ↦ hne hr hj⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hr⟩)
    · exact ⟨fun _ ↦ hj, bipartiteLeftVert n r₁, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨fun h ↦ absurd h hr, .shadow j₁, Or.inr rfl, Or.inr rfl⟩

/-- Line-graph adjacency between a bipartite edge `edgeA n r j h` and `edgeCStep n k`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeA_edgeCStep (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) (k : Fin (2 * n)) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeA n r j h) (edgeCStep n k) ↔
      r = k.castSucc.succ ∨ r = k.succ.succ := by
  rw [lineGraph_adj_iff_exists, edgeA_val, edgeCStep_val]
  simp only [ne_eq, edgeA_ne_edgeCStep, not_false_eq_true, true_and, Sym2.mem_iff]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h2 | h2
    · exact Or.inl (bipartiteLeftVert_injective n h2)
    · exact Or.inr (bipartiteLeftVert_injective n h2)
    · cases h2
    · cases h2
  · rintro (rfl | rfl)
    · exact ⟨.orig k.castSucc, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.orig k.succ, Or.inl rfl, Or.inr rfl⟩

/-- Line-graph adjacency between `edgeCStep n k` and `edgeA n r j h`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeCStep_edgeA (n : ℕ) (k : Fin (2 * n)) (r : Fin (2 * n + 2))
    (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeCStep n k) (edgeA n r j h) ↔
      r = k.castSucc.succ ∨ r = k.succ.succ := by
  rw [adj_comm, lineGraph_adj_edgeA_edgeCStep]

/-- Line-graph adjacency between `edgeA n r j h` and `edgeCWrap n hn`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeA_edgeCWrap (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) (hn : 1 ≤ n) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeA n r j h) (edgeCWrap n hn) ↔
      r = 1 ∨ r = Fin.last (2 * n + 1) := by
  rw [lineGraph_adj_iff_exists, edgeA_val, edgeCWrap_val]
  simp only [ne_eq, edgeA_ne_edgeCWrap, not_false_eq_true, true_and, Sym2.mem_iff]
  have h1 : bipartiteLeftVert n (1 : Fin (2 * n + 2)) = .orig 0 := by
    have : (1 : Fin (2 * n + 2)) = (0 : Fin (2 * n + 1)).succ := by
      ext; rw [fin_val_one_of_pos (by omega), Fin.val_succ, Fin.val_zero]
    rw [this]; rfl
  have hlast : bipartiteLeftVert n (Fin.last (2 * n + 1)) = .orig (Fin.last (2 * n)) := rfl
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h2 | h2
    · exact Or.inl (bipartiteLeftVert_injective n (h2.trans h1.symm))
    · exact Or.inr (bipartiteLeftVert_injective n (h2.trans hlast.symm))
    · cases h2
    · cases h2
  · rintro (rfl | rfl)
    · exact ⟨.orig 0, Or.inl h1, Or.inl rfl⟩
    · exact ⟨.orig (Fin.last (2 * n)), Or.inl hlast, Or.inr rfl⟩

/-- Line-graph adjacency between `edgeCWrap n hn` and `edgeA n r j h`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeCWrap_edgeA (n : ℕ) (hn : 1 ≤ n) (r : Fin (2 * n + 2))
    (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeCWrap n hn) (edgeA n r j h) ↔
      r = 1 ∨ r = Fin.last (2 * n + 1) := by
  rw [adj_comm, lineGraph_adj_edgeA_edgeCWrap]

/-- Line-graph adjacency between two step cycle edges `edgeCStep n k₁` and `edgeCStep n k₂`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeCStep_edgeCStep (n : ℕ) (k₁ k₂ : Fin (2 * n)) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeCStep n k₁) (edgeCStep n k₂) ↔
      k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val := by
  rw [lineGraph_adj_iff_exists, ne_eq, edgeCStep_eq_edgeCStep_iff, edgeCStep_val, edgeCStep_val]
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨hne, w, hw₁, hw₂⟩
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h2 | h2
    · exact False.elim (hne (Fin.castSucc_inj.mp (MycielskiVert.orig.inj h2)))
    · right; exact (congrArg Fin.val (MycielskiVert.orig.inj h2)).symm
    · left; exact congrArg Fin.val (MycielskiVert.orig.inj h2)
    · exact False.elim (hne (Fin.succ_inj.mp (MycielskiVert.orig.inj h2)))
  · rintro (h | h)
    · refine ⟨fun heq ↦ by omega, .orig k₁.succ, Or.inr rfl, Or.inl ?_⟩
      exact congrArg MycielskiVert.orig (Fin.ext (by simp; omega))
    · refine ⟨fun heq ↦ by omega, .orig k₁.castSucc, Or.inl rfl, Or.inr ?_⟩
      exact congrArg MycielskiVert.orig (Fin.ext (by simp; omega))

/-- Line-graph adjacency between `edgeCStep n k` and `edgeCWrap n hn`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeCStep_edgeCWrap (n : ℕ) (k : Fin (2 * n)) (hn : 1 ≤ n) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeCStep n k) (edgeCWrap n hn) ↔
      k.val = 0 ∨ k.val + 1 = 2 * n := by
  rw [lineGraph_adj_iff_exists, edgeCStep_val, edgeCWrap_val]
  simp only [ne_eq, edgeCStep_ne_edgeCWrap, not_false_eq_true, true_and, Sym2.mem_iff]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h2 | h2
    · left; exact congrArg Fin.val (MycielskiVert.orig.inj h2)
    · exfalso; have hv : k.val = 2 * n := congrArg Fin.val (MycielskiVert.orig.inj h2); omega
    · exfalso; have hv : k.val + 1 = 0 := congrArg Fin.val (MycielskiVert.orig.inj h2); omega
    · right; exact congrArg Fin.val (MycielskiVert.orig.inj h2)
  · rintro (h | h)
    · refine ⟨.orig 0, Or.inl (congrArg MycielskiVert.orig (Fin.ext ?_)), Or.inl rfl⟩
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_castSucc]; exact h.symm
    · refine ⟨.orig (Fin.last (2 * n)),
        Or.inr (congrArg MycielskiVert.orig (Fin.ext ?_)), Or.inr rfl⟩
      simp only [Fin.val_last, Fin.val_succ]; exact h.symm

/-- Line-graph adjacency between `edgeCWrap n hn` and `edgeCStep n k`. -/
@[simp, grind =]
theorem lineGraph_adj_edgeCWrap_edgeCStep (n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n)) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeCWrap n hn) (edgeCStep n k) ↔
      k.val = 0 ∨ k.val + 1 = 2 * n := by
  rw [adj_comm, lineGraph_adj_edgeCStep_edgeCWrap]

/-- `edgeCWrap n hn` is not adjacent to itself in the line graph. -/
@[grind .]
theorem not_lineGraph_adj_edgeCWrap_edgeCWrap (n : ℕ) (hn : 1 ≤ n) :
    ¬ (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj (edgeCWrap n hn) (edgeCWrap n hn) :=
  (cycleGraph (2 * n + 1)).mycielski.lineGraph.loopless.irrefl _

/-! ### 4. Level Sets `L_r` and `L_j'` (`Remark \ref{level}`) -/

/-- Row level set `L_r` (`0 ≤ r ≤ 2n+1`) in `(cycleGraph (2 * n + 1)).mycielski.lineGraph`. -/
@[expose] def levelL (n : ℕ) (r : Fin (2 * n + 2)) :
    Set (cycleGraph (2 * n + 1)).mycielski.edgeSet :=
  {e | ∃ (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j), e = edgeA n r j h}

/-- Definitional equation for `levelL`. -/
lemma levelL_def (n : ℕ) (r : Fin (2 * n + 2)) :
    levelL n r = {e | ∃ (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j), e = edgeA n r j h} :=
  rfl

/-- Characterization of membership in `levelL n r`. -/
@[simp, grind =]
theorem mem_levelL_iff (n : ℕ) (r : Fin (2 * n + 2))
    (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    e ∈ levelL n r ↔ ∃ (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j), e = edgeA n r j h :=
  Iff.rfl

/-- Column level set `L_j'` (`j : Fin (2 * n + 1)`) in
`(cycleGraph (2 * n + 1)).mycielski.lineGraph`. -/
@[expose] def levelLPrime (n : ℕ) (j : Fin (2 * n + 1)) :
    Set (cycleGraph (2 * n + 1)).mycielski.edgeSet :=
  {e | ∃ (r : Fin (2 * n + 2)) (h : BipartitePairAdj n r j), e = edgeA n r j h}

/-- Definitional equation for `levelLPrime`. -/
lemma levelLPrime_def (n : ℕ) (j : Fin (2 * n + 1)) :
    levelLPrime n j =
      {e | ∃ (r : Fin (2 * n + 2)) (h : BipartitePairAdj n r j), e = edgeA n r j h} := rfl

/-- Characterization of membership in `levelLPrime n j`. -/
@[simp, grind =]
theorem mem_levelLPrime_iff (n : ℕ) (j : Fin (2 * n + 1))
    (e : (cycleGraph (2 * n + 1)).mycielski.edgeSet) :
    e ∈ levelLPrime n j ↔ ∃ (r : Fin (2 * n + 2)) (h : BipartitePairAdj n r j), e = edgeA n r j h :=
  Iff.rfl

/-- Every element of `levelL n r` is a bipartite edge. -/
theorem isBipartiteEdge_of_mem_levelL {n : ℕ} {r : Fin (2 * n + 2)}
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (he : e ∈ levelL n r) :
    IsBipartiteEdge n e := by
  rcases he with ⟨j, h, rfl⟩; exact isBipartiteEdge_edgeA n r j h

/-- Every element of `levelLPrime n j` is a bipartite edge. -/
theorem isBipartiteEdge_of_mem_levelLPrime {n : ℕ} {j : Fin (2 * n + 1)}
    {e : (cycleGraph (2 * n + 1)).mycielski.edgeSet} (he : e ∈ levelLPrime n j) :
    IsBipartiteEdge n e := by
  rcases he with ⟨r, h, rfl⟩; exact isBipartiteEdge_edgeA n r j h

/-- `levelL n r` is a clique in `(cycleGraph (2 * n + 1)).mycielski.lineGraph`. -/
theorem levelL_isClique (n : ℕ) (r : Fin (2 * n + 2)) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.IsClique (levelL n r) := by
  rintro _ ⟨j₁, h₁, rfl⟩ _ ⟨j₂, h₂, rfl⟩ hne
  rw [lineGraph_adj_edgeA_edgeA]
  exact Or.inl ⟨rfl, fun hj ↦ hne (by subst hj; rfl)⟩

/-- `levelLPrime n j` is a clique in `(cycleGraph (2 * n + 1)).mycielski.lineGraph`. -/
theorem levelLPrime_isClique (n : ℕ) (j : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).mycielski.lineGraph.IsClique (levelLPrime n j) := by
  rintro _ ⟨r₁, h₁, rfl⟩ _ ⟨r₂, h₂, rfl⟩ hne
  rw [lineGraph_adj_edgeA_edgeA]
  exact Or.inr ⟨rfl, fun hr ↦ hne (by subst hr; rfl)⟩

/-- Explicit characterization of the apex row `L_0 = {a_{0j'} | j : Fin (2 * n + 1)}`. -/
theorem levelL_zero_eq (n : ℕ) :
    levelL n 0 = Set.range (fun j : Fin (2 * n + 1) ↦ edgeA n 0 j trivial) := by
  ext e
  simp only [mem_levelL_iff, Set.mem_range]
  exact ⟨fun ⟨j, _, he⟩ ↦ ⟨j, he.symm⟩, fun ⟨j, he⟩ ↦ ⟨j, trivial, he.symm⟩⟩

/-- For `2 ≤ n`, `L_1 = {a_{1,2'}, a_{1,(2n+1)'}}`. -/
theorem levelL_one_eq {n : ℕ} (hn : 2 ≤ n) :
    levelL n (1 : Fin (2 * n + 2)) =
      {edgeA n (1 : Fin (2 * n + 2)) (1 : Fin (2 * n + 1))
          (by
            have h01 : (0 : Fin (2 * n + 1)) + 1 = 1 := by abel
            have h := bipartitePairAdj_succ_add_one (by omega : 1 ≤ n) 0
            rwa [h01] at h),
       edgeA n (1 : Fin (2 * n + 2)) (Fin.last (2 * n))
          (by
            have h1 : (1 : Fin (2 * n + 2)) = (0 : Fin (2 * n + 1)).succ :=
              Fin.ext (fin_val_one_of_pos (by omega))
            rw [h1, ← fin_zero_sub_one_eq_last (2 * n)]
            exact bipartitePairAdj_succ_sub_one (by omega) 0)} := by
  have h1 : (1 : Fin (2 * n + 2)) = (0 : Fin (2 * n + 1)).succ :=
    Fin.ext (fin_val_one_of_pos (by omega))
  ext e
  simp only [mem_levelL_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hadj, rfl⟩
    have hadj' := hadj
    rw [h1, bipartitePairAdj_succ, cycleGraph_odd_adj_iff (by omega)] at hadj'
    rcases hadj' with rfl | rfl
    · right; rw [edgeA_eq_edgeA_iff]; exact ⟨rfl, fin_zero_sub_one_eq_last (2 * n)⟩
    · left; simp
  · rintro (rfl | rfl) <;> exact ⟨_, _, rfl⟩

/-- For `2 ≤ n` and every `i : Fin (2 * n + 1)`, row `levelL n i.succ` equals the two-element
set `{a_{i.succ,(i-1)'}, a_{i.succ,(i+1)'}}`. -/
theorem levelL_interior_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n + 1)) :
    levelL n i.succ =
      {edgeA n i.succ (i - 1) (bipartitePairAdj_succ_sub_one (by omega) i),
       edgeA n i.succ (i + 1) (bipartitePairAdj_succ_add_one (by omega) i)} := by
  ext e
  simp only [mem_levelL_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hadj, rfl⟩
    rw [bipartitePairAdj_succ, cycleGraph_odd_adj_iff (by omega)] at hadj
    rcases hadj with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl) <;> exact ⟨_, _, rfl⟩

/-- For `2 ≤ n`, `L_{2n+1} = {a_{(2n+1)1'}, a_{(2n+1)(2n)'}}`. -/
theorem levelL_last_eq {n : ℕ} (hn : 2 ≤ n) :
    levelL n (Fin.last (2 * n + 1)) =
      {edgeA n (Fin.last (2 * n + 1)) 0
          (by
            have h := bipartitePairAdj_succ_add_one (by omega : 1 ≤ n) (Fin.last (2 * n))
            rwa [Fin.succ_last, fin_last_add_one_eq_zero] at h),
       edgeA n (Fin.last (2 * n + 1)) (Fin.last (2 * n) - 1)
          (bipartitePairAdj_succ_sub_one (by omega) (Fin.last (2 * n)))} := by
  ext e
  simp only [mem_levelL_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hadj, rfl⟩
    have hadj' : (cycleGraph (2 * n + 1)).Adj (Fin.last (2 * n)) j := hadj
    rw [cycleGraph_odd_adj_iff (by omega)] at hadj'
    rcases hadj' with rfl | rfl
    · exact Or.inr (by simp)
    · left; rw [edgeA_eq_edgeA_iff]; exact ⟨rfl, fin_last_add_one_eq_zero (2 * n)⟩
  · rintro (rfl | rfl) <;> exact ⟨_, _, rfl⟩

/-- For every `2 ≤ n` and every `j : Fin (2 * n + 1)`,
`L_j' = {a_{0j'}, a_{(j-1)j'}, a_{(j+1)j'}}`. -/
theorem levelLPrime_eq {n : ℕ} (hn : 2 ≤ n) (j : Fin (2 * n + 1)) :
    levelLPrime n j =
      {edgeA n 0 j trivial,
       edgeA n (j - 1).succ j (by
         have hj1 : j - 1 + 1 = j := by abel
         have h := bipartitePairAdj_succ_add_one (by omega : 1 ≤ n) (j - 1)
         rwa [hj1] at h),
       edgeA n (j + 1).succ j (by
         have hj2 : j + 1 - 1 = j := by abel
         have h := bipartitePairAdj_succ_sub_one (by omega : 1 ≤ n) (j + 1)
         rwa [hj2] at h)} := by
  ext e
  simp only [mem_levelLPrime_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hadj, rfl⟩
    revert hadj
    refine Fin.cases ?_ ?_ r
    · intro _; exact Or.inl (by simp)
    · intro i hadj
      rw [bipartitePairAdj_succ, adj_comm, cycleGraph_odd_adj_iff (by omega)] at hadj
      rcases hadj with rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by simp))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨(j - 1).succ, _, rfl⟩
    · exact ⟨(j + 1).succ, _, rfl⟩

/-! ### 5. Line-Graph Orientation `D` (Steps I–III) and Subgraph Semi-Transitivity -/

/-- Orientation `D` of `(cycleGraph (2 * n + 1)).mycielski.lineGraph` orienting bipartite-pair,
cycle, and mixed edges. -/
@[expose] def mycielskiOddCycleLineOrientation (n : ℕ) :
    Digraph (cycleGraph (2 * n + 1)).mycielski.edgeSet where
  Adj e₁ e₂ :=
    (∃ (r₁ r₂ : Fin (2 * n + 2)) (j₁ j₂ : Fin (2 * n + 1))
        (h₁ : BipartitePairAdj n r₁ j₁) (h₂ : BipartitePairAdj n r₂ j₂),
      e₁ = edgeA n r₁ j₁ h₁ ∧ e₂ = edgeA n r₂ j₂ h₂ ∧
        ((r₁ = r₂ ∧ j₁ < j₂) ∨ (j₁ = j₂ ∧ r₂ < r₁))) ∨
    (∃ (k₁ k₂ : Fin (2 * n)),
      e₁ = edgeCStep n k₁ ∧ e₂ = edgeCStep n k₂ ∧ k₂.val + 1 = k₁.val) ∨
    (∃ (hn : 1 ≤ n), e₁ = edgeCWrap n hn ∧ e₂ = edgeCStep n ⟨0, by omega⟩) ∨
    (∃ (hn : 1 ≤ n), e₁ = edgeCStep n ⟨2 * n - 1, by omega⟩ ∧ e₂ = edgeCWrap n hn) ∨
    (IsBipartiteEdge n e₁ ∧ IsCycleEdge n e₂ ∧
      (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj e₁ e₂)

/-- Definitional equation for `mycielskiOddCycleLineOrientation`. -/
lemma mycielskiOddCycleLineOrientation_def (n : ℕ) :
    mycielskiOddCycleLineOrientation n =
      { Adj := fun e₁ e₂ ↦
          (∃ (r₁ r₂ : Fin (2 * n + 2)) (j₁ j₂ : Fin (2 * n + 1))
              (h₁ : BipartitePairAdj n r₁ j₁) (h₂ : BipartitePairAdj n r₂ j₂),
            e₁ = edgeA n r₁ j₁ h₁ ∧ e₂ = edgeA n r₂ j₂ h₂ ∧
              ((r₁ = r₂ ∧ j₁ < j₂) ∨ (j₁ = j₂ ∧ r₂ < r₁))) ∨
          (∃ (k₁ k₂ : Fin (2 * n)),
            e₁ = edgeCStep n k₁ ∧ e₂ = edgeCStep n k₂ ∧ k₂.val + 1 = k₁.val) ∨
          (∃ (hn : 1 ≤ n), e₁ = edgeCWrap n hn ∧ e₂ = edgeCStep n ⟨0, by omega⟩) ∨
          (∃ (hn : 1 ≤ n), e₁ = edgeCStep n ⟨2 * n - 1, by omega⟩ ∧ e₂ = edgeCWrap n hn) ∨
          (IsBipartiteEdge n e₁ ∧ IsCycleEdge n e₂ ∧
            (cycleGraph (2 * n + 1)).mycielski.lineGraph.Adj e₁ e₂) } := rfl

@[simp, grind =]
theorem mycielskiOddCycleLineOrientation_adj_edgeA_edgeA (n : ℕ)
    (r₁ r₂ : Fin (2 * n + 2)) (j₁ j₂ : Fin (2 * n + 1))
    (h₁ : BipartitePairAdj n r₁ j₁) (h₂ : BipartitePairAdj n r₂ j₂) :
    (mycielskiOddCycleLineOrientation n).Adj (edgeA n r₁ j₁ h₁) (edgeA n r₂ j₂ h₂) ↔
      (r₁ = r₂ ∧ j₁ < j₂) ∨ (j₁ = j₂ ∧ r₂ < r₁) := by
  simp only [mycielskiOddCycleLineOrientation, edgeA_eq_edgeA_iff, edgeA_ne_edgeCStep,
    edgeA_ne_edgeCWrap, not_isCycleEdge_edgeA, false_and, and_false, exists_false, or_false]
  constructor
  · rintro ⟨r₁', r₂', j₁', j₂', _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hdir⟩; exact hdir
  · intro hdir; exact ⟨r₁, r₂, j₁, j₂, h₁, h₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hdir⟩

@[simp, grind =]
theorem mycielskiOddCycleLineOrientation_adj_edgeA_edgeCStep (n : ℕ)
    (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j)
    (k : Fin (2 * n)) :
    (mycielskiOddCycleLineOrientation n).Adj (edgeA n r j h) (edgeCStep n k) ↔
      r = k.castSucc.succ ∨ r = k.succ.succ := by
  simp [mycielskiOddCycleLineOrientation]

@[simp, grind .]
theorem not_mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeA (n : ℕ)
    (k : Fin (2 * n)) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) :
    ¬ (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k) (edgeA n r j h) := by
  simp [mycielskiOddCycleLineOrientation]

@[simp, grind =]
theorem mycielskiOddCycleLineOrientation_adj_edgeA_edgeCWrap (n : ℕ)
    (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1)) (h : BipartitePairAdj n r j)
    (hn : 1 ≤ n) :
    (mycielskiOddCycleLineOrientation n).Adj (edgeA n r j h) (edgeCWrap n hn) ↔
      r = 1 ∨ r = Fin.last (2 * n + 1) := by
  simp [mycielskiOddCycleLineOrientation]

@[simp, grind .]
theorem not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeA (n : ℕ)
    (hn : 1 ≤ n) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) :
    ¬ (mycielskiOddCycleLineOrientation n).Adj (edgeCWrap n hn) (edgeA n r j h) := by
  simp [mycielskiOddCycleLineOrientation]

@[simp, grind =]
theorem mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep (n : ℕ)
    (k₁ k₂ : Fin (2 * n)) :
    (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k₁) (edgeCStep n k₂) ↔
      k₂.val + 1 = k₁.val := by
  simp only [mycielskiOddCycleLineOrientation, edgeCStep_ne_edgeA, edgeCStep_ne_edgeCWrap,
    edgeCStep_eq_edgeCStep_iff, not_isBipartiteEdge_edgeCStep, false_and, and_false,
    exists_false, false_or, or_false]
  constructor
  · rintro ⟨k₁', k₂', rfl, rfl, h⟩; exact h
  · intro h; exact ⟨k₁, k₂, rfl, rfl, h⟩

@[simp, grind =]
theorem mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep (n : ℕ)
    (hn : 1 ≤ n) (k : Fin (2 * n)) :
    (mycielskiOddCycleLineOrientation n).Adj (edgeCWrap n hn) (edgeCStep n k) ↔
      k.val = 0 := by
  simp only [mycielskiOddCycleLineOrientation, edgeCWrap_ne_edgeA, edgeCWrap_ne_edgeCStep,
    edgeCStep_ne_edgeCWrap, edgeCStep_eq_edgeCStep_iff, not_isBipartiteEdge_edgeCWrap,
    false_and, and_false, exists_false, false_or, or_false]
  constructor
  · rintro ⟨_, _, hk⟩; exact congrArg Fin.val hk
  · intro hk0; exact ⟨hn, trivial, Fin.ext hk0⟩

@[simp, grind =]
theorem mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap (n : ℕ)
    (k : Fin (2 * n)) (hn : 1 ≤ n) :
    (mycielskiOddCycleLineOrientation n).Adj (edgeCStep n k) (edgeCWrap n hn) ↔
      k.val + 1 = 2 * n := by
  simp only [mycielskiOddCycleLineOrientation, edgeCStep_ne_edgeA, edgeCStep_ne_edgeCWrap,
    edgeCWrap_ne_edgeCStep, edgeCStep_eq_edgeCStep_iff, not_isBipartiteEdge_edgeCStep,
    false_and, and_false, exists_false, false_or, or_false]
  constructor
  · rintro ⟨_, hk, _⟩; have hv := congrArg Fin.val hk; simp at hv; omega
  · intro hk; exact ⟨hn, Fin.ext (by simp; omega), trivial⟩

@[simp, grind .]
theorem not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCWrap (n : ℕ) (hn : 1 ≤ n) :
    ¬ (mycielskiOddCycleLineOrientation n).Adj (edgeCWrap n hn) (edgeCWrap n hn) := by
  simp [mycielskiOddCycleLineOrientation]

/-- There is never an arc in `mycielskiOddCycleLineOrientation n` from a cycle edge to a bipartite
edge. -/
theorem not_mycielskiOddCycleLineOrientation_adj_of_isCycleEdge_of_isBipartiteEdge
    {n : ℕ} {e₁ e₂ : (cycleGraph (2 * n + 1)).mycielski.edgeSet}
    (hc : IsCycleEdge n e₁) (hb : IsBipartiteEdge n e₂) :
    ¬ (mycielskiOddCycleLineOrientation n).Adj e₁ e₂ := by
  rcases exists_edgeA_of_isBipartiteEdge n hb with ⟨r, j, h, rfl⟩
  rcases exists_edgeC_of_isCycleEdge n hc with ⟨k, rfl⟩ | ⟨hn, rfl⟩
  · exact not_mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeA n k r j h
  · exact not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeA n hn r j h

/-- For `2 ≤ n`, `mycielskiOddCycleLineOrientation n` is a valid orientation of
`(cycleGraph (2 * n + 1)).mycielski.lineGraph`. -/
theorem mycielskiOddCycleLineOrientation_isOrientationOf {n : ℕ} (hn : 2 ≤ n) :
    (mycielskiOddCycleLineOrientation n).IsOrientationOf
      (cycleGraph (2 * n + 1)).mycielski.lineGraph := by
  have hn1 : 1 ≤ n := by omega
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext e₁ e₂
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
    rcases isBipartiteEdge_or_isCycleEdge n e₁ with hb₁ | hc₁ <;>
      rcases isBipartiteEdge_or_isCycleEdge n e₂ with hb₂ | hc₂
    · rcases exists_edgeA_of_isBipartiteEdge n hb₁ with ⟨r₁, j₁, h₁, rfl⟩
      rcases exists_edgeA_of_isBipartiteEdge n hb₂ with ⟨r₂, j₂, h₂, rfl⟩
      simp only [mycielskiOddCycleLineOrientation_adj_edgeA_edgeA]
      omega
    · exact fun _ h21 ↦
        not_mycielskiOddCycleLineOrientation_adj_of_isCycleEdge_of_isBipartiteEdge hc₂ hb₁ h21
    · exact fun h12 _ ↦
        not_mycielskiOddCycleLineOrientation_adj_of_isCycleEdge_of_isBipartiteEdge hc₁ hb₂ h12
    · rcases exists_edgeC_of_isCycleEdge n hc₁ with ⟨k₁, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases exists_edgeC_of_isCycleEdge n hc₂ with ⟨k₂, rfl⟩ | ⟨_, rfl⟩ <;>
        simp <;> omega
  · ext e₁ e₂
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    rcases isBipartiteEdge_or_isCycleEdge n e₁ with hb₁ | hc₁ <;>
      rcases isBipartiteEdge_or_isCycleEdge n e₂ with hb₂ | hc₂
    · rcases exists_edgeA_of_isBipartiteEdge n hb₁ with ⟨r₁, j₁, h₁, rfl⟩
      rcases exists_edgeA_of_isBipartiteEdge n hb₂ with ⟨r₂, j₂, h₂, rfl⟩
      simp only [mycielskiOddCycleLineOrientation_adj_edgeA_edgeA, lineGraph_adj_edgeA_edgeA]
      constructor
      · rintro ((⟨rfl, hj⟩ | ⟨rfl, hr⟩) | (⟨rfl, hj⟩ | ⟨rfl, hr⟩))
        · exact Or.inl ⟨rfl, hj.ne⟩
        · exact Or.inr ⟨rfl, hr.ne.symm⟩
        · exact Or.inl ⟨rfl, hj.ne.symm⟩
        · exact Or.inr ⟨rfl, hr.ne⟩
      · rintro (⟨rfl, hj⟩ | ⟨rfl, hr⟩)
        · rcases lt_or_gt_of_ne hj with hlt | hgt
          · exact Or.inl (Or.inl ⟨rfl, hlt⟩)
          · exact Or.inr (Or.inl ⟨rfl, hgt⟩)
        · rcases lt_or_gt_of_ne hr with hlt | hgt
          · exact Or.inr (Or.inr ⟨rfl, hlt⟩)
          · exact Or.inl (Or.inr ⟨rfl, hgt⟩)
    · rcases exists_edgeA_of_isBipartiteEdge n hb₁ with ⟨r, j, h, rfl⟩
      rcases exists_edgeC_of_isCycleEdge n hc₂ with ⟨k, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · rcases exists_edgeC_of_isCycleEdge n hc₁ with ⟨k, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases exists_edgeA_of_isBipartiteEdge n hb₂ with ⟨r, j, h, rfl⟩ <;> simp
    · rcases exists_edgeC_of_isCycleEdge n hc₁ with ⟨k₁, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases exists_edgeC_of_isCycleEdge n hc₂ with ⟨k₂, rfl⟩ | ⟨_, rfl⟩ <;>
        simp <;> omega

/-- Coordinate map sending a bipartite edge `a_{rj'}` to its grid position
`(r, j) : Fin (2 * n + 2) × Fin (2 * n + 1)`. -/
@[expose] def bipartiteEdgeToGrid (n : ℕ) (e : {e // IsBipartiteEdge n e}) :
    Fin (2 * n + 2) × Fin (2 * n + 1) :=
  e.1.1.fromRelNdrec e.1.2 (sym := (cycleGraph (2 * n + 1)).mycielski.symm)
    (fun u v _ ↦ match u, v with
      | .orig i, .shadow j => (i.succ, j)
      | .shadow j, .orig i => (i.succ, j)
      | .apex, .shadow j => (0, j)
      | .shadow j, .apex => (0, j)
      | _, _ => (0, 0))
    (fun u v _ ↦ by cases u <;> cases v <;> rfl)

@[simp, grind =]
theorem bipartiteEdgeToGrid_edgeA (n : ℕ) (r : Fin (2 * n + 2)) (j : Fin (2 * n + 1))
    (h : BipartitePairAdj n r j) :
    bipartiteEdgeToGrid n ⟨edgeA n r j h, isBipartiteEdge_edgeA n r j h⟩ = (r, j) := by
  induction r using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- `bipartiteEdgeToGrid n` is injective on `{e // IsBipartiteEdge n e}`. -/
theorem bipartiteEdgeToGrid_injective (n : ℕ) : Function.Injective (bipartiteEdgeToGrid n) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hgrid
  rcases exists_edgeA_of_isBipartiteEdge n he₁ with ⟨r₁, j₁, h₁, rfl⟩
  rcases exists_edgeA_of_isBipartiteEdge n he₂ with ⟨r₂, j₂, h₂, rfl⟩
  simp only [bipartiteEdgeToGrid_edgeA, Prod.mk.injEq] at hgrid
  rcases hgrid with ⟨rfl, rfl⟩
  rfl

/-- `bipartiteEdgeToGrid n` embeds the bipartite induced subdigraph of `D` into
`Digraph.gridOrientation (Fin (2 * n + 2)) (Fin (2 * n + 1))`. -/
@[expose] def bipartiteGridEmbedding (n : ℕ) :
    ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).Embedding
      (Digraph.gridOrientation (Fin (2 * n + 2)) (Fin (2 * n + 1))) where
  toFun := bipartiteEdgeToGrid n
  inj' := bipartiteEdgeToGrid_injective n
  map_rel_iff' {e₁ e₂} := by
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    rcases exists_edgeA_of_isBipartiteEdge n he₁ with ⟨r₁, j₁, h₁, rfl⟩
    rcases exists_edgeA_of_isBipartiteEdge n he₂ with ⟨r₂, j₂, h₂, rfl⟩
    simp

@[simp, grind =]
theorem bipartiteGridEmbedding_apply (n : ℕ) (e : {e // IsBipartiteEdge n e}) :
    bipartiteGridEmbedding n e = bipartiteEdgeToGrid n e := rfl

/-- The orientation `mycielskiOddCycleLineOrientation n` restricted to `L(B_{2n+1})` is
semi-transitive for every `n`. -/
theorem mycielskiOddCycleLineOrientation_induce_bipartite_isSemiTransitive (n : ℕ) :
    ((mycielskiOddCycleLineOrientation n).induce {e | IsBipartiteEdge n e}).IsSemiTransitive :=
  ⟨Digraph.Hom.isAcyclic_of_codomain (bipartiteGridEmbedding n).toRelHom
      (Digraph.gridOrientation_isSemiTransitiveOrientationOf _ _).isAcyclic,
    (bipartiteGridEmbedding n).isShortcutFree_of_codomain
      (Digraph.gridOrientation_isSemiTransitiveOrientationOf _ _).isShortcutFree⟩

private def cycleEdgeRank (n : ℕ) (e : {e // IsCycleEdge n e}) : ℕ :=
  e.1.1.fromRelNdrec e.1.2 (sym := (cycleGraph (2 * n + 1)).mycielski.symm)
    (fun u v _ ↦ match u, v with
      | .orig a, .orig b =>
        if (a.val = 0 ∧ b.val = 2 * n) ∨ (b.val = 0 ∧ a.val = 2 * n) then 2 * n - 1
        else if min a.val b.val = 2 * n - 1 then 2 * n
        else min a.val b.val
      | _, _ => 0)
    (fun u v _ ↦ by cases u <;> cases v <;> simp [or_comm, Nat.min_comm])

private lemma cycleEdgeRank_edgeCStep (n : ℕ) (k : Fin (2 * n)) :
    cycleEdgeRank n ⟨edgeCStep n k, isCycleEdge_edgeCStep n k⟩ =
      if k.val = 2 * n - 1 then 2 * n else k.val := by
  change (if ((k.castSucc : Fin (2 * n + 1)).val = 0 ∧ (k.succ : Fin (2 * n + 1)).val = 2 * n) ∨
        ((k.succ : Fin (2 * n + 1)).val = 0 ∧ (k.castSucc : Fin (2 * n + 1)).val = 2 * n)
      then 2 * n - 1
      else if min (k.castSucc : Fin (2 * n + 1)).val (k.succ : Fin (2 * n + 1)).val = 2 * n - 1
        then 2 * n
        else min (k.castSucc : Fin (2 * n + 1)).val (k.succ : Fin (2 * n + 1)).val) =
    if k.val = 2 * n - 1 then 2 * n else k.val
  have hk1 : k.val < 2 * n := k.2
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma cycleEdgeRank_edgeCWrap (n : ℕ) (hn : 1 ≤ n) :
    cycleEdgeRank n ⟨edgeCWrap n hn, isCycleEdge_edgeCWrap n hn⟩ = 2 * n - 1 := by
  change (if ((0 : Fin (2 * n + 1)).val = 0 ∧ (Fin.last (2 * n) : Fin (2 * n + 1)).val = 2 * n) ∨
        ((Fin.last (2 * n) : Fin (2 * n + 1)).val = 0 ∧ (0 : Fin (2 * n + 1)).val = 2 * n)
      then 2 * n - 1
      else _) = 2 * n - 1
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl ⟨rfl, rfl⟩))

private lemma cycleEdgeRank_lt_of_induce_cycle_adj {n : ℕ}
    {e₁ e₂ : {e // IsCycleEdge n e}}
    (hadj : ((mycielskiOddCycleLineOrientation n).induce {e | IsCycleEdge n e}).Adj e₁ e₂) :
    cycleEdgeRank n e₂ < cycleEdgeRank n e₁ := by
  rcases e₁ with ⟨e₁, hc₁⟩
  rcases e₂ with ⟨e₂, hc₂⟩
  rw [Digraph.induce_adj] at hadj
  rcases exists_edgeC_of_isCycleEdge n hc₁ with ⟨k₁, rfl⟩ | ⟨hn₁, rfl⟩ <;>
    rcases exists_edgeC_of_isCycleEdge n hc₂ with ⟨k₂, rfl⟩ | ⟨hn₂, rfl⟩
  · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep] at hadj
    rw [cycleEdgeRank_edgeCStep, cycleEdgeRank_edgeCStep]
    have hk1 : k₁.val < 2 * n := k₁.2
    split_ifs <;> omega
  · rw [mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap] at hadj
    rw [cycleEdgeRank_edgeCStep, cycleEdgeRank_edgeCWrap]
    split_ifs <;> omega
  · rw [mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep] at hadj
    rw [cycleEdgeRank_edgeCWrap, cycleEdgeRank_edgeCStep]
    split_ifs <;> omega
  · exact False.elim (not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCWrap n hn₁ hadj)

/-- The orientation `mycielskiOddCycleLineOrientation n` restricted to `L(C_{2n+1})` is
semi-transitive for every `n`. -/
theorem mycielskiOddCycleLineOrientation_induce_cycle_isSemiTransitive (n : ℕ) :
    ((mycielskiOddCycleLineOrientation n).induce {e | IsCycleEdge n e}).IsSemiTransitive := by
  refine ⟨?_, ?_⟩
  · intro e ht
    have hlt : ∀ {x y : {e // IsCycleEdge n e}},
        Relation.TransGen ((mycielskiOddCycleLineOrientation n).induce {e | IsCycleEdge n e}).Adj
          x y → cycleEdgeRank n y < cycleEdgeRank n x := by
      intro x y hxy; induction hxy with
      | single h => exact cycleEdgeRank_lt_of_induce_cycle_adj h
      | tail _ h ih => exact (cycleEdgeRank_lt_of_induce_cycle_adj h).trans ih
    exact Nat.lt_irrefl _ (hlt ht)
  · intro m hm a _ hchain hshort; exfalso
    have hr01 : cycleEdgeRank n (a ⟨1, by omega⟩) < cycleEdgeRank n (a ⟨0, by omega⟩) :=
      cycleEdgeRank_lt_of_induce_cycle_adj (hchain 0 (by omega))
    have hr12 : cycleEdgeRank n (a ⟨2, by omega⟩) < cycleEdgeRank n (a ⟨1, by omega⟩) :=
      cycleEdgeRank_lt_of_induce_cycle_adj (hchain 1 (by omega))
    have hr23 : cycleEdgeRank n (a ⟨3, by omega⟩) < cycleEdgeRank n (a ⟨2, by omega⟩) :=
      cycleEdgeRank_lt_of_induce_cycle_adj (hchain 2 (by omega))
    have hr3_le : ∀ (i : ℕ) (hi : i < m), 3 ≤ i →
        cycleEdgeRank n (a ⟨i, hi⟩) ≤ cycleEdgeRank n (a ⟨3, by omega⟩) := by
      intro i hi h3; induction i, h3 using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        exact le_of_lt <|
          (cycleEdgeRank_lt_of_induce_cycle_adj (hchain k hi)).trans_le (ih (by omega))
    have hr3m := hr3_le (m - 1) (by omega) (by omega)
    rcases exists_edgeC_of_isCycleEdge n (a ⟨0, by omega⟩).2 with ⟨k₀, he₀⟩ | ⟨hn₀, he₀⟩
    · have ha0 : a ⟨0, by omega⟩ = ⟨edgeCStep n k₀, isCycleEdge_edgeCStep n k₀⟩ := Subtype.ext he₀
      have hr0 : cycleEdgeRank n (a ⟨0, by omega⟩) =
          if k₀.val = 2 * n - 1 then 2 * n else k₀.val := by rw [ha0, cycleEdgeRank_edgeCStep]
      have hshort' := Digraph.induce_adj.mp hshort
      rw [he₀] at hshort'
      rcases exists_edgeC_of_isCycleEdge n (a ⟨m - 1, by omega⟩).2 with
        ⟨kₘ, heₘ⟩ | ⟨hnₘ, heₘ⟩
      · have ham : a ⟨m - 1, by omega⟩ = ⟨edgeCStep n kₘ, isCycleEdge_edgeCStep n kₘ⟩ :=
          Subtype.ext heₘ
        have hrm : cycleEdgeRank n (a ⟨m - 1, by omega⟩) =
            if kₘ.val = 2 * n - 1 then 2 * n else kₘ.val := by
          rw [ham, cycleEdgeRank_edgeCStep]
        rw [heₘ, mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCStep] at hshort'
        have hk0 : k₀.val < 2 * n := k₀.2
        split_ifs at hr0 hrm <;> omega
      · have ham : a ⟨m - 1, by omega⟩ = ⟨edgeCWrap n hnₘ, isCycleEdge_edgeCWrap n hnₘ⟩ :=
          Subtype.ext heₘ
        have hrm : cycleEdgeRank n (a ⟨m - 1, by omega⟩) = 2 * n - 1 := by
          rw [ham, cycleEdgeRank_edgeCWrap]
        rw [heₘ, mycielskiOddCycleLineOrientation_adj_edgeCStep_edgeCWrap] at hshort'
        split_ifs at hr0 <;> omega
    · have hstep0 := Digraph.induce_adj.mp (hchain 0 (by omega))
      rw [he₀] at hstep0
      rcases exists_edgeC_of_isCycleEdge n (a ⟨1, by omega⟩).2 with ⟨k₁, he₁⟩ | ⟨hn₁, he₁⟩
      · have ha1 : a ⟨1, by omega⟩ = ⟨edgeCStep n k₁, isCycleEdge_edgeCStep n k₁⟩ :=
          Subtype.ext he₁
        have hr1 : cycleEdgeRank n (a ⟨1, by omega⟩) =
            if k₁.val = 2 * n - 1 then 2 * n else k₁.val := by
          rw [ha1, cycleEdgeRank_edgeCStep]
        rw [he₁, mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCStep] at hstep0
        split_ifs at hr1 <;> omega
      · rw [he₁] at hstep0
        exact not_mycielskiOddCycleLineOrientation_adj_edgeCWrap_edgeCWrap n hn₀ hstep0

/-! ### 6. Concrete `n = 2` (`L(μ(C_5))`, `Fig. \ref{l_mu_c5}`) Sanity Checks -/

/-- Concrete checks for `n = 2`: `mycielskiOddCycleLineOrientation 2` is an orientation of
`(cycleGraph 5).mycielski.lineGraph`, with horizontal bipartite arc `a_{01'} → a_{02'}`,
vertical bipartite arc `a_{51'} → a_{21'}`, cycle arcs `c_{45} → c_{15} → c_{12}`, and mixed arc
`a_{12'} → c_{12}`. -/
theorem mycielskiOddCycleLineOrientation_two_sanity :
    (mycielskiOddCycleLineOrientation 2).IsOrientationOf (cycleGraph 5).mycielski.lineGraph ∧
      (mycielskiOddCycleLineOrientation 2).Adj
        (edgeA 2 0 0 (bipartitePairAdj_zero_of_all 2 0))
        (edgeA 2 0 1 (bipartitePairAdj_zero_of_all 2 1)) ∧
      (mycielskiOddCycleLineOrientation 2).Adj
        (edgeA 2 5 0 (by decide)) (edgeA 2 2 0 (by decide)) ∧
      (mycielskiOddCycleLineOrientation 2).Adj
        (edgeCStep 2 3) (edgeCWrap 2 (by omega)) ∧
      (mycielskiOddCycleLineOrientation 2).Adj
        (edgeCWrap 2 (by omega)) (edgeCStep 2 0) ∧
      (mycielskiOddCycleLineOrientation 2).Adj
        (edgeA 2 1 1 (by decide)) (edgeCStep 2 0) := by
  refine ⟨mycielskiOddCycleLineOrientation_isOrientationOf (by omega), ?_, ?_, ?_, ?_, ?_⟩ <;> simp

end Papers.arxiv_2509_03339
