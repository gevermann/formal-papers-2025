module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarDiskGadget

import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.CutVertex
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Planar Fan-In Reduction for `s`-`t`-Reachable Circuits

This module proves that in any planar arithmetic circuit where every high-indegree gate is a
unit-weighted addition gate whose incoming neighbors are reachable from `s` and whose outgoing
neighbors reach `t`, incoming and outgoing darts cannot alternate in any genus-zero rotation
system; hence high-indegree addition gates can be expanded into planar binary fan-in-2 trees.

## Main definitions

* `circuitReach`: reflexive-transitive directed reachability in an `ArithCircuit`.

## Main results

* `reduce_fanin_to_two`: collapses all addition gates of fan-in `≥ 3` into fan-in `≤ 2` while
  preserving `IsPlanar` and all gate polynomials, adding `∑ v, ((inEdges v).card - 2)` gates.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Cslib.Complexity.Graph.ClosedPassages
open MvPolynomial Finset

section PlanarFanInReduce

variable {F ι : Type*} [CommSemiring F]

/-- Directed reachability in an `ArithCircuit`. -/
@[expose]
def circuitReach (Φ : ArithCircuit F ι) : Fin Φ.size → Fin Φ.size → Prop :=
  Relation.ReflTransGen fun a b => a ∈ Φ.inEdges b

omit [CommSemiring F] in
lemma circuitReach_le {Φ : ArithCircuit F ι} {u v : Fin Φ.size}
    (h : circuitReach Φ u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt (Φ.acyclic _ _ hstep))

omit [CommSemiring F] in
/-- Non-alternation of incoming vs outgoing darts at any vertex `v` of a planar circuit `Φ` where
every incoming neighbor is reachable from `s` and every outgoing neighbor reaches `t`: yields two
cyclically adjacent incoming darts `a, r.rotate a` whenever `inDeg(v) ≥ 3`. -/
private lemma exists_adjacent_in_darts_of_reach (Φ : ArithCircuit F ι)
    (r : RotationSystem (toListedGraph Φ.underlyingGraph)) (hr : r.NumericalGenusZero)
    (s t v : Fin Φ.size)
    (hIn : ∀ u ∈ Φ.inEdges v, circuitReach Φ s u)
    (hOut : ∀ w ∈ Φ.outEdges v, circuitReach Φ w t)
    (h3 : 3 ≤ (Φ.inEdges v).card) :
    ∃ a : Dart (toListedGraph Φ.underlyingGraph),
      a.vertex = v.val ∧ a.reverse.vertex < v.val ∧
      (r.rotate a).reverse.vertex < v.val ∧ r.rotate (r.rotate a) ≠ a := by
  classical
  let G := Φ.underlyingGraph
  let LG := toListedGraph G
  have hLG_decl := toListedGraph_endpoints_declared G
  have hdart_lt : ∀ d : Dart LG, d.vertex < Φ.size := fun d =>
    (mem_toListedGraph_vertices G d.vertex).mp (vertex_mem hLG_decl d)
  have hdart_adj : ∀ d : Dart LG,
      G.Adj ⟨d.vertex, hdart_lt d⟩ ⟨d.reverse.vertex, hdart_lt d.reverse⟩ :=
    fun d => by
      rcases d with ⟨e, b⟩
      have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
      obtain ⟨h1, h2, _, hadj⟩ := (mem_toListedGraph_edges G _).mp hmem
      have hv0 : Dart.vertex (G := LG) (e, false) = (LG.edges[e.val]).1 := by
        change (LG.edges.getD e.val (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ e.isLt]
      have hv1 : Dart.vertex (G := LG) (e, true) = (LG.edges[e.val]).2 := by
        change (LG.edges.getD e.val (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ e.isLt]
      cases b
      · change G.Adj ⟨Dart.vertex (G := LG) (e, false), _⟩ ⟨Dart.vertex (G := LG) (e, true), _⟩
        simpa [hv0, hv1] using hadj
      · change G.Adj ⟨Dart.vertex (G := LG) (e, true), _⟩ ⟨Dart.vertex (G := LG) (e, false), _⟩
        simpa [hv0, hv1] using hadj.symm
  have hdart_ne : ∀ d : Dart LG, d.vertex ≠ d.reverse.vertex := fun d h =>
    G.ne_of_adj (hdart_adj d) (Fin.ext h)
  -- Incoming dart ↔ `d.reverse.vertex < v.val`; outgoing dart ↔ `v.val < d.reverse.vertex`!
  have hreach_ind_lt : ∀ (u : Fin Φ.size) (hsu : circuitReach Φ s u) (huv : u < v),
      (LG.toSimpleGraph.induce {w : ℕ | w < v.val}).Reachable
        ⟨s.val, lt_of_le_of_lt (circuitReach_le hsu) huv⟩ ⟨u.val, huv⟩ := by
    intro u hsu huv
    induction hsu with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b hsa hab ih =>
      have hab_lt : a < b := Φ.acyclic b a hab
      have hav : a < v := hab_lt.trans huv
      refine (ih hav).trans (SimpleGraph.Adj.reachable ?_)
      change LG.toSimpleGraph.Adj a.val b.val
      rw [toListedGraph_toSimpleGraph_adj]
      exact ⟨a.isLt, b.isLt, Φ.underlyingGraph_adj_iff.mpr (Or.inl hab)⟩
  have hreach_ind_gt' : ∀ (w : Fin Φ.size) (hwt : circuitReach Φ w t) (hvw : v < w),
      (LG.toSimpleGraph.induce {z : ℕ | v.val < z}).Reachable
        ⟨w.val, hvw⟩ ⟨t.val, lt_of_lt_of_le hvw (circuitReach_le hwt)⟩ := by
    intro w hwt
    refine Relation.ReflTransGen.head_induction_on hwt (fun _ => SimpleGraph.Reachable.refl _) ?_
    intro a b hab hbt ih hav
    have hab_lt : a < b := Φ.acyclic b a hab
    have hbv : v < b := hav.trans hab_lt
    refine (SimpleGraph.Adj.reachable ?_).trans (ih hbv)
    change LG.toSimpleGraph.Adj a.val b.val
    rw [toListedGraph_toSimpleGraph_adj]
    exact ⟨a.isLt, b.isLt, Φ.underlyingGraph_adj_iff.mpr (Or.inl hab)⟩
  -- Non-alternation between `color = true` (`< v.val`) and `color = false` (`> v.val`)!
  let color : Dart LG → Bool := fun d => decide (d.reverse.vertex < v.val)
  have hpair_lt : ∀ a b : Dart LG, a.vertex = v.val → b.vertex = v.val → a ≠ b →
      color a = true → color b = true →
      ∃ (x : Fin LG.edges.length → Bool) (P : ClosedPassages LG x) (i₀ : Fin P.count),
        P.dart i₀ false = a ∧ P.dart i₀ true = b ∧
        (∀ i : Fin P.count, (P.dart i false).vertex = v.val → i = i₀) ∧
        (∀ d : Dart LG, x d.1 = true → d.vertex ≠ v.val → d.vertex < v.val) := by
    intro a b hav hbv hab hca hcb
    have ha_lt : a.reverse.vertex < v.val := of_decide_eq_true hca
    have hb_lt : b.reverse.vertex < v.val := of_decide_eq_true hcb
    have hto_in : ∀ d : Dart LG, d.vertex = v.val → d.reverse.vertex < v.val →
        (⟨d.reverse.vertex, hdart_lt d.reverse⟩ : Fin Φ.size) ∈ Φ.inEdges v := by
      intro d hdv hdlt
      have hadj := hdart_adj d
      have hv_eq : (⟨d.vertex, hdart_lt d⟩ : Fin Φ.size) = v := Fin.ext hdv
      rw [hv_eq, Φ.underlyingGraph_adj_iff] at hadj
      rcases hadj with h | h
      · exfalso
        have hlt : v.val < d.reverse.vertex := Fin.lt_def.mp (Φ.acyclic _ _ h)
        omega
      · exact h
    have hab_ind : (LG.toSimpleGraph.induce {w : ℕ | w < v.val}).Reachable
        ⟨a.reverse.vertex, ha_lt⟩ ⟨b.reverse.vertex, hb_lt⟩ :=
      (hreach_ind_lt _ (hIn _ (hto_in a hav ha_lt)) ha_lt).symm.trans
        (hreach_ind_lt _ (hIn _ (hto_in b hbv hb_lt)) hb_lt)
    obtain ⟨x, P, i₀, hPa, hPb, hPuniq, hPsupp⟩ :=
      exists_through_darts_of_induced_reachable (S := {w : ℕ | w < v.val})
        (by simp) a b hav hbv hab ha_lt hb_lt hab_ind
    exact ⟨x, P, i₀, hPa, hPb, hPuniq, fun d hxd hdv => (hPsupp d hxd hdv).choose⟩
  have hpair_gt : ∀ c d : Dart LG, c.vertex = v.val → d.vertex = v.val → c ≠ d →
      color c = false → color d = false →
      ∃ (y : Fin LG.edges.length → Bool) (Q : ClosedPassages LG y) (j₀ : Fin Q.count),
        Q.dart j₀ false = c ∧ Q.dart j₀ true = d ∧
        (∀ j : Fin Q.count, (Q.dart j false).vertex = v.val → j = j₀) ∧
        (∀ e : Dart LG, y e.1 = true → e.vertex ≠ v.val → v.val < e.vertex) := by
    intro c d hcv hdv hcd hcc hcd'
    have hc_gt : v.val < c.reverse.vertex := by
      have h1 : ¬ c.reverse.vertex < v.val := by simpa [color] using hcc
      have h2 : c.reverse.vertex ≠ v.val := (hdart_ne c).symm ∘ (·.trans hcv.symm)
      omega
    have hd_gt : v.val < d.reverse.vertex := by
      have h1 : ¬ d.reverse.vertex < v.val := by simpa [color] using hcd'
      have h2 : d.reverse.vertex ≠ v.val := (hdart_ne d).symm ∘ (·.trans hdv.symm)
      omega
    have hto_out : ∀ e : Dart LG, e.vertex = v.val → v.val < e.reverse.vertex →
        (⟨e.reverse.vertex, hdart_lt e.reverse⟩ : Fin Φ.size) ∈ Φ.outEdges v := by
      intro e hev hegt
      have hadj := hdart_adj e
      have hv_eq : (⟨e.vertex, hdart_lt e⟩ : Fin Φ.size) = v := Fin.ext hev
      rw [hv_eq, Φ.underlyingGraph_adj_iff] at hadj
      rw [Φ.mem_outEdges_iff]
      rcases hadj with h | h
      · exact h
      · exfalso
        have hlt : e.reverse.vertex < v.val := Fin.lt_def.mp (Φ.acyclic _ _ h)
        omega
    have hcd_ind : (LG.toSimpleGraph.induce {z : ℕ | v.val < z}).Reachable
        ⟨c.reverse.vertex, hc_gt⟩ ⟨d.reverse.vertex, hd_gt⟩ :=
      (hreach_ind_gt' _ (hOut _ (hto_out c hcv hc_gt)) hc_gt).trans
        (hreach_ind_gt' _ (hOut _ (hto_out d hdv hd_gt)) hd_gt).symm
    obtain ⟨y, Q, j₀, hQc, hQd, hQuniq, hQsupp⟩ :=
      exists_through_darts_of_induced_reachable (S := {z : ℕ | v.val < z})
        (by simp) c d hcv hdv hcd hc_gt hd_gt hcd_ind
    exact ⟨y, Q, j₀, hQc, hQd, hQuniq, fun e hye hev => (hQsupp e hye hev).choose⟩
  have hcontra_passages : ∀ (a b c d : Dart LG)
      (x y : Fin LG.edges.length → Bool) (P : ClosedPassages LG x) (Q : ClosedPassages LG y)
      (i₀ : Fin P.count) (j₀ : Fin Q.count),
      P.dart i₀ false = a → P.dart i₀ true = b → Q.dart j₀ false = c → Q.dart j₀ true = d →
      (∀ i, (P.dart i false).vertex = v.val → i = i₀) →
      (∀ j, (Q.dart j false).vertex = v.val → j = j₀) →
      (∀ e : Dart LG, x e.1 = true → y e.1 = true → e.vertex ≠ v.val → False) →
      (∀ e : Dart LG, x e.1 = true → e.vertex ≠ v.val →
        ∀ f : Dart LG, y f.1 = true → f.vertex ≠ v.val → e.vertex = f.vertex → False) →
      ¬ r.Alternates a b c d := by
    intro a b c d x y P Q i₀ j₀ hPa hPb hQc hQd hPuniq hQuniq hdisj_v hdisj_opp halt
    have hdisj : ∀ e, x e = true → y e = true → False := by
      intro e hxe hye
      let e0 : Dart LG := (e, false)
      let e1 : Dart LG := (e, true)
      have hne01 : e0.vertex ≠ e1.vertex := hdart_ne e0
      by_cases hv0 : e0.vertex = v.val
      · exact hdisj_v e1 hxe hye (fun h => hne01 (hv0.trans h.symm))
      · exact hdisj_v e0 hxe hye hv0
    have hzero : r.intersectionParity P Q = false :=
      r.intersectionParity_eq_false hLG_decl hr P Q hdisj
    have hpair : ∀ (i : Fin P.count) (j : Fin Q.count),
        r.Alternates (P.dart i false) (P.dart i true) (Q.dart j false) (Q.dart j true) →
        i = i₀ ∧ j = j₀ := by
      intro i j hij
      obtain ⟨_, _, _, _, _, _, _, _, hvij, _⟩ := hij
      by_cases hvi : (P.dart i false).vertex = v.val
      · exact ⟨hPuniq i hvi, hQuniq j (hvij.symm.trans hvi)⟩
      · exfalso
        have hvj : (Q.dart j false).vertex ≠ v.val := fun h => hvi (hvij.trans h)
        exact hdisj_opp (P.dart i false) (P.supported i false) hvi
          (Q.dart j false) (Q.supported j false) hvj hvij
    unfold RotationSystem.intersectionParity at hzero
    rw [Finset.sum_eq_single j₀, Finset.sum_eq_single i₀, hPa, hPb, hQc, hQd,
      decide_eq_true halt] at hzero
    · cases hzero
    · intro i _ hi; apply decide_eq_false; intro h; exact hi (hpair i j₀ h).1
    · simp
    · intro j _ hj; apply Finset.sum_eq_zero; intro i _
      apply decide_eq_false; intro h; exact hj (hpair i j h).2
    · simp
  have hnonalt : ∀ a b c d : Dart LG, a.vertex = v.val →
      color a = color b → color c = color d → color a ≠ color c → ¬ r.Alternates a b c d := by
    intro a b c d hav hab hcd hac halt
    have halt' := halt
    obtain ⟨hab_ne, hcd_ne, _, _, _, _, hbv, hdv, hcv, _⟩ := halt'
    have hbv' : b.vertex = v.val := hbv.symm.trans hav
    have hcv' : c.vertex = v.val := hcv.symm.trans hav
    have hdv' : d.vertex = v.val := hdv.symm.trans hcv'
    cases ha' : color a with
    | true =>
      have hc' : color c = false := by
        cases hc'' : color c
        · rfl
        · exact absurd (ha'.trans hc''.symm) hac
      obtain ⟨x, P, i₀, hPa, hPb, hPuniq, hPsupp⟩ :=
        hpair_lt a b hav hbv' hab_ne ha' (hab.symm.trans ha')
      obtain ⟨y, Q, j₀, hQc, hQd, hQuniq, hQsupp⟩ :=
        hpair_gt c d hcv' hdv' hcd_ne hc' (hcd.symm.trans hc')
      exact hcontra_passages a b c d x y P Q i₀ j₀ hPa hPb hQc hQd hPuniq hQuniq
        (fun e hxe hye hev => by have := hPsupp e hxe hev; have := hQsupp e hye hev; omega)
        (fun e hxe hev f hyf hfv heq => by
          have := hPsupp e hxe hev; have := hQsupp f hyf hfv; omega) halt
    | false =>
      have hc' : color c = true := by
        cases hc'' : color c
        · exact absurd (ha'.trans hc''.symm) hac
        · rfl
      obtain ⟨x, P, i₀, hPa, hPb, hPuniq, hPsupp⟩ :=
        hpair_gt a b hav hbv' hab_ne ha' (hab.symm.trans ha')
      obtain ⟨y, Q, j₀, hQc, hQd, hQuniq, hQsupp⟩ :=
        hpair_lt c d hcv' hdv' hcd_ne hc' (hcd.symm.trans hc')
      exact hcontra_passages a b c d x y P Q i₀ j₀ hPa hPb hQc hQd hPuniq hQuniq
        (fun e hxe hye hev => by have := hPsupp e hxe hev; have := hQsupp e hye hev; omega)
        (fun e hxe hev f hyf hfv heq => by
          have := hPsupp e hxe hev; have := hQsupp f hyf hfv; omega) halt
  -- Count incoming darts at `v`: at least `3`!
  let inDarts : Finset (Dart LG) :=
    Finset.univ.filter fun d : Dart LG => d.vertex = v.val ∧ d.reverse.vertex < v.val
  have hinDarts_card : 3 ≤ inDarts.card := by
    have hinj : (Φ.inEdges v).card ≤ inDarts.card := by
      have hex_d : ∀ u ∈ Φ.inEdges v, ∃ d ∈ inDarts, d.reverse.vertex = u.val := by
        intro u hu
        have huv : u < v := Φ.acyclic v u hu
        have hadj : G.Adj u v := Φ.underlyingGraph_adj_iff.mpr (Or.inl hu)
        have hmem : (u.val, v.val) ∈ LG.edges :=
          (mem_toListedGraph_edges G (u.val, v.val)).mpr ⟨u.isLt, v.isLt, huv, hadj⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        let d : Dart LG := (⟨idx, hidx⟩, true)
        have hdv : d.vertex = v.val := by
          change (LG.edges.getD idx (0, 0)).2 = v.val
          rw [List.getD_eq_getElem _ _ hidx, hget]
        have hdrv : d.reverse.vertex = u.val := by
          change (LG.edges.getD idx (0, 0)).1 = u.val
          rw [List.getD_eq_getElem _ _ hidx, hget]
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv, by rw [hdrv]; exact huv⟩, hdrv⟩
      refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ Φ.inEdges v then (hex_d u h).choose
        else (hex_d _ (Finset.card_pos.mp (by omega : 0 < (Φ.inEdges v).card)).choose_spec).choose)
        (fun u hu => by
          dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hu)]
          exact (hex_d u (Finset.mem_coe.mp hu)).choose_spec.1)
        (fun u₁ hu₁ u₂ hu₂ h => by
          dsimp only at h
          rw [dite_eq_left (Finset.mem_coe.mp hu₁), dite_eq_left (Finset.mem_coe.mp hu₂)] at h
          have h1 := (hex_d u₁ (Finset.mem_coe.mp hu₁)).choose_spec.2
          have h2 := (hex_d u₂ (Finset.mem_coe.mp hu₂)).choose_spec.2
          exact Fin.ext
            (h1.symm.trans ((congrArg (fun d : Dart LG => d.reverse.vertex) h).trans h2)))
    omega
  obtain ⟨d0, hd0⟩ := Finset.card_pos.mp (by omega : 0 < inDarts.card)
  have hv_ne : ∃ a : Dart LG, a.vertex = v.val := ⟨d0, (Finset.mem_filter.mp hd0).2.1⟩
  obtain ⟨a, b, hav, hbv, hcab, hspan⟩ :=
    r.exists_consecutive_class_of_no_alternates color hv_ne hnonalt
  -- Whether `color a = true` (incoming is `[a, b]`) or `color a = false` (outgoing is `[a, b]`),
  -- the incoming class forms a single cyclic arc of size `≥ 3`, so its first element `x` satisfies
  -- `x ∈ inDarts`, `r.rotate x ∈ inDarts`, and `r.rotate (r.rotate x) ≠ x`!
  have hdeg_ge3 : 3 ≤ Function.minimalPeriod r.rotate a := by
    have hsub : inDarts ⊆ Finset.univ.filter fun d : Dart LG => d.vertex = v.val :=
      fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩
    have hcard_fib : (Finset.univ.filter fun d : Dart LG => d.vertex = v.val).card ≤
        Function.minimalPeriod r.rotate a := by
      have hpos_per : 0 < Function.minimalPeriod r.rotate a :=
        Function.minimalPeriod_pos_of_mem_periodicPts (r.rotate.injective.mem_periodicPts a)
      have hle := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun d : Dart LG =>
          d.vertex = v.val) (t := Finset.univ)
        (fun d => (⟨if d.vertex = v.val then r.rotationDistance a d else 0, by
          split_ifs with h
          · exact r.rotationDistance_lt_period (hav.trans h.symm)
          · exact hpos_per⟩ : Fin (Function.minimalPeriod r.rotate a)))
        (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy hxy => by
          have hxv := (Finset.mem_filter.mp hx).2
          have hyv := (Finset.mem_filter.mp hy).2
          have hd_eq : r.rotationDistance a x = r.rotationDistance a y := by
            have := congrArg Fin.val hxy
            simpa [hxv, hyv] using this
          exact (r.pow_rotationDistance a x (hav.trans hxv.symm)).symm.trans
            (hd_eq ▸ r.pow_rotationDistance a y (hav.trans hyv.symm)))
      simpa using hle
    exact hinDarts_card.trans ((Finset.card_le_card hsub).trans hcard_fib)
  have hrot2_ne : ∀ x : Dart LG, x.vertex = v.val → r.rotate (r.rotate x) ≠ x := by
    intro x hxv heq
    obtain ⟨i, hi⟩ := (r.sameCycle_iff a x).mpr (hav.trans hxv.symm)
    have hper_eq : Function.minimalPeriod r.rotate x = Function.minimalPeriod r.rotate a := by
      rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro m
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
        ← hi, ← Equiv.Perm.coe_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply,
        ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply, (r.rotate ^ i).apply_eq_iff_eq]
    have hpt : Function.IsPeriodicPt r.rotate 2 x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt]; exact heq
    have hle2 := hpt.minimalPeriod_le (by omega)
    omega
  cases hca : color a with
  | true =>
    -- Incoming darts are `[a, b]` in `portRank`!
    have hle_ab : r.portRank a ≤ r.portRank b := ((hspan a hav).mp rfl).2
    have hdist_iff : ∀ d : Dart LG, d.vertex = v.val →
        (d ∈ inDarts ↔ r.rotationDistance a d ≤ r.rotationDistance a b) := fun d hdv => by
      have hcol : d ∈ inDarts ↔ color d = color a := by
        simp [inDarts, hdv, color, hca]
      rw [hcol, hspan d hdv, ← r.rotationDistance_le_iff_portRank_between a b d
        (hav.trans hbv.symm) (hav.trans hdv.symm) hle_ab]
    have hne_ab : a ≠ b := by
      intro heq; subst heq
      have hsub1 : inDarts ⊆ {a} := fun d hd => by
        have hdv := (Finset.mem_filter.mp hd).2.1
        have hd0 : r.rotationDistance a d = 0 := by
          have := (hdist_iff d hdv).mp hd; rw [r.rotationDistance_self] at this; omega
        have := r.pow_rotationDistance a d (hav.trans hdv.symm)
        simp only [hd0, pow_zero, Equiv.Perm.coe_one, id_eq] at this
        exact Finset.mem_singleton.mpr this.symm
      have := Finset.card_le_card hsub1; simp at this; omega
    have hra_v : (r.rotate a).vertex = v.val := (r.vertex_rotate a).trans hav
    have hra_in : r.rotate a ∈ inDarts := by
      rw [hdist_iff _ hra_v]
      have hpos : 0 < r.rotationDistance a b :=
        r.rotationDistance_pos_of_ne a b (hav.trans hbv.symm) hne_ab.symm
      have hne_ra : r.rotate a ≠ a := by
        intro h; have := hrot2_ne a hav; rw [h, h] at this; exact this rfl
      rw [r.rotationDistance_rotate_of_ne a a rfl hne_ra, r.rotationDistance_self]
      omega
    exact ⟨a, hav, of_decide_eq_true hca, (Finset.mem_filter.mp hra_in).2.2, hrot2_ne a hav⟩
  | false =>
    -- Outgoing darts are `[a, b]` in `portRank`; incoming darts start at `x := r.rotate b`!
    have hle_ab : r.portRank a ≤ r.portRank b := ((hspan a hav).mp rfl).2
    have hnot_in : ∀ d : Dart LG, d.vertex = v.val →
        (d ∉ inDarts ↔ r.rotationDistance a d ≤ r.rotationDistance a b) := fun d hdv => by
      have hcol : d ∉ inDarts ↔ color d = color a := by
        simp [inDarts, hdv, color, hca]
      rw [hcol, hspan d hdv, ← r.rotationDistance_le_iff_portRank_between a b d
        (hav.trans hbv.symm) (hav.trans hdv.symm) hle_ab]
    let x := r.rotate b
    have hxv : x.vertex = v.val := (r.vertex_rotate b).trans hbv
    have hxb_ne : x ≠ a := by
      intro hxa
      -- Every dart at `v` has distance ≤ `dist a b` (all outgoing), contradicting `inDarts ≥ 3`.
      have hd0_v := (Finset.mem_filter.mp hd0).2.1
      have hmax := r.rotationDistance_of_rotate_eq a b (hav.trans hbv.symm) hxa
      have hlt := r.rotationDistance_lt_period (hav.trans hd0_v.symm)
      exact (hnot_in d0 hd0_v).mpr (by omega) hd0
    have hdist_x : r.rotationDistance a x = r.rotationDistance a b + 1 :=
      r.rotationDistance_rotate_of_ne a b (hav.trans hbv.symm) hxb_ne
    have hx_in : x ∈ inDarts := by
      by_contra hxn
      have := (hnot_in x hxv).mp hxn
      omega
    have hrx_v : (r.rotate x).vertex = v.val := (r.vertex_rotate x).trans hxv
    have hrx_ne_a : r.rotate x ≠ a := by
      intro hrx
      -- Then `inDarts ⊆ {x}` (size 1), contradicting `inDarts.card ≥ 3`!
      have hmax := r.rotationDistance_of_rotate_eq a x (hav.trans hxv.symm) hrx
      have hsub1 : inDarts ⊆ {x} := fun d hd => by
        have hdv := (Finset.mem_filter.mp hd).2.1
        have hlt := r.rotationDistance_lt_period (hav.trans hdv.symm)
        have hgt : r.rotationDistance a b < r.rotationDistance a d := by
          have := mt (hnot_in d hdv).mpr (not_not.mpr hd); omega
        have heq : r.rotationDistance a d = r.rotationDistance a x := by omega
        have := (r.pow_rotationDistance a d (hav.trans hdv.symm)).symm.trans
          (heq ▸ r.pow_rotationDistance a x (hav.trans hxv.symm))
        exact Finset.mem_singleton.mpr this
      have := Finset.card_le_card hsub1; simp at this; omega
    have hrx_in : r.rotate x ∈ inDarts := by
      by_contra hrxn
      have h1 := (hnot_in (r.rotate x) hrx_v).mp hrxn
      have h2 := r.rotationDistance_rotate_of_ne a x (hav.trans hxv.symm) hrx_ne_a
      omega
    exact ⟨x, hxv, (Finset.mem_filter.mp hx_in).2.2, (Finset.mem_filter.mp hrx_in).2.2,
      hrot2_ne x hxv⟩

/-- Step 2: Single planar fan-in reduction step on a planar circuit `Φ` at an addition gate `v`
with `inDeg(v) ≥ 3`, unit incoming weights, and `s`-`t`-reachability of all incoming/outgoing
neighbors. Peels two cyclically adjacent incoming edges `{u₁, u₂}` onto a fresh `.add` gate
inserted immediately before `v`, decreasing `∑ x, ((inEdges x).card - 2)` by `1`. -/
private lemma split_fanin_step (Φ : ArithCircuit F ι) (hP : Φ.IsPlanar) (s t : Fin Φ.size)
    (hAll : ∀ v : Fin Φ.size, 3 ≤ (Φ.inEdges v).card →
      Φ.gate v = .add ∧ (∀ u ∈ Φ.inEdges v, Φ.wireWeight u v = 1) ∧
      (∀ u ∈ Φ.inEdges v, circuitReach Φ s u) ∧ (∀ w ∈ Φ.outEdges v, circuitReach Φ w t))
    (v : Fin Φ.size) (hv3 : 3 ≤ (Φ.inEdges v).card) :
    ∃ (Ψ : ArithCircuit F ι) (emb : Fin Φ.size ↪ Fin Ψ.size),
      Ψ.size = Φ.size + 1 ∧ Ψ.IsPlanar ∧
      (∀ x : Fin Φ.size, Ψ.gatePoly (emb x) = Φ.gatePoly x) ∧
      (∀ z : Fin Ψ.size, 3 ≤ (Ψ.inEdges z).card →
        Ψ.gate z = .add ∧ (∀ u ∈ Ψ.inEdges z, Ψ.wireWeight u z = 1) ∧
        (∀ u ∈ Ψ.inEdges z, circuitReach Ψ (emb s) u) ∧
        (∀ w ∈ Ψ.outEdges z, circuitReach Ψ w (emb t))) ∧
      (∑ x : Fin Ψ.size, ((Ψ.inEdges x).card - 2)) + 1 =
        ∑ x : Fin Φ.size, ((Φ.inEdges x).card - 2) := by
  classical
  obtain ⟨hgv, hwgv, hIn_v, hOut_v⟩ := hAll v hv3
  obtain ⟨r, hr⟩ := (isPlanarGraph_iff_exists_rotationSystem Φ.underlyingGraph).mp
    (Φ.isPlanar_iff.mp hP)
  obtain ⟨a, hav, ha_lt, hra_lt, hproper⟩ :=
    exists_adjacent_in_darts_of_reach Φ r hr s t v hIn_v hOut_v hv3
  let LG := toListedGraph Φ.underlyingGraph
  have hdart_lt : ∀ d : Dart LG, d.vertex < Φ.size := fun d =>
    (mem_toListedGraph_vertices Φ.underlyingGraph d.vertex).mp
      (vertex_mem (toListedGraph_endpoints_declared Φ.underlyingGraph) d)
  let u₁ : Fin Φ.size := ⟨a.reverse.vertex, hdart_lt a.reverse⟩
  let u₂ : Fin Φ.size := ⟨(r.rotate a).reverse.vertex, hdart_lt (r.rotate a).reverse⟩
  have hdart_in : ∀ d : Dart LG, d.vertex = v.val → d.reverse.vertex < v.val →
      (⟨d.reverse.vertex, hdart_lt d.reverse⟩ : Fin Φ.size) ∈ Φ.inEdges v := by
    intro d hdv hlt
    rcases d with ⟨e, b⟩
    have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
    obtain ⟨h1, h2, _, hadj⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp hmem
    have hv0 : Dart.vertex (G := LG) (e, false) = (LG.edges[e.val]).1 := by
      change (LG.edges.getD e.val (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ e.isLt]
    have hv1 : Dart.vertex (G := LG) (e, true) = (LG.edges[e.val]).2 := by
      change (LG.edges.getD e.val (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ e.isLt]
    have hGadj : Φ.underlyingGraph.Adj
        ⟨(Dart.reverse (G := LG) (e, b)).vertex, hdart_lt (Dart.reverse (G := LG) (e, b))⟩ v := by
      cases b
      · change Φ.underlyingGraph.Adj ⟨Dart.vertex (G := LG) (e, true), _⟩ v
        have hv_eq : (⟨(LG.edges[e.val]).1, h1⟩ : Fin Φ.size) = v := Fin.ext (hv0.symm.trans hdv)
        rw [← hv_eq]; simpa [hv1] using hadj.symm
      · change Φ.underlyingGraph.Adj ⟨Dart.vertex (G := LG) (e, false), _⟩ v
        have hv_eq : (⟨(LG.edges[e.val]).2, h2⟩ : Fin Φ.size) = v := Fin.ext (hv1.symm.trans hdv)
        rw [← hv_eq]; simpa [hv0] using hadj
    rw [Φ.underlyingGraph_adj_iff] at hGadj
    rcases hGadj with h | h
    · exact h
    · exfalso; have hlt' : v.val < (Dart.reverse (G := LG) (e, b)).vertex :=
        Fin.lt_def.mp (Φ.acyclic _ _ h); omega
  have hu₁_in : u₁ ∈ Φ.inEdges v := hdart_in a hav ha_lt
  have hu₂_in : u₂ ∈ Φ.inEdges v := hdart_in (r.rotate a) ((r.vertex_rotate a).trans hav) hra_lt
  have hne_a_ra : a ≠ r.rotate a := fun h => hproper (by rw [← h, ← h])
  have hu₁_ne_u₂ : u₁ ≠ u₂ := by
    intro heq
    have hveq : a.reverse.vertex = (r.rotate a).reverse.vertex := congrArg Fin.val heq
    -- `LG` is simple (`edges.Nodup`), so two darts at `v` with the same opposite vertex are equal.
    have hpair_eq : ∀ d : Dart LG, d.vertex = v.val → d.reverse.vertex < v.val →
        LG.edges[d.1.val] = (d.reverse.vertex, v.val) := by
      intro d hdv hlt
      rcases d with ⟨e, b⟩
      have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
      obtain ⟨_, _, hord, _⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp hmem
      have hv0 : Dart.vertex (G := LG) (e, false) = (LG.edges[e.val]).1 := by
        change (LG.edges.getD e.val (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ e.isLt]
      have hv1 : Dart.vertex (G := LG) (e, true) = (LG.edges[e.val]).2 := by
        change (LG.edges.getD e.val (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ e.isLt]
      cases b
      · rw [hv0] at hdv; change (LG.edges.getD e.val (0, 0)).2 < v.val at hlt
        rw [List.getD_eq_getElem _ _ e.isLt] at hlt; omega
      · rw [hv1] at hdv; change LG.edges[e.val] = ((LG.edges.getD e.val (0, 0)).1, v.val)
        rw [List.getD_eq_getElem _ _ e.isLt]; exact Prod.ext rfl hdv
    have he1 := hpair_eq a hav ha_lt
    have he2 := hpair_eq (r.rotate a) ((r.vertex_rotate a).trans hav) hra_lt
    have hidx_eq : a.1 = (r.rotate a).1 := Fin.ext ((List.Nodup.getElem_inj_iff
      (toListedGraph_edges_nodup Φ.underlyingGraph)).mp (he1.trans (by rw [hveq, ← he2])))
    have hb_true : ∀ d : Dart LG, d.vertex = v.val → d.reverse.vertex < v.val → d.2 = true := by
      intro d hdv hdlt
      rcases d with ⟨e, b⟩
      cases b
      · exfalso
        have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
        obtain ⟨_, _, hord, _⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp hmem
        have hv0 : Dart.vertex (G := LG) (e, false) = (LG.edges[e.val]).1 := by
          change (LG.edges.getD e.val (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ e.isLt]
        have hv1 : Dart.vertex (G := LG) (e, true) = (LG.edges[e.val]).2 := by
          change (LG.edges.getD e.val (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ e.isLt]
        have h1 : (LG.edges[e.val]).1 = v.val := hv0.symm.trans hdv
        have h2 : (LG.edges[e.val]).2 < v.val := hv1 ▸ hdlt
        omega
      · rfl
    have hb1 : a.2 = true := hb_true a hav ha_lt
    have hb2 : (r.rotate a).2 = true := hb_true (r.rotate a) ((r.vertex_rotate a).trans hav) hra_lt
    exact hne_a_ra (Prod.ext hidx_eq (hb1.trans hb2.symm))
  -- Insert fresh `.add` vertex `w` at index `v.val` (shifting `x ≥ v` up by `1`)!
  let emb : Fin Φ.size ↪ Fin (Φ.size + 1) :=
    ⟨fun x => if x < v then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩,
      fun x y hxy => by
        dsimp only at hxy
        by_cases hx : x < v <;> by_cases hy : y < v
        · rw [ite_eq_left hx, ite_eq_left hy] at hxy
          have h1 := congrArg Fin.val hxy; dsimp only at h1; exact Fin.ext h1
        · rw [ite_eq_left hx, ite_eq_right hy] at hxy
          have h1 := congrArg Fin.val hxy
          have hx' : x.val < v.val := hx; have hy' : ¬ y.val < v.val := hy
          dsimp only at h1; omega
        · rw [ite_eq_right hx, ite_eq_left hy] at hxy
          have h1 := congrArg Fin.val hxy
          have hx' : ¬ x.val < v.val := hx; have hy' : y.val < v.val := hy
          dsimp only at h1; omega
        · rw [ite_eq_right hx, ite_eq_right hy] at hxy
          have h1 := congrArg Fin.val hxy; dsimp only at h1; exact Fin.ext (by omega)⟩
  let wIdx : Fin (Φ.size + 1) := ⟨v.val, by omega⟩
  have hemb_val : ∀ x : Fin Φ.size, (emb x).val = if x < v then x.val else x.val + 1 := fun x => by
    change (if x < v then (⟨x.val, _⟩ : Fin (Φ.size + 1)) else ⟨x.val + 1, _⟩).val = _
    split_ifs <;> rfl
  have hemb_lt : ∀ x y : Fin Φ.size, emb x < emb y ↔ x < y := fun x y => by
    change (emb x).val < (emb y).val ↔ x.val < y.val
    rw [hemb_val, hemb_val]
    by_cases hx : x < v <;> by_cases hy : y < v
    · rw [ite_eq_left hx, ite_eq_left hy]
    · rw [ite_eq_left hx, ite_eq_right hy]
      have hx' : x.val < v.val := hx; have hy' : ¬ y.val < v.val := hy; omega
    · rw [ite_eq_right hx, ite_eq_left hy]
      have hx' : ¬ x.val < v.val := hx; have hy' : y.val < v.val := hy; omega
    · rw [ite_eq_right hx, ite_eq_right hy]; omega
  have hemb_ne_w : ∀ x : Fin Φ.size, emb x ≠ wIdx := fun x h => by
    have hv := congrArg Fin.val h; rw [hemb_val] at hv; dsimp only [wIdx] at hv
    by_cases hx : x < v
    · rw [ite_eq_left hx] at hv; have hx' : x.val < v.val := hx; omega
    · rw [ite_eq_right hx] at hv; have hx' : ¬ x.val < v.val := hx; omega
  have hemb_u_lt_w : ∀ u ∈ Φ.inEdges v, emb u < wIdx := fun u hu => by
    have huv := Φ.acyclic v u hu
    rw [Fin.lt_def, hemb_val, ite_eq_left huv]; exact huv
  have hw_lt_v : wIdx < emb v := by
    rw [Fin.lt_def, hemb_val, ite_eq_right (lt_irrefl v)]; dsimp only [wIdx]; omega
  let unemb (z : Fin (Φ.size + 1)) (_hz : z ≠ wIdx) : Fin Φ.size :=
    if h : z.val < v.val then ⟨z.val, by omega⟩ else ⟨z.val - 1, by omega⟩
  have hemb_unemb : ∀ (z : Fin (Φ.size + 1)) (hz : z ≠ wIdx), emb (unemb z hz) = z := by
    intro z hz
    have hzne : z.val ≠ v.val := fun h => hz (Fin.ext h)
    apply Fin.ext; rw [hemb_val]
    by_cases hlt : z.val < v.val
    · have hu_val : (unemb z hz).val = z.val := by simp [unemb, hlt]
      have hu_lt : unemb z hz < v := Fin.lt_def.mpr (hu_val.symm ▸ hlt)
      rw [ite_eq_left hu_lt, hu_val]
    · have hu_val : (unemb z hz).val = z.val - 1 := by simp [unemb, hlt]
      have hu_nlt : ¬ unemb z hz < v := by rw [Fin.lt_def, hu_val]; omega
      rw [ite_eq_right hu_nlt, hu_val]; omega
  let Ψ : ArithCircuit F ι :=
    { size := Φ.size + 1
      gate := fun z => if hz : z = wIdx then .add else Φ.gate (unemb z hz)
      inEdges := fun z =>
        if hz : z = wIdx then {emb u₁, emb u₂}
        else if unemb z hz = v then
          insert wIdx (((Φ.inEdges v).erase u₁ |>.erase u₂).image emb)
        else (Φ.inEdges (unemb z hz)).image emb
      wireWeight := fun a b =>
        if hb : b = wIdx then 1
        else if ha : a = wIdx then 1
        else Φ.wireWeight (unemb a ha) (unemb b hb)
      acyclic := fun z a ha => by
        by_cases hzw : z = wIdx
        · rw [dite_eq_left hzw] at ha; subst hzw
          rcases Finset.mem_insert.mp ha with rfl | h2
          · exact hemb_u_lt_w u₁ hu₁_in
          · rw [Finset.mem_singleton.mp h2]; exact hemb_u_lt_w u₂ hu₂_in
        · rw [dite_eq_right hzw] at ha
          by_cases hzv : unemb z hzw = v
          · rw [ite_eq_left hzv] at ha
            have hz_eq : z = emb v := (hemb_unemb z hzw).symm.trans (congrArg emb hzv)
            rw [hz_eq]
            rcases Finset.mem_insert.mp ha with rfl | h2
            · exact hw_lt_v
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              exact (hemb_lt u v).mpr (Φ.acyclic v u (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase hu)))
          · rw [ite_eq_right hzv] at ha
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
            rw [← hemb_unemb z hzw]
            exact (hemb_lt u (unemb z hzw)).mpr (Φ.acyclic _ u hu)
      input_inEdges_empty := fun z hz => by
        by_cases hzw : z = wIdx
        · rw [dite_eq_left hzw] at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · rw [dite_eq_right hzw] at hz ⊢
          have hzv : unemb z hzw ≠ v := by
            intro h; rw [h, hgv] at hz; rcases hz with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
          rw [ite_eq_right hzv, Φ.input_inEdges_empty (unemb z hzw) hz, Finset.image_empty] }
  -- Prove `Ψ.IsPlanar` via `isPlanarGraph_splitVertex` on `[a, r.rotate a]`!
  have hΨplanar : Ψ.IsPlanar := by
    rw [Ψ.isPlanar_iff]
    let f : Fin (Φ.size + 1) ↪ Fin (Φ.size + 1) :=
      ⟨fun z => if hz : z = wIdx then Fin.last Φ.size else (unemb z hz).castSucc,
        fun x y hxy => by
          dsimp only at hxy
          by_cases hx : x = wIdx <;> by_cases hy : y = wIdx
          · exact hx.trans hy.symm
          · rw [dite_eq_left hx, dite_eq_right hy] at hxy
            have := congrArg Fin.val hxy; simp at this; omega
          · rw [dite_eq_right hx, dite_eq_left hy] at hxy
            have := congrArg Fin.val hxy; simp at this; omega
          · rw [dite_eq_right hx, dite_eq_right hy] at hxy
            have h1 : unemb x hx = unemb y hy := Fin.castSucc_injective _ hxy
            exact (hemb_unemb x hx).symm.trans ((congrArg emb h1).trans (hemb_unemb y hy))⟩
    have hsplit := isPlanarGraph_splitVertex Φ.underlyingGraph r hr a (r.rotate a)
      (r.vertex_rotate a).symm hproper
    refine isPlanarGraph_of_emb f (fun x y hxy => ?_) hsplit
    -- Every edge of `Ψ.underlyingGraph` maps to an edge of the vertex-split graph!
    have hsel_iff : ∀ d : Dart LG,
        (d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a (r.rotate a)) ↔
        (d = a ∨ d = r.rotate a) := fun d => by
      have hdist_ra : r.rotationDistance a (r.rotate a) = 1 := by
        rw [r.rotationDistance_rotate_of_ne a a rfl hne_a_ra.symm, r.rotationDistance_self]
      rw [hdist_ra]
      constructor
      · rintro ⟨hdv, hle⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · left; simpa [h0] using (r.pow_rotationDistance a d hdv.symm).symm
        · right; simpa [h1] using (r.pow_rotationDistance a d hdv.symm).symm
      · rintro (rfl | rfl)
        · exact ⟨rfl, by rw [r.rotationDistance_self]; omega⟩
        · exact ⟨r.vertex_rotate a, by rw [hdist_ra]⟩
    have hdir : ∀ z p : Fin (Φ.size + 1), p ∈ Ψ.inEdges z →
        (SimpleGraph.fromRel (fun x' y' : Fin (Φ.size + 1) =>
          (x'.val = a.vertex ∧ y' = Fin.last Φ.size) ∨
          ∃ d : Dart LG,
            x'.val = (if d.vertex = a.vertex ∧
                r.rotationDistance a d ≤ r.rotationDistance a (r.rotate a)
              then Φ.size else d.vertex) ∧
            y'.val = (if d.reverse.vertex = a.vertex ∧
                r.rotationDistance a d.reverse ≤ r.rotationDistance a (r.rotate a)
              then Φ.size else d.reverse.vertex))).Adj (f p) (f z) := by
      intro z p hp
      have hne_pz : p ≠ z := ne_of_lt (Ψ.acyclic z p hp)
      have hne_fpz : f p ≠ f z := fun h => hne_pz (f.injective h)
      rw [SimpleGraph.fromRel_adj]
      refine ⟨hne_fpz, ?_⟩
      -- Helper: given an undirected edge `G.Adj c d` in `Φ`, locate its dart in `LG`!
      have hdart_of_edge : ∀ (x0 y0 : Fin Φ.size), Φ.underlyingGraph.Adj x0 y0 →
          ∃ d : Dart LG, d.vertex = x0.val ∧ d.reverse.vertex = y0.val := by
        intro x0 y0 hadj
        have hne : x0.val ≠ y0.val := Fin.val_ne_of_ne (Φ.underlyingGraph.ne_of_adj hadj)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp
            ((mem_toListedGraph_edges Φ.underlyingGraph (x0.val, y0.val)).mpr
              ⟨x0.isLt, y0.isLt, hlt, hadj⟩)
          refine ⟨(⟨idx, hidx⟩, false), ?_, ?_⟩
          · change (LG.edges.getD idx (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ hidx, hget]
          · change (LG.edges.getD idx (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ hidx, hget]
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp
            ((mem_toListedGraph_edges Φ.underlyingGraph (y0.val, x0.val)).mpr
              ⟨y0.isLt, x0.isLt, hgt, hadj.symm⟩)
          refine ⟨(⟨idx, hidx⟩, true), ?_, ?_⟩
          · change (LG.edges.getD idx (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ hidx, hget]
          · change (LG.edges.getD idx (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ hidx, hget]
      have hf_w : f wIdx = Fin.last Φ.size := by
        change (if hz : wIdx = wIdx then Fin.last Φ.size else (unemb wIdx hz).castSucc) = _
        rw [dite_eq_left rfl]
      have hf_other : ∀ (z : Fin (Φ.size + 1)) (hz : z ≠ wIdx), (f z).val = (unemb z hz).val := by
        intro z hz
        change (if hz' : z = wIdx then Fin.last Φ.size else (unemb z hz').castSucc).val = _
        rw [dite_eq_right hz]; rfl
      have hf_emb : ∀ x : Fin Φ.size, (f (emb x)).val = x.val := fun x => by
        have hne := hemb_ne_w x
        rw [hf_other (emb x) hne, emb.injective (hemb_unemb (emb x) hne)]
      have hdart_ne : ∀ d : Dart LG, d.vertex ≠ d.reverse.vertex := by
        rintro ⟨e, b⟩
        have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
        obtain ⟨_, _, hord, _⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp hmem
        have hv0 : Dart.vertex (G := LG) (e, false) = (LG.edges[e.val]).1 := by
          change (LG.edges.getD e.val (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ e.isLt]
        have hv1 : Dart.vertex (G := LG) (e, true) = (LG.edges[e.val]).2 := by
          change (LG.edges.getD e.val (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ e.isLt]
        cases b
        · change Dart.vertex (G := LG) (e, false) ≠ Dart.vertex (G := LG) (e, true)
          rw [hv0, hv1]; omega
        · change Dart.vertex (G := LG) (e, true) ≠ Dart.vertex (G := LG) (e, false)
          rw [hv0, hv1]; omega
      by_cases hzw : z = wIdx
      · rw [show Ψ.inEdges z = {emb u₁, emb u₂} by simp [Ψ, hzw]] at hp
        have hfz : f z = Fin.last Φ.size := hzw ▸ hf_w
        rcases Finset.mem_insert.mp hp with rfl | hp2
        · have hfp : (f (emb u₁)).val = u₁.val := hf_emb u₁
          right; right; refine ⟨a, ?_, ?_⟩
          · rw [hfz, Fin.val_last, ite_eq_left ((hsel_iff a).mpr (Or.inl rfl))]
          · have hnr : ¬ (a.reverse = a ∨ a.reverse = r.rotate a) := by
              rintro (h | h)
              · exact hdart_ne a (congrArg Dart.vertex h).symm
              · have := congrArg Dart.vertex h; rw [r.vertex_rotate, hav] at this; omega
            rw [hfp, ite_eq_right (mt (hsel_iff _).mp hnr)]
        · rw [Finset.mem_singleton.mp hp2]
          have hfp : (f (emb u₂)).val = u₂.val := hf_emb u₂
          right; right; refine ⟨r.rotate a, ?_, ?_⟩
          · rw [hfz, Fin.val_last, ite_eq_left ((hsel_iff _).mpr (Or.inr rfl))]
          · have hnr : ¬ ((r.rotate a).reverse = a ∨ (r.rotate a).reverse = r.rotate a) := by
              rintro (h | h)
              · have := congrArg Dart.vertex h; rw [hav] at this; omega
              · exact hdart_ne (r.rotate a) (congrArg Dart.vertex h).symm
            rw [hfp, ite_eq_right (mt (hsel_iff _).mp hnr)]
      · by_cases hzv : unemb z hzw = v
        · have hz_in : Ψ.inEdges z =
              insert wIdx (((Φ.inEdges v).erase u₁ |>.erase u₂).image emb) := by
            simp [Ψ, hzw, hzv]
          rw [hz_in] at hp
          have hfz : (f z).val = v.val := (hf_other z hzw).trans (congrArg Fin.val hzv)
          rcases Finset.mem_insert.mp hp with rfl | hp2
          · right; left; exact ⟨hfz.trans hav.symm, hf_w⟩
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp2
            have hu_ne2 : u ≠ u₂ := (Finset.mem_erase.mp hu).1
            have hu_ne1 : u ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            have hu_in : u ∈ Φ.inEdges v := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
            obtain ⟨d, hdv, hdu⟩ := hdart_of_edge v u (Φ.underlyingGraph_adj_iff.mpr (Or.inr hu_in))
            have hfp : (f (emb u)).val = u.val := hf_emb u
            have hnd : ¬ (d = a ∨ d = r.rotate a) := by
              rintro (rfl | rfl)
              · exact hu_ne1 (Fin.ext hdu.symm)
              · exact hu_ne2 (Fin.ext hdu.symm)
            have hndr : ¬ (d.reverse = a ∨ d.reverse = r.rotate a) := by
              have huv := Φ.acyclic v u hu_in
              rintro (h | h)
              · have := congrArg Dart.vertex h; rw [hdu, hav] at this; omega
              · have := congrArg Dart.vertex h; rw [hdu, r.vertex_rotate, hav] at this; omega
            right; right; refine ⟨d, ?_, ?_⟩
            · rw [hfz, ite_eq_right (mt (hsel_iff _).mp hnd), hdv]
            · rw [hfp, ite_eq_right (mt (hsel_iff _).mp hndr), hdu]
        · have hz_in : Ψ.inEdges z = (Φ.inEdges (unemb z hzw)).image emb := by
            simp [Ψ, hzw, hzv]
          rw [hz_in] at hp
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨d, hdu, hdz⟩ :=
            hdart_of_edge u (unemb z hzw) (Φ.underlyingGraph_adj_iff.mpr (Or.inl hu))
          have hfp : (f (emb u)).val = u.val := hf_emb u
          have hfz : (f z).val = (unemb z hzw).val := hf_other z hzw
          have hnd : ¬ (d = a ∨ d = r.rotate a) := by
            rintro (rfl | rfl)
            · have huv : u < unemb z hzw := Φ.acyclic _ u hu
              have h1 : v.val = u.val := hav.symm.trans hdu
              have h2 : (unemb z hzw).val < v.val := hdz ▸ ha_lt
              omega
            · have huv : u < unemb z hzw := Φ.acyclic _ u hu
              have h1 : v.val = u.val := ((r.vertex_rotate a).trans hav).symm.trans hdu
              have h2 : (unemb z hzw).val < v.val := hdz ▸ hra_lt
              omega
          have hndr : ¬ (d.reverse = a ∨ d.reverse = r.rotate a) := by
            rintro (h | h)
            · exact hzv (Fin.ext (hdz.symm.trans ((congrArg Dart.vertex h).trans hav)))
            · exact hzv (Fin.ext (hdz.symm.trans ((congrArg Dart.vertex h).trans
                ((r.vertex_rotate a).trans hav))))
          left; right; refine ⟨d, ?_, ?_⟩
          · rw [hfp, ite_eq_right (mt (hsel_iff _).mp hnd), hdu]
          · rw [hfz, ite_eq_right (mt (hsel_iff _).mp hndr), hdz]
    rw [Ψ.underlyingGraph_adj_iff] at hxy
    rcases hxy with h | h
    · exact hdir y x h
    · exact (hdir x y h).symm
  -- Gate polynomial preservation!
  have hpoly : ∀ k : ℕ, ∀ x : Fin Φ.size, x.val < k → Ψ.gatePoly (emb x) = Φ.gatePoly x := by
    intro k
    induction k with
    | zero => intro x hx; omega
    | succ k ih =>
      intro x hx
      have hne := hemb_ne_w x
      have hun : unemb (emb x) hne = x := emb.injective (hemb_unemb (emb x) hne)
      have hgx : Ψ.gate (emb x) = Φ.gate x := by simp [Ψ, hne, hun]
      rcases hlabel : Φ.gate x with varx | c | _ | _
      · rw [Ψ.gatePoly_var (hgx.trans hlabel), Φ.gatePoly_var hlabel]
      · rw [Ψ.gatePoly_const (hgx.trans hlabel), Φ.gatePoly_const hlabel]
      · rw [Ψ.gatePoly_add (hgx.trans hlabel), Φ.gatePoly_add hlabel]
        by_cases hxv : x = v
        · rcases hxv with rfl
          have hin : Ψ.inEdges (emb x) =
              insert wIdx (((Φ.inEdges x).erase u₁ |>.erase u₂).image emb) := by
            simp [Ψ, hne, hun]
          have hgw : Ψ.gate wIdx = .add := by simp [Ψ]
          have hw_poly : Ψ.gatePoly wIdx = Φ.gatePoly u₁ + Φ.gatePoly u₂ := by
            rw [Ψ.gatePoly_add hgw, show Ψ.inEdges wIdx = {emb u₁, emb u₂} by simp [Ψ],
              Finset.sum_pair (fun h => hu₁_ne_u₂ (emb.injective h))]
            have h1 : Ψ.wireWeight (emb u₁) wIdx = 1 := by simp [Ψ]
            have h2 : Ψ.wireWeight (emb u₂) wIdx = 1 := by simp [Ψ]
            rw [h1, h2, map_one, one_mul, one_mul,
              ih u₁ (by have := Fin.lt_def.mp (Φ.acyclic x u₁ hu₁_in); omega),
              ih u₂ (by have := Fin.lt_def.mp (Φ.acyclic x u₂ hu₂_in); omega)]
          have hw_nmem : wIdx ∉ (((Φ.inEdges x).erase u₁ |>.erase u₂).image emb) := by
            intro hm; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; exact hemb_ne_w u hu
          rw [hin, Finset.sum_insert hw_nmem,
            show Ψ.wireWeight wIdx (emb x) = 1 by simp [Ψ, hne], map_one, one_mul, hw_poly,
            Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
          have hrest : ∑ u ∈ (Φ.inEdges x).erase u₁ |>.erase u₂,
                C (Ψ.wireWeight (emb u) (emb x)) * Ψ.gatePoly (emb u) =
              ∑ u ∈ (Φ.inEdges x).erase u₁ |>.erase u₂, Φ.gatePoly u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu_in := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
            have hne_u := hemb_ne_w u
            have hun_u : unemb (emb u) hne_u = u := emb.injective (hemb_unemb (emb u) hne_u)
            rw [show Ψ.wireWeight (emb u) (emb x) = Φ.wireWeight u x by
                simp [Ψ, hne, hne_u, hun, hun_u],
              hwgv u hu_in, map_one, one_mul,
              ih u (by have := Fin.lt_def.mp (Φ.acyclic x u hu_in); omega)]
          rw [hrest]
          have hrhs : ∑ u ∈ Φ.inEdges x, C (Φ.wireWeight u x) * Φ.gatePoly u =
              ∑ u ∈ Φ.inEdges x, Φ.gatePoly u :=
            Finset.sum_congr rfl fun u hu => by rw [hwgv u hu, map_one, one_mul]
          rw [hrhs]
          have h1 := Finset.add_sum_erase (Φ.inEdges x) Φ.gatePoly hu₁_in
          have hu₂_er : u₂ ∈ (Φ.inEdges x).erase u₁ := Finset.mem_erase.mpr ⟨hu₁_ne_u₂.symm, hu₂_in⟩
          have h2 := Finset.add_sum_erase ((Φ.inEdges x).erase u₁) Φ.gatePoly hu₂_er
          rw [← h1, ← h2, add_assoc]
        · have hin : Ψ.inEdges (emb x) = (Φ.inEdges x).image emb := by simp [Ψ, hne, hun, hxv]
          rw [hin, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne_u := hemb_ne_w u
          have hun_u : unemb (emb u) hne_u = u := emb.injective (hemb_unemb (emb u) hne_u)
          rw [show Ψ.wireWeight (emb u) (emb x) = Φ.wireWeight u x by
              simp [Ψ, hne, hne_u, hun, hun_u],
            ih u (by have := Fin.lt_def.mp (Φ.acyclic x u hu); omega)]
      · have hxv : x ≠ v := fun h => by rw [h, hgv] at hlabel; cases hlabel
        rw [Ψ.gatePoly_mul (hgx.trans hlabel), Φ.gatePoly_mul hlabel]
        have hin : Ψ.inEdges (emb x) = (Φ.inEdges x).image emb := by simp [Ψ, hne, hun, hxv]
        rw [hin, Finset.prod_image (fun _ _ _ _ h => emb.injective h)]
        refine Finset.prod_congr rfl fun u hu => ?_
        have hne_u := hemb_ne_w u
        have hun_u : unemb (emb u) hne_u = u := emb.injective (hemb_unemb (emb u) hne_u)
        rw [show Ψ.wireWeight (emb u) (emb x) = Φ.wireWeight u x by
            simp [Ψ, hne, hne_u, hun, hun_u],
          ih u (by have := Fin.lt_def.mp (Φ.acyclic x u hu); omega)]
  -- Lift directed reachability from `Φ` to `Ψ`!
  have hlift : ∀ x y : Fin Φ.size, circuitReach Φ x y → circuitReach Ψ (emb x) (emb y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      refine ih.trans ?_
      have hne_b := hemb_ne_w b
      have hun_b : unemb (emb b) hne_b = b := emb.injective (hemb_unemb (emb b) hne_b)
      by_cases hbv : b = v
      · subst hbv
        by_cases ha1 : a = u₁
        · subst ha1
          exact (Relation.ReflTransGen.single (b := wIdx) (by simp [Ψ])).tail
            (by simp [Ψ, hne_b, hun_b])
        · by_cases ha2 : a = u₂
          · subst ha2
            exact (Relation.ReflTransGen.single (b := wIdx) (by simp [Ψ])).tail
              (by simp [Ψ, hne_b, hun_b])
          · refine Relation.ReflTransGen.single ?_
            simp only [Ψ, dite_eq_right hne_b, hun_b, ↓reduceIte, Finset.mem_insert,
              Finset.mem_image, Finset.mem_erase]
            exact Or.inr ⟨a, ⟨ha2, ha1, hab⟩, rfl⟩
      · refine Relation.ReflTransGen.single ?_
        simp only [Ψ, dite_eq_right hne_b, hun_b, ite_eq_right hbv, Finset.mem_image]
        exact ⟨a, hab, rfl⟩
  -- Prove the invariant `hAll` for `Ψ`!
  have hAll_Ψ : ∀ z : Fin Ψ.size, 3 ≤ (Ψ.inEdges z).card →
      Ψ.gate z = .add ∧ (∀ u ∈ Ψ.inEdges z, Ψ.wireWeight u z = 1) ∧
      (∀ u ∈ Ψ.inEdges z, circuitReach Ψ (emb s) u) ∧
      (∀ w ∈ Ψ.outEdges z, circuitReach Ψ w (emb t)) := by
    intro z hz3
    have hzw : z ≠ wIdx := fun h => by
      subst h
      have hle : (Ψ.inEdges wIdx).card ≤ 2 := by
        rw [show Ψ.inEdges wIdx = {emb u₁, emb u₂} by simp [Ψ]]; exact Finset.card_le_two
      omega
    let x := unemb z hzw
    have hz_eq : z = emb x := (hemb_unemb z hzw).symm
    have hx3 : 3 ≤ (Φ.inEdges x).card := by
      by_cases hxv : x = v
      · exact hxv ▸ hv3
      · have hin : Ψ.inEdges z = (Φ.inEdges x).image emb := by simp [Ψ, hzw, x, hxv]
        rw [hin, Finset.card_image_of_injective _ emb.injective] at hz3; exact hz3
    obtain ⟨hgx, hwgx, hIn_x, hOut_x⟩ := hAll x hx3
    refine ⟨by simp [Ψ, hzw, x, hgx], fun a ha => ?_, fun a ha => ?_, fun y hy => ?_⟩
    · by_cases haw : a = wIdx
      · simp [Ψ, hzw, haw]
      · have hne_a : a ≠ wIdx := haw
        have ha_in : unemb a hne_a ∈ Φ.inEdges x := by
          by_cases hxv : x = v
          · have hin : Ψ.inEdges z =
                insert wIdx (((Φ.inEdges v).erase u₁ |>.erase u₂).image emb) := by
              simp [Ψ, hzw, x, hxv]
            rw [hin] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha2
            · exact absurd rfl hne_a
            · obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp ha2
              have : unemb a hne_a = u := emb.injective ((hemb_unemb a hne_a).trans hua.symm)
              rw [this, hxv]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
          · have hin : Ψ.inEdges z = (Φ.inEdges x).image emb := by simp [Ψ, hzw, x, hxv]
            rw [hin] at ha
            obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp ha
            have : unemb a hne_a = u := emb.injective ((hemb_unemb a hne_a).trans hua.symm)
            rwa [this]
        simp only [Ψ, dite_eq_right hzw, dite_eq_right hne_a]
        exact hwgx _ ha_in
    · by_cases haw : a = wIdx
      · subst haw
        exact (hlift s u₁ (hIn_v u₁ hu₁_in)).tail (by simp [Ψ])
      · have hne_a : a ≠ wIdx := haw
        have ha_in : unemb a hne_a ∈ Φ.inEdges x := by
          by_cases hxv : x = v
          · have hin : Ψ.inEdges z =
                insert wIdx (((Φ.inEdges v).erase u₁ |>.erase u₂).image emb) := by
              simp [Ψ, hzw, x, hxv]
            rw [hin] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha2
            · exact absurd rfl hne_a
            · obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp ha2
              have : unemb a hne_a = u := emb.injective ((hemb_unemb a hne_a).trans hua.symm)
              rw [this, hxv]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
          · have hin : Ψ.inEdges z = (Φ.inEdges x).image emb := by simp [Ψ, hzw, x, hxv]
            rw [hin] at ha
            obtain ⟨u, hu, hua⟩ := Finset.mem_image.mp ha
            have : unemb a hne_a = u := emb.injective ((hemb_unemb a hne_a).trans hua.symm)
            rwa [this]
        rw [← hemb_unemb a hne_a]
        exact hlift s (unemb a hne_a) (hIn_x _ ha_in)
    · rw [Ψ.mem_outEdges_iff] at hy
      by_cases hyw : y = wIdx
      · subst hyw
        have hlt := Ψ.acyclic wIdx z hy
        -- `wIdx` has `inEdges = {emb u₁, emb u₂}` (`u₁, u₂ ∈ inEdges v`), so `x = u₁` or `u₂`,
        -- hence `x ∈ Φ.inEdges v` → `v ∈ Φ.outEdges x`, and `wIdx → emb v →* emb t`!
        have hxv_edge : v ∈ Φ.outEdges x := by
          rw [Φ.mem_outEdges_iff]
          have : z ∈ ({emb u₁, emb u₂} : Finset _) := by simpa [Ψ] using hy
          rcases Finset.mem_insert.mp this with h1 | h2
          · have : x = u₁ := emb.injective (hz_eq.symm.trans h1); exact this ▸ hu₁_in
          · have : x = u₂ := emb.injective (hz_eq.symm.trans (Finset.mem_singleton.mp h2))
            exact this ▸ hu₂_in
        have hne_v := hemb_ne_w v
        have hun_v : unemb (emb v) hne_v = v := emb.injective (hemb_unemb (emb v) hne_v)
        exact Relation.ReflTransGen.head (by simp [Ψ, hne_v, hun_v]) (hlift v t (hOut_x v hxv_edge))
      · have hy_out : unemb y hyw ∈ Φ.outEdges x := by
          rw [Φ.mem_outEdges_iff]
          by_cases hyv : unemb y hyw = v
          · have hin : Ψ.inEdges y =
                insert wIdx (((Φ.inEdges v).erase u₁ |>.erase u₂).image emb) := by
              simp [Ψ, hyw, hyv]
            rw [hin] at hy
            rcases Finset.mem_insert.mp hy with h1 | h2
            · exact absurd h1 hzw
            · obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp h2
              have : x = u := emb.injective (hz_eq.symm.trans huz.symm)
              rw [this, hyv]; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
          · have hin : Ψ.inEdges y = (Φ.inEdges (unemb y hyw)).image emb := by simp [Ψ, hyw, hyv]
            rw [hin] at hy
            obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hy
            have : x = u := emb.injective (hz_eq.symm.trans huz.symm)
            rwa [this]
        rw [← hemb_unemb y hyw]
        exact hlift (unemb y hyw) t (hOut_x _ hy_out)
  -- Measure drops by exactly `1`!
  have hdrop : (∑ z : Fin Ψ.size, ((Ψ.inEdges z).card - 2)) + 1 =
      ∑ x : Fin Φ.size, ((Φ.inEdges x).card - 2) := by
    have hsplit_sum : ∑ z : Fin Ψ.size, ((Ψ.inEdges z).card - 2) =
        ((Ψ.inEdges wIdx).card - 2) +
          ∑ x : Fin Φ.size, ((Ψ.inEdges (emb x)).card - 2) := by
      have huniv : (Finset.univ : Finset (Fin Ψ.size)) =
          insert wIdx (Finset.univ.image emb) := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hz : z = wIdx
        · exact Or.inl hz
        · exact Or.inr ⟨unemb z hz, hemb_unemb z hz⟩
      have hwn : wIdx ∉ Finset.univ.image emb := by
        intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm; exact hemb_ne_w x hx
      rw [huniv, Finset.sum_insert hwn, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
    have hw_term : (Ψ.inEdges wIdx).card - 2 = 0 := by
      have : (Ψ.inEdges wIdx).card ≤ 2 := by
        rw [show Ψ.inEdges wIdx = {emb u₁, emb u₂} by simp [Ψ]]; exact Finset.card_le_two
      omega
    have hv_term : (Ψ.inEdges (emb v)).card - 2 + 1 = (Φ.inEdges v).card - 2 := by
      have hne_v := hemb_ne_w v
      have hun_v : unemb (emb v) hne_v = v := emb.injective (hemb_unemb (emb v) hne_v)
      have hin : Ψ.inEdges (emb v) =
          insert wIdx (((Φ.inEdges v).erase u₁ |>.erase u₂).image emb) := by
        simp [Ψ, hne_v, hun_v]
      have hwn : wIdx ∉ ((Φ.inEdges v).erase u₁ |>.erase u₂).image emb := by
        intro hm; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; exact hemb_ne_w u hu
      rw [hin, Finset.card_insert_of_notMem hwn, Finset.card_image_of_injective _ emb.injective,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁_ne_u₂.symm, hu₂_in⟩),
        Finset.card_erase_of_mem hu₁_in]
      omega
    have hother_term : ∀ x : Fin Φ.size, x ≠ v →
        (Ψ.inEdges (emb x)).card - 2 = (Φ.inEdges x).card - 2 := by
      intro x hxv
      have hne_x := hemb_ne_w x
      have hun_x : unemb (emb x) hne_x = x := emb.injective (hemb_unemb (emb x) hne_x)
      have hin : Ψ.inEdges (emb x) = (Φ.inEdges x).image emb := by simp [Ψ, hne_x, hun_x, hxv]
      rw [hin, Finset.card_image_of_injective _ emb.injective]
    rw [hsplit_sum, hw_term, zero_add]
    rw [← Finset.add_sum_erase Finset.univ
        (fun x => (Ψ.inEdges (emb x)).card - 2) (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ
        (fun x => (Φ.inEdges x).card - 2) (Finset.mem_univ v)]
    have hsum_eq : ∑ x ∈ Finset.univ.erase v, ((Ψ.inEdges (emb x)).card - 2) =
        ∑ x ∈ Finset.univ.erase v, ((Φ.inEdges x).card - 2) :=
      Finset.sum_congr rfl fun x hx => hother_term x (Finset.mem_erase.mp hx).1
    rw [hsum_eq]; omega
  exact ⟨Ψ, emb, rfl, hΨplanar, fun x => hpoly Φ.size x x.isLt, hAll_Ψ, hdrop⟩

/-- Iterated fan-in reduction to `IsFanInTwo` for any `s`-`t`-reachable planar circuit. -/
theorem reduce_fanin_to_two :
    ∀ M : ℕ, ∀ (Φ : ArithCircuit F ι),
      (∑ x : Fin Φ.size, ((Φ.inEdges x).card - 2)) = M →
      Φ.IsPlanar → ∀ s t : Fin Φ.size,
      (∀ v : Fin Φ.size, 3 ≤ (Φ.inEdges v).card →
        Φ.gate v = .add ∧ (∀ u ∈ Φ.inEdges v, Φ.wireWeight u v = 1) ∧
        (∀ u ∈ Φ.inEdges v, circuitReach Φ s u) ∧ (∀ w ∈ Φ.outEdges v, circuitReach Φ w t)) →
      ∃ (Ψ : ArithCircuit F ι) (emb : Fin Φ.size ↪ Fin Ψ.size),
        Ψ.size = Φ.size + M ∧ Ψ.IsFanInTwo ∧ Ψ.IsPlanar ∧
        (∀ x : Fin Φ.size, Ψ.gatePoly (emb x) = Φ.gatePoly x) := by
  intro M
  induction M with
  | zero =>
    intro Φ hM hP _ _ _
    have hfi : Φ.IsFanInTwo := by
      rw [Φ.isFanInTwo_iff]; intro v
      have h0 : (Φ.inEdges v).card - 2 = 0 :=
        (Finset.sum_eq_zero_iff.mp hM) v (Finset.mem_univ v)
      omega
    exact ⟨Φ, Function.Embedding.refl _, by simp, hfi, hP, fun _ => rfl⟩
  | succ M ih =>
    intro Φ hM hP s t hAll
    have hex : ∃ v : Fin Φ.size, 3 ≤ (Φ.inEdges v).card := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ x : Fin Φ.size, ((Φ.inEdges x).card - 2) = 0 :=
        Finset.sum_eq_zero fun x _ => by have := hnone x; omega
      omega
    obtain ⟨v, hv3⟩ := hex
    obtain ⟨Ψ₁, e1, hsz1, hP1, hpoly1, hAll1, hdrop1⟩ := split_fanin_step Φ hP s t hAll v hv3
    obtain ⟨Ψ₂, e2, hsz2, hfi2, hP2, hpoly2⟩ := ih Ψ₁ (by omega) hP1 (e1 s) (e1 t) hAll1
    exact ⟨Ψ₂, e1.trans e2, by omega, hfi2, hP2, fun x => (hpoly2 (e1 x)).trans (hpoly1 x)⟩


end PlanarFanInReduce

end Papers.arxiv_2509_11322
