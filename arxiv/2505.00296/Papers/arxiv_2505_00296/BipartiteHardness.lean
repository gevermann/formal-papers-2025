module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2505_00296.RegularizeGraph

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of OHAAN on Complete Bipartite Graphs with `d ≤ 2` (Theorem 3, `thm:bip-d-2`)

This module formalizes **Theorem 3 (`thm:bip-d-2`, `aspects-graphs.tex:97`)**: **OHAAN** is
`NP`-hard even when the agent graph `G_A` is a complete bipartite graph and every agent prefers
at most two houses (`∀ a, (P_a).card ≤ 2`).
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-- Core combinatorial equivalence of **Theorem 3 (`thm:bip-d-2`, `aspects-graphs.tex:97`)**:
Given a `δ`-regular graph `H` on `Fin N` (`1 ≤ δ`) and `k ≤ N`, `k ≤ δ`, the reduced complete
bipartite `GHAInstance` with `n = δ * N + M` agents, `m = N + (δ * N + M - k)` houses, and
target `k * δ - k.choose 2` is a YES-instance of **OHAAN** iff `H` has a `k`-clique. -/
@[expose] def bipD2Instance {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (δ k : ℕ) : GHAInstance :=
  let E := canonicalEdgeList H
  let M := E.length
  let n := δ * N + M
  let m := N + (n - k)
  { numAgents := n
    numHouses := m
    adj := fun u v =>
      (decide (u.val < δ * N) && decide (δ * N ≤ v.val)) ||
      (decide (v.val < δ * N) && decide (δ * N ≤ u.val))
    adj_symm := fun u v => by simp [Bool.or_comm]
    adj_loopless := fun u => by
      by_cases h : u.val < δ * N
      · simp [h, not_le.mpr h]
      · simp [h]
    pref := fun a h =>
      if hN : h.val < N then
        if a.val < δ * N then decide (a.val / δ = h.val)
        else
          let e := E.getD (a.val - δ * N) (⟨0, by omega⟩, ⟨0, by omega⟩)
          decide (e.1.val = h.val ∨ e.2.val = h.val)
      else false }

theorem bipD2Instance_isCompleteBipartite {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (δ k : ℕ) : IsCompleteBipartite (bipD2Instance H δ k).graph := by
  let x := bipD2Instance H δ k
  let L : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val < δ * N
  let R : Finset (Fin x.numAgents) := Finset.univ.filter fun u => δ * N ≤ u.val
  refine ⟨L, R, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
  · ext u
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge u.val (δ * N)
  · intro u v
    change ((decide (u.val < δ * N) && decide (δ * N ≤ v.val)) ||
      (decide (v.val < δ * N) && decide (δ * N ≤ u.val))) = true ↔ _
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    tauto

theorem bipD2Instance_maxPref_le_two {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (δ k : ℕ) (_hδ : 1 ≤ δ) :
    ∀ a : Fin (bipD2Instance H δ k).numAgents, ((bipD2Instance H δ k).prefs a).card ≤ 2 := by
  intro a
  by_cases ha : a.val < δ * N
  · -- At most 1 house has `h.val = a.val / δ`
    have hsub : (bipD2Instance H δ k).prefs a ⊆
        Finset.univ.filter (fun h : Fin (bipD2Instance H δ k).numHouses => h.val = a.val / δ) := by
      intro h hh
      rw [GHAInstance.mem_prefs_iff] at hh
      change (if hN : h.val < N then
        if a.val < δ * N then decide (a.val / δ = h.val)
        else
          let e := (canonicalEdgeList H).getD (a.val - δ * N) (⟨0, by omega⟩, ⟨0, by omega⟩)
          decide (e.1.val = h.val ∨ e.2.val = h.val)
        else false) = true at hh
      by_cases h1 : h.val < N
      · simp only [h1, ↓reduceDIte, ha, ↓reduceIte, decide_eq_true_eq] at hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hh.symm
      · simp only [h1, ↓reduceDIte, Bool.false_eq_true] at hh
    have hcard : (Finset.univ.filter fun h : Fin (bipD2Instance H δ k).numHouses =>
        h.val = a.val / δ).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro h₁ h1 h₂ h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Fin.ext (h1.trans h2.symm)
    exact (Finset.card_le_card hsub).trans (hcard.trans (by omega))
  · by_cases hN : N = 0
    · have hsub : (bipD2Instance H δ k).prefs a = ∅ := by
        ext h
        rw [GHAInstance.mem_prefs_iff]
        change (if hN' : h.val < N then _ else false) = true ↔ _
        have hnot : ¬ h.val < N := by omega
        simp [hnot]
      simp [hsub]
    · have hNp : 0 < N := Nat.pos_of_ne_zero hN
      let E := canonicalEdgeList H
      let e := E.getD (a.val - δ * N) (⟨0, hNp⟩, ⟨0, hNp⟩)
      have hsub : (bipD2Instance H δ k).prefs a ⊆
          (Finset.univ.filter fun h : Fin (bipD2Instance H δ k).numHouses => h.val = e.1.val) ∪
          (Finset.univ.filter fun h : Fin (bipD2Instance H δ k).numHouses => h.val = e.2.val) := by
        intro h hh
        rw [GHAInstance.mem_prefs_iff] at hh
        change (if h1 : h.val < N then
          if a.val < δ * N then decide (a.val / δ = h.val)
          else
            let e' := E.getD (a.val - δ * N) (⟨0, by omega⟩, ⟨0, by omega⟩)
            decide (e'.1.val = h.val ∨ e'.2.val = h.val)
          else false) = true at hh
        by_cases h1 : h.val < N
        · simp only [h1, ↓reduceDIte, ha, ↓reduceIte, decide_eq_true_eq] at hh
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hh with hL | hR
          · left; exact hL.symm
          · right; exact hR.symm
        · simp only [h1, ↓reduceDIte, Bool.false_eq_true] at hh
      have hc1 : (Finset.univ.filter fun h : Fin (bipD2Instance H δ k).numHouses =>
          h.val = e.1.val).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.ext (hx.trans hy.symm)
      have hc2 : (Finset.univ.filter fun h : Fin (bipD2Instance H δ k).numHouses =>
          h.val = e.2.val).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.ext (hx.trans hy.symm)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))


private theorem bipD2Instance_adj_iff {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (δ k : ℕ) (u v : Fin (bipD2Instance H δ k).numAgents) :
    (bipD2Instance H δ k).graph.Adj u v ↔
      (u.val < δ * N ∧ δ * N ≤ v.val) ∨ (v.val < δ * N ∧ δ * N ≤ u.val) := by
  change ((decide (u.val < δ * N) && decide (δ * N ≤ v.val)) ||
    (decide (v.val < δ * N) && decide (δ * N ≤ u.val))) = true ↔ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem bipD2Instance_reverse {N δ k : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hδ : 1 ≤ δ) (hkN : k ≤ N) (hkδ : k ≤ δ) (hreg : ∀ v, H.degree v = δ)
    (hmem : (⟨bipD2Instance H δ k, k * δ - k.choose 2⟩ : OHAANDecisionInstance) ∈ OHAAN) :
    ∃ S : Finset (Fin N), H.IsNClique k S := by
  let x := bipD2Instance H δ k
  let E := canonicalEdgeList H
  let M := E.length
  have hE_nodup : E.Nodup := nodup_canonicalEdgeList H
  have hkn : k ≤ δ * N + M := by
    have : 1 * N ≤ δ * N := Nat.mul_le_mul_right N hδ
    omega
  have hchoose_le : k.choose 2 ≤ k * δ := by
    have : k.choose 2 ≤ k * k := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    exact this.trans (Nat.mul_le_mul_left k hkδ)
  let pAgent : Fin N ↪ Fin x.numAgents :=
    ⟨fun v => ⟨v.val * δ, by
      change v.val * δ < δ * N + M
      have : (v.val + 1) * δ ≤ N * δ := Nat.mul_le_mul_right δ v.isLt
      nlinarith⟩,
      fun v₁ v₂ heq => Fin.ext (by
        have hval : v₁.val * δ = v₂.val * δ := Fin.mk.inj heq
        exact Nat.eq_of_mul_eq_mul_right (by omega) hval)⟩
  have hpAgent_lt : ∀ v : Fin N, (pAgent v).val < δ * N := by
    intro v
    change v.val * δ < δ * N
    have : (v.val + 1) * δ ≤ N * δ := Nat.mul_le_mul_right δ v.isLt
    nlinarith
  let vHouse : Fin N ↪ Fin x.numHouses :=
    ⟨fun v => ⟨v.val, by change v.val < N + (δ * N + M - k); omega⟩,
      fun v₁ v₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hpref_V : ∀ (a : Fin x.numAgents) (ha : a.val < δ * N),
      x.prefs a = {vHouse ⟨a.val / δ, (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [Nat.mul_comm]; exact ha)⟩} := by
    intro a ha; ext h
    rw [GHAInstance.mem_prefs_iff, Finset.mem_singleton]
    have hdiv_lt : a.val / δ < N :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact ha)
    have hvh : (vHouse ⟨a.val / δ, hdiv_lt⟩).val = a.val / δ := rfl
    change (if h1 : h.val < N then
      if a.val < δ * N then decide (a.val / δ = h.val)
      else
        let e := E.getD (a.val - δ * N) (⟨0, by omega⟩, ⟨0, by omega⟩)
        decide (e.1.val = h.val ∨ e.2.val = h.val)
      else false) = true ↔ h = vHouse ⟨a.val / δ, hdiv_lt⟩
    by_cases h1 : h.val < N
    · simp only [h1, ↓reduceDIte, ha, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff, hvh]
      exact eq_comm
    · simp only [h1, ↓reduceDIte, Bool.false_eq_true, false_iff, Fin.ext_iff, hvh]
      omega
  have hpref_E : ∀ (r : Fin M),
      let a : Fin x.numAgents := ⟨δ * N + r.val, by change δ * N + r.val < δ * N + M; omega⟩
      x.prefs a = {vHouse (E[r.val]'r.isLt).1, vHouse (E[r.val]'r.isLt).2} := by
    intro r; ext h
    have hN0 : 0 < N := (E[r.val]'r.isLt).1.pos
    have hnotlt : ¬ (δ * N + r.val) < δ * N := by omega
    have hget : E.getD (δ * N + r.val - δ * N) (⟨0, hN0⟩, ⟨0, hN0⟩) = E[r.val]'r.isLt := by
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ r.isLt]
    have hv1 : (vHouse (E[r.val]'r.isLt).1).val = (E[r.val]'r.isLt).1.val := rfl
    have hv2 : (vHouse (E[r.val]'r.isLt).2).val = (E[r.val]'r.isLt).2.val := rfl
    rw [GHAInstance.mem_prefs_iff, Finset.mem_insert, Finset.mem_singleton]
    change (if h1 : h.val < N then
      if δ * N + r.val < δ * N then decide ((δ * N + r.val) / δ = h.val)
      else
        let e := E.getD (δ * N + r.val - δ * N) (⟨0, by omega⟩, ⟨0, by omega⟩)
        decide (e.1.val = h.val ∨ e.2.val = h.val)
      else false) = true ↔ _
    by_cases h1 : h.val < N
    · simp only [h1, ↓reduceDIte, hnotlt, ↓reduceIte, hget, decide_eq_true_eq, Fin.ext_iff,
        hv1, hv2]
      exact ⟨fun o => o.imp Eq.symm Eq.symm, fun o => o.imp Eq.symm Eq.symm⟩
    · simp only [h1, ↓reduceDIte, Bool.false_eq_true, false_iff, not_or, Fin.ext_iff, hv1, hv2]
      exact ⟨fun heq => h1 (heq ▸ (E[r.val]'r.isLt).1.isLt),
        fun heq => h1 (heq ▸ (E[r.val]'r.isLt).2.isLt)⟩
  have hdummy_not_pref : ∀ (h : Fin x.numHouses), N ≤ h.val → ∀ a, h ∉ x.prefs a := by
    intro h hh a hp
    rw [GHAInstance.mem_prefs_iff] at hp
    dsimp only [x, bipD2Instance] at hp
    simp only [not_lt.mpr hh, ↓reduceDIte] at hp
    exact Bool.false_ne_true hp
  rcases hmem with ⟨φ₀, hφ₀_inj, hφ₀_envy⟩
  let IsNice (φ : Fin x.numAgents → Fin x.numHouses) : Prop :=
    ∀ v : Fin N, ∀ a : Fin x.numAgents, φ a = vHouse v → a = pAgent v
  let goodCount (φ : Fin x.numAgents → Fin x.numHouses) : ℕ :=
    (Finset.univ.filter fun v : Fin N => φ (pAgent v) = vHouse v).card
  have hex_nice : ∃ φ : Fin x.numAgents → Fin x.numHouses,
      IsAllocation φ ∧ IsNice φ ∧ envy x.graph x.prefs φ ≤ envy x.graph x.prefs φ₀ := by
    suffices ∀ (step : ℕ) (φ : Fin x.numAgents → Fin x.numHouses),
        N - goodCount φ ≤ step → IsAllocation φ →
        ∃ φ' : Fin x.numAgents → Fin x.numHouses,
          IsAllocation φ' ∧ IsNice φ' ∧ envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ by
      exact this N φ₀ (Nat.sub_le _ _) hφ₀_inj
    intro step
    induction step with
    | zero =>
      intro φ hgc hφ
      have hfull : goodCount φ = N := by
        have hle : goodCount φ ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
        omega
      have hall : ∀ v : Fin N, φ (pAgent v) = vHouse v := by
        have huniv : Finset.univ.filter (fun v : Fin N => φ (pAgent v) = vHouse v) =
            Finset.univ := Finset.eq_univ_of_card _ (by simpa [goodCount] using hfull)
        intro v
        have hv : v ∈ Finset.univ.filter (fun v : Fin N => φ (pAgent v) = vHouse v) := by
          rw [huniv]; exact Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).2
      refine ⟨φ, hφ, fun v a ha => hφ (ha.trans (hall v).symm), le_rfl⟩
    | succ step ih =>
      intro φ hgc hφ
      by_cases hnice : IsNice φ
      · exact ⟨φ, hφ, hnice, le_rfl⟩
      · dsimp only [IsNice] at hnice
        push Not at hnice
        obtain ⟨v, a, ha_eq, ha_ne⟩ := hnice
        by_cases haV : a.val < δ * N
        · -- Cases I & II: swap `a` and `pAgent v` (both in `A_V`)
          let φ' : Fin x.numAgents → Fin x.numHouses := φ ∘ Equiv.swap a (pAgent v)
          have hφ'_inj : IsAllocation φ' := hφ.comp (Equiv.swap a (pAgent v)).injective
          have hgc_inc : goodCount φ < goodCount φ' := by
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              have hne_pv : pAgent w ≠ pAgent v := fun h => by
                have hwv := pAgent.injective h; subst hwv
                exact ha_ne (hφ (ha_eq.trans hw.symm))
              have hne_a : pAgent w ≠ a := fun h => by
                rw [h] at hw
                have hwv := vHouse.injective (ha_eq.symm.trans hw)
                exact ha_ne (hwv ▸ h.symm)
              simp [φ', Equiv.swap_apply_of_ne_of_ne hne_a hne_pv, hw]
            · intro hsub
              have hv_in : v ∈ Finset.univ.filter (fun w : Fin N => φ' (pAgent w) = vHouse w) := by
                simp [φ', ha_eq]
              have hv_old := Finset.mem_filter.mp (hsub hv_in)
              exact ha_ne (hφ (ha_eq.trans hv_old.2.symm))
          have henvy_le : envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ := by
            refine Finset.card_le_card fun z hz => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at hz ⊢
            obtain ⟨hz_not, z', hadj_zz', hz'_pref⟩ := hz
            have hpv_lt := hpAgent_lt v
            by_cases hzV : z.val < δ * N
            · have hz'E : δ * N ≤ z'.val := by rw [bipD2Instance_adj_iff] at hadj_zz'; omega
              have hz'_ne_a : z' ≠ a := fun h => by rw [h] at hz'E; omega
              have hz'_ne_p : z' ≠ pAgent v := fun h => by rw [h] at hz'E; omega
              have hz'_eq : φ' z' = φ z' := by
                simp only [φ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hz'_ne_a hz'_ne_p]
              rw [hz'_eq] at hz'_pref
              by_cases hzp : z = pAgent v
              · exfalso; subst hzp; apply hz_not
                rw [hpref_V (pAgent v) hpv_lt, Finset.mem_singleton]
                have hdiv : (⟨(pAgent v).val / δ, (Nat.div_lt_iff_lt_mul (by omega)).mpr
                    (by rw [Nat.mul_comm]; exact hpv_lt)⟩ : Fin N) = v := Fin.ext (by
                  change v.val * δ / δ = v.val; exact Nat.mul_div_cancel _ (by omega))
                rw [hdiv]
                simp only [φ', Function.comp_apply, Equiv.swap_apply_right, ha_eq]
              · by_cases hza : z = a
                · subst hza
                  refine ⟨?_, z', hadj_zz', hz'_pref⟩
                  rw [hpref_V z haV, Finset.mem_singleton] at hz'_pref ⊢
                  intro heq
                  exact hz'_ne_a.symm (hφ (heq.trans hz'_pref.symm))
                · refine ⟨?_, z', hadj_zz', hz'_pref⟩
                  simpa [φ', Equiv.swap_apply_of_ne_of_ne hza hzp] using hz_not
            · have hz_ne_a : z ≠ a := fun h => hzV (h ▸ haV)
              have hz_ne_p : z ≠ pAgent v := fun h => hzV (h ▸ hpv_lt)
              have hz_eq : φ' z = φ z := by
                simp only [φ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hz_ne_a hz_ne_p]
              rw [hz_eq] at hz_not
              let z'' := Equiv.swap a (pAgent v) z'
              have hz''V : z''.val < δ * N := by
                simp only [z'']
                by_cases h1 : z' = a
                · rw [h1, Equiv.swap_apply_left]; exact hpv_lt
                · by_cases h2 : z' = pAgent v
                  · rw [h2, Equiv.swap_apply_right]; exact haV
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                    rw [bipD2Instance_adj_iff] at hadj_zz'; omega
              have hadj_zz'' : x.graph.Adj z z'' := by
                rw [bipD2Instance_adj_iff]; right; exact ⟨hz''V, Nat.le_of_not_lt hzV⟩
              exact ⟨hz_not, z'', hadj_zz'', hz'_pref⟩
          obtain ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy⟩ := ih φ' (by omega) hφ'_inj
          exact ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy.trans henvy_le⟩
        · -- Case III: `a ∈ A_E`, apply `exists_chain_swap`
          have ha_not_p : ∀ w : Fin N, pAgent w ≠ a := fun w heq => haV (heq ▸ hpAgent_lt w)
          obtain ⟨φ', d, S_ch, hφ'_inj, hd_dummy, hv_in, hφ'_a, hφ'_S, hφ'_other, hV_img,
            hE_img⟩ := exists_chain_swap hφ pAgent vHouse ha_not_p ha_eq
          have hd_ge : N ≤ d.val := by
            by_contra hlt
            exact hd_dummy ⟨d.val, Nat.lt_of_not_le hlt⟩ (Fin.ext rfl)
          have hgc_inc : goodCount φ < goodCount φ' := by
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              by_cases hwS : w ∈ S_ch
              · exact (hφ'_S w hwS).1
              · rw [hφ'_other (pAgent w) (ha_not_p w) fun u hu heq =>
                  hwS (pAgent.injective heq ▸ hu)]
                exact hw
            · intro hsub
              have hv_in' : v ∈ Finset.univ.filter (fun w : Fin N => φ' (pAgent w) = vHouse w) := by
                simp [(hφ'_S v hv_in).1]
              exact (hφ'_S v hv_in).2 (Finset.mem_filter.mp (hsub hv_in')).2
          let oldOnly : Finset (Fin x.numAgents) :=
            Finset.univ.filter fun z => z.val < δ * N ∧ z.val / δ = v.val
          let newPoss : Finset (Fin x.numAgents) :=
            Finset.univ.filter fun z => δ * N ≤ z.val ∧ vHouse v ∈ x.prefs z
          have hold_card : oldOnly.card = δ := by
            trans (Finset.univ : Finset (Fin δ)).card
            · refine Finset.card_bij (fun (z : Fin x.numAgents) hz =>
                (⟨z.val % δ, Nat.mod_lt _ (by omega)⟩ : Fin δ)) (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro z₁ hz₁ z₂ hz₂ heq
                simp only [oldOnly, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
                have hmod : z₁.val % δ = z₂.val % δ := Fin.mk.inj heq
                have hd1 := Nat.div_add_mod z₁.val δ
                have hd2 := Nat.div_add_mod z₂.val δ
                exact Fin.ext (by nlinarith [hz₁.2, hz₂.2])
              · intro j _
                refine ⟨⟨v.val * δ + j.val, by
                  change v.val * δ + j.val < δ * N + M
                  have : (v.val + 1) * δ ≤ N * δ := Nat.mul_le_mul_right δ v.isLt
                  nlinarith [j.isLt]⟩, ?_, Fin.ext ?_⟩
                · simp only [oldOnly, Finset.mem_filter, Finset.mem_univ, true_and]
                  have h1 : (v.val + 1) * δ ≤ N * δ := Nat.mul_le_mul_right δ v.isLt
                  refine ⟨by nlinarith [j.isLt], ?_⟩
                  rw [Nat.mul_comm v.val δ, Nat.mul_add_div (by omega),
                    Nat.div_eq_of_lt j.isLt, Nat.add_zero]
                · change (v.val * δ + j.val) % δ = j.val
                  rw [Nat.mul_comm v.val δ, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            · simp
          have hnew_card : newPoss.card ≤ δ := by
            have hdeg := hreg v
            have hinj_map : newPoss.card ≤ (H.neighborFinset v).card := by
              refine Finset.card_le_card_of_injOn
                (fun z =>
                  let e := E.getD (z.val - δ * N) (v, v)
                  if e.1 = v then e.2 else e.1) ?_ ?_
              · intro z hz
                simp only [Finset.mem_coe, newPoss, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hz
                have hr : z.val - δ * N < M := by have hzLt : z.val < δ * N + M := z.isLt; omega
                have hget : E.getD (z.val - δ * N) (v, v) = E[z.val - δ * N]'hr :=
                  List.getD_eq_getElem _ _ hr
                have he_mem : E[z.val - δ * N]'hr ∈ E := List.getElem_mem hr
                have hadj := ((mem_canonicalEdgeList H _).mp he_mem).2
                have hp := hpref_E ⟨z.val - δ * N, hr⟩
                have hz_eq : (⟨δ * N + (z.val - δ * N), by
                    change δ * N + (z.val - δ * N) < δ * N + M; omega⟩ : Fin x.numAgents) = z :=
                  Fin.ext (by change δ * N + (z.val - δ * N) = z.val; omega)
                rw [hz_eq] at hp
                have hvmem := hz.2
                rw [hp, Finset.mem_insert, Finset.mem_singleton] at hvmem
                simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hget]
                rcases hvmem with h1 | h2
                · have he1 : (E[z.val - δ * N]'hr).1 = v := vHouse.injective h1.symm
                  simp only [he1, ↓reduceIte]; exact he1 ▸ hadj
                · have he2 : (E[z.val - δ * N]'hr).2 = v := vHouse.injective h2.symm
                  by_cases he1 : (E[z.val - δ * N]'hr).1 = v
                  · simp only [he1, ↓reduceIte]; exact he1 ▸ hadj
                  · simp only [he1, ↓reduceIte]; exact (H.adj_comm _ _).mp (he2 ▸ hadj)
              · intro z₁ hz₁ z₂ hz₂ heq
                simp only [Finset.mem_coe, newPoss, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hz₁ hz₂
                have hr1 : z₁.val - δ * N < M := by
                  have := z₁.isLt; change _ < δ * N + M at this; omega
                have hr2 : z₂.val - δ * N < M := by
                  have := z₂.isLt; change _ < δ * N + M at this; omega
                have hget1 : E.getD (z₁.val - δ * N) (v, v) = E[z₁.val - δ * N]'hr1 :=
                  List.getD_eq_getElem _ _ hr1
                have hget2 : E.getD (z₂.val - δ * N) (v, v) = E[z₂.val - δ * N]'hr2 :=
                  List.getD_eq_getElem _ _ hr2
                simp only [hget1, hget2] at heq
                have hord1 := ((mem_canonicalEdgeList H _).mp (List.getElem_mem hr1)).1
                have hord2 := ((mem_canonicalEdgeList H _).mp (List.getElem_mem hr2)).1
                have hp1 := hpref_E ⟨z₁.val - δ * N, hr1⟩
                have hp2 := hpref_E ⟨z₂.val - δ * N, hr2⟩
                have hz1_eq : (⟨δ * N + (z₁.val - δ * N), by
                    change δ * N + (z₁.val - δ * N) < δ * N + M; omega⟩ : Fin x.numAgents) = z₁ :=
                  Fin.ext (by change δ * N + (z₁.val - δ * N) = z₁.val; omega)
                have hz2_eq : (⟨δ * N + (z₂.val - δ * N), by
                    change δ * N + (z₂.val - δ * N) < δ * N + M; omega⟩ : Fin x.numAgents) = z₂ :=
                  Fin.ext (by change δ * N + (z₂.val - δ * N) = z₂.val; omega)
                rw [hz1_eq] at hp1; rw [hz2_eq] at hp2
                have hm1 := hz₁.2; rw [hp1, Finset.mem_insert, Finset.mem_singleton] at hm1
                have hm2 := hz₂.2; rw [hp2, Finset.mem_insert, Finset.mem_singleton] at hm2
                have hpair_eq : E[z₁.val - δ * N]'hr1 = E[z₂.val - δ * N]'hr2 := by
                  split_ifs at heq with h1 h2 h2
                  · exact Prod.ext (h1.trans h2.symm) heq
                  · exfalso
                    have h2' : (E[z₂.val - δ * N]'hr2).2 = v := by
                      rcases hm2 with hl | hr_
                      · exact absurd (vHouse.injective hl.symm) h2
                      · exact vHouse.injective hr_.symm
                    rw [h1] at hord1; rw [h2', ← heq] at hord2; omega
                  · exfalso
                    have h1' : (E[z₁.val - δ * N]'hr1).2 = v := by
                      rcases hm1 with hl | hr_
                      · exact absurd (vHouse.injective hl.symm) h1
                      · exact vHouse.injective hr_.symm
                    rw [h2] at hord2; rw [h1', heq] at hord1; omega
                  · have h1' : (E[z₁.val - δ * N]'hr1).2 = v := by
                      rcases hm1 with hl | hr_
                      · exact absurd (vHouse.injective hl.symm) h1
                      · exact vHouse.injective hr_.symm
                    have h2' : (E[z₂.val - δ * N]'hr2).2 = v := by
                      rcases hm2 with hl | hr_
                      · exact absurd (vHouse.injective hl.symm) h2
                      · exact vHouse.injective hr_.symm
                    exact Prod.ext heq (h1'.trans h2'.symm)
                have hidx : (⟨z₁.val - δ * N, hr1⟩ : Fin M) = ⟨z₂.val - δ * N, hr2⟩ :=
                  (List.nodup_iff_injective_getElem.mp hE_nodup) hpair_eq
                have hsub : z₁.val - δ * N = z₂.val - δ * N := Fin.mk.inj hidx
                exact Fin.ext (by omega)
            exact hinj_map.trans_eq hdeg
          let E_old := Finset.univ.filter fun z => IsEnvious x.graph x.prefs φ z
          let E_new := Finset.univ.filter fun z => IsEnvious x.graph x.prefs φ' z
          have hold_sub : oldOnly ⊆ E_old \ E_new := by
            intro z hz
            simp only [oldOnly, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · simp only [E_old, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
              have hPz := hpref_V z hz.1
              have hdiv : (⟨z.val / δ, (Nat.div_lt_iff_lt_mul (by omega)).mpr
                  (by rw [Nat.mul_comm]; exact hz.1)⟩ : Fin N) = v := Fin.ext hz.2
              rw [hdiv] at hPz
              refine ⟨?_, a, ?_, ?_⟩
              · rw [hPz, Finset.mem_singleton]
                intro heq
                have := hφ (heq.trans ha_eq.symm)
                rw [this] at hz; exact haV hz.1
              · rw [bipD2Instance_adj_iff]; left; exact ⟨hz.1, Nat.le_of_not_lt haV⟩
              · rw [hPz, Finset.mem_singleton]; exact ha_eq
            · simp only [E_new, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
              rintro ⟨_, z', hadj_zz', hz'_pref⟩
              have hPz := hpref_V z hz.1
              have hdiv : (⟨z.val / δ, (Nat.div_lt_iff_lt_mul (by omega)).mpr
                  (by rw [Nat.mul_comm]; exact hz.1)⟩ : Fin N) = v := Fin.ext hz.2
              rw [hdiv] at hPz
              rw [hPz, Finset.mem_singleton] at hz'_pref
              have hz'eq : z' = pAgent v := hφ'_inj (hz'_pref.trans (hφ'_S v hv_in).1.symm)
              rw [hz'eq, bipD2Instance_adj_iff] at hadj_zz'
              have hpv_lt := hpAgent_lt v
              omega
          have hnew_sub : E_new \ E_old ⊆ newPoss := by
            intro z hz
            rw [Finset.mem_sdiff] at hz
            simp only [E_new, E_old, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            obtain ⟨hz_new, hz_not_old⟩ := hz
            rw [isEnvious_iff] at hz_new hz_not_old
            obtain ⟨hz_not_pref, z', hadj_zz', hz'_pref⟩ := hz_new
            by_cases hzV : z.val < δ * N
            · exfalso
              have hz'E : δ * N ≤ z'.val := by rw [bipD2Instance_adj_iff] at hadj_zz'; omega
              have hz'_not_p : ∀ w, pAgent w ≠ z' := fun w heq => by
                have := hpAgent_lt w; rw [heq] at this; omega
              have hz_not_S : ∀ w ∈ S_ch, z ≠ pAgent w := by
                intro w hw heq; subst heq; apply hz_not_pref
                rw [hpref_V (pAgent w) hzV, Finset.mem_singleton]
                have hdiv : (⟨(pAgent w).val / δ, (Nat.div_lt_iff_lt_mul (by omega)).mpr
                    (by rw [Nat.mul_comm]; exact hzV)⟩ : Fin N) = w := Fin.ext (by
                  change w.val * δ / δ = w.val; exact Nat.mul_div_cancel _ (by omega))
                rw [hdiv]; exact (hφ'_S w hw).1
              have hz_ne_a : z ≠ a := fun h => haV (h ▸ hzV)
              have hφz_eq : φ' z = φ z := hφ'_other z hz_ne_a hz_not_S
              rw [hφz_eq] at hz_not_pref
              have hz'_ne_a : z' ≠ a := fun heq => by
                rw [heq, hφ'_a] at hz'_pref
                exact hdummy_not_pref d hd_ge z hz'_pref
              have hφz'_eq : φ' z' = φ z' :=
                hφ'_other z' hz'_ne_a (fun w _ heq => hz'_not_p w heq.symm)
              rw [hφz'_eq] at hz'_pref
              exact hz_not_old ⟨hz_not_pref, z', hadj_zz', hz'_pref⟩
            · have hzE : δ * N ≤ z.val := Nat.le_of_not_lt hzV
              simp only [newPoss, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hzE, ?_⟩
              by_contra hv_not_pref
              apply hz_not_old
              have hφz_not : φ z ∉ x.prefs z := by
                by_cases hza : z = a
                · subst hza; rwa [ha_eq]
                · have : φ' z = φ z := hφ'_other z hza fun w _ heq => by
                    have := hpAgent_lt w; rw [← heq] at this; omega
                  rwa [← this]
              have hz'V : z'.val < δ * N := by rw [bipD2Instance_adj_iff] at hadj_zz'; omega
              by_cases hz'p : ∃ w, pAgent w = z'
              · obtain ⟨w, rfl⟩ := hz'p
                rcases hV_img w with hv_eq | ⟨w', hw'_eq⟩
                · exact absurd (hv_eq ▸ hz'_pref) hv_not_pref
                · refine ⟨hφz_not, pAgent w', ?_, hw'_eq ▸ hz'_pref⟩
                  rw [bipD2Instance_adj_iff]; right; exact ⟨hpAgent_lt w', hzE⟩
              · push Not at hz'p
                have hz'_ne_a : z' ≠ a := fun h => haV (h ▸ hz'V)
                have hφz'_eq : φ' z' = φ z' :=
                  hφ'_other z' hz'_ne_a (fun w _ heq => hz'p w heq.symm)
                exact ⟨hφz_not, z', hadj_zz', hφz'_eq ▸ hz'_pref⟩
          have henvy_le : envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ := by
            change E_new.card ≤ E_old.card
            have h1 : E_new.card + (E_old \ E_new).card = E_old.card + (E_new \ E_old).card := by
              have ha := Finset.card_sdiff_add_card_inter E_old E_new
              have hb := Finset.card_sdiff_add_card_inter E_new E_old
              rw [Finset.inter_comm] at hb
              omega
            have h2 : δ ≤ (E_old \ E_new).card := hold_card ▸ Finset.card_le_card hold_sub
            have h3 : (E_new \ E_old).card ≤ δ := (Finset.card_le_card hnew_sub).trans hnew_card
            omega
          obtain ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy⟩ := ih φ' (by omega) hφ'_inj
          exact ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy.trans henvy_le⟩
  obtain ⟨φ, hφ_inj, hφ_nice, hφ_envy_le⟩ := hex_nice
  have hφ_envy : envy x.graph x.prefs φ ≤ k * δ - k.choose 2 := hφ_envy_le.trans hφ₀_envy
  let S : Finset (Fin N) := Finset.univ.filter fun v => φ (pAgent v) = vHouse v
  have hS_ge_k : k ≤ S.card := by
    let nonS : Finset (Fin x.numAgents) := Finset.univ \ (S.image pAgent)
    have hnonS_card : nonS.card = x.numAgents - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ pAgent.injective]
    have himg_dummy : nonS.image φ ⊆
        Finset.univ.filter (fun h : Fin x.numHouses => N ≤ h.val) := by
      intro h hh
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      let v : Fin N := ⟨(φ a).val, Nat.lt_of_not_le hlt⟩
      have hv_eq : φ a = vHouse v := Fin.ext rfl
      have ha_eq : a = pAgent v := hφ_nice v a hv_eq
      have hv_in_S : v ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← ha_eq]
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨v, hv_in_S, ha_eq.symm⟩)
    have hdummy_card : (Finset.univ.filter fun h : Fin x.numHouses => N ≤ h.val).card =
        δ * N + M - k := by
      have hpart : (Finset.univ.filter fun h : Fin x.numHouses => h.val < N).card +
          (Finset.univ.filter fun h : Fin x.numHouses => N ≤ h.val).card = x.numHouses := by
        rw [← Finset.card_union_of_disjoint]
        · have huniv : (Finset.univ.filter fun h : Fin x.numHouses => h.val < N) ∪
              (Finset.univ.filter fun h : Fin x.numHouses => N ≤ h.val) = Finset.univ := by
            ext h; simp [lt_or_ge]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_filter]; intro h _ h1 h2; omega
      have hlt_card : (Finset.univ.filter fun h : Fin x.numHouses => h.val < N).card = N := by
        trans (Finset.univ : Finset (Fin N)).card
        · refine Finset.card_bij (fun (h : Fin x.numHouses) hh =>
            (⟨h.val, (Finset.mem_filter.mp hh).2⟩ : Fin N)) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
            (fun v _ => ⟨vHouse v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩)
        · simp
      rw [hlt_card] at hpart
      change N + _ = N + (δ * N + M - k) at hpart
      omega
    have hle := Finset.card_le_card himg_dummy
    rw [Finset.card_image_of_injective _ hφ_inj, hnonS_card, hdummy_card] at hle
    change δ * N + M - S.card ≤ δ * N + M - k at hle
    omega
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq hS_ge_k
  have hinc_le_envy :
      ((E.toFinset).filter fun e => e.1 ∈ T ∨ e.2 ∈ T).card ≤ envy x.graph x.prefs φ := by
    by_cases hM0 : M = 0
    · have hEnil : E = [] := List.eq_nil_of_length_eq_zero hM0
      simp [hEnil]
    · refine Finset.card_le_card_of_injOn
        (fun e =>
          if hmem : e ∈ E then
            ⟨δ * N + E.idxOf e, by
              change δ * N + E.idxOf e < δ * N + M
              exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr hmem) _⟩
          else ⟨0, by change 0 < δ * N + M; omega⟩) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at he ⊢
        obtain ⟨he_mem, hinc⟩ := he
        simp only [he_mem, ↓reduceDIte]
        have hr : E.idxOf e < M := List.idxOf_lt_length_iff.mpr he_mem
        have hget : E[E.idxOf e]'hr = e := List.getElem_idxOf hr
        have hp := hpref_E ⟨E.idxOf e, hr⟩
        rw [hget] at hp
        let ae : Fin x.numAgents :=
          ⟨δ * N + E.idxOf e, by change δ * N + E.idxOf e < δ * N + M; omega⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        change IsEnvious x.graph x.prefs φ ae
        rw [isEnvious_iff]
        have hae_not_pref : φ ae ∉ x.prefs ae := by
          rw [hp, Finset.mem_insert, Finset.mem_singleton]
          rintro (h1 | h2)
          · have := hφ_nice e.1 ae h1
            have hlt := hpAgent_lt e.1
            rw [← this] at hlt; simp [ae] at hlt
          · have := hφ_nice e.2 ae h2
            have hlt := hpAgent_lt e.2
            rw [← this] at hlt; simp [ae] at hlt
        refine ⟨hae_not_pref, ?_⟩
        rcases hinc with h1 | h2
        · have hvS : e.1 ∈ S := hTS h1
          have hφp : φ (pAgent e.1) = vHouse e.1 := (Finset.mem_filter.mp hvS).2
          refine ⟨pAgent e.1, ?_, ?_⟩
          · rw [bipD2Instance_adj_iff]; right
            exact ⟨hpAgent_lt e.1, by change δ * N ≤ δ * N + _; omega⟩
          · rw [hp, hφp]; exact Finset.mem_insert_self ..
        · have hvS : e.2 ∈ S := hTS h2
          have hφp : φ (pAgent e.2) = vHouse e.2 := (Finset.mem_filter.mp hvS).2
          refine ⟨pAgent e.2, ?_, ?_⟩
          · rw [bipD2Instance_adj_iff]; right
            exact ⟨hpAgent_lt e.2, by change δ * N ≤ δ * N + _; omega⟩
          · rw [hp, hφp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at he₁ he₂
        simp only [he₁.1, he₂.1, ↓reduceDIte] at heq
        have hval : δ * N + E.idxOf e₁ = δ * N + E.idxOf e₂ := Fin.mk.inj heq
        have hidx : E.idxOf e₁ = E.idxOf e₂ := by omega
        have hr1 : E.idxOf e₁ < M := List.idxOf_lt_length_iff.mpr he₁.1
        have hr2 : E.idxOf e₂ < M := List.idxOf_lt_length_iff.mpr he₂.1
        rw [← List.getElem_idxOf hr1, ← List.getElem_idxOf hr2]
        simp_rw [hidx]
  have hcnt := card_incident_edges_regular H hreg T
  rw [hT_card] at hcnt
  obtain ⟨hint_le, hint_iff⟩ := card_internal_edges_le_choose H T
  rw [hT_card] at hint_le hint_iff
  have hint_eq : ((canonicalEdgeList H).toFinset.filter fun e => e.1 ∈ T ∧ e.2 ∈ T).card =
      k.choose 2 := by
    change ((canonicalEdgeList H).toFinset.filter fun e => e.1 ∈ T ∨ e.2 ∈ T).card ≤
      envy x.graph x.prefs φ at hinc_le_envy
    omega
  exact ⟨T, hint_iff.mp hint_eq, hT_card⟩

private theorem bipD2Instance_forward {N δ k : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hδ : 1 ≤ δ) (hkN : k ≤ N) (hreg : ∀ v, H.degree v = δ)
    (hex : ∃ S : Finset (Fin N), H.IsNClique k S) :
    (⟨bipD2Instance H δ k, k * δ - k.choose 2⟩ : OHAANDecisionInstance) ∈ OHAAN := by
  let x := bipD2Instance H δ k
  let E := canonicalEdgeList H
  let M := E.length
  have hE_nodup : E.Nodup := nodup_canonicalEdgeList H
  have hkn : k ≤ δ * N + M := by
    have : 1 * N ≤ δ * N := Nat.mul_le_mul_right N hδ
    omega
  let pAgent : Fin N ↪ Fin x.numAgents :=
    ⟨fun v => ⟨v.val * δ, by
      change v.val * δ < δ * N + M
      have : (v.val + 1) * δ ≤ N * δ := Nat.mul_le_mul_right δ v.isLt
      nlinarith⟩,
      fun v₁ v₂ heq => Fin.ext (by
        have hval : v₁.val * δ = v₂.val * δ := Fin.mk.inj heq
        exact Nat.eq_of_mul_eq_mul_right (by omega) hval)⟩
  have hpAgent_lt : ∀ v : Fin N, (pAgent v).val < δ * N := by
    intro v
    change v.val * δ < δ * N
    have : (v.val + 1) * δ ≤ N * δ := Nat.mul_le_mul_right δ v.isLt
    nlinarith
  let vHouse : Fin N ↪ Fin x.numHouses :=
    ⟨fun v => ⟨v.val, by change v.val < N + (δ * N + M - k); omega⟩,
      fun v₁ v₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hpref_E : ∀ (r : Fin M),
      let a : Fin x.numAgents := ⟨δ * N + r.val, by change δ * N + r.val < δ * N + M; omega⟩
      x.prefs a = {vHouse (E[r.val]'r.isLt).1, vHouse (E[r.val]'r.isLt).2} := by
    intro r; ext h
    have hN0 : 0 < N := (E[r.val]'r.isLt).1.pos
    have hnotlt : ¬ (δ * N + r.val) < δ * N := by omega
    have hget : E.getD (δ * N + r.val - δ * N) (⟨0, hN0⟩, ⟨0, hN0⟩) = E[r.val]'r.isLt := by
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ r.isLt]
    have hv1 : (vHouse (E[r.val]'r.isLt).1).val = (E[r.val]'r.isLt).1.val := rfl
    have hv2 : (vHouse (E[r.val]'r.isLt).2).val = (E[r.val]'r.isLt).2.val := rfl
    rw [GHAInstance.mem_prefs_iff, Finset.mem_insert, Finset.mem_singleton]
    change (if h1 : h.val < N then
      if δ * N + r.val < δ * N then decide ((δ * N + r.val) / δ = h.val)
      else
        let e := E.getD (δ * N + r.val - δ * N) (⟨0, by omega⟩, ⟨0, by omega⟩)
        decide (e.1.val = h.val ∨ e.2.val = h.val)
      else false) = true ↔ _
    by_cases h1 : h.val < N
    · simp only [h1, ↓reduceDIte, hnotlt, ↓reduceIte, hget, decide_eq_true_eq, Fin.ext_iff,
        hv1, hv2]
      exact ⟨fun o => o.imp Eq.symm Eq.symm, fun o => o.imp Eq.symm Eq.symm⟩
    · simp only [h1, ↓reduceDIte, Bool.false_eq_true, false_iff, not_or, Fin.ext_iff, hv1, hv2]
      exact ⟨fun heq => h1 (heq ▸ (E[r.val]'r.isLt).1.isLt),
        fun heq => h1 (heq ▸ (E[r.val]'r.isLt).2.isLt)⟩
  have hdummy_not_pref : ∀ (h : Fin x.numHouses), N ≤ h.val → ∀ a, h ∉ x.prefs a := by
    intro h hh a hp
    rw [GHAInstance.mem_prefs_iff] at hp
    dsimp only [x, bipD2Instance] at hp
    simp only [not_lt.mpr hh, ↓reduceDIte] at hp
    exact Bool.false_ne_true hp
  rcases hex with ⟨S, hcl, hS_card⟩
  let assignedA : Finset (Fin x.numAgents) := S.image pAgent
  have hA_card : assignedA.card = k := by
    rw [Finset.card_image_of_injective _ pAgent.injective, hS_card]
  have hrem_card : Fintype.card {a : Fin x.numAgents // a ∉ assignedA} =
      Fintype.card (Fin (δ * N + M - k)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hA_card]
    rfl
  let eRem : {a : Fin x.numAgents // a ∉ assignedA} ≃ Fin (δ * N + M - k) :=
    Fintype.equivOfCardEq hrem_card
  let dummyH : Fin (δ * N + M - k) ↪ Fin x.numHouses :=
    ⟨fun q => ⟨N + q.val, by change N + q.val < N + (δ * N + M - k); omega⟩,
      fun q₁ q₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let φ : Fin x.numAgents → Fin x.numHouses := fun a =>
    if ha : a ∈ assignedA then
      vHouse ⟨a.val / δ, by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
        change v.val * δ / δ < N
        rw [Nat.mul_div_cancel _ (by omega : 0 < δ)]
        exact v.isLt⟩
    else dummyH (eRem ⟨a, ha⟩)
  have hφ_inj : IsAllocation φ := by
    intro a₁ a₂ heq
    simp only [φ] at heq
    split_ifs at heq with h1 h2 h2
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hval := congrArg Fin.val (vHouse.injective heq)
      change v₁.val * δ / δ = v₂.val * δ / δ at hval
      rw [Nat.mul_div_cancel _ (by omega : 0 < δ),
        Nat.mul_div_cancel _ (by omega : 0 < δ)] at hval
      exact congrArg pAgent (Fin.ext hval)
    · exfalso
      have hval := congrArg Fin.val heq
      simp only [vHouse, dummyH] at hval
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
      change v₁.val * δ / δ = N + _ at hval
      rw [Nat.mul_div_cancel _ (by omega : 0 < δ)] at hval
      omega
    · exfalso
      have hval := congrArg Fin.val heq
      simp only [vHouse, dummyH] at hval
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2
      change N + _ = v₂.val * δ / δ at hval
      rw [Nat.mul_div_cancel _ (by omega : 0 < δ)] at hval
      omega
    · exact congrArg Subtype.val (eRem.injective (dummyH.injective heq))
  refine ⟨φ, hφ_inj, ?_⟩
  have henvy_le : envy x.graph x.prefs φ ≤ (E.toFinset.filter fun e => e.1 ∈ S ∨ e.2 ∈ S).card := by
    by_cases hN0 : N = 0
    · subst hN0
      have hEnil : E = [] := by
        cases hE : E with
        | nil => rfl
        | cons e _ => exact absurd e.1.isLt (Nat.not_lt_zero _)
      have hnum0 : x.numAgents = 0 := by change δ * 0 + E.length = 0; simp [hEnil]
      have heq0 : envy x.graph x.prefs φ = 0 := by
        rw [envy_eq_card]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _; exact absurd a.isLt (by omega)
      omega
    · have hNp : 0 < N := Nat.pos_of_ne_zero hN0
      refine Finset.card_le_card_of_injOn
        (fun a => E.getD (a.val - δ * N) (⟨0, hNp⟩, ⟨0, hNp⟩)) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isEnvious_iff] at ha
        obtain ⟨_, a', hadj, ha'_pref⟩ := ha
        have ha'_in : a' ∈ assignedA := by
          by_contra hnot
          have hφa' : φ a' = dummyH (eRem ⟨a', hnot⟩) := by simp only [φ, hnot, ↓reduceDIte]
          rw [hφa'] at ha'_pref
          exact hdummy_not_pref _ (by change N ≤ N + _; omega) a ha'_pref
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp ha'_in
        have hφv : φ (pAgent v) = vHouse v := by
          simp only [φ, ha'_in, ↓reduceDIte]
          congr 1; apply Fin.ext
          change v.val * δ / δ = v.val
          rw [Nat.mul_div_cancel _ (by omega : 0 < δ)]
        rw [hφv] at ha'_pref
        have haE : δ * N ≤ a.val := by
          have hpv_lt := hpAgent_lt v
          rw [bipD2Instance_adj_iff] at hadj; omega
        have hr : a.val - δ * N < M := by have hlt : a.val < δ * N + M := a.isLt; omega
        have hget : E.getD (a.val - δ * N) (⟨0, hNp⟩, ⟨0, hNp⟩) = E[a.val - δ * N]'hr :=
          List.getD_eq_getElem _ _ hr
        have hp := hpref_E ⟨a.val - δ * N, hr⟩
        have ha_eq : (⟨δ * N + (a.val - δ * N), by
            change δ * N + (a.val - δ * N) < δ * N + M; omega⟩ : Fin x.numAgents) = a :=
          Fin.ext (by change δ * N + (a.val - δ * N) = a.val; omega)
        rw [ha_eq] at hp
        rw [hp, Finset.mem_insert, Finset.mem_singleton] at ha'_pref
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, hget]
        refine ⟨List.getElem_mem hr, ?_⟩
        rcases ha'_pref with h1 | h2
        · left; rw [← vHouse.injective h1]; exact hvS
        · right; rw [← vHouse.injective h2]; exact hvS
      · intro a₁ ha₁ a₂ ha₂ heq
        have get_aE : ∀ a ∈ Finset.univ.filter (fun z => IsEnvious x.graph x.prefs φ z),
            δ * N ≤ a.val := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at ha
          obtain ⟨_, a', hadj, ha'_pref⟩ := ha
          have ha'_in : a' ∈ assignedA := by
            by_contra hnot
            have hφa' : φ a' = dummyH (eRem ⟨a', hnot⟩) := by simp only [φ, hnot, ↓reduceDIte]
            rw [hφa'] at ha'_pref
            exact hdummy_not_pref _ (by change N ≤ N + _; omega) a ha'_pref
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha'_in
          have hpv_lt := hpAgent_lt v
          rw [bipD2Instance_adj_iff] at hadj; omega
        have ha1E := get_aE a₁ ha₁
        have ha2E := get_aE a₂ ha₂
        have hr1 : a₁.val - δ * N < M := by have hlt : a₁.val < δ * N + M := a₁.isLt; omega
        have hr2 : a₂.val - δ * N < M := by have hlt : a₂.val < δ * N + M := a₂.isLt; omega
        dsimp only at heq
        rw [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr2] at heq
        have hidx : (⟨a₁.val - δ * N, hr1⟩ : Fin M) = ⟨a₂.val - δ * N, hr2⟩ :=
          (List.nodup_iff_injective_getElem.mp hE_nodup) heq
        have hsub : a₁.val - δ * N = a₂.val - δ * N := Fin.mk.inj hidx
        exact Fin.ext (by omega)
  have hcnt := card_incident_edges_regular H hreg S
  rw [hS_card] at hcnt
  have hint_eq := (card_internal_edges_le_choose H S).2.mpr hcl
  rw [hS_card] at hint_eq
  change envy x.graph x.prefs φ ≤
    ((canonicalEdgeList H).toFinset.filter fun e => e.1 ∈ S ∨ e.2 ∈ S).card at henvy_le
  change envy x.graph x.prefs φ ≤ k * δ - k.choose 2
  omega

/-- **Correctness of the reduction in Theorem 3 (`thm:bip-d-2`, `aspects-graphs.tex:97`)**:
For any `δ`-regular graph `H` on `Fin N` with `1 ≤ δ` and `k ≤ N`, `k ≤ δ`,
`⟨bipD2Instance H δ k, k * δ - k.choose 2⟩ ∈ OHAAN ↔ ∃ S, H.IsNClique k S`. -/
theorem bipD2Instance_mem_OHAAN_iff {N δ k : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (hδ : 1 ≤ δ) (hkN : k ≤ N) (hkδ : k ≤ δ) (hreg : ∀ v, H.degree v = δ) :
    (⟨bipD2Instance H δ k, k * δ - k.choose 2⟩ : OHAANDecisionInstance) ∈ OHAAN ↔
      ∃ S : Finset (Fin N), H.IsNClique k S :=
  ⟨bipD2Instance_reverse H hδ hkN hkδ hreg, bipD2Instance_forward H hδ hkN hreg⟩

/-! ## Polynomial-Time Reduction from `Cslib.Complexity.Clique` (`thm:bip-d-2`) -/

/-- Fixed trivial YES instance of `OHAAN` (1 agent, 1 house, target 0, complete bipartite,
`d ≤ 2`). -/
@[expose] def trivialYesBipD2 : OHAANDecisionInstance where
  inst :=
    { numAgents := 1
      numHouses := 1
      adj := fun _ _ => false
      adj_symm := fun _ _ => rfl
      adj_loopless := fun _ => rfl
      pref := fun _ _ => false }
  target := 0

/-- Fixed trivial NO instance of `OHAAN` (`K_{1, 1}`, 2 agents both preferring house 0, 2 houses,
target 0, complete bipartite, `d ≤ 2`). -/
@[expose] def trivialNoBipD2 : OHAANDecisionInstance where
  inst :=
    { numAgents := 2
      numHouses := 2
      adj := fun u v => decide (u ≠ v)
      adj_symm := fun u v => by by_cases h : u = v <;> simp [h, ne_comm]
      adj_loopless := fun u => by simp
      pref := fun _ h => decide (h.val = 0) }
  target := 0

private theorem trivialYesBipD2_spec :
    trivialYesBipD2 ∈
      OHAANRestricted (fun x => IsCompleteBipartite x.graph ∧ ∀ a, (x.prefs a).card ≤ 2) := by
  refine ⟨⟨?_, fun a => by
    have hempty : trivialYesBipD2.inst.prefs a = ∅ := by
      ext h
      simp only [GHAInstance.mem_prefs_iff, Finset.notMem_empty, iff_false]
      exact Bool.false_ne_true
    simp [hempty]⟩, ?_⟩
  · refine ⟨Finset.univ, ∅, Finset.disjoint_empty_right _, Finset.union_empty _, fun u v => ?_⟩
    change false = true ↔ (u ∈ Finset.univ ∧ v ∈ (∅ : Finset _)) ∨
      (u ∈ (∅ : Finset _) ∧ v ∈ Finset.univ)
    simp
  · let φ : Fin trivialYesBipD2.inst.numAgents → Fin trivialYesBipD2.inst.numHouses :=
      fun a => ⟨a.val, a.isLt⟩
    refine ⟨φ, fun a b h => Fin.ext (Fin.mk.inj h), ?_⟩
    have hzero : envy trivialYesBipD2.inst.graph trivialYesBipD2.inst.prefs φ = 0 := by
      rw [← isZeroEnvy_iff_envy_eq_zero]
      intro a; ext a'
      simp only [envySet_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hadj, _⟩; exact Bool.false_ne_true hadj
    change envy trivialYesBipD2.inst.graph trivialYesBipD2.inst.prefs φ ≤ 0
    omega

private theorem trivialNoBipD2_not_mem :
    trivialNoBipD2 ∉
      OHAANRestricted (fun x => IsCompleteBipartite x.graph ∧ ∀ a, (x.prefs a).card ≤ 2) := by
  rintro ⟨_, φ, hφ, henvy⟩
  change envy trivialNoBipD2.inst.graph trivialNoBipD2.inst.prefs φ ≤ 0 at henvy
  have hzero : envy trivialNoBipD2.inst.graph trivialNoBipD2.inst.prefs φ = 0 :=
    Nat.le_zero.mp henvy
  rw [← isZeroEnvy_iff_envy_eq_zero] at hzero
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ
  obtain ⟨a, ha⟩ := hbij.2 ⟨0, by decide⟩
  let b : Fin trivialNoBipD2.inst.numAgents := ⟨1 - a.val, by have := a.isLt; change _ < 2; omega⟩
  have hab : b ≠ a := by
    intro h
    have hv := congrArg Fin.val h
    have haLt : a.val < 2 := a.isLt
    change 1 - a.val = a.val at hv
    omega
  have hφb : φ b ≠ ⟨0, by decide⟩ := fun h => hab (hφ (h.trans ha.symm))
  have hmem : a ∈ envySet trivialNoBipD2.inst.graph trivialNoBipD2.inst.prefs φ b := by
    rw [envySet_eq_filter, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · change decide (b ≠ a) = true; simp [hab]
    · intro hp
      rw [GHAInstance.mem_prefs_iff] at hp
      exact hφb (Fin.ext (decide_eq_true_eq.mp hp))
    · rw [GHAInstance.mem_prefs_iff]
      change decide ((φ a).val = 0) = true
      rw [ha]; rfl
  rw [hzero b] at hmem
  exact Finset.notMem_empty _ hmem


/-- Polynomial-time reduction from `Clique` to `OHAAN` on complete bipartite graphs with `d ≤ 2`. -/
@[expose] def cliqueToBipD2 (x : CliqueInstance) : OHAANDecisionInstance :=
  let vs := x.graph.distinctVertices
  let N := vs.length
  if x.m = 0 then trivialYesBipD2
  else if x.m = 1 then if 1 ≤ N then trivialYesBipD2 else trivialNoBipD2
  else if x.m = 2 then
    if vs.any (fun u => vs.any (fun v => x.graph.adjBool u v)) then trivialYesBipD2
    else trivialNoBipD2
  else if x.m ≤ N then
    ⟨bipD2Instance (regularizeGraph (graphOnFin x.graph)) N x.m, x.m * N - x.m.choose 2⟩
  else trivialNoBipD2

/-- Raw polynomial-time version of `cliqueToBipD2` outputting `(RawGHA, target)`. -/
@[expose] def cliqueToBipD2Raw (x : CliqueInstance) : GHAInstance.RawGHA × ℕ :=
  let vs := x.graph.distinctVertices
  let N := vs.length
  if decide (x.m = 0) then (trivialYesBipD2.inst.toRaw, 0)
  else if decide (x.m = 1) then
    if decide (1 ≤ N) then (trivialYesBipD2.inst.toRaw, 0) else (trivialNoBipD2.inst.toRaw, 0)
  else if decide (x.m = 2) then
    if vs.any (fun u => vs.any (fun v => x.graph.adjBool u v)) then (trivialYesBipD2.inst.toRaw, 0)
    else (trivialNoBipD2.inst.toRaw, 0)
  else if decide (x.m ≤ N) then
    let N' := regNumVerts N
    let adjG : ℕ → ℕ → Bool := fun u v =>
      if decide (u < N) && decide (v < N) then
        x.graph.adjBool (vs.getD u 0) (vs.getD v 0)
      else false
    let E : List (ℕ × ℕ) :=
      (List.range N').flatMap fun u =>
        ((List.range N').filter fun v => decide (u < v) && regularizeAdjNat N adjG u v).map
          fun v => (u, v)
    let M := E.length
    let n := N * N' + M
    let m := N' + (n - x.m)
    let adjB : List Bool :=
      (List.range n).flatMap fun u =>
        (List.range n).map fun v =>
          (decide (u < N * N') && decide (N * N' ≤ v)) ||
          (decide (v < N * N') && decide (N * N' ≤ u))
    let prefB : List Bool :=
      (List.range n).flatMap fun a =>
        (List.range m).map fun h =>
          if decide (h < N') then
            if decide (a < N * N') then decide (a / N = h)
            else
              let e := E.getD (a - N * N') (0, 0)
              decide (e.1 = h) || decide (e.2 = h)
          else false
    (((n, m), (adjB, prefB)), x.m * N - (x.m * (x.m - 1)) / 2)
  else (trivialNoBipD2.inst.toRaw, 0)

private theorem range_eq_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

private theorem cliqueToBipD2Raw_eq (x : CliqueInstance) :
    cliqueToBipD2Raw x = ((cliqueToBipD2 x).inst.toRaw, (cliqueToBipD2 x).target) := by
  unfold cliqueToBipD2Raw cliqueToBipD2
  dsimp only
  simp only [decide_eq_true_eq]
  split_ifs with h0 h1 h1N h2 h2e hmN
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · -- Main branch: `3 ≤ x.m ≤ N`
    let adjG : ℕ → ℕ → Bool := fun u v =>
      if decide (u < x.graph.distinctVertices.length) &&
         decide (v < x.graph.distinctVertices.length) then
        x.graph.adjBool (x.graph.distinctVertices.getD u 0) (x.graph.distinctVertices.getD v 0)
      else false
    have hadjG_eq : ∀ u v : ℕ,
        adjG u v =
          (if hu : u < x.graph.distinctVertices.length then
            if hv : v < x.graph.distinctVertices.length then
              decide ((graphOnFin x.graph).Adj ⟨u, hu⟩ ⟨v, hv⟩)
            else false else false) := by
      intro u v
      by_cases hu : u < x.graph.distinctVertices.length <;>
        by_cases hv : v < x.graph.distinctVertices.length
      · simp only [adjG, hu, hv, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte,
          List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        rfl
      · simp [adjG, hu, hv]
      · simp [adjG, hu, hv]
      · simp [adjG, hu, hv]
    have hE_eq :
        ((List.range (regNumVerts x.graph.distinctVertices.length)).flatMap fun u =>
          ((List.range (regNumVerts x.graph.distinctVertices.length)).filter fun v =>
            decide (u < v) && regularizeAdjNat x.graph.distinctVertices.length adjG u v).map
            fun v => (u, v)) =
        (canonicalEdgeList (regularizeGraph (graphOnFin x.graph))).map
          fun p => (p.1.val, p.2.val) := by
      rw [canonicalEdgeList_eq]
      rw [range_eq_map_finRange, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun u _ => ?_
      rw [List.filter_map, List.map_map, List.map_map]
      congr 1
      refine List.filter_congr fun v _ => ?_
      have hadj_fn : adjG = fun u v =>
          if hu : u < x.graph.distinctVertices.length then
            if hv : v < x.graph.distinctVertices.length then
              decide ((graphOnFin x.graph).Adj ⟨u, hu⟩ ⟨v, hv⟩)
            else false else false :=
        funext fun u => funext fun v => hadjG_eq u v
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      rw [hadj_fn]
      rfl
    have hM_eq : ((List.range (regNumVerts x.graph.distinctVertices.length)).flatMap fun u =>
        ((List.range (regNumVerts x.graph.distinctVertices.length)).filter fun v =>
          decide (u < v) && regularizeAdjNat x.graph.distinctVertices.length adjG u v).map
          fun v => (u, v)).length =
        (canonicalEdgeList (regularizeGraph (graphOnFin x.graph))).length := by
      rw [hE_eq, List.length_map]
    simp only [Prod.mk.injEq, GHAInstance.toRaw_eq, bipD2Instance, Nat.choose_two_right]
    rw [hM_eq]
    simp only [true_and, and_true]
    refine ⟨?_, ?_⟩
    · rw [GHAInstance.adjBits_eq]
      rw [range_eq_map_finRange, List.flatMap_map]
      refine List.flatMap_congr fun u _ => ?_
      rw [List.map_map]
      rfl
    · rw [GHAInstance.prefBits_eq]
      rw [hE_eq]
      simp only [range_eq_map_finRange, List.flatMap_map, List.map_map]
      refine List.flatMap_congr fun a _ => List.map_congr_left fun h _ => ?_
      simp only [Function.comp_apply]
      split_ifs with h1 h2
      · rfl
      · have hlt : a.val -
            x.graph.distinctVertices.length * regNumVerts x.graph.distinctVertices.length <
            (canonicalEdgeList (regularizeGraph (graphOnFin x.graph))).length := by
          have ha : a.val < x.graph.distinctVertices.length *
              regNumVerts x.graph.distinctVertices.length +
              (canonicalEdgeList (regularizeGraph (graphOnFin x.graph))).length := a.isLt
          omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt),
          List.getD_eq_getElem _ _ hlt, List.getElem_map]
        simp [Bool.decide_or]
      · rfl
  · rfl


private def bipD2EdgeList (x : CliqueInstance) : List (ℕ × ℕ) :=
  let vs := x.graph.distinctVertices
  let N := vs.length
  let N' := regNumVerts N
  let adjG : ℕ → ℕ → Bool := fun u v =>
    if decide (u < N) && decide (v < N) then
      x.graph.adjBool (vs.getD u 0) (vs.getD v 0)
    else false
  (List.range N').flatMap fun u =>
    ((List.range N').filter fun v => decide (u < v) && regularizeAdjNat N adjG u v).map
      fun v => (u, v)

private theorem computableInPolyTime_bipD2EdgeList :
    ComputableInPolyTime bipD2EdgeList encCliqueInstance
      (encList (encPair encUnary encUnary)) := by
  unfold bipD2EdgeList; simp_rw [regNumVerts_eq]
  have hN' : ComputableInPolyTime
      (fun x : CliqueInstance =>
        2 * x.graph.distinctVertices.length +
        2 * x.graph.distinctVertices.length * x.graph.distinctVertices.length *
          x.graph.distinctVertices.length) encCliqueInstance encUnary := by fun_prop
  have hpred : ComputableInPolyTime
      (fun q : (CliqueInstance × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          regularizeAdjNat q.1.1.graph.distinctVertices.length
            (fun u v =>
              if decide (u < q.1.1.graph.distinctVertices.length) &&
                 decide (v < q.1.1.graph.distinctVertices.length) then
                q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD u 0)
                  (q.1.1.graph.distinctVertices.getD v 0)
              else false) q.1.2 q.2)
      (encPair (encPair encCliqueInstance encUnary) encUnary) encBool := by
    have hlt : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encCliqueInstance encUnary) encUnary) encBool := by fun_prop
    have ha := computableInPolyTime_regularizeAdjNat_clique.comp (show ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)))
        (encPair (encPair encCliqueInstance encUnary) encUnary)
        (encPair encCliqueInstance (encPair encUnary encUnary)) by fun_prop)
    exact ComputableInPolyTime.bool_and' hlt ha
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : CliqueInstance × ℕ) (v : ℕ) =>
      decide (p.2 < v) &&
        regularizeAdjNat p.1.graph.distinctVertices.length
          (fun u v =>
            if decide (u < p.1.graph.distinctVertices.length) &&
               decide (v < p.1.graph.distinctVertices.length) then
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD u 0)
                (p.1.graph.distinctVertices.getD v 0)
            else false) p.2 v)
    (hlist := ComputableInPolyTime.range.comp
      (hN'.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)))
    hpred
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN')
    (ComputableInPolyTime.mapWithInput hfilt (by fun_prop))

private theorem computableInPolyTime_bipD2Main :
    ComputableInPolyTime
      (fun x : CliqueInstance =>
        let N := x.graph.distinctVertices.length
        let N' := regNumVerts N
        let E := bipD2EdgeList x
        let n := N * N' + E.length
        let m := N' + (n - x.m)
        let adjB : List Bool :=
          (List.range n).flatMap fun u =>
            (List.range n).map fun v =>
              (decide (u < N * N') && decide (N * N' ≤ v)) ||
              (decide (v < N * N') && decide (N * N' ≤ u))
        let prefB : List Bool :=
          (List.range n).flatMap fun a =>
            (List.range m).map fun h =>
              if decide (h < N') then
                if decide (a < N * N') then decide (a / N = h)
                else
                  let e := E.getD (a - N * N') (0, 0)
                  decide (e.1 = h) || decide (e.2 = h)
              else false
        (((n, m), (adjB, prefB)), x.m * N - (x.m * (x.m - 1)) / 2))
      encCliqueInstance (encPair GHAInstance.encRawGHA encNat) := by
  have hE_poly := computableInPolyTime_bipD2EdgeList
  have hN_u : ComputableInPolyTime
      (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by fun_prop
  have hN' : ComputableInPolyTime
      (fun x : CliqueInstance => regNumVerts x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by simp_rw [regNumVerts_eq]; fun_prop
  have hNN' : ComputableInPolyTime (fun x : CliqueInstance =>
      x.graph.distinctVertices.length * regNumVerts x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_mul.comp (hN_u.prod hN')
  have hlenE : ComputableInPolyTime (fun x : CliqueInstance => (bipD2EdgeList x).length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE_poly
  have hn_u : ComputableInPolyTime (fun x : CliqueInstance =>
      x.graph.distinctVertices.length * regNumVerts x.graph.distinctVertices.length +
        (bipD2EdgeList x).length) encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_add.comp (hNN'.prod hlenE)
  have hm_cap : ComputableInPolyTime (fun x : CliqueInstance =>
      min x.m (x.graph.distinctVertices.length * regNumVerts x.graph.distinctVertices.length +
        (bipD2EdgeList x).length)) encCliqueInstance encUnary := by
    have h1 := ComputableInPolyTime.binary_min_unary.comp
      (hn_u.prod (by fun_prop : ComputableInPolyTime (fun x : CliqueInstance => x.m)
        encCliqueInstance encNat))
    convert h1 using 1; funext x; exact Nat.min_comm _ _
  have hm_u : ComputableInPolyTime (fun x : CliqueInstance =>
      regNumVerts x.graph.distinctVertices.length +
        ((x.graph.distinctVertices.length * regNumVerts x.graph.distinctVertices.length +
          (bipD2EdgeList x).length) - x.m)) encCliqueInstance encUnary := by
    have hadd := ComputableInPolyTime.unary_add.comp
      (hN'.prod (ComputableInPolyTime.unary_sub.comp (hn_u.prod hm_cap)))
    convert hadd using 1; funext x; simp only [Function.comp_apply]; omega
  let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
  have hq_x : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1)
      encQ encCliqueInstance :=
    (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
      (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
  have hq_a : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd encCliqueInstance encUnary).comp
      (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
  have hq_b : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
      encQ encUnary :=
    ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary
  have hq_N := hN_u.comp hq_x
  have hq_N' := hN'.comp hq_x
  have hq_NN' := hNN'.comp hq_x
  have hadjB : ComputableInPolyTime (fun x : CliqueInstance =>
      let N := x.graph.distinctVertices.length
      let N' := regNumVerts N
      let n := N * N' + (bipD2EdgeList x).length
      (List.range n).flatMap fun u =>
        (List.range n).map fun v =>
          (decide (u < N * N') && decide (N * N' ≤ v)) ||
          (decide (v < N * N') && decide (N * N' ≤ u)))
      encCliqueInstance encBits := by
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn_u) ?_)
    have hr := ComputableInPolyTime.range.comp
      (hn_u.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
    refine ComputableInPolyTime.mapWithInput hr ?_
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_lt.comp (hq_a.prod hq_NN'))
        (ComputableInPolyTime.unary_le.comp (hq_NN'.prod hq_b)))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_lt.comp (hq_b.prod hq_NN'))
        (ComputableInPolyTime.unary_le.comp (hq_NN'.prod hq_a)))
  have hprefB : ComputableInPolyTime (fun x : CliqueInstance =>
      let N := x.graph.distinctVertices.length
      let N' := regNumVerts N
      let E := bipD2EdgeList x
      let n := N * N' + E.length
      let m := N' + (n - x.m)
      (List.range n).flatMap fun a =>
        (List.range m).map fun h =>
          if decide (h < N') then
            if decide (a < N * N') then decide (a / N = h)
            else
              let e := E.getD (a - N * N') (0, 0)
              decide (e.1 = h) || decide (e.2 = h)
          else false)
      encCliqueInstance encBits := by
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn_u) ?_)
    have hr := ComputableInPolyTime.range.comp
      (hm_u.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
    refine ComputableInPolyTime.mapWithInput hr ?_
    have hq_div := computableInPolyTime_unary_div.comp (hq_a.prod hq_N)
    have hq_e := ComputableInPolyTime.listGetDWithInput (hE_poly.comp hq_x)
      (ComputableInPolyTime.unary_sub.comp (hq_a.prod hq_NN')) (0, 0)
    have hq_e1 := (ComputableInPolyTime.fst encUnary encUnary).comp hq_e
    have hq_e2 := (ComputableInPolyTime.snd encUnary encUnary).comp hq_e
    have hc1 := ComputableInPolyTime.unary_lt.comp (hq_b.prod hq_N')
    have hc2 := ComputableInPolyTime.unary_lt.comp (hq_a.prod hq_NN')
    have hb1 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
        decide (q.1.2 / q.1.1.graph.distinctVertices.length = q.2)) encQ encBool := by
      have h := ComputableInPolyTime.unary_beq hq_div hq_b
      convert h using 1; funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
    have hb2 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
        decide (((bipD2EdgeList q.1.1).getD (q.1.2 - q.1.1.graph.distinctVertices.length *
          regNumVerts q.1.1.graph.distinctVertices.length) (0, 0)).1 = q.2) ||
        decide (((bipD2EdgeList q.1.1).getD (q.1.2 - q.1.1.graph.distinctVertices.length *
          regNumVerts q.1.1.graph.distinctVertices.length) (0, 0)).2 = q.2)) encQ encBool := by
      have h := ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq hq_e1 hq_b)
        (ComputableInPolyTime.unary_beq hq_e2 hq_b)
      convert h using 1; funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
    exact hc1.ite (hc2.ite hb1 hb2) (ComputableInPolyTime.const false)
  have htgt : ComputableInPolyTime
      (fun x : CliqueInstance =>
        x.m * x.graph.distinctVertices.length - (x.m * (x.m - 1)) / 2)
      encCliqueInstance encNat := by fun_prop
  exact ((hn_u.prod hm_u).prod (hadjB.prod hprefB)).prod htgt

/-- `cliqueToBipD2` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToBipD2 :
    ComputableInPolyTime cliqueToBipD2 encCliqueInstance encOHAANDecision := by
  have hraw : ComputableInPolyTime cliqueToBipD2Raw encCliqueInstance
      (encPair GHAInstance.encRawGHA encNat) := by
    have hmain := computableInPolyTime_bipD2Main
    have hcond0 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 0))
        encCliqueInstance encBool := by fun_prop
    have hcond1 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 1))
        encCliqueInstance encBool := by fun_prop
    have hcond1N : ComputableInPolyTime
        (fun x : CliqueInstance => decide (1 ≤ x.graph.distinctVertices.length))
        encCliqueInstance encBool := by fun_prop
    have hcond2 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 2))
        encCliqueInstance encBool := by fun_prop
    have hcond2e : ComputableInPolyTime
        (fun x : CliqueInstance =>
          x.graph.distinctVertices.any fun u =>
            x.graph.distinctVertices.any fun v => x.graph.adjBool u v)
        encCliqueInstance encBool := by fun_prop
    have hcondN : ComputableInPolyTime
        (fun x : CliqueInstance => decide (x.m ≤ x.graph.distinctVertices.length))
        encCliqueInstance encBool := by fun_prop
    exact hcond0.ite (ComputableInPolyTime.const _)
      (hcond1.ite (hcond1N.ite (ComputableInPolyTime.const _) (ComputableInPolyTime.const _))
        (hcond2.ite (hcond2e.ite (ComputableInPolyTime.const _) (ComputableInPolyTime.const _))
          (hcondN.ite hmain (ComputableInPolyTime.const _))))
  exact computableInPolyTime_of_enc_eq hraw fun x => by
    rw [cliqueToBipD2Raw_eq x]
    rfl

/-- Correctness of `cliqueToBipD2`: preserves membership and lands in the restricted class
(complete bipartite graph, `d ≤ 2`). -/
theorem cliqueToBipD2_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔
      cliqueToBipD2 x ∈
        OHAANRestricted (fun y => IsCompleteBipartite y.graph ∧ ∀ a, (y.prefs a).card ≤ 2) := by
  rw [mem_Clique_iff_graphOnFin]
  unfold cliqueToBipD2
  dsimp only
  split_ifs with h0 h1 h1N h2 h2e hmN
  · rw [h0]
    exact ⟨fun _ => trivialYesBipD2_spec, fun _ => ⟨∅, by simp⟩⟩
  · rw [h1]
    refine ⟨fun _ => trivialYesBipD2_spec, fun _ => ?_⟩
    refine ⟨{⟨0, by omega⟩}, ?_, Finset.card_singleton _⟩
    simp [SimpleGraph.IsClique]
  · rw [h1]
    constructor
    · rintro ⟨S, _, hcard⟩
      have := S.card_le_univ; simp at this; omega
    · exact fun h => absurd h trivialNoBipD2_not_mem
  · rw [h2]
    refine ⟨fun _ => trivialYesBipD2_spec, fun _ => ?_⟩
    simp only [List.any_eq_true] at h2e
    obtain ⟨u, hu, v, hv, hadj⟩ := h2e
    obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hv
    have hne : (⟨iu, hiu⟩ : Fin x.graph.distinctVertices.length) ≠ ⟨iv, hiv⟩ := by
      intro heq
      have hval : iu = iv := Fin.mk.inj heq
      subst hval
      rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at hadj
      exact x.graph.toSimpleGraph.loopless.irrefl _ hadj
    refine ⟨{⟨iu, hiu⟩, ⟨iv, hiv⟩}, ?_, Finset.card_pair hne⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · change x.graph.adjBool _ _ = true
      rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at hadj ⊢
      exact (x.graph.toSimpleGraph.adj_comm _ _).mp hadj
    · exact absurd rfl hab
  · rw [h2]
    constructor
    · rintro ⟨S, hcl, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hadj : (graphOnFin x.graph).Adj a b := hcl (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hab
      exfalso; apply h2e
      simp only [List.any_eq_true]
      exact ⟨x.graph.distinctVertices[a.val]'a.isLt, List.getElem_mem a.isLt,
        x.graph.distinctVertices[b.val]'b.isLt, List.getElem_mem b.isLt, hadj⟩
    · exact fun h => absurd h trivialNoBipD2_not_mem
  · -- Main branch: `3 ≤ x.m ≤ N`
    have h3 : 3 ≤ x.m := by omega
    have hN1 : 1 ≤ x.graph.distinctVertices.length := by omega
    have hN_le_reg : x.m ≤ regNumVerts x.graph.distinctVertices.length := by
      simp_rw [regNumVerts_eq]
      have : 0 ≤ 2 * x.graph.distinctVertices.length *
          x.graph.distinctVertices.length * x.graph.distinctVertices.length := Nat.zero_le _
      omega
    have hreg : ∀ v, (regularizeGraph (graphOnFin x.graph)).degree v =
        x.graph.distinctVertices.length :=
      regularizeGraph_degree hN1 (graphOnFin x.graph)
    rw [← regularizeGraph_clique_iff h3 (graphOnFin x.graph),
      ← bipD2Instance_mem_OHAAN_iff (regularizeGraph (graphOnFin x.graph)) hN1 hN_le_reg hmN hreg]
    exact ⟨fun h => ⟨⟨bipD2Instance_isCompleteBipartite _ _ _,
        bipD2Instance_maxPref_le_two _ _ _ hN1⟩, h⟩,
      fun h => h.2⟩
  · constructor
    · rintro ⟨S, _, hcard⟩
      have := S.card_le_univ; simp at this; omega
    · exact fun h => absurd h trivialNoBipD2_not_mem

/-- **Theorem 3 (`thm:bip-d-2`, `aspects-graphs.tex:97`)**: **OHAAN** is `NP`-hard even when
the agent graph `G_A` is a complete bipartite graph and every agent prefers at most two houses
(`d ≤ 2`). -/
theorem thm_bip_d_2 :
    NPHard encOHAANDecision
      (OHAANRestricted fun x => IsCompleteBipartite x.graph ∧ ∀ a, (x.prefs a).card ≤ 2) :=
  Clique_npHard.trans
    ⟨cliqueToBipD2, computableInPolyTime_cliqueToBipD2, cliqueToBipD2_mem_iff⟩

end Papers.arxiv_2505_00296
