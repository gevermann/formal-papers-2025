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

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ChainSwap
public import Papers.arxiv_2505_00296.VcBipHardness
public import CslibFrontier.Computability.Complexity.Problems.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of OHAAN on Split Graphs with Small Clique (`thm:vc-split`)

This module formalizes **Theorem 9 (`thm:vc-split`, `vc.tex:192`)**:
For any constant `ε ∈ (0, 1)`, **OHAAN** is `NP`-hard even when the agent graph `G_A` is a
split graph whose maximum clique has size at most `n ^ ε` and every house is preferred by at
most three agents.

Note: In `vc.tex:200,214`, the clique `C = {a_v | v ∈ V}` has size `N` while every edge-copy agent
`a^j_e ∈ I` is adjacent to every vertex of `C`, so a maximum clique `C ∪ {a^j_e}` has size `N + 1`.
Choosing `t = (N + 1) ^ ⌈1 / ε⌉₊` ensures that EVERY clique has size at most
`N + 1 ≤ (N + M · t) ^ ε = n ^ ε` whenever `M ≥ 1`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

private theorem range_eq_map_finRange' (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-! ## Core Construction for Theorem 9 (`thm:vc-split`, `vc.tex:192`) -/

/-- The split-graph GHA instance constructed in Theorem 9 (`vc.tex:198-215`) from a graph `H` on
`Fin N₀`, exponent parameter `c = ⌈1 / ε⌉₊`, and clique target `k`, using `t = (N₀ + 1) ^ c`
copies per edge. -/
@[expose] def vcSplitInstance {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) : GHAInstance :=
  let E := canonicalEdgeList H
  let M := E.length
  let t := (N₀ + 1) ^ c
  let n := N₀ + M * t
  let m := M * t + ((M - k.choose 2) * t + N₀)
  { numAgents := n
    numHouses := m
    adj := fun u v => decide (u ≠ v) && (decide (u.val < N₀) || decide (v.val < N₀))
    adj_symm := fun u v => by
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        simp [huv, hvu, Bool.or_comm]
    adj_loopless := fun u => by simp
    pref := fun a h =>
      if hh : h.val < M * t then
        if a.val < N₀ then
          have ht : 0 < t := Nat.pow_pos (Nat.succ_pos N₀)
          have hr : h.val / t < M := (Nat.div_lt_iff_lt_mul ht).mpr hh
          decide ((E[h.val / t]'hr).1.val = a.val ∨ (E[h.val / t]'hr).2.val = a.val)
        else
          decide (a.val - N₀ = h.val)
      else false }

/-- In any split graph with clique `C` and independent set `I`, every clique `K` has size at most
`C.card + 1`. -/
private theorem card_clique_le_of_split {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C I : Finset V} (hdisj : Disjoint C I) (huniv : C ∪ I = Finset.univ)
    (hI : G.IsIndepSet (I : Set V)) {K : Finset V} (hK : G.IsClique (K : Set V)) :
    K.card ≤ C.card + 1 := by
  have hpart : K = (K ∩ C) ∪ (K ∩ I) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter]
    have hv : v ∈ C ∨ v ∈ I := by
      have : v ∈ C ∪ I := huniv ▸ Finset.mem_univ v
      exact Finset.mem_union.mp this
    tauto
  have hKC : (K ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
  have hKI : (K ∩ I).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    have hu' := Finset.mem_inter.mp hu
    have hv' := Finset.mem_inter.mp hv
    exact hI hu'.2 hv'.2 hne (hK hu'.1 hv'.1 hne)
  have hdisjK : Disjoint (K ∩ C) (K ∩ I) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [hpart, Finset.card_union_of_disjoint hdisjK]
  omega

/-- `vcSplitInstance` is a split graph whose maximum clique has size at most `n ^ ε` whenever
`M ≥ 1` and `ε > 0`. -/
theorem vcSplitInstance_split_and_clique {N₀ : ℕ} (H : SimpleGraph (Fin N₀))
    [DecidableRel H.Adj] {ε : ℝ} (hε0 : 0 < ε) (k : ℕ)
    (hM1 : 1 ≤ (canonicalEdgeList H).length) :
    let x := vcSplitInstance H ⌈1 / ε⌉₊ k
    IsSplitGraph x.graph ∧
      ∀ K : Finset (Fin x.numAgents), x.graph.IsClique (K : Set (Fin x.numAgents)) →
        (K.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε := by
  intro x
  let E := canonicalEdgeList H
  let M := E.length
  let c := ⌈1 / ε⌉₊
  let t := (N₀ + 1) ^ c
  let C : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val < N₀
  let I : Finset (Fin x.numAgents) := Finset.univ.filter fun u => N₀ ≤ u.val
  have hdisj : Disjoint C I := by
    rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
  have huniv : C ∪ I = Finset.univ := by
    ext u
    simp only [C, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge u.val N₀
  have hC : x.graph.IsClique (C : Set (Fin x.numAgents)) := by
    intro u hu v hv huv
    have hu' : u.val < N₀ := (Finset.mem_filter.mp hu).2
    change (decide (u ≠ v) && (decide (u.val < N₀) || decide (v.val < N₀))) = true
    simp [huv, hu']
  have hI : x.graph.IsIndepSet (I : Set (Fin x.numAgents)) := by
    intro u hu v hv _ hadj
    have hu' : N₀ ≤ u.val := (Finset.mem_filter.mp hu).2
    have hv' : N₀ ≤ v.val := (Finset.mem_filter.mp hv).2
    change (decide (u ≠ v) && (decide (u.val < N₀) || decide (v.val < N₀))) = true at hadj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj
    omega
  refine ⟨⟨C, I, hdisj, huniv, hC, hI⟩, ?_⟩
  have hC_card : C.card = N₀ := by
    trans (Finset.univ : Finset (Fin N₀)).card
    · refine Finset.card_bij (fun (u : Fin x.numAgents) hu =>
        (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin N₀)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq)) ?_
      intro v _
      refine ⟨⟨v.val, by change v.val < N₀ + M * t; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
    · simp
  intro K hK
  have hK_le : K.card ≤ N₀ + 1 := hC_card ▸ card_clique_le_of_split hdisj huniv hI hK
  have ht_le : (N₀ + 1) ^ c ≤ x.numAgents := by
    have h1 : 1 * t ≤ M * t := Nat.mul_le_mul_right t hM1
    change t ≤ N₀ + M * t
    omega
  have hrpow : ((N₀ + 1 : ℕ) : ℝ) ≤ (x.numAgents : ℝ) ^ ε :=
    nat_le_rpow_of_pow_le hε0 (N₀ + 1) x.numAgents ht_le
  exact (by exact_mod_cast hK_le : (K.card : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ)).trans hrpow

/-- Every house in `vcSplitInstance` is preferred by at most three agents. -/
theorem vcSplitInstance_housePref_le_three {N₀ : ℕ} (H : SimpleGraph (Fin N₀))
    [DecidableRel H.Adj] (c k : ℕ) :
    let x := vcSplitInstance H c k
    ∀ h : Fin x.numHouses, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 3 := by
  intro x h
  let E := canonicalEdgeList H
  let M := E.length
  let t := (N₀ + 1) ^ c
  have ht : 0 < t := Nat.pow_pos (Nat.succ_pos N₀)
  by_cases hh : h.val < M * t
  · have hr : h.val / t < M := (Nat.div_lt_iff_lt_mul ht).mpr hh
    let e := E[h.val / t]'hr
    let a1 : Fin x.numAgents := ⟨e.1.val, by change e.1.val < N₀ + M * t; omega⟩
    let a2 : Fin x.numAgents := ⟨e.2.val, by change e.2.val < N₀ + M * t; omega⟩
    let a3 : Fin x.numAgents := ⟨N₀ + h.val, by change N₀ + h.val < N₀ + M * t; omega⟩
    have hsub : (Finset.univ.filter fun a => h ∈ x.prefs a) ⊆ ({a1, a2, a3} : Finset _) := by
      intro a ha
      have hp := (GHAInstance.mem_prefs_iff x a h).mp (Finset.mem_filter.mp ha).2
      change (if hh' : h.val < M * t then
        if a.val < N₀ then
          decide ((E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh')).1.val = a.val ∨
            (E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh')).2.val = a.val)
        else decide (a.val - N₀ = h.val) else false) = true at hp
      simp only [hh, ↓reduceDIte] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases haN : a.val < N₀
      · simp only [haN, ↓reduceIte, decide_eq_true_eq] at hp
        rcases hp with hL | hR
        · left; exact Fin.ext hL.symm
        · right; left; exact Fin.ext hR.symm
      · simp only [haN, ↓reduceIte, decide_eq_true_eq] at hp
        right; right; exact Fin.ext (by change a.val = N₀ + h.val; omega)
    have h3 : ({a1, a2, a3} : Finset (Fin x.numAgents)).card ≤ 3 := by
      calc ({a1, a2, a3} : Finset _).card
          ≤ ({a2, a3} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a3} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le a2 {a3}]
        _ = 3 := by simp
    exact (Finset.card_le_card hsub).trans h3
  · have hempty : (Finset.univ.filter fun a => h ∈ x.prefs a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hp
      rw [GHAInstance.mem_prefs_iff] at hp
      change (if hh' : h.val < M * t then _ else false) = true at hp
      simp only [hh, ↓reduceDIte] at hp
      exact Bool.false_ne_true hp
    rw [hempty]; simp

private theorem vcSplitInstance_adj_iff {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) (u v : Fin (vcSplitInstance H c k).numAgents) :
    (vcSplitInstance H c k).graph.Adj u v ↔ u ≠ v ∧ (u.val < N₀ ∨ v.val < N₀) := by
  change (decide (u ≠ v) && (decide (u.val < N₀) || decide (v.val < N₀))) = true ↔ _
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem vcSplitInstance_reverse {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) (hk : 2 ≤ k) (hM : k.choose 2 ≤ (canonicalEdgeList H).length)
    (hmem : (⟨vcSplitInstance H c k, k⟩ : OHAANDecisionInstance) ∈ OHAAN) :
    ∃ S : Finset (Fin N₀), H.IsNClique k S := by
  let x := vcSplitInstance H c k
  let E := canonicalEdgeList H
  let M := E.length
  let t := (N₀ + 1) ^ c
  have ht : 0 < t := Nat.pow_pos (Nat.succ_pos N₀)
  have hE_nodup : E.Nodup := nodup_canonicalEdgeList H
  have hM' : k.choose 2 ≤ M := hM
  let pAgent : Fin (M * t) ↪ Fin x.numAgents :=
    ⟨fun idx => ⟨N₀ + idx.val, by change N₀ + idx.val < N₀ + M * t; omega⟩,
      fun i₁ i₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let eHouse : Fin (M * t) ↪ Fin x.numHouses :=
    ⟨fun idx => ⟨idx.val, by change idx.val < M * t + ((M - k.choose 2) * t + N₀); omega⟩,
      fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hpref_I : ∀ idx : Fin (M * t), x.prefs (pAgent idx) = {eHouse idx} := by
    intro idx; ext h
    rw [GHAInstance.mem_prefs_iff, Finset.mem_singleton]
    have hev : (eHouse idx).val = idx.val := rfl
    have hlt : idx.val < M * t := idx.isLt
    change (if hh : h.val < M * t then
      if N₀ + idx.val < N₀ then
        decide ((E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh)).1.val = N₀ + idx.val ∨
          (E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh)).2.val = N₀ + idx.val)
      else decide (N₀ + idx.val - N₀ = h.val) else false) = true ↔ h = eHouse idx
    by_cases hh : h.val < M * t
    · have hnot : ¬ (N₀ + idx.val < N₀) := by omega
      simp only [hh, ↓reduceDIte, hnot, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff, hev]
      omega
    · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff, Fin.ext_iff, hev]
      omega
  have hpref_C : ∀ (a : Fin x.numAgents), a.val < N₀ → ∀ (h : Fin x.numHouses),
      h ∈ x.prefs a ↔ ∃ idx : Fin (M * t), h = eHouse idx ∧
        ((E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)).1.val = a.val ∨
         (E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)).2.val = a.val) := by
    intro a ha h
    rw [GHAInstance.mem_prefs_iff]
    change (if hh : h.val < M * t then
      if a.val < N₀ then
        decide ((E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh)).1.val = a.val ∨
          (E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh)).2.val = a.val)
      else decide (a.val - N₀ = h.val) else false) = true ↔ _
    by_cases hh : h.val < M * t
    · simp only [hh, ↓reduceDIte, ha, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hdisj; exact ⟨⟨h.val, hh⟩, Fin.ext rfl, hdisj⟩
      · rintro ⟨idx, hidx, hdisj⟩
        have hv : idx.val = h.val := (congrArg Fin.val hidx).symm
        simpa [hv] using hdisj
    · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨idx, hidx, _⟩; exact hh (hidx ▸ idx.isLt)
  have hdummy_not_pref : ∀ (h : Fin x.numHouses), M * t ≤ h.val → ∀ a, h ∉ x.prefs a := by
    intro h hh a hp
    rw [GHAInstance.mem_prefs_iff] at hp
    change (if hh' : h.val < M * t then _ else false) = true at hp
    simp only [not_lt.mpr hh, ↓reduceDIte] at hp
    exact Bool.false_ne_true hp
  rcases hmem with ⟨φ₀, hφ₀_inj, hφ₀_envy⟩
  let IsNice (φ : Fin x.numAgents → Fin x.numHouses) : Prop :=
    ∀ idx : Fin (M * t), ∀ a : Fin x.numAgents, φ a = eHouse idx → a = pAgent idx
  let goodCount (φ : Fin x.numAgents → Fin x.numHouses) : ℕ :=
    (Finset.univ.filter fun idx : Fin (M * t) => φ (pAgent idx) = eHouse idx).card
  have hex_nice : ∃ φ : Fin x.numAgents → Fin x.numHouses,
      IsAllocation φ ∧ IsNice φ ∧ envy x.graph x.prefs φ ≤ envy x.graph x.prefs φ₀ := by
    suffices ∀ (step : ℕ) (φ : Fin x.numAgents → Fin x.numHouses),
        M * t - goodCount φ ≤ step → IsAllocation φ →
        ∃ φ' : Fin x.numAgents → Fin x.numHouses,
          IsAllocation φ' ∧ IsNice φ' ∧ envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ by
      exact this (M * t) φ₀ (Nat.sub_le _ _) hφ₀_inj
    intro step
    induction step with
    | zero =>
      intro φ hstep hφ_inj
      have hcard_ge : M * t ≤ goodCount φ := by omega
      have hfilt_eq : Finset.univ.filter (fun idx : Fin (M * t) => φ (pAgent idx) = eHouse idx) =
          Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        simpa [goodCount] using hcard_ge
      refine ⟨φ, hφ_inj, fun idx a ha => ?_, le_rfl⟩
      have hmem : idx ∈ Finset.univ := Finset.mem_univ idx
      rw [← hfilt_eq] at hmem
      have hgood : φ (pAgent idx) = eHouse idx := (Finset.mem_filter.mp hmem).2
      exact hφ_inj (ha.trans hgood.symm)
    | succ s ih =>
      intro φ hstep hφ_inj
      by_cases hnice : IsNice φ
      · exact ⟨φ, hφ_inj, hnice, le_rfl⟩
      · simp only [IsNice, not_forall] at hnice
        obtain ⟨idx, a, ha_eq, ha_ne⟩ := hnice
        by_cases haC : a.val < N₀
        · -- Case II: `a ∈ C` holds `eHouse idx` → apply chain swap
          have ha_not_p : ∀ i : Fin (M * t), a ≠ pAgent i := fun i heq => by
            have hv : a.val = N₀ + i.val := congrArg Fin.val heq
            omega
          obtain ⟨φ', d, S_ch, hφ'_inj, hd_not_h, hi₀_in, hφ'_a, hφ'_S, hφ'_other, hV_img, _⟩ :=
            exists_chain_swap hφ_inj pAgent eHouse (fun i => (ha_not_p i).symm) ha_eq
          have hd_ge : M * t ≤ d.val := by
            by_contra hlt
            exact hd_not_h ⟨d.val, Nat.lt_of_not_le hlt⟩ (Fin.ext rfl)
          have hgood_lt : goodCount φ < goodCount φ' := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hiS : i ∈ S_ch
              · exact (hφ'_S i hiS).1
              · rw [hφ'_other (pAgent i) (ha_not_p i).symm fun j hj hpeq =>
                  hiS (pAgent.injective hpeq ▸ hj)]
                exact hi
            · have hi₀_in' : idx ∈ Finset.univ.filter
                  (fun i : Fin (M * t) => φ' (pAgent i) = eHouse i) := by
                simp [(hφ'_S idx hi₀_in).1]
              rw [← heq] at hi₀_in'
              exact (hφ'_S idx hi₀_in).2 (Finset.mem_filter.mp hi₀_in').2
          let E_old := Finset.univ.filter fun z : Fin x.numAgents => IsEnvious x.graph x.prefs φ z
          let E_new := Finset.univ.filter fun z : Fin x.numAgents => IsEnvious x.graph x.prefs φ' z
          have hp_old : pAgent idx ∈ E_old \ E_new := by
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · simp only [E_old, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
              refine ⟨?_, a, ?_, ?_⟩
              · rw [hpref_I idx, Finset.mem_singleton]
                intro heq; exact ha_ne (hφ_inj (ha_eq.trans heq.symm))
              · rw [vcSplitInstance_adj_iff]
                exact ⟨(ha_not_p idx).symm, Or.inr haC⟩
              · rw [ha_eq, hpref_I idx]; exact Finset.mem_singleton_self _
            · simp only [E_new, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff,
                not_and]
              intro hnot; exfalso; apply hnot
              rw [(hφ'_S idx hi₀_in).1, hpref_I idx]; exact Finset.mem_singleton_self _
          have hnew_sub : E_new \ E_old ⊆ {a} := by
            intro z hz
            rw [Finset.mem_singleton]
            by_contra hza
            rw [Finset.mem_sdiff] at hz
            simp only [E_new, E_old, Finset.mem_filter, Finset.mem_univ, true_and,
              isEnvious_iff] at hz
            obtain ⟨⟨hz_not_pref, z', hadj_zz', hz'_pref⟩, hz_not_old⟩ := hz
            have hz_not_S : ∀ i ∈ S_ch, z ≠ pAgent i := by
              intro i hi heq; subst heq
              apply hz_not_pref
              rw [(hφ'_S i hi).1, hpref_I i]; exact Finset.mem_singleton_self _
            have hφz_eq : φ' z = φ z := hφ'_other z hza hz_not_S
            rw [hφz_eq] at hz_not_pref
            have hz'_ne_a : z' ≠ a := fun heq => by
              rw [heq, hφ'_a] at hz'_pref
              exact hdummy_not_pref d hd_ge z hz'_pref
            apply hz_not_old
            by_cases hzC : z.val < N₀
            · by_cases hz'p : ∃ i, pAgent i = z'
              · obtain ⟨i, rfl⟩ := hz'p
                rcases hV_img i with hv_eq | ⟨j, hj_eq⟩
                · refine ⟨hz_not_pref, a, ?_, ?_⟩
                  · rw [vcSplitInstance_adj_iff]; exact ⟨hza, Or.inl hzC⟩
                  · rw [ha_eq, ← hv_eq]; exact hz'_pref
                · refine ⟨hz_not_pref, pAgent j, ?_, hj_eq ▸ hz'_pref⟩
                  rw [vcSplitInstance_adj_iff]
                  exact ⟨fun h => by
                    have := congrArg Fin.val h; change z.val = N₀ + j.val at this; omega,
                    Or.inl hzC⟩
              · push Not at hz'p
                have hφz'_eq : φ' z' = φ z' :=
                  hφ'_other z' hz'_ne_a fun i _ heq => hz'p i heq.symm
                exact ⟨hz_not_pref, z', hadj_zz', hφz'_eq ▸ hz'_pref⟩
            · -- `z ∈ I`, so `z' ∈ C`, hence `z'` is not any `pAgent i`
              have hz'C : z'.val < N₀ := by
                rw [vcSplitInstance_adj_iff] at hadj_zz'
                rcases hadj_zz'.2 with h1 | h2
                · exact absurd h1 hzC
                · exact h2
              have hz'_not_p : ∀ i, z' ≠ pAgent i := fun i heq => by
                have := congrArg Fin.val heq; change z'.val = N₀ + i.val at this; omega
              have hφz'_eq : φ' z' = φ z' := hφ'_other z' hz'_ne_a fun i _ => hz'_not_p i
              exact ⟨hz_not_pref, z', hadj_zz', hφz'_eq ▸ hz'_pref⟩
          have henvy_le : envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ := by
            change E_new.card ≤ E_old.card
            have h1 : E_new.card + (E_old \ E_new).card = E_old.card + (E_new \ E_old).card := by
              have ha := Finset.card_sdiff_add_card_inter E_old E_new
              have hb := Finset.card_sdiff_add_card_inter E_new E_old
              rw [Finset.inter_comm] at hb
              omega
            have h2 : 1 ≤ (E_old \ E_new).card := Finset.card_pos.mpr ⟨pAgent idx, hp_old⟩
            have h3 : (E_new \ E_old).card ≤ 1 := by
              simpa using Finset.card_le_card hnew_sub
            omega
          obtain ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy⟩ := ih φ' (by omega) hφ'_inj
          exact ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy.trans henvy_le⟩
        · -- Case I: `a ∈ I` (`N₀ ≤ a.val`) holds `eHouse idx` → swap `a` and `pAgent idx`
          have haI : N₀ ≤ a.val := Nat.le_of_not_lt haC
          let sw : Equiv.Perm (Fin x.numAgents) := Equiv.swap a (pAgent idx)
          let φ' : Fin x.numAgents → Fin x.numHouses := fun z => φ (sw z)
          have hφ'_inj : IsAllocation φ' := hφ_inj.comp sw.injective
          have hφ'_p : φ' (pAgent idx) = eHouse idx := by
            simp only [φ', sw, Equiv.swap_apply_right]; exact ha_eq
          have hφ'_a : φ' a = φ (pAgent idx) := by
            simp only [φ', sw, Equiv.swap_apply_left]
          have hφ'_other : ∀ z, z ≠ a → z ≠ pAgent idx → φ' z = φ z := fun z h1 h2 => by
            simp only [φ', sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hgood_lt : goodCount φ < goodCount φ' := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hi_idx : i = idx
              · subst hi_idx; exact hφ'_p
              · have hp_ne_a : pAgent i ≠ a := fun h => by
                  rw [h, ha_eq] at hi
                  exact hi_idx (eHouse.injective hi.symm)
                have hp_ne_p : pAgent i ≠ pAgent idx := fun h => hi_idx (pAgent.injective h)
                rw [hφ'_other _ hp_ne_a hp_ne_p]; exact hi
            · have hi_in' : idx ∈ Finset.univ.filter
                  (fun i : Fin (M * t) => φ' (pAgent i) = eHouse i) := by simp [hφ'_p]
              have hi_in := (Finset.mem_filter.mp (heq ▸ hi_in')).2
              exact ha_ne (hφ_inj (ha_eq.trans hi_in.symm))
          have henvy_le : envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ := by
            refine Finset.card_le_card fun z hz => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at hz ⊢
            obtain ⟨hz_not_pref, z', hadj_zz', hz'_pref⟩ := hz
            have hz_ne_p : z ≠ pAgent idx := fun heq => by
              subst heq; apply hz_not_pref
              rw [hφ'_p, hpref_I idx]; exact Finset.mem_singleton_self _
            by_cases hzC : z.val < N₀
            · have hza : z ≠ a := fun h => by omega
              rw [hφ'_other z hza hz_ne_p] at hz_not_pref
              refine ⟨hz_not_pref, sw z', ?_, hz'_pref⟩
              rw [vcSplitInstance_adj_iff]
              have hne : z ≠ sw z' := by
                intro h
                have hsw : sw z = z' := by rw [h, Equiv.swap_apply_self]
                have hswz : sw z = z := Equiv.swap_apply_of_ne_of_ne hza hz_ne_p
                exact (vcSplitInstance_adj_iff H c k z z').mp hadj_zz' |>.1 (hswz.symm.trans hsw)
              exact ⟨hne, Or.inl hzC⟩
            · -- `z ∈ I`, so `z' ∈ C`, hence `sw z' = z'`
              have hz'C : z'.val < N₀ := by
                rw [vcSplitInstance_adj_iff] at hadj_zz'
                rcases hadj_zz'.2 with h1 | h2
                · exact absurd h1 hzC
                · exact h2
              have hz'_ne_a : z' ≠ a := fun h => by omega
              have hz'_ne_p : z' ≠ pAgent idx := fun h => by
                have := congrArg Fin.val h; change z'.val = N₀ + idx.val at this; omega
              rw [hφ'_other z' hz'_ne_a hz'_ne_p] at hz'_pref
              refine ⟨?_, z', hadj_zz', hz'_pref⟩
              by_cases hza : z = a
              · rw [hza]
                let idxA : Fin (M * t) := ⟨a.val - N₀, by
                  have := a.isLt; change _ < N₀ + M * t at this; omega⟩
                have ha_eq_p : a = pAgent idxA :=
                  Fin.ext (by change a.val = N₀ + (a.val - N₀); omega)
                have hp_a : x.prefs a = {eHouse idxA} := ha_eq_p ▸ hpref_I idxA
                rw [hp_a, Finset.mem_singleton, ha_eq]
                intro heq
                have hidx_eq : idx = idxA := eHouse.injective heq
                exact ha_ne (ha_eq_p.trans (congrArg pAgent hidx_eq.symm))
              · rwa [← hφ'_other z hza hz_ne_p]
          obtain ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy⟩ := ih φ' (by omega) hφ'_inj
          exact ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy.trans henvy_le⟩
  obtain ⟨φ, hφ_inj, hφ_nice, hφ_envy_le⟩ := hex_nice
  have hφ_envy : envy x.graph x.prefs φ ≤ k := hφ_envy_le.trans hφ₀_envy
  let U : Finset (Fin (M * t)) := Finset.univ.filter fun idx => φ (pAgent idx) = eHouse idx
  have hU_ge : k.choose 2 * t ≤ U.card := by
    let nonU : Finset (Fin x.numAgents) := Finset.univ \ (U.image pAgent)
    have hnonU_card : nonU.card = x.numAgents - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ pAgent.injective]
    have himg_dummy : nonU.image φ ⊆
        Finset.univ.filter (fun h : Fin x.numHouses => M * t ≤ h.val) := by
      intro h hh
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      let idx : Fin (M * t) := ⟨(φ a).val, Nat.lt_of_not_le hlt⟩
      have hidx_eq : φ a = eHouse idx := Fin.ext rfl
      have ha_eq : a = pAgent idx := hφ_nice idx a hidx_eq
      have hidx_in_U : idx ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [← ha_eq]
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨idx, hidx_in_U, ha_eq.symm⟩)
    have hdummy_card : (Finset.univ.filter fun h : Fin x.numHouses => M * t ≤ h.val).card =
        (M - k.choose 2) * t + N₀ := by
      have hpart : (Finset.univ.filter fun h : Fin x.numHouses => h.val < M * t).card +
          (Finset.univ.filter fun h : Fin x.numHouses => M * t ≤ h.val).card = x.numHouses := by
        rw [← Finset.card_union_of_disjoint]
        · have huniv : (Finset.univ.filter fun h : Fin x.numHouses => h.val < M * t) ∪
              (Finset.univ.filter fun h : Fin x.numHouses => M * t ≤ h.val) = Finset.univ := by
            ext h; simp [lt_or_ge]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_filter]; intro h _ h1 h2; omega
      have hlt_card : (Finset.univ.filter fun h : Fin x.numHouses => h.val < M * t).card =
          M * t := by
        trans (Finset.univ : Finset (Fin (M * t))).card
        · refine Finset.card_bij (fun (h : Fin x.numHouses) hh =>
            (⟨h.val, (Finset.mem_filter.mp hh).2⟩ : Fin (M * t))) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
            (fun idx _ => ⟨eHouse idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩, rfl⟩)
        · simp
      rw [hlt_card] at hpart
      change M * t + _ = M * t + ((M - k.choose 2) * t + N₀) at hpart
      omega
    have hle := Finset.card_le_card himg_dummy
    rw [Finset.card_image_of_injective _ hφ_inj, hnonU_card, hdummy_card] at hle
    change N₀ + M * t - U.card ≤ (M - k.choose 2) * t + N₀ at hle
    have hmul : (M - k.choose 2) * t = M * t - k.choose 2 * t := Nat.sub_mul M (k.choose 2) t
    have hle_mt : k.choose 2 * t ≤ M * t := Nat.mul_le_mul_right t hM'
    omega
  -- Project `U` to distinct canonical edges `E'`
  let edgeOf (idx : Fin (M * t)) : Fin N₀ × Fin N₀ :=
    E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)
  let E' : Finset (Fin N₀ × Fin N₀) := U.image edgeOf
  have hE'_sub : E' ⊆ E.toFinset := by
    intro e he
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp he
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hE'_card : k.choose 2 ≤ E'.card := by
    have hU_le : U.card ≤ E'.card * t := by
      have hsub : U ⊆ E'.biUnion fun e =>
          Finset.univ.filter (fun idx : Fin (M * t) => edgeOf idx = e) := by
        intro idx hidx
        exact Finset.mem_biUnion.mpr ⟨edgeOf idx, Finset.mem_image_of_mem _ hidx,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hfib : ∀ e ∈ E',
          (Finset.univ.filter (fun idx : Fin (M * t) => edgeOf idx = e)).card ≤ t := by
        intro e _
        trans (Finset.univ : Finset (Fin t)).card
        · refine Finset.card_le_card_of_injOn (fun idx => ⟨idx.val % t, Nat.mod_lt _ ht⟩)
            (fun _ _ => Finset.mem_univ _) ?_
          intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hget : edgeOf i₁ = edgeOf i₂ := hi₁.trans hi₂.symm
          have hr1 : i₁.val / t < M := (Nat.div_lt_iff_lt_mul ht).mpr i₁.isLt
          have hr2 : i₂.val / t < M := (Nat.div_lt_iff_lt_mul ht).mpr i₂.isLt
          have hdiv_fin : (⟨i₁.val / t, hr1⟩ : Fin M) = ⟨i₂.val / t, hr2⟩ :=
            (List.nodup_iff_injective_getElem.mp hE_nodup) hget
          have hdiv : i₁.val / t = i₂.val / t := Fin.mk.inj hdiv_fin
          have hmod : i₁.val % t = i₂.val % t := Fin.mk.inj heq
          have hd1 := Nat.div_add_mod i₁.val t
          have hd2 := Nat.div_add_mod i₂.val t
          exact Fin.ext (by nlinarith)
        · simp
      calc U.card ≤ (E'.biUnion fun e =>
              Finset.univ.filter (fun idx : Fin (M * t) => edgeOf idx = e)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ e ∈ E', (Finset.univ.filter (fun idx : Fin (M * t) => edgeOf idx = e)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E', t := Finset.sum_le_sum hfib
        _ = E'.card * t := by simp
    exact Nat.le_of_mul_le_mul_right (hU_ge.trans hU_le) ht
  have hinc_le : (Finset.univ.filter fun v : Fin N₀ => ∃ e ∈ E', e.1 = v ∨ e.2 = v).card ≤ k := by
    refine le_trans ?_ hφ_envy
    refine Finset.card_le_card_of_injOn
      (fun v : Fin N₀ => (⟨v.val, by change v.val < N₀ + M * t; omega⟩ : Fin x.numAgents)) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        isEnvious_iff] at hv ⊢
      obtain ⟨e, heE', hve⟩ := hv
      obtain ⟨idx, hidxU, rfl⟩ := Finset.mem_image.mp heE'
      have hφp : φ (pAgent idx) = eHouse idx := (Finset.mem_filter.mp hidxU).2
      let av : Fin x.numAgents := ⟨v.val, by change v.val < N₀ + M * t; omega⟩
      have hav_not_pref : φ av ∉ x.prefs av := by
        rw [hpref_C av v.isLt]
        rintro ⟨j, hj, _⟩
        have := hφ_nice j av hj
        have hv_eq : v.val = N₀ + j.val := congrArg Fin.val this
        omega
      refine ⟨hav_not_pref, pAgent idx, ?_, ?_⟩
      · rw [vcSplitInstance_adj_iff]
        refine ⟨fun heq => by
          have := congrArg Fin.val heq; change v.val = N₀ + idx.val at this; omega,
          Or.inl v.isLt⟩
      · rw [hφp, hpref_C av v.isLt]
        exact ⟨idx, rfl, hve.imp (congrArg Fin.val) (congrArg Fin.val)⟩
    · intro v₁ _ v₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
  exact exists_clique_of_edges_incident_le H hk E' hE'_sub hE'_card hinc_le

private theorem vcSplitInstance_forward {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) (hM : k.choose 2 ≤ (canonicalEdgeList H).length)
    (hex : ∃ S : Finset (Fin N₀), H.IsNClique k S) :
    (⟨vcSplitInstance H c k, k⟩ : OHAANDecisionInstance) ∈ OHAAN := by
  let x := vcSplitInstance H c k
  let E := canonicalEdgeList H
  let M := E.length
  let t := (N₀ + 1) ^ c
  have ht : 0 < t := Nat.pow_pos (Nat.succ_pos N₀)
  have hM' : k.choose 2 ≤ M := hM
  let pAgent : Fin (M * t) ↪ Fin x.numAgents :=
    ⟨fun idx => ⟨N₀ + idx.val, by change N₀ + idx.val < N₀ + M * t; omega⟩,
      fun i₁ i₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let eHouse : Fin (M * t) ↪ Fin x.numHouses :=
    ⟨fun idx => ⟨idx.val, by change idx.val < M * t + ((M - k.choose 2) * t + N₀); omega⟩,
      fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hpref_C : ∀ (a : Fin x.numAgents), a.val < N₀ → ∀ (h : Fin x.numHouses),
      h ∈ x.prefs a ↔ ∃ idx : Fin (M * t), h = eHouse idx ∧
        ((E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)).1.val = a.val ∨
         (E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)).2.val = a.val) := by
    intro a ha h
    rw [GHAInstance.mem_prefs_iff]
    change (if hh : h.val < M * t then
      if a.val < N₀ then
        decide ((E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh)).1.val = a.val ∨
          (E[h.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr hh)).2.val = a.val)
      else decide (a.val - N₀ = h.val) else false) = true ↔ _
    by_cases hh : h.val < M * t
    · simp only [hh, ↓reduceDIte, ha, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hdisj; exact ⟨⟨h.val, hh⟩, Fin.ext rfl, hdisj⟩
      · rintro ⟨idx, hidx, hdisj⟩
        have hv : idx.val = h.val := (congrArg Fin.val hidx).symm
        simpa [hv] using hdisj
    · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨idx, hidx, _⟩; exact hh (hidx ▸ idx.isLt)
  have hdummy_not_pref : ∀ (h : Fin x.numHouses), M * t ≤ h.val → ∀ a, h ∉ x.prefs a := by
    intro h hh a hp
    rw [GHAInstance.mem_prefs_iff] at hp
    change (if hh' : h.val < M * t then _ else false) = true at hp
    simp only [not_lt.mpr hh, ↓reduceDIte] at hp
    exact Bool.false_ne_true hp
  rcases hex with ⟨S, hcl, hS_card⟩
  let E_S : Finset (Fin M) := Finset.univ.filter fun r =>
    (E[r.val]'r.isLt).1 ∈ S ∧ (E[r.val]'r.isLt).2 ∈ S
  have hES_card : E_S.card = k.choose 2 := by
    have hE_nodup := nodup_canonicalEdgeList H
    have hint := (card_internal_edges_le_choose H S).2.mpr hcl
    rw [hS_card] at hint
    rw [← hint]
    refine Finset.card_bij (fun r _ => E[r.val]'r.isLt) ?_ ?_ ?_
    · intro r hr
      simp only [E_S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem r.isLt), hr⟩
    · intro r₁ _ r₂ _ heq
      exact (List.nodup_iff_injective_getElem.mp hE_nodup) heq
    · intro e he
      simp only [Finset.mem_filter, List.mem_toFinset] at he
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he.1
      exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
  let U : Finset (Fin (M * t)) := Finset.univ.filter fun idx =>
    (⟨idx.val / t, (Nat.div_lt_iff_lt_mul ht).mpr idx.isLt⟩ : Fin M) ∈ E_S
  have hU_card : U.card = k.choose 2 * t := by
    trans (E_S ×ˢ (Finset.univ : Finset (Fin t))).card
    · refine Finset.card_bij
        (fun (idx : Fin (M * t)) _ =>
          ((⟨idx.val / t, (Nat.div_lt_iff_lt_mul ht).mpr idx.isLt⟩ : Fin M),
           (⟨idx.val % t, Nat.mod_lt _ ht⟩ : Fin t))) ?_ ?_ ?_
      · intro idx hidx
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hidx).2, Finset.mem_univ _⟩
      · intro i₁ _ i₂ _ heq
        have h1 : i₁.val / t = i₂.val / t := Fin.mk.inj (Prod.mk.inj heq).1
        have h2 : i₁.val % t = i₂.val % t := Fin.mk.inj (Prod.mk.inj heq).2
        have hd1 := Nat.div_add_mod i₁.val t
        have hd2 := Nat.div_add_mod i₂.val t
        exact Fin.ext (by nlinarith)
      · intro p hp
        have hp1 : p.1 ∈ E_S := (Finset.mem_product.mp hp).1
        have hlt : p.1.val * t + p.2.val < M * t := by
          have h1 : (p.1.val + 1) * t ≤ M * t := Nat.mul_le_mul_right t p.1.isLt
          nlinarith [p.2.isLt]
        have hdiv : (p.1.val * t + p.2.val) / t = p.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
        have hmod : (p.1.val * t + p.2.val) % t = p.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        refine ⟨⟨p.1.val * t + p.2.val, hlt⟩, ?_, ?_⟩
        · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq_r : (⟨(p.1.val * t + p.2.val) / t,
              (Nat.div_lt_iff_lt_mul ht).mpr hlt⟩ : Fin M) = p.1 := Fin.ext hdiv
          rwa [heq_r]
        · exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    · simp [hES_card]
  let assignedA : Finset (Fin x.numAgents) := U.image pAgent
  let remA : Finset (Fin x.numAgents) := Finset.univ \ assignedA
  have hrem_card : remA.card = (M - k.choose 2) * t + N₀ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ pAgent.injective, hU_card]
    have hmul : (M - k.choose 2) * t = M * t - k.choose 2 * t := Nat.sub_mul M (k.choose 2) t
    have hle_mt : k.choose 2 * t ≤ M * t := Nat.mul_le_mul_right t hM'
    change N₀ + M * t - k.choose 2 * t = (M - k.choose 2) * t + N₀
    omega
  let eRem : remA ≃ Fin ((M - k.choose 2) * t + N₀) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card]))
  let dummyH : Fin ((M - k.choose 2) * t + N₀) ↪ Fin x.numHouses :=
    ⟨fun i => ⟨M * t + i.val, by change M * t + i.val < M * t + ((M - k.choose 2) * t + N₀); omega⟩,
      fun i₁ i₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let φ : Fin x.numAgents → Fin x.numHouses := fun a =>
    if ha : a ∈ assignedA then
      eHouse ⟨a.val - N₀, by
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp ha
        change N₀ + idx.val - N₀ < M * t; omega⟩
    else dummyH (eRem ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩)
  have hφ_inj : IsAllocation φ := by
    intro a₁ a₂ heq
    by_cases h1 : a₁ ∈ assignedA <;> by_cases h2 : a₂ ∈ assignedA
    · simp only [φ, h1, h2, ↓reduceDIte] at heq
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hval := congrArg Fin.val (eHouse.injective heq)
      change N₀ + i₁.val - N₀ = N₀ + i₂.val - N₀ at hval
      exact congrArg pAgent (Fin.ext (by omega))
    · simp only [φ, h1, h2, ↓reduceDIte] at heq
      have hval : (a₁.val - N₀) = M * t + (eRem ⟨a₂, _⟩).val := congrArg Fin.val heq
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      change N₀ + i₁.val - N₀ = _ at hval; omega
    · simp only [φ, h1, h2, ↓reduceDIte] at heq
      have hval : M * t + (eRem ⟨a₁, _⟩).val = a₂.val - N₀ := congrArg Fin.val heq
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
      change _ = N₀ + i₂.val - N₀ at hval; omega
    · simp only [φ, h1, h2, ↓reduceDIte] at heq
      have := eRem.injective (dummyH.injective heq)
      exact congrArg Subtype.val this
  refine ⟨φ, hφ_inj, ?_⟩
  have hsub : (Finset.univ.filter fun a : Fin x.numAgents => IsEnvious x.graph x.prefs φ a) ⊆
      S.image (fun v : Fin N₀ =>
        (⟨v.val, by change v.val < N₀ + M * t; omega⟩ : Fin x.numAgents)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at ha
    obtain ⟨_, a', hadj, ha'_pref⟩ := ha
    have ha'_in : a' ∈ assignedA := by
      by_contra hnot
      have hφa' : φ a' = dummyH (eRem ⟨a', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩) := by
        simp only [φ, hnot, ↓reduceDIte]
      rw [hφa'] at ha'_pref
      exact hdummy_not_pref _ (by change M * t ≤ M * t + _; omega) a ha'_pref
    obtain ⟨idx, hidxU, rfl⟩ := Finset.mem_image.mp ha'_in
    have haC : a.val < N₀ := by
      rw [vcSplitInstance_adj_iff] at hadj
      rcases hadj.2 with h1 | h2
      · exact h1
      · change N₀ + idx.val < N₀ at h2; omega
    have hφp : φ (pAgent idx) = eHouse idx := by
      simp only [φ, ha'_in, ↓reduceDIte]
      exact congrArg eHouse (Fin.ext (by change N₀ + idx.val - N₀ = idx.val; omega))
    rw [hφp, hpref_C a haC] at ha'_pref
    obtain ⟨idx', hidx_eq, hdisj⟩ := ha'_pref
    have hidx'_eq : idx' = idx := (eHouse.injective hidx_eq).symm
    rw [hidx'_eq] at hdisj
    have hrS : (⟨idx.val / t, (Nat.div_lt_iff_lt_mul ht).mpr idx.isLt⟩ : Fin M) ∈ E_S :=
      (Finset.mem_filter.mp hidxU).2
    have hboth := (Finset.mem_filter.mp hrS).2
    refine Finset.mem_image.mpr ⟨⟨a.val, haC⟩, ?_, Fin.ext rfl⟩
    rcases hdisj with h1 | h2
    · have : (⟨a.val, haC⟩ : Fin N₀) =
          (E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)).1 := Fin.ext h1.symm
      rw [this]; exact hboth.1
    · have : (⟨a.val, haC⟩ : Fin N₀) =
          (E[idx.val / t]'((Nat.div_lt_iff_lt_mul ht).mpr idx.isLt)).2 := Fin.ext h2.symm
      rw [this]; exact hboth.2
  calc envy x.graph x.prefs φ
      ≤ (S.image fun v : Fin N₀ =>
          (⟨v.val, by change v.val < N₀ + M * t; omega⟩ : Fin x.numAgents)).card :=
        Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = k := hS_card

/-- **Correctness of the reduction in Theorem 9 (`thm:vc-split`, `vc.tex:192`)**:
For `2 ≤ k` and `k.choose 2 ≤ M`, `⟨vcSplitInstance H c k, k⟩ ∈ OHAAN ↔ ∃ S, H.IsNClique k S`. -/
theorem vcSplitInstance_mem_OHAAN_iff {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) (hk : 2 ≤ k) (hM : k.choose 2 ≤ (canonicalEdgeList H).length) :
    (⟨vcSplitInstance H c k, k⟩ : OHAANDecisionInstance) ∈ OHAAN ↔
      ∃ S : Finset (Fin N₀), H.IsNClique k S :=
  ⟨vcSplitInstance_reverse H c k hk hM, vcSplitInstance_forward H c k hM⟩

/-! ## Trivial YES/NO Instances and Polynomial-Time Reduction for Theorem 9 -/

/-- Fixed YES-instance for Theorem 9 (`n = 1, m = 1`, empty graph, target `0`). -/
@[expose] def trivialYesVcSplit : OHAANDecisionInstance :=
  ⟨{ numAgents := 1
     numHouses := 1
     adj := fun _ _ => false
     adj_symm := fun _ _ => rfl
     adj_loopless := fun _ => rfl
     pref := fun _ _ => false }, 0⟩

private theorem trivialYesVcSplit_mem : trivialYesVcSplit ∈ OHAAN := by
  refine ⟨fun a => ⟨a.val, a.isLt⟩, fun _ _ h => Fin.ext (Fin.mk.inj h), ?_⟩
  have h0 : envy trivialYesVcSplit.inst.graph trivialYesVcSplit.inst.prefs
      (fun a => ⟨a.val, a.isLt⟩) = 0 := by
    rw [envy_eq_card]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ h
    rw [isEnvious_iff] at h
    obtain ⟨_, a', hadj, _⟩ := h
    exact Bool.false_ne_true hadj
  omega

private theorem trivialYesVcSplit_prop {ε : ℝ} (_hε0 : 0 < ε) :
    IsSplitGraph trivialYesVcSplit.inst.graph ∧
      (∀ K : Finset (Fin trivialYesVcSplit.inst.numAgents),
        trivialYesVcSplit.inst.graph.IsClique (K : Set (Fin trivialYesVcSplit.inst.numAgents)) →
        (K.card : ℝ) ≤ (trivialYesVcSplit.inst.numAgents : ℝ) ^ ε) ∧
      ∀ h : Fin trivialYesVcSplit.inst.numHouses,
        (Finset.univ.filter fun a => h ∈ trivialYesVcSplit.inst.prefs a).card ≤ 3 := by
  refine ⟨⟨Finset.univ, ∅, by simp, by simp, ?_, by simp⟩, ?_, ?_⟩
  · intro u _ v _ huv
    have hu : u.val < 1 := u.isLt
    have hv : v.val < 1 := v.isLt
    exact absurd (Fin.ext (by omega)) huv
  · intro K _
    have hK : K.card ≤ 1 := by
      calc K.card ≤ (Finset.univ : Finset (Fin 1)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 1 := by simp
    change (K.card : ℝ) ≤ ((1 : ℕ) : ℝ) ^ ε
    rw [Nat.cast_one, Real.one_rpow]
    exact_mod_cast hK
  · intro h
    have : (Finset.univ.filter fun a => h ∈ trivialYesVcSplit.inst.prefs a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hp
      rw [GHAInstance.mem_prefs_iff] at hp
      exact Bool.false_ne_true hp
    rw [this]; simp

/-- Fixed NO-instance for Theorem 9: star `K_{1, 2 ^ c}` (`n = 2 ^ c + 1 = m`), where house `0`
is preferred by center `0` and leaf `1`, and target envy is `0`. -/
@[expose] def trivialNoVcSplit (c : ℕ) : OHAANDecisionInstance :=
  ⟨{ numAgents := 2 ^ c + 1
     numHouses := 2 ^ c + 1
     adj := fun u v => decide (u ≠ v) && (decide (u.val = 0) || decide (v.val = 0))
     adj_symm := fun u v => by
       by_cases huv : u = v
       · subst huv; simp
       · simp [huv, Ne.symm huv, Bool.or_comm]
     adj_loopless := fun u => by simp
     pref := fun a h => decide (h.val = 0) && decide (a.val < 2) }, 0⟩

private theorem trivialNoVcSplit_not_mem (c : ℕ) : trivialNoVcSplit c ∉ OHAAN := by
  rintro ⟨φ, hφ_inj, hφ_envy⟩
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  let a0 : Fin (trivialNoVcSplit c).inst.numAgents := ⟨0, by change 0 < 2 ^ c + 1; omega⟩
  let a1 : Fin (trivialNoVcSplit c).inst.numAgents := ⟨1, by change 1 < 2 ^ c + 1; omega⟩
  let h0 : Fin (trivialNoVcSplit c).inst.numHouses := ⟨0, by change 0 < 2 ^ c + 1; omega⟩
  have hsurj : Function.Surjective φ := Finite.surjective_of_injective hφ_inj
  obtain ⟨u, hu⟩ := hsurj h0
  have hpos : 0 < envy (trivialNoVcSplit c).inst.graph (trivialNoVcSplit c).inst.prefs φ := by
    rw [envy_eq_card]
    rw [Finset.card_pos]
    by_cases hu0 : u = a0
    · refine ⟨a1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isEnvious_iff _ _ _ _).mpr ?_⟩⟩
      refine ⟨?_, a0, ?_, ?_⟩
      · intro hp
        rw [GHAInstance.mem_prefs_iff] at hp
        have h0val : (φ a1).val = 0 := by
          change (decide ((φ a1).val = 0) && decide (1 < 2)) = true at hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
        have heq : φ a1 = φ a0 := by rw [← hu0, hu]; exact Fin.ext h0val
        exact absurd (congrArg Fin.val (hφ_inj heq)) (by change 1 ≠ 0; omega)
      · change (decide (a1 ≠ a0) && (decide (1 = 0) || decide (0 = 0))) = true
        simp [a1, a0]
      · rw [← hu0, hu, GHAInstance.mem_prefs_iff]
        change (decide (0 = 0) && decide (1 < 2)) = true; simp
    · refine ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isEnvious_iff _ _ _ _).mpr ?_⟩⟩
      refine ⟨?_, u, ?_, ?_⟩
      · intro hp
        rw [GHAInstance.mem_prefs_iff] at hp
        have h0val : (φ a0).val = 0 := by
          change (decide ((φ a0).val = 0) && decide (0 < 2)) = true at hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
        have heq : φ a0 = φ u := by rw [hu]; exact Fin.ext h0val
        exact hu0 (hφ_inj heq).symm
      · change (decide (a0 ≠ u) && (decide (0 = 0) || decide (u.val = 0))) = true
        simp [Ne.symm hu0]
      · rw [hu, GHAInstance.mem_prefs_iff]
        change (decide (0 = 0) && decide (0 < 2)) = true; simp
  change envy _ _ _ ≤ 0 at hφ_envy
  omega

private theorem trivialNoVcSplit_prop {ε : ℝ} (hε0 : 0 < ε) :
    let x := (trivialNoVcSplit ⌈1 / ε⌉₊).inst
    IsSplitGraph x.graph ∧
      (∀ K : Finset (Fin x.numAgents), x.graph.IsClique (K : Set (Fin x.numAgents)) →
        (K.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε) ∧
      ∀ h : Fin x.numHouses, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 3 := by
  intro x
  let c := ⌈1 / ε⌉₊
  let C : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val = 0
  let I : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val ≠ 0
  have hdisj : Disjoint C I := by rw [Finset.disjoint_filter]; intro u _ h1 h2; exact h2 h1
  have huniv : C ∪ I = Finset.univ := by
    ext u
    simp only [C, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eq_or_ne u.val 0
  have hC : x.graph.IsClique (C : Set (Fin x.numAgents)) := by
    intro u hu v hv huv
    have hu0 : u.val = 0 := (Finset.mem_filter.mp hu).2
    have hv0 : v.val = 0 := (Finset.mem_filter.mp hv).2
    exact absurd (Fin.ext (hu0.trans hv0.symm)) huv
  have hI : x.graph.IsIndepSet (I : Set (Fin x.numAgents)) := by
    intro u hu v hv _ hadj
    have hu0 : u.val ≠ 0 := (Finset.mem_filter.mp hu).2
    have hv0 : v.val ≠ 0 := (Finset.mem_filter.mp hv).2
    change (decide (u ≠ v) && (decide (u.val = 0) || decide (v.val = 0))) = true at hadj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj
    tauto
  have hC_card : C.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    exact Fin.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  refine ⟨⟨C, I, hdisj, huniv, hC, hI⟩, ?_, ?_⟩
  · intro K hK
    have hK_le : K.card ≤ 2 := (card_clique_le_of_split hdisj huniv hI hK).trans (by omega)
    have h2 : 2 ^ c ≤ x.numAgents := by change 2 ^ c ≤ 2 ^ c + 1; omega
    have hrpow : ((2 : ℕ) : ℝ) ≤ (x.numAgents : ℝ) ^ ε :=
      nat_le_rpow_of_pow_le hε0 2 x.numAgents h2
    exact (by exact_mod_cast hK_le : (K.card : ℝ) ≤ ((2 : ℕ) : ℝ)).trans hrpow
  · intro h
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    let a0 : Fin x.numAgents := ⟨0, by change 0 < 2 ^ c + 1; omega⟩
    let a1 : Fin x.numAgents := ⟨1, by change 1 < 2 ^ c + 1; omega⟩
    have hsub : (Finset.univ.filter fun a => h ∈ x.prefs a) ⊆ ({a0, a1} : Finset _) := by
      intro a ha
      have hp := (GHAInstance.mem_prefs_iff x a h).mp (Finset.mem_filter.mp ha).2
      change (decide (h.val = 0) && decide (a.val < 2)) = true at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases ha0 : a.val = 0
      · left; exact Fin.ext ha0
      · right; exact Fin.ext (by change a.val = 1; omega)
    have h2 : ({a0, a1} : Finset (Fin x.numAgents)).card ≤ 2 := by
      calc ({a0, a1} : Finset _).card ≤ ({a1} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    exact (Finset.card_le_card hsub).trans (h2.trans (by omega))

/-- The total reduction `CliqueInstance → OHAANDecisionInstance` for Theorem 9. -/
@[expose] def cliqueToVcSplit (c : ℕ) (x : CliqueInstance) : OHAANDecisionInstance :=
  let H := graphOnFin x.graph
  let N₀ := x.graph.distinctVertices.length
  let M := (canonicalEdgeList H).length
  if x.m = 0 then trivialYesVcSplit
  else if x.m = 1 then
    if 1 ≤ N₀ then trivialYesVcSplit else trivialNoVcSplit c
  else if x.m.choose 2 ≤ M then
    ⟨vcSplitInstance H c x.m, x.m⟩
  else trivialNoVcSplit c

private def cliqueToVcSplitRaw (c : ℕ) (x : CliqueInstance) : GHAInstance.RawGHA × ℕ :=
  let vs := x.graph.distinctVertices
  let N₀ := vs.length
  let E : List (ℕ × ℕ) :=
    (List.range N₀).flatMap fun u =>
      ((List.range N₀).filter fun v =>
        decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v => (u, v)
  let M := E.length
  let t := (N₀ + 1) ^ c
  if decide (x.m = 0) then (trivialYesVcSplit.inst.toRaw, 0)
  else if decide (x.m = 1) then
    if decide (1 ≤ N₀) then (trivialYesVcSplit.inst.toRaw, 0)
    else ((trivialNoVcSplit c).inst.toRaw, 0)
  else if decide (x.m * (x.m - 1) / 2 ≤ M) then
    let ch := min (x.m * (x.m - 1) / 2) M
    let n := N₀ + M * t
    let m := M * t + ((M - ch) * t + N₀)
    let adjB : List Bool :=
      (List.range n).flatMap fun u =>
        (List.range n).map fun v =>
          decide (u ≠ v) && (decide (u < N₀) || decide (v < N₀))
    let prefB : List Bool :=
      (List.range n).flatMap fun a =>
        (List.range m).map fun h =>
          if decide (h < M * t) then
            if decide (a < N₀) then
              let e := E.getD (h / t) (0, 0)
              decide (e.1 = a) || decide (e.2 = a)
            else decide (a - N₀ = h)
          else false
    (((n, m), (adjB, prefB)), x.m)
  else ((trivialNoVcSplit c).inst.toRaw, 0)

private theorem cliqueToVcSplitRaw_eq (c : ℕ) (x : CliqueInstance) :
    cliqueToVcSplitRaw c x =
      ((cliqueToVcSplit c x).inst.toRaw, (cliqueToVcSplit c x).target) := by
  have hE_eq :
      ((List.range x.graph.distinctVertices.length).flatMap fun u =>
        ((List.range x.graph.distinctVertices.length).filter fun v =>
          decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)).map fun v => (u, v)) =
      (canonicalEdgeList (graphOnFin x.graph)).map fun p => (p.1.val, p.2.val) := by
    rw [canonicalEdgeList_eq]
    rw [range_eq_map_finRange', List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun u _ => ?_
    rw [List.filter_map, List.map_map, List.map_map]
    congr 1
    refine List.filter_congr fun v _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ u.isLt,
      List.getD_eq_getElem _ _ v.isLt, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  have hM_eq : ((List.range x.graph.distinctVertices.length).flatMap fun u =>
      ((List.range x.graph.distinctVertices.length).filter fun v =>
        decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).map fun v => (u, v)).length =
      (canonicalEdgeList (graphOnFin x.graph)).length := by
    rw [hE_eq, List.length_map]
  unfold cliqueToVcSplitRaw cliqueToVcSplit
  dsimp only
  simp only [Nat.choose_two_right, decide_eq_true_eq]
  rw [hM_eq]
  split_ifs with h0 h1 h1N hch
  · rfl
  · rfl
  · rfl
  · have hmin : min (x.m * (x.m - 1) / 2) (canonicalEdgeList (graphOnFin x.graph)).length =
        x.m * (x.m - 1) / 2 := Nat.min_eq_left hch
    rw [hmin]
    simp only [Prod.mk.injEq, GHAInstance.toRaw_eq, vcSplitInstance, Nat.choose_two_right,
      true_and, and_true]
    refine ⟨?_, ?_⟩
    · rw [GHAInstance.adjBits_eq]
      dsimp only [vcSplitInstance]
      rw [range_eq_map_finRange', List.flatMap_map]
      refine List.flatMap_congr fun u _ => ?_
      rw [List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_apply, ne_eq, Fin.ext_iff]
    · rw [GHAInstance.prefBits_eq]
      dsimp only [vcSplitInstance]
      rw [hE_eq, range_eq_map_finRange', range_eq_map_finRange', List.flatMap_map]
      refine List.flatMap_congr fun a _ => ?_
      rw [← Nat.choose_two_right, List.map_map]
      refine List.map_congr_left fun h _ => ?_
      simp only [Function.comp_apply]
      have ht : 0 < (x.graph.distinctVertices.length + 1) ^ c :=
        Nat.pow_pos (Nat.succ_pos _)
      by_cases hh : h.val < (canonicalEdgeList (graphOnFin x.graph)).length *
          (x.graph.distinctVertices.length + 1) ^ c
      · simp only [hh, ↓reduceIte, ↓reduceDIte]
        by_cases ha : a.val < x.graph.distinctVertices.length
        · simp only [ha, ↓reduceIte]
          have hr : h.val / (x.graph.distinctVertices.length + 1) ^ c <
              (canonicalEdgeList (graphOnFin x.graph)).length :=
            (Nat.div_lt_iff_lt_mul ht).mpr hh
          have hget : ((canonicalEdgeList (graphOnFin x.graph)).map
              fun p => (p.1.val, p.2.val)).getD
                (h.val / (x.graph.distinctVertices.length + 1) ^ c) (0, 0) =
              (((canonicalEdgeList (graphOnFin x.graph))[
                h.val / (x.graph.distinctVertices.length + 1) ^ c]'hr).1.val,
               ((canonicalEdgeList (graphOnFin x.graph))[
                h.val / (x.graph.distinctVertices.length + 1) ^ c]'hr).2.val) := by
            rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
          rw [hget]
          simp only [Bool.decide_or]
        · simp only [ha, ↓reduceIte]
      · simp only [hh, ↓reduceIte, ↓reduceDIte]
  · rfl

private theorem computableInPolyTime_cliqueToVcSplit (c : ℕ) :
    ComputableInPolyTime (cliqueToVcSplit c) encCliqueInstance encOHAANDecision := by
  have hraw : ComputableInPolyTime (cliqueToVcSplitRaw c) encCliqueInstance
      (encPair GHAInstance.encRawGHA encNat) := by
    let edgeListFn : CliqueInstance → List (ℕ × ℕ) := fun x =>
      let vs := x.graph.distinctVertices
      let N₀ := vs.length
      (List.range N₀).flatMap fun u =>
        ((List.range N₀).filter fun v =>
          decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v => (u, v)
    have hE_poly : ComputableInPolyTime edgeListFn encCliqueInstance
        (encList (encPair encUnary encUnary)) := by
      have hvs : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
          encCliqueInstance (encList encNat) := by fun_prop
      have hN₀ : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
          encCliqueInstance encUnary := (ComputableInPolyTime.length_list encNat).comp hvs
      have hrow : ComputableInPolyTime (fun p : CliqueInstance × ℕ =>
          ((List.range p.1.graph.distinctVertices.length).filter fun v =>
            decide (p.2 < v) &&
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                (p.1.graph.distinctVertices.getD v 0)).map fun v => (p.2, v))
          (encPair encCliqueInstance encUnary) (encList (encPair encUnary encUnary)) := by
        have hr : ComputableInPolyTime
            (fun p : CliqueInstance × ℕ => List.range p.1.graph.distinctVertices.length)
            (encPair encCliqueInstance encUnary) (encList encUnary) :=
          ComputableInPolyTime.range.comp
            (hN₀.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
        have hfilt : ComputableInPolyTime (fun p : CliqueInstance × ℕ =>
            (List.range p.1.graph.distinctVertices.length).filter fun v =>
              decide (p.2 < v) &&
                p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                  (p.1.graph.distinctVertices.getD v 0))
            (encPair encCliqueInstance encUnary) (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput hr
            (test := fun (p : CliqueInstance × ℕ) (v : ℕ) =>
              decide (p.2 < v) &&
                p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                  (p.1.graph.distinctVertices.getD v 0)) ?_
          let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
          have hq_x : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1)
              encQ encCliqueInstance :=
            (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
              (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
          have hq_g : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1.graph)
              encQ encGraph := by fun_prop
          have hq_vs := hvs.comp hq_x
          have hq_u : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
              encQ encUnary :=
            (ComputableInPolyTime.snd encCliqueInstance encUnary).comp
              (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
          have hq_v : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
              encQ encUnary :=
            ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary
          have hq_vu := ComputableInPolyTime.listGetDWithInput hq_vs hq_u 0
          have hq_vv := ComputableInPolyTime.listGetDWithInput hq_vs hq_v 0
          have hadj := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hq_g hq_vu hq_vv
          exact ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.unary_lt.comp (hq_u.prod hq_v)) hadj
        refine ComputableInPolyTime.mapWithInput hfilt ?_
        exact ((ComputableInPolyTime.snd encCliqueInstance encUnary).comp
          (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)).prod
          (ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary)
      exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN₀) hrow
    have hN₀ : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
        encCliqueInstance encUnary := by fun_prop
    have hM_u : ComputableInPolyTime (fun x : CliqueInstance => (edgeListFn x).length)
        encCliqueInstance encUnary :=
      (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE_poly
    have ht_u : ComputableInPolyTime
        (fun x : CliqueInstance => (x.graph.distinctVertices.length + 1) ^ c)
        encCliqueInstance encUnary :=
      (computableInPolyTime_unary_pow_const c).comp
        (ComputableInPolyTime.unary_add.comp
          (hN₀.prod (ComputableInPolyTime.const 1)))
    have hMt_u : ComputableInPolyTime
        (fun x : CliqueInstance =>
          (edgeListFn x).length * (x.graph.distinctVertices.length + 1) ^ c)
        encCliqueInstance encUnary :=
      ComputableInPolyTime.unary_mul.comp (hM_u.prod ht_u)
    have hn_u : ComputableInPolyTime
        (fun x : CliqueInstance =>
          x.graph.distinctVertices.length +
            (edgeListFn x).length * (x.graph.distinctVertices.length + 1) ^ c)
        encCliqueInstance encUnary :=
      ComputableInPolyTime.unary_add.comp (hN₀.prod hMt_u)
    have hch_bin : ComputableInPolyTime (fun x : CliqueInstance => x.m * (x.m - 1) / 2)
        encCliqueInstance encNat := by fun_prop
    have hch_u : ComputableInPolyTime
        (fun x : CliqueInstance => min (x.m * (x.m - 1) / 2) (edgeListFn x).length)
        encCliqueInstance encUnary := by
      have h := ComputableInPolyTime.binary_min_unary.comp (hM_u.prod hch_bin)
      convert h using 1; funext x; exact Nat.min_comm _ _
    have hm_u : ComputableInPolyTime
        (fun x : CliqueInstance =>
          (edgeListFn x).length * (x.graph.distinctVertices.length + 1) ^ c +
            (((edgeListFn x).length - min (x.m * (x.m - 1) / 2) (edgeListFn x).length) *
              (x.graph.distinctVertices.length + 1) ^ c + x.graph.distinctVertices.length))
        encCliqueInstance encUnary :=
      ComputableInPolyTime.unary_add.comp
        (hMt_u.prod
          (ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_mul.comp
              ((ComputableInPolyTime.unary_sub.comp (hM_u.prod hch_u)).prod ht_u)).prod hN₀)))
    have hmain : ComputableInPolyTime (fun x : CliqueInstance =>
        let N₀ := x.graph.distinctVertices.length
        let E := edgeListFn x
        let M := E.length
        let t := (N₀ + 1) ^ c
        let ch := min (x.m * (x.m - 1) / 2) M
        let n := N₀ + M * t
        let m := M * t + ((M - ch) * t + N₀)
        let adjB := (List.range n).flatMap fun u =>
          (List.range n).map fun v =>
            decide (u ≠ v) && (decide (u < N₀) || decide (v < N₀))
        let prefB := (List.range n).flatMap fun a =>
          (List.range m).map fun h =>
            if decide (h < M * t) then
              if decide (a < N₀) then
                let e := E.getD (h / t) (0, 0)
                decide (e.1 = a) || decide (e.2 = a)
              else decide (a - N₀ = h)
            else false
        (((n, m), (adjB, prefB)), x.m))
        encCliqueInstance (encPair GHAInstance.encRawGHA encNat) := by
      have hadjB : ComputableInPolyTime (fun x : CliqueInstance =>
          let N₀ := x.graph.distinctVertices.length
          let n := N₀ + (edgeListFn x).length * (N₀ + 1) ^ c
          (List.range n).flatMap fun u =>
            (List.range n).map fun v =>
              decide (u ≠ v) && (decide (u < N₀) || decide (v < N₀)))
          encCliqueInstance encBits := by
        have hlist : ComputableInPolyTime (fun x : CliqueInstance =>
            let N₀ := x.graph.distinctVertices.length
            let n := N₀ + (edgeListFn x).length * (N₀ + 1) ^ c
            (List.range n).flatMap fun u =>
              (List.range n).map fun v =>
                decide (u ≠ v) && (decide (u < N₀) || decide (v < N₀)))
            encCliqueInstance (encList encBool) := by
          have hrow : ComputableInPolyTime (fun p : CliqueInstance × ℕ =>
              (List.range (p.1.graph.distinctVertices.length +
                (edgeListFn p.1).length * (p.1.graph.distinctVertices.length + 1) ^ c)).map fun v =>
                decide (p.2 ≠ v) &&
                  (decide (p.2 < p.1.graph.distinctVertices.length) ||
                   decide (v < p.1.graph.distinctVertices.length)))
              (encPair encCliqueInstance encUnary) (encList encBool) := by
            have hr := ComputableInPolyTime.range.comp
              (hn_u.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
            refine ComputableInPolyTime.mapWithInput hr ?_
            let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
            have hq_x : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1)
                encQ encCliqueInstance :=
              (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
                (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
            have hq_u : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
                encQ encUnary :=
              (ComputableInPolyTime.snd encCliqueInstance encUnary).comp
                (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
            have hq_v : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
                encQ encUnary :=
              ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary
            have hq_N₀ := hN₀.comp hq_x
            have hne : ComputableInPolyTime
                (fun q : (CliqueInstance × ℕ) × ℕ => decide (q.1.2 ≠ q.2)) encQ encBool := by
              have h := ComputableInPolyTime.bool_not.comp
                (ComputableInPolyTime.unary_beq hq_u hq_v)
              convert h using 1
              funext q; rw [Bool.eq_iff_iff]; simp
            exact ComputableInPolyTime.bool_and' hne
              (ComputableInPolyTime.bool_or'
                (ComputableInPolyTime.unary_lt.comp (hq_u.prod hq_N₀))
                (ComputableInPolyTime.unary_lt.comp (hq_v.prod hq_N₀)))
          exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn_u) hrow
        exact (bits_encList_polyTime encBool).2.comp hlist
      have hprefB : ComputableInPolyTime (fun x : CliqueInstance =>
          let N₀ := x.graph.distinctVertices.length
          let E := edgeListFn x
          let M := E.length
          let t := (N₀ + 1) ^ c
          let ch := min (x.m * (x.m - 1) / 2) M
          let n := N₀ + M * t
          let m := M * t + ((M - ch) * t + N₀)
          (List.range n).flatMap fun a =>
            (List.range m).map fun h =>
              if decide (h < M * t) then
                if decide (a < N₀) then
                  let e := E.getD (h / t) (0, 0)
                  decide (e.1 = a) || decide (e.2 = a)
                else decide (a - N₀ = h)
              else false)
          encCliqueInstance encBits := by
        have hlist : ComputableInPolyTime (fun x : CliqueInstance =>
            let N₀ := x.graph.distinctVertices.length
            let E := edgeListFn x
            let M := E.length
            let t := (N₀ + 1) ^ c
            let ch := min (x.m * (x.m - 1) / 2) M
            let n := N₀ + M * t
            let m := M * t + ((M - ch) * t + N₀)
            (List.range n).flatMap fun a =>
              (List.range m).map fun h =>
                if decide (h < M * t) then
                  if decide (a < N₀) then
                    let e := E.getD (h / t) (0, 0)
                    decide (e.1 = a) || decide (e.2 = a)
                  else decide (a - N₀ = h)
                else false)
            encCliqueInstance (encList encBool) := by
          have hrow : ComputableInPolyTime (fun p : CliqueInstance × ℕ =>
              (List.range ((edgeListFn p.1).length * (p.1.graph.distinctVertices.length + 1) ^ c +
                (((edgeListFn p.1).length -
                    min (p.1.m * (p.1.m - 1) / 2) (edgeListFn p.1).length) *
                  (p.1.graph.distinctVertices.length + 1) ^ c +
                  p.1.graph.distinctVertices.length))).map fun h =>
                if decide (h < (edgeListFn p.1).length *
                    (p.1.graph.distinctVertices.length + 1) ^ c) then
                  if decide (p.2 < p.1.graph.distinctVertices.length) then
                    let e := (edgeListFn p.1).getD
                      (h / (p.1.graph.distinctVertices.length + 1) ^ c) (0, 0)
                    decide (e.1 = p.2) || decide (e.2 = p.2)
                  else decide (p.2 - p.1.graph.distinctVertices.length = h)
                else false)
              (encPair encCliqueInstance encUnary) (encList encBool) := by
            have hr := ComputableInPolyTime.range.comp
              (hm_u.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
            refine ComputableInPolyTime.mapWithInput hr ?_
            let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
            have hq_x : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1)
                encQ encCliqueInstance :=
              (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
                (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
            have hq_a : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
                encQ encUnary :=
              (ComputableInPolyTime.snd encCliqueInstance encUnary).comp
                (ComputableInPolyTime.fst (encPair encCliqueInstance encUnary) encUnary)
            have hq_h : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
                encQ encUnary :=
              ComputableInPolyTime.snd (encPair encCliqueInstance encUnary) encUnary
            have hq_N₀ := hN₀.comp hq_x
            have hq_t := ht_u.comp hq_x
            have hq_Mt := hMt_u.comp hq_x
            have hq_E := hE_poly.comp hq_x
            have hq_div := computableInPolyTime_unary_div.comp (hq_h.prod hq_t)
            have hq_e := ComputableInPolyTime.listGetDWithInput hq_E hq_div (0, 0)
            have hq_e1 := (ComputableInPolyTime.fst encUnary encUnary).comp hq_e
            have hq_e2 := (ComputableInPolyTime.snd encUnary encUnary).comp hq_e
            have hc1 := ComputableInPolyTime.unary_lt.comp (hq_h.prod hq_Mt)
            have hc2 := ComputableInPolyTime.unary_lt.comp (hq_a.prod hq_N₀)
            have hb1 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
                decide (((edgeListFn q.1.1).getD
                  (q.2 / (q.1.1.graph.distinctVertices.length + 1) ^ c) (0, 0)).1 = q.1.2) ||
                decide (((edgeListFn q.1.1).getD
                  (q.2 / (q.1.1.graph.distinctVertices.length + 1) ^ c) (0, 0)).2 = q.1.2))
                encQ encBool := by
              have h := ComputableInPolyTime.bool_or'
                (ComputableInPolyTime.unary_beq hq_e1 hq_a)
                (ComputableInPolyTime.unary_beq hq_e2 hq_a)
              convert h using 1
              funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
            have hb2 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
                decide (q.1.2 - q.1.1.graph.distinctVertices.length = q.2))
                encQ encBool := by
              have h := ComputableInPolyTime.unary_beq
                (ComputableInPolyTime.unary_sub.comp (hq_a.prod hq_N₀)) hq_h
              convert h using 1
              funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
            exact hc1.ite (hc2.ite hb1 hb2) (ComputableInPolyTime.const false)
          exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn_u) hrow
        exact (bits_encList_polyTime encBool).2.comp hlist
      have htgt : ComputableInPolyTime (fun x : CliqueInstance => x.m)
          encCliqueInstance encNat := by fun_prop
      exact ((hn_u.prod hm_u).prod (hadjB.prod hprefB)).prod htgt
    unfold cliqueToVcSplitRaw
    have hcond0 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 0))
        encCliqueInstance encBool := by fun_prop
    have hcond1 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 1))
        encCliqueInstance encBool := by fun_prop
    have hcond1N : ComputableInPolyTime
        (fun x : CliqueInstance => decide (1 ≤ x.graph.distinctVertices.length))
        encCliqueInstance encBool := by fun_prop
    have hM_bin : ComputableInPolyTime (fun x : CliqueInstance => (edgeListFn x).length)
        encCliqueInstance encNat :=
      (ComputableInPolyTime.length_list_binary (encPair encUnary encUnary)).comp hE_poly
    have hcondCh : ComputableInPolyTime
        (fun x : CliqueInstance => decide (x.m * (x.m - 1) / 2 ≤ (edgeListFn x).length))
        encCliqueInstance encBool :=
      ComputableInPolyTime.binary_le.comp (hch_bin.prod hM_bin)
    exact hcond0.ite (ComputableInPolyTime.const _)
      (hcond1.ite (hcond1N.ite (ComputableInPolyTime.const _) (ComputableInPolyTime.const _))
        (hcondCh.ite hmain (ComputableInPolyTime.const _)))
  exact computableInPolyTime_of_enc_eq hraw fun x => by
    rw [cliqueToVcSplitRaw_eq]
    rfl

/-! ## Theorem 9 (`thm:vc-split`, `vc.tex:192`) -/

/-- **Theorem 9 (`thm:vc-split`, `vc.tex:192`)**: For any constant `ε ∈ (0, 1)`, **OHAAN** is
`NP`-hard even when the agent graph `G_A` is a split graph whose maximum clique has size at most
`n ^ ε` and every house is preferred by at most three agents. -/
theorem thm_vc_split (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    NPHard encOHAANDecision
      (OHAANRestricted fun x =>
        IsSplitGraph x.graph ∧
        (∀ K : Finset (Fin x.numAgents), x.graph.IsClique (K : Set (Fin x.numAgents)) →
          (K.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε) ∧
        ∀ h : Fin x.numHouses, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 3) := by
  let c := ⌈1 / ε⌉₊
  refine Clique_npHard.trans
    ⟨cliqueToVcSplit c, computableInPolyTime_cliqueToVcSplit c, fun x => ?_⟩
  rw [mem_Clique_iff_graphOnFin]
  unfold cliqueToVcSplit
  dsimp only
  split_ifs with h0 h1 h1N hch
  · rw [h0]
    refine ⟨fun _ => ⟨trivialYesVcSplit_prop hε0, trivialYesVcSplit_mem⟩,
      fun _ => ⟨∅, by simp⟩⟩
  · rw [h1]
    refine ⟨fun _ => ⟨trivialYesVcSplit_prop hε0, trivialYesVcSplit_mem⟩, fun _ => ?_⟩
    exact ⟨{⟨0, by omega⟩}, by simp [SimpleGraph.IsClique], Finset.card_singleton _⟩
  · rw [h1]
    refine ⟨fun ⟨S, _, hSc⟩ => ?_, fun h => absurd h.2 (trivialNoVcSplit_not_mem c)⟩
    have hle := S.card_le_univ; rw [Fintype.card_fin] at hle; omega
  · have hk2 : 2 ≤ x.m := by omega
    have hM1 : 1 ≤ (canonicalEdgeList (graphOnFin x.graph)).length := by
      have : 1 ≤ x.m.choose 2 := by
        have := Nat.choose_le_choose 2 hk2
        simpa using this
      omega
    have hprop := vcSplitInstance_split_and_clique (graphOnFin x.graph) hε0 x.m hM1
    rw [← vcSplitInstance_mem_OHAAN_iff (graphOnFin x.graph) c x.m hk2 hch]
    exact ⟨fun h => ⟨⟨hprop.1, hprop.2,
        vcSplitInstance_housePref_le_three (graphOnFin x.graph) c x.m⟩, h⟩,
      fun h => h.2⟩
  · refine ⟨fun ⟨S, hcl, hSc⟩ => ?_, fun h => absurd h.2 (trivialNoVcSplit_not_mem c)⟩
    have hint := (card_internal_edges_le_choose (graphOnFin x.graph) S).2.mpr hcl
    rw [hSc] at hint
    have hle : ((canonicalEdgeList (graphOnFin x.graph)).toFinset.filter fun e =>
        e.1 ∈ S ∧ e.2 ∈ S).card ≤ (canonicalEdgeList (graphOnFin x.graph)).length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
    omega

end Papers.arxiv_2505_00296
