module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFourHeadAvoidance

import Mathlib.Tactic.FinCases

/-!
# Inductive Six-Vertex Gadget-Chain Extension and Maximal-Chain Classification

This module formalizes the inductive `6`-vertex gadget extension step (`fig:xtendgadget`) and
maximal-chain classification for cubic graphs of girth `4` with no eigenvalues in `(-2, 0)` whose
`4`-cycles all have induced `C₁` coronas (`arXiv:2506.05861v1`, `girth4NEW.tex:464-497`).

## Main declarations

- `Papers.«arxiv-2506.05861».extend_or_wraparound_gadgetChain`: single extension step from a
  `k`-gadget chain (`1 ≤ k`) to either a `k ≥ 2` cyclic wraparound onto `(g 0 0, g 0 1)` or a
  `(k + 1)`-gadget chain.
- `Papers.«arxiv-2506.05861».exists_iso_cubicFamilyGraph_of_isInducedCoronaC1`: maximal-chain
  argument showing `∃ n ≥ 2, Nonempty (G ≃g cubicFamilyGraph n)` whenever every `4`-cycle has
  induced `C₁` corona.

## Source correspondence

- `girth4NEW.tex` (`468-497`, `\label{fig:xtendgadget}`): `extend_or_wraparound_gadgetChain`,
  `exists_iso_cubicFamilyGraph_of_isInducedCoronaC1`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

section ExtensionMachinery

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single extension step from a `k`-gadget chain (`1 ≤ k`): either the chain wraps around cleanly
to a `2 ≤ k` cyclic chain onto `(g 0 0, g 0 1)` (in either orientation), or it extends by one
disjoint `6`-vertex gadget to a `(k + 1)`-gadget chain. -/
theorem extend_or_wraparound_gadgetChain
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    (hc1 : ∀ (u : ZMod 4 → V) (hu_inj : Function.Injective u)
      (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))),
      IsInducedCoronaC1 G u (thirdNeighbor G hreg (by decide) u hu_inj hu_adj))
    {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g) :
    (2 ≤ k ∧
      ((G.Adj (g ⟨k - 1, by have := hg.1; omega⟩ 4) (g ⟨0, by have := hg.1; omega⟩ 0) ∧
        G.Adj (g ⟨k - 1, by have := hg.1; omega⟩ 5) (g ⟨0, by have := hg.1; omega⟩ 1)) ∨
       (G.Adj (g ⟨k - 1, by have := hg.1; omega⟩ 4) (g ⟨0, by have := hg.1; omega⟩ 1) ∧
        G.Adj (g ⟨k - 1, by have := hg.1; omega⟩ 5) (g ⟨0, by have := hg.1; omega⟩ 0)))) ∨
      ∃ g' : Fin (k + 1) → Fin 6 → V, IsGadgetChain G g' := by
  have hg' := (isGadgetChain_iff G g).mp hg
  have hk1 := hg'.1
  have : NeZero k := ⟨by omega⟩
  let f : Fin k × Fin 6 → V := fun p ↦ g p.1 p.2
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let last : Fin 6 → V := g lastIdx
  have hlast_gad := hg'.2.2.1 lastIdx
  have hlast_gad' := (isSixGadget_iff G last).mp hlast_gad
  let u := gadgetCycle last
  have hu_inj := gadgetCycle_inj hlast_gad
  have hu_adj := gadgetCycle_adj hlast_gad
  let v := thirdNeighbor G hreg (by decide) u hu_inj hu_adj
  have hc1_last := (isInducedCoronaC1_iff G u v).mp (hc1 u hu_inj hu_adj)
  have hv02 := thirdNeighbor_gadgetCycle_zero_two hreg hlast_gad
  let w0 : V := v 1
  let w1 : V := v 3
  have hw0_adj : G.Adj (last 4) w0 := by
    simpa [u, (gadgetCycle_vals last).2.1] using thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 1
  have hw1_adj : G.Adj (last 5) w1 := by
    simpa [u, (gadgetCycle_vals last).2.2.2] using
      thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 3
  have hw01 : G.Adj w0 w1 := hc1_last.2.2.1
  have hw_ne_last : ∀ (x : V), (x = w0 ∨ x = w1) → ∀ a : Fin 6, x ≠ last a := by
    have hv1_ne_v0 : w0 ≠ v 0 := fun h ↦ absurd (@hc1_last.1 (Sum.inr 1) (Sum.inr 0) h) (by decide)
    have hv1_ne_v2 : w0 ≠ v 2 := fun h ↦ absurd (@hc1_last.1 (Sum.inr 1) (Sum.inr 2) h) (by decide)
    have hv3_ne_v0 : w1 ≠ v 0 := fun h ↦ absurd (@hc1_last.1 (Sum.inr 3) (Sum.inr 0) h) (by decide)
    have hv3_ne_v2 : w1 ≠ v 2 := fun h ↦ absurd (@hc1_last.1 (Sum.inr 3) (Sum.inr 2) h) (by decide)
    have hv1_ne_u : ∀ i, w0 ≠ u i := fun i h ↦ nomatch (@hc1_last.1 (Sum.inr 1) (Sum.inl i) h)
    have hv3_ne_u : ∀ i, w1 ≠ u i := fun i h ↦ nomatch (@hc1_last.1 (Sum.inr 3) (Sum.inl i) h)
    rintro x (rfl | rfl) a
    · fin_cases a
      · exact fun h ↦ hv1_ne_v0 (h.trans hv02.1.symm)
      · exact fun h ↦ hv1_ne_v2 (h.trans hv02.2.symm)
      · exact fun h ↦ hv1_ne_u 0 (h.trans (gadgetCycle_vals last).1.symm)
      · exact fun h ↦ hv1_ne_u 2 (h.trans (gadgetCycle_vals last).2.2.1.symm)
      · exact fun h ↦ hv1_ne_u 1 (h.trans (gadgetCycle_vals last).2.1.symm)
      · exact fun h ↦ hv1_ne_u 3 (h.trans (gadgetCycle_vals last).2.2.2.symm)
    · fin_cases a
      · exact fun h ↦ hv3_ne_v0 (h.trans hv02.1.symm)
      · exact fun h ↦ hv3_ne_v2 (h.trans hv02.2.symm)
      · exact fun h ↦ hv3_ne_u 0 (h.trans (gadgetCycle_vals last).1.symm)
      · exact fun h ↦ hv3_ne_u 2 (h.trans (gadgetCycle_vals last).2.2.1.symm)
      · exact fun h ↦ hv3_ne_u 1 (h.trans (gadgetCycle_vals last).2.1.symm)
      · exact fun h ↦ hv3_ne_u 3 (h.trans (gadgetCycle_vals last).2.2.2.symm)
  have hw0_ne_last := hw_ne_last w0 (Or.inl rfl)
  have hw1_ne_last := hw_ne_last w1 (Or.inr rfl)
  have hnb4 : G.neighborFinset (last 4) = {last 2, last 3, w0} :=
    neighborFinset_eq_of_three_adj hreg hlast_gad'.2.2.2.2.1.symm hlast_gad'.2.2.2.2.2.2.1.symm
      hw0_adj (hlast_gad'.1.ne (by decide)) (hw0_ne_last 2).symm (hw0_ne_last 3).symm
  have hnb5 : G.neighborFinset (last 5) = {last 2, last 3, w1} :=
    neighborFinset_eq_of_three_adj hreg hlast_gad'.2.2.2.2.2.1.symm hlast_gad'.2.2.2.2.2.2.2.symm
      hw1_adj (hlast_gad'.1.ne (by decide)) (hw1_ne_last 2).symm (hw1_ne_last 3).symm
  by_cases hwrap_mem : w0 ∈ Set.range f ∨ w1 ∈ Set.range f
  · left
    have hmem_head : ∀ {x : V}, (G.Adj (last 4) x ∨ G.Adj (last 5) x) →
        (∀ a : Fin 6, x ≠ last a) → x ∈ Set.range f →
        2 ≤ k ∧ (x = g 0 0 ∨ x = g 0 1) := by
      rintro x hadj hne ⟨⟨j, a⟩, rfl⟩
      have h0v : (0 : Fin k).val = 0 := Fin.val_zero k
      have hj_eq : j = 0 ∧ (a = 0 ∨ a = 1) := by
        by_contra hnot
        have hnot_h : j.val = 0 → a ≠ 0 ∧ a ≠ 1 := fun hj0 ↦
          let hj' : j = 0 := Fin.ext (hj0.trans h0v.symm)
          ⟨fun ha0 ↦ hnot ⟨hj', Or.inl ha0⟩, fun ha1 ↦ hnot ⟨hj', Or.inr ha1⟩⟩
        have hnot_t : j.val + 1 = k → a ≠ 4 ∧ a ≠ 5 := fun hjk ↦
          have hj_last : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
          ⟨fun ha4 ↦ hne 4 (by subst hj_last ha4; rfl),
           fun ha5 ↦ hne 5 (by subst hj_last ha5; rfl)⟩
        have hstep : ∀ {e : Fin 6}, (e = 4 ∨ e = 5) → G.Adj (last e) (g j a) → False := by
          intro e he hadj_e
          obtain ⟨j', a', heq, hrel⟩ := eq_chain_neighbor_of_adj hreg hg hnot_h hnot_t hadj_e.symm
          have hp := Prod.mk.inj (@hg'.2.1 (lastIdx, e) (j', a') heq)
          rcases hrel with ⟨rfl, hcases⟩ | ⟨h1, _⟩ | ⟨_, hcases⟩
          · have hjl : j' = lastIdx := hp.1.symm
            subst hjl
            rcases he with rfl | rfl
            · rcases hcases with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
              all_goals
                first
                | exact absurd hp.2 (by decide)
                | exact hne 2 rfl
                | exact hne 3 rfl
            · rcases hcases with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
                ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
              all_goals
                first
                | exact absurd hp.2 (by decide)
                | exact hne 2 rfl
                | exact hne 3 rfl
          · have hjv : j'.val = k - 1 := by rw [← hp.1]
            have : j.val < k := j.isLt
            omega
          · rcases he with rfl | rfl <;> rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              exact absurd hp.2 (by decide)
        rcases hadj with h4 | h5
        · exact hstep (Or.inl rfl) h4
        · exact hstep (Or.inr rfl) h5
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq : k = 1 := by omega
        have hl0 : lastIdx = 0 := Fin.ext (by simp [lastIdx, hk_eq])
        rcases hj_eq.2 with rfl | rfl
        · exact hne 0 (by dsimp only [f, last]; rw [hj_eq.1, hl0])
        · exact hne 1 (by dsimp only [f, last]; rw [hj_eq.1, hl0])
      refine ⟨hk2, ?_⟩
      rcases hj_eq.2 with rfl | rfl
      · exact Or.inl (by dsimp only [f]; rw [hj_eq.1])
      · exact Or.inr (by dsimp only [f]; rw [hj_eq.1])
    have hpartner : ∀ {x y ex ey : V},
        (ex = last 4 ∧ ey = last 5 ∨ ex = last 5 ∧ ey = last 4) →
        G.Adj ex x → G.Adj ey y → G.Adj x y → (∀ a : Fin 6, y ≠ last a) →
        2 ≤ k → (x = g 0 0 ∨ x = g 0 1) →
        (x = g 0 0 ∧ y = g 0 1) ∨ (x = g 0 1 ∧ y = g 0 0) := by
      intro x y ex ey he_pair hex hey hxy _ hk2 hx
      have hlast_ne0 : lastIdx ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
      have hg0 := (isSixGadget_iff G (g 0)).mp (hg'.2.2.1 0)
      have hnb0 := chain_interior_neighborFinset hreg hg 0
      have he_ne_0 : ∀ a : Fin 6, ex ≠ g 0 a := fun a h ↦ by
        rcases he_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact hlast_ne0 (Prod.mk.inj (hg'.2.1 h)).1
      rcases hx with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        have hnb00 := neighborFinset_eq_of_three_adj hreg hg0.2.1 hg0.2.2.1 hex.symm
          (hg0.1.ne (by decide)) (he_ne_0 1).symm (he_ne_0 2).symm
        have hy_mem : y ∈ G.neighborFinset (g 0 0) := by simp [SimpleGraph.mem_neighborFinset, hxy]
        rw [hnb00] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | hy2 | rfl
        · rfl
        · exfalso
          have hm : ey ∈ G.neighborFinset (g 0 2) := by
            simp [SimpleGraph.mem_neighborFinset, hy2 ▸ hey.symm]
          rw [hnb0.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases he_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            rcases hm with hm | hm | hm <;> exact hlast_ne0 (Prod.mk.inj (hg'.2.1 hm)).1
        · exfalso
          rcases he_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_adj_of_neighborFinset_eq_triple hnb4
              (hlast_gad'.1.ne (by decide)) (hlast_gad'.1.ne (by decide))
              (hw0_ne_last 5).symm hey.symm
          · exact not_adj_of_neighborFinset_eq_triple hnb5
              (hlast_gad'.1.ne (by decide)) (hlast_gad'.1.ne (by decide))
              (hw1_ne_last 4).symm hey.symm
      · right; refine ⟨rfl, ?_⟩
        have hnb01 := neighborFinset_eq_of_three_adj hreg hg0.2.1.symm hg0.2.2.2.1 hex.symm
          (hg0.1.ne (by decide)) (he_ne_0 0).symm (he_ne_0 3).symm
        have hy_mem : y ∈ G.neighborFinset (g 0 1) := by simp [SimpleGraph.mem_neighborFinset, hxy]
        rw [hnb01] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | hy3 | rfl
        · rfl
        · exfalso
          have hm : ey ∈ G.neighborFinset (g 0 3) := by
            simp [SimpleGraph.mem_neighborFinset, hy3 ▸ hey.symm]
          rw [hnb0.2.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases he_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            rcases hm with hm | hm | hm <;> exact hlast_ne0 (Prod.mk.inj (hg'.2.1 hm)).1
        · exfalso
          rcases he_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_adj_of_neighborFinset_eq_triple hnb4
              (hlast_gad'.1.ne (by decide)) (hlast_gad'.1.ne (by decide))
              (hw0_ne_last 5).symm hey.symm
          · exact not_adj_of_neighborFinset_eq_triple hnb5
              (hlast_gad'.1.ne (by decide)) (hlast_gad'.1.ne (by decide))
              (hw1_ne_last 4).symm hey.symm
    have h0_eq : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Fin.val_zero k).symm
    rcases hwrap_mem with hmem0 | hmem1
    · obtain ⟨hk2, ha⟩ := hmem_head (Or.inl hw0_adj) hw0_ne_last hmem0
      rcases hpartner (Or.inl ⟨rfl, rfl⟩) hw0_adj hw1_adj hw01 hw1_ne_last hk2 ha with
        ⟨he0, he1⟩ | ⟨he0, he1⟩
      · exact ⟨hk2, Or.inl ⟨by rw [h0_eq, ← he0]; exact hw0_adj,
          by rw [h0_eq, ← he1]; exact hw1_adj⟩⟩
      · exact ⟨hk2, Or.inr ⟨by rw [h0_eq, ← he0]; exact hw0_adj,
          by rw [h0_eq, ← he1]; exact hw1_adj⟩⟩
    · obtain ⟨hk2, ha⟩ := hmem_head (Or.inr hw1_adj) hw1_ne_last hmem1
      rcases hpartner (Or.inr ⟨rfl, rfl⟩) hw1_adj hw0_adj hw01.symm hw0_ne_last hk2 ha with
        ⟨he1, he0⟩ | ⟨he1, he0⟩
      · exact ⟨hk2, Or.inr ⟨by rw [h0_eq, ← he0]; exact hw0_adj,
          by rw [h0_eq, ← he1]; exact hw1_adj⟩⟩
      · exact ⟨hk2, Or.inl ⟨by rw [h0_eq, ← he0]; exact hw0_adj,
          by rw [h0_eq, ← he1]; exact hw1_adj⟩⟩
  · right
    push Not at hwrap_mem
    obtain ⟨hw0_out, hw1_out⟩ := hwrap_mem
    have hw_not_head : ¬ G.Adj w0 (g 0 0) ∧ ¬ G.Adj w0 (g 0 1) ∧
        ¬ G.Adj w1 (g 0 0) ∧ ¬ G.Adj w1 (g 0 1) := by
      by_cases hk2 : 2 ≤ k
      · have h0_eq : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Fin.val_zero k).symm
        obtain ⟨h00, h01⟩ := not_adj_w_head_pair_of_two_le hreg hegirth hspec hk2 hg
          hw0_out hw1_out hnb4 hw01
        rw [h0_eq] at h00 h01
        let g' : Fin k → Fin 6 → V :=
          fun j a ↦ if j.val = k - 1 then g j (swap45Map a) else g j a
        have h0_ne : (0 : Fin k).val ≠ k - 1 := by simp; omega
        have hsame : Set.range (fun p : Fin k × Fin 6 ↦ g' p.1 p.2) = Set.range f := by
          ext y; constructor <;> rintro ⟨⟨j, a⟩, rfl⟩
          · dsimp only [g']; split_ifs
            · exact ⟨(j, swap45Map a), rfl⟩
            · exact ⟨(j, a), rfl⟩
          · by_cases hjl : j.val = k - 1
            · exact ⟨(j, swap45Map a),
                by dsimp only [f, g']; simp only [hjl, ↓reduceIte, swap45_involutive a]⟩
            · exact ⟨(j, a), by dsimp only [f, g']; simp only [hjl, ↓reduceIte]⟩
        have hnbEq : ∀ {x y : V} {s t : Finset V}, x = y → s = t →
            G.neighborFinset x = s → G.neighborFinset y = t := by
          rintro x _ s _ rfl rfl h; exact h
        obtain ⟨h10, h11⟩ := not_adj_w_head_pair_of_two_le hreg hegirth hspec hk2
          (swapLast45_isGadgetChain hg) (by rwa [hsame]) (by rwa [hsame])
          (hnbEq (by dsimp only [g']; simp only [↓reduceIte, swap45Map_vals]; rfl)
            (by dsimp only [g']; simp only [↓reduceIte, swap45Map_vals]; rfl) hnb5) hw01.symm
        have h10' : ¬ G.Adj w1 (g 0 0) := by
          rw [h0_eq] at h10
          simpa only [h0_ne, ↓reduceIte] using h10
        have h11' : ¬ G.Adj w1 (g 0 1) := by
          rw [h0_eq] at h11
          simpa only [h0_ne, ↓reduceIte] using h11
        exact ⟨h00, h01, h10', h11'⟩
      · have hk1' : k = 1 := by omega
        have hl0 : lastIdx = 0 := Fin.ext (by simp [lastIdx, hk1'])
        have hn0 : ¬ G.Adj (g 0 0) w0 := by
          rw [← hl0, ← hv02.1]
          simpa [show (0 : ZMod 4) + 1 = 1 by decide] using hc1_last.2.2.2 0
        have hn1 : ¬ G.Adj (g 0 1) w0 := fun h ↦ by
          rw [← hl0, ← hv02.2] at h
          exact hc1_last.2.2.2 1 (by simpa [show (1 : ZMod 4) + 1 = 2 by decide] using h.symm)
        have hn2 : ¬ G.Adj (g 0 0) w1 := fun h ↦ by
          rw [← hl0, ← hv02.1] at h
          exact hc1_last.2.2.2 3 (by simpa [show (3 : ZMod 4) + 1 = 0 by decide] using h.symm)
        have hn3 : ¬ G.Adj (g 0 1) w1 := by
          rw [← hl0, ← hv02.2]
          simpa [show (2 : ZMod 4) + 1 = 3 by decide] using hc1_last.2.2.2 2
        exact ⟨fun h ↦ hn0 h.symm, fun h ↦ hn1 h.symm, fun h ↦ hn2 h.symm, fun h ↦ hn3 h.symm⟩
    have hw0_not_l5 := not_adj_of_neighborFinset_eq_triple hnb5
      (hw0_ne_last 2) (hw0_ne_last 3) hw01.ne
    have hw1_not_l4 := not_adj_of_neighborFinset_eq_triple hnb4
      (hw1_ne_last 2) (hw1_ne_last 3) hw01.ne'
    have hw0_not_range : ∀ j a, ¬ G.Adj (g j a) w0 ∨ (j = lastIdx ∧ a = 4) := fun j a ↦ by
      by_cases h : j = lastIdx ∧ a = 4
      · exact Or.inr h
      · left
        by_cases hj0 : j = 0 ∧ (a = 0 ∨ a = 1)
        · rcases hj0 with ⟨rfl, rfl | rfl⟩
          · exact fun hadj ↦ hw_not_head.1 hadj.symm
          · exact fun hadj ↦ hw_not_head.2.1 hadj.symm
        · by_cases hjl : j.val + 1 = k ∧ (a = 4 ∨ a = 5)
          · have hjl' : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
            rcases hjl.2 with rfl | rfl
            · exact absurd ⟨hjl', rfl⟩ h
            · rw [hjl']; exact hw0_not_l5
          · exact not_adj_chain_interior_of_notMem hreg hg hw0_out
              (fun h0 ↦ let h0' := Fin.ext (h0.trans (Fin.val_zero k).symm)
                ⟨fun ha0 ↦ hj0 ⟨h0', Or.inl ha0⟩, fun ha1 ↦ hj0 ⟨h0', Or.inr ha1⟩⟩)
              (fun hk' ↦ ⟨fun ha4 ↦ hjl ⟨hk', Or.inl ha4⟩, fun ha5 ↦ hjl ⟨hk', Or.inr ha5⟩⟩)
    have hw1_not_range : ∀ j a, ¬ G.Adj (g j a) w1 ∨ (j = lastIdx ∧ a = 5) := fun j a ↦ by
      by_cases h : j = lastIdx ∧ a = 5
      · exact Or.inr h
      · left
        by_cases hj0 : j = 0 ∧ (a = 0 ∨ a = 1)
        · rcases hj0 with ⟨rfl, rfl | rfl⟩
          · exact fun hadj ↦ hw_not_head.2.2.1 hadj.symm
          · exact fun hadj ↦ hw_not_head.2.2.2 hadj.symm
        · by_cases hjl : j.val + 1 = k ∧ (a = 4 ∨ a = 5)
          · have hjl' : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
            rcases hjl.2 with rfl | rfl
            · rw [hjl']; exact hw1_not_l4
            · exact absurd ⟨hjl', rfl⟩ h
          · exact not_adj_chain_interior_of_notMem hreg hg hw1_out
              (fun h0 ↦ let h0' := Fin.ext (h0.trans (Fin.val_zero k).symm)
                ⟨fun ha0 ↦ hj0 ⟨h0', Or.inl ha0⟩, fun ha1 ↦ hj0 ⟨h0', Or.inr ha1⟩⟩)
              (fun hk' ↦ ⟨fun ha4 ↦ hjl ⟨hk', Or.inl ha4⟩, fun ha5 ↦ hjl ⟨hk', Or.inr ha5⟩⟩)
    obtain ⟨w2, ⟨hw02, hw2_ne_l4, hw2_ne1⟩, _⟩ :=
      existsUnique_thirdNeighbor_of_two_adj hreg hw0_adj.symm hw01 (hw1_ne_last 4).symm
    obtain ⟨w3, ⟨hw13, hw3_ne_l5, hw3_ne0⟩, _⟩ :=
      existsUnique_thirdNeighbor_of_two_adj hreg hw1_adj.symm hw01.symm (hw0_ne_last 5).symm
    have hw2_out : w2 ∉ Set.range f := by
      rintro ⟨⟨j, a⟩, heq⟩
      rw [← heq] at hw02
      rcases hw0_not_range j a with hnot | ⟨rfl, rfl⟩
      · exact hnot hw02.symm
      · exact hw2_ne_l4 heq.symm
    have hw3_out : w3 ∉ Set.range f := by
      rintro ⟨⟨j, a⟩, heq⟩
      rw [← heq] at hw13
      rcases hw1_not_range j a with hnot | ⟨rfl, rfl⟩
      · exact hnot hw13.symm
      · exact hw3_ne_l5 heq.symm
    have hw2_ne_last : ∀ a : Fin 6, w2 ≠ last a := fun a h ↦ hw2_out ⟨(lastIdx, a), h.symm⟩
    have hw3_ne_last : ∀ a : Fin 6, w3 ≠ last a := fun a h ↦ hw3_out ⟨(lastIdx, a), h.symm⟩
    have hw2_ne0 : w2 ≠ w0 := hw02.ne'
    have hw3_ne1 : w3 ≠ w1 := hw13.ne'
    have hnb_w0 : G.neighborFinset w0 = {last 4, w1, w2} :=
      neighborFinset_eq_of_three_adj hreg hw0_adj.symm hw01 hw02
        (hw1_ne_last 4).symm (hw2_ne_last 4).symm hw2_ne1.symm
    have hnb_w1 : G.neighborFinset w1 = {last 5, w0, w3} :=
      neighborFinset_eq_of_three_adj hreg hw1_adj.symm hw01.symm hw13
        (hw0_ne_last 5).symm (hw3_ne_last 5).symm hw3_ne0.symm
    have hw2_ne3 : w2 ≠ w3 := fun h ↦
      not_adj_of_common_neighbor_of_four_le_egirth hegirth hw01 (h ▸ hw13) hw02.symm
    have hw2_not_w3 : ¬ G.Adj w2 w3 := fun hadj ↦ by
      let c4 : ZMod 4 → V := fun t ↦
        match t.val with | 0 => w0 | 1 => w1 | 2 => w3 | _ => w2
      have hc4_inj : Function.Injective c4 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [c4] at hij
        all_goals
          first
          | rfl
          | exact absurd hij hw01.ne
          | exact absurd hij hw3_ne0.symm
          | exact absurd hij hw2_ne0.symm
          | exact absurd hij hw01.ne'
          | exact absurd hij hw13.ne
          | exact absurd hij hw2_ne1.symm
          | exact absurd hij hw3_ne0
          | exact absurd hij hw13.ne'
          | exact absurd hij hw2_ne3.symm
          | exact absurd hij hw2_ne0
          | exact absurd hij hw2_ne1
          | exact absurd hij hw2_ne3
      have hc4_adj : ∀ t : ZMod 4, G.Adj (c4 t) (c4 (t + 1)) := by
        intro t; fin_cases t <;> dsimp only [c4]
        · exact hw01
        · exact hw13
        · exact hadj.symm
        · exact hw02.symm
      have hc4 := (isInducedCoronaC1_iff G c4 _).mp (hc1 c4 hc4_inj hc4_adj)
      let v4 := thirdNeighbor G hreg (by decide) c4 hc4_inj hc4_adj
      have hv4_0 : v4 0 = last 4 := (existsUnique_thirdNeighbor hreg (by decide) c4 hc4_inj
        hc4_adj 0).unique ⟨thirdNeighbor_adj hreg (by decide) _ _ 0,
        thirdNeighbor_ne_prev hreg (by decide) _ _ 0,
        thirdNeighbor_ne_next hreg (by decide) _ _ 0⟩
        ⟨hw0_adj.symm, (hw2_ne_last 4).symm, (hw1_ne_last 4).symm⟩
      have hadj4 : G.Adj (last 4) (v4 2) := by rw [← hv4_0]; exact hc4.2.1
      have hv4_2_adj : G.Adj w3 (v4 2) := by
        change G.Adj (c4 2) (v4 2)
        exact thirdNeighbor_adj hreg (by decide) hc4_inj hc4_adj 2
      have hmem : v4 2 ∈ G.neighborFinset (last 4) := by
        simp [SimpleGraph.mem_neighborFinset, hadj4]
      rw [hnb4] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hmem | hmem | hmem
      · exact not_adj_chain_interior_of_notMem hreg hg hw3_out (fun _ ↦ ⟨by decide, by decide⟩)
          (fun _ ↦ ⟨by decide, by decide⟩) (hmem ▸ hv4_2_adj.symm)
      · exact not_adj_chain_interior_of_notMem hreg hg hw3_out (fun _ ↦ ⟨by decide, by decide⟩)
          (fun _ ↦ ⟨by decide, by decide⟩) (hmem ▸ hv4_2_adj.symm)
      · exact not_adj_of_neighborFinset_eq_triple hnb_w0 (hw3_ne_last 4) hw3_ne1 hw2_ne3.symm
          (hmem ▸ hv4_2_adj.symm)
    have hw23_not_head : ¬ G.Adj w2 (g 0 0) ∧ ¬ G.Adj w2 (g 0 1) ∧
        ¬ G.Adj w3 (g 0 0) ∧ ¬ G.Adj w3 (g 0 1) := by
      have hnbEq : ∀ {x y : V} {s t : Finset V}, x = y → s = t →
          G.neighborFinset x = s → G.neighborFinset y = t := by
        rintro x _ s _ rfl rfl h; exact h
      by_cases hk2 : 2 ≤ k
      · have h0_eq : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Fin.val_zero k).symm
        have hpair2 : ∀ {g₀ : Fin k → Fin 6 → V} {wA0 wA1 wA2 wA3 : V},
            IsGadgetChain G g₀ →
            wA0 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
            wA1 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
            wA2 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
            wA3 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
            G.neighborFinset (g₀ lastIdx 4) = {g₀ lastIdx 2, g₀ lastIdx 3, wA0} →
            G.neighborFinset (g₀ lastIdx 5) = {g₀ lastIdx 2, g₀ lastIdx 3, wA1} →
            G.neighborFinset wA0 = {g₀ lastIdx 4, wA1, wA2} →
            G.neighborFinset wA1 = {g₀ lastIdx 5, wA0, wA3} →
            ¬ G.Adj wA0 (g₀ 0 0) → ¬ G.Adj wA0 (g₀ 0 1) →
            ¬ G.Adj wA1 (g₀ 0 0) → ¬ G.Adj wA1 (g₀ 0 1) →
            G.Adj wA0 wA1 → wA2 ≠ wA3 →
            ¬ G.Adj wA2 (g₀ 0 0) ∧ ¬ G.Adj wA2 (g₀ 0 1) := by
          intro g₀ wA0 wA1 wA2 wA3 hg₀ hwA0o hwA1o hwA2o hwA3o h4' h5' hw0' hw1'
            hn00 hn01 hn10 hn11 hw01' h23ne
          let gz : Fin k → Fin 6 → V :=
            fun j a ↦ if j.val = 0 then g₀ j (swap0123Map a) else g₀ j a
          have hsz : Set.range (fun p : Fin k × Fin 6 ↦ gz p.1 p.2) =
              Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) := by
            ext y; constructor <;> rintro ⟨⟨j, a⟩, rfl⟩
            · dsimp only [gz]; split_ifs
              · exact ⟨(j, swap0123Map a), rfl⟩
              · exact ⟨(j, a), rfl⟩
            · by_cases h0 : j.val = 0
              · exact ⟨(j, swap0123Map a), by simp only [gz, h0, ↓reduceIte, swap0123_involutive a]⟩
              · exact ⟨(j, a), by simp only [gz, h0, ↓reduceIte]⟩
          have hlast_ne0 : (k - 1) ≠ 0 := by omega
          have hfirst := not_adj_w2_head_of_two_le hreg hegirth hspec hk2 hg₀
            hwA0o hwA1o hwA2o hwA3o h4' h5' hw0' hw1'
            (by rwa [h0_eq]) (by rwa [h0_eq]) hw01' h23ne
          rw [h0_eq] at hfirst
          refine ⟨hfirst, ?_⟩
          have hsecond := not_adj_w2_head_of_two_le hreg hegirth hspec hk2
            (swapGadgetZero_isGadgetChain hg₀)
            (by rwa [hsz]) (by rwa [hsz]) (by rwa [hsz]) (by rwa [hsz])
            (hnbEq (by dsimp only [gz]; simp only [hlast_ne0, ↓reduceIte]; rfl)
              (by dsimp only [gz]; simp only [hlast_ne0, ↓reduceIte]; rfl) h4')
            (hnbEq (by dsimp only [gz]; simp only [hlast_ne0, ↓reduceIte]; rfl)
              (by dsimp only [gz]; simp only [hlast_ne0, ↓reduceIte]; rfl) h5')
            (hnbEq rfl (by dsimp only [gz]; simp only [hlast_ne0, ↓reduceIte]; rfl) hw0')
            (hnbEq rfl (by dsimp only [gz]; simp only [hlast_ne0, ↓reduceIte]; rfl) hw1')
            (by simpa only [↓reduceIte, swap0123Map_vals, h0_eq] using hn01)
            (by simpa only [↓reduceIte, swap0123Map_vals, h0_eq] using hn11)
            hw01' h23ne
          simpa only [↓reduceIte, swap0123Map_vals, h0_eq] using hsecond
        let gl : Fin k → Fin 6 → V :=
          fun j a ↦ if j.val = k - 1 then g j (swap45Map a) else g j a
        have hsl : Set.range (fun p : Fin k × Fin 6 ↦ gl p.1 p.2) = Set.range f := by
          ext y; constructor <;> rintro ⟨⟨j, a⟩, rfl⟩
          · dsimp only [gl]; split_ifs
            · exact ⟨(j, swap45Map a), rfl⟩
            · exact ⟨(j, a), rfl⟩
          · by_cases hjl : j.val = k - 1
            · exact ⟨(j, swap45Map a),
                by dsimp only [f, gl]; simp only [hjl, ↓reduceIte, swap45_involutive a]⟩
            · exact ⟨(j, a), by dsimp only [f, gl]; simp only [hjl, ↓reduceIte]⟩
        have h0_ne : (0 : Fin k).val ≠ k - 1 := by simp; omega
        obtain ⟨h20, h21⟩ := hpair2 hg hw0_out hw1_out hw2_out hw3_out hnb4 hnb5 hnb_w0 hnb_w1
          hw_not_head.1 hw_not_head.2.1 hw_not_head.2.2.1 hw_not_head.2.2.2
          hw01 hw2_ne3
        obtain ⟨h30, h31⟩ := hpair2 (swapLast45_isGadgetChain hg)
          (by rwa [hsl]) (by rwa [hsl]) (by rwa [hsl]) (by rwa [hsl])
          (hnbEq (by dsimp only [gl, lastIdx]; simp only [↓reduceIte, swap45Map_vals]; rfl)
            (by dsimp only [gl, lastIdx]; simp only [↓reduceIte, swap45Map_vals]; rfl) hnb5)
          (hnbEq (by dsimp only [gl, lastIdx]; simp only [↓reduceIte, swap45Map_vals]; rfl)
            (by dsimp only [gl, lastIdx]; simp only [↓reduceIte, swap45Map_vals]; rfl) hnb4)
          (hnbEq rfl (by dsimp only [gl, lastIdx]; simp only [↓reduceIte, swap45Map_vals]; rfl)
            hnb_w1)
          (hnbEq rfl (by dsimp only [gl, lastIdx]; simp only [↓reduceIte, swap45Map_vals]; rfl)
            hnb_w0)
          (by simpa only [h0_ne, ↓reduceIte] using hw_not_head.2.2.1)
          (by simpa only [h0_ne, ↓reduceIte] using hw_not_head.2.2.2)
          (by simpa only [h0_ne, ↓reduceIte] using hw_not_head.1)
          (by simpa only [h0_ne, ↓reduceIte] using hw_not_head.2.1)
          hw01.symm hw2_ne3.symm
        have h30' : ¬ G.Adj w3 (g 0 0) := by simpa only [h0_ne, ↓reduceIte] using h30
        have h31' : ¬ G.Adj w3 (g 0 1) := by simpa only [h0_ne, ↓reduceIte] using h31
        exact ⟨h20, h21, h30', h31'⟩
      · have hk1' : k = 1 := by omega
        have hl0 : lastIdx = 0 := Fin.ext (by simp [lastIdx, hk1'])
        have hw0o : ∀ a, w0 ≠ g 0 a := fun a h ↦ hw0_out ⟨(0, a), h.symm⟩
        have hw1o : ∀ a, w1 ≠ g 0 a := fun a h ↦ hw1_out ⟨(0, a), h.symm⟩
        have hw2o : ∀ a, w2 ≠ g 0 a := fun a h ↦ hw2_out ⟨(0, a), h.symm⟩
        have hw3o : ∀ a, w3 ≠ g 0 a := fun a h ↦ hw3_out ⟨(0, a), h.symm⟩
        have hg0 := hg'.2.2.1 0
        have hnb4_0 : G.neighborFinset (g 0 4) = {g 0 2, g 0 3, w0} :=
          hnbEq (by rw [← hl0]) (by rw [← hl0]) hnb4
        have hnb5_0 : G.neighborFinset (g 0 5) = {g 0 2, g 0 3, w1} :=
          hnbEq (by rw [← hl0]) (by rw [← hl0]) hnb5
        have hpair1 : ∀ {g₀ : Fin 6 → V} {wA0 wA1 wA2 : V}, IsSixGadget G g₀ →
            G.neighborFinset (g₀ 4) = {g₀ 2, g₀ 3, wA0} →
            G.neighborFinset (g₀ 5) = {g₀ 2, g₀ 3, wA1} →
            G.Adj wA0 wA1 → (∀ a, wA0 ≠ g₀ a) → (∀ a, wA1 ≠ g₀ a) → (∀ a, wA2 ≠ g₀ a) →
            wA2 ≠ wA1 → G.Adj wA0 wA2 →
            ¬ G.Adj wA0 (g₀ 0) → ¬ G.Adj wA0 (g₀ 1) →
            ¬ G.Adj wA1 (g₀ 0) → ¬ G.Adj wA1 (g₀ 1) →
            ¬ G.Adj wA2 (g₀ 0) ∧ ¬ G.Adj wA2 (g₀ 1) := by
          intro g₀ wA0 wA1 wA2 hg₀ h4' h5' hw01' hw0' hw1' hw2' hw21' hw02' hn00 hn01 hn10 hn11
          refine ⟨fun h ↦ not_adj_w2_head_of_one hreg hegirth hspec hg₀ h4' h5' hw01'
              hw0' hw1' hw2' hw21' hw02' hn00 hn01 hn10 hn11 h, fun h ↦ ?_⟩
          exact not_adj_w2_head_of_one hreg hegirth hspec (swap0123_isSixGadget hg₀)
            (hnbEq rfl (by simp only [swap0123Map_vals]; rw [Finset.insert_comm]) h4')
            (hnbEq rfl (by simp only [swap0123Map_vals]; rw [Finset.insert_comm]) h5') hw01'
            (fun a ↦ hw0' (swap0123Map a)) (fun a ↦ hw1' (swap0123Map a))
            (fun a ↦ hw2' (swap0123Map a)) hw21' hw02'
            hn01 hn00 hn11 hn10 h
        obtain ⟨h20, h21⟩ := hpair1 hg0 hnb4_0 hnb5_0 hw01 hw0o hw1o hw2o hw2_ne1 hw02
          hw_not_head.1 hw_not_head.2.1 hw_not_head.2.2.1 hw_not_head.2.2.2
        obtain ⟨h30, h31⟩ := hpair1 (swap45_isSixGadget hg0)
          hnb5_0 hnb4_0 hw01.symm
          (fun a ↦ hw1o (swap45Map a)) (fun a ↦ hw0o (swap45Map a)) (fun a ↦ hw3o (swap45Map a))
          hw3_ne0 hw13 hw_not_head.2.2.1 hw_not_head.2.2.2 hw_not_head.1 hw_not_head.2.1
        exact ⟨h20, h21, h30, h31⟩
    have hw2_not_range : ∀ j a, ¬ G.Adj (g j a) w2 := fun j a hadj ↦ by
      by_cases hj0 : j = 0 ∧ (a = 0 ∨ a = 1)
      · rcases hj0 with ⟨rfl, rfl | rfl⟩
        · exact hw23_not_head.1 hadj.symm
        · exact hw23_not_head.2.1 hadj.symm
      · by_cases hjl : j.val + 1 = k ∧ (a = 4 ∨ a = 5)
        · have hj' : j = lastIdx := Fin.ext (by simp [lastIdx]; omega)
          subst hj'
          rcases hjl.2 with rfl | rfl
          · exact not_adj_of_neighborFinset_eq_triple hnb4
              (fun h ↦ hw2_out ⟨(lastIdx, 2), h.symm⟩)
              (fun h ↦ hw2_out ⟨(lastIdx, 3), h.symm⟩) hw2_ne0 hadj
          · exact not_adj_of_neighborFinset_eq_triple hnb5
              (fun h ↦ hw2_out ⟨(lastIdx, 2), h.symm⟩)
              (fun h ↦ hw2_out ⟨(lastIdx, 3), h.symm⟩) hw2_ne1 hadj
        · exact not_adj_chain_interior_of_notMem hreg hg hw2_out
            (fun h0 ↦ let h0' := Fin.ext (h0.trans (Fin.val_zero k).symm)
              ⟨fun ha0 ↦ hj0 ⟨h0', Or.inl ha0⟩, fun ha1 ↦ hj0 ⟨h0', Or.inr ha1⟩⟩)
            (fun hk' ↦ ⟨fun ha4 ↦ hjl ⟨hk', Or.inl ha4⟩, fun ha5 ↦ hjl ⟨hk', Or.inr ha5⟩⟩) hadj
    obtain ⟨w4, w5, hw45_ne, hw4_ne0, hw5_ne0, hw24, hw25⟩ :=
      exists_two_other_neighbors_of_one_adj hreg hw02.symm
    have hw45_prop : ∀ {x : V}, x ≠ w0 → G.Adj w2 x →
        x ∉ Set.range f ∧ x ≠ w0 ∧ x ≠ w1 ∧ x ≠ w2 ∧ x ≠ w3 ∧ G.Adj w3 x := by
      intro x hx_ne0 hx2
      have hx_out : x ∉ Set.range f := by
        rintro ⟨⟨j, a⟩, heq⟩
        exact hw2_not_range j a (by dsimp only [f] at heq; rw [heq]; exact hx2.symm)
      have hx_ne1 : x ≠ w1 := fun h ↦ by
        rw [h] at hx2
        exact not_adj_of_neighborFinset_eq_triple hnb_w1 (hw2_ne_last 5) hw2_ne0 hw2_ne3 hx2.symm
      have hx_ne2 : x ≠ w2 := hx2.ne'
      have hx_ne3 : x ≠ w3 := fun h ↦ hw2_not_w3 (h ▸ hx2)
      have hx_not_l23 : ¬ G.Adj x (last 2) ∧ ¬ G.Adj x (last 3) :=
        ⟨fun h ↦ not_adj_chain_interior_of_notMem hreg hg hx_out (fun _ ↦ ⟨by decide, by decide⟩)
          (fun _ ↦ ⟨by decide, by decide⟩) h.symm,
         fun h ↦ not_adj_chain_interior_of_notMem hreg hg hx_out (fun _ ↦ ⟨by decide, by decide⟩)
          (fun _ ↦ ⟨by decide, by decide⟩) h.symm⟩
      have hx_not_l45 : ¬ G.Adj x (last 4) ∧ ¬ G.Adj x (last 5) :=
        ⟨fun h ↦ not_adj_of_neighborFinset_eq_triple hnb4
          (fun heq ↦ hx_out ⟨(lastIdx, 2), heq.symm⟩)
          (fun heq ↦ hx_out ⟨(lastIdx, 3), heq.symm⟩) hx_ne0 h.symm,
         fun h ↦ not_adj_of_neighborFinset_eq_triple hnb5
          (fun heq ↦ hx_out ⟨(lastIdx, 2), heq.symm⟩)
          (fun heq ↦ hx_out ⟨(lastIdx, 3), heq.symm⟩) hx_ne1 h.symm⟩
      have hx_not_w0 := not_adj_of_neighborFinset_eq_triple hnb_w0
        (fun heq ↦ hx_out ⟨(lastIdx, 4), heq.symm⟩) hx_ne1 hx_ne2
      have hx_not_w1 := not_adj_of_neighborFinset_eq_triple hnb_w1
        (fun heq ↦ hx_out ⟨(lastIdx, 5), heq.symm⟩) hx_ne0 hx_ne3
      have hx_adj3 : G.Adj w3 x := by
        by_contra hnot3
        have hl45_not : ¬ G.Adj (last 4) (last 5) :=
          not_adj_of_neighborFinset_eq_triple hnb4 (hlast_gad'.1.ne (by decide))
            (hlast_gad'.1.ne (by decide)) (hw0_ne_last 5).symm
        exact five_submatrix_C_tail_contradiction hreg hegirth hspec
          (hlast_gad'.1.ne (by decide)) (hlast_gad'.1.ne (by decide)) hl45_not hnb4 hnb5 hw01
          ⟨hw0_ne_last 2, hw0_ne_last 3⟩ ⟨hw1_ne_last 2, hw1_ne_last 3⟩
          ⟨fun h ↦ not_adj_chain_interior_of_notMem hreg hg hw0_out
            (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm,
           fun h ↦ not_adj_chain_interior_of_notMem hreg hg hw0_out
            (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm⟩
          ⟨fun h ↦ not_adj_chain_interior_of_notMem hreg hg hw1_out
            (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm,
           fun h ↦ not_adj_chain_interior_of_notMem hreg hg hw1_out
            (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm⟩
          hnb_w0 ⟨hw2_ne_last 4, hw2_ne1⟩ hnb_w1 ⟨hw3_ne_last 5, hw3_ne0⟩
          ⟨fun h ↦ hx_out ⟨(lastIdx, 4), h.symm⟩, fun h ↦ hx_out ⟨(lastIdx, 5), h.symm⟩,
            hx_ne0, hx_ne1⟩
          ⟨hx_not_l45.1, hx_not_l45.2, fun h ↦ hx_not_w0 h.symm, fun h ↦ hx_not_w1 h.symm⟩
          hx_not_l23 hx2.symm (fun h ↦ hnot3 h.symm)
      exact ⟨hx_out, hx_ne0, hx_ne1, hx_ne2, hx_ne3, hx_adj3⟩
    have hp4 := hw45_prop hw4_ne0 hw24
    have hp5 := hw45_prop hw5_ne0 hw25
    let w : Fin 6 → V := fun a ↦
      match a with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5
    have hw_out : ∀ a : Fin 6, w a ∉ Set.range f := fun a ↦ by
      fin_cases a <;> dsimp only [w]
      · exact hw0_out
      · exact hw1_out
      · exact hw2_out
      · exact hw3_out
      · exact hp4.1
      · exact hp5.1
    have hw_inj : Function.Injective w := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [w] at hab
      all_goals
        first
        | rfl
        | exact absurd hab hw01.ne
        | exact absurd hab hw2_ne0.symm
        | exact absurd hab hw3_ne0.symm
        | exact absurd hab hp4.2.1.symm
        | exact absurd hab hp5.2.1.symm
        | exact absurd hab hw01.ne'
        | exact absurd hab hw2_ne1.symm
        | exact absurd hab hw3_ne1.symm
        | exact absurd hab hp4.2.2.1.symm
        | exact absurd hab hp5.2.2.1.symm
        | exact absurd hab hw2_ne0
        | exact absurd hab hw2_ne1
        | exact absurd hab hw2_ne3
        | exact absurd hab hp4.2.2.2.1.symm
        | exact absurd hab hp5.2.2.2.1.symm
        | exact absurd hab hw3_ne0
        | exact absurd hab hw3_ne1
        | exact absurd hab hw2_ne3.symm
        | exact absurd hab hp4.2.2.2.2.1.symm
        | exact absurd hab hp5.2.2.2.2.1.symm
        | exact absurd hab hp4.2.1
        | exact absurd hab hp4.2.2.1
        | exact absurd hab hp4.2.2.2.1
        | exact absurd hab hp4.2.2.2.2.1
        | exact absurd hab hw45_ne
        | exact absurd hab hp5.2.1
        | exact absurd hab hp5.2.2.1
        | exact absurd hab hp5.2.2.2.1
        | exact absurd hab hp5.2.2.2.2.1
        | exact absurd hab hw45_ne.symm
    have hw_gad : IsSixGadget G w :=
      (isSixGadget_iff G w).mpr
        ⟨hw_inj, hw01, hw02, hw13, hw24, hw25, hp4.2.2.2.2.2, hp5.2.2.2.2.2⟩
    let g' : Fin (k + 1) → Fin 6 → V := fun j a ↦ if h : j.val < k then g ⟨j.val, h⟩ a else w a
    refine ⟨g', (isGadgetChain_iff G g').mpr ⟨by omega, ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ heq
      dsimp only [g'] at heq
      split_ifs at heq with h1 h2 h2
      · have hp := Prod.mk.inj (@hg'.2.1 (⟨j₁.val, h1⟩, a₁) (⟨j₂.val, h2⟩, a₂) heq)
        have hj_eq : j₁ = j₂ := Fin.ext (congrArg (@Fin.val k) hp.1)
        exact Prod.ext hj_eq hp.2
      · exact absurd ⟨(⟨j₁.val, h1⟩, a₁), heq⟩ (hw_out a₂)
      · exact absurd ⟨(⟨j₂.val, h2⟩, a₂), heq.symm⟩ (hw_out a₁)
      · have hj₁_lt := j₁.isLt
        have hj₂_lt := j₂.isLt
        have hj_eq : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj_eq (hw_inj heq)
    · dsimp only [g']; split_ifs with h
      · exact hg'.2.2.1 ⟨j.val, h⟩
      · exact hw_gad
    · by_cases hj_lt : j + 1 < k
      · have hjl1 : j < k := by omega
        dsimp only [g']
        simp only [hjl1, hj_lt, ↓reduceDIte]
        exact hg'.2.2.2 j hj_lt
      · have hj_eq : j = k - 1 := by omega
        subst hj_eq
        have hlt1 : k - 1 < k := by omega
        have hnot : ¬ k - 1 + 1 < k := by omega
        have hl_eq : (⟨k - 1, hlt1⟩ : Fin k) = lastIdx := rfl
        dsimp only [g']
        simp only [hlt1, hnot, ↓reduceDIte, hl_eq]
        exact ⟨hw0_adj, hw1_adj⟩

/-- If every `4`-cycle in a finite connected cubic graph `G` of girth `≥ 4` with no eigenvalues
in `(-2, 0)` has induced corona `C₁`, and `G` contains at least one `4`-cycle, then
`∃ n ≥ 2, Nonempty (G ≃g cubicFamilyGraph n)`. -/
theorem exists_iso_cubicFamilyGraph_of_isInducedCoronaC1
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    (hc1 : ∀ (u : ZMod 4 → V) (hu_inj : Function.Injective u)
      (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))),
      IsInducedCoronaC1 G u (thirdNeighbor G hreg (by decide) u hu_inj hu_adj))
    (u₀ : ZMod 4 → V) (hu₀_inj : Function.Injective u₀)
    (hu₀_adj : ∀ t : ZMod 4, G.Adj (u₀ t) (u₀ (t + 1))) :
    ∃ n ≥ 2, Nonempty (G ≃g cubicFamilyGraph n) := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun k ↦ 1 ≤ k ∧ ∃ g : Fin k → Fin 6 → V, IsGadgetChain G g
  have hg1 := isGadgetChain_one_of_isInducedCoronaC1 hu₀_adj
    (thirdNeighbor_adj hreg (by decide) hu₀_inj hu₀_adj) (hc1 u₀ hu₀_inj hu₀_adj)
  have hle_card : ∀ {k : ℕ} {g : Fin k → Fin 6 → V},
      IsGadgetChain G g → 6 * k ≤ Fintype.card V := by
    intro k g hg
    have hc := Fintype.card_le_of_injective _ ((isGadgetChain_iff G g).mp hg).2.1
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hc
  have h1_mem : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hc1' := hle_card hg1
    exact ⟨by omega, le_rfl, _, hg1⟩
  let n : ℕ := S.max' ⟨1, h1_mem⟩
  have hn_mem : n ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  rw [Finset.mem_filter] at hn_mem
  obtain ⟨_, _, g, hg⟩ := hn_mem
  rcases extend_or_wraparound_gadgetChain hreg hegirth hspec hc1 hg with
    ⟨hn2, hwrap⟩ | ⟨g', hg'⟩
  · exact ⟨n, hn2, iso_cubicFamilyGraph_of_wraparound hreg hconn hg hn2 hwrap⟩
  · exfalso
    have hmem' : n + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      have hc' := hle_card hg'
      exact ⟨by omega, by omega, g', hg'⟩
    have hle : n + 1 ≤ n := Finset.le_max' S (n + 1) hmem'
    omega

end ExtensionMachinery

end Papers.arxiv_2506_05861
