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

public import Papers.arxiv_2506_05861.GirthFourGadget

import Mathlib.Tactic.FinCases

/-!
# Head-Vertex Non-Adjacency Lemmas for Gadget-Chain Extension (`arXiv:2506.05861v1`)

This module proves that the newly created tail vertices `w₀, w₁, w₂, w₃` at the end of a `k`-gadget
chain (`1 ≤ k`) cannot be adjacent to the open entry pair `(g 0 0, g 0 1)` of gadget `0` using the
`5×5` spectral submatrices `girth4Submatrix5B` and `girth4Submatrix5C` (`girth4NEW.tex:468-484`).

## Main declarations

- `Papers.«arxiv-2506.05861».not_adj_w2_head_of_one`: in a `1`-gadget chain, `w₂` cannot be
  adjacent to `g₀ 0` (`girth4Submatrix5B`).
- `Papers.«arxiv-2506.05861».not_adj_w_head_pair_of_two_le`: in a `k`-gadget chain (`k ≥ 2`),
  an external adjacent tail pair `(w₀, w₁)` cannot send an edge from `w₀` to `g 0 0` or `g 0 1`
  (`girth4Submatrix5C`).
- `Papers.«arxiv-2506.05861».not_adj_w2_head_of_two_le`: in a `k`-gadget chain (`k ≥ 2`), `w₂`
  cannot be adjacent to `g₀ 0 0` (`girth4Submatrix5C`).

## Source correspondence

- `girth4NEW.tex` (`468-484`, `\label{fig:xtendgadget}`): head-edge exclusion in gadget
  extension.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

section HeadAvoidance

private lemma not_adj_symm {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Adj x y) : ¬ G.Adj y x :=
  fun h' ↦ h h'.symm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a `1`-gadget chain `g₀`, the neighbor `w₂` of `w₀` outside `{g₀ 4, w₁}` cannot be
adjacent to `g₀ 0` (`girth4Submatrix5B`). -/
theorem not_adj_w2_head_of_one
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {g0 : Fin 6 → V} (hg0 : IsSixGadget G g0)
    {w0 w1 w2 : V}
    (hnb4 : G.neighborFinset (g0 4) = {g0 2, g0 3, w0})
    (hnb5 : G.neighborFinset (g0 5) = {g0 2, g0 3, w1})
    (hw01 : G.Adj w0 w1)
    (hw0_out : ∀ a : Fin 6, w0 ≠ g0 a) (hw1_out : ∀ a : Fin 6, w1 ≠ g0 a)
    (hw2_out : ∀ a : Fin 6, w2 ≠ g0 a)
    (hw2_ne1 : w2 ≠ w1) (hw02 : G.Adj w0 w2)
    (hw0_not_0 : ¬ G.Adj w0 (g0 0)) (hw0_not_1 : ¬ G.Adj w0 (g0 1))
    (hw1_not_0 : ¬ G.Adj w1 (g0 0)) (hw1_not_1 : ¬ G.Adj w1 (g0 1))
    (hw2_adj_0 : G.Adj w2 (g0 0)) : False := by
  have hg0' := (isSixGadget_iff G g0).mp hg0
  have hnb_02 : G.neighborFinset (g0 2) = {g0 0, g0 4, g0 5} :=
    neighborFinset_eq_of_three_adj hreg hg0'.2.2.1.symm hg0'.2.2.2.2.1 hg0'.2.2.2.2.2.1
      (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide))
  have hnb_03 : G.neighborFinset (g0 3) = {g0 1, g0 4, g0 5} :=
    neighborFinset_eq_of_three_adj hreg hg0'.2.2.2.1.symm hg0'.2.2.2.2.2.2.1 hg0'.2.2.2.2.2.2.2
      (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide))
  have hnb_00 : G.neighborFinset (g0 0) = {g0 1, g0 2, w2} :=
    neighborFinset_eq_of_three_adj hreg hg0'.2.1 hg0'.2.2.1 hw2_adj_0.symm
      (hg0'.1.ne (by decide)) (fun h ↦ hw2_out 1 h.symm) (fun h ↦ hw2_out 2 h.symm)
  have h04_adj_w0 : G.Adj (g0 4) w0 := by
    have : w0 ∈ G.neighborFinset (g0 4) := by rw [hnb4]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hnb_w0 : G.neighborFinset w0 = {g0 4, w1, w2} :=
    neighborFinset_eq_of_three_adj hreg h04_adj_w0.symm hw01 hw02
      (fun h ↦ hw1_out 4 h.symm) (fun h ↦ hw2_out 4 h.symm) hw2_ne1.symm
  have h01_not_w2 : ¬ G.Adj (g0 1) w2 := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hegirth hg0'.2.1 h hw2_adj_0
  have h01_not_02 : ¬ G.Adj (g0 2) (g0 1) :=
    not_adj_of_neighborFinset_eq_triple hnb_02 (hg0'.1.ne (by decide))
      (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide))
  have h01_not_04 : ¬ G.Adj (g0 4) (g0 1) :=
    not_adj_of_neighborFinset_eq_triple hnb4 (hg0'.1.ne (by decide))
      (hg0'.1.ne (by decide)) (hw0_out 1).symm
  have h01_not_05 : ¬ G.Adj (g0 5) (g0 1) :=
    not_adj_of_neighborFinset_eq_triple hnb5 (hg0'.1.ne (by decide))
      (hg0'.1.ne (by decide)) (hw1_out 1).symm
  have h00_not_03 : ¬ G.Adj (g0 0) (g0 3) :=
    not_adj_of_neighborFinset_eq_triple hnb_00 (hg0'.1.ne (by decide))
      (hg0'.1.ne (by decide)) (hw2_out 3).symm
  have h02_not_03 : ¬ G.Adj (g0 2) (g0 3) :=
    not_adj_of_neighborFinset_eq_triple hnb_02 (hg0'.1.ne (by decide))
      (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide))
  have h02_not_w0 : ¬ G.Adj (g0 2) w0 :=
    not_adj_of_neighborFinset_eq_triple hnb_02 (hw0_out 0) (hw0_out 4) (hw0_out 5)
  have h03_not_w0 : ¬ G.Adj (g0 3) w0 :=
    not_adj_of_neighborFinset_eq_triple hnb_03 (hw0_out 1) (hw0_out 4) (hw0_out 5)
  refine not_noEigenvalues_five_B hreg (x₀ := g0 0) (x₁ := g0 1) (x₂ := g0 2) (x₃ := g0 3)
    (x₄ := w0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hspec
  · exact mMatrix_adj_of_egirth G hegirth hg0'.2.1
  · exact mMatrix_adj_of_egirth G hegirth hg0'.2.2.1
  · rw [mMatrix_apply_of_ne_of_not_adj G (hg0'.1.ne (by decide)) h00_not_03,
      card_inter_neighborFinset_of_eq_triple hnb_00 (hg0'.1.ne (by decide))
        (fun h ↦ hw2_out 1 h.symm) (fun h ↦ hw2_out 2 h.symm)]
    have hn32 := not_adj_of_neighborFinset_eq_triple hnb_03 (hw2_out 1) (hw2_out 4) (hw2_out 5)
    simp [hg0'.2.2.2.1.symm, not_adj_symm h02_not_03, hn32]
  · rw [mMatrix_apply_of_ne_of_not_adj G (hw0_out 0).symm (not_adj_symm hw0_not_0),
      Finset.inter_comm,
      card_inter_neighborFinset_of_eq_triple hnb_w0 (hw1_out 4).symm (hw2_out 4).symm
        hw2_ne1.symm]
    have hn4 := not_adj_of_neighborFinset_eq_triple hnb_00 (hg0'.1.ne (by decide))
      (hg0'.1.ne (by decide)) (hw2_out 4).symm
    simp [hn4, not_adj_symm hw1_not_0, hw2_adj_0.symm]
  · rw [mMatrix_apply_of_ne_of_not_adj G (hg0'.1.ne (by decide)) (not_adj_symm h01_not_02),
      Finset.inter_comm,
      card_inter_neighborFinset_of_eq_triple hnb_02 (hg0'.1.ne (by decide))
        (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide))]
    simp [hg0'.2.1.symm, not_adj_symm h01_not_04, not_adj_symm h01_not_05]
  · exact mMatrix_adj_of_egirth G hegirth hg0'.2.2.2.1
  · rw [mMatrix_apply_of_ne_of_not_adj G (hw0_out 1).symm (not_adj_symm hw0_not_1),
      Finset.inter_comm,
      card_inter_neighborFinset_of_eq_triple hnb_w0 (hw1_out 4).symm (hw2_out 4).symm
        hw2_ne1.symm]
    simp [not_adj_symm h01_not_04, not_adj_symm hw1_not_1, h01_not_w2]
  · rw [mMatrix_apply_of_ne_of_not_adj G (hg0'.1.ne (by decide)) h02_not_03,
      card_inter_neighborFinset_of_eq_triple hnb_02 (hg0'.1.ne (by decide))
        (hg0'.1.ne (by decide)) (hg0'.1.ne (by decide))]
    simp [not_adj_symm h00_not_03, hg0'.2.2.2.2.2.2.1, hg0'.2.2.2.2.2.2.2]
  · rw [mMatrix_apply_of_ne_of_not_adj G (hw0_out 2).symm h02_not_w0, Finset.inter_comm,
      card_inter_neighborFinset_of_eq_triple hnb_w0 (hw1_out 4).symm (hw2_out 4).symm
        hw2_ne1.symm]
    have hn1 := not_adj_of_neighborFinset_eq_triple hnb_02 (hw1_out 0) (hw1_out 4) (hw1_out 5)
    have hn2 := not_adj_of_neighborFinset_eq_triple hnb_02 (hw2_out 0) (hw2_out 4) (hw2_out 5)
    simp [hg0'.2.2.2.2.1, hn1, hn2]
  · rw [mMatrix_apply_of_ne_of_not_adj G (hw0_out 3).symm h03_not_w0, Finset.inter_comm,
      card_inter_neighborFinset_of_eq_triple hnb_w0 (hw1_out 4).symm (hw2_out 4).symm
        hw2_ne1.symm]
    have hn1 := not_adj_of_neighborFinset_eq_triple hnb_03 (hw1_out 1) (hw1_out 4) (hw1_out 5)
    have hn2 := not_adj_of_neighborFinset_eq_triple hnb_03 (hw2_out 1) (hw2_out 4) (hw2_out 5)
    simp [hg0'.2.2.2.2.2.2.1, hn1, hn2]

omit [DecidableEq V] in
private lemma neighborFinset_eq_of_eq {x y : V} {s t : Finset V} (hxy : x = y) (hst : s = t)
    (hx : G.neighborFinset x = s) : G.neighborFinset y = t := by
  subst hxy hst; exact hx

/-- In a `k`-gadget chain (`k ≥ 2`), an external tail neighbor `w₀` of `g ⟨k - 1, _⟩ 4` paired
with an adjacent external vertex `w₁` cannot be adjacent to `g 0 0` or `g 0 1`. -/
theorem not_adj_w_head_pair_of_two_le
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {k : ℕ} (hk2 : 2 ≤ k) {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g)
    {w0 w1 : V}
    (hw0_out : w0 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g p.1 p.2))
    (hw1_out : w1 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g p.1 p.2))
    (hnb4 : G.neighborFinset (g ⟨k - 1, by omega⟩ 4) =
      {g ⟨k - 1, by omega⟩ 2, g ⟨k - 1, by omega⟩ 3, w0})
    (hw01 : G.Adj w0 w1) :
    ¬ G.Adj w0 (g ⟨0, by omega⟩ 0) ∧ ¬ G.Adj w0 (g ⟨0, by omega⟩ 1) := by
  have : NeZero k := ⟨by omega⟩
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hlast_ne0 : lastIdx ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
  have hlast_val : lastIdx.val ≠ 0 := by simp [lastIdx]; omega
  suffices hbase : ∀ {g₀ : Fin k → Fin 6 → V}, IsGadgetChain G g₀ →
      w0 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
      w1 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
      G.neighborFinset (g₀ lastIdx 4) = {g₀ lastIdx 2, g₀ lastIdx 3, w0} →
      ¬ G.Adj w0 (g₀ 0 0) by
    refine ⟨hbase hg hw0_out hw1_out hnb4, ?_⟩
    let g' : Fin k → Fin 6 → V :=
      fun j a ↦ if j.val = 0 then g j (swap0123Map a) else g j a
    have hsame : Set.range (fun p : Fin k × Fin 6 ↦ g' p.1 p.2) =
        Set.range (fun p : Fin k × Fin 6 ↦ g p.1 p.2) := by
      ext y; constructor <;> rintro ⟨⟨j, a⟩, rfl⟩
      · dsimp only [g']; split_ifs
        · exact ⟨(j, swap0123Map a), rfl⟩
        · exact ⟨(j, a), rfl⟩
      · by_cases hj0 : j.val = 0
        · exact ⟨(j, swap0123Map a), by simp only [g', hj0, ↓reduceIte, swap0123_involutive a]⟩
        · exact ⟨(j, a), by simp only [g', hj0, ↓reduceIte]⟩
    have h0v : (0 : Fin k).val = 0 := Fin.val_zero k
    have h0_eq : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (by simp)
    rw [h0_eq, show g 0 1 = g' 0 0 from by simp only [g', h0v, ↓reduceIte, swap0123Map_vals]]
    exact hbase (swapGadgetZero_isGadgetChain hg) (by rwa [hsame]) (by rwa [hsame])
      (neighborFinset_eq_of_eq
        (by dsimp only [g']; simp only [hlast_val, ↓reduceIte]; rfl)
        (by dsimp only [g']; simp only [hlast_val, ↓reduceIte]; rfl) hnb4)
  intro g₀ hg₀ hw0_out' hw1_out' hnb4' hbad
  have hg₀' := (isGadgetChain_iff G g₀).mp hg₀
  have hg0 := (isSixGadget_iff G (g₀ 0)).mp (hg₀'.2.2.1 0)
  have hnb0 := chain_interior_neighborFinset hreg hg₀ 0
  have hl_nb := chain_interior_neighborFinset hreg hg₀ lastIdx
  obtain ⟨z, ⟨hz_adj, hz_ne0, hz_ne3⟩, _⟩ :=
    existsUnique_thirdNeighbor_of_two_adj hreg hg0.2.1.symm hg0.2.2.2.1 (hg0.1.ne (by decide))
  have hnb_00 : G.neighborFinset (g₀ 0 0) = {g₀ 0 2, g₀ 0 1, w0} :=
    neighborFinset_eq_of_three_adj hreg hg0.2.2.1 hg0.2.1 hbad.symm (hg0.1.ne (by decide))
      (fun h ↦ hw0_out' ⟨(0, 2), h⟩) (fun h ↦ hw0_out' ⟨(0, 1), h⟩)
  have hnb_01 : G.neighborFinset (g₀ 0 1) = {g₀ 0 3, g₀ 0 0, z} :=
    neighborFinset_eq_of_three_adj hreg hg0.2.2.2.1 hg0.2.1.symm hz_adj
      (hg0.1.ne (by decide)) hz_ne3.symm hz_ne0.symm
  have hl4_adj_w0 : G.Adj (g₀ lastIdx 4) w0 := by
    have : w0 ∈ G.neighborFinset (g₀ lastIdx 4) := by rw [hnb4']; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hnb_w0 : G.neighborFinset w0 = {g₀ lastIdx 4, w1, g₀ 0 0} :=
    neighborFinset_eq_of_three_adj hreg hl4_adj_w0.symm hw01 hbad
      (fun h ↦ hw1_out' ⟨(lastIdx, 4), h⟩)
      (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h)).1)
      (fun h ↦ hw1_out' ⟨(0, 0), h.symm⟩)
  have h0v : (0 : Fin k).val = 0 := Fin.val_zero k
  have hl4_not_chain : ∀ a : Fin 6, ¬ G.Adj (g₀ lastIdx 4) (g₀ 0 a) := fun a hadj ↦ by
    by_cases ha01 : a = 0 ∨ a = 1
    · rcases ha01 with rfl | rfl
      · exact not_adj_of_neighborFinset_eq_triple hnb4' (y := g₀ 0 0)
          (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
          (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
          (fun h ↦ hw0_out' ⟨(0, 0), h⟩) hadj
      · exact not_adj_of_neighborFinset_eq_triple hnb4' (y := g₀ 0 1)
          (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
          (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
          (fun h ↦ hw0_out' ⟨(0, 1), h⟩) hadj
    · push Not at ha01
      obtain ⟨j', a', heq, hrel⟩ := eq_chain_neighbor_of_adj hreg hg₀ (j := (0 : Fin k)) (a := a)
        (fun _ ↦ ha01) (fun h ↦ absurd (by simpa [h0v] using h) (by omega)) hadj.symm
      have hp := Prod.mk.inj (hg₀'.2.1 heq)
      rcases hrel with ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨_, hcases⟩
      · exact hlast_ne0 hp.1
      · simp only [h0v] at h1; omega
      · exact absurd hp.2 (by rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
  have hl4_not_z : ¬ G.Adj (g₀ lastIdx 4) z := fun hadj ↦ by
    have hz_mem : z ∈ G.neighborFinset (g₀ lastIdx 4) := by
      simp [SimpleGraph.mem_neighborFinset, hadj]
    rw [hnb4'] at hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · have hm : g₀ 0 1 ∈ G.neighborFinset (g₀ lastIdx 2) := by
        simp [SimpleGraph.mem_neighborFinset, hz_adj.symm]
      rw [hl_nb.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm <;> exact hlast_ne0 (Prod.mk.inj (hg₀'.2.1 hm)).1.symm
    · have hm : g₀ 0 1 ∈ G.neighborFinset (g₀ lastIdx 3) := by
        simp [SimpleGraph.mem_neighborFinset, hz_adj.symm]
      rw [hl_nb.2.1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm <;> exact hlast_ne0 (Prod.mk.inj (hg₀'.2.1 hm)).1.symm
    · exact not_adj_of_common_neighbor_of_four_le_egirth hegirth hbad hg0.2.1 hz_adj
  have h04_not_00 : ¬ G.Adj (g₀ 0 0) (g₀ 0 4) :=
    not_adj_of_neighborFinset_eq_triple hnb_00 (hg0.1.ne (by decide))
      (hg0.1.ne (by decide)) (fun h ↦ hw0_out' ⟨(0, 4), h⟩)
  have h05_not_00 : ¬ G.Adj (g₀ 0 0) (g₀ 0 5) :=
    not_adj_of_neighborFinset_eq_triple hnb_00 (hg0.1.ne (by decide))
      (hg0.1.ne (by decide)) (fun h ↦ hw0_out' ⟨(0, 5), h⟩)
  have hinj_snd : ∀ {j₁ j₂ : Fin k} {a₁ a₂ : Fin 6}, g₀ j₁ a₁ = g₀ j₂ a₂ → a₁ = a₂ :=
    fun {j₁ j₂ a₁ a₂} h ↦ (Prod.mk.inj (@hg₀'.2.1 (j₁, a₁) (j₂, a₂) h)).2
  have h04_not_01 : ¬ G.Adj (g₀ 0 1) (g₀ 0 4) := fun h ↦ by
    have hm : g₀ 0 1 ∈ G.neighborFinset (g₀ 0 4) := by simp [SimpleGraph.mem_neighborFinset, h.symm]
    rw [(hnb0.2.2.2 (by omega)).1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm <;> exact absurd (hinj_snd hm) (by decide)
  have h05_not_01 : ¬ G.Adj (g₀ 0 1) (g₀ 0 5) := fun h ↦ by
    have hm : g₀ 0 1 ∈ G.neighborFinset (g₀ 0 5) := by simp [SimpleGraph.mem_neighborFinset, h.symm]
    rw [(hnb0.2.2.2 (by omega)).2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact absurd (hinj_snd hm) (by decide)
    · exact absurd (hinj_snd hm) (by decide)
    · have hj := congrArg Fin.val
        (Prod.mk.inj (@hg₀'.2.1 (0, 1) (⟨(0 : Fin k).val + 1, by omega⟩, 1) hm)).1
      simp only [Fin.val_zero] at hj
      omega
  exact five_submatrix_C_tail_contradiction hreg hegirth hspec
    (l2 := g₀ 0 4) (l3 := g₀ 0 5) (eA := g₀ 0 2) (eB := g₀ 0 3)
    (wA := g₀ 0 0) (wB := g₀ 0 1) (wA' := w0) (wB' := z) (x := g₀ lastIdx 4)
    (hg0.1.ne (by decide)) (hg0.1.ne (by decide))
    (not_adj_of_neighborFinset_eq_triple hnb0.1 (hg0.1.ne (by decide))
      (hg0.1.ne (by decide)) (hg0.1.ne (by decide)))
    (by rw [hnb0.1]; ext; simp [or_comm, or_left_comm])
    (by rw [hnb0.2.1]; ext; simp [or_comm, or_left_comm])
    hg0.2.1 ⟨hg0.1.ne (by decide), hg0.1.ne (by decide)⟩
    ⟨hg0.1.ne (by decide), hg0.1.ne (by decide)⟩
    ⟨h04_not_00, h05_not_00⟩ ⟨h04_not_01, h05_not_01⟩
    hnb_00 ⟨fun h ↦ hw0_out' ⟨(0, 2), h.symm⟩, fun h ↦ hw0_out' ⟨(0, 1), h.symm⟩⟩
    hnb_01 ⟨hz_ne3, hz_ne0⟩
    ⟨fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h)).1,
      fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h)).1,
      fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h)).1,
      fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h)).1⟩
    ⟨hl4_not_chain 2, hl4_not_chain 3, hl4_not_chain 0, hl4_not_chain 1⟩
    ⟨hl4_not_chain 4, hl4_not_chain 5⟩ hl4_adj_w0 hl4_not_z

/-- In a `k`-gadget chain (`k ≥ 2`), the new vertex `w₂` cannot be adjacent to `g₀ 0 0`
(`girth4Submatrix5C`). -/
theorem not_adj_w2_head_of_two_le
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {k : ℕ} (hk2 : 2 ≤ k) {g₀ : Fin k → Fin 6 → V} (hg₀ : IsGadgetChain G g₀)
    {w0 w1 w2 w3 : V}
    (hw0o : w0 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2))
    (hw1o : w1 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2))
    (hw2o : w2 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2))
    (hw3o : w3 ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2))
    (hnb4' : G.neighborFinset (g₀ ⟨k - 1, by omega⟩ 4) =
      {g₀ ⟨k - 1, by omega⟩ 2, g₀ ⟨k - 1, by omega⟩ 3, w0})
    (hnb5' : G.neighborFinset (g₀ ⟨k - 1, by omega⟩ 5) =
      {g₀ ⟨k - 1, by omega⟩ 2, g₀ ⟨k - 1, by omega⟩ 3, w1})
    (hnbw0' : G.neighborFinset w0 = {g₀ ⟨k - 1, by omega⟩ 4, w1, w2})
    (hnbw1' : G.neighborFinset w1 = {g₀ ⟨k - 1, by omega⟩ 5, w0, w3})
    (hn00 : ¬ G.Adj w0 (g₀ ⟨0, by omega⟩ 0)) (hn10 : ¬ G.Adj w1 (g₀ ⟨0, by omega⟩ 0))
    (hw01' : G.Adj w0 w1) (hw2_ne3 : w2 ≠ w3) :
    ¬ G.Adj w2 (g₀ ⟨0, by omega⟩ 0) := by
  have : NeZero k := ⟨by omega⟩
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hlast_ne0 : lastIdx ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
  have hg₀' := (isGadgetChain_iff G g₀).mp hg₀
  have hl_gad := (isSixGadget_iff G (g₀ lastIdx)).mp (hg₀'.2.2.1 lastIdx)
  have hg00 := (isSixGadget_iff G (g₀ 0)).mp (hg₀'.2.2.1 0)
  intro hbad
  have hnot_l2 : ∀ {x : V}, x ∉ Set.range (fun p : Fin k × Fin 6 ↦ g₀ p.1 p.2) →
      ¬ G.Adj x (g₀ lastIdx 2) ∧ ¬ G.Adj x (g₀ lastIdx 3) := fun hxo ↦
    ⟨fun h ↦ not_adj_chain_interior_of_notMem hreg hg₀ hxo
      (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm,
     fun h ↦ not_adj_chain_interior_of_notMem hreg hg₀ hxo
      (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm⟩
  have hl23_not_00 : ¬ G.Adj (g₀ 0 0) (g₀ lastIdx 2) ∧ ¬ G.Adj (g₀ 0 0) (g₀ lastIdx 3) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨j', a', heq, hrel⟩ := eq_chain_neighbor_of_adj hreg hg₀ (j := lastIdx) (a := 2)
        (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm
      have hp := Prod.mk.inj (hg₀'.2.1 heq)
      rcases hrel with ⟨rfl, _⟩ | ⟨_, hcases⟩ | ⟨h1, _⟩
      · exact hlast_ne0 hp.1.symm
      · exact absurd hp.2 (by rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
      · rw [← hp.1, Fin.val_zero] at h1; omega
    · obtain ⟨j', a', heq, hrel⟩ := eq_chain_neighbor_of_adj hreg hg₀ (j := lastIdx) (a := 3)
        (fun _ ↦ ⟨by decide, by decide⟩) (fun _ ↦ ⟨by decide, by decide⟩) h.symm
      have hp := Prod.mk.inj (hg₀'.2.1 heq)
      rcases hrel with ⟨rfl, _⟩ | ⟨_, hcases⟩ | ⟨h1, _⟩
      · exact hlast_ne0 hp.1.symm
      · exact absurd hp.2 (by rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
      · rw [← hp.1, Fin.val_zero] at h1; omega
  have h00_not_l45 : ¬ G.Adj (g₀ 0 0) (g₀ lastIdx 4) ∧ ¬ G.Adj (g₀ 0 0) (g₀ lastIdx 5) :=
    ⟨fun hadj ↦ not_adj_of_neighborFinset_eq_triple hnb4' (y := g₀ 0 0)
      (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
      (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
      (fun h ↦ hw0o ⟨(0, 0), h⟩) hadj.symm,
     fun hadj ↦ not_adj_of_neighborFinset_eq_triple hnb5' (y := g₀ 0 0)
      (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
      (fun h ↦ hlast_ne0 (Prod.mk.inj (hg₀'.2.1 h.symm)).1)
      (fun h ↦ hw1o ⟨(0, 0), h⟩) hadj.symm⟩
  have hnb00 : G.neighborFinset (g₀ 0 0) = {g₀ 0 1, g₀ 0 2, w2} :=
    neighborFinset_eq_of_three_adj hreg hg00.2.1 hg00.2.2.1 hbad.symm
      (hg00.1.ne (by decide)) (fun h ↦ hw2o ⟨(0, 1), h⟩) (fun h ↦ hw2o ⟨(0, 2), h⟩)
  have h00_not_w3 : ¬ G.Adj (g₀ 0 0) w3 :=
    not_adj_of_neighborFinset_eq_triple hnb00
      (fun h ↦ hw3o ⟨(0, 1), h.symm⟩) (fun h ↦ hw3o ⟨(0, 2), h.symm⟩) hw2_ne3.symm
  have hl45_not : ¬ G.Adj (g₀ lastIdx 4) (g₀ lastIdx 5) :=
    not_adj_of_neighborFinset_eq_triple hnb4' (hl_gad.1.ne (by decide))
      (hl_gad.1.ne (by decide)) (fun h ↦ hw0o ⟨(lastIdx, 5), h⟩)
  have hw2_ne1 : w2 ≠ w1 := fun h ↦ by
    have hc : (G.neighborFinset w0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg w0]
    rw [hnbw0', h, Finset.insert_comm, Finset.insert_eq_of_mem (by simp)] at hc
    have hle : ({g₀ lastIdx 4, w1} : Finset V).card ≤ 2 := Finset.card_insert_le _ _
    rw [hc] at hle; exact absurd hle (by decide)
  have hw3_ne0 : w3 ≠ w0 := fun h ↦ by
    have hc : (G.neighborFinset w1).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg w1]
    rw [hnbw1', h, Finset.insert_comm, Finset.insert_eq_of_mem (by simp)] at hc
    have hle : ({g₀ lastIdx 5, w0} : Finset V).card ≤ 2 := Finset.card_insert_le _ _
    rw [hc] at hle; exact absurd hle (by decide)
  exact five_submatrix_C_tail_contradiction hreg hegirth hspec
    (hl_gad.1.ne (by decide)) (hl_gad.1.ne (by decide)) hl45_not hnb4' hnb5' hw01'
    ⟨fun h ↦ hw0o ⟨(lastIdx, 2), h.symm⟩, fun h ↦ hw0o ⟨(lastIdx, 3), h.symm⟩⟩
    ⟨fun h ↦ hw1o ⟨(lastIdx, 2), h.symm⟩, fun h ↦ hw1o ⟨(lastIdx, 3), h.symm⟩⟩
    (hnot_l2 hw0o) (hnot_l2 hw1o)
    hnbw0' ⟨fun h ↦ hw2o ⟨(lastIdx, 4), h.symm⟩, hw2_ne1⟩
    hnbw1' ⟨fun h ↦ hw3o ⟨(lastIdx, 5), h.symm⟩, hw3_ne0⟩
    ⟨fun h ↦ hlast_ne0 (Prod.mk.inj (@hg₀'.2.1 (⟨0, by omega⟩, 0) (lastIdx, 4) h)).1.symm,
      fun h ↦ hlast_ne0 (Prod.mk.inj (@hg₀'.2.1 (⟨0, by omega⟩, 0) (lastIdx, 5) h)).1.symm,
      fun h ↦ hw0o ⟨(⟨0, by omega⟩, 0), h⟩, fun h ↦ hw1o ⟨(⟨0, by omega⟩, 0), h⟩⟩
    ⟨h00_not_l45.1, h00_not_l45.2, fun h ↦ hn00 h.symm, fun h ↦ hn10 h.symm⟩
    hl23_not_00 hbad.symm h00_not_w3

end HeadAvoidance

end Papers.arxiv_2506_05861
