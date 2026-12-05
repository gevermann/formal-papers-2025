module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v1), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Papers.arxiv_2512_17790.Counts
public import Papers.arxiv_2512_17790.PhaseCommon

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 1 Non-Failure Argument (Section 10.1)

Formalization of Subsection 10.1 (`\label{phase_1}`, "If Phase 1 fails") of Katz, Lian,
Malekshahian, and Shapiro (`arXiv:2512.17790`), proving under standard Lean axioms that whenever
`Embedding-Algorithm` runs in effective Phase 1 (`st.inPhase1Eff = true`) with nontrivial quotient
`wb.Γ ⧸ st.H'`, `Realization-Finder` never gets stuck without realizing a blueprint pair when
`Fintype.card R₀ ≥ phase1Threshold C_ram Δ * Nat.card Γ₀`.

## Main declarations

- `phase1Threshold`, `phase1Threshold_def`: the per-group-element Phase 1 vertex threshold
  `(2 * C_ram + 25 * Δ^3) * α(Δ) * β(Δ)^(2Δ) * Δ^(2β(Δ))`.
- `vertexThreshold_le_phase1Threshold`: monotonicity `vertexThreshold Δ ≤ phase1Threshold C_ram Δ`
  for `2 ≤ Δ`.
- `nonempty_blueprintRealization_phase1`: existence of a `BlueprintRealization` at multiplicity
  `st.effLam` (`= beta Δ`) for any remaining pair `pair ∈ stF.K` in effective Phase 1
  (`\label{phase_1}`).
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. Phase 1 Vertex Threshold -/

section Phase1Threshold

/-- Per-group-element Phase 1 vertex threshold
`(2 * C_ram + 25 * Δ^3) * α(Δ) * β(Δ)^(2Δ) * Δ^(2β(Δ))` (`\label{phase_1}`). -/
def phase1Threshold (C_ram Δ : ℕ) : ℕ :=
  (2 * C_ram + 25 * Δ ^ 3) * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ)

/-- Definitional unfolding of `phase1Threshold`. -/
theorem phase1Threshold_def (C_ram Δ : ℕ) :
    phase1Threshold C_ram Δ =
      (2 * C_ram + 25 * Δ ^ 3) * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) := by rfl

/-- For `2 ≤ Δ`, `vertexThreshold Δ ≤ phase1Threshold C_ram Δ`. -/
theorem vertexThreshold_le_phase1Threshold {Δ : ℕ} (hΔ : 2 ≤ Δ) (C_ram : ℕ) :
    vertexThreshold Δ ≤ phase1Threshold C_ram Δ := by
  rw [vertexThreshold_def, phase1Threshold_def]
  have h8 : 8 ≤ Δ ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hΔ 3)
  have h100 : 100 ≤ 2 * C_ram + 25 * Δ ^ 3 := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h100))

end Phase1Threshold

/-! ### 2. Arithmetic, Real-Bound, and Branch Helpers (`\label{phase_1}`) -/

section Phase1Helpers

private lemma two_mul_add_two_mul_beta_le {Δ : ℕ} :
    2 * Δ + 2 * beta Δ ≤ 42 * Δ ^ 6 := by
  rw [beta_def]
  have hpow : Δ ≤ Δ ^ 6 := Nat.le_self_pow (by omega) Δ
  omega

private lemma alpha_lt_pow_beta_add_one {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hκ : 2 ≤ κ) :
    alpha Δ < κ ^ (beta Δ + 1) ∧ 2 ≤ κ ^ (beta Δ + 1) := by
  have hαβ : alpha Δ < beta Δ + 1 := by
    rw [alpha_def, beta_def]
    have hpos : 0 < Δ ^ 6 := Nat.pow_pos (by omega)
    omega
  have hpow2 : beta Δ + 1 < 2 ^ (beta Δ + 1) := Nat.lt_pow_self one_lt_two
  have hpowκ : 2 ^ (beta Δ + 1) ≤ κ ^ (beta Δ + 1) := Nat.pow_le_pow_left hκ _
  have h2le : 2 ≤ 2 ^ (beta Δ + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ beta Δ + 1)
  exact ⟨hαβ.trans (hpow2.trans_le hpowκ), h2le.trans hpowκ⟩

private lemma two_mul_gadget_bound_le {Δ n : ℕ} (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ n) :
    2 * Δ * (beta Δ - 2 + Δ) ≤ 8 * Δ ^ 2 * n := by
  have hpow1 : Δ ≤ Δ ^ 6 := Nat.le_self_pow (by omega) Δ
  have hpow2 : Δ ^ 7 ≤ Δ ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have hβ : beta Δ - 2 + Δ ≤ 21 * Δ ^ 6 := by rw [beta_def]; omega
  calc 2 * Δ * (beta Δ - 2 + Δ)
      ≤ 2 * Δ * (21 * Δ ^ 6) := Nat.mul_le_mul_left _ hβ
    _ = 42 * Δ ^ 7 := by ring
    _ ≤ 1600 * Δ ^ 11 := by nlinarith
    _ = 8 * Δ ^ 2 * (200 * Δ ^ 9) := by ring
    _ ≤ 8 * Δ ^ 2 * n := Nat.mul_le_mul_left _ hn

private lemma phase1_card_I_ge {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀]
    [Finite Γ₀] [DecidableEq Γ₀] {c₀ : TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ) (hΔ : 2 ≤ Δ)
    (hα_wb : Nat.card Γ₀ ≤ alpha Δ * wb.size) (hR_ne : wb.R.Nonempty)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {X I : Finset R₀} {d₁ d₂ : ℕ}
    (hfind : (phase1Pool wb).card - X.card ≤ 7 * Δ ^ 3 * wb.size)
    (hd₁ : d₁ ≤ Δ) (hd₂ : d₂ ≤ Δ)
    (hI : (X.card : ℝ) / ((beta Δ : ℝ) - 1) ^ (d₁ + d₂) -
      (d₁ : ℝ) - (d₂ : ℝ) - 2 * ((beta Δ : ℝ) - 1) ≤ (I.card : ℝ)) :
    (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) /
          ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) /
          ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) -
        2 * (Δ : ℝ) - 2 * (beta Δ : ℝ) ≤ (I.card : ℝ) := by
  have hR_ge := wb.card_R_ge_of_le_alpha_mul hα_wb
  have hph1 := (card_phase1Pool_ge wb hR_ne hT_mul hα_wb h0max).2
  have hfind_r : ((phase1Pool wb).card : ℝ) - 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) ≤ (X.card : ℝ) := by
    have hc : ((phase1Pool wb).card : ℝ) ≤ (X.card : ℝ) + (7 * Δ ^ 3 * wb.size : ℕ) := by
      exact_mod_cast (by omega : (phase1Pool wb).card ≤ X.card + 7 * Δ ^ 3 * wb.size)
    push_cast at hc; linarith
  have hα_pos : (0 : ℝ) < alpha Δ := by exact_mod_cast alpha_pos (by omega)
  have hβ_ge2 : 2 ≤ beta Δ := by
    rw [beta_def]; exact (by decide : 2 ≤ 20 * 2 ^ 6).trans (by gcongr)
  have hβ_pos : (0 : ℝ) < beta Δ := by exact_mod_cast beta_pos (by omega)
  have hβ1_ge1 : (1 : ℝ) ≤ (beta Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ beta Δ := by exact_mod_cast hβ_ge2
    linarith
  have hpow_le : ((beta Δ : ℝ) - 1) ^ (d₁ + d₂) ≤ (beta Δ : ℝ) ^ (2 * Δ) := by
    have h1 : ((beta Δ : ℝ) - 1) ^ (d₁ + d₂) ≤ (beta Δ : ℝ) ^ (d₁ + d₂) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : (beta Δ : ℝ) ^ (d₁ + d₂) ≤ (beta Δ : ℝ) ^ (2 * Δ) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ beta Δ)) (by omega)
    exact h1.trans h2
  have hpow_pos : (0 : ℝ) < ((beta Δ : ℝ) - 1) ^ (d₁ + d₂) := pow_pos (by linarith) _
  have hpow2_pos : (0 : ℝ) < (beta Δ : ℝ) ^ (2 * Δ) := pow_pos hβ_pos _
  have hX_div : (X.card : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) ≤
      (X.card : ℝ) / ((beta Δ : ℝ) - 1) ^ (d₁ + d₂) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpow_pos hpow_le
  have hR_div : ((Fintype.card R₀ : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) -
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ))) / (alpha Δ : ℝ) ≤
      ((phase1Pool wb).card : ℝ) :=
    (div_le_div_of_nonneg_right hR_ge hα_pos.le).trans hph1
  have hcomb : (((Fintype.card R₀ : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) -
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ))) / (alpha Δ : ℝ) -
      7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ)) / (beta Δ : ℝ) ^ (2 * Δ) ≤
      (X.card : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) :=
    div_le_div_of_nonneg_right (by linarith) hpow2_pos.le
  have hd₁_r : (d₁ : ℝ) ≤ Δ := by exact_mod_cast hd₁
  have hd₂_r : (d₂ : ℝ) ≤ Δ := by exact_mod_cast hd₂
  have hlin : (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
      14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) /
        ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) /
        ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
      7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) =
      (((Fintype.card R₀ : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) -
        6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ))) / (alpha Δ : ℝ) -
        7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ)) / (beta Δ : ℝ) ^ (2 * Δ) := by
    field_simp
  linarith [hX_div, hI]

private lemma phase1_branchA_contradiction {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀]
    [AddCommGroup Γ₀] [Finite Γ₀] {c₀ : TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ)
    (hwb_min : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb.size ≤ wb'.size)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ)
    (hα_wb : Nat.card Γ₀ ≤ alpha Δ * wb.size)
    {H' : AddSubgroup wb.Γ} {I : Finset R₀} {S : Finset wb.Γ} {C' : R₀ → wb.Γ}
    (hI_ph1 : I ⊆ phase1Pool wb)
    (hI_lb : (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) /
          ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) /
          ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) -
        2 * (Δ : ℝ) - 2 * (beta Δ : ℝ) ≤ (I.card : ℝ))
    (hC'_ord : ∀ x ∈ I, κ • C' x ∈ H')
    (hS_card : S.card ≤ beta Δ - 1)
    (h_edge : ∀ x ∈ I, ∀ y ∈ I, ∀ hxy : x ≠ y,
      ∃ s ∈ S, (finderColoring wb H').get x y hxy = QuotientAddGroup.mk' H' (s + C' x + C' y))
    (hker_gt : κ ^ (2 * beta Δ) < Nat.card (nsmulAddMonoidHom (α := wb.Γ ⧸ H') κ).ker) :
    False := by
  classical
  have hκ2 : 2 ≤ κ := by
    by_contra hlt
    have hκ1 : κ = 1 := by omega
    subst hκ1
    have hbot : (nsmulAddMonoidHom (α := wb.Γ ⧸ H') 1).ker = ⊥ := by
      ext q; simp
    rw [hbot, Nat.card_unique, one_pow] at hker_gt
    exact lt_irrefl 1 hker_gt
  let s₁ : wb.Γ := if h : S.Nonempty then h.choose else 0
  let S₀ : Finset wb.Γ := S.image (· - s₁)
  let H''_sub : AddSubgroup wb.Γ := H' ⊔ AddSubgroup.closure (S₀ : Set wb.Γ)
  let H'' : AddSubgroup Γ₀ := H''_sub.map wb.Γ.subtype
  have hcard_H'' : Nat.card H'' = Nat.card H''_sub :=
    (Nat.card_congr (AddSubgroup.equivMapOfInjective H''_sub wb.Γ.subtype
      Subtype.coe_injective).toEquiv).symm
  have hsup := natCard_sup_closure_mul_card_ker_nsmul_le H' (by omega : 0 < κ) S₀
  have hβ_pos : 1 ≤ beta Δ := beta_pos (by omega)
  have hmul_lt : Nat.card H''_sub * κ ^ (2 * beta Δ) < wb.size * κ ^ (beta Δ - 1) := calc
    Nat.card H''_sub * κ ^ (2 * beta Δ)
      < Nat.card H''_sub * Nat.card (nsmulAddMonoidHom (α := wb.Γ ⧸ H') κ).ker :=
          Nat.mul_lt_mul_of_pos_left hker_gt Nat.card_pos
    _ ≤ Nat.card wb.Γ * κ ^ S₀.card := hsup
    _ ≤ wb.size * κ ^ (beta Δ - 1) := by
          rw [WellBehavedTuple.size_def]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hκ (card_image_le.trans hS_card))
  rw [show 2 * beta Δ = (beta Δ + 1) + (beta Δ - 1) by omega, pow_add, ← mul_assoc,
    ← hcard_H''] at hmul_lt
  have hH''_mul : Nat.card H'' * κ ^ (beta Δ + 1) < wb.size :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  obtain ⟨hα_lt, h2_le⟩ := alpha_lt_pow_beta_add_one hΔ hκ2
  have h2_H'' : 2 * Nat.card H'' ≤ wb.size := calc
    2 * Nat.card H'' = Nat.card H'' * 2 := mul_comm _ _
    _ ≤ Nat.card H'' * κ ^ (beta Δ + 1) := Nat.mul_le_mul_left _ h2_le
    _ ≤ wb.size := hH''_mul.le
  have hH''_lt_size : Nat.card H'' < wb.size := by
    have : 0 < Nat.card H'' := Nat.card_pos; omega
  have hα_H''_lt_n : alpha Δ * Nat.card H'' < Nat.card Γ₀ := calc
    alpha Δ * Nat.card H'' = Nat.card H'' * alpha Δ := mul_comm _ _
    _ ≤ Nat.card H'' * κ ^ (beta Δ + 1) := Nat.mul_le_mul_left _ hα_lt.le
    _ < wb.size := hH''_mul
    _ ≤ Nat.card Γ₀ := wb.size_le_natCard
  let wb'' : WellBehavedTuple c₀ Δ κ :=
    { R := I
      Γ := H''
      T := I.image fun x ↦ (C' x : Γ₀)
      C := fun x ↦ (C' x : Γ₀)
      s := wb.s + (s₁ : Γ₀)
      C_mem := fun x hx ↦ mem_image_of_mem _ hx
      c_correct := fun x hx y hy hxy ↦ by
        obtain ⟨si, hsi, hcol⟩ := h_edge x hx y hy hxy
        rw [finderColoring_def, EdgeLabeling.compRight_get] at hcol
        have hg_sub : (shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y) ∈ H' := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change QuotientAddGroup.mk' H'
            ((shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y)) = 0
          rw [map_sub, hcol, sub_self]
        have hd_mem : ((shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y)) +
            (si - s₁) ∈ H''_sub :=
          AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hg_sub)
            (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (mem_image_of_mem _ hsi)))
        have hxR : x ∈ wb.R := phase1Pool_subset_R wb (hI_ph1 hx)
        have hyR : y ∈ wb.R := phase1Pool_subset_R wb (hI_ph1 hy)
        have hCx0 : wb.C x = 0 := C_eq_zero_of_mem_phase1Pool wb (hI_ph1 hx)
        have hCy0 : wb.C y = 0 := C_eq_zero_of_mem_phase1Pool wb (hI_ph1 hy)
        have hc₀_eq : c₀.get x y hxy = ((shiftedEdgeColoring wb).get x y hxy : Γ₀) + wb.s := by
          rw [c₀_get_eq_shiftedEdgeColoring wb hxR hyR hxy, hCx0, hCy0, add_zero, add_zero]
        have hdiff_mem : c₀.get x y hxy - (wb.s + (s₁ : Γ₀) + (C' x : Γ₀) + (C' y : Γ₀)) ∈
            H'' := by
          refine AddSubgroup.mem_map.mpr ⟨_, hd_mem, ?_⟩
          change (((shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y)) +
            (si - s₁) : Γ₀) = _
          rw [hc₀_eq]; abel
        rw [← sub_eq_zero, ← map_sub]
        exact (QuotientAddGroup.eq_zero_iff _).mpr hdiff_mem
      T_order := fun t ht ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
        exact AddSubgroup.mem_map.mpr
          ⟨κ • C' x, AddSubgroup.mem_sup_left (hC'_ord x hx), map_nsmul wb.Γ.subtype κ (C' x)⟩
      R_size := by
        have hnot_le : ¬ (Nat.card Γ₀ : ℝ) ≤ (alpha Δ : ℝ) * (Nat.card H'' : ℝ) :=
          not_le.mpr (by exact_mod_cast hα_H''_lt_n)
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]
        have hα_pos : (0 : ℝ) < alpha Δ := by exact_mod_cast alpha_pos (by omega)
        have hβ_pos_r : (0 : ℝ) < beta Δ := by exact_mod_cast beta_pos (by omega)
        have hden_ge1 : (1 : ℝ) ≤ (alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ) := by
          have : (1 : ℝ) ≤ alpha Δ := by exact_mod_cast alpha_pos (by omega)
          have : (1 : ℝ) ≤ beta Δ := by exact_mod_cast hβ_pos
          nlinarith [one_le_pow₀ (n := 2 * Δ) this]
        have hn_sub_nn : (0 : ℝ) ≤ (Nat.card Γ₀ : ℝ) - (wb.size : ℝ) := by
          have : (wb.size : ℝ) ≤ Nat.card Γ₀ := by exact_mod_cast wb.size_le_natCard
          linarith
        have ht1 : 14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) /
            ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) ≤
            14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) :=
          div_le_self (by positivity) hden_ge1
        have hdiv_size : (Nat.card Γ₀ : ℝ) / (wb.size : ℝ) ≤
            (Nat.card Γ₀ : ℝ) / (Nat.card H'' : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by exact_mod_cast (Nat.card_pos : 0 < Nat.card H''))
            (by exact_mod_cast hH''_lt_size.le)
        have ht2 : 6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) /
            ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) ≤
            6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (Nat.card H'' : ℝ)) :=
          (div_le_self (by positivity) hden_ge1).trans
            (mul_le_mul_of_nonneg_left hdiv_size (by positivity))
        have h7_le_pow : (7 : ℝ) ≤ (beta Δ : ℝ) ^ (2 * Δ) := by
          have h7β : 7 ≤ beta Δ := by
            rw [beta_def]; exact (by decide : 7 ≤ 20 * 2 ^ 6).trans (by gcongr)
          have hβ1 : 1 ≤ beta Δ := hβ_pos
          exact_mod_cast h7β.trans (Nat.le_self_pow (by omega : 2 * Δ ≠ 0) _)
        have ht3 : 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) ≤
            (Δ : ℝ) ^ 3 * (wb.size : ℝ) := by
          rw [div_le_iff₀ (pow_pos hβ_pos_r _)]
          nlinarith [show (0 : ℝ) ≤ (Δ : ℝ) ^ 3 * (wb.size : ℝ) by positivity]
        have hwb20 : 20 * Δ ^ 3 ≤ wb.size := by
          rw [alpha_def] at hα_wb
          exact Nat.le_of_mul_le_mul_left
            ((by ring : 10 * Δ ^ 6 * (20 * Δ ^ 3) = 200 * Δ ^ 9).trans_le (hn.trans hα_wb))
            (by positivity)
        have ht4 : 2 * (Δ : ℝ) + 2 * (beta Δ : ℝ) ≤ 3 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) := by
          have hnat : 2 * Δ + 2 * beta Δ ≤ 3 * Δ ^ 3 * wb.size := calc
            2 * Δ + 2 * beta Δ ≤ 42 * Δ ^ 6 := two_mul_add_two_mul_beta_le
            _ ≤ 3 * Δ ^ 3 * (20 * Δ ^ 3) := by
                rw [show 3 * Δ ^ 3 * (20 * Δ ^ 3) = 60 * Δ ^ 6 by ring]; gcongr; decide
            _ ≤ 3 * Δ ^ 3 * wb.size := Nat.mul_le_mul_left _ hwb20
          exact_mod_cast hnat
        have h2H''_r : 2 * (Nat.card H'' : ℝ) ≤ (wb.size : ℝ) := by exact_mod_cast h2_H''
        have hdiff_size : 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) ≤
            14 * (Δ : ℝ) ^ 3 * ((wb.size : ℝ) - (Nat.card H'' : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ (Δ : ℝ) ^ 3 by positivity]
        linarith }
  have hmin := hwb_min wb''
  have hsz : wb''.size = Nat.card H'' := WellBehavedTuple.size_def wb''
  omega

private lemma phase1_branchB_contradiction {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀] [DecidableEq Γ₀]
    {c₀ : TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ) (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀)
    (hκ_le : κ ≤ Δ) (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (C_ram : ℕ) (hC_ram : 0 < C_ram)
    (hRam : ∀ N : ℕ, C_ram * Fintype.card V ≤ N →
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin (alpha Δ * beta Δ) ↦ G))
    (hR₀ : phase1Threshold C_ram Δ * Nat.card Γ₀ ≤ Fintype.card R₀)
    {H' : AddSubgroup wb.Γ} (hα_quot : Nat.card Γ₀ ≤ alpha Δ * Nat.card (wb.Γ ⧸ H'))
    {I : Finset R₀} {S T : Finset wb.Γ} {C' : R₀ → wb.Γ}
    (hI_ph1 : I ⊆ phase1Pool wb) (hT_eq : T = I.image C')
    (hI_lb : (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) /
          ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) /
          ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) -
        2 * (Δ : ℝ) - 2 * (beta Δ : ℝ) ≤ (I.card : ℝ))
    (hT_inj : Set.InjOn (QuotientAddGroup.mk' H') T) (hT_ord : ∀ t ∈ T, κ • t ∈ H')
    (hS_card : S.card ≤ beta Δ - 1)
    (h_edge : ∀ x ∈ I, ∀ y ∈ I, ∀ hxy : x ≠ y,
      ∃ s ∈ S, (finderColoring wb H').get x y hxy = QuotientAddGroup.mk' H' (s + C' x + C' y))
    (hker_le : Nat.card (nsmulAddMonoidHom (α := wb.Γ ⧸ H') κ).ker ≤ κ ^ (2 * beta Δ))
    (pair : BlueprintPair G)
    (hmono : ¬ ∃ (f : G.Copy (⊤ : SimpleGraph R₀)) (g : Γ₀),
      ∀ e : G.edgeSet, c₀ (f.mapEdgeSet e) = g) :
    False := by
  classical
  let K_ker := (nsmulAddMonoidHom (α := wb.Γ ⧸ H') κ).ker
  have hT_le_ker : T.card ≤ Nat.card K_ker := by
    let _ := Fintype.ofFinite (wb.Γ ⧸ H')
    let _ := Fintype.ofFinite K_ker
    let φ : T → K_ker := fun t ↦ ⟨QuotientAddGroup.mk' H' t.1, by
      rw [AddMonoidHom.mem_ker]; change κ • QuotientAddGroup.mk' H' t.1 = 0
      rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr (hT_ord t.1 t.2)⟩
    have hφ_inj : Function.Injective φ := fun a b h ↦
      Subtype.ext (hT_inj a.2 b.2 (congrArg Subtype.val h))
    rw [← Fintype.card_coe T, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hT_le_pow : T.card ≤ Δ ^ (2 * beta Δ) :=
    hT_le_ker.trans (hker_le.trans (Nat.pow_le_pow_left hκ_le _))
  have hI_ram_card : 2 * C_ram * Nat.card Γ₀ * Δ ^ (2 * beta Δ) ≤ I.card := by
    have hα_pos : (0 : ℝ) < alpha Δ := by exact_mod_cast alpha_pos (by omega)
    have hβ_pos : (0 : ℝ) < beta Δ := by exact_mod_cast beta_pos (by omega)
    have hden_pos : (0 : ℝ) < (alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ) :=
      mul_pos hα_pos (pow_pos hβ_pos _)
    have hden_ge1 : (1 : ℝ) ≤ (alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ) := by
      have : (1 : ℝ) ≤ alpha Δ := by exact_mod_cast alpha_pos (by omega)
      have : (1 : ℝ) ≤ beta Δ := by exact_mod_cast beta_pos (by omega)
      nlinarith [one_le_pow₀ (n := 2 * Δ) this]
    have hR₀_r : (2 * (C_ram : ℝ) + 25 * (Δ : ℝ) ^ 3) * (Δ : ℝ) ^ (2 * beta Δ) *
        (Nat.card Γ₀ : ℝ) ≤ (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) := by
      rw [le_div_iff₀ hden_pos]
      rw [phase1Threshold_def] at hR₀
      exact_mod_cast le_of_eq_of_le (by ring) hR₀
    have hn_sub_nn : (0 : ℝ) ≤ (Nat.card Γ₀ : ℝ) - (wb.size : ℝ) := by
      have : (wb.size : ℝ) ≤ Nat.card Γ₀ := by exact_mod_cast wb.size_le_natCard
      linarith
    have ht1 : 14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) /
        ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) ≤ 14 * (Δ : ℝ) ^ 3 * (Nat.card Γ₀ : ℝ) := by
      refine (div_le_self (by positivity) hden_ge1).trans ?_
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    have ht2 : 6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) /
        ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) ≤ 3 * (Δ : ℝ) ^ 3 * (Nat.card Γ₀ : ℝ) := by
      have hs1 : (1 : ℝ) ≤ wb.size := by exact_mod_cast wb.size_pos
      have hdiv : (Nat.card Γ₀ : ℝ) / (wb.size : ℝ) ≤ Nat.card Γ₀ :=
        div_le_self (Nat.cast_nonneg _) hs1
      have h6_le : (6 : ℝ) * (Δ : ℝ) ^ 2 ≤ 3 * (Δ : ℝ) ^ 3 := by
        have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        nlinarith [show (0 : ℝ) ≤ (Δ : ℝ) ^ 2 by positivity]
      exact (div_le_self (by positivity) hden_ge1).trans
        ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans
          (mul_le_mul_of_nonneg_right h6_le (Nat.cast_nonneg _)))
    have ht3 : 7 * (Δ : ℝ) ^ 3 * (wb.size : ℝ) / (beta Δ : ℝ) ^ (2 * Δ) ≤
        7 * (Δ : ℝ) ^ 3 * (Nat.card Γ₀ : ℝ) := by
      have hβ1 : (1 : ℝ) ≤ (beta Δ : ℝ) ^ (2 * Δ) :=
        one_le_pow₀ (by exact_mod_cast beta_pos (by omega))
      have hsz : (wb.size : ℝ) ≤ Nat.card Γ₀ := by exact_mod_cast wb.size_le_natCard
      exact (div_le_self (by positivity) hβ1).trans
        (mul_le_mul_of_nonneg_left hsz (by positivity))
    have ht4 : 2 * (Δ : ℝ) + 2 * (beta Δ : ℝ) ≤ (Δ : ℝ) ^ 3 * (Nat.card Γ₀ : ℝ) := by
      have hnat : 2 * Δ + 2 * beta Δ ≤ Δ ^ 3 * Nat.card Γ₀ := calc
        2 * Δ + 2 * beta Δ ≤ 42 * Δ ^ 6 := two_mul_add_two_mul_beta_le
        _ ≤ 200 * Δ ^ 12 := by
            have : Δ ^ 6 ≤ Δ ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
            nlinarith
        _ = Δ ^ 3 * (200 * Δ ^ 9) := by ring
        _ ≤ Δ ^ 3 * Nat.card Γ₀ := Nat.mul_le_mul_left _ hn
      exact_mod_cast hnat
    have hpow_ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ (2 * beta Δ) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Δ))
    have h25 : 25 * (Δ : ℝ) ^ 3 * (Nat.card Γ₀ : ℝ) ≤
        25 * (Δ : ℝ) ^ 3 * (Δ : ℝ) ^ (2 * beta Δ) * (Nat.card Γ₀ : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (Δ : ℝ) ^ 3 * (Nat.card Γ₀ : ℝ) by positivity]
    have hgoal_r : 2 * (C_ram : ℝ) * (Nat.card Γ₀ : ℝ) * (Δ : ℝ) ^ (2 * beta Δ) ≤
        (I.card : ℝ) := by linarith
    exact_mod_cast hgoal_r
  have hI_pos : 0 < I.card := by
    have hn_pos : 0 < Nat.card Γ₀ := Nat.card_pos
    have hpow_pos : 0 < Δ ^ (2 * beta Δ) := Nat.pow_pos (by omega)
    have hprod_pos : 0 < 2 * C_ram * Nat.card Γ₀ * Δ ^ (2 * beta Δ) := by positivity
    omega
  have hT_ne : T.Nonempty := by rw [hT_eq]; exact (card_pos.mp hI_pos).image C'
  obtain ⟨t₀, _, ht₀_max⟩ := exists_max_image T (fun t ↦ (I.filter fun x ↦ C' x = t).card) hT_ne
  let I_t : Finset R₀ := I.filter fun x ↦ C' x = t₀
  have hI_sum : I.card ≤ T.card * I_t.card := calc
    I.card = ∑ t ∈ T, (I.filter fun x ↦ C' x = t).card :=
        card_eq_sum_card_fiberwise fun x hx ↦ hT_eq ▸ mem_image_of_mem C' hx
    _ ≤ ∑ _t ∈ T, I_t.card := sum_le_sum fun t ht ↦ ht₀_max t ht
    _ = T.card * I_t.card := by rw [sum_const, smul_eq_mul]
  have hI_t_ge_n : 2 * C_ram * Nat.card Γ₀ ≤ I_t.card := by
    have hmul : Δ ^ (2 * beta Δ) * (2 * C_ram * Nat.card Γ₀) ≤ Δ ^ (2 * beta Δ) * I_t.card :=
      calc
        Δ ^ (2 * beta Δ) * (2 * C_ram * Nat.card Γ₀)
          = 2 * C_ram * Nat.card Γ₀ * Δ ^ (2 * beta Δ) := mul_comm _ _
        _ ≤ I.card := hI_ram_card
        _ ≤ T.card * I_t.card := hI_sum
        _ ≤ Δ ^ (2 * beta Δ) * I_t.card := Nat.mul_le_mul_right _ hT_le_pow
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  have hI_t_card : C_ram * Fintype.card V ≤ I_t.card :=
    ((Nat.mul_le_mul_left C_ram hV).trans_eq (by ring)).trans hI_t_ge_n
  let _ := Fintype.ofFinite H'
  let colors : Finset Γ₀ :=
    (S ×ˢ (Finset.univ : Finset H')).image fun p : wb.Γ × H' ↦
      wb.s + (p.1 : Γ₀) + 2 • (t₀ : Γ₀) + ((p.2 : wb.Γ) : Γ₀)
  have hH'_le_alpha : Nat.card H' ≤ alpha Δ := by
    have hlag : Nat.card H' * Nat.card (wb.Γ ⧸ H') = wb.size := by
      rw [WellBehavedTuple.size_def, ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
    have hq_pos : 0 < Nat.card (wb.Γ ⧸ H') := Nat.card_pos
    exact Nat.le_of_mul_le_mul_right
      (hlag.trans_le (wb.size_le_natCard.trans hα_quot)) hq_pos
  have hcol_le : colors.card ≤ alpha Δ * beta Δ := calc
    colors.card ≤ (S ×ˢ (Finset.univ : Finset H')).card := card_image_le
    _ = S.card * Fintype.card H' := by rw [card_product, card_univ]
    _ = S.card * Nat.card H' := by rw [Nat.card_eq_fintype_card]
    _ ≤ beta Δ * alpha Δ := Nat.mul_le_mul (hS_card.trans (Nat.sub_le _ 1)) hH'_le_alpha
    _ = alpha Δ * beta Δ := mul_comm _ _
  have hmem_colors : ∀ {x y : R₀}, x ∈ I_t → y ∈ I_t → ∀ hxy : x ≠ y,
      c₀.get x y hxy ∈ colors := by
    intro x y hx hy hxy
    have hxI : x ∈ I := (mem_filter.mp hx).1
    have hyI : y ∈ I := (mem_filter.mp hy).1
    have hxC : C' x = t₀ := (mem_filter.mp hx).2
    have hyC : C' y = t₀ := (mem_filter.mp hy).2
    obtain ⟨si, hsi, hcol⟩ := h_edge x hxI y hyI hxy
    rw [finderColoring_def, EdgeLabeling.compRight_get] at hcol
    have hh_mem : (shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y) ∈ H' := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' H'
        ((shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y)) = 0
      rw [map_sub, hcol, sub_self]
    refine mem_image.mpr ⟨(si, ⟨_, hh_mem⟩), mem_product.mpr ⟨hsi, mem_univ _⟩, ?_⟩
    have hxR : x ∈ wb.R := phase1Pool_subset_R wb (hI_ph1 hxI)
    have hyR : y ∈ wb.R := phase1Pool_subset_R wb (hI_ph1 hyI)
    have hCx0 : wb.C x = 0 := C_eq_zero_of_mem_phase1Pool wb (hI_ph1 hxI)
    have hCy0 : wb.C y = 0 := C_eq_zero_of_mem_phase1Pool wb (hI_ph1 hyI)
    change wb.s + (si : Γ₀) + 2 • (t₀ : Γ₀) +
      (((shiftedEdgeColoring wb).get x y hxy - (si + C' x + C' y) : wb.Γ) : Γ₀) = c₀.get x y hxy
    rw [c₀_get_eq_shiftedEdgeColoring wb hxR hyR hxy, hCx0, hCy0, hxC, hyC]
    push_cast; rw [two_nsmul]; abel
  let e_t : Fin I_t.card ≃ ↥I_t := I_t.equivFin.symm
  let e_col : ↥colors ≃ Fin colors.card := colors.equivFin
  let f_col : (i j : Fin I_t.card) → (⊤ : SimpleGraph (Fin I_t.card)).Adj i j →
      Fin (alpha Δ * beta Δ) := fun i j hij ↦
    Fin.castLE hcol_le (e_col ⟨c₀.get (e_t i).1 (e_t j).1
      (fun h ↦ hij (e_t.injective (Subtype.ext h))),
      hmem_colors (e_t i).2 (e_t j).2 _⟩)
  let col : (⊤ : SimpleGraph (Fin I_t.card)).EdgeLabeling (Fin (alpha Δ * beta Δ)) :=
    EdgeLabeling.mk f_col fun i j hij ↦ by
      dsimp only [f_col]
      congr 1; apply congrArg e_col; apply Subtype.ext
      exact c₀.get_comm _ _ _
  obtain ⟨k₀, ⟨g_copy⟩⟩ := (isEdgeRamsey_iff.mp (hRam I_t.card hI_t_card)) col
  let emb_R₀ : (⊤ : SimpleGraph (Fin I_t.card)).Copy (⊤ : SimpleGraph R₀) :=
    ⟨⟨fun i ↦ (e_t i).1, fun hij ↦ Subtype.val_injective.ne (e_t.injective.ne hij)⟩,
      Subtype.val_injective.comp e_t.injective⟩
  let f : G.Copy (⊤ : SimpleGraph R₀) := emb_R₀.comp ((Copy.ofLE _ ⊤ le_top).comp g_copy)
  have hf_eq : ∀ u v : V, ∀ huv : G.Adj u v,
      ∃ hne : (e_t (g_copy u)).1 ≠ (e_t (g_copy v)).1,
      c₀ (f.mapEdgeSet ⟨s(u, v), huv⟩) = c₀.get (e_t (g_copy u)).1 (e_t (g_copy v)).1 hne ∧
        Fin.castLE hcol_le (e_col ⟨c₀.get (e_t (g_copy u)).1 (e_t (g_copy v)).1 hne,
          hmem_colors (e_t (g_copy u)).2 (e_t (g_copy v)).2 hne⟩) = k₀ := by
    intro u v huv
    have hadj : (col.labelGraph k₀).Adj (g_copy u) (g_copy v) := g_copy.toHom.map_adj huv
    obtain ⟨hij, hcol_k⟩ := (EdgeLabeling.labelGraph_adj _ _).mp hadj
    have hne : (e_t (g_copy u)).1 ≠ (e_t (g_copy v)).1 :=
      fun h ↦ hij (e_t.injective (Subtype.ext h))
    refine ⟨hne, rfl, ?_⟩
    change col.get (g_copy u) (g_copy v) hij = k₀ at hcol_k
    rw [EdgeLabeling.get_mk] at hcol_k
    exact hcol_k
  let e₀ : G.edgeSet := ⟨s(pair.fst.freeVertex, pair.snd.freeVertex), pair.adj⟩
  obtain ⟨hne₀, hval₀, hk₀⟩ := hf_eq pair.fst.freeVertex pair.snd.freeVertex pair.adj
  refine hmono ⟨f, c₀ (f.mapEdgeSet e₀), fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with | hf u v =>
  obtain ⟨hne, hval, hk⟩ := hf_eq u v he
  rw [hval, hval₀]
  have heq : (⟨c₀.get (e_t (g_copy u)).1 (e_t (g_copy v)).1 hne,
      hmem_colors (e_t (g_copy u)).2 (e_t (g_copy v)).2 hne⟩ : ↥colors) =
      ⟨c₀.get (e_t (g_copy pair.fst.freeVertex)).1 (e_t (g_copy pair.snd.freeVertex)).1 hne₀,
        hmem_colors (e_t (g_copy pair.fst.freeVertex)).2
          (e_t (g_copy pair.snd.freeVertex)).2 hne₀⟩ :=
    e_col.injective (Fin.castLE_injective hcol_le (hk.trans hk₀.symm))
  exact congrArg Subtype.val heq

end Phase1Helpers

/-! ### 3. Phase 1 Realization Non-Failure Theorem (`\label{phase_1}`) -/

section Phase1Theorem

/-- **Subsection `\ref{phase_1}` (If Phase 1 fails)**: during `Embedding-Algorithm` in effective
Phase 1 (`st.inPhase1Eff = true`) with nontrivial quotient `wb.Γ ⧸ st.H'`, any remaining blueprint
pair `pair ∈ stF.K` admits a `BlueprintRealization` on `stF.R` at multiplicity `st.effLam`
(`= beta Δ`). -/
theorem nonempty_blueprintRealization_phase1
    {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀] [DecidableEq Γ₀]
    {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ)
    (hwb_min : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb.size ≤ wb'.size)
    (hΔ : 2 ≤ Δ) (hn : 200 * Δ ^ 9 ≤ Nat.card Γ₀) (hκ : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (C_ram : ℕ) (hC_ram : 0 < C_ram)
    (hRam : ∀ N : ℕ, C_ram * Fintype.card V ≤ N →
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin (alpha Δ * beta Δ) ↦ G))
    (hR₀ : phase1Threshold C_ram Δ * Nat.card Γ₀ ≤ Fintype.card R₀)
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)}
    {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
    {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)}
    (hdeg : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ ∧
      Nat.gcd (Nat.gcd p.type₁ p.type₂) (Nat.card Γ₀) = κ)
    (hP0_κ : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ ∧ Disjoint (P0.part u \ {u}) p.vertices)
    (hT_mul : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (h0max : wb.R.Nonempty → ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card)
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (heff : st.inPhase1Eff = true) (hm : 1 < Nat.card (wb.Γ ⧸ st.H'))
    [DecidableEq (wb.Γ ⧸ st.H')] {stF : FinderState wb P0 st.effPool st.K}
    (f_run : FinderRun wb P0 st.H' st.effPool st.K st.effLam Δ
      (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj) stF)
    (hno_coset : ¬ HasNontrivialCoset (evalSet wb.Γ st.H' (finderColoring wb st.H') wb.C stF.F))
    {pair : BlueprintPair G} (hpair : pair ∈ stF.K)
    (hmono : ¬ ∃ (f : G.Copy (⊤ : SimpleGraph R₀)) (g : Γ₀),
      ∀ e : G.edgeSet, c₀ (f.mapEdgeSet e) = g) :
    Nonempty (BlueprintRealization wb.Γ st.H' stF.R (finderColoring wb st.H') wb.C pair P0
      st.effLam) := by
  by_contra hno
  have hlam : st.effLam = beta Δ := st.effLam_of_inPhase1Eff heff
  have hno_emp : IsEmpty
      (BlueprintRealization wb.Γ st.H' stF.R (finderColoring wb st.H') wb.C pair P0 (beta Δ)) :=
    not_nonempty_iff.mp (hlam ▸ hno)
  have hR₀_v : 100 * alpha Δ * (beta Δ) ^ (2 * Δ) * Δ ^ (2 * beta Δ) * Nat.card Γ₀ ≤
      Fintype.card R₀ := by
    rw [← vertexThreshold_def]
    exact (Nat.mul_le_mul_right _ (vertexThreshold_le_phase1Threshold hΔ C_ram)).trans hR₀
  have hdeg_pair : ∀ p ∈ K₀, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ :=
    fun p hp ↦ ⟨(hdeg p hp).1, (hdeg p hp).2.1⟩
  have hP0_card : ∀ p ∈ K₀, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ :=
    fun p hp u hu ↦ (hP0_κ p hp u hu).1
  have hX_size := run.eight_mul_sq_card_le_finder_R hR₀_v hΔ hn hκ hκ_le hdeg_pair hP0_card
    hT_mul h0max hm f_run hno_coset
  have hstF_ph1 : stF.R ⊆ phase1Pool wb :=
    stF.R_sub.trans (st.effPool_subset_phase1_of_inPhase1Eff heff)
  have hC0 : ∀ x ∈ stF.R, wb.C x = 0 := fun x hx ↦ C_eq_zero_of_mem_phase1Pool wb (hstF_ph1 hx)
  have hpairK : pair ∈ K₀ := sdiff_subset (st.K_eq ▸ sdiff_subset (stF.K_eq ▸ hpair))
  have hX_classes : ∀ v ∈ stF.R,
      2 * Δ * (beta Δ - 2 + Δ) ≤ #(stF.R.filter fun w ↦ wb.C w = wb.C v) := by
    intro v hv
    rw [filter_eq_self.mpr fun w hw ↦ (hC0 w hw).trans (hC0 v hv).symm]
    exact (two_mul_gadget_bound_le hΔ hn).trans hX_size
  have hβ2 : 2 ≤ beta Δ := by
    rw [beta_def]; exact (by decide : 2 ≤ 20 * 2 ^ 6).trans (by gcongr)
  obtain ⟨hno_s₁, hno_s₂, hno_gad⟩ := no_gadgets_of_no_blueprintRealization wb.Γ st.H' stF.R
    (finderColoring wb st.H') wb.C pair P0 hΔ hβ2 (hdeg pair hpairK).1 (hdeg pair hpairK).2.1
    hκ hκ_le (fun u hu ↦ (hP0_κ pair hpairK u hu).1) (fun u hu ↦ (hP0_κ pair hpairK u hu).2)
    hX_classes hno_emp
  obtain ⟨I, S, T, C', hI_sub, hT_eq, _, hI_real, hT_inj, hT_ord, hC'_ord, hS_card, _,
      h_edge⟩ := exists_phase_coloring_of_no_gadgets wb.Γ st.H' stF.R (finderColoring wb st.H')
    wb.C pair.commonCard_add_one_le_type₁ pair.commonCard_add_one_le_type₂ hβ2
    (hdeg pair hpairK).2.2 ⟨0, hC0⟩ hno_s₁ hno_s₂ hno_gad
  have hα_quot : Nat.card Γ₀ ≤ alpha Δ * Nat.card (wb.Γ ⧸ st.H') :=
    ((AlgoPhaseState.inPhase1Eff_eq_true_iff st).mp heff).2
  have hα_wb : Nat.card Γ₀ ≤ alpha Δ * wb.size := by
    have hq_le : Nat.card (wb.Γ ⧸ st.H') ≤ wb.size := by
      have hlag : Nat.card st.H' * Nat.card (wb.Γ ⧸ st.H') = wb.size := by
        rw [WellBehavedTuple.size_def, ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
      exact (Nat.le_mul_of_pos_left _ Nat.card_pos).trans_eq hlag
    exact hα_quot.trans (Nat.mul_le_mul_left _ hq_le)
  have hR_ne : wb.R.Nonempty := by
    have hpos : 0 < 8 * Δ ^ 2 * Nat.card Γ₀ := Nat.mul_pos (by positivity) Nat.card_pos
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le hpos hX_size)
    exact ⟨x, phase1Pool_subset_R wb (hstF_ph1 hx)⟩
  have hfind := run.phase1_card_finder_R_sub_le hΔ hκ hκ_le hn hdeg_pair hP0_card heff f_run
    hno_coset
  have hI_lb := phase1_card_I_ge wb hΔ hα_wb hR_ne hT_mul (h0max hR_ne) hfind
    (hdeg pair hpairK).1 (hdeg pair hpairK).2.1 hI_real
  have hI_ph1 : I ⊆ phase1Pool wb := hI_sub.trans hstF_ph1
  by_cases hker : κ ^ (2 * beta Δ) < Nat.card (nsmulAddMonoidHom (α := wb.Γ ⧸ st.H') κ).ker
  · exact phase1_branchA_contradiction wb hwb_min hΔ hn hκ hα_wb hI_ph1 hI_lb hC'_ord hS_card
      h_edge hker
  · exact phase1_branchB_contradiction wb hΔ hn hκ_le hV C_ram hC_ram hRam hR₀ hα_quot hI_ph1
      hT_eq hI_lb hT_inj hT_ord hS_card h_edge (Nat.le_of_not_lt hker) pair hmono

end Phase1Theorem

end Papers.arxiv_2512_17790

end
