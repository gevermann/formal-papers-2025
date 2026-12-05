module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.TowerCollapse

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exact Dual-TBA Impurity and Saddle-Point Free-Energy Collapses

This module applies the general-`k` real-space dual-TBA kernel collapses of `TowerCollapse.lean` and
the `n = 1` dual-TBA identity of `TBAEquations.lean` in the physical `L^∞_x ℓ^1_n` class to prove
the exact collapsed free-energy identities across all four phases (Kondo real and imaginary `d`,
YSR I, YSR II, and unscreened local moment), the fixed odd-`N` sector, and the saddle-point spin
free energy.

## Main results

- **Kondo phase and saddle-point collapses**: `kondoImpurityFreeEnergyReal_collapse`,
  `kondoImpurityFreeEnergyImag_collapse`, `saddleFreeEnergy`, `saddleFreeEnergy_collapse`.
- **YSR I collapses**: `ysrITower2FreeEnergy_collapse`, `ysrITower1FreeEnergy_collapse`.
- **General `δ > 1` three-tower collapses**: `splitTower1FreeEnergy_collapse`,
  `splitTower2FreeEnergy_collapse`, `splitTower2FreeEnergy_ysrII_collapse`,
  `splitTower3FreeEnergy_collapse`, `splitTower3FreeEnergy_ysrII_collapse`.
- **Fixed odd-`N` corollaries**: `fixedNYsrITower1FreeEnergy_collapse`,
  `fixedNYsrITower2FreeEnergy_collapse`, `fixedNYsrIITower1FreeEnergy_collapse`,
  `fixedNYsrIITower2FreeEnergy_collapse`, `fixedNYsrIITower3FreeEnergy_collapse`.
- **Bounded physical witness**: `satisfiesPreTBA_kondoCollapse_witness`.

## Source correspondence

- `main.tex`, Eqs. (9)--(10) and Sections S.2, S.4
  (`lines 209, 214--216, 254--281, 728--739, 825--911, 961--973, 1054--1086`).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### 1. Private Integrability and Summability Helpers -/

private lemma kondoRealWeight_eq_takahashi (d x : ℝ) :
    1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d)) =
      2 * takahashiKernel (d - x) + 2 * takahashiKernel (-d - x) := by
  simp only [takahashiKernel_def]
  have h1 : Real.cosh (Real.pi * (d - x)) = Real.cosh (Real.pi * (x - d)) := by
    rw [← Real.cosh_neg (Real.pi * (x - d))]; congr 1; ring
  have h2 : Real.cosh (Real.pi * (-d - x)) = Real.cosh (Real.pi * (x + d)) := by
    rw [← Real.cosh_neg (Real.pi * (x + d))]; congr 1; ring
  rw [h1, h2]
  field_simp [(Real.cosh_pos (Real.pi * (x - d))).ne', (Real.cosh_pos (Real.pi * (x + d))).ne']
  ring

private lemma integrable_kondoRealWeight (d : ℝ) :
    Integrable (fun x : ℝ ↦
      1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d))) := by
  have h1 : Integrable (fun x : ℝ ↦ 2 * takahashiKernel (d - x)) :=
    (integrable_takahashiKernel.comp_sub_left d).const_mul 2
  have h2 : Integrable (fun x : ℝ ↦ 2 * takahashiKernel (-d - x)) :=
    (integrable_takahashiKernel.comp_sub_left (-d)).const_mul 2
  exact (h1.add h2).congr (.of_forall fun x ↦ by
    simp only [Pi.add_apply, kondoRealWeight_eq_takahashi])

private lemma cos_pi_mul_ne_of_abs_lt_half' {ζ : ℝ} (hζ : |ζ| < 1 / 2) :
    Real.cos (Real.pi * ζ) ≠ 0 := by
  rw [abs_lt] at hζ
  exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'

private lemma preTBA_sub_meas_and_bdd {T : ℝ} {g η : ℕ → ℝ → ℝ}
    (hPre : SatisfiesPreTBA T g η)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n)
    {m : ℕ} (hm : 1 ≤ m) :
    AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + η m x) - g m x / T) volume ∧
      ∀ x : ℝ, ‖Real.log (1 + η m x) - g m x / T‖ ≤
        (2 * (m : ℝ)) * ∑' n : ℕ, if n = 0 then 0 else C n := by
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  obtain ⟨hsumm, hmeas, _, _, _⟩ := takahashiOpA_tsum_bdd_props hR_meas hC_sum hR_bdd
  have hL_pt : ∀ x : ℝ, Real.log (1 + η m x) - g m x / T =
      ∑' n : ℕ, if n = 0 then 0 else takahashiOpA m n (R n) x :=
    fun x ↦ sub_eq_of_eq_add' ((satisfiesPreTBA_iff T g η).mp hPre m hm x)
  refine ⟨(funext hL_pt : (fun x : ℝ ↦ Real.log (1 + η m x) - g m x / T) = _) ▸ hmeas m,
    fun x ↦ ?_⟩
  rw [hL_pt x]
  have hbd : ∀ n : ℕ, ‖if n = 0 then 0 else takahashiOpA m n (R n) x‖ ≤
      (2 * (m : ℝ)) * (if n = 0 then 0 else C n) := fun n ↦
    (takahashiOpA_term_norm_le_bdd m hR_meas hR_bdd n x).trans <| by
      by_cases hn : n = 0
      · simp [hn]
      · have hCn : 0 ≤ C n := (norm_nonneg (R n 0)).trans (hR_bdd n (by omega) 0)
        have hmin : (min m n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.min_le_left m n
        simp only [hn, ↓reduceIte]; nlinarith
  exact (norm_tsum_le_tsum_norm (hsumm m x).norm).trans
    (((hsumm m x).norm.tsum_le_tsum hbd (hC_sum.mul_left _)).trans_eq tsum_mul_left)

private lemma integrable_shiftedSech_mul_log_preTBA {T ζ : ℝ} (hT : T ≠ 0) (hζ : |ζ| < 1 / 2)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n)
    {m : ℕ} (hm : 1 ≤ m)
    (hg : Integrable (fun x : ℝ ↦ shiftedSechKernel ζ x * g m x)) :
    Integrable (fun x : ℝ ↦ shiftedSechKernel ζ x * Real.log (1 + η m x)) := by
  obtain ⟨hL_m, hL_b⟩ := preTBA_sub_meas_and_bdd hPre hR_meas hC_sum hR_bdd hm
  have hcos := cos_pi_mul_ne_of_abs_lt_half' hζ
  have h1 : Integrable (fun x : ℝ ↦
      shiftedSechKernel ζ x * (Real.log (1 + η m x) - g m x / T)) := by
    simpa only [mul_comm] using
      (integrable_shiftedSechKernel hcos).bdd_mul hL_m (.of_forall hL_b)
  have h2 : Integrable (fun x : ℝ ↦ (1 / T) * (shiftedSechKernel ζ x * g m x)) :=
    hg.const_mul (1 / T)
  exact (h1.fun_add h2).congr (.of_forall fun x ↦ by dsimp only; field_simp [hT]; ring)

private lemma integral_shiftedSech_sub_g_preTBA {T ζ : ℝ} (hT : T ≠ 0) (hζ : |ζ| < 1 / 2)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n)
    {m : ℕ} (hm : 1 ≤ m)
    (hg : Integrable (fun x : ℝ ↦ shiftedSechKernel ζ x * g m x)) :
    (∫ x : ℝ, shiftedSechKernel ζ x * (Real.log (1 + η m x) - g m x / T)) =
      (∫ x : ℝ, shiftedSechKernel ζ x * Real.log (1 + η m x)) -
        (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ x * g m x := by
  have hlog := integrable_shiftedSech_mul_log_preTBA hT hζ hPre hR_meas hC_sum hR_bdd hm hg
  have hg' : Integrable (fun x : ℝ ↦ shiftedSechKernel ζ x * (g m x / T)) :=
    (hg.div_const T).congr (.of_forall fun x ↦ by dsimp only; ring)
  rw [show (fun x : ℝ ↦ shiftedSechKernel ζ x * (Real.log (1 + η m x) - g m x / T)) =
      fun x ↦ shiftedSechKernel ζ x * Real.log (1 + η m x) -
        shiftedSechKernel ζ x * (g m x / T) from funext fun x ↦ by ring,
    integral_sub hlog hg',
    show (fun x : ℝ ↦ shiftedSechKernel ζ x * (g m x / T)) =
      fun x ↦ (1 / T) * (shiftedSechKernel ζ x * g m x) from funext fun x ↦ by ring,
    integral_const_mul]

private lemma integrable_cauchyKernel_pair_mul_bdd (α β : ℝ) {f : ℝ → ℝ} {C : ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) :
    Integrable (fun x : ℝ ↦ (cauchyKernel α x + cauchyKernel β x) * f x) := by
  have h1 : Integrable (fun x : ℝ ↦ cauchyKernel α x * f x) :=
    (integrable_cauchyKernel_mul_bdd hf_m hf_b α 0).congr
      (.of_forall fun x ↦ by dsimp only; rw [zero_sub, cauchyKernel_neg])
  have h2 : Integrable (fun x : ℝ ↦ cauchyKernel β x * f x) :=
    (integrable_cauchyKernel_mul_bdd hf_m hf_b β 0).congr
      (.of_forall fun x ↦ by dsimp only; rw [zero_sub, cauchyKernel_neg])
  exact (h1.add h2).congr (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

private lemma summable_cauchyKernel_nat_shift {R : ℕ → ℝ → ℝ}
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (R n) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖R n x‖ ≤ C n) (μ : ℝ) :
    Summable (fun n : ℕ ↦ ∫ x : ℝ, cauchyKernel (n : ℝ) (μ - x) * R n x) := by
  refine hC_sum.of_norm_bounded fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [cauchyKernel_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hCn : 0 ≤ C n := (norm_nonneg (R n 0)).trans (hR_bdd n hn1 0)
    simp only [hn, ↓reduceIte]
    simpa only [bracketOp_def] using
      bracketOp_norm_le_bdd (α := (n : ℝ)) hCn (hR_meas n hn1) (hR_bdd n hn1) μ

private lemma summable_cauchyKernel_pair_shift {R : ℕ → ℝ → ℝ}
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (R n) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖R n x‖ ≤ C n) (α : ℝ) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else
      ∫ x : ℝ, (cauchyKernel ((n : ℝ) + α) x + cauchyKernel ((n : ℝ) - α) x) * R n x) := by
  refine (hC_sum.mul_left 2).of_norm_bounded fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hCn : 0 ≤ C n := (norm_nonneg (R n 0)).trans (hR_bdd n hn1 0)
    have h1 : Integrable (fun x : ℝ ↦ cauchyKernel ((n : ℝ) + α) x * R n x) :=
      (integrable_cauchyKernel_mul_bdd (hR_meas n hn1) (hR_bdd n hn1) ((n : ℝ) + α) 0).congr
        (.of_forall fun x ↦ by dsimp only; rw [zero_sub, cauchyKernel_neg])
    have h2 : Integrable (fun x : ℝ ↦ cauchyKernel ((n : ℝ) - α) x * R n x) :=
      (integrable_cauchyKernel_mul_bdd (hR_meas n hn1) (hR_bdd n hn1) ((n : ℝ) - α) 0).congr
        (.of_forall fun x ↦ by dsimp only; rw [zero_sub, cauchyKernel_neg])
    have hsplit : (∫ x : ℝ, (cauchyKernel ((n : ℝ) + α) x + cauchyKernel ((n : ℝ) - α) x) * R n x) =
        bracketOp ((n : ℝ) + α) (R n) 0 + bracketOp ((n : ℝ) - α) (R n) 0 := by
      rw [show (fun x : ℝ ↦ (cauchyKernel ((n : ℝ) + α) x + cauchyKernel ((n : ℝ) - α) x) * R n x) =
          fun x ↦ cauchyKernel ((n : ℝ) + α) x * R n x + cauchyKernel ((n : ℝ) - α) x * R n x from
          funext fun x ↦ add_mul _ _ _, integral_add h1 h2, bracketOp_def, bracketOp_def]
      congr 1 <;> exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [zero_sub, cauchyKernel_neg])
    simp only [hn, ↓reduceIte, hsplit]
    have hb1 := bracketOp_norm_le_bdd (α := (n : ℝ) + α) hCn (hR_meas n hn1) (hR_bdd n hn1) 0
    have hb2 := bracketOp_norm_le_bdd (α := (n : ℝ) - α) hCn (hR_meas n hn1) (hR_bdd n hn1) 0
    exact (norm_add_le _ _).trans (by linarith)

/-! ### 2. Kondo Phase and Saddle-Point Free-Energy Collapses -/

/-- Exact dual-TBA collapse of the Kondo-phase impurity free energy for real `d`
(`main.tex:209, 736`). -/
theorem kondoImpurityFreeEnergyReal_collapse {T d : ℝ} (hT : T ≠ 0) {g η : ℕ → ℝ → ℝ}
    (hPre : SatisfiesPreTBA T g η)
    (hg1 : Integrable (fun x : ℝ ↦
      (1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d))) * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    kondoImpurityFreeEnergyReal T d (η 1) +
      (1 / 4) * ∫ x : ℝ,
        (1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d))) * g 1 x =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel (n : ℝ) (x + d) + cauchyKernel (n : ℝ) (x - d)) *
          Real.log (1 + (η n x)⁻¹) := by
  let W : ℝ → ℝ := fun x ↦ 1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d))
  let L₁ : ℝ → ℝ := fun x ↦ Real.log (1 + η 1 x) - g 1 x / T
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  obtain ⟨hL1_m, hL1_b⟩ := preTBA_sub_meas_and_bdd hPre hR_meas hC_sum hR_bdd (le_refl 1)
  have hWL_int : Integrable (fun x : ℝ ↦ W x * L₁ x) := by
    simpa only [mul_comm] using (integrable_kondoRealWeight d).bdd_mul hL1_m (.of_forall hL1_b)
  have hWlog_int : Integrable (fun x : ℝ ↦ W x * Real.log (1 + η 1 x)) :=
    (hWL_int.fun_add (hg1.const_mul (1 / T))).congr (.of_forall fun x ↦ by
      dsimp only [W, L₁]; field_simp [hT]; ring)
  have hLHS : kondoImpurityFreeEnergyReal T d (η 1) + (1 / 4) * ∫ x : ℝ, W x * g 1 x =
      -(T / 4) * ∫ x : ℝ, W x * L₁ x := by
    have hg1' : Integrable (fun x : ℝ ↦ W x * (g 1 x / T)) :=
      (hg1.div_const T).congr (.of_forall fun x ↦ by dsimp only [W]; ring)
    have hs_alg : ∀ a b : ℝ, -(T / 4) * a + (1 / 4) * b = -(T / 4) * (a - (1 / T) * b) :=
      fun a b ↦ by field_simp [hT]; ring
    calc
      kondoImpurityFreeEnergyReal T d (η 1) + (1 / 4) * ∫ x : ℝ, W x * g 1 x
        = -(T / 4) * ((∫ x : ℝ, W x * Real.log (1 + η 1 x)) -
              (1 / T) * (∫ x : ℝ, W x * g 1 x)) := by
            rw [kondoImpurityFreeEnergyReal_def]; exact hs_alg _ _
      _ = -(T / 4) * ((∫ x : ℝ, W x * Real.log (1 + η 1 x)) -
              ∫ x : ℝ, W x * (g 1 x / T)) := by
            rw [show (fun x ↦ W x * (g 1 x / T)) =
                fun x ↦ (1 / T) * (W x * g 1 x) from funext fun x ↦ by ring,
              integral_const_mul]
      _ = -(T / 4) * ∫ x : ℝ, W x * L₁ x := by
            rw [← integral_sub hWlog_int hg1']
            exact congrArg (-(T / 4) * ·)
              (integral_congr_ae (.of_forall fun x ↦ by dsimp only [W, L₁]; ring))
  have hW_tak : ∫ x : ℝ, W x * L₁ x = 2 * takahashiOp L₁ d + 2 * takahashiOp L₁ (-d) := by
    have hi1 : Integrable (fun x : ℝ ↦ 2 * takahashiKernel (d - x) * L₁ x) :=
      ((integrable_takahashiKernel_mul_bdd hL1_m hL1_b d).const_mul 2).congr
        (.of_forall fun x ↦ by ring)
    have hi2 : Integrable (fun x : ℝ ↦ 2 * takahashiKernel (-d - x) * L₁ x) :=
      ((integrable_takahashiKernel_mul_bdd hL1_m hL1_b (-d)).const_mul 2).congr
        (.of_forall fun x ↦ by ring)
    rw [show (fun x : ℝ ↦ W x * L₁ x) =
        fun x ↦ 2 * takahashiKernel (d - x) * L₁ x + 2 * takahashiKernel (-d - x) * L₁ x from
        funext fun x ↦ by dsimp [W]; rw [kondoRealWeight_eq_takahashi d x]; ring,
      integral_add hi1 hi2,
      show (fun x : ℝ ↦ 2 * takahashiKernel (d - x) * L₁ x) =
        fun x ↦ 2 * (takahashiKernel (d - x) * L₁ x) from funext fun x ↦ by ring,
      show (fun x : ℝ ↦ 2 * takahashiKernel (-d - x) * L₁ x) =
        fun x ↦ 2 * (takahashiKernel (-d - x) * L₁ x) from funext fun x ↦ by ring,
      integral_const_mul, integral_const_mul, ← takahashiOp_def, ← takahashiOp_def]
  have hd1 := dualTBA_one_of_satisfiesPreTBA hPre hR_meas hC_sum hR_bdd d
  have hd2 := dualTBA_one_of_satisfiesPreTBA hPre hR_meas hC_sum hR_bdd (-d)
  have hs1 := summable_cauchyKernel_nat_shift hR_meas hC_sum hR_bdd d
  have hs2 := summable_cauchyKernel_nat_shift hR_meas hC_sum hR_bdd (-d)
  have hsum_add : takahashiOp L₁ d + takahashiOp L₁ (-d) =
      ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel (n : ℝ) (x + d) + cauchyKernel (n : ℝ) (x - d)) * R n x := by
    rw [show L₁ = fun x ↦ Real.log (1 + η 1 x) - g 1 x / T from rfl, hd1, hd2, ← hs1.tsum_add hs2]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [cauchyKernel_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hkc : ∀ c : ℝ, Integrable (fun x : ℝ ↦ cauchyKernel (n : ℝ) (c - x) * R n x) :=
        fun c ↦ integrable_cauchyKernel_mul_bdd (hR_meas n hn1) (hR_bdd n hn1) (n : ℝ) c
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, ← integral_add (hkc d) (hkc (-d))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [show d - x = -(x - d) by ring, show -d - x = -(x + d) by ring, cauchyKernel_neg,
        cauchyKernel_neg]
      ring
  rw [hLHS, hW_tak, show 2 * takahashiOp L₁ d + 2 * takahashiOp L₁ (-d) =
      2 * (takahashiOp L₁ d + takahashiOp L₁ (-d)) by ring, hsum_add]
  ring

/-- Exact dual-TBA collapse of the Kondo-phase impurity free energy for purely imaginary
`d = i δ` (`0 ≤ δ < 1 / 2`, `main.tex:209`). -/
theorem kondoImpurityFreeEnergyImag_collapse {T δ : ℝ} (hT : T ≠ 0) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1 / 2) {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    kondoImpurityFreeEnergyImag T δ (η 1) +
      (1 / 4) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
          Real.log (1 + (η n x)⁻¹) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · have hW : ∀ x : ℝ, shiftedSechKernel 0 x =
        1 / Real.cosh (Real.pi * (x + 0)) + 1 / Real.cosh (Real.pi * (x - 0)) := fun x ↦ by
      rw [shiftedSechKernel_zero, takahashiKernel_def, add_zero, sub_zero]
      field_simp [(Real.cosh_pos (Real.pi * x)).ne']; ring
    have hF : kondoImpurityFreeEnergyImag T 0 (η 1) = kondoImpurityFreeEnergyReal T 0 (η 1) := by
      rw [kondoImpurityFreeEnergyImag_def, kondoImpurityFreeEnergyReal_def]
      congr 1; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hW x])
    have hg1' : Integrable (fun x : ℝ ↦
        (1 / Real.cosh (Real.pi * (x + 0)) + 1 / Real.cosh (Real.pi * (x - 0))) * g 1 x) :=
      hg1.congr (.of_forall fun x ↦ by dsimp only; rw [hW x])
    have hc := kondoImpurityFreeEnergyReal_collapse hT hPre hg1' hR_meas hC_sum hR_bdd
    rw [hF, show (∫ x : ℝ, shiftedSechKernel 0 x * g 1 x) =
        ∫ x : ℝ, (1 / Real.cosh (Real.pi * (x + 0)) + 1 / Real.cosh (Real.pi * (x - 0))) * g 1 x
        from integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hW x]), hc]
    congr 1; refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, mul_zero, add_zero, sub_zero]
  · have hζ : |δ| < 1 / 2 := abs_lt.mpr ⟨by linarith, hδ1⟩
    have hcol := shiftedSech_diff_dualTBA_collapse hPre (k := 0) (α := 2 * δ)
      (by simpa using mul_pos two_pos hδ_pos) (by norm_num; linarith) hR_meas hC_sum hR_bdd
    simp only [Nat.cast_zero, sub_zero, zero_add, ↓reduceIte,
      show (2 * δ) / 2 = δ by ring] at hcol
    rw [integral_shiftedSech_sub_g_preTBA hT hζ hPre hR_meas hC_sum hR_bdd (le_refl 1) hg1] at hcol
    have hc := congrArg (-(T / 4) * ·) hcol
    have hs_alg : ∀ a b : ℝ, -(T / 4) * a + (1 / 4) * b = -(T / 4) * (a - (1 / T) * b) :=
      fun a b ↦ by field_simp [hT]; ring
    calc
      kondoImpurityFreeEnergyImag T δ (η 1) +
          (1 / 4) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x
        = -(T / 4) * ((∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x)) -
              (1 / T) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x) := by
          rw [kondoImpurityFreeEnergyImag_def]; exact hs_alg _ _
      _ = -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
              Real.log (1 + (η n x)⁻¹) := by
          rw [hc]; ring

/-- Full saddle-point spin free energy `F_saddle` in the Kondo regime, Eq. (S.41)
(`main.tex:728--731`). -/
def saddleFreeEnergy (N : ℕ) (T b d : ℝ) (g₁ η₁ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ lam : ℝ,
    ((N : ℝ) * takahashiKernel (lam - b) + (N : ℝ) * takahashiKernel (lam + b) +
      (takahashiKernel lam + takahashiKernel (lam - d) + takahashiKernel (lam + d))) *
      (g₁ lam - T * Real.log (1 + η₁ lam))

theorem saddleFreeEnergy_def (N : ℕ) (T b d : ℝ) (g₁ η₁ : ℝ → ℝ) :
    saddleFreeEnergy N T b d g₁ η₁ =
      (1 / 2 : ℝ) * ∫ lam : ℝ,
        ((N : ℝ) * takahashiKernel (lam - b) + (N : ℝ) * takahashiKernel (lam + b) +
          (takahashiKernel lam + takahashiKernel (lam - d) + takahashiKernel (lam + d))) *
          (g₁ lam - T * Real.log (1 + η₁ lam)) := by
  rfl

private lemma summable_add_fun {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (fun n : ℕ ↦ f n + g n) :=
  hf.add hg

/-- Exact dual-TBA collapse of `saddleFreeEnergy` (`main.tex:728--731`). -/
theorem saddleFreeEnergy_collapse (N : ℕ) {T : ℝ} (hT : T ≠ 0) (b d : ℝ) {g η : ℕ → ℝ → ℝ}
    (hPre : SatisfiesPreTBA T g η)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    saddleFreeEnergy N T b d (g 1) (η 1) =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, ((N : ℝ) * cauchyKernel (n : ℝ) (x - b) +
          (N : ℝ) * cauchyKernel (n : ℝ) (x + b) +
          (cauchyKernel (n : ℝ) x + cauchyKernel (n : ℝ) (x - d) +
            cauchyKernel (n : ℝ) (x + d))) * Real.log (1 + (η n x)⁻¹) := by
  let L₁ : ℝ → ℝ := fun x ↦ Real.log (1 + η 1 x) - g 1 x / T
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  obtain ⟨hL1_m, hL1_b⟩ := preTBA_sub_meas_and_bdd hPre hR_meas hC_sum hR_bdd (le_refl 1)
  have hi : ∀ c : ℝ, Integrable (fun x : ℝ ↦ takahashiKernel (c - x) * L₁ x) := fun c ↦
    integrable_takahashiKernel_mul_bdd hL1_m hL1_b c
  have hL_tak : (∫ lam : ℝ, ((N : ℝ) * takahashiKernel (lam - b) +
        (N : ℝ) * takahashiKernel (lam + b) +
        (takahashiKernel lam + takahashiKernel (lam - d) + takahashiKernel (lam + d))) *
        (g 1 lam - T * Real.log (1 + η 1 lam))) =
      -T * ((N : ℝ) * takahashiOp L₁ b + (N : ℝ) * takahashiOp L₁ (-b) +
        takahashiOp L₁ 0 + takahashiOp L₁ d + takahashiOp L₁ (-d)) := by
    have hsplit : (fun lam : ℝ ↦ ((N : ℝ) * takahashiKernel (lam - b) +
          (N : ℝ) * takahashiKernel (lam + b) +
          (takahashiKernel lam + takahashiKernel (lam - d) + takahashiKernel (lam + d))) *
          (g 1 lam - T * Real.log (1 + η 1 lam))) =
        fun lam : ℝ ↦ -T * ((N : ℝ) * (takahashiKernel (b - lam) * L₁ lam) +
          (N : ℝ) * (takahashiKernel (-b - lam) * L₁ lam) +
          (takahashiKernel (0 - lam) * L₁ lam + takahashiKernel (d - lam) * L₁ lam +
            takahashiKernel (-d - lam) * L₁ lam)) := funext fun lam ↦ by
      have hk : ∀ c : ℝ, takahashiKernel (lam - c) = takahashiKernel (c - lam) := fun c ↦ by
        rw [← takahashiKernel_neg (lam - c)]; congr 1; ring
      have hkp : ∀ c : ℝ, takahashiKernel (lam + c) = takahashiKernel (-c - lam) := fun c ↦ by
        rw [← takahashiKernel_neg (lam + c)]; congr 1; ring
      rw [hk b, hkp b, show takahashiKernel lam = takahashiKernel (0 - lam) by
          rw [← takahashiKernel_neg lam]; congr 1; ring,
        hk d, hkp d]
      dsimp only [L₁]; field_simp [hT]; ring
    have hiAB := integrable_add_fun ((hi b).const_mul (N : ℝ)) ((hi (-b)).const_mul (N : ℝ))
    have hi0d := integrable_add_fun (hi 0) (hi d)
    have hi0dd := integrable_add_fun hi0d (hi (-d))
    rw [hsplit, integral_const_mul, integral_add hiAB hi0dd,
      integral_add ((hi b).const_mul (N : ℝ)) ((hi (-b)).const_mul (N : ℝ)),
      integral_add hi0d (hi (-d)), integral_add (hi 0) (hi d),
      integral_const_mul, integral_const_mul,
      ← takahashiOp_def, ← takahashiOp_def, ← takahashiOp_def, ← takahashiOp_def,
      ← takahashiOp_def]
    ring
  have hd := fun c : ℝ ↦ dualTBA_one_of_satisfiesPreTBA hPre hR_meas hC_sum hR_bdd c
  have hs := fun c : ℝ ↦ summable_cauchyKernel_nat_shift hR_meas hC_sum hR_bdd c
  have hsAB := summable_add_fun ((hs b).mul_left (N : ℝ)) ((hs (-b)).mul_left (N : ℝ))
  have hsABC := summable_add_fun hsAB (hs 0)
  have hsABCD := summable_add_fun hsABC (hs d)
  have hsum_eq : (N : ℝ) * takahashiOp L₁ b + (N : ℝ) * takahashiOp L₁ (-b) +
        takahashiOp L₁ 0 + takahashiOp L₁ d + takahashiOp L₁ (-d) =
      ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, ((N : ℝ) * cauchyKernel (n : ℝ) (x - b) +
          (N : ℝ) * cauchyKernel (n : ℝ) (x + b) +
          (cauchyKernel (n : ℝ) x + cauchyKernel (n : ℝ) (x - d) +
            cauchyKernel (n : ℝ) (x + d))) * R n x := by
    rw [show L₁ = fun x ↦ Real.log (1 + η 1 x) - g 1 x / T from rfl,
      hd b, hd (-b), hd 0, hd d, hd (-d),
      ← (hs b).tsum_mul_left (N : ℝ), ← (hs (-b)).tsum_mul_left (N : ℝ),
      ← ((hs b).mul_left (N : ℝ)).tsum_add ((hs (-b)).mul_left (N : ℝ)),
      ← hsAB.tsum_add (hs 0), ← hsABC.tsum_add (hs d), ← hsABCD.tsum_add (hs (-d))]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [cauchyKernel_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hkc : ∀ c : ℝ, Integrable (fun x : ℝ ↦ cauchyKernel (n : ℝ) (c - x) * R n x) :=
        fun c ↦ integrable_cauchyKernel_mul_bdd (hR_meas n hn1) (hR_bdd n hn1) (n : ℝ) c
      have hkcAB := integrable_add_fun ((hkc b).const_mul (N : ℝ)) ((hkc (-b)).const_mul (N : ℝ))
      have hkcABC := integrable_add_fun hkcAB (hkc 0)
      have hkcABCD := integrable_add_fun hkcABC (hkc d)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
        ← integral_const_mul (N : ℝ), ← integral_const_mul (N : ℝ),
        ← integral_add ((hkc b).const_mul (N : ℝ)) ((hkc (-b)).const_mul (N : ℝ)),
        ← integral_add hkcAB (hkc 0), ← integral_add hkcABC (hkc d),
        ← integral_add hkcABCD (hkc (-d))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hcf : ∀ c : ℝ, cauchyKernel (n : ℝ) (c - x) = cauchyKernel (n : ℝ) (x - c) := fun c ↦ by
        rw [← cauchyKernel_neg, neg_sub]
      have hcp : ∀ c : ℝ, cauchyKernel (n : ℝ) (-c - x) = cauchyKernel (n : ℝ) (x + c) := fun c ↦ by
        rw [← cauchyKernel_neg]; congr 1; ring
      rw [hcf b, hcp b, show (0 : ℝ) - x = -x by ring, cauchyKernel_neg, hcf d, hcp d]
      ring
  rw [saddleFreeEnergy_def, hL_tak, hsum_eq]; ring

/-! ### 3. YSR I, YSR II, Unscreened, and Fixed Odd-`N` Free-Energy Collapses -/

/-- Exact dual-TBA collapse of the YSR I tower-2 free energy (`main.tex:215, 836, 849`). -/
theorem ysrITower2FreeEnergy_collapse {T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    ysrITower2FreeEnergy T δ (η 1) +
      (1 / 4) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
          cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
  rw [isYSRIPhase_iff] at hδ
  have hζ : |1 - δ| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcol := shiftedSech_diff_dualTBA_collapse hPre (k := 0) (α := 2 * (1 - δ))
    (by norm_num; linarith) (by norm_num; linarith) hR_meas hC_sum hR_bdd
  simp only [Nat.cast_zero, sub_zero, zero_add, ↓reduceIte,
    show 2 * (1 - δ) / 2 = 1 - δ by ring] at hcol
  have h_flip : (∫ x : ℝ, shiftedSechKernel (1 - δ) x * (Real.log (1 + η 1 x) - g 1 x / T)) =
      -∫ x : ℝ, shiftedSechKernel δ x * (Real.log (1 + η 1 x) - g 1 x / T) := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [shiftedSechKernel_one_sub]; ring)
  have h_log_int' := integrable_shiftedSech_mul_log_preTBA hT hζ hPre hR_meas hC_sum hR_bdd
    (le_refl 1)
    (hg1.fun_neg.congr (.of_forall fun x ↦ by dsimp only; rw [shiftedSechKernel_one_sub]; ring))
  have h_log_int : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * Real.log (1 + η 1 x)) :=
    h_log_int'.fun_neg.congr (.of_forall fun x ↦ by
      dsimp only; rw [shiftedSechKernel_one_sub]; ring)
  have hg1' : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * (g 1 x / T)) :=
    (hg1.div_const T).congr (.of_forall fun x ↦ by dsimp only; ring)
  have heq : (∫ x : ℝ, shiftedSechKernel δ x * (Real.log (1 + η 1 x) - g 1 x / T)) =
      -(2 * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (1 - δ)) x +
          cauchyKernel ((n : ℝ) - 2 * (1 - δ)) x) * Real.log (1 + (η n x)⁻¹)) := by linarith
  have hts : (∑' n : ℕ, if n = 0 then 0 else
      ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (1 - δ)) x +
        cauchyKernel ((n : ℝ) - 2 * (1 - δ)) x) * Real.log (1 + (η n x)⁻¹)) =
      ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
          cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [show (n : ℝ) + 2 * (1 - δ) = (n : ℝ) - 2 * (δ - 1) by ring,
          show (n : ℝ) - 2 * (1 - δ) = (n : ℝ) + 2 * (δ - 1) by ring, add_comm])
  have hs_alg : ∀ a b : ℝ, -(T / 4) * a + (1 / 4) * b = -(T / 4) * (a - (1 / T) * b) :=
    fun a b ↦ by field_simp [hT]; ring
  calc
    ysrITower2FreeEnergy T δ (η 1) + (1 / 4) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x
      = -(T / 4) * ((∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x) := by
          rw [ysrITower2FreeEnergy_def]; exact hs_alg _ _
    _ = -(T / 4) * ((∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x)) -
            ∫ x : ℝ, shiftedSechKernel δ x * (g 1 x / T)) := by
          rw [show (fun x ↦ shiftedSechKernel δ x * (g 1 x / T)) =
              fun x ↦ (1 / T) * (shiftedSechKernel δ x * g 1 x) from funext fun x ↦ by ring,
            integral_const_mul]
    _ = -(T / 4) * ∫ x : ℝ, shiftedSechKernel δ x * (Real.log (1 + η 1 x) - g 1 x / T) := by
          rw [← integral_sub h_log_int hg1']
          exact congrArg (-(T / 4) * ·) (integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring))
    _ = (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
          rw [heq, hts]; ring

/-- Exact dual-TBA collapse of the YSR I tower-1 free energy (`main.tex:214, 826, 848, 871`). -/
theorem ysrITower1FreeEnergy_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * g 1 x))
    (hg2 : Integrable (fun x : ℝ ↦ shiftedSechKernel (δ - 1 / 2) x * g 2 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    ysrITower1FreeEnergy m T δ (η 1) (η 2) - |ysrEnergy m δ| +
      (1 / 4) * (∫ x : ℝ, shiftedSechKernel δ x * g 1 x) +
      (1 / 4) * (∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * g 2 x) =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
          Real.log (1 + (η n x)⁻¹) := by
  rw [isYSRIPhase_iff] at hδ
  have hζ₁ : |δ - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hζ₂ : |1 - δ| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcol := shiftedSech_diff_dualTBA_collapse hPre (k := 1) (α := 2 * δ)
    (by norm_num; linarith) (by norm_num; linarith) hR_meas hC_sum hR_bdd
  simp only [Nat.cast_one, one_ne_zero, ↓reduceIte,
    show (2 * δ - 1) / 2 = δ - 1 / 2 by ring,
    show (1 + 1 - 2 * δ) / 2 = 1 - δ by ring] at hcol
  have h_flip : (∫ x : ℝ, shiftedSechKernel (1 - δ) x * (Real.log (1 + η 1 x) - g 1 x / T)) =
      -∫ x : ℝ, shiftedSechKernel δ x * (Real.log (1 + η 1 x) - g 1 x / T) := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [shiftedSechKernel_one_sub]; ring)
  rw [h_flip, sub_neg_eq_add] at hcol
  have hs1 := integral_shiftedSech_sub_g_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd (le_refl 1)
    (hg1.fun_neg.congr (.of_forall fun x ↦ by dsimp only; rw [shiftedSechKernel_one_sub]; ring))
  have hs1' : (∫ x : ℝ, shiftedSechKernel δ x * (Real.log (1 + η 1 x) - g 1 x / T)) =
      (∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x)) -
        (1 / T) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x := by
    have h_a : (∫ x : ℝ, shiftedSechKernel (1 - δ) x * (Real.log (1 + η 1 x) - g 1 x / T)) =
        -∫ x : ℝ, shiftedSechKernel δ x * (Real.log (1 + η 1 x) - g 1 x / T) := h_flip
    have h_b : (∫ x : ℝ, shiftedSechKernel (1 - δ) x * Real.log (1 + η 1 x)) =
        -∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [shiftedSechKernel_one_sub]; ring)
    have h_c : (∫ x : ℝ, shiftedSechKernel (1 - δ) x * g 1 x) =
        -∫ x : ℝ, shiftedSechKernel δ x * g 1 x := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [shiftedSechKernel_one_sub]; ring)
    rw [h_a, h_b, h_c] at hs1; linarith
  have hs2 := integral_shiftedSech_sub_g_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd (by omega) hg2
  rw [hs1', hs2] at hcol
  have hc := congrArg (-(T / 4) * ·) hcol
  calc
    ysrITower1FreeEnergy m T δ (η 1) (η 2) - |ysrEnergy m δ| +
        (1 / 4) * (∫ x : ℝ, shiftedSechKernel δ x * g 1 x) +
        (1 / 4) * (∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * g 2 x)
      = -(T / 4) * (∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x)) -
          (T / 4) * (∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * Real.log (1 + η 2 x)) +
          (1 / 4) * (∫ x : ℝ, shiftedSechKernel δ x * g 1 x) +
          (1 / 4) * (∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * g 2 x) := by
          rw [ysrITower1FreeEnergy_def, ysrITower2FreeEnergy_def]; ring
    _ = -(T / 4) * (((∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * Real.log (1 + η 2 x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * g 2 x) +
          ((∫ x : ℝ, shiftedSechKernel δ x * Real.log (1 + η 1 x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x)) := by
          field_simp [hT]; ring
    _ = -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
            Real.log (1 + (η n x)⁻¹) := by
          rw [hc]; ring

private lemma splitTower_k_bounds {δ : ℝ} (hδ : 1 < δ) (hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ)) :
    let k := Int.toNat (Int.floor (2 * δ))
    let ζ₁ := (2 * δ - (k : ℝ)) / 2
    let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
    2 ≤ k ∧ (k : ℝ) < 2 * δ ∧ 2 * δ < (k : ℝ) + 1 ∧ |ζ₁| < 1 / 2 ∧ |ζ₂| < 1 / 2 := by
  intro k ζ₁ ζ₂
  have hk_ge2 : 2 ≤ k := by
    have hf : (2 : ℤ) ≤ Int.floor (2 * δ) := Int.le_floor.mpr (by push_cast; linarith)
    omega
  have hk_cast : (k : ℝ) = (Int.floor (2 * δ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
  have hlo : (k : ℝ) < 2 * δ := by
    rw [hk_cast]
    exact lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hnon ⟨Int.floor (2 * δ), heq.symm⟩
  have hhi : 2 * δ < (k : ℝ) + 1 := by rw [hk_cast]; exact Int.lt_floor_add_one _
  have hζ₁ : |ζ₁| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₁]; linarith, by dsimp [ζ₁]; linarith⟩
  have hζ₂ : |ζ₂| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₂]; linarith, by dsimp [ζ₂]; linarith⟩
  exact ⟨hk_ge2, hlo, hhi, hζ₁, hζ₂⟩

/-- Exact dual-TBA collapse of `splitTower1FreeEnergy` for `1 < δ` with `2 * δ ∉ ℤ`
(`main.tex:254--261, 901, 908, 962--965`). -/
theorem splitTower1FreeEnergy_collapse {T δ : ℝ} (hT : T ≠ 0) (hδ : 1 < δ)
    (hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ)) {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel ((2 * δ - (k : ℝ)) / 2) x * g (k + 1) x))
    (hg2 : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel (((k : ℝ) + 1 - 2 * δ) / 2) x * g k x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    let k := Int.toNat (Int.floor (2 * δ))
    let ζ₁ := (2 * δ - (k : ℝ)) / 2
    let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
    splitTower1FreeEnergy T δ η +
      (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k + 1) x - shiftedSechKernel ζ₂ x * g k x) =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
          Real.log (1 + (η n x)⁻¹) := by
  intro k ζ₁ ζ₂
  obtain ⟨hk_ge2, hlo, hhi, hζ₁, hζ₂⟩ := splitTower_k_bounds hδ hnon
  have hcol := shiftedSech_diff_dualTBA_collapse hPre hlo hhi hR_meas hC_sum hR_bdd
  rw [ite_eq_right_iff.mpr (by omega)] at hcol
  have hl1 := integrable_shiftedSech_mul_log_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd (by omega) hg1
  have hl2 := integrable_shiftedSech_mul_log_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd (by omega) hg2
  rw [integral_shiftedSech_sub_g_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd (by omega) hg1,
    integral_shiftedSech_sub_g_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd (by omega) hg2] at hcol
  have hsplit_eq : splitTower1FreeEnergy T δ η =
      -(T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k + 1) x)) -
        ∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η k x)) := by
    rw [splitTower1FreeEnergy_def]
    exact congrArg (-(T / 4) * ·) (integral_sub hl1 hl2)
  have hc := congrArg (-(T / 4) * ·) hcol
  have hs_alg : ∀ a b c d : ℝ,
      -(T / 4) * (a - b) + (1 / 4) * (c - d) =
        -(T / 4) * ((a - (1 / T) * c) - (b - (1 / T) * d)) :=
    fun a b c d ↦ by field_simp [hT]; ring
  calc
    splitTower1FreeEnergy T δ η +
        (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k + 1) x - shiftedSechKernel ζ₂ x * g k x)
      = -(T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k + 1) x)) -
            ∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η k x)) +
          (1 / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k + 1) x) -
            ∫ x : ℝ, shiftedSechKernel ζ₂ x * g k x) := by
          rw [hsplit_eq, integral_sub hg1 hg2]
    _ = -(T / 4) * (((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k + 1) x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k + 1) x) -
          ((∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η k x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₂ x * g k x)) := hs_alg _ _ _ _
    _ = -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
            Real.log (1 + (η n x)⁻¹) := by
          rw [hc]; ring

/-- Exact dual-TBA collapse of `splitTower2FreeEnergy` for `1 < δ` with `2 * δ ∉ ℤ`
(`main.tex:263--271, 902, 909, 966--969`). -/
theorem splitTower2FreeEnergy_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : 1 < δ)
    (hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ)) {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hη0 : ∀ x : ℝ, η 0 x = 0)
    (hg1 : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel ((2 * δ - (k : ℝ)) / 2) x * g (k - 1) x))
    (hg2 : let k := Int.toNat (Int.floor (2 * δ))
      3 ≤ k → Integrable (fun x : ℝ ↦
        shiftedSechKernel (((k : ℝ) + 1 - 2 * δ) / 2) x * g (k - 2) x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    let k := Int.toNat (Int.floor (2 * δ))
    let ζ₁ := (2 * δ - (k : ℝ)) / 2
    let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
    splitTower2FreeEnergy m T δ η - (if δ < 3 / 2 then ysrEnergy m δ else 0) -
      (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k - 1) x -
        if k = 2 then 0 else shiftedSechKernel ζ₂ x * g (k - 2) x) =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
          cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
  intro k ζ₁ ζ₂
  obtain ⟨hk_ge2, hlo, hhi, hζ₁, hζ₂⟩ := splitTower_k_bounds hδ hnon
  have hsub2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk_ge2, Nat.cast_ofNat]
  have hk1_eq : (k - 2) + 1 = k - 1 := by omega
  have hcol := shiftedSech_diff_dualTBA_collapse hPre (k := k - 2) (α := 2 * δ - 2)
    (by rw [hsub2]; linarith) (by rw [hsub2]; linarith) hR_meas hC_sum hR_bdd
  rw [hk1_eq,
    show (2 * δ - 2 - ((k - 2 : ℕ) : ℝ)) / 2 = ζ₁ by rw [hsub2]; dsimp [ζ₁]; ring,
    show (((k - 2 : ℕ) : ℝ) + 1 - (2 * δ - 2)) / 2 = ζ₂ by rw [hsub2]; dsimp [ζ₂]; ring] at hcol
  have hl1 := integrable_shiftedSech_mul_log_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd (by omega) hg1
  rw [integral_shiftedSech_sub_g_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd (by omega) hg1] at hcol
  have hts :
      (∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (2 * δ - 2)) x +
            cauchyKernel ((n : ℝ) - (2 * δ - 2)) x) * Real.log (1 + (η n x)⁻¹)) =
        ∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show (n : ℝ) + (2 * δ - 2) = (n : ℝ) + 2 * (δ - 1) by ring,
          show (n : ℝ) - (2 * δ - 2) = (n : ℝ) - 2 * (δ - 1) by ring])
  by_cases hk2 : k = 2
  · have hzero_int : (∫ x : ℝ, (shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x) -
          shiftedSechKernel ζ₂ x * Real.log (1 + η (k - 2) x))) =
        ∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x) :=
      integral_congr_ae (.of_forall fun x ↦ by
        have hk0 : η (k - 2) x = 0 := by rw [hk2, Nat.sub_self, hη0]
        simp only [hk0, add_zero, Real.log_one, mul_zero, sub_zero])
    have hsplit_eq : splitTower2FreeEnergy m T δ η =
        (if δ < 3 / 2 then ysrEnergy m δ else 0) +
          (T / 4) * ∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x) := by
      rw [splitTower2FreeEnergy_def]
      exact congrArg ((if δ < 3 / 2 then ysrEnergy m δ else 0) + (T / 4) * ·) hzero_int
    have hg_zero : (∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k - 1) x -
          if k = 2 then 0 else shiftedSechKernel ζ₂ x * g (k - 2) x)) =
        ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x :=
      integral_congr_ae (.of_forall fun x ↦ by simp [hk2])
    simp only [hk2, Nat.sub_self, ↓reduceIte, sub_zero] at hcol
    have hc : (T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
          (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x) =
        (T / 4) * (2 * ∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (2 * δ - 2)) x +
            cauchyKernel ((n : ℝ) - (2 * δ - 2)) x) * Real.log (1 + (η n x)⁻¹)) :=
      congrArg ((T / 4) * ·) hcol
    have hs_alg2 : ∀ e a b : ℝ,
        (e + (T / 4) * a) - e - (1 / 4) * b = (T / 4) * (a - (1 / T) * b) :=
      fun e a b ↦ by field_simp [hT]; ring
    calc
      splitTower2FreeEnergy m T δ η - (if δ < 3 / 2 then ysrEnergy m δ else 0) -
          (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k - 1) x -
            if k = 2 then 0 else shiftedSechKernel ζ₂ x * g (k - 2) x)
        = (T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
              (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x) := by
            rw [hsplit_eq, hg_zero]; exact hs_alg2 _ _ _
      _ = (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
              cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
            rw [hc, hts]; ring
  · have hk3 : 3 ≤ k := by omega
    have hkm2 : k - 2 ≠ 0 := by omega
    have hl2 := integrable_shiftedSech_mul_log_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd
      (by omega) (hg2 hk3)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm2,
      integral_shiftedSech_sub_g_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd
        (by omega) (hg2 hk3)] at hcol
    have hsplit_eq : splitTower2FreeEnergy m T δ η =
        (if δ < 3 / 2 then ysrEnergy m δ else 0) +
          (T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
            ∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η (k - 2) x)) := by
      rw [splitTower2FreeEnergy_def]
      exact congrArg ((if δ < 3 / 2 then ysrEnergy m δ else 0) + (T / 4) * ·)
        (integral_sub hl1 hl2)
    have hc := congrArg ((T / 4) * ·) hcol
    have hs_alg3 : ∀ a b c d : ℝ,
        (T / 4) * (a - b) - (1 / 4) * (c - d) =
          (T / 4) * ((a - (1 / T) * c) - (b - (1 / T) * d)) :=
      fun a b c d ↦ by field_simp [hT]; ring
    calc
      splitTower2FreeEnergy m T δ η - (if δ < 3 / 2 then ysrEnergy m δ else 0) -
          (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k - 1) x -
            if k = 2 then 0 else shiftedSechKernel ζ₂ x * g (k - 2) x)
        = (T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
              ∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η (k - 2) x)) -
            (1 / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x) -
              ∫ x : ℝ, shiftedSechKernel ζ₂ x * g (k - 2) x) := by
            rw [hsplit_eq]
            simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
            rw [integral_sub hg1 (hg2 hk3)]
            ring
      _ = (T / 4) * (((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
              (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x) -
            ((∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η (k - 2) x)) -
              (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₂ x * g (k - 2) x)) := hs_alg3 _ _ _ _
      _ = (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
              cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
            rw [hc, hts]; ring

/-- YSR II (`1 < δ < 3 / 2`) specialization of `splitTower2FreeEnergy_collapse`
(`main.tex:902, 909`). -/
theorem splitTower2FreeEnergy_ysrII_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η) (hη0 : ∀ x : ℝ, η 0 x = 0)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel (δ - 1) x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    splitTower2FreeEnergy m T δ η - ysrEnergy m δ -
      (1 / 4) * ∫ x : ℝ, shiftedSechKernel (δ - 1) x * g 1 x =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
          cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
  rw [isYSRIIPhase_iff] at hδ
  have hk2 : Int.floor (2 * δ) = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
    by push_cast; linarith⟩
  have hknat : Int.toNat (Int.floor (2 * δ)) = 2 := by rw [hk2]; rfl
  have hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ) := by
    rintro ⟨z, hz⟩
    have h1 : (2 : ℝ) < (z : ℝ) := by linarith
    have h2 : (z : ℝ) < (3 : ℝ) := by linarith
    have : (2 : ℤ) < z ∧ z < 3 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  have hcol := splitTower2FreeEnergy_collapse (m := m) hT hδ.1 hnon hPre hη0
    (by simpa [hknat, show (2 * δ - (2 : ℝ)) / 2 = δ - 1 by ring] using hg1)
    (fun h ↦ by omega) hR_meas hC_sum hR_bdd
  simpa only [hknat, Nat.cast_ofNat, show (2 * δ - (2 : ℝ)) / 2 = δ - 1 by ring, hδ.2, ↓reduceIte,
    sub_zero, show 2 - 1 = 1 by omega] using hcol

/-- Exact general-`k` dual-TBA collapse of `splitTower3FreeEnergy` for `1 < δ` with
`2 * δ ∉ ℤ` (`main.tex:272--280, 903, 910, 970--972`). -/
theorem splitTower3FreeEnergy_collapse {T δ : ℝ} (hT : T ≠ 0) (hδ : 1 < δ)
    (hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ)) {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hgk : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel (((k : ℝ) + 1 - 2 * δ) / 2) x * g k x))
    (hgk1 : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel ((2 * δ - (k : ℝ)) / 2) x * g (k - 1) x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    let k := Int.toNat (Int.floor (2 * δ))
    let ζ₁ := (2 * δ - (k : ℝ)) / 2
    let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
    splitTower3FreeEnergy T δ η -
      (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₂ x * g k x + shiftedSechKernel ζ₁ x * g (k - 1) x) =
      ((T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (2 * (k : ℝ) - 2 * δ)) x +
          cauchyKernel ((n : ℝ) - (2 * (k : ℝ) - 2 * δ)) x) * Real.log (1 + (η n x)⁻¹)) +
      T * ∑ r ∈ Finset.Ico 1 k, ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + tower3AltParam k (2 * δ) r) x +
          cauchyKernel ((n : ℝ) - tower3AltParam k (2 * δ) r) x) * Real.log (1 + (η n x)⁻¹) := by
  intro k ζ₁ ζ₂
  obtain ⟨hk_ge2, hlo, hhi, hζ₁, hζ₂⟩ := splitTower_k_bounds hδ hnon
  have hcol := shiftedSech_alternating_dualTBA_collapse hPre hk_ge2 hlo hhi hR_meas hC_sum hR_bdd
  have hl2 := integrable_shiftedSech_mul_log_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd (by omega) hgk
  have hl1 := integrable_shiftedSech_mul_log_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd
    (by omega) hgk1
  rw [integral_shiftedSech_sub_g_preTBA hT hζ₂ hPre hR_meas hC_sum hR_bdd (by omega) hgk,
    integral_shiftedSech_sub_g_preTBA hT hζ₁ hPre hR_meas hC_sum hR_bdd (by omega) hgk1] at hcol
  have hsplit_eq : splitTower3FreeEnergy T δ η =
      (T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η k x)) +
        ∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) := by
    rw [splitTower3FreeEnergy_def]
    exact congrArg ((T / 4) * ·) (integral_add hl2 hl1)
  have hc := congrArg ((T / 4) * ·) hcol
  have hs_alg : ∀ a b c d : ℝ,
      (T / 4) * (a + b) - (1 / 4) * (c + d) =
        (T / 4) * ((a - (1 / T) * c) + (b - (1 / T) * d)) :=
    fun a b c d ↦ by field_simp [hT]; ring
  calc
    splitTower3FreeEnergy T δ η -
        (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₂ x * g k x + shiftedSechKernel ζ₁ x * g (k - 1) x)
      = (T / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η k x)) +
            ∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
          (1 / 4) * ((∫ x : ℝ, shiftedSechKernel ζ₂ x * g k x) +
            ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x) := by
          rw [hsplit_eq, integral_add hgk hgk1]
    _ = (T / 4) * (((∫ x : ℝ, shiftedSechKernel ζ₂ x * Real.log (1 + η k x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₂ x * g k x) +
          ((∫ x : ℝ, shiftedSechKernel ζ₁ x * Real.log (1 + η (k - 1) x)) -
            (1 / T) * ∫ x : ℝ, shiftedSechKernel ζ₁ x * g (k - 1) x)) := hs_alg _ _ _ _
    _ = ((T / 2) * ∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (2 * (k : ℝ) - 2 * δ)) x +
              cauchyKernel ((n : ℝ) - (2 * (k : ℝ) - 2 * δ)) x) * Real.log (1 + (η n x)⁻¹)) +
          T * ∑ r ∈ Finset.Ico 1 k, ∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + tower3AltParam k (2 * δ) r) x +
              cauchyKernel ((n : ℝ) - tower3AltParam k (2 * δ) r) x) *
                Real.log (1 + (η n x)⁻¹) := by
          rw [hc]; ring

/-- YSR II (`1 < δ < 3 / 2`) specialization of `splitTower3FreeEnergy_collapse`
(`main.tex:903, 910`). -/
theorem splitTower3FreeEnergy_ysrII_collapse {T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg2 : Integrable (fun x : ℝ ↦ shiftedSechKernel (3 / 2 - δ) x * g 2 x))
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel (δ - 1) x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    splitTower3FreeEnergy T δ η -
      (1 / 4) * ∫ x : ℝ,
        (shiftedSechKernel (3 / 2 - δ) x * g 2 x + shiftedSechKernel (δ - 1) x * g 1 x) =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, ((cauchyKernel ((n : ℝ) + 2 * (δ - 2)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 2)) x) +
          2 * (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x)) * Real.log (1 + (η n x)⁻¹) := by
  rw [isYSRIIPhase_iff] at hδ
  rcases hδ with ⟨hδ1, hδ2⟩
  have hk2 : Int.floor (2 * δ) = 2 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
    by push_cast; linarith⟩
  have hknat : Int.toNat (Int.floor (2 * δ)) = 2 := by rw [hk2]; rfl
  have hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ) := by
    rintro ⟨z, hz⟩
    have h1 : (2 : ℝ) < (z : ℝ) := by linarith
    have h2 : (z : ℝ) < (3 : ℝ) := by linarith
    have : (2 : ℤ) < z ∧ z < 3 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  have hcol := splitTower3FreeEnergy_collapse hT hδ1 hnon hPre
    (by simpa [hknat, show ((2 : ℝ) + 1 - 2 * δ) / 2 = 3 / 2 - δ by ring] using hg2)
    (by simpa [hknat, show (2 * δ - (2 : ℝ)) / 2 = δ - 1 by ring] using hg1)
    hR_meas hC_sum hR_bdd
  simp only [hknat, Nat.cast_ofNat, show ((2 : ℝ) + 1 - 2 * δ) / 2 = 3 / 2 - δ by ring,
    show (2 * δ - (2 : ℝ)) / 2 = δ - 1 by ring, show (2 - 1 : ℕ) = 1 by omega] at hcol
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton] at hcol
  have hp1 : tower3AltParam 2 (2 * δ) 1 = 2 * (δ - 1) := by
    have ho : ¬ Even (1 : ℕ) := by decide
    simp only [tower3AltParam_def, ho, ↓reduceIte]; ring
  rw [hp1] at hcol
  have hs_a := summable_cauchyKernel_pair_shift hR_meas hC_sum hR_bdd (4 - 2 * δ)
  have hs_b := summable_cauchyKernel_pair_shift hR_meas hC_sum hR_bdd (2 * (δ - 1))
  rw [show 2 * (2 : ℝ) - 2 * δ = 4 - 2 * δ by ring] at hcol
  have htsum1 :
      (T / 2) * (∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (4 - 2 * δ)) x +
            cauchyKernel ((n : ℝ) - (4 - 2 * δ)) x) * Real.log (1 + (η n x)⁻¹)) +
        T * (∑' n : ℕ, if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹)) =
      (T / 2) * ∑' n : ℕ, ((if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (4 - 2 * δ)) x +
            cauchyKernel ((n : ℝ) - (4 - 2 * δ)) x) * Real.log (1 + (η n x)⁻¹)) +
        2 * (if n = 0 then 0 else
          ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹))) := by
    have hadd :
        (∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (4 - 2 * δ)) x +
              cauchyKernel ((n : ℝ) - (4 - 2 * δ)) x) * Real.log (1 + (η n x)⁻¹)) +
          2 * (∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
              cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹)) =
        ∑' n : ℕ, ((if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (4 - 2 * δ)) x +
              cauchyKernel ((n : ℝ) - (4 - 2 * δ)) x) * Real.log (1 + (η n x)⁻¹)) +
          2 * (if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
              cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹))) := by
      rw [← hs_b.tsum_mul_left 2, ← hs_a.tsum_add (hs_b.mul_left 2)]
    linear_combination (T / 2) * hadd
  refine hcol.trans (htsum1.trans ?_)
  congr 1; refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hi_a := integrable_cauchyKernel_pair_mul_bdd ((n : ℝ) + (4 - 2 * δ))
      ((n : ℝ) - (4 - 2 * δ)) (hR_meas n hn1) (hR_bdd n hn1)
    have hi_b := integrable_cauchyKernel_pair_mul_bdd ((n : ℝ) + 2 * (δ - 1))
      ((n : ℝ) - 2 * (δ - 1)) (hR_meas n hn1) (hR_bdd n hn1)
    simp only [hn, ↓reduceIte]
    rw [← integral_const_mul 2, ← integral_add hi_a (hi_b.const_mul 2)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (n : ℝ) + (4 - 2 * δ) = (n : ℝ) - 2 * (δ - 2) by ring,
      show (n : ℝ) - (4 - 2 * δ) = (n : ℝ) + 2 * (δ - 2) by ring]
    ring

/-- Fixed odd-`N` YSR I tower-1 collapse (`main.tex:1054`). -/
theorem fixedNYsrITower1FreeEnergy_collapse {T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    fixedNYsrITower1FreeEnergy T δ (η 1) +
      (1 / 4) * ∫ x : ℝ, shiftedSechKernel δ x * g 1 x =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
          cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
  rw [fixedNYsrITower1FreeEnergy_def]
  exact ysrITower2FreeEnergy_collapse hT hδ hPre hg1 hR_meas hC_sum hR_bdd

/-- Fixed odd-`N` YSR I tower-2 collapse (`main.tex:1055`). -/
theorem fixedNYsrITower2FreeEnergy_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel δ x * g 1 x))
    (hg2 : Integrable (fun x : ℝ ↦ shiftedSechKernel (δ - 1 / 2) x * g 2 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    fixedNYsrITower2FreeEnergy m T δ (η 1) (η 2) - m - |ysrEnergy m δ| +
      (1 / 4) * (∫ x : ℝ, shiftedSechKernel δ x * g 1 x) +
      (1 / 4) * (∫ x : ℝ, shiftedSechKernel (δ - 1 / 2) x * g 2 x) =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
          Real.log (1 + (η n x)⁻¹) := by
  rw [fixedNYsrITower2FreeEnergy_def, add_sub_cancel_right]
  exact ysrITower1FreeEnergy_collapse hT hδ hPre hg1 hg2 hR_meas hC_sum hR_bdd

/-- Fixed odd-`N` YSR II tower-1 collapse (`main.tex:1084`). -/
theorem fixedNYsrIITower1FreeEnergy_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : 1 < δ)
    (hnon : ¬ ∃ z : ℤ, 2 * δ = (z : ℝ)) {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg1 : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel ((2 * δ - (k : ℝ)) / 2) x * g (k + 1) x))
    (hg2 : let k := Int.toNat (Int.floor (2 * δ))
      Integrable (fun x : ℝ ↦ shiftedSechKernel (((k : ℝ) + 1 - 2 * δ) / 2) x * g k x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    let k := Int.toNat (Int.floor (2 * δ))
    let ζ₁ := (2 * δ - (k : ℝ)) / 2
    let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
    fixedNYsrIITower1FreeEnergy m T δ η - m +
      (1 / 4) * ∫ x : ℝ, (shiftedSechKernel ζ₁ x * g (k + 1) x - shiftedSechKernel ζ₂ x * g k x) =
      -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * δ) x + cauchyKernel ((n : ℝ) - 2 * δ) x) *
          Real.log (1 + (η n x)⁻¹) := by
  rw [fixedNYsrIITower1FreeEnergy_def, add_sub_cancel_left]
  exact splitTower1FreeEnergy_collapse hT hδ hnon hPre hg1 hg2 hR_meas hC_sum hR_bdd

/-- Fixed odd-`N` YSR II tower-2 collapse (`main.tex:1085`). -/
theorem fixedNYsrIITower2FreeEnergy_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η) (hη0 : ∀ x : ℝ, η 0 x = 0)
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel (δ - 1) x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    fixedNYsrIITower2FreeEnergy m T δ η - ysrEnergy m δ -
      (1 / 4) * ∫ x : ℝ, shiftedSechKernel (δ - 1) x * g 1 x =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
          cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x) * Real.log (1 + (η n x)⁻¹) := by
  rw [fixedNYsrIITower2FreeEnergy_def]
  exact splitTower2FreeEnergy_ysrII_collapse hT hδ hPre hη0 hg1 hR_meas hC_sum hR_bdd

/-- Fixed odd-`N` YSR II tower-3 collapse (`main.tex:1086`). -/
theorem fixedNYsrIITower3FreeEnergy_collapse {m T δ : ℝ} (hT : T ≠ 0) (hδ : IsYSRIIPhase δ)
    {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hg2 : Integrable (fun x : ℝ ↦ shiftedSechKernel (3 / 2 - δ) x * g 2 x))
    (hg1 : Integrable (fun x : ℝ ↦ shiftedSechKernel (δ - 1) x * g 1 x))
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    fixedNYsrIITower3FreeEnergy m T δ η - m -
      (1 / 4) * ∫ x : ℝ,
        (shiftedSechKernel (3 / 2 - δ) x * g 2 x + shiftedSechKernel (δ - 1) x * g 1 x) =
      (T / 2) * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, ((cauchyKernel ((n : ℝ) + 2 * (δ - 2)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 2)) x) +
          2 * (cauchyKernel ((n : ℝ) + 2 * (δ - 1)) x +
            cauchyKernel ((n : ℝ) - 2 * (δ - 1)) x)) * Real.log (1 + (η n x)⁻¹) := by
  rw [fixedNYsrIITower3FreeEnergy_def, add_sub_cancel_left]
  exact splitTower3FreeEnergy_ysrII_collapse hT hδ hPre hg2 hg1 hR_meas hC_sum hR_bdd

/-! ### 4. Bounded Physical Witness for the Kondo Collapse -/

/-- Unconditional non-degenerate bounded physical witness showing `0 < T`, `SatisfiesPreTBA`,
bounded positive `η_n`, bounded `g_1`, and all `L^∞_x ℓ^1_n` hypotheses of
`kondoImpurityFreeEnergyReal_collapse` hold jointly on a non-constant analytic profile
(`T = 1`, `d = 1`, `η_n(x) = (n + 1)² - 1 + exp(-|x|)`). -/
theorem satisfiesPreTBA_kondoCollapse_witness :
    ∃ (T d : ℝ) (g η : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
      0 < T ∧
        (∀ n, 1 ≤ n → ∀ x, 0 < η n x) ∧
        (∀ n, 1 ≤ n → ∃ B, ∀ x, |η n x| ≤ B) ∧
        (∃ B, ∀ x, |g 1 x| ≤ B) ∧
        SatisfiesPreTBA T g η ∧
        Integrable (fun x : ℝ ↦
          (1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d))) * g 1 x) ∧
        (∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume) ∧
        Summable (fun n : ℕ ↦ if n = 0 then 0 else C n) ∧
        (∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) ∧
        kondoImpurityFreeEnergyReal T d (η 1) +
          (1 / 4) * ∫ x : ℝ,
            (1 / Real.cosh (Real.pi * (x + d)) + 1 / Real.cosh (Real.pi * (x - d))) * g 1 x =
          -(T / 2) * ∑' n : ℕ, if n = 0 then 0 else
            ∫ x : ℝ, (cauchyKernel (n : ℝ) (x + d) + cauchyKernel (n : ℝ) (x - d)) *
              Real.log (1 + (η n x)⁻¹) := by
  let η : ℕ → ℝ → ℝ := fun n x ↦
    if n = 0 then 0 else ((n : ℝ) + 1) ^ 2 - 1 + Real.exp (-|x|)
  let C : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  let g : ℕ → ℝ → ℝ := fun n lam ↦
    Real.log (1 + η n lam) - ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n m (R m) lam
  have hη_lb : ∀ n : ℕ, 1 ≤ n → ∀ x, (n : ℝ) ^ 2 ≤ η n x := fun n hn x ↦ by
    have hn0 : n ≠ 0 := by omega
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [η, hn0, ↓reduceIte]
    nlinarith [Real.exp_pos (-|x|)]
  have hη_ub : ∀ n : ℕ, 1 ≤ n → ∀ x, η n x ≤ ((n : ℝ) + 1) ^ 2 := fun n hn x ↦ by
    have hn0 : n ≠ 0 := by omega
    have hexp_le : Real.exp (-|x|) ≤ 1 := by
      simp
    simp only [η, hn0, ↓reduceIte]
    linarith
  have hη_pos : ∀ n : ℕ, 1 ≤ n → ∀ x, 0 < η n x := fun n hn x ↦ by
    have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    exact hn_sq.trans_le (hη_lb n hn x)
  have hη_bdd : ∀ n : ℕ, 1 ≤ n → ∃ B, ∀ x, |η n x| ≤ B := fun n hn ↦
    ⟨((n : ℝ) + 1) ^ 2, fun x ↦ by
      rw [abs_of_pos (hη_pos n hn x)]
      exact hη_ub n hn x⟩
  have hη_cont : ∀ n : ℕ, 1 ≤ n → Continuous (η n) := fun n hn ↦ by
    have hn0 : n ≠ 0 := by omega
    rw [show η n = fun x : ℝ ↦ ((n : ℝ) + 1) ^ 2 - 1 + Real.exp (-|x|) from
      funext fun x ↦ by simp [η, hn0]]
    fun_prop
  have hR_meas : ∀ n : ℕ, 1 ≤ n → AEStronglyMeasurable (R n) volume := fun n hn ↦
    (Continuous.log (continuous_const.add ((hη_cont n hn).inv₀ fun x ↦ (hη_pos n hn x).ne'))
      fun x ↦ (add_pos one_pos (inv_pos.mpr (hη_pos n hn x))).ne').aestronglyMeasurable
  have hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (@Real.summable_nat_pow_inv 2).mpr one_lt_two
    refine hp.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp [C, hn, one_div]
  have hR_bdd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, ‖R n x‖ ≤ C n := fun n hn x ↦ by
    have hpos : 0 < η n x := hη_pos n hn x
    have hnn : 0 ≤ R n x := Real.log_nonneg (by linarith [inv_pos.mpr hpos])
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 : R n x ≤ (η n x)⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (η n x)⁻¹)
      dsimp only [R]; linarith
    have h2 : (η n x)⁻¹ ≤ C n := by
      dsimp only [C]
      rw [one_div]
      exact inv_anti₀ (by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        positivity) (hη_lb n hn x)
    exact h1.trans h2
  have hPre : SatisfiesPreTBA 1 g η := by
    rw [satisfiesPreTBA_iff]
    intro n _ lam
    dsimp only [g, R]
    rw [div_one, sub_add_cancel]
  obtain ⟨hL1_m, hL1_b⟩ := preTBA_sub_meas_and_bdd hPre hR_meas hC_sum hR_bdd (le_refl 1)
  have htsum_pt : ∀ x : ℝ, Real.log (1 + η 1 x) - g 1 x / 1 =
      ∑' m : ℕ, if m = 0 then 0 else takahashiOpA 1 m (R m) x :=
    fun x ↦ by dsimp only [g]; rw [div_one, sub_sub_cancel]
  have htsum_m : AEStronglyMeasurable
      (fun x : ℝ ↦ ∑' m : ℕ, if m = 0 then 0 else takahashiOpA 1 m (R m) x) volume :=
    (funext htsum_pt) ▸ hL1_m
  have hlog1_cont : Continuous (fun x : ℝ ↦ Real.log (1 + η 1 x)) :=
    Continuous.log (continuous_const.add (hη_cont 1 le_rfl)) fun x ↦ by
      linarith [hη_pos 1 le_rfl x]
  have hg1_meas : AEStronglyMeasurable (g 1) volume :=
    hlog1_cont.aestronglyMeasurable.sub htsum_m
  let B₁ : ℝ := Real.log 5 + (2 * (1 : ℕ)) * ∑' m : ℕ, if m = 0 then 0 else C m
  have hg1_bdd : ∀ x : ℝ, |g 1 x| ≤ B₁ := fun x ↦ by
    have hlog_nn : 0 ≤ Real.log (1 + η 1 x) := Real.log_nonneg (by linarith [hη_pos 1 le_rfl x])
    have hlog_le : Real.log (1 + η 1 x) ≤ Real.log 5 :=
      Real.log_le_log (by linarith [hη_pos 1 le_rfl x]) (by
        have h := hη_ub 1 le_rfl x
        norm_num at h
        linarith)
    have hsum_le := hL1_b x
    rw [htsum_pt x, Real.norm_eq_abs] at hsum_le
    dsimp only [g, B₁]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hlog_nn]
      linarith)
  have hg1 : Integrable (fun x : ℝ ↦
      (1 / Real.cosh (Real.pi * (x + 1)) + 1 / Real.cosh (Real.pi * (x - 1))) * g 1 x) := by
    simpa only [mul_comm] using
      (integrable_kondoRealWeight 1).bdd_mul hg1_meas (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hg1_bdd x)
  exact ⟨1, 1, g, η, C, zero_lt_one, hη_pos, hη_bdd, ⟨B₁, hg1_bdd⟩, hPre, hg1, hR_meas,
    hC_sum, hR_bdd,
    kondoImpurityFreeEnergyReal_collapse one_ne_zero hPre hg1 hR_meas hC_sum hR_bdd⟩

end Papers.arxiv_2508_19330

end
end
