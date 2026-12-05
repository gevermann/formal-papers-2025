/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08859.AuxiliaryPieces
public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.CurvilinearDomain
public import Papers.arxiv_2507_08859.DuhamelExtension
public import Papers.arxiv_2507_08859.PiecewiseGluing
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Auxiliary Mixed Problem ($v = 0$): Knot-Jump Recurrences and Assertion 6

This module derives the characteristic knot-jump recurrences Eqs. (20)–(22) and proves Assertion 6
of `arXiv:2507.08859v1` (Section 3, pp. 4–5):

* Exact base jumps at $k = 0$ (Eq. (22)) and inductive jump recurrences (Eqs. (20)–(21)).
* `contDiffOn_two_auxProfiles_iff` (Assertion 6): under `SmoothDataHyp`, the glued auxiliary
  profiles `auxProfileG` and `auxProfileP` lie in $C^2((-\infty, l])$ and $C^2([0, \infty))$
  respectively if and only if the corner matching conditions `MatchingConds` (Eqs. (25)–(28)) hold.
* `auxPieceGP_knot_match_of_matchingConds`: $C^0$ knot continuity under `MatchingConds`.

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`, Section 3):
  Eqs. (20)–(22), (25)–(29), and Assertion 6 (pp. 4–5, lines 226–290).

## Formalization Notes

* Statement discrepancies in Section 3, Eqs. (22) ($\rho_2$), (26), and (28) (`arXiv:2507.08859v1`,
  p. 4, lines 247, 267, 269) are documented in `Papers/arxiv_2507_08859/AuxiliaryPieces.lean` and
  proved false via counterexamples in `Papers/arxiv_2507_08859/AuxiliaryProblem.lean`.
-/

public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Knot-Jump Recurrences (Eqs. (20)–(22)) and Assertion 6 -/

section KnotJumps

variable {a l : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}

private lemma auxPieceG_succ_derivs (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) (i : ℕ) {z : ℝ}
    (hz : z ∈ charIntervalG a l γ (i + 1)) :
    derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (i + 1)) (charIntervalG a l γ (i + 1)) z =
      derivWithin μ₁ (Ici 0) (phiMinus a γ z) * derivWithin (phiMinus a γ) (Iic 0) z -
        derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ i) (charIntervalP a l γ i)
          (gammaPlus a γ (phiMinus a γ z)) *
          derivWithin (fun w ↦ gammaPlus a γ (phiMinus a γ w)) (Iic 0) z -
        derivWithin (fun w ↦ curvilinearParticularSol a l γ f (phiMinus a γ w, γ (phiMinus a γ w)))
          (Iic 0) z ∧
    derivWithin (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (i + 1))
        (charIntervalG a l γ (i + 1))) (charIntervalG a l γ (i + 1)) z =
      (derivWithin (derivWithin μ₁ (Ici 0)) (Ici 0) (phiMinus a γ z) *
          (derivWithin (phiMinus a γ) (Iic 0) z) ^ 2 +
        derivWithin μ₁ (Ici 0) (phiMinus a γ z) *
          derivWithin (derivWithin (phiMinus a γ) (Iic 0)) (Iic 0) z) -
        (derivWithin (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ i) (charIntervalP a l γ i))
            (charIntervalP a l γ i) (gammaPlus a γ (phiMinus a γ z)) *
            (derivWithin (fun w ↦ gammaPlus a γ (phiMinus a γ w)) (Iic 0) z) ^ 2 +
          derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ i) (charIntervalP a l γ i)
            (gammaPlus a γ (phiMinus a γ z)) *
            derivWithin (derivWithin (fun w ↦ gammaPlus a γ (phiMinus a γ w)) (Iic 0))
              (Iic 0) z) -
        derivWithin (derivWithin (fun w ↦ curvilinearParticularSol a l γ f
          (phiMinus a γ w, γ (phiMinus a γ w))) (Iic 0)) (Iic 0) z := by
  set I := charIntervalG a l γ (i + 1); set J := charIntervalP a l γ i
  set g₁ := auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (i + 1); set p₀ := auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ i
  obtain ⟨_, _, hμ₁, _, hγ2, hf⟩ := smoothDataHyp_iff.mp hsmooth
  have hP := (contDiffOn_two_auxPieceGP h hsmooth b C₁ i).2
  have hw_tr := contDiffOn_two_particular_boundary_trace h hγ2 hf
  have hgp_pm := contDiffOn_two_gammaPlus_phiMinus h hγ2
  have hG_sub : I ⊆ Iic 0 := fun _ hw ↦ nonpos_of_mem_charIntervalG_succ h hw
  have huniqG := uniqueDiffOn_charIntervalG h (i + 1); have huniqP := uniqueDiffOn_charIntervalP h i
  let f₁ : ℝ → ℝ := fun w ↦ μ₁ (phiMinus a γ w)
  let f₂ : ℝ → ℝ := fun w ↦ p₀ (gammaPlus a γ (phiMinus a γ w))
  let f₃ : ℝ → ℝ := fun w ↦ curvilinearParticularSol a l γ f (phiMinus a γ w, γ (phiMinus a γ w))
  have hf₁_Iic : ContDiffOn ℝ 2 f₁ (Iic 0) :=
    hμ₁.comp (contDiffOn_two_phiMinus h hγ2) fun _ hw ↦ phiMinus_nonneg h hw
  have hf₁ : ContDiffOn ℝ 2 f₁ I := hf₁_Iic.mono hG_sub
  have hf₂ : ContDiffOn ℝ 2 f₂ I :=
    hP.comp (hgp_pm.mono hG_sub) fun _ hw ↦ gammaPlus_phiMinus_mem_charIntervalP h hw
  have hf₃ : ContDiffOn ℝ 2 f₃ I := hw_tr.mono hG_sub
  have hd_Iic : ∀ (F : ℝ → ℝ) {w : ℝ}, ContDiffOn ℝ 1 F (Iic 0) → w ∈ I →
      derivWithin F I w = derivWithin F (Iic 0) w := fun F w hF hw ↦
    (((hF.differentiableOn one_ne_zero w (hG_sub hw)).hasDerivWithinAt.mono hG_sub).derivWithin
      (huniqG w hw))
  have hd2_Iic : ∀ (F : ℝ → ℝ) {w : ℝ}, ContDiffOn ℝ 2 F (Iic 0) → w ∈ I →
      derivWithin (derivWithin F I) I w = derivWithin (derivWithin F (Iic 0)) (Iic 0) w := by
    intro F w hF hw; have heq : EqOn (derivWithin F I) (derivWithin F (Iic 0)) I :=
      fun _ hy ↦ hd_Iic F (hF.of_le (by norm_num)) hy
    rw [derivWithin_congr heq (heq hw)]; exact hd_Iic (derivWithin F (Iic 0))
      (hF.derivWithin (uniqueDiffOn_Iic 0) (m := 1) (by norm_num)) hw
  have hd1_all : ∀ w ∈ I,
      derivWithin g₁ I w = derivWithin f₁ I w - derivWithin f₂ I w - derivWithin f₃ I w :=
    fun w hw ↦ by
      rw [derivWithin_congr (fun u _ ↦ auxPieceG_succ ..) (auxPieceG_succ ..),
        (((hf₁.differentiableOn (by norm_num) w hw).hasDerivWithinAt.fun_sub
          (hf₂.differentiableOn (by norm_num) w hw).hasDerivWithinAt).fun_sub
          (hf₃.differentiableOn (by norm_num) w hw).hasDerivWithinAt).derivWithin (huniqG w hw)]
  refine ⟨?_, ?_⟩
  · rw [hd1_all z hz, hd_Iic f₁ (hf₁_Iic.of_le (by norm_num)) hz,
      derivWithin_comp_on (uniqueDiffOn_Iic 0) (hμ₁.of_le (by norm_num))
        (contDiffOn_one_phiMinus h) (fun _ hy ↦ phiMinus_nonneg h hy) (hG_sub hz),
      derivWithin_comp_on huniqG (hP.of_le (by norm_num))
        ((hgp_pm.of_le (by norm_num)).mono hG_sub)
        (fun _ hy ↦ gammaPlus_phiMinus_mem_charIntervalP h hy) hz,
      hd_Iic _ (hgp_pm.of_le (by norm_num)) hz, hd_Iic f₃ (hw_tr.of_le (by norm_num)) hz]
  · rw [derivWithin_congr hd1_all (hd1_all z hz),
      ((((hf₁.derivWithin huniqG (m := 1) (by norm_num)).differentiableOn one_ne_zero z
          hz).hasDerivWithinAt.fun_sub
        ((hf₂.derivWithin huniqG (m := 1) (by norm_num)).differentiableOn one_ne_zero z
          hz).hasDerivWithinAt).fun_sub
        ((hf₃.derivWithin huniqG (m := 1) (by norm_num)).differentiableOn one_ne_zero z
          hz).hasDerivWithinAt).derivWithin (huniqG z hz),
      hd2_Iic f₁ hf₁_Iic hz, derivWithin_twice_comp_on (uniqueDiffOn_Ici 0) (uniqueDiffOn_Iic 0)
        hμ₁ (contDiffOn_two_phiMinus h hγ2) (fun _ hy ↦ phiMinus_nonneg h hy) (hG_sub hz),
      derivWithin_twice_comp_on huniqP huniqG hP (hgp_pm.mono hG_sub)
        (fun _ hy ↦ gammaPlus_phiMinus_mem_charIntervalP h hy) hz,
      hd_Iic _ (hgp_pm.of_le (by norm_num)) hz, hd2_Iic _ hgp_pm hz, hd2_Iic f₃ hw_tr hz]

section Jumps

variable (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (C₁ : ℝ)

private noncomputable def auxJumpG₀ (k : ℕ) : ℝ :=
  auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) (knotG a l γ (k + 1)) -
    auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ k (knotG a l γ (k + 1))

private noncomputable def auxJumpG₁ (k : ℕ) : ℝ :=
  derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1)) (charIntervalG a l γ (k + 1))
      (knotG a l γ (k + 1)) -
    derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ k) (charIntervalG a l γ k) (knotG a l γ (k + 1))

private noncomputable def auxJumpG₂ (k : ℕ) : ℝ :=
  derivWithin (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1)) (charIntervalG a l γ (k + 1)))
      (charIntervalG a l γ (k + 1)) (knotG a l γ (k + 1)) -
    derivWithin (derivWithin (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ k) (charIntervalG a l γ k))
      (charIntervalG a l γ k) (knotG a l γ (k + 1))

private noncomputable def auxJumpP₀ (k : ℕ) : ℝ :=
  auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) (knotP a l γ (k + 1)) -
    auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ k (knotP a l γ (k + 1))

private noncomputable def auxJumpP₁ (k : ℕ) : ℝ :=
  derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1)) (charIntervalP a l γ (k + 1))
      (knotP a l γ (k + 1)) -
    derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ k) (charIntervalP a l γ k) (knotP a l γ (k + 1))

private noncomputable def auxJumpP₂ (k : ℕ) : ℝ :=
  derivWithin (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1)) (charIntervalP a l γ (k + 1)))
      (charIntervalP a l γ (k + 1)) (knotP a l γ (k + 1)) -
    derivWithin (derivWithin (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ k) (charIntervalP a l γ k))
      (charIntervalP a l γ k) (knotP a l γ (k + 1))

end Jumps

private lemma auxJumpP₀_eq_zero (h : IsCurvilinearHalfStrip a l γ) (b C₁ : ℝ) (k : ℕ) :
    auxJumpP₀ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 := by
  have _ := h; dsimp only [auxJumpP₀]; rw [auxPieceP_succ, boundaryOdeSol_at_left, sub_self]

private lemma auxJumpP₁_eq_zero (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) (k : ℕ) :
    auxJumpP₁ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 := by
  dsimp only [auxJumpP₁]
  have h_rhs :=
    continuousOn_auxPieceP_rhs h hsmooth k (contDiffOn_two_auxPieceGP h hsmooth b C₁ k).1 b
  rw [charIntervalP_def] at h_rhs ⊢
  rw [derivWithin_congr (fun z _ ↦ auxPieceP_succ ..) (auxPieceP_succ ..),
    derivWithin_boundaryOdeSol (knotP_lt_succ h (k + 1)) h_rhs
      ⟨le_rfl, (knotP_lt_succ h (k + 1)).le⟩, boundaryOdeDeriv_at_left, sub_self]

private lemma auxJumpG₀_zero (h : IsCurvilinearHalfStrip a l γ) (b C₁ : ℝ) :
    auxJumpG₀ a l b γ φ ψ μ₁ μ₂ f C₁ 0 = μ₁ 0 - φ 0 := by
  dsimp only [auxJumpG₀]; rw [knotG_one h, auxPieceG_succ, phiMinus_zero h, gammaPlus_zero h,
    h.gamma_zero, curvilinearParticularSol_zero_left, auxPieceP_zero, auxPieceG_zero]; simp; ring

private lemma auxJumpG₁₂_zero (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) :
    auxJumpG₁ a l b γ φ ψ μ₁ μ₂ f C₁ 0 = -(derivWithin μ₁ (Ici 0) 0 - ψ 0 -
        derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0) / (a - derivWithin γ (Ici 0) 0) ∧
    (derivWithin μ₁ (Ici 0) 0 - ψ 0 - derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0 →
      auxJumpG₂ a l b γ φ ψ μ₁ μ₂ f C₁ 0 = (derivWithin (derivWithin μ₁ (Ici 0)) (Ici 0) 0 -
          (a ^ 2 + (derivWithin γ (Ici 0) 0) ^ 2) *
            derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) 0 -
          f (0, 0) - 2 * derivWithin γ (Ici 0) 0 * derivWithin ψ (Icc 0 l) 0 -
          derivWithin (derivWithin γ (Ici 0)) (Ici 0) 0 * derivWithin φ (Icc 0 l) 0) /
          (a - derivWithin γ (Ici 0) 0) ^ 2) := by
  obtain ⟨_, _, _, _, hγ2, hf⟩ := smoothDataHyp_iff.mp hsmooth
  have ha := h.a_pos.ne'
  have hm : knotG a l γ 1 ∈ charIntervalG a l γ 1 := ⟨(knotG_succ_lt h 1).le, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, h.l_pos.le⟩
  have ha_sub : derivWithin γ (Ici 0) 0 - a ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos self_mem_Ici]
  have hasym : a - derivWithin γ (Ici 0) 0 = -(derivWithin γ (Ici 0) 0 - a) := by ring
  obtain ⟨hd1, hd2⟩ := auxPieceG_succ_derivs h hsmooth b C₁ 0 hm
  obtain ⟨⟨hG1, hG2⟩, ⟨hP1, hP2⟩⟩ := derivWithin_auxPieceGP_zero h hsmooth b C₁ h0
  rw [knotG_one h, phiMinus_zero h, gammaPlus_zero h, derivWithin_phiMinus h self_mem_Iic,
    derivWithin_gammaPlus_phiMinus h self_mem_Iic, phiMinus_zero h,
    (derivWithin_particular_boundary_trace_zero h hγ2 hf).1, hP1] at hd1
  rw [knotG_one h, phiMinus_zero h, gammaPlus_zero h, derivWithin_phiMinus h self_mem_Iic,
    derivWithin_derivWithin_phiMinus h hγ2 self_mem_Iic,
    derivWithin_gammaPlus_phiMinus h self_mem_Iic,
    derivWithin_twice_gammaPlus_phiMinus h hγ2 self_mem_Iic, phiMinus_zero h,
    (derivWithin_particular_boundary_trace_zero h hγ2 hf).2, hP2, hP1] at hd2
  refine ⟨?_, fun hc26 ↦ ?_⟩
  · dsimp only [auxJumpG₁]; rw [knotG_one h, hd1, hG1, hasym]; field_simp [ha_sub, ha]; ring
  · dsimp only [auxJumpG₂]; rw [knotG_one h, hd2, hG2, hasym,
      show derivWithin μ₁ (Ici 0) 0 = ψ 0 + derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 by
        linarith]; field_simp [ha_sub, ha]; ring

private lemma auxJumpP₂_zero (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) :
    auxJumpP₂ a l b γ φ ψ μ₁ μ₂ f C₁ 0 = (μ₂ 0 - f (0, l) - b * derivWithin φ (Icc 0 l) l -
        a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) l) / a ^ 2 := by
  obtain ⟨_, _, _, _, _, hf⟩ := smoothDataHyp_iff.mp hsmooth
  have hl : l ∈ Icc 0 l := ⟨h.l_pos.le, le_rfl⟩
  have h0l : ((0 : ℝ), l) ∈ closedStrip l γ := ⟨le_rfl, by linarith [h.gamma_zero, h.l_pos], le_rfl⟩
  have hw2 := contDiff_two_curvilinearParticularSol h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf
  have hode := auxPieceP_succ_ode_at_knot h hsmooth b C₁ 0 ⟨le_rfl, (knotP_lt_succ h 1).le⟩
  have hjump1 := auxJumpP₁_eq_zero h hsmooth b C₁ 0; dsimp only [auxJumpP₁] at hjump1
  have hd1_eq := sub_eq_zero.mp hjump1
  rw [show (0 : ℕ) + 1 = 1 from rfl, knotP_one] at hd1_eq hode
  obtain ⟨⟨hG1, hG2⟩, ⟨hP1, hP2⟩⟩ := derivWithin_auxPieceGP_zero h hsmooth b C₁ hl
  dsimp only [auxJumpP₂]
  rw [sub_self, zero_div, hd1_eq,
    partialSndWithin_eq_partialSnd_of_contDiffAt (h.uniqueDiffOn_closedStrip _ h0l)
      ((hw2.contDiffAt : ContDiffAt ℝ 2 _ _).of_le (by norm_num)),
    partialFstWithin_twice_eq_of_contDiffAt h.uniqueDiffOn_closedStrip h0l hw2.contDiffAt,
    partialSnd_curvilinearParticularSol_zero_left a h.contDiffOn_gamma h.gamma_lt_l hf l,
    partialFst_partialFst_curvilinearParticularSol_zero_left h.a_pos h.contDiffOn_gamma
      h.gamma_lt_l hf l ⟨by linarith [h.gamma_zero, h.l_pos], le_rfl⟩,
    hP1, show 2 * l - l = l by ring, hG1, hG2] at hode
  rw [show (0 : ℕ) + 1 = 1 from rfl, knotP_one, hP2, eq_div_iff (pow_ne_zero 2 h.a_pos.ne')]
  linear_combination hode

private lemma auxJumpG_succ_recurrence (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) (k : ℕ) :
    auxJumpG₀ a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) = 0 ∧
    auxJumpG₁ a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) = 0 ∧
    auxJumpG₂ a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) =
      -((a + derivWithin γ (Ici 0) (rSeq a l γ (k + 1))) /
        (a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1)))) ^ 2 *
        auxJumpP₂ a l b γ φ ψ μ₁ μ₂ f C₁ k := by
  have hm2 : knotG a l γ (k + 2) ∈ charIntervalG a l γ (k + 2) :=
    ⟨(knotG_succ_lt h (k + 2)).le, le_rfl⟩
  have hm1 : knotG a l γ (k + 2) ∈ charIntervalG a l γ (k + 1) :=
    ⟨le_rfl, (knotG_succ_lt h (k + 1)).le⟩
  have hpm : phiMinus a γ (knotG a l γ (k + 2)) = rSeq a l γ (k + 1) :=
    phiMinus_gammaMinus h (rSeq_nonneg h (k + 1))
  have hgp : gammaPlus a γ (phiMinus a γ (knotG a l γ (k + 2))) = knotP a l γ (k + 1) := by
    rw [hpm, knotP_eq_gammaPlus_rSeq h (k + 1)]
  have hP0 := auxJumpP₀_eq_zero (φ := φ) (ψ := ψ) (μ₁ := μ₁) (μ₂ := μ₂) (f := f) h b C₁ k
  have hP1 := auxJumpP₁_eq_zero h hsmooth b C₁ k
  dsimp only [auxJumpP₀] at hP0; dsimp only [auxJumpP₁] at hP1
  obtain ⟨hd1_2, hd2_2⟩ := auxPieceG_succ_derivs h hsmooth b C₁ (k + 1) hm2
  obtain ⟨hd1_1, hd2_1⟩ := auxPieceG_succ_derivs h hsmooth b C₁ k hm1
  have hr := rSeq_nonneg h (k + 1)
  have ha_sub : derivWithin γ (Ici 0) (rSeq a l γ (k + 1)) - a ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos hr]
  have ha_sub' : a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1)) ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos hr]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [auxJumpG₀]; rw [auxPieceG_succ, auxPieceG_succ, hgp]; linarith
  · dsimp only [auxJumpG₁]; rw [hd1_2, hd1_1, hgp]
    linear_combination
      -derivWithin (fun w ↦ gammaPlus a γ (phiMinus a γ w)) (Iic 0) (knotG a l γ (k + 2)) * hP1
  · dsimp only [auxJumpG₂, auxJumpP₂]; rw [hd2_2, hd2_1, hgp,
      derivWithin_gammaPlus_phiMinus h (nonpos_of_mem_charIntervalG_succ h hm2),
      hpm, sub_eq_zero.mp hP1]
    field_simp [ha_sub, ha_sub']; ring

private lemma auxJumpP₂_succ_recurrence (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) (k : ℕ) :
    auxJumpP₂ a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) =
      -auxJumpG₂ a l b γ φ ψ μ₁ μ₂ f C₁ k - (b / a ^ 2) * auxJumpG₁ a l b γ φ ψ μ₁ μ₂ f C₁ k := by
  have hode2 :=
    auxPieceP_succ_ode_at_knot h hsmooth b C₁ (k + 1) ⟨le_rfl, (knotP_lt_succ h (k + 2)).le⟩
  have hode1 :=
    auxPieceP_succ_ode_at_knot h hsmooth b C₁ k ⟨(knotP_lt_succ h (k + 1)).le, le_rfl⟩
  have hP1 := auxJumpP₁_eq_zero h hsmooth b C₁ (k + 1); dsimp only [auxJumpP₁] at hP1
  rw [two_mul_l_sub_knotP_succ h (k + 1)] at hode2 hode1
  have ha := h.a_pos.ne'; rw [show k + (1 + 1) = k + 2 from rfl] at hode2 hP1
  have hdiv : auxJumpP₂ a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) =
      -(a ^ 2 * auxJumpG₂ a l b γ φ ψ μ₁ μ₂ f C₁ k + b * auxJumpG₁ a l b γ φ ψ μ₁ μ₂ f C₁ k) /
        a ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ha)]
    dsimp only [auxJumpP₂, auxJumpG₂, auxJumpG₁]; linear_combination hode2 - hode1 - b * hP1
  rw [hdiv]; field_simp [ha]; ring

private lemma auxJumps_zero_iff_matchingConds (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (b C₁ : ℝ) :
    (∀ k : ℕ, auxJumpG₀ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 ∧ auxJumpG₁ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 ∧
      auxJumpG₂ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 ∧ auxJumpP₀ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 ∧
      auxJumpP₁ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0 ∧ auxJumpP₂ a l b γ φ ψ μ₁ μ₂ f C₁ k = 0) ↔
    MatchingConds a l b γ φ ψ μ₁ μ₂ f := by
  have ha := h.a_pos.ne'; have ha_sub : a - derivWithin γ (Ici 0) 0 ≠ 0 := by
    linarith [h.a_sub_deriv_gamma_pos self_mem_Ici]
  obtain ⟨hg1_0, hg2_0⟩ := auxJumpG₁₂_zero h hsmooth b C₁
  constructor
  · intro hall; obtain ⟨hg0, hg1, hg2, _, _, hp2⟩ := hall 0
    rw [auxJumpG₀_zero h b C₁] at hg0; rw [hg1_0, div_eq_zero_iff] at hg1
    have hc26 : derivWithin μ₁ (Ici 0) 0 - ψ 0 -
        derivWithin γ (Ici 0) 0 * derivWithin φ (Icc 0 l) 0 = 0 :=
      hg1.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2 ha_sub)
    rw [hg2_0 hc26, div_eq_zero_iff] at hg2
    rw [auxJumpP₂_zero h hsmooth b C₁, div_eq_zero_iff] at hp2
    exact matchingConds_iff.mpr ⟨hg0, hc26, hg2.resolve_right (pow_ne_zero 2 ha_sub),
      hp2.resolve_right (pow_ne_zero 2 ha)⟩
  · intro hm k
    obtain ⟨hc25, hc26, hc27, hc28⟩ := matchingConds_iff.mp hm
    induction k with
    | zero =>
      exact ⟨by rw [auxJumpG₀_zero h b C₁, hc25], by rw [hg1_0, hc26]; simp,
        by rw [hg2_0 hc26, hc27]; simp, auxJumpP₀_eq_zero h b C₁ 0,
        auxJumpP₁_eq_zero h hsmooth b C₁ 0, by rw [auxJumpP₂_zero h hsmooth b C₁, hc28]; simp⟩
    | succ m ih =>
      obtain ⟨_, ihG1, ihG2, _, _, ihP2⟩ := ih
      obtain ⟨hG0s, hG1s, hG2s⟩ := auxJumpG_succ_recurrence h hsmooth b C₁ m
      exact ⟨hG0s, hG1s, by rw [hG2s, ihP2]; ring, auxJumpP₀_eq_zero h b C₁ (m + 1),
        auxJumpP₁_eq_zero h hsmooth b C₁ (m + 1),
        by rw [auxJumpP₂_succ_recurrence h hsmooth b C₁ m, ihG2, ihG1]; ring⟩

/-- Knot-continuity matching for `auxPieceG` and `auxPieceP` under `MatchingConds`. -/
theorem auxPieceGP_knot_match_of_matchingConds {b : ℝ} (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (hmatch : MatchingConds a l b γ φ ψ μ₁ μ₂ f)
    (C₁ : ℝ) (k : ℕ) :
    auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) (knotG a l γ (k + 1)) =
      auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ k (knotG a l γ (k + 1)) ∧
    auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ (k + 1) (knotP a l γ (k + 1)) =
      auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ k (knotP a l γ (k + 1)) := by
  have hall := ((auxJumps_zero_iff_matchingConds h hsmooth b C₁).mpr hmatch) k
  exact ⟨sub_eq_zero.mp hall.1, sub_eq_zero.mp hall.2.2.2.1⟩

/-- **Assertion 6**: Under `IsCurvilinearHalfStrip` and `SmoothDataHyp`, the glued characteristic
profiles `auxProfileG` and `auxProfileP` belong to $C^2((-\infty, l])$ and $C^2([0, \infty))$
respectively if and only if the matching conditions (25)–(28) (`MatchingConds`) hold. -/
theorem contDiffOn_two_auxProfiles_iff (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (h : IsCurvilinearHalfStrip a l γ) (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (C₁ : ℝ) :
    (ContDiffOn ℝ 2 (auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁) (Iic l) ∧
     ContDiffOn ℝ 2 (auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁) (Ici 0)) ↔
      MatchingConds a l b γ φ ψ μ₁ μ₂ f := by
  rw [auxProfileG_def, auxProfileP_def, show Iic l = Iic (knotG a l γ 0) from rfl,
    show Ici (0 : ℝ) = Ici (knotP a l γ 0) from rfl,
    contDiffOn_two_glueLeftSeq_iff (strictAnti_knotG h) (tendsto_knotG_atBot h)
      (fun i ↦ (contDiffOn_two_auxPieceGP h hsmooth b C₁ i).1),
    contDiffOn_two_glueRightSeq_iff (strictMono_knotP h) (tendsto_knotP_atTop h)
      (fun j ↦ (contDiffOn_two_auxPieceGP h hsmooth b C₁ j).2),
    ← auxJumps_zero_iff_matchingConds h hsmooth b C₁]
  exact ⟨fun ⟨hG, hP⟩ k ↦ ⟨sub_eq_zero.mpr (hG k).1, sub_eq_zero.mpr (hG k).2.1,
      sub_eq_zero.mpr (hG k).2.2, sub_eq_zero.mpr (hP k).1, sub_eq_zero.mpr (hP k).2.1,
      sub_eq_zero.mpr (hP k).2.2⟩,
    fun hall ↦ ⟨fun k ↦ ⟨sub_eq_zero.mp (hall k).1, sub_eq_zero.mp (hall k).2.1,
        sub_eq_zero.mp (hall k).2.2.1⟩,
      fun k ↦ ⟨sub_eq_zero.mp (hall k).2.2.2.1, sub_eq_zero.mp (hall k).2.2.2.2.1,
        sub_eq_zero.mp (hall k).2.2.2.2.2⟩⟩⟩

end KnotJumps

end Papers.arxiv_2507_08859
