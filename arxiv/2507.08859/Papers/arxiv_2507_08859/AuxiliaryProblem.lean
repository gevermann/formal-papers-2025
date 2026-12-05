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

public import Papers.arxiv_2507_08859.AuxiliaryJumps
public import Papers.arxiv_2507_08859.AuxiliaryPieces
public import Papers.arxiv_2507_08859.CellDAlembert
public import Papers.arxiv_2507_08859.CharacteristicCells
public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.CurvilinearDomain
public import Papers.arxiv_2507_08859.DuhamelExtension
public import Papers.arxiv_2507_08859.PiecewiseGluing
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classical Solution Theory for the Auxiliary Mixed Problem ($v = 0$)

This module proves Theorem 1 of Korzyuk, Rudzko, and Kolyachko (`arXiv:2507.08859v1`, Section 3,
p. 5), establishing existence, uniqueness, and solvability equivalence under the corner matching
conditions (25)–(28) for classical $C^2(\overline{Q})$ solutions of the auxiliary mixed problem
(1)–(4), (8) with $v = 0$, together with counterexamples demonstrating that the printed formulas
in Eqs. (26) and (28) fail for genuine $C^2(\overline{Q})$ solutions.

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`, Section 3):
  Theorem 1 (p. 5, lines 338–340) and Eqs. (26), (28) (p. 4, lines 267, 269).

## Formalization Notes

* `printed_matching_26_counterexample` proves that Eq. (26) as printed (`+\gamma'(0)\varphi'(0)`,
  line 267) fails for $u(t, x) = x$, $\gamma(t) = -t/2$, $\mu_1(t) = -t/2$, $\mu_2 \equiv 1$,
  $\psi \equiv 0$, $f \equiv 0$.
* `printed_matching_28_counterexample` proves that Eq. (28) as printed (`b\varphi'(0)`, line 269)
  fails for $u(t, x) = x - x^2/2$, $\gamma \equiv 0$, $\mu_1 = \mu_2 \equiv 0$, $\psi \equiv 0$,
  $f \equiv 1$.
-/

public section

namespace Papers.arxiv_2507_08859

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Existence and Uniqueness of the Classical Auxiliary Solution (Theorem 1) -/

section Theorem1

private lemma exists_mem_Icc_seq {s : ℕ → ℝ} (hs0 : s 0 = 0) (htop : Tendsto s atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) : ∃ k : ℕ, t ∈ Icc (s k) (s (k + 1)) := by
  have hex : ∃ n : ℕ, t ≤ s (n + 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htop.eventually_ge_atTop t)
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero => simpa [hs0] using ht
  | succ m => exact le_of_not_ge (Nat.find_min hex (hk ▸ Nat.lt_succ_self m))

private lemma auxSol_eq_on_closedCell {a l b : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f)
    (hmatch : MatchingConds a l b γ φ ψ μ₁ μ₂ f) (C₁ : ℝ) {i j : ℕ} {q : ℝ × ℝ}
    (hq : q ∈ closedCell a l γ i j) :
    auxSol a l b γ φ ψ μ₁ μ₂ f C₁ q = curvilinearParticularSol a l γ f q +
        auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ i (q.2 - a * q.1) +
        auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ j (q.2 + a * q.1) := by
  rw [auxSol_def, auxProfileG_def, auxProfileP_def,
    glueLeftSeq_eq_on_Icc (strictAnti_knotG h)
      (fun k ↦ (auxPieceGP_knot_match_of_matchingConds h hsmooth hmatch C₁ k).1) i hq.2.1,
    glueRightSeq_eq_on_Icc (strictMono_knotP h)
      (fun k ↦ (auxPieceGP_knot_match_of_matchingConds h hsmooth hmatch C₁ k).2) j hq.2.2]

/-- **Theorem 1 (existence)**: Under `IsCurvilinearHalfStrip`, `SmoothDataHyp`, and
`MatchingConds`, `auxSol a l b γ φ ψ μ₁ μ₂ f C₁` is a classical $C^2(\overline{Q})$ solution of
the auxiliary mixed problem (1)–(4), (8) with $v = 0$. -/
theorem auxSol_isClassicalAuxSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (h : IsCurvilinearHalfStrip a l γ) (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f)
    (hmatch : MatchingConds a l b γ φ ψ μ₁ μ₂ f) (C₁ : ℝ) :
    IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f (auxSol a l b γ φ ψ μ₁ μ₂ f C₁) := by
  obtain ⟨_, _, _, _, _, hf⟩ := smoothDataHyp_iff.mp hsmooth
  set w := curvilinearParticularSol a l γ f
  set g := auxProfileG a l b γ φ ψ μ₁ μ₂ f C₁; set p := auxProfileP a l b γ φ ψ μ₁ μ₂ f C₁
  set tw : ℝ × ℝ → ℝ := fun q ↦ g (q.2 - a * q.1) + p (q.2 + a * q.1)
  have hw2 := contDiff_two_curvilinearParticularSol h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf
  obtain ⟨hg2, hp2⟩ := (contDiffOn_two_auxProfiles_iff a l b γ φ ψ μ₁ μ₂ f h hsmooth C₁).mpr hmatch
  have hmem_GP : ∀ q ∈ closedStrip l γ, q.2 - a * q.1 ∈ Iic l ∧ q.2 + a * q.1 ∈ Ici 0 :=
    fun q hq ↦ ⟨x_sub_at_le_l_of_mem_closedStrip h hq, x_add_at_nonneg_of_mem_closedStrip h hq⟩
  have htw_c2 := contDiffOn_two_travelingWave a hg2 hp2 hmem_GP
  have hu_eq : auxSol a l b γ φ ψ μ₁ μ₂ f C₁ = fun q ↦ w q + tw q :=
    funext fun q ↦ by rw [auxSol_def]; ring
  have hS := h.uniqueDiffOn_closedStrip; have ha := h.a_pos.ne'
  have hg_gl : ContDiffOn ℝ 2 (glueLeftSeq (knotG a l γ) (auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁))
      (Iic (knotG a l γ 0)) := by simpa [← auxProfileG_def] using hg2
  have hp_gl : ContDiffOn ℝ 2 (glueRightSeq (knotP a l γ) (auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁))
      (Ici (knotP a l γ 0)) := by simpa [← auxProfileP_def] using hp2
  have hgl_G := derivWithin_glueLeftSeq_Iic (strictAnti_knotG h) (tendsto_knotG_atBot h)
    (fun i ↦ (contDiffOn_two_auxPieceGP h hsmooth b C₁ i).1) hg_gl
  have hgl_P := derivWithin_glueRightSeq_Ici (strictMono_knotP h) (tendsto_knotP_atTop h)
    (fun j ↦ (contDiffOn_two_auxPieceGP h hsmooth b C₁ j).2) hp_gl
  have hIic0 : Iic l = Iic (knotG a l γ 0) := by rw [knotG_zero]
  have hIci0 : Ici (0 : ℝ) = Ici (knotP a l γ 0) := by rw [knotP_zero]
  refine isClassicalAuxSol_iff.mpr ⟨by rw [hu_eq]; exact hw2.contDiffOn.add htw_c2,
    fun q hq ↦ ?_, fun x hx ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hq_cl := openStrip_subset_closedStrip hq
    rw [hu_eq, waveOp_add hw2.contDiffAt (htw_c2.contDiffAt
        (Filter.mem_of_superset (h.isOpen_openStrip.mem_nhds hq) openStrip_subset_closedStrip)),
      waveOp_def,
      curvilinearParticularSol_pde h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf q hq_cl,
      ← waveOpWithin_eq_waveOp_of_isOpen_subset openStrip_subset_closedStrip h.isOpen_openStrip
        (htw_c2.mono openStrip_subset_closedStrip) hq,
      waveOpWithin_travelingWave_eq_zero a hS (uniqueDiffOn_Iic l) (uniqueDiffOn_Ici 0)
        hg2 hp2 hmem_GP hq_cl, add_zero]
  · have hcell0 := init_mem_closedCell_zero_zero h hx
    obtain ⟨⟨hG1, _⟩, ⟨hP1, _⟩⟩ := derivWithin_auxPieceGP_zero h hsmooth b C₁ hx
    refine ⟨?_, ?_⟩
    · rw [auxSol_eq_on_closedCell h hsmooth hmatch C₁ hcell0]; dsimp only [w]
      simp only [mul_zero, sub_zero, add_zero]
      rw [curvilinearParticularSol_zero_left, auxPieceG_zero, auxPieceP_zero]; ring
    · rw [hu_eq, partialFstWithin_add hS (hw2.contDiffOn.of_le (by norm_num))
          (htw_c2.of_le (by norm_num)) hcell0.1,
        partialFstWithin_eq_partialFst_of_contDiffAt (hS _ hcell0.1)
          ((hw2.contDiffAt : ContDiffAt ℝ 2 w _).of_le (by norm_num)),
        partialFst_curvilinearParticularSol_zero_left h.a_pos h.contDiffOn_gamma
          h.gamma_lt_l hf x,
        partialFstWithin_travelingWave a hS (hg2.of_le (by norm_num))
          (hp2.of_le (by norm_num)) hmem_GP hcell0.1]
      simp only [mul_zero, sub_zero, add_zero]
      rw [auxProfileG_def, auxProfileP_def, hIic0, hIci0,
        hgl_G 0 (charIntervalG_def .. ▸ by simpa only [mul_zero, sub_zero] using hcell0.2.1),
        hgl_P 0 (charIntervalP_def .. ▸ by simpa only [mul_zero, add_zero] using hcell0.2.2),
        ← charIntervalG_def, ← charIntervalP_def, hG1, hP1]; field_simp [ha]; ring
  · obtain ⟨i, hi⟩ := exists_mem_Icc_seq rfl (tendsto_rSeq_atTop h) ht
    rw [auxSol_eq_on_closedCell h hsmooth hmatch C₁ (leftBoundary_mem_closedCell h i hi)]
    change w (t, γ t) + auxPieceG a l b γ φ ψ μ₁ μ₂ f C₁ (i + 1) (gammaMinus a γ t) +
      auxPieceP a l b γ φ ψ μ₁ μ₂ f C₁ i (gammaPlus a γ t) = μ₁ t
    rw [auxPieceG_succ, phiMinus_gammaMinus h ht]; ring
  · obtain ⟨j, hj⟩ := exists_mem_Icc_seq rfl (tendsto_lSeq_atTop h) ht
    have hcell := rightBoundary_mem_closedCell h j hj; have htl := hcell.1
    have htw1 := htw_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hw1 : ContDiffOn ℝ 1 w (closedStrip l γ) := hw2.contDiffOn.of_le (by norm_num)
    rw [hu_eq, partialFstWithin_congr (fun _ hq ↦ partialFstWithin_add hS hw1 htw1 hq) htl,
      partialFstWithin_add hS (contDiffOn_one_partialFstWithin hS hw2.contDiffOn)
        (contDiffOn_one_partialFstWithin hS htw_c2) htl,
      partialSndWithin_add hS hw1 htw1 htl,
      partialFstWithin_twice_travelingWave a hS (uniqueDiffOn_Iic l) (uniqueDiffOn_Ici 0)
        hg2 hp2 hmem_GP htl,
      partialSndWithin_travelingWave a hS (hg2.of_le (by norm_num))
        (hp2.of_le (by norm_num)) hmem_GP htl]
    dsimp only [g, p]; rw [auxProfileG_def, auxProfileP_def, hIic0, hIci0,
      hgl_G j hcell.2.1, derivWithin_twice_glueLeftSeq_Iic (strictAnti_knotG h)
        (tendsto_knotG_atBot h) (fun i ↦ (contDiffOn_two_auxPieceGP h hsmooth b C₁ i).1)
        hg_gl j hcell.2.1,
      hgl_P (j + 1) hcell.2.2, derivWithin_twice_glueRightSeq_Ici (strictMono_knotP h)
        (tendsto_knotP_atTop h) (fun i ↦ (contDiffOn_two_auxPieceGP h hsmooth b C₁ i).2)
        hp_gl (j + 1) hcell.2.2, ← charIntervalG_def, ← charIntervalP_def]
    have hode := auxPieceP_succ_ode_at_knot h hsmooth b C₁ j hcell.2.2
    rw [show (l + a * t - l) / a = t by field_simp [ha]; ring,
      show 2 * l - (l + a * t) = l - a * t by ring] at hode
    linear_combination hode

private lemma partialWithin_closedCell_eq {a l : ℝ} {γ : ℝ → ℝ}
    (h : IsCurvilinearHalfStrip a l γ) {i j : ℕ} (hij : |(i : ℤ) - (j : ℤ)| ≤ 1)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (closedStrip l γ)) :
    EqOn (partialFstWithin v (closedCell a l γ i j))
      (partialFstWithin v (closedStrip l γ)) (closedCell a l γ i j) ∧
    (∀ p ∈ closedCell a l γ i j,
      partialSndWithin v (closedCell a l γ i j) p = partialSndWithin v (closedStrip l γ) p ∧
      partialFstWithin (partialFstWithin v (closedCell a l γ i j)) (closedCell a l γ i j) p =
        partialFstWithin (partialFstWithin v (closedStrip l γ)) (closedStrip l γ) p) := by
  have hud := uniqueDiffOn_closedCell h hij; have hS := h.uniqueDiffOn_closedStrip
  have hsub : closedCell a l γ i j ⊆ closedStrip l γ := fun _ hq ↦ hq.1
  have heq1 : EqOn (partialFstWithin v (closedCell a l γ i j))
      (partialFstWithin v (closedStrip l γ)) (closedCell a l γ i j) := fun p hp ↦ by
    rw [partialFstWithin_def, partialFstWithin_def]
    exact congrArg (· (1, 0)) (((hv.differentiableOn two_ne_zero p hp.1).hasFDerivWithinAt.mono
      hsub).fderivWithin (hud p hp))
  refine ⟨heq1, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rw [partialSndWithin_def, partialSndWithin_def]
    exact congrArg (· (0, 1)) (((hv.differentiableOn two_ne_zero p hp.1).hasFDerivWithinAt.mono
      hsub).fderivWithin (hud p hp))
  · rw [partialFstWithin_def, fderivWithin_congr heq1 (heq1 hp),
      ← partialFstWithin_def, partialFstWithin_def]
    exact congrArg (· (1, 0)) ((((contDiffOn_one_partialFstWithin hS hv).differentiableOn
      one_ne_zero p hp.1).hasFDerivWithinAt.mono hsub).fderivWithin (hud p hp))

private lemma matchingConds_of_isClassicalAuxSol {a l b : ℝ} {γ φ ψ μ₁ μ₂ : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ} (h : IsCurvilinearHalfStrip a l γ)
    (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) (hu : IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u) :
    MatchingConds a l b γ φ ψ μ₁ μ₂ f := by
  obtain ⟨_, _, _, _, hγ2, hf⟩ := smoothDataHyp_iff.mp hsmooth
  obtain ⟨hu_c2, hu_wave, hu_init, hu_left, hu_right⟩ := isClassicalAuxSol_iff.mp hu
  have hS := h.uniqueDiffOn_closedStrip
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedStrip l γ := ⟨le_rfl, by rw [h.gamma_zero], h.l_pos.le⟩
  have h0l : ((0 : ℝ), l) ∈ closedStrip l γ := ⟨le_rfl, by linarith [h.gamma_zero, h.l_pos], le_rfl⟩
  have h0_Icc : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, h.l_pos.le⟩
  have hl_Icc : l ∈ Icc 0 l := ⟨h.l_pos.le, le_rfl⟩
  have hmaps_γ : MapsTo (fun t : ℝ ↦ (t, γ t)) (Ici 0) (closedStrip l γ) :=
    fun t ht ↦ ⟨ht, le_rfl, (h.gamma_lt_l t ht).le⟩
  have hu1 : ContDiffOn ℝ 1 u (closedStrip l γ) := hu_c2.of_le (by norm_num)
  have hd_uγ : ∀ t ∈ Ici (0 : ℝ), derivWithin (fun s ↦ u (s, γ s)) (Ici 0) t =
      partialFstWithin u (closedStrip l γ) (t, γ t) +
        derivWithin γ (Ici 0) t * partialSndWithin u (closedStrip l γ) (t, γ t) := fun t ht ↦ by
    refine ((hasDerivWithinAt_comp_curve_within hu1 hmaps_γ ht (hasDerivWithinAt_id t (Ici 0))
      ((h.differentiableOn_gamma t ht).hasDerivWithinAt)).congr_deriv ?_).derivWithin
      (uniqueDiffOn_Ici 0 t ht); ring
  have hsnd_init : ∀ x ∈ Icc 0 l,
      partialSndWithin u (closedStrip l γ) (0, x) = derivWithin φ (Icc 0 l) x := fun x hx ↦ by
    rw [← derivWithin_congr (fun y hy ↦ (hu_init y hy).1) ((hu_init x hx).1),
      derivWithin_snd_slice (uniqueDiffOn_Icc h.l_pos) hu1
        (fun y hy ↦ ⟨le_rfl, h.gamma_zero.symm ▸ hy.1, hy.2⟩) hx]
  have hsnd2_init : ∀ x ∈ Icc 0 l,
      partialSndWithin (partialSndWithin u (closedStrip l γ)) (closedStrip l γ) (0, x) =
        derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) x := fun x hx ↦ by
    have hd1 : EqOn (derivWithin (fun y ↦ u (0, y)) (Icc 0 l)) (derivWithin φ (Icc 0 l))
        (Icc 0 l) := fun y hy ↦
      (derivWithin_snd_slice (uniqueDiffOn_Icc h.l_pos) hu1
        (fun z hz ↦ ⟨le_rfl, h.gamma_zero.symm ▸ hz.1, hz.2⟩) hy).trans (hsnd_init y hy)
    rw [← derivWithin_twice_snd_slice (uniqueDiffOn_Icc h.l_pos) hS hu_c2
      (fun y hy ↦ ⟨le_rfl, h.gamma_zero.symm ▸ hy.1, hy.2⟩) hx, derivWithin_congr hd1 (hd1 hx)]
  have hwave_cl := waveOpWithin_eq_of_closure hS h.isOpen_openStrip h.closure_openStrip_eq.symm
    hu_c2 hf.continuousOn hu_wave
  refine matchingConds_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hu_left 0 self_mem_Ici; rw [h.gamma_zero, (hu_init 0 h0_Icc).1] at h1; linarith
  · have h1 : derivWithin (fun t ↦ u (t, γ t)) (Ici 0) 0 = derivWithin μ₁ (Ici 0) 0 :=
      derivWithin_congr (fun t ht ↦ hu_left t ht) (hu_left 0 self_mem_Ici)
    rw [hd_uγ 0 self_mem_Ici, h.gamma_zero, (hu_init 0 h0_Icc).2, hsnd_init 0 h0_Icc] at h1
    linarith
  · have h2 : derivWithin (derivWithin (fun t ↦ u (t, γ t)) (Ici 0)) (Ici 0) 0 =
        derivWithin (derivWithin μ₁ (Ici 0)) (Ici 0) 0 := by
      have heq : EqOn (derivWithin (fun t ↦ u (t, γ t)) (Ici 0)) (derivWithin μ₁ (Ici 0)) (Ici 0) :=
        fun t ht ↦ derivWithin_congr (fun s hs ↦ hu_left s hs) (hu_left t ht)
      rw [derivWithin_congr heq (heq self_mem_Ici)]
    have hd_comp0 : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 F (closedStrip l γ) →
        HasDerivWithinAt (fun t ↦ F (t, γ t))
          (partialFstWithin F (closedStrip l γ) (0, 0) +
            derivWithin γ (Ici 0) 0 * partialSndWithin F (closedStrip l γ) (0, 0)) (Ici 0) 0 :=
      fun hF ↦ by
        simpa [h.gamma_zero] using hasDerivWithinAt_comp_curve_within hF hmaps_γ self_mem_Ici
          (hasDerivWithinAt_id 0 (Ici 0))
          ((h.differentiableOn_gamma 0 self_mem_Ici).hasDerivWithinAt)
    have hγ'_c1 := hγ2.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
    have hd_prod := ((hγ'_c1.differentiableOn one_ne_zero 0 self_mem_Ici).hasDerivWithinAt).fun_mul
      (hd_comp0 (contDiffOn_one_partialSndWithin hS hu_c2))
    rw [derivWithin_congr hd_uγ (hd_uγ 0 self_mem_Ici),
      ((hd_comp0 (contDiffOn_one_partialFstWithin hS hu_c2)).fun_add hd_prod).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)] at h2
    have hmix : partialSndWithin (partialFstWithin u (closedStrip l γ)) (closedStrip l γ) (0, 0) =
        derivWithin ψ (Icc 0 l) 0 := by
      rw [← derivWithin_congr (fun y hy ↦ (hu_init y hy).2) ((hu_init 0 h0_Icc).2),
        derivWithin_snd_slice (uniqueDiffOn_Icc h.l_pos) (contDiffOn_one_partialFstWithin hS hu_c2)
          (fun y hy ↦ ⟨le_rfl, h.gamma_zero.symm ▸ hy.1, hy.2⟩) h0_Icc]
    have hsym := partialFstWithin_partialSndWithin_eq hS h.isOpen_openStrip
      h.closure_openStrip_eq.symm hu_c2 h00
    have hw0 := hwave_cl (0, 0) h00; rw [waveOpWithin_def] at hw0
    rw [h.gamma_zero, hsnd_init 0 h0_Icc, hsnd2_init 0 h0_Icc] at h2; rw [hmix] at hsym h2
    have hfst2 : partialFstWithin (partialFstWithin u (closedStrip l γ)) (closedStrip l γ) (0, 0) =
        a ^ 2 * derivWithin (derivWithin φ (Icc 0 l)) (Icc 0 l) 0 + f (0, 0) := by
      rw [hsnd2_init 0 h0_Icc] at hw0; linarith
    rw [hfst2, hsym] at h2; linear_combination -h2
  · have hbc0 := hu_right 0 self_mem_Ici; have hwl := hwave_cl (0, l) h0l
    rw [waveOpWithin_def] at hwl; rw [hsnd_init l hl_Icc] at hbc0
    rw [hsnd2_init l hl_Icc] at hwl; linarith

/-- **Theorem 1 (uniqueness and necessity)**: Every classical $C^2(\overline{Q})$ solution `u` of
the auxiliary problem agrees with `auxSol a l b γ φ ψ μ₁ μ₂ f C₁` on `closedStrip l γ`, and forces
`MatchingConds a l b γ φ ψ μ₁ μ₂ f` to hold. -/
theorem classicalAuxSol_eqOn_auxSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (h : IsCurvilinearHalfStrip a l γ) (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f)
    {u : ℝ × ℝ → ℝ} (hu : IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u) (C₁ : ℝ) :
    EqOn u (auxSol a l b γ φ ψ μ₁ μ₂ f C₁) (closedStrip l γ) ∧
      MatchingConds a l b γ φ ψ μ₁ μ₂ f := by
  have hmatch := matchingConds_of_isClassicalAuxSol h hsmooth hu
  obtain ⟨_, _, _, _, _, hf⟩ := smoothDataHyp_iff.mp hsmooth
  obtain ⟨hu_c2, hu_wave, hu_init, hu_left, hu_right⟩ := isClassicalAuxSol_iff.mp hu
  have hS := h.uniqueDiffOn_closedStrip; have ha := h.a_pos.ne'
  set w := curvilinearParticularSol a l γ f
  have hw2 := contDiff_two_curvilinearParticularSol h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf
  set v : ℝ × ℝ → ℝ := fun q ↦ u q - w q
  have hv_c2 : ContDiffOn ℝ 2 v (closedStrip l γ) := hu_c2.sub hw2.contDiffOn
  have hv_wave : ∀ q ∈ openStrip l γ, waveOp a v q = 0 := fun q hq ↦ by
    have hpde := curvilinearParticularSol_pde h.a_pos h.contDiffOn_gamma h.gamma_lt_l hf q
      (openStrip_subset_closedStrip hq)
    rw [waveOp_sub (hu_c2.contDiffAt (Filter.mem_of_superset (h.isOpen_openStrip.mem_nhds hq)
      openStrip_subset_closedStrip)) hw2.contDiffAt, hu_wave q hq, waveOp_def]; linarith
  have hc_mid : ∀ ξ η : ℝ,
      ((ξ + η) / 2 - a * ((η - ξ) / (2 * a)) = ξ) ∧
      ((ξ + η) / 2 + a * ((η - ξ) / (2 * a)) = η) :=
    fun ξ η ↦ ⟨by field_simp [ha]; ring, by field_simp [ha]; ring⟩
  let Φ : ℝ × ℝ → ℝ × ℝ := fun r ↦ ((r.2 - r.1) / (2 * a), (r.1 + r.2) / 2)
  have hex_cell : ∀ {i j : ℕ} (hij : |(i : ℤ) - (j : ℤ)| ≤ 1),
      ∃ g p : ℝ → ℝ, ContDiffOn ℝ 2 g (charIntervalG a l γ i) ∧
        ContDiffOn ℝ 2 p (charIntervalP a l γ j) ∧
        ∀ q ∈ closedCell a l γ i j, v q = g (q.2 - a * q.1) + p (q.2 + a * q.1) :=
    fun hij ↦ exists_dAlembert_on_closedCell h hij
      (hv_c2.mono fun _ hp ↦ hp.1) fun p hp ↦ hv_wave p hp.1
  obtain ⟨g₀, p₀, hg₀_c2, hp₀_c2, hdecomp₀⟩ := hex_cell (i := 0) (j := 0) (by norm_num)
  let K₁ : ℝ := g₀ 0 - φ 0 / 2
  set G := auxPieceG a l b γ φ ψ μ₁ μ₂ f K₁; set P := auxPieceP a l b γ φ ψ μ₁ μ₂ f K₁
  set IG := charIntervalG a l γ; set IP := charIntervalP a l γ
  have hd_tw_cell : ∀ {i j : ℕ} (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) {g1 p1 : ℝ → ℝ},
      ContDiffOn ℝ 2 g1 (IG i) → ContDiffOn ℝ 2 p1 (IP j) →
      (∀ r ∈ closedCell a l γ i j, v r = g1 (r.2 - a * r.1) + p1 (r.2 + a * r.1)) →
      ∀ r ∈ closedCell a l γ i j, partialFstWithin v (closedStrip l γ) r =
        -a * derivWithin g1 (IG i) (r.2 - a * r.1) +
          a * derivWithin p1 (IP j) (r.2 + a * r.1) := by
    intro i j hij g1 p1 hg1 hp1 hdec r hr
    have hd := (partialWithin_closedCell_eq h hij hv_c2).1 hr
    rw [partialFstWithin_congr hdec hr,
      partialFstWithin_travelingWave a (uniqueDiffOn_closedCell h hij)
        (hg1.of_le (by norm_num)) (hp1.of_le (by norm_num)) (fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hr] at hd
    exact hd.symm
  have hcell00 : ∀ q ∈ closedCell a l γ 0 0, v q = G 0 (q.2 - a * q.1) + P 0 (q.2 + a * q.1) := by
    have hIcc_G : IG 0 = Icc 0 l := charIntervalG_zero h
    have hIcc_P : IP 0 = Icc 0 l := charIntervalP_zero a l γ
    have hg₀' : ContDiffOn ℝ 2 g₀ (Icc 0 l) := hIcc_G ▸ hg₀_c2
    have hp₀' : ContDiffOn ℝ 2 p₀ (Icc 0 l) := hIcc_P ▸ hp₀_c2
    have hsum0 : ∀ x ∈ Icc 0 l, g₀ x + p₀ x = φ x := fun x hx ↦ by
      have hd := hdecomp₀ (0, x) (init_mem_closedCell_zero_zero h hx)
      have hv0 : v (0, x) = φ x := by
        simp [v, w, (hu_init x hx).1, curvilinearParticularSol_zero_left]
      simp only [mul_zero, sub_zero, add_zero] at hd; linarith
    have hdiff0 : ∀ x ∈ Icc 0 l,
        -a * derivWithin g₀ (Icc 0 l) x + a * derivWithin p₀ (Icc 0 l) x = ψ x := fun x hx ↦ by
      have h0x := init_mem_closedCell_zero_zero h hx
      have hd1 := hd_tw_cell (by norm_num : |(0 : ℤ) - (0 : ℤ)| ≤ 1) hg₀_c2 hp₀_c2 hdecomp₀ _ h0x
      rw [partialFstWithin_sub hS (hu_c2.of_le (by norm_num))
            (hw2.contDiffOn.of_le (by norm_num)) h0x.1,
        (hu_init x hx).2, partialFstWithin_eq_partialFst_of_contDiffAt (hS _ h0x.1)
          ((hw2.contDiffAt : ContDiffAt ℝ 2 w _).of_le (by norm_num)),
        partialFst_curvilinearParticularSol_zero_left h.a_pos h.contDiffOn_gamma
          h.gamma_lt_l hf x, hIcc_G, hIcc_P] at hd1
      simpa [mul_zero, sub_zero, add_zero] using hd1.symm
    have hsum_d : ∀ x ∈ Icc 0 l,
        derivWithin g₀ (Icc 0 l) x + derivWithin p₀ (Icc 0 l) x = derivWithin φ (Icc 0 l) x :=
      fun x hx ↦ by
        rw [← derivWithin_congr hsum0 (hsum0 x hx),
          derivWithin_fun_add (hg₀'.differentiableOn two_ne_zero x hx)
            (hp₀'.differentiableOn two_ne_zero x hx)]
    have hG_eq : EqOn g₀ (G 0) (Icc 0 l) := by
      let D : ℝ → ℝ := fun x ↦ g₀ x - G 0 x
      have hG_c2 : ContDiffOn ℝ 2 (G 0) (Icc 0 l) :=
        hIcc_G ▸ (contDiffOn_two_auxPieceGP h hsmooth b K₁ 0).1
      have hD_deriv : ∀ x ∈ Icc 0 l, HasDerivWithinAt D 0 (Icc 0 l) x := fun x hx ↦ by
        have hd := (hg₀'.differentiableOn two_ne_zero x hx).hasDerivWithinAt.fun_sub
          (hG_c2.differentiableOn two_ne_zero x hx).hasDerivWithinAt
        have hd_val : derivWithin g₀ (Icc 0 l) x - derivWithin (G 0) (Icc 0 l) x = 0 := by
          have hg1 := (derivWithin_auxPieceGP_zero h hsmooth b K₁ hx).1.1
          rw [show charIntervalG a l γ 0 = Icc 0 l from hIcc_G] at hg1
          have h1 := hsum_d x hx; have h2 := hdiff0 x hx
          have : a * (derivWithin g₀ (Icc 0 l) x + derivWithin p₀ (Icc 0 l) x) -
              (-a * derivWithin g₀ (Icc 0 l) x + a * derivWithin p₀ (Icc 0 l) x) =
              a * derivWithin φ (Icc 0 l) x - ψ x := by linear_combination a * h1 - h2
          have hsolve : derivWithin g₀ (Icc 0 l) x =
              derivWithin φ (Icc 0 l) x / 2 - (1 / (2 * a)) * ψ x := by
            field_simp [ha]; linarith
          linarith
        rwa [hd_val] at hd
      intro x hx
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hD_deriv
        (fun _ _ ↦ by simp) (convex_Icc 0 l) ⟨le_rfl, h.l_pos.le⟩ hx
      rw [show D 0 = 0 by simp [D, G, K₁], sub_zero, zero_mul, norm_le_zero_iff] at hmvt
      exact sub_eq_zero.mp hmvt
    have hP_eq : EqOn p₀ (P 0) (Icc 0 l) := fun x hx ↦ by
      have h1 := hsum0 x hx; have h2 := hG_eq hx; dsimp only [G, P] at h2 ⊢
      rw [auxPieceG_zero] at h2; rw [auxPieceP_zero]; linarith
    intro q hq; rw [hdecomp₀ q hq, hG_eq (hIcc_G ▸ hq.2.1), hP_eq (hIcc_P ▸ hq.2.2)]
  have hshift_G : ∀ {i' j' i'' j'' m : ℕ} {g1 p1 G' P' : ℝ → ℝ} {η₀ ξ₀ : ℝ},
      (∀ ξ ∈ IG m, Φ (ξ, η₀) ∈ closedCell a l γ i' j') →
      (∀ ξ ∈ IG m, Φ (ξ, η₀) ∈ closedCell a l γ i'' j'') →
      (∀ r ∈ closedCell a l γ i' j', v r = G' (r.2 - a * r.1) + P' (r.2 + a * r.1)) →
      (∀ r ∈ closedCell a l γ i'' j'', v r = g1 (r.2 - a * r.1) + p1 (r.2 + a * r.1)) →
      ξ₀ ∈ IG m → ∀ ξ ∈ IG m, g1 ξ = G' ξ + (g1 ξ₀ - G' ξ₀) := by
    intro i' j' i'' j'' m g1 p1 G' P' η₀ ξ₀ hmap1 hmap2 hGP hgp hξ₀ ξ hξ
    obtain ⟨e1, e2⟩ := hc_mid ξ η₀; obtain ⟨e3, e4⟩ := hc_mid ξ₀ η₀
    have a1 := hGP _ (hmap1 ξ hξ); have a2 := hgp _ (hmap2 ξ hξ)
    have a3 := hGP _ (hmap1 ξ₀ hξ₀); have a4 := hgp _ (hmap2 ξ₀ hξ₀)
    dsimp only [Φ] at a1 a2 a3 a4; rw [e1, e2] at a1 a2; rw [e3, e4] at a3 a4; linarith
  have hshift_P : ∀ {i' j' i'' j'' m : ℕ} {g1 p1 G' P' : ℝ → ℝ} {ξ₀ η₀ : ℝ},
      (∀ η ∈ IP m, Φ (ξ₀, η) ∈ closedCell a l γ i' j') →
      (∀ η ∈ IP m, Φ (ξ₀, η) ∈ closedCell a l γ i'' j'') →
      (∀ r ∈ closedCell a l γ i' j', v r = G' (r.2 - a * r.1) + P' (r.2 + a * r.1)) →
      (∀ r ∈ closedCell a l γ i'' j'', v r = g1 (r.2 - a * r.1) + p1 (r.2 + a * r.1)) →
      η₀ ∈ IP m → ∀ η ∈ IP m, p1 η = P' η + (p1 η₀ - P' η₀) := by
    intro i' j' i'' j'' m g1 p1 G' P' ξ₀ η₀ hmap1 hmap2 hGP hgp hη₀ η hη
    obtain ⟨e1, e2⟩ := hc_mid ξ₀ η; obtain ⟨e3, e4⟩ := hc_mid ξ₀ η₀
    have a1 := hGP _ (hmap1 η hη); have a2 := hgp _ (hmap2 η hη)
    have a3 := hGP _ (hmap1 η₀ hη₀); have a4 := hgp _ (hmap2 η₀ hη₀)
    dsimp only [Φ] at a1 a2 a3 a4; rw [e1, e2] at a1 a2; rw [e3, e4] at a3 a4; linarith
  have hcells : ∀ (n i j : ℕ), i + j ≤ n → |(i : ℤ) - (j : ℤ)| ≤ 1 →
      ∀ q ∈ closedCell a l γ i j, v q = G i (q.2 - a * q.1) + P j (q.2 + a * q.1) := by
    intro n; induction n with
    | zero =>
      intro i j hij_sum _ q hq
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; exact hcell00 q hq
    | succ m ih =>
      intro i j hij_sum hij q hq
      have hdiag : ∀ k : ℕ, k + k ≤ m → ∀ r ∈ closedCell a l γ k k,
          v r = G k (r.2 - a * r.1) + P k (r.2 + a * r.1) :=
        fun k hk ↦ ih k k hk (by norm_num : |(k : ℤ) - (k : ℤ)| ≤ 1)
      have htri : (i = 0 ∧ j = 0) ∨ (∃ k, i = k + 1 ∧ j = k + 1) ∨ j = i + 1 ∨ i = j + 1 := by
        have := abs_le.mp hij; rcases eq_or_ne i j with rfl | _
        · cases i with
          | zero => exact Or.inl ⟨rfl, rfl⟩
          | succ k => exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
        · omega
      rcases htri with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | rfl | rfl
      · exact hcell00 q hq
      · obtain ⟨g1, p1, hg1, hp1, hdec⟩ := hex_cell hij
        let c₁ := g1 (knotG a l γ (k + 2)) - G (k + 1) (knotG a l γ (k + 2))
        let c₂ := p1 (knotP a l γ (k + 2)) - P (k + 1) (knotP a l γ (k + 2))
        have hg_shift : ∀ ξ ∈ IG (k + 1), g1 ξ = G (k + 1) ξ + c₁ :=
          hshift_G (fun ξ hξ ↦ (charMid_mem_closedCell_inter_subdiag_G h k hξ).1)
            (fun ξ hξ ↦ (charMid_mem_closedCell_inter_subdiag_G h k hξ).2)
            (ih (k + 1) k (by omega) (by norm_num)) hdec ⟨le_rfl, (knotG_succ_lt h (k + 1)).le⟩
        have hp_shift : ∀ η ∈ IP (k + 1), p1 η = P (k + 1) η + c₂ :=
          hshift_P (fun η hη ↦ (charMid_mem_closedCell_inter_superdiag_P h k hη).1)
            (fun η hη ↦ (charMid_mem_closedCell_inter_superdiag_P h k hη).2)
            (ih k (k + 1) (by omega) (by norm_num)) hdec ⟨(knotP_lt_succ h (k + 1)).le, le_rfl⟩
        have hc_sum : c₁ + c₂ = 0 := by
          have hcorn :=
            charMid_mem_closedCell_inter_subdiag_P h k ⟨(knotP_lt_succ h k).le, le_rfl⟩
          have hcorn2 :=
            charMid_mem_closedCell_inter_superdiag_G h k ⟨le_rfl, (knotG_succ_lt h k).le⟩
          have hcorn3 :=
            charMid_mem_closedCell_inter_superdiag_P h k ⟨le_rfl, (knotP_lt_succ h (k + 1)).le⟩
          obtain ⟨e1, e2⟩ := hc_mid (knotG a l γ (k + 1)) (knotP a l γ (k + 1))
          have hkk := hdiag k (by omega) _ hcorn.1
          have hk1k := ih (k + 1) k (by omega) (by norm_num) _ hcorn.2
          have hkk1 := ih k (k + 1) (by omega) (by norm_num) _ hcorn2.2
          have hk1k1 := hdec _ hcorn3.2
          dsimp only at hkk hk1k hkk1 hk1k1; rw [e1, e2] at hkk hk1k hkk1 hk1k1
          rw [hg_shift _ ⟨(knotG_succ_lt h (k + 1)).le, le_rfl⟩,
            hp_shift _ ⟨le_rfl, (knotP_lt_succ h (k + 1)).le⟩] at hk1k1; linarith
        rw [hdec q hq, hg_shift _ hq.2.1, hp_shift _ hq.2.2]; linarith
      · obtain ⟨g1, p1, hg1, hp1, hdec⟩ := hex_cell hij
        let c := p1 (knotP a l γ (i + 1)) - P i (knotP a l γ (i + 1))
        have hg_shift : ∀ ξ ∈ IG i, g1 ξ = G i ξ - c := by
          intro ξ hξ
          have h1 := hshift_G (fun ξ' hξ' ↦ (charMid_mem_closedCell_inter_superdiag_G h i hξ').1)
            (fun ξ' hξ' ↦ (charMid_mem_closedCell_inter_superdiag_G h i hξ').2)
            (hdiag i (by omega)) hdec ⟨le_rfl, (knotG_succ_lt h i).le⟩ ξ hξ
          have hmid0 :=
            charMid_mem_closedCell_inter_superdiag_G h i ⟨le_rfl, (knotG_succ_lt h i).le⟩
          obtain ⟨e1, e2⟩ := hc_mid (knotG a l γ (i + 1)) (knotP a l γ (i + 1))
          have a1 := hdiag i (by omega) _ hmid0.1; have a2 := hdec _ hmid0.2
          dsimp only at a1 a2; rw [e1, e2] at a1 a2; dsimp only [c] at h1 ⊢; linarith
        have hp_shift : ∀ z ∈ IP (i + 1), p1 z = P (i + 1) z + c := by
          have hz01 := knotP_lt_succ h (i + 1); have hcell_ud := uniqueDiffOn_closedCell h hij
          have hI_ud := uniqueDiffOn_charIntervalG h i
          have hJ_ud := uniqueDiffOn_charIntervalP h (i + 1)
          have hpt0 := rightBoundary_mem_closedCell h i
            (⟨le_rfl, (strictMono_lSeq h (Nat.lt_succ_self i)).le⟩ :
              lSeq a l γ i ∈ Icc (lSeq a l γ i) (lSeq a l γ (i + 1)))
          have hpt0_diag : (lSeq a l γ i, l) ∈ closedCell a l γ i i := by
            refine ⟨hpt0.1, hpt0.2.1, ?_⟩; rw [charIntervalP_def, knotP_succ]
            exact ⟨(strictMono_knotP h (Nat.lt_succ_self i)).le, le_rfl⟩
          have hg'_eq : ∀ ξ ∈ IG i, derivWithin g1 (IG i) ξ = derivWithin (G i) (IG i) ξ :=
            fun ξ hξ ↦ by rw [derivWithin_congr hg_shift (hg_shift ξ hξ), derivWithin_sub_const]
          have hg''_eq : ∀ ξ ∈ IG i,
              derivWithin (derivWithin g1 (IG i)) (IG i) ξ =
                derivWithin (derivWithin (G i) (IG i)) (IG i) ξ :=
            fun ξ hξ ↦ by rw [derivWithin_congr hg'_eq (hg'_eq ξ hξ)]
          have hp'_left : derivWithin p1 (IP (i + 1)) (knotP a l γ (i + 1)) =
              derivWithin (P i) (IP i) (knotP a l γ (i + 1)) := by
            have hd1 := hd_tw_cell hij hg1 hp1 hdec _ hpt0
            have hd2 := hd_tw_cell (by norm_num : |(i : ℤ) - (i : ℤ)| ≤ 1)
              (contDiffOn_two_auxPieceGP h hsmooth b K₁ i).1
              (contDiffOn_two_auxPieceGP h hsmooth b K₁ i).2 (hdiag i (by omega)) _ hpt0_diag
            have hkp : l + a * lSeq a l γ i = knotP a l γ (i + 1) := (knotP_succ a l γ i).symm
            rw [hkp] at hd1 hd2; rw [hg'_eq _ hpt0.2.1] at hd1
            exact mul_left_cancel₀ ha (by linarith :
              a * derivWithin p1 (IP (i + 1)) (knotP a l γ (i + 1)) =
                a * derivWithin (P i) (IP i) (knotP a l γ (i + 1)))
          have hp_ode : ∀ z ∈ IP (i + 1),
              a ^ 2 * derivWithin (derivWithin p1 (IP (i + 1))) (IP (i + 1)) z +
                b * derivWithin p1 (IP (i + 1)) z =
              μ₂ ((z - l) / a) -
                a ^ 2 * derivWithin (derivWithin (G i) (IG i)) (IG i) (2 * l - z) -
                b * derivWithin (G i) (IG i) (2 * l - z) -
                b * partialSndWithin w (closedStrip l γ) ((z - l) / a, l) -
                partialFstWithin (partialFstWithin w (closedStrip l γ)) (closedStrip l γ)
                  ((z - l) / a, l) := by
            intro z hz; have ht_mem := sub_l_div_a_mem_Icc_lSeq h hz
            have hpt := rightBoundary_mem_closedCell h i ht_mem
            have hz_eq : l + a * ((z - l) / a) = z := by field_simp [ha]; ring
            have h2l_eq : l - a * ((z - l) / a) = 2 * l - z := by field_simp [ha]; ring
            have hbc_u := hu_right ((z - l) / a) ((lSeq_nonneg h i).trans ht_mem.1)
            have hw1 : ContDiffOn ℝ 1 w (closedStrip l γ) := hw2.contDiffOn.of_le (by norm_num)
            have hu1 : ContDiffOn ℝ 1 u (closedStrip l γ) := hu_c2.of_le (by norm_num)
            obtain ⟨hd_v_snd, hd_v_fst2⟩ := (partialWithin_closedCell_eq h hij hv_c2).2 _ hpt
            have hd_v_strip :
                partialFstWithin (partialFstWithin v (closedStrip l γ)) (closedStrip l γ)
                    ((z - l) / a, l) +
                  b * partialSndWithin v (closedStrip l γ) ((z - l) / a, l) =
                μ₂ ((z - l) / a) - b * partialSndWithin w (closedStrip l γ) ((z - l) / a, l) -
                  partialFstWithin (partialFstWithin w (closedStrip l γ)) (closedStrip l γ)
                    ((z - l) / a, l) := by
              rw [partialFstWithin_congr (fun _ hr ↦ partialFstWithin_sub hS hu1 hw1 hr) hpt.1,
                partialFstWithin_sub hS (contDiffOn_one_partialFstWithin hS hu_c2)
                  (contDiffOn_one_partialFstWithin hS hw2.contDiffOn) hpt.1,
                partialSndWithin_sub hS hu1 hw1 hpt.1]; linarith
            rw [← hd_v_fst2, ← hd_v_snd,
              partialFstWithin_congr (fun r hr ↦ partialFstWithin_congr hdec hr) hpt,
              partialFstWithin_twice_travelingWave a hcell_ud hI_ud hJ_ud hg1 hp1
                (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hpt, partialSndWithin_congr hdec hpt,
              partialSndWithin_travelingWave a hcell_ud (hg1.of_le (by norm_num))
                (hp1.of_le (by norm_num)) (fun _ hr ↦ ⟨hr.2.1, hr.2.2⟩) hpt,
              hz_eq, h2l_eq, hg'_eq _ (h2l_eq ▸ hpt.2.1), hg''_eq _ (h2l_eq ▸ hpt.2.1)]
              at hd_v_strip
            linarith
          have h_rhs :=
            continuousOn_auxPieceP_rhs h hsmooth i (contDiffOn_two_auxPieceGP h hsmooth b K₁ i).1 b
          dsimp only [IP, IG, G, P, w] at hp_ode hp1 hp'_left ⊢
          rw [charIntervalP_def] at h_rhs hp_ode hp1 hp'_left ⊢
          intro z hz; rw [boundaryOdeSol_unique hz01 ha h_rhs hp1 (show p1 (knotP a l γ (i + 1)) =
              auxPieceP a l b γ φ ψ μ₁ μ₂ f K₁ i (knotP a l γ (i + 1)) + c by dsimp [c, P]; ring)
            hp'_left hp_ode z hz, boundaryOdeSol_shift_P₀, ← auxPieceP_succ]
        rw [hdec q hq, hg_shift _ hq.2.1, hp_shift _ hq.2.2]; ring
      · obtain ⟨g1, p1, hg1, hp1, hdec⟩ := hex_cell hij
        let c := g1 (knotG a l γ (j + 1)) - G j (knotG a l γ (j + 1))
        have hp_shift : ∀ η ∈ IP j, p1 η = P j η - c := by
          intro η hη
          have h1 := hshift_P (fun η' hη' ↦ (charMid_mem_closedCell_inter_subdiag_P h j hη').1)
            (fun η' hη' ↦ (charMid_mem_closedCell_inter_subdiag_P h j hη').2)
            (hdiag j (by omega)) hdec ⟨(knotP_lt_succ h j).le, le_rfl⟩ η hη
          have hmid0 := charMid_mem_closedCell_inter_subdiag_P h j ⟨(knotP_lt_succ h j).le, le_rfl⟩
          obtain ⟨e1, e2⟩ := hc_mid (knotG a l γ (j + 1)) (knotP a l γ (j + 1))
          have a1 := hdiag j (by omega) _ hmid0.1; have a2 := hdec _ hmid0.2
          dsimp only at a1 a2; rw [e1, e2] at a1 a2; dsimp only [c] at h1 ⊢; linarith
        have hg_shift : ∀ z ∈ IG (j + 1), g1 z = G (j + 1) z + c := by
          intro z hz; have ht := phiMinus_mem_Icc_rSeq h hz
          have h1 := hdec _ (leftBoundary_mem_closedCell h j ht)
          have h2 : v (phiMinus a γ z, γ (phiMinus a γ z)) =
              μ₁ (phiMinus a γ z) - w (phiMinus a γ z, γ (phiMinus a γ z)) := by
            simp [v, hu_left _ ((rSeq_nonneg h j).trans ht.1)]
          have hgm : γ (phiMinus a γ z) - a * phiMinus a γ z = z :=
            gammaMinus_phiMinus h (nonpos_of_mem_charIntervalG_succ h hz)
          have hgp : γ (phiMinus a γ z) + a * phiMinus a γ z = gammaPlus a γ (phiMinus a γ z) := rfl
          rw [hgm, hgp, hp_shift _ (gammaPlus_phiMinus_mem_charIntervalP h hz)] at h1
          dsimp only [G, P] at h1 ⊢; rw [auxPieceG_succ]; linarith
        rw [hdec q hq, hg_shift _ hq.2.1, hp_shift _ hq.2.2]; ring
  have heq_K₁ : EqOn u (auxSol a l b γ φ ψ μ₁ μ₂ f K₁) (closedStrip l γ) := by
    intro q hq
    have hq_mem : q ∈ ⋃ (i : ℕ) (j : ℕ) (_ : |(i : ℤ) - (j : ℤ)| ≤ 1), closedCell a l γ i j := by
      rwa [iUnion_tridiag_closedCell h]
    obtain ⟨i, j, hij, hq_cell⟩ := by simpa only [mem_iUnion] using hq_mem
    have hvq := hcells (i + j) i j le_rfl hij q hq_cell
    rw [auxSol_eq_on_closedCell h hsmooth hmatch K₁ hq_cell]; dsimp [v, G, P] at hvq; linarith
  exact ⟨fun q hq ↦ by
    rw [heq_K₁ hq, auxSol_eq_zero_C1 a l b γ φ ψ μ₁ μ₂ f K₁ q,
      auxSol_eq_zero_C1 a l b γ φ ψ μ₁ μ₂ f C₁ q], hmatch⟩

/-- **Theorem 1 (uniqueness)**: Any two classical $C^2(\overline{Q})$ solutions of the auxiliary
problem agree on `closedStrip l γ`. -/
theorem unique_classicalAuxSol (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (h : IsCurvilinearHalfStrip a l γ) (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f)
    {u₁ u₂ : ℝ × ℝ → ℝ} (hu₁ : IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₁)
    (hu₂ : IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u₂) :
    EqOn u₁ u₂ (closedStrip l γ) := fun q hq ↦ by
  rw [(classicalAuxSol_eqOn_auxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hu₁ 0).1 hq,
    (classicalAuxSol_eqOn_auxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hu₂ 0).1 hq]

/-- **Theorem 1 (solvability equivalence)**: Under `IsCurvilinearHalfStrip` and `SmoothDataHyp`,
a classical $C^2(\overline{Q})$ solution of the auxiliary mixed problem exists if and only if
the corner matching conditions (25)–(28) (`MatchingConds`) hold. -/
theorem existsUnique_classicalAuxSol_iff (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (h : IsCurvilinearHalfStrip a l γ) (hsmooth : SmoothDataHyp l γ φ ψ μ₁ μ₂ f) :
    (∃ u : ℝ × ℝ → ℝ, IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u) ↔
      MatchingConds a l b γ φ ψ μ₁ μ₂ f :=
  ⟨fun ⟨_, hu⟩ ↦ (classicalAuxSol_eqOn_auxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hu 0).2,
   fun hm ↦ ⟨auxSol a l b γ φ ψ μ₁ μ₂ f 0,
     auxSol_isClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f h hsmooth hm 0⟩⟩

end Theorem1

/-! ### 2. Counterexamples to Printed Corner Matching Formulas (26) and (28) -/

section MatchingCounterexamples

private lemma isClassicalAuxSol_stationary_x {γ φ d1 : ℝ → ℝ} {d2 : ℝ}
    (hstrip : IsCurvilinearHalfStrip 1 1 γ) (hφ_c2 : ContDiff ℝ 2 φ)
    (hd1 : ∀ y : ℝ, HasDerivAt φ (d1 y) y) (hd2 : ∀ y : ℝ, HasDerivAt d1 d2 y) :
    IsClassicalAuxSol 1 1 1 γ φ (fun _ ↦ 0) (fun t ↦ φ (γ t))
      (fun _ ↦ d1 1) (fun _ ↦ -d2) (fun p ↦ φ p.2) := by
  have hS := hstrip.uniqueDiffOn_closedStrip
  have hu_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.2) := hφ_c2.comp contDiff_snd
  have h1 : partialFst (fun p : ℝ × ℝ ↦ φ p.2) = fun _ ↦ 0 :=
    funext fun q ↦ (hasDerivAt_const q.1 (φ q.2)).deriv
  have h2 : partialSnd (fun p : ℝ × ℝ ↦ φ p.2) = fun q : ℝ × ℝ ↦ d1 q.2 :=
    funext fun q ↦ (hd1 q.2).deriv
  refine isClassicalAuxSol_iff.mpr
    ⟨hu_c2.contDiffOn, fun p _ ↦ ?_, fun x hx ↦ ⟨rfl, ?_⟩, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
  · rw [waveOp_def, h1, h2, partialSnd_def]
    change deriv (fun _ ↦ (0 : ℝ)) p.1 - 1 ^ 2 * deriv d1 p.2 = -d2
    rw [deriv_const, (hd2 p.2).deriv]; ring
  · have h0x : ((0 : ℝ), x) ∈ closedStrip 1 γ :=
      ⟨le_rfl, by rw [hstrip.gamma_zero]; exact hx.1, hx.2⟩
    rw [partialFstWithin_eq_partialFst_of_contDiffAt (hS _ h0x)
      (hu_c2.contDiffAt.of_le (by norm_num))]
    exact (hasDerivAt_const (0 : ℝ) (φ x)).deriv
  · have ht1 : (t, (1 : ℝ)) ∈ closedStrip 1 γ :=
      ⟨ht, by linarith [hstrip.gamma_lt_l t ht], le_rfl⟩
    rw [partialFstWithin_twice_eq_of_contDiffAt hS ht1 hu_c2.contDiffAt, h1,
      partialSndWithin_eq_partialSnd_of_contDiffAt (hS _ ht1)
        (hu_c2.contDiffAt.of_le (by norm_num)),
      partialSnd_def]
    change deriv (fun _ ↦ (0 : ℝ)) t + 1 * deriv φ 1 = d1 1; rw [deriv_const, (hd1 1).deriv]; ring

/-- Counterexample showing that printed Eq. (28) in `arXiv:2507.08859v1` (p. 4, line 269, which
evaluates `φ'` at `0` instead of `l`) is false for genuine $C^2(\overline{Q})$ solutions:
for $a = l = b = 1$, $\gamma \equiv 0$, $\varphi(x) = x - x^2/2$, $\psi \equiv 0$, $\mu_1 \equiv 0$,
$\mu_2 \equiv 0$, $f \equiv 1$, the stationary solution $u(t, x) = x - x^2/2$ satisfies
`IsClassicalAuxSol` and `MatchingConds`, whereas `PrintedMatchingCond28` evaluates to $-1 \ne 0$. -/
theorem printed_matching_28_counterexample :
    ∃ (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ),
      IsCurvilinearHalfStrip a l γ ∧ SmoothDataHyp l γ φ ψ μ₁ μ₂ f ∧
      IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u ∧ MatchingConds a l b γ φ ψ μ₁ μ₂ f ∧
      ¬ PrintedMatchingCond28 a l b φ μ₂ f := by
  let φ : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2
  have hstrip := isCurvilinearHalfStrip_zero zero_lt_one zero_lt_one
  have hd1 : ∀ y : ℝ, HasDerivAt φ (1 - y) y := fun y ↦ by
    convert (hasDerivAt_id y).sub (((hasDerivAt_id y).mul (hasDerivAt_id y)).div_const 2) using 1
    · ext s; dsimp [φ]; ring
    · simp
  have hd2 : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) y :=
    fun y ↦ by simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
  have hu_sol : IsClassicalAuxSol 1 1 1 (fun _ ↦ 0) φ (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun p ↦ φ p.2) := by
    convert isClassicalAuxSol_stationary_x hstrip (by fun_prop) hd1 hd2 using 1 <;>
      ext <;> simp [φ]
  have hsmooth : SmoothDataHyp 1 (fun _ ↦ 0) φ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) :=
    smoothDataHyp_iff.mpr
      ⟨by fun_prop, contDiffOn_const, contDiffOn_const, continuousOn_const, contDiffOn_const,
       contDiffOn_const⟩
  have hφ' : derivWithin φ (Icc 0 1) 0 = 1 - 0 :=
    (hd1 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  have hφ'' : derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) 1 = -1 := by
    have heq : EqOn (derivWithin φ (Icc 0 1)) (fun y ↦ 1 - y) (Icc 0 1) :=
      fun y hy ↦ (hd1 y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
    rw [derivWithin_congr heq (heq ⟨zero_le_one, le_rfl⟩)]
    exact (hd2 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨1, 1, 1, fun _ ↦ 0, φ, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun p ↦ φ p.2,
    hstrip, hsmooth, hu_sol,
    (classicalAuxSol_eqOn_auxSol _ _ _ _ _ _ _ _ _ hstrip hsmooth hu_sol 0).2, ?_⟩
  rw [PrintedMatchingCond28_def, hφ', hφ'']; norm_num

/-- Counterexample showing that printed Eq. (26) in `arXiv:2507.08859v1` (p. 4, line 267, which
prints `+ γ'(0) φ'(0)` instead of `- γ'(0) φ'(0)`) is false for genuine $C^2(\overline{Q})$
solutions: for $a = l = b = 1$, $\gamma(t) = -t/2$, $\varphi(x) = x$, $\psi \equiv 0$,
$\mu_1(t) = -t/2$, $\mu_2 \equiv 1$, $f \equiv 0$, the stationary solution $u(t, x) = x$ satisfies
`IsClassicalAuxSol` and `MatchingConds`, whereas `PrintedMatchingCond26` evaluates to $-1 \ne 0$. -/
theorem printed_matching_26_counterexample :
    ∃ (a l b : ℝ) (γ φ ψ μ₁ μ₂ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ),
      IsCurvilinearHalfStrip a l γ ∧ SmoothDataHyp l γ φ ψ μ₁ μ₂ f ∧
      IsClassicalAuxSol a l b γ φ ψ μ₁ μ₂ f u ∧ MatchingConds a l b γ φ ψ μ₁ μ₂ f ∧
      ¬ PrintedMatchingCond26 l γ φ ψ μ₁ := by
  let γ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * t
  have hstrip := isCurvilinearHalfStrip_linear_neg (a := 1) (l := 1) (c := 1 / 2)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  have hu_sol :
      IsClassicalAuxSol 1 1 1 γ id (fun _ ↦ 0) γ (fun _ ↦ 1) (fun _ ↦ 0) (fun p ↦ p.2) := by
    convert isClassicalAuxSol_stationary_x hstrip contDiff_id
      (fun y ↦ hasDerivAt_id y) (fun y ↦ hasDerivAt_const y (1 : ℝ)) using 1 <;> ext <;> simp [γ]
  have hsmooth : SmoothDataHyp 1 γ id (fun _ ↦ 0) γ (fun _ ↦ 1) (fun _ ↦ 0) :=
    smoothDataHyp_iff.mpr
      ⟨contDiffOn_id, contDiffOn_const, contDiffOn_const.mul contDiffOn_id, continuousOn_const,
       contDiffOn_const.mul contDiffOn_id, contDiffOn_const⟩
  have hγ' : derivWithin γ (Ici 0) 0 = -(1 / 2 : ℝ) := by
    have hd : HasDerivAt γ (-(1 / 2 : ℝ)) 0 := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ))
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hid' : derivWithin id (Icc (0 : ℝ) 1) 0 = 1 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨1, 1, 1, γ, id, fun _ ↦ 0, γ, fun _ ↦ 1, fun _ ↦ 0, fun p ↦ p.2,
    hstrip, hsmooth, hu_sol,
    (classicalAuxSol_eqOn_auxSol _ _ _ _ _ _ _ _ _ hstrip hsmooth hu_sol 0).2, ?_⟩
  rw [PrintedMatchingCond26_def, hγ', hid']; norm_num

end MatchingCounterexamples

end Papers.arxiv_2507_08859
