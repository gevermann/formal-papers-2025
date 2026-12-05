module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.TelegraphSpatialDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Telegraph Equation Solution Formula, Time Regularity, and Theorem 1

Complete proof of Section 3 Theorem 1 for the half-line telegraph
equation with potential $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$:
* Second-order spatial FTC identity `uBetaXOn_sub_zero_left_eq_integral_uBetaXXOn` and
  $W^2_1([0, t]; \mathbb{C}^n)$ regularity (`isInW21On_uBeta_on`, `isInW21On_uBeta`).
* Time derivatives `uBetaT`, `uBetaTT`, `uBetaTOn`, `uBetaTTOn` with `@[simp]`/`_def` APIs,
  classical $t$-differentiability via dominated differentiation under the Duhamel integral, and
  two-fold time integration by parts (`uBetaTTOn_ibp_decomp`).
* Pointwise cancellation of $w_0$ derivatives (`uBetaTTOn_sub_uBetaXXOn_add_q`), yielding both the
  finite-horizon Theorem 1 (`theorem_solution_on`) and the half-line Theorem 1 (`theorem_solution`).

## Main declarations

* `Papers.arxiv_2503_09397.uBetaT`, `Papers.arxiv_2503_09397.uBetaTT`,
  `Papers.arxiv_2503_09397.uBetaTOn`, `Papers.arxiv_2503_09397.uBetaTTOn`.
* `Papers.arxiv_2503_09397.uBeta_hasClassicalW21DerivsOn_on`,
  `Papers.arxiv_2503_09397.uBeta_hasClassicalW21DerivsOn`,
  `Papers.arxiv_2503_09397.isInW21On_uBeta_on`,
  `Papers.arxiv_2503_09397.isInW21On_uBeta`.
* `Papers.arxiv_2503_09397.theorem_solution_on`,
  `Papers.arxiv_2503_09397.theorem_solution`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3, Theorem 1
  (`\label{theorem solution}`, lines 537--620) and `\eqref{formula for u-f-hat}`,
  `\eqref{u1}`--`\eqref{u3}`.

## Formalization Notes

* `main.tex:578, 582`: $f_{\mathrm{v}}(x, s)$ is a typo for $f_{\mathrm{v}}(t - s)$.
* `main.tex:619`: $-u^{f_{\mathrm{v}}}(x, t)$ is a typo for $-u^{f_{\mathrm{v}}}_{tt}(x, t)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ContDiff ENNReal Interval Topology

/-! ### 1. Second Spatial Derivative and $W^2_1([0, t])$ Regularity -/

@[simp]
theorem zeroExtendHalfLine_deriv_deriv_eq {n : ℕ} (fv : ℝ → Vec n) :
    zeroExtendHalfLine (deriv (deriv (zeroExtendHalfLine fv))) =
      deriv (deriv (zeroExtendHalfLine fv)) := by
  simpa only [zeroExtendHalfLine_deriv_eq] using
    zeroExtendHalfLine_deriv_eq (deriv (zeroExtendHalfLine fv))

@[simp]
theorem zeroExtendHalfLine_derivWithin_derivWithin_Iic_eq {n : ℕ} (T : ℝ) (fv : ℝ → Vec n) :
    zeroExtendHalfLine (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) =
      derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) := by
  simpa only [zeroExtendHalfLine_derivWithin_Iic_eq] using
    zeroExtendHalfLine_derivWithin_Iic_eq T (derivWithin (zeroExtendHalfLine fv) (Iic T))

private lemma IsSmoothControlOn.derivWithin_derivWithin_Iic {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    IsSmoothControlOn T
      (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) := by
  have h := hfv.derivWithin_Iic.derivWithin_Iic
  rwa [zeroExtendHalfLine_derivWithin_Iic_eq] at h

private lemma IsSmoothControlOn.deriv_zero_at_zero {n : ℕ} {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    deriv (zeroExtendHalfLine fv) 0 = 0 ∧
      deriv (deriv (zeroExtendHalfLine fv)) 0 = 0 := by
  obtain ⟨δ, hδ, hz⟩ := hfv.zeroExtendHalfLine_eq_zero_of_le
  have h1 : ∀ r < δ, deriv (zeroExtendHalfLine fv) r = 0 := fun r hr ↦ by
    have hev : zeroExtendHalfLine fv =ᶠ[𝓝 r] fun _ ↦ (0 : Vec n) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; exact hz s hs.le
    rw [hev.deriv_eq, deriv_const]
  have h2 : deriv (deriv (zeroExtendHalfLine fv)) 0 = 0 := by
    have hev : deriv (zeroExtendHalfLine fv) =ᶠ[𝓝 0] fun _ ↦ (0 : Vec n) := by
      filter_upwards [Iio_mem_nhds hδ] with s hs; exact h1 s hs
    rw [hev.deriv_eq, deriv_const]
  exact ⟨h1 0 hδ, h2⟩

private lemma ii_mono_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (c d : ℝ) (hf : IntervalIntegrable f volume a b)
    (hab : a ≤ b) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hcd]; exact hsub)

private lemma smoothControlOn_deriv_cont_ftc {n : ℕ} {T t : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) (ht : t ∈ Icc 0 T) :
    ContinuousOn (zeroExtendHalfLine fv) (Icc 0 t) ∧
    ContinuousOn (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Icc 0 t) ∧
    ContinuousOn
      (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) (Icc 0 t) ∧
    (∀ a b : ℝ, a ≤ b → b ≤ t →
      zeroExtendHalfLine fv b - zeroExtendHalfLine fv a =
        ∫ r in a..b, derivWithin (zeroExtendHalfLine fv) (Iic T) r) ∧
    (∀ a b : ℝ, a ≤ b → b ≤ t →
      derivWithin (zeroExtendHalfLine fv) (Iic T) b -
          derivWithin (zeroExtendHalfLine fv) (Iic T) a =
        ∫ r in a..b,
          derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) r) := by
  have hsubT : Icc 0 t ⊆ Iic T := fun _ hx ↦ hx.2.trans ht.2
  have hc0 : ContinuousOn (zeroExtendHalfLine fv) (Icc 0 t) :=
    hfv.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsubT
  have hc1 : ContinuousOn (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Icc 0 t) := by
    have hc := hfv.derivWithin_Iic.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsubT
    rwa [zeroExtendHalfLine_derivWithin_Iic_eq] at hc
  have hc2 : ContinuousOn
      (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) (Icc 0 t) := by
    have hc :=
      hfv.derivWithin_derivWithin_Iic.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono hsubT
    rwa [zeroExtendHalfLine_derivWithin_derivWithin_Iic_eq] at hc
  refine ⟨hc0, hc1, hc2, fun a b hab hbt ↦
    (hfv.integral_derivWithin_Iic_eq hab (hbt.trans ht.2)).symm, fun a b hab hbt ↦ ?_⟩
  have h := hfv.derivWithin_Iic.integral_derivWithin_Iic_eq hab (hbt.trans ht.2)
  simp only [zeroExtendHalfLine_derivWithin_Iic_eq] at h
  exact h.symm

private lemma intervalIntegrable_wtXX_inner {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    {g : ℝ → Vec n} (hg_cont : ContinuousOn g (Icc 0 t)) :
    IntervalIntegrable (fun y ↦ ∫ s in y..t, wtXX q y s (g (t - s))) volume 0 x := by
  have ht : 0 ≤ t := hx.trans hxt
  let fwtXX : ℝ × ℝ → Vec n := fun p ↦ wtXX q p.1 p.2 (g (t - p.2))
  have hfwtXX_int : IntegrableOn fwtXX (spacetimeTri t) volume :=
    integrableOn_opMat_apply_of_compact (measurableSet_charTri t) (isCompact_spacetimeTri t)
      le_rfl (integrableOn_wtXX_spacetimeTri hq ht)
      (hg_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t - p.2) (spacetimeTri t))
        fun _ hp ↦ ⟨by linarith [hp.2.2], by linarith [hp.1, hp.2.1]⟩)
  obtain ⟨hii, _, _⟩ := fubini_tri_lower ht (hfwtXX_int.mono_set fun p hp ↦
    ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩)
  exact ii_mono_Icc 0 x hii ht hx (Icc_subset_Icc_right hxt)

private lemma spatial_deriv_two_phiA {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) {g g' : ℝ → Vec n}
    (hg0 : g 0 = 0) (hg_cont : ContinuousOn g (Icc 0 t)) (hg'_cont : ContinuousOn g' (Icc 0 t))
    (hg_ftc : ∀ a b : ℝ, a ≤ b → b ≤ t → g b - g a = ∫ r in a..b, g' r) :
    ((∫ σ in x..((t + x) / 2), qCLM q σ (g (t + x - 2 * σ))) -
        ∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ)) =
      ∫ y in (0 : ℝ)..x,
        (-qCLM q y (g (t - y)) +
          ∫ σ in y..((t + y) / 2), qCLM q σ (g' (t + y - 2 * σ)))) ∧
    IntervalIntegrable
      (fun y ↦ ∫ σ in y..((t + y) / 2), qCLM q σ (g' (t + y - 2 * σ))) volume 0 x := by
  have ht : 0 ≤ t := hx.trans hxt
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ p.1 < p.2 ∧ p.2 < (t + p.1) / 2}
  have hD_meas : MeasurableSet D :=
    measurableSet_Ioo_region continuous_id ((continuous_const.add continuous_id).div_const 2)
  have hD_sub_Icc : D ⊆ Icc 0 t ×ˢ Icc 0 t := fun p hp ↦
    ⟨⟨hp.1.le, hp.2.1.le.trans hxt⟩,
      ⟨(hp.1.trans hp.2.2.1).le, by linarith [hp.2.1, hp.2.2.2, hxt]⟩⟩
  let F : ℝ × ℝ → Vec n := fun p ↦ qCLM q p.2 (g' (t + p.1 - 2 * p.2))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hF_int : IntegrableOn F D volume := integrableOn_opMat_apply_cont hD_meas
    ((integrableOn_qCLM_snd_Icc hq ht).mono_set hD_sub_Icc)
    (hg'_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t + p.1 - 2 * p.2) D)
      fun p hp ↦ ⟨by linarith [hp.2.2.2], by linarith [hp.1, hp.2.2.1]⟩)
    ⟨M, fun p hp ↦ hM _ ⟨by linarith [hp.2.2.2], by linarith [hp.1, hp.2.2.1]⟩⟩
  obtain ⟨hii_y, _, hfub⟩ := fubini_intervalIntegral_region hx (by linarith : 0 ≤ (t + x) / 2)
    (c := fun y ↦ y) (d := fun y ↦ (t + y) / 2)
    (e := fun σ ↦ max 0 (2 * σ - t)) (f := fun σ ↦ min x σ)
    (fun _ hy ↦ by linarith [hy.2])
    (fun _ hσ ↦ max_le (le_min hx hσ.1.le) (le_min (by linarith [hσ.2]) (by linarith [hσ.2])))
    hD_meas (fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1.trans hp.2.2.1, by linarith [hp.2.1, hp.2.2.2]⟩⟩)
    (fun _ hy _ ↦ ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hy.1, hy.2, h.1, h.2⟩⟩)
    (fun _ hσ _ ↦ by
      simp only [D, mem_Ioo, max_lt_iff, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h3, h4, by linarith⟩⟩) hF_int
  have h_inner : ∀ σ ∈ Icc 0 ((t + x) / 2),
      ∫ y in (max 0 (2 * σ - t))..(min x σ), F (y, σ) =
        qCLM q σ (g (t + min x σ - 2 * σ)) - qCLM q σ (g (t + max 0 (2 * σ - t) - 2 * σ)) := by
    intro σ hσ
    set a := max (0 : ℝ) (2 * σ - t)
    set b := min x σ
    have hab : a ≤ b := max_le (le_min hx hσ.1) (le_min (by linarith [hσ.2]) (by linarith [hσ.2]))
    have hc_g' : ContinuousOn (fun y ↦ g' (t + y - 2 * σ)) (Icc a b) :=
      hg'_cont.comp (by fun_prop : ContinuousOn (fun y : ℝ ↦ t + y - 2 * σ) (Icc a b))
        fun y hy ↦ ⟨by linarith [hy.1, le_max_right (0 : ℝ) (2 * σ - t)],
          by linarith [hy.2, min_le_right x σ, hσ.1]⟩
    have hi_g' : IntervalIntegrable (fun y ↦ g' (t + y - 2 * σ)) volume a b :=
      hc_g'.intervalIntegrable_of_Icc hab
    have hcomp := intervalIntegral.integral_comp_add_right g' (t - 2 * σ) (a := a) (b := b)
    have hcongr : ∫ y in a..b, g' (y + (t - 2 * σ)) = ∫ y in a..b, g' (t + y - 2 * σ) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [show y + (t - 2 * σ) = t + y - 2 * σ by ring]
    have hftc := hg_ftc (a + (t - 2 * σ)) (b + (t - 2 * σ)) (by linarith)
      (by linarith [min_le_right x σ, hσ.1])
    rw [ContinuousLinearMap.intervalIntegral_comp_comm (qCLM q σ) hi_g', ← hcongr, hcomp, ← hftc,
      map_sub]
    ring_nf
  have hc_min : ContinuousOn (fun σ ↦ g (t + min x σ - 2 * σ)) (Icc 0 ((t + x) / 2)) :=
    hg_cont.comp (by fun_prop : ContinuousOn (fun σ : ℝ ↦ t + min x σ - 2 * σ) _) fun σ hσ ↦ ⟨by
      rcases le_total x σ with h | h
      · rw [min_eq_left h]; linarith [hσ.2]
      · rw [min_eq_right h]; linarith [hσ.2, hxt],
      by linarith [min_le_right x σ, hσ.1]⟩
  have hc_max : ContinuousOn (fun σ ↦ g (t + max 0 (2 * σ - t) - 2 * σ)) (Icc 0 ((t + x) / 2)) :=
    hg_cont.comp (by fun_prop : ContinuousOn (fun σ : ℝ ↦ t + max 0 (2 * σ - t) - 2 * σ) _)
      fun σ hσ ↦ ⟨by linarith [le_max_right (0 : ℝ) (2 * σ - t)], by
        have hmax : max (0 : ℝ) (2 * σ - t) ≤ 2 * σ :=
          max_le (by linarith [hσ.1]) (by linarith [ht])
        linarith⟩
  have hi_min := intervalIntegrable_qCLM_apply_cont hq le_rfl (by linarith) hc_min
  have hi_max := intervalIntegrable_qCLM_apply_cont hq le_rfl (by linarith) hc_max
  have hfub_eval :
      ∫ σ in (0 : ℝ)..((t + x) / 2), ∫ y in (max 0 (2 * σ - t))..(min x σ), F (y, σ) =
        (∫ σ in (0 : ℝ)..((t + x) / 2), qCLM q σ (g (t + min x σ - 2 * σ))) -
          ∫ σ in (0 : ℝ)..((t + x) / 2), qCLM q σ (g (t + max 0 (2 * σ - t) - 2 * σ)) := by
    rw [← intervalIntegral.integral_sub hi_min hi_max]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hσ; exact h_inner σ hσ
  have hsp1 : ∫ σ in (0 : ℝ)..((t + x) / 2), qCLM q σ (g (t + min x σ - 2 * σ)) =
      (∫ σ in (0 : ℝ)..x, qCLM q σ (g (t - σ))) +
        ∫ σ in x..((t + x) / 2), qCLM q σ (g (t + x - 2 * σ)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mono_Icc 0 x hi_min (by linarith) hx (Icc_subset_Icc_right (by linarith)))
      (ii_mono_Icc x ((t + x) / 2) hi_min (by linarith) (by linarith) (Icc_subset_Icc_left hx))
    rw [← h1]
    congr 1
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hx] at hσ; rw [min_eq_right hσ.2, show t + σ - 2 * σ = t - σ by ring]
    · refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le (by linarith)] at hσ; rw [min_eq_left hσ.1]
  have hsp2 : ∫ σ in (0 : ℝ)..((t + x) / 2), qCLM q σ (g (t + max 0 (2 * σ - t) - 2 * σ)) =
      ∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mono_Icc 0 (t / 2) hi_max (by linarith) (by linarith)
        (Icc_subset_Icc_right (by linarith)))
      (ii_mono_Icc (t / 2) ((t + x) / 2) hi_max (by linarith) (by linarith)
        (Icc_subset_Icc_left (by linarith)))
    have htail :
        ∫ σ in (t / 2)..((t + x) / 2), qCLM q σ (g (t + max 0 (2 * σ - t) - 2 * σ)) = 0 := by
      rw [← intervalIntegral.integral_zero (E := Vec n) (a := t / 2) (b := (t + x) / 2)
        (μ := volume)]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le (by linarith)] at hσ
      rw [max_eq_right (by linarith [hσ.1]), show t + (2 * σ - t) - 2 * σ = 0 by ring, hg0,
        map_zero]
    rw [← h1, htail, add_zero]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hσ; rw [max_eq_left (by linarith [hσ.2]), add_zero]
  have hi_diag : IntervalIntegrable (fun y ↦ -qCLM q y (g (t - y))) volume 0 x :=
    (intervalIntegrable_qCLM_apply_cont hq le_rfl hx
      (continuousOn_comp_sub_left le_rfl hxt hg_cont)).neg
  refine ⟨?_, hii_y⟩
  dsimp only [F] at hii_y
  rw [intervalIntegral.integral_add hi_diag hii_y, intervalIntegral.integral_neg]
  have heq : ∫ y in (0 : ℝ)..x, ∫ σ in y..((t + y) / 2), F (y, σ) =
      (∫ σ in (0 : ℝ)..x, qCLM q σ (g (t - σ))) +
        (∫ σ in x..((t + x) / 2), qCLM q σ (g (t + x - 2 * σ))) -
        ∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ)) := by
    rw [hfub, hfub_eval, hsp1, hsp2]
  dsimp only [F] at heq
  rw [heq]; abel

private lemma spatial_deriv_two_phiB {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) {g g' : ℝ → Vec n}
    (hg0 : g 0 = 0) (hg_cont : ContinuousOn g (Icc 0 t)) (hg'_cont : ContinuousOn g' (Icc 0 t))
    (hg_ftc : ∀ a b : ℝ, a ≤ b → b ≤ t → g b - g a = ∫ r in a..b, g' r) :
    ((∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (g (t - x - 2 * σ))) -
        ∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ)) =
      ∫ y in (0 : ℝ)..x,
        -∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ))) ∧
    IntervalIntegrable
      (fun y ↦ ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ))) volume 0 x := by
  have ht : 0 ≤ t := hx.trans hxt
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < x ∧ 0 < p.2 ∧ p.2 < (t - p.1) / 2}
  have hD_meas : MeasurableSet D :=
    measurableSet_Ioo_region continuous_const ((continuous_const.sub continuous_id).div_const 2)
  have hD_sub_Icc : D ⊆ Icc 0 t ×ˢ Icc 0 t := fun p hp ↦
    ⟨⟨hp.1.le, hp.2.1.le.trans hxt⟩, ⟨hp.2.2.1.le, by linarith [hp.1, hp.2.2.2]⟩⟩
  let F : ℝ × ℝ → Vec n := fun p ↦ qCLM q p.2 (g' (t - p.1 - 2 * p.2))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hF_int : IntegrableOn F D volume := integrableOn_opMat_apply_cont hD_meas
    ((integrableOn_qCLM_snd_Icc hq ht).mono_set hD_sub_Icc)
    (hg'_cont.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ t - p.1 - 2 * p.2) D)
      fun p hp ↦ ⟨by linarith [hp.2.2.2], by linarith [hp.1, hp.2.2.1]⟩)
    ⟨M, fun p hp ↦ hM _ ⟨by linarith [hp.2.2.2], by linarith [hp.1, hp.2.2.1]⟩⟩
  obtain ⟨hii_y, _, hfub⟩ := fubini_intervalIntegral_region hx (by linarith : 0 ≤ t / 2)
    (c := fun _ ↦ 0) (d := fun y ↦ (t - y) / 2)
    (e := fun _ ↦ 0) (f := fun σ ↦ min x (t - 2 * σ))
    (fun _ hy ↦ by linarith [hy.2]) (fun _ hσ ↦ le_min hx (by linarith [hσ.2]))
    hD_meas (fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, by linarith [hp.1, hp.2.2.2]⟩⟩)
    (fun _ hy _ ↦ ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hy.1, hy.2, h.1, h.2⟩⟩)
    (fun _ hσ _ ↦ by
      simp only [D, mem_Ioo, lt_min_iff]
      exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hσ.1, by linarith⟩⟩) hF_int
  have h_inner : ∀ σ ∈ Icc 0 (t / 2),
      ∫ y in (0 : ℝ)..(min x (t - 2 * σ)), F (y, σ) =
        qCLM q σ (g (t - 2 * σ)) - qCLM q σ (g (t - 2 * σ - min x (t - 2 * σ))) := by
    intro σ hσ
    set b := min x (t - 2 * σ)
    have hb : 0 ≤ b := le_min hx (by linarith [hσ.2])
    have hc_g' : ContinuousOn (fun y ↦ g' ((t - 2 * σ) - y)) (Icc 0 b) :=
      hg'_cont.comp (by fun_prop : ContinuousOn (fun y : ℝ ↦ (t - 2 * σ) - y) (Icc 0 b))
        fun y hy ↦ ⟨by linarith [hy.2, min_le_right x (t - 2 * σ)], by linarith [hy.1, hσ.1]⟩
    have hi_g' : IntervalIntegrable (fun y ↦ g' ((t - 2 * σ) - y)) volume 0 b :=
      hc_g'.intervalIntegrable_of_Icc hb
    have hftc := integral_comp_sub_left_ftc (t := t - 2 * σ) le_rfl hb
      (by linarith [min_le_right x (t - 2 * σ), hσ.1])
      (fun u v huv _ ↦ hg_ftc u v huv (by linarith [hσ.1]))
    have hcongr :
        ∫ y in (0 : ℝ)..b, F (y, σ) = qCLM q σ (∫ y in (0 : ℝ)..b, g' ((t - 2 * σ) - y)) := by
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm (qCLM q σ) hi_g']
      exact intervalIntegral.integral_congr fun y _ ↦ by
        dsimp only [F]; rw [show t - y - 2 * σ = t - 2 * σ - y by ring]
    rw [hcongr, hftc, sub_zero, map_sub]
  have hc1 : ContinuousOn (fun σ ↦ g (t - 2 * σ)) (Icc 0 (t / 2)) :=
    hg_cont.comp (by fun_prop : ContinuousOn (fun σ : ℝ ↦ t - 2 * σ) _)
      fun σ hσ ↦ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hc2 : ContinuousOn (fun σ ↦ g (t - 2 * σ - min x (t - 2 * σ))) (Icc 0 (t / 2)) :=
    hg_cont.comp (by fun_prop : ContinuousOn (fun σ : ℝ ↦ t - 2 * σ - min x (t - 2 * σ)) _)
      fun σ hσ ↦ ⟨by linarith [min_le_right x (t - 2 * σ)],
        by linarith [le_min hx (by linarith [hσ.2] : 0 ≤ t - 2 * σ), hσ.1]⟩
  have hi1 := intervalIntegrable_qCLM_apply_cont hq le_rfl (by linarith) hc1
  have hi2 := intervalIntegrable_qCLM_apply_cont hq le_rfl (by linarith) hc2
  have hsp2 : ∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ - min x (t - 2 * σ))) =
      ∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (g (t - x - 2 * σ)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (ii_mono_Icc 0 ((t - x) / 2) hi2 (by linarith) (by linarith)
        (Icc_subset_Icc_right (by linarith)))
      (ii_mono_Icc ((t - x) / 2) (t / 2) hi2 (by linarith) (by linarith)
        (Icc_subset_Icc_left (by linarith)))
    have htail :
        ∫ σ in ((t - x) / 2)..(t / 2), qCLM q σ (g (t - 2 * σ - min x (t - 2 * σ))) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (t - x) / 2) (b := t / 2) (μ := volume)]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le (by linarith)] at hσ
      rw [min_eq_right (by linarith [hσ.1]), sub_self, hg0, map_zero]
    rw [← h1, htail, add_zero]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hσ
    rw [min_eq_left (by linarith [hσ.2]), show t - 2 * σ - x = t - x - 2 * σ by ring]
  have hfub_eval : ∫ σ in (0 : ℝ)..(t / 2), ∫ y in (0 : ℝ)..(min x (t - 2 * σ)), F (y, σ) =
      (∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ))) -
        ∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (g (t - x - 2 * σ)) := by
    rw [← hsp2, ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hσ; exact h_inner σ hσ
  refine ⟨?_, hii_y⟩
  rw [intervalIntegral.integral_neg,
    show (∫ y in (0 : ℝ)..x, ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ))) =
      ∫ y in (0 : ℝ)..x, ∫ σ in (0 : ℝ)..((t - y) / 2), F (y, σ) from rfl, hfub]
  dsimp only [F] at hfub_eval
  rw [hfub_eval]; abel

private lemma intervalIntegrable_uBetaXXOn_Icc {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun y ↦ uBetaXXOn T q fv y t) volume 0 t := by
  let g := zeroExtendHalfLine fv
  let g' := derivWithin g (Iic T)
  obtain ⟨hg_cont, hg'_cont, hg''_cont, _, _⟩ := smoothControlOn_deriv_cont_ftc hfv ht
  have hi1 := intervalIntegrable_comp_sub_left le_rfl ht.1 le_rfl hg''_cont
  have hi2 := intervalIntegrable_qCLM_apply_cont hq le_rfl ht.1
    (continuousOn_comp_sub_left le_rfl le_rfl hg_cont)
  have hi3 := (intervalIntegrable_q0_apply_sub hq ht.1 le_rfl hg'_cont).smul (1 / 2 : ℂ)
  have hsub_tri : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < t} ⊆ spacetimeTri t := fun p hp ↦
    ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  obtain ⟨hi4_raw, _, _⟩ := fubini_tri_lower ht.1
    ((integrableOn_shear_qCLM_apply hq ht.1 hg'_cont (-1 : ℂ)).mono_set hsub_tri)
  have hi4 : IntervalIntegrable (fun y ↦
      (1 / 4 : ℂ) • ∫ s in y..t, (qCLM q ((s + y) / 2) - qCLM q ((s - y) / 2)) (g' (t - s)))
      volume 0 t := by
    refine hi4_raw.congr fun y _ ↦ ?_
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [g, g']
      simp only [smul_apply, add_apply, neg_apply, neg_one_smul, sub_eq_add_neg]
  have hdiag_slice : ContinuousOn (fun y : ℝ ↦ (y, y)) (Icc 0 t) :=
    (continuous_id.prodMk continuous_id).continuousOn
  have hi5 : IntervalIntegrable (fun y ↦ wtX q y y (g (t - y))) volume 0 t :=
    (((continuousOn_wtX hq t).comp hdiag_slice fun _ hy ↦ ⟨hy.1, le_rfl, hy.2⟩).clm_apply
      (continuousOn_comp_sub_left le_rfl le_rfl hg_cont)).intervalIntegrable_of_Icc ht.1
  have hi6 := intervalIntegrable_wtXX_inner hq ht.1 le_rfl hg_cont
  refine (((((hi1.add hi2).sub hi3).sub hi4).sub hi5).add hi6).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [uIoc_of_le ht.1] at hy
  rw [uBetaXXOn_def, ite_eq_left hy.2]
  rfl

/-- Second spatial FTC identity
$(u^{f_{\mathrm{v}}}_{\beta})_x(x, t) - (u^{f_{\mathrm{v}}}_{\beta})_x(0, t) =
\int_0^x (u^{f_{\mathrm{v}}}_{\beta})_{xx}(y, t)\,dy$ for $0 \le x \le t \le T$. -/
theorem uBetaXOn_sub_zero_left_eq_integral_uBetaXXOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ x ∈ Icc 0 t,
      uBetaXOn T q fv x t - uBetaXOn T q fv 0 t = ∫ y in (0 : ℝ)..x, uBetaXXOn T q fv y t := by
  let g := zeroExtendHalfLine fv
  let g' := derivWithin g (Iic T)
  let g'' := derivWithin g' (Iic T)
  have hg0 : g 0 = 0 := by
    rw [show g 0 = fv 0 from zeroExtendHalfLine_of_nonneg fv le_rfl]; exact hfv.zero_at_zero
  obtain ⟨hg_cont, hg'_cont, hg''_cont, hg_ftc, hg'_ftc⟩ := smoothControlOn_deriv_cont_ftc hfv ht
  intro x hx
  have h1 : (-g' (t - x)) - (-g' (t - 0)) = ∫ y in (0 : ℝ)..x, g'' (t - y) := by
    rw [integral_comp_sub_left_ftc le_rfl hx.1 hx.2 hg'_ftc]; abel
  have h2 := spatial_deriv_two_q_diag hq hx.1 hx.2 hg_cont hg'_cont hg_ftc
  obtain ⟨h3, hii_A⟩ := spatial_deriv_two_phiA hq hx.1 hx.2 hg0 hg_cont hg'_cont hg_ftc
  obtain ⟨h4, hii_B⟩ := spatial_deriv_two_phiB hq hx.1 hx.2 hg0 hg_cont hg'_cont hg_ftc
  have h5 := spatial_deriv_two_wtX hq hx.1 hx.2 hg_cont
  have h3_smul :
      -(1 / 2 : ℂ) • (∫ σ in x..((t + x) / 2), qCLM q σ (g (t + x - 2 * σ))) -
        -(1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ))) =
      ∫ y in (0 : ℝ)..x,
        ((1 / 2 : ℂ) • qCLM q y (g (t - y)) -
          (1 / 2 : ℂ) • ∫ σ in y..((t + y) / 2), qCLM q σ (g' (t + y - 2 * σ))) := by
    rw [← smul_sub, h3, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [g, g']; rw [smul_add, neg_smul, neg_smul, smul_neg, neg_neg, sub_eq_add_neg]; rfl
  have h4_smul :
      -(1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..((t - x) / 2), qCLM q σ (g (t - x - 2 * σ))) -
        -(1 / 2 : ℂ) • (∫ σ in (0 : ℝ)..(t / 2), qCLM q σ (g (t - 2 * σ))) =
      ∫ y in (0 : ℝ)..x,
        (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ)) := by
    rw [← smul_sub, h4, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp only [g, g']; rw [neg_smul, smul_neg, neg_neg]
  let f1 : ℝ → Vec n := fun y ↦ g'' (t - y)
  let f2 : ℝ → Vec n := fun y ↦ (1 / 2 : ℂ) • qCLM q y (g (t - y)) -
    (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..y, qCLM q τ) (g' (t - y))
  let f3 : ℝ → Vec n := fun y ↦ (1 / 2 : ℂ) • qCLM q y (g (t - y)) -
    (1 / 2 : ℂ) • ∫ σ in y..((t + y) / 2), qCLM q σ (g' (t + y - 2 * σ))
  let f4 : ℝ → Vec n := fun y ↦
    (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ))
  let f5 : ℝ → Vec n := fun y ↦
    -wtX q y y (g (t - y)) + ∫ s in y..t, wtXX q y s (g (t - s))
  have hi1 : IntervalIntegrable f1 volume 0 x :=
    intervalIntegrable_comp_sub_left le_rfl hx.1 hx.2 hg''_cont
  have hi2 : IntervalIntegrable f2 volume 0 x :=
    ((intervalIntegrable_qCLM_apply_cont hq le_rfl hx.1
      (continuousOn_comp_sub_left le_rfl hx.2 hg_cont)).smul (1 / 2 : ℂ)).sub
      ((intervalIntegrable_q0_apply_sub hq hx.1 hx.2 hg'_cont).smul (1 / 2 : ℂ))
  have hi3 : IntervalIntegrable f3 volume 0 x :=
    ((intervalIntegrable_qCLM_apply_cont hq le_rfl hx.1
      (continuousOn_comp_sub_left le_rfl hx.2 hg_cont)).smul (1 / 2 : ℂ)).sub
      (hii_A.smul (1 / 2 : ℂ))
  have hi4 : IntervalIntegrable f4 volume 0 x := hii_B.smul (1 / 2 : ℂ)
  have hi5 : IntervalIntegrable f5 volume 0 x := by
    have hdiag_slice : ContinuousOn (fun y : ℝ ↦ (y, y)) (Icc 0 t) :=
      (continuous_id.prodMk continuous_id).continuousOn
    have h_d : IntervalIntegrable (fun y ↦ wtX q y y (g (t - y))) volume 0 x :=
      ((((continuousOn_wtX hq t).comp hdiag_slice fun _ hy ↦ ⟨hy.1, le_rfl, hy.2⟩
        ).clm_apply (continuousOn_comp_sub_left le_rfl le_rfl hg_cont)).mono
        (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    exact h_d.neg.add (intervalIntegrable_wtXX_inner hq hx.1 hx.2 hg_cont)
  have hi12 : IntervalIntegrable (fun y ↦ f1 y + f2 y) volume 0 x := hi1.add hi2
  have hi123 : IntervalIntegrable (fun y ↦ f1 y + f2 y + f3 y) volume 0 x := hi12.add hi3
  have hi1234 : IntervalIntegrable (fun y ↦ f1 y + f2 y + f3 y + f4 y) volume 0 x := hi123.add hi4
  have hcombine : uBetaXOn T q fv x t - uBetaXOn T q fv 0 t =
      ∫ y in (0 : ℝ)..x, (f1 y + f2 y + f3 y + f4 y + f5 y) :=
    calc uBetaXOn T q fv x t - uBetaXOn T q fv 0 t
        = (∫ y in (0 : ℝ)..x, f1 y) + (∫ y in (0 : ℝ)..x, f2 y) +
            (∫ y in (0 : ℝ)..x, f3 y) + (∫ y in (0 : ℝ)..x, f4 y) +
            ∫ y in (0 : ℝ)..x, f5 y := by
          dsimp only [f1, f2, f3, f4, f5]
          dsimp only [g, g', g''] at h1 h3_smul h4_smul ⊢
          rw [← h1, ← h2, ← h3_smul, ← h4_smul, ← h5,
            uBetaXOn_def, ite_eq_left hx.2, uBetaXOn_def, ite_eq_left ht.1]
          simp only [sub_zero, add_zero, intervalIntegral.integral_same, zero_apply, smul_zero,
            neg_smul]
          abel
      _ = ∫ y in (0 : ℝ)..x, (f1 y + f2 y + f3 y + f4 y + f5 y) := by
          rw [intervalIntegral.integral_add hi1234 hi5, intervalIntegral.integral_add hi123 hi4,
            intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2]
  rw [hcombine]
  dsimp only [f1, f2, f3, f4, f5]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.1] at hy
  have hsp := integral_qCLM_apply_shear_split hq ⟨hy.1, hy.2.trans hx.2⟩ hg'_cont (-1 : ℂ)
  rw [uBetaXXOn_def, ite_eq_left (hy.2.trans hx.2)]
  have hq_sum : (1 / 2 : ℂ) • qCLM q y (g (t - y)) + (1 / 2 : ℂ) • qCLM q y (g (t - y)) =
      qCLM q y (g (t - y)) := by rw [← add_smul]; norm_num
  have h_eq_shear :
      (1 / 2 : ℂ) • (∫ σ in y..((t + y) / 2), qCLM q σ (g' (t + y - 2 * σ))) -
        (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ)) =
      (1 / 4 : ℂ) • ∫ s in y..t,
        (qCLM q ((s + y) / 2) - qCLM q ((s - y) / 2)) (g' (t - s)) := by
    have hcongr : ∫ s in y..t, (qCLM q ((s + y) / 2) - qCLM q ((s - y) / 2)) (g' (t - s)) =
        ∫ s in y..t, (qCLM q ((s + y) / 2) + (-1 : ℂ) • qCLM q ((s - y) / 2)) (g' (t - s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [sub_eq_add_neg, neg_one_smul]
    dsimp only [g, g'] at hcongr ⊢
    rw [hcongr, hsp, sub_eq_add_neg, neg_one_smul]
  calc _ = g'' (t - y) + ((1 / 2 : ℂ) • qCLM q y (g (t - y)) +
          (1 / 2 : ℂ) • qCLM q y (g (t - y))) -
        (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..y, qCLM q τ) (g' (t - y)) -
        ((1 / 2 : ℂ) • (∫ σ in y..((t + y) / 2), qCLM q σ (g' (t + y - 2 * σ))) -
          (1 / 2 : ℂ) • ∫ σ in (0 : ℝ)..((t - y) / 2), qCLM q σ (g' (t - y - 2 * σ))) -
        wtX q y y (g (t - y)) + ∫ s in y..t, wtXX q y s (g (t - s)) := by abel
    _ = _ := by rw [hq_sum, h_eq_shear]

theorem uBeta_hasClassicalW21DerivsOn_on {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasClassicalW21DerivsOn 0 t (fun x ↦ uBeta q fv x t)
      (fun x ↦ uBetaXOn T q fv x t) (fun x ↦ uBetaXXOn T q fv x t) := by
  have hi_tot := intervalIntegrable_uBetaXXOn_Icc hq hfv ht
  have hftc1 := uBeta_sub_zero_left_eq_integral_uBetaXOn hq hfv ht
  have hftc2 := uBetaXOn_sub_zero_left_eq_integral_uBetaXXOn hq hfv ht
  have hc_u : ContinuousOn (fun x ↦ uBeta q fv x t) (Icc 0 t) :=
    (hfv.continuousOn_uBeta hq).comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx.1, ht.2⟩
  have hc_u' : ContinuousOn (fun x ↦ uBetaXOn T q fv x t) (Icc 0 t) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hi_tot left_mem_uIcc
    rw [uIcc_of_le ht.1] at hp
    exact ((continuousOn_const (c := uBetaXOn T q fv 0 t)).add hp).congr fun x hx ↦ by
      rw [Pi.add_apply]; exact eq_add_of_sub_eq' (hftc2 x hx)
  have hi_oo : IntegrableOn (fun x ↦ uBetaXXOn T q fv x t) (Ioo 0 t) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hi_tot).mono_set Ioo_subset_Icc_self
  exact ⟨ht.1, hc_u, hc_u', hi_oo, hftc1, hftc2⟩

theorem uBeta_hasClassicalW21DerivsOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv)
    {t : ℝ} (ht : 0 ≤ t) :
    HasClassicalW21DerivsOn 0 t (fun x ↦ uBeta q fv x t)
      (fun x ↦ uBetaX q fv x t) (fun x ↦ uBetaXX q fv x t) := by
  have h := uBeta_hasClassicalW21DerivsOn_on hq (hfv.isSmoothControlOn t) ⟨ht, le_rfl⟩
  rcases h with ⟨ht0, hcu, hcu', hiu'', hftc1, hftc2⟩
  have heq1 : ∀ x ∈ Icc 0 t, uBetaXOn t q fv x t = uBetaX q fv x t := fun x hx ↦
    uBetaXOn_eq_uBetaX_of_isSmoothControl t q hfv hx.1 le_rfl
  have heq2 : ∀ x ∈ Icc 0 t, uBetaXXOn t q fv x t = uBetaXX q fv x t := fun x hx ↦
    uBetaXXOn_eq_uBetaXX_of_isSmoothControl t q hfv hx.1 le_rfl
  refine ⟨ht0, hcu, hcu'.congr fun x hx ↦ (heq1 x hx).symm,
    hiu''.congr_fun (fun x hx ↦ heq2 x (Ioo_subset_Icc_self hx)) measurableSet_Ioo,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hftc1 x hx]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    exact heq1 y ⟨hy.1, hy.2.trans hx.2⟩
  · dsimp only
    rw [← heq1 x hx, ← heq1 0 ⟨le_rfl, ht⟩, hftc2 x hx]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    exact heq2 y ⟨hy.1, hy.2.trans hx.2⟩

theorem isInW21On_uBeta_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsInW21On 0 t (fun x ↦ uBeta q fv x t) :=
  (uBeta_hasClassicalW21DerivsOn_on hq hfv ht).isInW21On

theorem isInW21On_uBeta {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) {t : ℝ} (ht : 0 ≤ t) :
    IsInW21On 0 t (fun x ↦ uBeta q fv x t) :=
  (uBeta_hasClassicalW21DerivsOn hq hfv ht).isInW21On

/-! ### 2. Time Derivatives `uBetaTOn`, `uBetaT`, `uBetaTTOn`, `uBetaTT` -/

/-- First time derivative $(u^{f_{\mathrm{v}}}_{\beta})_t(x, t)$ for controls on $[0, T]$. -/
@[expose] def uBetaTOn {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  uBeta q (derivWithin (zeroExtendHalfLine fv) (Iic T)) x t

theorem uBetaTOn_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaTOn T q fv x t = uBeta q (derivWithin (zeroExtendHalfLine fv) (Iic T)) x t := rfl

@[simp, grind =]
theorem uBetaTOn_of_le {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (hxt : x ≤ t) :
    uBetaTOn T q fv x t =
      derivWithin (zeroExtendHalfLine fv) (Iic T) (t - x) +
        ∫ s in x..t, wOp q x s (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - s)) := by
  simp [uBetaTOn, uBeta_of_le q _ hxt]

@[simp, grind =]
theorem uBetaTOn_of_gt {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBetaTOn T q fv x t = 0 := by simp [uBetaTOn, htx]

@[simp, grind =]
theorem uBetaTOn_of_ge {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hf0 : derivWithin (zeroExtendHalfLine fv) (Iic T) 0 = 0) {x t : ℝ} (htx : t ≤ x) :
    uBetaTOn T q fv x t = 0 := uBeta_of_ge q hf0 htx

theorem IsSmoothControlOn.uBetaTOn_of_ge {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (htx : t ≤ x) : uBetaTOn T q fv x t = 0 :=
  Papers.arxiv_2503_09397.uBetaTOn_of_ge T q hfv.derivWithin_Iic.zero_at_zero htx

@[grind =]
theorem uBetaTOn_zero_left {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) {t : ℝ}
    (ht : 0 ≤ t) : uBetaTOn T q fv 0 t = derivWithin (zeroExtendHalfLine fv) (Iic T) t :=
  uBeta_zero_left q _ ht

/-- First time derivative $(u^{f_{\mathrm{v}}}_{\beta})_t(x, t)$. -/
@[expose] def uBetaT {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  uBeta q (deriv (zeroExtendHalfLine fv)) x t

theorem uBetaT_def {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaT q fv x t = uBeta q (deriv (zeroExtendHalfLine fv)) x t := rfl

@[simp, grind =]
theorem uBetaT_of_le {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (hxt : x ≤ t) :
    uBetaT q fv x t =
      deriv (zeroExtendHalfLine fv) (t - x) +
        ∫ s in x..t, wOp q x s (deriv (zeroExtendHalfLine fv) (t - s)) := by
  simp [uBetaT, uBeta_of_le q _ hxt]

@[simp, grind =]
theorem uBetaT_of_gt {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBetaT q fv x t = 0 := by simp [uBetaT, htx]

@[simp, grind =]
theorem uBetaT_of_ge {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hf0 : deriv (zeroExtendHalfLine fv) 0 = 0) {x t : ℝ} (htx : t ≤ x) :
    uBetaT q fv x t = 0 := uBeta_of_ge q hf0 htx

theorem IsSmoothControl.uBetaT_of_ge {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (htx : t ≤ x) : uBetaT q fv x t = 0 :=
  Papers.arxiv_2503_09397.uBetaT_of_ge q (contDiff_deriv_zeroExtendHalfLine hfv).zero_at_zero htx

@[grind =]
theorem uBetaT_zero_left {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {t : ℝ} (ht : 0 ≤ t) :
    uBetaT q fv 0 t = deriv (zeroExtendHalfLine fv) t := uBeta_zero_left q _ ht

/-- Second time derivative $(u^{f_{\mathrm{v}}}_{\beta})_{tt}(x, t)$ for controls on $[0, T]$. -/
@[expose] def uBetaTTOn {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  uBeta q (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) x t

theorem uBetaTTOn_def {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaTTOn T q fv x t =
      uBeta q (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T)) x t := rfl

@[simp, grind =]
theorem uBetaTTOn_of_le {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (hxt : x ≤ t) :
    uBetaTTOn T q fv x t =
      derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) (t - x) +
        ∫ s in x..t, wOp q x s
          (derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) (t - s)) := by
  simp [uBetaTTOn, uBeta_of_le q _ hxt]

@[simp, grind =]
theorem uBetaTTOn_of_gt {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBetaTTOn T q fv x t = 0 := by simp [uBetaTTOn, htx]

@[simp, grind =]
theorem uBetaTTOn_of_ge {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hf0 : derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) 0 = 0)
    {x t : ℝ} (htx : t ≤ x) : uBetaTTOn T q fv x t = 0 := uBeta_of_ge q hf0 htx

theorem IsSmoothControlOn.uBetaTTOn_of_ge {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (htx : t ≤ x) : uBetaTTOn T q fv x t = 0 :=
  Papers.arxiv_2503_09397.uBetaTTOn_of_ge T q hfv.derivWithin_derivWithin_Iic.zero_at_zero htx

@[grind =]
theorem uBetaTTOn_zero_left {n : ℕ} (T : ℝ) (q : ℝ → Mat n) (fv : ℝ → Vec n) {t : ℝ}
    (ht : 0 ≤ t) :
    uBetaTTOn T q fv 0 t = derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) t :=
  uBeta_zero_left q _ ht

/-- Second time derivative $(u^{f_{\mathrm{v}}}_{\beta})_{tt}(x, t)$. -/
@[expose] def uBetaTT {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) : Vec n :=
  uBeta q (deriv (deriv (zeroExtendHalfLine fv))) x t

theorem uBetaTT_def {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) (x t : ℝ) :
    uBetaTT q fv x t = uBeta q (deriv (deriv (zeroExtendHalfLine fv))) x t := rfl

@[simp, grind =]
theorem uBetaTT_of_le {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (hxt : x ≤ t) :
    uBetaTT q fv x t =
      deriv (deriv (zeroExtendHalfLine fv)) (t - x) +
        ∫ s in x..t, wOp q x s (deriv (deriv (zeroExtendHalfLine fv)) (t - s)) := by
  simp [uBetaTT, uBeta_of_le q _ hxt]

@[simp, grind =]
theorem uBetaTT_of_gt {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {x t : ℝ} (htx : t < x) :
    uBetaTT q fv x t = 0 := by simp [uBetaTT, htx]

@[simp, grind =]
theorem uBetaTT_of_ge {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hf0 : deriv (deriv (zeroExtendHalfLine fv)) 0 = 0) {x t : ℝ} (htx : t ≤ x) :
    uBetaTT q fv x t = 0 := uBeta_of_ge q hf0 htx

theorem IsSmoothControl.uBetaTT_of_ge {n : ℕ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (htx : t ≤ x) : uBetaTT q fv x t = 0 := by
  have h := (contDiff_deriv_zeroExtendHalfLine (contDiff_deriv_zeroExtendHalfLine hfv)).zero_at_zero
  rw [zeroExtendHalfLine_deriv_eq] at h
  exact Papers.arxiv_2503_09397.uBetaTT_of_ge q h htx

@[grind =]
theorem uBetaTT_zero_left {n : ℕ} (q : ℝ → Mat n) (fv : ℝ → Vec n) {t : ℝ} (ht : 0 ≤ t) :
    uBetaTT q fv 0 t = deriv (deriv (zeroExtendHalfLine fv)) t := uBeta_zero_left q _ ht

theorem IsSmoothControlOn.continuousOn_uBetaTOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    ContinuousOn (Function.uncurry (uBetaTOn T q fv)) (Ici 0 ×ˢ Iic T) :=
  hfv.derivWithin_Iic.continuousOn_uBeta hq

theorem IsSmoothControlOn.continuousOn_uBetaTTOn {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    ContinuousOn (Function.uncurry (uBetaTTOn T q fv)) (Ici 0 ×ˢ Iic T) :=
  hfv.derivWithin_derivWithin_Iic.continuousOn_uBeta hq

theorem IsSmoothControl.continuousOn_uBetaT {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) :
    ContinuousOn (Function.uncurry (uBetaT q fv)) (Ici 0 ×ˢ univ) :=
  (contDiff_deriv_zeroExtendHalfLine hfv).continuousOn_uBeta hq

theorem IsSmoothControl.continuousOn_uBetaTT {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) :
    ContinuousOn (Function.uncurry (uBetaTT q fv)) (Ici 0 ×ˢ univ) := by
  have h : IsSmoothControl (deriv (deriv (zeroExtendHalfLine fv))) := by
    have h1 := contDiff_deriv_zeroExtendHalfLine (contDiff_deriv_zeroExtendHalfLine hfv)
    rwa [zeroExtendHalfLine_deriv_eq] at h1
  exact h.continuousOn_uBeta hq

private lemma uBeta_eq_of_eqOn {n : ℕ} (q : ℝ → Mat n) {g₁ g₂ : ℝ → Vec n} {x t : ℝ}
    (hgt : t < x → uBeta q g₁ x t = 0 ∧ uBeta q g₂ x t = 0)
    (hle : x ≤ t → ∀ r ∈ Icc x t, zeroExtendHalfLine g₁ (t - r) = zeroExtendHalfLine g₂ (t - r)) :
    uBeta q g₁ x t = uBeta q g₂ x t := by
  by_cases h : x ≤ t
  · rw [uBeta_of_le q g₁ h, uBeta_of_le q g₂ h, hle h x ⟨le_rfl, h⟩]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h] at hs; rw [hle h s hs]
  · obtain ⟨h1, h2⟩ := hgt (not_le.mp h); rw [h1, h2]

theorem uBetaTOn_eq_uBetaT_of_lt {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (_hx : 0 ≤ x) (htx : t - x < T) :
    uBetaTOn T q fv x t = uBetaT q fv x t :=
  uBeta_eq_of_eqOn q (fun h ↦ ⟨uBetaTOn_of_gt T q fv h, uBetaT_of_gt q fv h⟩) fun _ r hr ↦ by
    rw [zeroExtendHalfLine_derivWithin_Iic_eq, zeroExtendHalfLine_deriv_eq]
    exact hfv.derivWithin_Iic_eq_deriv_of_lt (by linarith [hr.1])

theorem uBetaTTOn_eq_uBetaTT_of_lt {n : ℕ} {T : ℝ} (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (_hx : 0 ≤ x) (htx : t - x < T) :
    uBetaTTOn T q fv x t = uBetaTT q fv x t :=
  uBeta_eq_of_eqOn q (fun h ↦ ⟨uBetaTTOn_of_gt T q fv h, uBetaTT_of_gt q fv h⟩) fun _ r hr ↦ by
    rw [zeroExtendHalfLine_derivWithin_derivWithin_Iic_eq, zeroExtendHalfLine_deriv_deriv_eq]
    exact hfv.derivWithin_derivWithin_Iic_eq_of_lt (by linarith [hr.1])

theorem uBetaTOn_eq_uBetaT_of_isSmoothControl {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (_hx : 0 ≤ x) (ht : t ≤ T) :
    uBetaTOn T q fv x t = uBetaT q fv x t :=
  uBeta_eq_of_eqOn q (fun h ↦ ⟨uBetaTOn_of_gt T q fv h, uBetaT_of_gt q fv h⟩) fun _ r hr ↦ by
    rw [zeroExtendHalfLine_derivWithin_Iic_eq, zeroExtendHalfLine_deriv_eq]
    exact hfv.derivWithin_Iic_eq_deriv (by linarith [hr.1])

theorem uBetaTTOn_eq_uBetaTT_of_isSmoothControl {n : ℕ} (T : ℝ) (q : ℝ → Mat n) {fv : ℝ → Vec n}
    (hfv : IsSmoothControl fv) {x t : ℝ} (_hx : 0 ≤ x) (ht : t ≤ T) :
    uBetaTTOn T q fv x t = uBetaTT q fv x t :=
  uBeta_eq_of_eqOn q (fun h ↦ ⟨uBetaTTOn_of_gt T q fv h, uBetaTT_of_gt q fv h⟩) fun _ r hr ↦ by
    rw [zeroExtendHalfLine_derivWithin_derivWithin_Iic_eq, zeroExtendHalfLine_deriv_deriv_eq]
    exact hfv.derivWithin_derivWithin_Iic_eq (by linarith [hr.1])

/-! ### 3. Time Differentiation via Dominated Parametric Integration -/

private lemma uBeta_eq_uBeta_of_eqOn_Icc {n : ℕ} (q : ℝ → Mat n) {g₁ g₂ : ℝ → Vec n}
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0) {x τ : ℝ}
    (heq : ∀ r ∈ Icc 0 (τ - x), zeroExtendHalfLine g₁ r = zeroExtendHalfLine g₂ r) :
    uBeta q g₁ x τ = uBeta q g₂ x τ := by
  rcases lt_or_ge τ x with hlt | hle
  · rw [Papers.arxiv_2503_09397.uBeta_of_ge q hg₁0 hlt.le,
      Papers.arxiv_2503_09397.uBeta_of_ge q hg₂0 hlt.le]
  · rw [uBeta_of_le q g₁ hle, uBeta_of_le q g₂ hle, heq (τ - x) ⟨sub_nonneg.mpr hle, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hle] at hs
    rw [heq (τ - s) ⟨sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 τ⟩]

private lemma hasDerivAt_uBeta_t_of_global {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {g₀ g₁ : ℝ → Vec n}
    (hg : ∀ r : ℝ, HasDerivAt g₀ (g₁ r) r) (hg₁_cont : Continuous g₁)
    (hz₀ : ∀ r ≤ 0, g₀ r = 0) (hz₁ : ∀ r ≤ 0, g₁ r = 0)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    HasDerivAt (fun τ ↦ uBeta q g₀ x τ) (uBeta q g₁ x t) t := by
  have hg₀_cont : Continuous g₀ := continuous_iff_continuousAt.mpr fun r ↦ (hg r).continuousAt
  let B : ℝ := max x t + 1
  have hxB : x ≤ B := le_trans (le_max_left x t) (le_add_of_nonneg_right zero_le_one)
  have htB : t < B := lt_of_le_of_lt (le_max_right x t) (lt_add_one _)
  have hmaps : MapsTo (fun s : ℝ ↦ (x, s)) (Icc x B) (spacetimeTri B) :=
    fun _ hs ↦ ⟨hx, hs.1, hs.2⟩
  have hw_cont : ContinuousOn (fun s ↦ wOp q x s) (Icc x B) :=
    (continuousOn_wOp hq B).comp (continuousOn_const.prodMk continuousOn_id) hmaps
  have hu_eq : ∀ {g : ℝ → Vec n}, Continuous g → (∀ r ≤ 0, g r = 0) → ∀ τ < B,
      uBeta q g x τ = g (τ - x) + ∫ s in x..B, wOp q x s (g (τ - s)) := by
    intro g hg_c hz τ hτB
    rcases le_or_gt τ x with hle | hlt
    · have h0 : g (τ - x) = 0 := hz (τ - x) (by linarith)
      have hint0 : ∫ s in x..B, wOp q x s (g (τ - s)) = ∫ _ in x..B, (0 : Vec n) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hxB] at hs
          rw [hz (τ - s) (by linarith [hs.1]), map_zero]
      rw [Papers.arxiv_2503_09397.uBeta_of_ge q (hz 0 le_rfl) hle, h0, hint0,
        intervalIntegral.integral_zero, add_zero]
    · have hc_g : ContinuousOn (fun s ↦ wOp q x s (g (τ - s))) (Icc x B) :=
        hw_cont.clm_apply (hg_c.comp (continuous_const.sub continuous_id)).continuousOn
      have hii_g : IntervalIntegrable (fun s ↦ wOp q x s (g (τ - s))) volume x B :=
        hc_g.intervalIntegrable_of_Icc hxB
      have hi1 := ii_mono_Icc x τ hii_g hxB hlt.le (Icc_subset_Icc_right hτB.le)
      have hi2 := ii_mono_Icc τ B hii_g hxB hτB.le (Icc_subset_Icc_left hlt.le)
      have htail : ∫ s in τ..B, wOp q x s (g (τ - s)) = 0 := by
        rw [← intervalIntegral.integral_zero (a := τ) (b := B) (μ := volume)]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hτB.le] at hs
        rw [hz (τ - s) (by linarith [hs.1]), map_zero]
      have hsub : ∫ s in x..τ, wOp q x s (zeroExtendHalfLine g (τ - s)) =
          ∫ s in x..τ, wOp q x s (g (τ - s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hlt.le] at hs
          rw [zeroExtendHalfLine_of_nonneg g (by linarith [hs.2])]
      rw [uBeta_of_le q g hlt.le, zeroExtendHalfLine_of_nonneg g (by linarith), hsub,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, htail, add_zero]
  let F : ℝ → ℝ → Vec n := fun τ s ↦ wOp q x s (g₀ (τ - s))
  let F' : ℝ → ℝ → Vec n := fun τ s ↦ wOp q x s (g₁ (τ - s))
  let s₀ : Set ℝ := Ioo (t - 1) B
  have hs₀ : s₀ ∈ 𝓝 t := Ioo_mem_nhds (by linarith) htB
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  obtain ⟨Mg₁, hMg₁⟩ := (isCompact_Icc (a := t - 1 - B) (b := B - x)).exists_bound_of_continuousOn
    hg₁_cont.continuousOn
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (volume.restrict (Ι x B)) := by
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    have hc : ContinuousOn (F τ) (Icc x B) :=
      hw_cont.clm_apply (hg₀_cont.comp (continuous_const.sub continuous_id)).continuousOn
    rw [uIoc_of_le hxB]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t) volume x B :=
    (hw_cont.clm_apply
      (hg₀_cont.comp (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable_of_Icc
      hxB
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Ι x B)) := by
    have hc : ContinuousOn (F' t) (Icc x B) :=
      hw_cont.clm_apply (hg₁_cont.comp (continuous_const.sub continuous_id)).continuousOn
    rw [uIoc_of_le hxB]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ s ∂volume, s ∈ Ι x B → ∀ τ ∈ s₀, ‖F' τ s‖ ≤ max Mw 0 * max Mg₁ 0 := by
    refine Filter.Eventually.of_forall fun s hs τ hτ ↦ ?_
    rw [uIoc_of_le hxB] at hs
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul ((hMw s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _))
      ((hMg₁ (τ - s) ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩).trans
        (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have h_diff : ∀ᵐ s ∂volume, s ∈ Ι x B → ∀ τ ∈ s₀,
      HasDerivAt (fun τ ↦ F τ s) (F' τ s) τ := by
    refine Filter.Eventually.of_forall fun s _ τ _ ↦ ?_
    have hg_τ : HasDerivAt (fun r ↦ g₀ (r - s)) (g₁ (τ - s)) τ := by
      simpa only [Function.comp_def, one_smul] using
        (hg (τ - s)).scomp τ ((hasDerivAt_id' τ).sub_const s)
    exact ((wOp q x s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hg_τ
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hderiv_lead : HasDerivAt (fun τ ↦ g₀ (τ - x)) (g₁ (t - x)) t := by
    simpa only [Function.comp_def, one_smul] using
      (hg (t - x)).scomp t ((hasDerivAt_id' t).sub_const x)
  have hderiv_sum := hderiv_lead.add hderiv_int
  rw [← hu_eq hg₁_cont hz₁ t htB] at hderiv_sum
  refine hderiv_sum.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds htB] with τ hτB
  exact hu_eq hg₀_cont hz₀ τ hτB

private lemma IsSmoothControlOn.exists_c1_ext {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) :
    ∃ gExt gExt' : ℝ → Vec n,
      (∀ r ≤ T, gExt r = zeroExtendHalfLine fv r ∧
        gExt' r = derivWithin (zeroExtendHalfLine fv) (Iic T) r) ∧
      (∀ r : ℝ, HasDerivAt gExt (gExt' r) r) ∧
      Continuous gExt' ∧
      (∀ r ≤ 0, gExt r = 0) ∧
      (∀ r ≤ 0, gExt' r = 0) := by
  let g₀ := zeroExtendHalfLine fv
  let g' := derivWithin g₀ (Iic T)
  let a := g₀ T
  let b := g' T
  let gExt : ℝ → Vec n := fun r ↦ if r ≤ T then g₀ r else a + (r - T) • b
  let gExt' : ℝ → Vec n := fun r ↦ if r ≤ T then g' r else b
  have hag : ∀ r ≤ T, gExt r = g₀ r ∧ gExt' r = g' r := fun r hr ↦
    ⟨ite_eq_left hr, ite_eq_left hr⟩
  have hderiv : ∀ r : ℝ, HasDerivAt gExt (gExt' r) r := by
    intro r
    rcases lt_trichotomy r T with hlt | rfl | hgt
    · rw [(hag r hlt.le).2]
      dsimp only [g']
      rw [hfv.derivWithin_Iic_eq_deriv_of_lt hlt]
      refine (hfv.hasDerivAt_zeroExtendHalfLine_of_lt hlt).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact (hag s (le_of_lt hs)).1
    · rw [(hag r le_rfl).2]
      have hleft : HasDerivWithinAt gExt b (Iic r) r :=
        (hfv.hasDerivWithinAt_zeroExtendHalfLine_Iic le_rfl).congr
          (fun s hs ↦ (hag s hs).1) (hag r le_rfl).1
      have hright : HasDerivWithinAt gExt b (Ici r) r := by
        have hlin : HasDerivAt (fun s : ℝ ↦ a + (s - r) • b) b r := by
          simpa only [one_smul] using (((hasDerivAt_id' r).sub_const r).smul_const b).const_add a
        refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_)
          (by rw [(hag r le_rfl).1, sub_self, zero_smul, add_zero])
        rcases eq_or_lt_of_le (show r ≤ s from hs) with hrs | hlt
        · rw [← hrs, (hag r le_rfl).1, sub_self, zero_smul, add_zero]
        · exact ite_eq_right (not_le.mpr hlt)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [show gExt' r = b from ite_eq_right (not_le.mpr hgt)]
      have hlin : HasDerivAt (fun s : ℝ ↦ a + (s - T) • b) b r := by
        simpa only [one_smul] using (((hasDerivAt_id' r).sub_const T).smul_const b).const_add a
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact ite_eq_right (not_le.mpr hs)
  have hcont : Continuous gExt' := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := T)]
    have hc_left : ContinuousOn gExt' (Iic T) := by
      have hc := hfv.derivWithin_Iic.contDiffOn_zeroExtendHalfLine_Iic.continuousOn
      rw [zeroExtendHalfLine_derivWithin_Iic_eq] at hc
      exact hc.congr fun s hs ↦ (hag s hs).2
    have hc_right : ContinuousOn gExt' (Ici T) := by
      refine (continuousOn_const (c := b)).congr fun s hs ↦ ?_
      rcases eq_or_lt_of_le (show T ≤ s from hs) with hrs | hlt
      · rw [← hrs]; exact (hag T le_rfl).2
      · exact ite_eq_right (not_le.mpr hlt)
    exact hc_left.union_of_isClosed hc_right isClosed_Iic isClosed_Ici
  obtain ⟨δ, hδ, hz_le⟩ := hfv.zeroExtendHalfLine_eq_zero_of_le
  have hz₀ : ∀ r ≤ 0, gExt r = 0 := fun r hr ↦ by
    rw [(hag r (hr.trans hT)).1]; exact hz_le r (hr.trans hδ.le)
  have hz₁ : ∀ r ≤ 0, gExt' r = 0 := fun r hr ↦ by
    rw [(hag r (hr.trans hT)).2]
    have hev : g₀ =ᶠ[𝓝 r] fun _ ↦ (0 : Vec n) := by
      filter_upwards [Iio_mem_nhds (hr.trans_lt hδ)] with s hs; exact hz_le s hs.le
    exact ((hasDerivAt_const r (0 : Vec n)).congr_of_eventuallyEq hev).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Iic T r (hr.trans hT))
  exact ⟨gExt, gExt', hag, hderiv, hcont, hz₀, hz₁⟩

theorem IsSmoothControlOn.hasDerivWithinAt_uBeta_t_Iic {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 ≤ x) (ht : t ≤ T) :
    HasDerivWithinAt (uBeta q fv x) (uBetaTOn T q fv x t) (Iic T) t := by
  obtain ⟨gExt, gExt', hag, hderiv, hcont, hz₀, hz₁⟩ := hfv.exists_c1_ext hT
  have hd := hasDerivAt_uBeta_t_of_global hq hderiv hcont hz₀ hz₁ hx t
  have hval : uBeta q gExt' x t = uBetaTOn T q fv x t :=
    uBeta_eq_uBeta_of_eqOn_Icc q (hz₁ 0 le_rfl) hfv.derivWithin_Iic.zero_at_zero fun r hr ↦ by
      rw [zeroExtendHalfLine_of_nonneg gExt' hr.1, (hag r (by linarith [hr.2])).2,
        zeroExtendHalfLine_derivWithin_Iic_eq]
  have heq : ∀ τ ≤ T, uBeta q fv x τ = uBeta q gExt x τ := fun τ hτ ↦
    uBeta_eq_uBeta_of_eqOn_Icc q hfv.zero_at_zero (hz₀ 0 le_rfl) fun r hr ↦ by
      rw [zeroExtendHalfLine_of_nonneg gExt hr.1, (hag r (by linarith [hr.2])).1]
  rw [hval] at hd
  exact hd.hasDerivWithinAt.congr (fun τ hτ ↦ heq τ hτ) (heq t ht)

theorem IsSmoothControlOn.hasDerivAt_uBeta_t_of_lt {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 ≤ x) (ht : t < T) :
    HasDerivAt (uBeta q fv x) (uBetaTOn T q fv x t) t :=
  (hfv.hasDerivWithinAt_uBeta_t_Iic hq hT hx ht.le).hasDerivAt (Iic_mem_nhds ht)

theorem IsSmoothControlOn.hasDerivAt_uBeta_t_of_pos {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 < x) (ht : t ≤ T) :
    HasDerivAt (uBeta q fv x) (uBetaT q fv x t) t := by
  obtain ⟨gExt, gExt', hag, hderiv, hcont, hz₀, hz₁⟩ := hfv.exists_c1_ext hT
  have hd := hasDerivAt_uBeta_t_of_global hq hderiv hcont hz₀ hz₁ hx.le t
  have hval : uBeta q gExt' x t = uBetaT q fv x t :=
    uBeta_eq_uBeta_of_eqOn_Icc q (hz₁ 0 le_rfl) hfv.deriv_zero_at_zero.1 fun r hr ↦ by
      have hrT : r < T := by linarith [hr.2]
      rw [zeroExtendHalfLine_of_nonneg gExt' hr.1, (hag r hrT.le).2,
        hfv.derivWithin_Iic_eq_deriv_of_lt hrT, zeroExtendHalfLine_deriv_eq]
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by linarith : t < T + x)] with τ hτ
  have hτlt : τ < T + x := hτ
  exact uBeta_eq_uBeta_of_eqOn_Icc q hfv.zero_at_zero (hz₀ 0 le_rfl) fun r hr ↦ by
    rw [zeroExtendHalfLine_of_nonneg gExt hr.1, (hag r (by linarith [hr.2])).1]

theorem IsSmoothControlOn.hasDerivWithinAt_uBetaTOn_t_Iic {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 ≤ x) (ht : t ≤ T) :
    HasDerivWithinAt (uBetaTOn T q fv x) (uBetaTTOn T q fv x t) (Iic T) t := by
  have hd := hfv.derivWithin_Iic.hasDerivWithinAt_uBeta_t_Iic hq hT hx ht
  have heq : uBetaTOn T q fv x = uBeta q (derivWithin (zeroExtendHalfLine fv) (Iic T)) x :=
    funext fun _ ↦ uBetaTOn_def _ _ _ _ _
  rw [uBetaTOn_def, zeroExtendHalfLine_derivWithin_Iic_eq, ← heq, ← uBetaTTOn_def] at hd
  exact hd

theorem IsSmoothControlOn.hasDerivAt_uBetaTOn_t_of_lt {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 ≤ x) (ht : t < T) :
    HasDerivAt (uBetaTOn T q fv x) (uBetaTTOn T q fv x t) t :=
  (hfv.hasDerivWithinAt_uBetaTOn_t_Iic hq hT hx ht.le).hasDerivAt (Iic_mem_nhds ht)

theorem IsSmoothControlOn.hasDerivAt_uBetaT_t_of_pos {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} (hT : 0 ≤ T) {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 < x) (ht : t ≤ T) :
    HasDerivAt (uBetaT q fv x) (uBetaTT q fv x t) t := by
  obtain ⟨gExt, gExt', hag, hderiv, hcont, hz₀, hz₁⟩ := hfv.derivWithin_Iic.exists_c1_ext hT
  have hd := hasDerivAt_uBeta_t_of_global hq hderiv hcont hz₀ hz₁ hx.le t
  have hval : uBeta q gExt' x t = uBetaTT q fv x t :=
    uBeta_eq_uBeta_of_eqOn_Icc q (hz₁ 0 le_rfl) hfv.deriv_zero_at_zero.2 fun r hr ↦ by
      have hrT : r < T := by linarith [hr.2]
      rw [zeroExtendHalfLine_of_nonneg gExt' hr.1, (hag r hrT.le).2,
        zeroExtendHalfLine_derivWithin_Iic_eq, hfv.derivWithin_derivWithin_Iic_eq_of_lt hrT,
        zeroExtendHalfLine_deriv_deriv_eq]
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by linarith : t < T + x)] with τ hτ
  have hτlt : τ < T + x := hτ
  exact uBeta_eq_uBeta_of_eqOn_Icc q hfv.deriv_zero_at_zero.1 (hz₀ 0 le_rfl) fun r hr ↦ by
    have hrT : r < T := by linarith [hr.2]
    rw [zeroExtendHalfLine_of_nonneg gExt hr.1, (hag r hrT.le).1,
      zeroExtendHalfLine_derivWithin_Iic_eq, hfv.derivWithin_Iic_eq_deriv_of_lt hrT,
      zeroExtendHalfLine_deriv_eq]

theorem IsSmoothControl.hasDerivAt_uBeta_t {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    HasDerivAt (uBeta q fv x) (uBetaT q fv x t) t := by
  let g₀ := zeroExtendHalfLine fv
  let g₁ := deriv g₀
  have hg : ∀ r : ℝ, HasDerivAt g₀ (g₁ r) r := fun r ↦
    ((contDiff_zeroExtendHalfLine hfv).differentiable (by simp) r).hasDerivAt
  have hsm₁ : IsSmoothControl g₁ := contDiff_deriv_zeroExtendHalfLine hfv
  have hg₁_cont : Continuous g₁ := by
    have h := (contDiff_zeroExtendHalfLine hsm₁).continuous
    rwa [zeroExtendHalfLine_deriv_eq] at h
  obtain ⟨δ₀, hδ₀, hz₀_le⟩ := zeroExtendHalfLine_eq_zero_of_le hfv
  obtain ⟨δ₁, hδ₁, hz₁_le⟩ := zeroExtendHalfLine_eq_zero_of_le hsm₁
  have hz₀ : ∀ r ≤ 0, g₀ r = 0 := fun r hr ↦ hz₀_le r (hr.trans hδ₀.le)
  have hz₁ : ∀ r ≤ 0, g₁ r = 0 := fun r hr ↦ by
    have h := hz₁_le r (hr.trans hδ₁.le)
    rwa [zeroExtendHalfLine_deriv_eq] at h
  have hd := hasDerivAt_uBeta_t_of_global hq hg hg₁_cont hz₀ hz₁ hx t
  have heq : uBeta q g₀ x = uBeta q fv x := by
    funext τ
    exact uBeta_eq_uBeta_of_eqOn_Icc q (hz₀ 0 le_rfl) hfv.zero_at_zero fun r hr ↦ by
      dsimp only [g₀]; rw [zeroExtendHalfLine_of_nonneg _ hr.1, zeroExtendHalfLine_of_nonneg _ hr.1]
  rwa [heq] at hd

theorem IsSmoothControl.hasDerivAt_uBetaT_t {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    HasDerivAt (uBetaT q fv x) (uBetaTT q fv x t) t := by
  have hd := (contDiff_deriv_zeroExtendHalfLine hfv).hasDerivAt_uBeta_t hq hx t
  have heq : uBetaT q fv x = uBeta q (deriv (zeroExtendHalfLine fv)) x :=
    funext fun _ ↦ uBetaT_def _ _ _ _
  rw [uBetaT_def, zeroExtendHalfLine_deriv_eq, ← heq, ← uBetaTT_def] at hd
  exact hd

/-! ### 4. Two-Fold Time Integration by Parts -/

private lemma intervalIntegrable_qCLM_shear_phys {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    IntervalIntegrable (fun s ↦ qCLM q ((s + x) / 2)) volume x t ∧
    IntervalIntegrable (fun s ↦ qCLM q ((s - x) / 2)) volume x t := by
  refine ⟨?_, ?_⟩
  · have h1 := ((hq.intervalIntegrable hx (by linarith : 0 ≤ (t + x) / 2)).comp_add_right
      (x / 2)).comp_mul_left (c := 1 / 2) (by norm_num)
    rwa [show (x - x / 2) / (1 / 2) = x by ring,
      show ((t + x) / 2 - x / 2) / (1 / 2) = t by ring,
      show (fun s : ℝ ↦ qCLM q (1 / 2 * s + x / 2)) =
        fun s ↦ qCLM q ((s + x) / 2) by ext s; ring_nf] at h1
  · have h2 := ((hq.intervalIntegrable le_rfl (by linarith : 0 ≤ (t - x) / 2)).comp_sub_right
      (x / 2)).comp_mul_left (c := 1 / 2) (by norm_num)
    rwa [show (0 + x / 2) / (1 / 2) = x by ring,
      show ((t - x) / 2 + x / 2) / (1 / 2) = t by ring,
      show (fun s : ℝ ↦ qCLM q (1 / 2 * s - x / 2)) =
        fun s ↦ qCLM q ((s - x) / 2) by ext s; ring_nf] at h2

private lemma wZeroOp_sub_diag_t {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) :
    wZeroOp q x s - wZeroOp q x x =
      ∫ r in x..s, (-(1 / 4 : ℂ)) • (qCLM q ((r + x) / 2) - qCLM q ((r - x) / 2)) := by
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable le_rfl hx)
    (hq.intervalIntegrable hx (by linarith : 0 ≤ (s + x) / 2))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable le_rfl (by linarith : 0 ≤ (s - x) / 2))
    (hq.intervalIntegrable (by linarith : 0 ≤ (s - x) / 2) (by linarith : 0 ≤ (s + x) / 2))
  have hdiff_q :
      (∫ τ in ((s - x) / 2)..((s + x) / 2), qCLM q τ) - ∫ τ in (0 : ℝ)..x, qCLM q τ =
        (∫ τ in x..((s + x) / 2), qCLM q τ) - ∫ τ in (0 : ℝ)..((s - x) / 2), qCLM q τ :=
    eq_sub_of_add_eq (by
      rw [sub_add_eq_add_sub, add_comm (∫ τ in ((s - x) / 2)..((s + x) / 2), qCLM q τ),
        ha2, ← ha1, add_sub_cancel_left])
  have hlhs : wZeroOp q x s - wZeroOp q x x =
      (-(1 / 2 : ℂ)) • ((∫ τ in x..((s + x) / 2), qCLM q τ) -
        (∫ τ in (0 : ℝ)..((s - x) / 2), qCLM q τ)) := by
    rw [wZeroOp_def, wZeroOp_def, sub_self, vZeroOp_zero_left, vZeroOp_def,
      show x + x = 2 * x by ring, mul_div_cancel_left₀ x two_ne_zero, ← smul_sub, hdiff_q]
  have hp : ∫ r in x..s, qCLM q ((r + x) / 2) =
      (2 : ℝ) • ∫ τ in x..((s + x) / 2), qCLM q τ := by
    have hs1 := intervalIntegral.integral_comp_div_add (f := qCLM q) (a := x) (b := s)
      two_ne_zero (x / 2)
    have hcongr : ∫ r in x..s, qCLM q (r / 2 + x / 2) = ∫ r in x..s, qCLM q ((r + x) / 2) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [show r / 2 + x / 2 = (r + x) / 2 by ring]
    rw [← hcongr, hs1, show x / 2 + x / 2 = x by ring, show s / 2 + x / 2 = (s + x) / 2 by ring]
  have hm : ∫ r in x..s, qCLM q ((r - x) / 2) =
      (2 : ℝ) • ∫ τ in (0 : ℝ)..((s - x) / 2), qCLM q τ := by
    have hs1 := intervalIntegral.integral_comp_div_sub (f := qCLM q) (a := x) (b := s)
      two_ne_zero (x / 2)
    have hcongr : ∫ r in x..s, qCLM q (r / 2 - x / 2) = ∫ r in x..s, qCLM q ((r - x) / 2) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [show r / 2 - x / 2 = (r - x) / 2 by ring]
    rw [← hcongr, hs1, sub_self, show s / 2 - x / 2 = (s - x) / 2 by ring]
  obtain ⟨hi_p, hi_m⟩ := intervalIntegrable_qCLM_shear_phys hq hx hxs
  rw [hlhs, intervalIntegral.integral_smul, intervalIntegral.integral_sub hi_p hi_m, hp, hm,
    ← smul_sub, ← algebraMap_smul ℂ (2 : ℝ), smul_smul]
  norm_num

/-- Two-fold time integration-by-parts decomposition of `uBetaTTOn` for $0 \le x \le t \le T$. -/
theorem uBetaTTOn_ibp_decomp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (htT : t ≤ T) :
    uBetaTTOn T q fv x t =
      derivWithin (derivWithin (zeroExtendHalfLine fv) (Iic T)) (Iic T) (t - x) -
        (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..x, qCLM q τ)
          (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - x)) -
        (1 / 4 : ℂ) • (∫ s in x..t,
          (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2))
            (derivWithin (zeroExtendHalfLine fv) (Iic T) (t - s))) +
        wtT q x x (zeroExtendHalfLine fv (t - x)) +
        ∫ s in x..t, wtTT q x s (zeroExtendHalfLine fv (t - s)) := by
  let g := zeroExtendHalfLine fv
  let g' := derivWithin g (Iic T)
  let g'' := derivWithin g' (Iic T)
  have hg0 : g 0 = 0 := by
    rw [show g 0 = fv 0 from zeroExtendHalfLine_of_nonneg fv le_rfl]; exact hfv.zero_at_zero
  have hg'0 : g' 0 = 0 := hfv.derivWithin_Iic.zero_at_zero
  obtain ⟨hg_cont, hg'_cont, hg''_cont, hg_ftc_0, hg'_ftc_0⟩ :=
    smoothControlOn_deriv_cont_ftc hfv ⟨hx.trans hxt, htT⟩
  have hg_ftc : ∀ r ∈ Icc x t, g (t - r) = ∫ s in r..t, g' (t - s) := fun r hr ↦ by
    dsimp only [g, g']
    rw [integral_comp_sub_left_ftc (hx.trans hr.1) hr.2 le_rfl hg_ftc_0, sub_self,
      show zeroExtendHalfLine fv 0 = 0 from hg0, sub_zero]
  have hg'_ftc : ∀ r ∈ Icc x t, g' (t - r) = ∫ s in r..t, g'' (t - s) := fun r hr ↦ by
    dsimp only [g', g'']
    rw [integral_comp_sub_left_ftc (hx.trans hr.1) hr.2 le_rfl hg'_ftc_0, sub_self,
      show derivWithin (zeroExtendHalfLine fv) (Iic T) 0 = 0 from hg'0, sub_zero]
  have hslice : ContinuousOn (fun s : ℝ ↦ (x, s)) (Icc x t) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hg''_sub := continuousOn_comp_sub_left hx le_rfl hg''_cont
  have hg'_sub := continuousOn_comp_sub_left hx le_rfl hg'_cont
  have hw0_int : IntervalIntegrable (fun s ↦ wZeroOp q x s (g'' (t - s))) volume x t :=
    (((continuousOn_wZeroOp hq t).comp hslice fun _ hs ↦ ⟨hx, hs.1, hs.2⟩).clm_apply
      hg''_sub).intervalIntegrable_of_Icc hxt
  have hwt_int : IntervalIntegrable (fun s ↦ wtOp q x s (g'' (t - s))) volume x t :=
    (((continuousOn_wtOp hq t).comp hslice fun _ hs ↦ ⟨hx, hs.1, hs.2⟩).clm_apply
      hg''_sub).intervalIntegrable_of_Icc hxt
  have hw_split : ∫ s in x..t, wOp q x s (g'' (t - s)) =
      (∫ s in x..t, wZeroOp q x s (g'' (t - s))) + ∫ s in x..t, wtOp q x s (g'' (t - s)) := by
    rw [← intervalIntegral.integral_add hw0_int hwt_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hxt] at hs
    rw [wOp_eq_wZeroOp_add_wtOp hq hx hs.1, add_apply]
  obtain ⟨hi_p, hi_m⟩ := intervalIntegrable_qCLM_shear_phys hq hx hxt
  have hk0_int : IntegrableOn
      (fun r ↦ (-(1 / 4 : ℂ)) • (qCLM q ((r + x) / 2) - qCLM q ((r - x) / 2)))
      (Icc x t) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxt).mp ((hi_p.sub hi_m).smul (-(1 / 4 : ℂ)))
  have hibp_w0 := intervalIntegral_opMat_ibp hxt
    (fun s hs ↦ wZeroOp_sub_diag_t hq hx hs.1) hk0_int hg'_ftc hg''_sub
  have hw0_diag : wZeroOp q x x = -(1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..x, qCLM q τ := by
    rw [wZeroOp_def, sub_self, vZeroOp_zero_left, show x + x = 2 * x by ring,
      mul_div_cancel_left₀ x two_ne_zero, neg_smul]
  have hibp_wt1 := intervalIntegral_opMat_ibp (K := wtOp q x) (K' := wtT q x) hxt
    (fun s hs ↦ by simp only [wtOp_diag, sub_zero]; exact wtOp_eq_integral_wtT hq hx hs.1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxt).mp
      (((continuousOn_wtT hq t).comp hslice fun _ hs ↦ ⟨hx, hs.1, hs.2⟩).intervalIntegrable_of_Icc
        hxt))
    hg'_ftc hg''_sub
  have hibp_wt2 := intervalIntegral_opMat_ibp (K := wtT q x) (K' := wtTT q x) hxt
    (fun s hs ↦ wtT_sub_diag_eq_integral_wtTT hq hx hs.1)
    (integrableOn_wtTT_t hq hx hxt) hg_ftc hg'_sub
  rw [wtOp_diag, zero_apply, zero_add] at hibp_wt1
  rw [uBetaTTOn_of_le T q fv hxt]
  change g'' (t - x) + ∫ s in x..t, wOp q x s (g'' (t - s)) = _
  rw [hw_split, hibp_w0, hibp_wt1, hibp_wt2, hw0_diag, smul_apply, neg_smul]
  have hpull :
      ∫ r in x..t, ((-(1 / 4 : ℂ)) • (qCLM q ((r + x) / 2) - qCLM q ((r - x) / 2))) (g' (t - r)) =
        -((1 / 4 : ℂ) • ∫ s in x..t,
          (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2)) (g' (t - s))) :=
    calc _ = ∫ s in x..t, (-(1 / 4 : ℂ)) •
          (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2)) (g' (t - s)) :=
          intervalIntegral.integral_congr fun s _ ↦ smul_apply _ _ _
      _ = (-(1 / 4 : ℂ)) • ∫ s in x..t,
            (qCLM q ((s + x) / 2) - qCLM q ((s - x) / 2)) (g' (t - s)) :=
          intervalIntegral.integral_smul _ _
      _ = _ := neg_smul _ _
  rw [hpull]
  dsimp only [g, g', g'']
  abel

/-! ### 5. Telegraph PDE Identity and Theorem 1 -/

/-- Pointwise telegraph PDE identity for `uBetaTTOn`, `uBetaXXOn`, and `uBeta` on
$0 \le x \le t \le T$. -/
theorem uBetaTTOn_sub_uBetaXXOn_add_q {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (htT : t ≤ T) :
    uBetaTTOn T q fv x t - uBetaXXOn T q fv x t + qCLM q x (uBeta q fv x t) = 0 := by
  let g := zeroExtendHalfLine fv
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hfv.contDiffOn_zeroExtendHalfLine_Iic.continuousOn.mono fun _ hy ↦ hy.2.trans htT
  have hg_sub := continuousOn_comp_sub_left hx le_rfl hg_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_sub
  have mk_int : ∀ {K : ℝ → OpMat n}, IntegrableOn K (Icc x t) volume →
      IntervalIntegrable (fun s ↦ K s (g (t - s))) volume x t := fun hK ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxt]
    refine (hK.norm.mul_const (max M 0)).mono'
      ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec n)
        (F := Vec n)).continuous.comp_aestronglyMeasurable
        (hK.aestronglyMeasurable.prodMk (hg_sub.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left _ _)) (norm_nonneg _))
  have hi_tt := mk_int (integrableOn_wtTT_t hq hx hxt)
  have hi_xx := mk_int (integrableOn_wtXX_t hq hx hxt)
  have hslice : ContinuousOn (fun s : ℝ ↦ (x, s)) (Icc x t) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hi_w : IntervalIntegrable (fun s ↦ wOp q x s (g (t - s))) volume x t :=
    (((continuousOn_wOp hq t).comp hslice fun _ hs ↦ ⟨hx, hs.1, hs.2⟩).clm_apply
      hg_sub).intervalIntegrable_of_Icc hxt
  have hdiff_int : (∫ s in x..t, wtTT q x s (g (t - s))) -
      (∫ s in x..t, wtXX q x s (g (t - s))) =
      -qCLM q x (∫ s in x..t, wOp q x s (g (t - s))) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (qCLM q x) hi_w,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub hi_tt hi_xx]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h0 := congrArg (fun (L : OpMat n) ↦ L (g (t - s))) (wtTT_sub_wtXX_add_comp_wOp q x s)
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hdiag : wtT q x x (g (t - x)) + wtX q x x (g (t - x)) = 0 := by
    rw [← add_apply, wtT_diag_add_wtX_diag, zero_apply]
  rw [uBetaTTOn_ibp_decomp hq hfv hx hxt htT, uBetaXXOn_def, ite_eq_left hxt,
    uBeta_of_le q fv hxt, map_add]
  calc _ = (wtT q x x (g (t - x)) + wtX q x x (g (t - x))) +
        ((∫ s in x..t, wtTT q x s (g (t - s))) - (∫ s in x..t, wtXX q x s (g (t - s))) +
          qCLM q x (∫ s in x..t, wOp q x s (g (t - s)))) := by dsimp only [g]; abel
    _ = 0 := by rw [hdiag, hdiff_int, neg_add_cancel, add_zero]

theorem uBetaTT_sub_uBetaXX_add_q_of_pos {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {T : ℝ} {fv : ℝ → Vec n}
    (hfv : IsSmoothControlOn T fv) {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) (htT : t ≤ T) :
    uBetaTT q fv x t - uBetaXX q fv x t + qCLM q x (uBeta q fv x t) = 0 := by
  rw [← uBetaTTOn_eq_uBetaTT_of_lt q hfv hx.le (by linarith),
    ← uBetaXXOn_eq_uBetaXX_of_pos q hfv hx htT]
  exact uBetaTTOn_sub_uBetaXXOn_add_q hq hfv hx.le hxt htT

theorem uBetaTT_sub_uBetaXX_add_q {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {fv : ℝ → Vec n} (hfv : IsSmoothControl fv)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    uBetaTT q fv x t - uBetaXX q fv x t + qCLM q x (uBeta q fv x t) = 0 := by
  rw [← uBetaTTOn_eq_uBetaTT_of_isSmoothControl t q hfv hx le_rfl,
    ← uBetaXXOn_eq_uBetaXX_of_isSmoothControl t q hfv hx le_rfl]
  exact uBetaTTOn_sub_uBetaXXOn_add_q hq (hfv.isSmoothControlOn t) hx hxt le_rfl

private lemma hasClassicalW21DerivsOn_ae_eq_second {n : ℕ} {t : ℝ} {u uc' uc'' : ℝ → Vec n}
    (hcw : HasClassicalW21DerivsOn 0 t u uc' uc'') {u' u'' : ℝ → Vec n}
    (hw1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u u' 1)
    (hw2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u' u'' 1) :
    u'' =ᵐ[volume.restrict (Ioo 0 t)] uc'' := by
  rcases hcw with ⟨_, _, hcu', hiu'', hftc1, hftc2⟩
  have hw1_cl : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u uc' 1 := by
    refine (((TauCeti.hasWeakLineDerivOn_const (u 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (hcu'.integrableOn_Icc.mono_set Ioo_subset_Icc_self))).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add _))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (eq_add_of_sub_eq' (hftc1 x (Ioo_subset_Icc_self hx))).symm
  have hw2_cl : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ uc' uc'' 1 := by
    refine (((TauCeti.hasWeakLineDerivOn_const (uc' 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hiu'')).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add _))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (eq_add_of_sub_eq' (hftc2 x (Ioo_subset_Icc_self hx))).symm
  exact (hw2.congr_ae (hw1.ae_eq hw1_cl)).ae_eq hw2_cl

/-- Theorem 1 (`\label{theorem solution}`, finite-horizon form on $[0, T]$):
for $q \in L_{1,\mathrm{loc}}([0,\infty);\mathbb{M}^n_{\mathbb{C}})$, $T > 0$, and a smooth
boundary control $f_{\mathrm{v}}$ on $[0, T]$ vanishing near $0$, the Duhamel function
`uBeta q fv` solves the telegraph system `\eqref{u1}`--`\eqref{u3}` on $[0, T]$ with
$u^{f_{\mathrm{v}}}_{\beta}(\cdot, t) \in W^2_1([0, t]; \mathbb{C}^n)$ and
$-(u^{f_{\mathrm{v}}}_{\beta})_{xx}(\cdot, t) + q(\cdot) u^{f_{\mathrm{v}}}_{\beta}(\cdot, t)
\in C([0, t]; \mathbb{C}^n)$ for every $t \in [0, T]$. -/
theorem theorem_solution_on {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {T : ℝ} (hT : 0 < T) {fv : ℝ → Vec n} (hfv : IsSmoothControlOn T fv) :
    (∀ t : ℝ, t ∈ Ioo 0 T →
      ∀ x : ℝ, 0 ≤ x →
        HasDerivAt (uBeta q fv x) (uBetaTOn T q fv x t) t ∧
        HasDerivAt (uBetaTOn T q fv x) (uBetaTTOn T q fv x t) t) ∧
    (∀ t : ℝ, t ∈ Icc 0 T →
      (∀ x : ℝ, 0 ≤ x →
        HasDerivWithinAt (uBeta q fv x) (uBetaTOn T q fv x t) (Iic T) t ∧
        HasDerivWithinAt (uBetaTOn T q fv x) (uBetaTTOn T q fv x t) (Iic T) t) ∧
      HasClassicalW21DerivsOn 0 t (fun x ↦ uBeta q fv x t)
        (fun x ↦ uBetaXOn T q fv x t) (fun x ↦ uBetaXXOn T q fv x t)) ∧
    (∀ t : ℝ, 0 < t → t ≤ T →
      (∀ x : ℝ, 0 < x →
        HasDerivAt (uBeta q fv x) (uBetaT q fv x t) t ∧
        HasDerivAt (uBetaT q fv x) (uBetaTT q fv x t) t) ∧
      (∀ᵐ x ∂volume.restrict (Ioo 0 t),
        HasDerivAt (fun y ↦ uBeta q fv y t) (uBetaX q fv x t) x ∧
        HasDerivAt (fun y ↦ uBetaX q fv y t) (uBetaXX q fv x t) x ∧
        uBetaTT q fv x t - uBetaXX q fv x t + qCLM q x (uBeta q fv x t) = 0) ∧
      (∃ u' u'' : ℝ → Vec n,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ (fun y ↦ uBeta q fv y t) u' 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u' u'' 1 ∧
        (∀ᵐ x ∂volume.restrict (Ioo 0 t),
          uBetaTT q fv x t - u'' x + qCLM q x (uBeta q fv x t) = 0))) ∧
    (∀ {x t : ℝ}, t ≤ x → uBeta q fv x t = 0) ∧
    (∀ {t : ℝ}, t ∈ Icc 0 T → uBeta q fv 0 t = fv t) ∧
    (∀ {t : ℝ}, t ∈ Icc 0 T →
      IsInW21On 0 t (fun x ↦ uBeta q fv x t) ∧
      ∀ u' u'' : ℝ → Vec n,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ (fun x ↦ uBeta q fv x t) u' 1 →
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u' u'' 1 →
        ∃ h : ℝ → Vec n, ContinuousOn h (Icc 0 t) ∧
          (fun x ↦ -u'' x + qCLM q x (uBeta q fv x t)) =ᵐ[volume.restrict (Ioo 0 t)] h) := by
  have hcw : ∀ t ∈ Icc 0 T, HasClassicalW21DerivsOn 0 t (fun x ↦ uBeta q fv x t)
      (fun x ↦ uBetaXOn T q fv x t) (fun x ↦ uBetaXXOn T q fv x t) :=
    fun t ht ↦ uBeta_hasClassicalW21DerivsOn_on hq hfv ht
  refine ⟨fun t ht x hx ↦ ⟨hfv.hasDerivAt_uBeta_t_of_lt hq hT.le hx ht.2,
      hfv.hasDerivAt_uBetaTOn_t_of_lt hq hT.le hx ht.2⟩,
    fun t ht ↦ ⟨fun x hx ↦ ⟨hfv.hasDerivWithinAt_uBeta_t_Iic hq hT.le hx ht.2,
      hfv.hasDerivWithinAt_uBetaTOn_t_Iic hq hT.le hx ht.2⟩, hcw t ht⟩,
    fun t ht0 htT ↦ ?_, fun htx ↦ hfv.uBeta_of_ge q htx, fun ht ↦ uBeta_zero_left q fv ht.1,
    fun {t} ht ↦ ?_⟩
  · have ht : t ∈ Icc 0 T := ⟨ht0.le, htT⟩
    rcases hcw t ht with ⟨_, _, hcu', _, hftc1, hftc2⟩
    have hii1 : IntervalIntegrable (fun y ↦ uBetaXOn T q fv y t) volume 0 t :=
      hcu'.intervalIntegrable_of_Icc ht0.le
    have hii2 : IntervalIntegrable (fun y ↦ uBetaXXOn T q fv y t) volume 0 t :=
      intervalIntegrable_uBetaXXOn_Icc hq hfv ht
    have hae_dx : ∀ᵐ x ∂volume.restrict (Ioo 0 t),
        HasDerivAt (fun y ↦ uBetaX q fv y t) (uBetaXX q fv x t) x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hii2.ae_hasDerivAt_integral] with x hx_int hmem
      have hmem_u : x ∈ uIcc 0 t := by rw [uIcc_of_le ht0.le]; exact Ioo_subset_Icc_self hmem
      have hd_on : HasDerivAt (fun y ↦ uBetaXOn T q fv y t) (uBetaXXOn T q fv x t) x := by
        refine ((hx_int hmem_u 0 left_mem_uIcc).const_add
          (uBetaXOn T q fv 0 t)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
        rw [← hftc2 y (Ioo_subset_Icc_self hy)]; abel
      rw [← uBetaXXOn_eq_uBetaXX_of_pos q hfv hmem.1 htT]
      refine hd_on.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
      exact (uBetaXOn_eq_uBetaX_of_pos q hfv hy.1 htT).symm
    have hae_class : ∀ᵐ x ∂volume.restrict (Ioo 0 t),
        HasDerivAt (fun y ↦ uBeta q fv y t) (uBetaX q fv x t) x ∧
        HasDerivAt (fun y ↦ uBetaX q fv y t) (uBetaXX q fv x t) x ∧
        uBetaTT q fv x t - uBetaXX q fv x t + qCLM q x (uBeta q fv x t) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_dx] with x hmem hdx
      refine ⟨?_, hdx, uBetaTT_sub_uBetaXX_add_q_of_pos hq hfv hmem.1 hmem.2.le htT⟩
      have hi_x := ii_mono_Icc 0 x hii1 ht0.le hmem.1.le (Icc_subset_Icc_right hmem.2.le)
      have hsm : StronglyMeasurableAtFilter (fun y ↦ uBetaXOn T q fv y t) (𝓝 x) volume :=
        (hcu'.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hmem
      have hca : ContinuousAt (fun y ↦ uBetaXOn T q fv y t) x :=
        (hcu' x (Ioo_subset_Icc_self hmem)).continuousAt (Icc_mem_nhds hmem.1 hmem.2)
      have hd_int := (intervalIntegral.integral_hasDerivAt_right hi_x hsm hca).const_add
        (uBeta q fv 0 t)
      rw [← uBetaXOn_eq_uBetaX_of_pos q hfv hmem.1 htT]
      refine hd_int.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
      rw [← hftc1 y (Ioo_subset_Icc_self hy)]; abel
    obtain ⟨u', u'', hw1, hw2, _, _, _⟩ := isInW21On_uBeta_on hq hfv ht
    have hae_u'' := hasClassicalW21DerivsOn_ae_eq_second (hcw t ht) hw1 hw2
    refine ⟨fun x hx ↦ ⟨hfv.hasDerivAt_uBeta_t_of_pos hq hT.le hx htT,
        hfv.hasDerivAt_uBetaT_t_of_pos hq hT.le hx htT⟩, hae_class, u', u'', hw1, hw2, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_u''] with x hx hu''
    rw [hu'', ← uBetaTTOn_eq_uBetaTT_of_lt q hfv hx.1.le (by linarith [hx.1, htT])]
    exact uBetaTTOn_sub_uBetaXXOn_add_q hq hfv hx.1.le hx.2.le htT
  · refine ⟨isInW21On_uBeta_on hq hfv ht, fun u' u'' hw1 hw2 ↦ ?_⟩
    have hae_u'' := hasClassicalW21DerivsOn_ae_eq_second (hcw t ht) hw1 hw2
    refine ⟨fun x ↦ -uBetaTTOn T q fv x t, ((hfv.continuousOn_uBetaTTOn hq).comp
      ((continuous_id.prodMk continuous_const).continuousOn : ContinuousOn _ (Icc 0 t))
      fun _ hx ↦ ⟨hx.1, ht.2⟩).neg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_u''] with x hx hu''
    rw [hu'']
    exact eq_neg_of_add_eq_zero_right
      (by rw [← uBetaTTOn_sub_uBetaXXOn_add_q hq hfv hx.1.le hx.2.le ht.2]; abel)

/-- Theorem 1 (`\label{theorem solution}`, half-line form):
for $q \in L_{1,\mathrm{loc}}([0,\infty);\mathbb{M}^n_{\mathbb{C}})$ and
$f_{\mathrm{v}} \in C^\infty_{\mathrm{loc}}([0,\infty);\mathbb{C}^n)$ with
$\mathrm{supp}\,f_{\mathrm{v}} \subset (0,\infty)$, the Duhamel function `uBeta q fv` solves
`\eqref{u1}`--`\eqref{u3}` and satisfies $u^{f_{\mathrm{v}}}_{\beta}(\cdot, t) \in
W^2_1([0, t]; \mathbb{C}^n)$ and $-(u^{f_{\mathrm{v}}}_{\beta})_{xx}(\cdot, t) +
q(\cdot) u^{f_{\mathrm{v}}}_{\beta}(\cdot, t) \in C([0, t]; \mathbb{C}^n)$ for every $t \ge 0$. -/
theorem theorem_solution {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {fv : ℝ → Vec n} (hfv : IsSmoothControl fv) :
    (∀ t : ℝ, 0 < t →
      (∀ x : ℝ, 0 ≤ x →
        HasDerivAt (uBeta q fv x) (uBetaT q fv x t) t ∧
        HasDerivAt (uBetaT q fv x) (uBetaTT q fv x t) t) ∧
      HasClassicalW21DerivsOn 0 t (fun x ↦ uBeta q fv x t)
        (fun x ↦ uBetaX q fv x t) (fun x ↦ uBetaXX q fv x t) ∧
      (∀ᵐ x ∂volume.restrict (Ioo 0 t),
        HasDerivAt (fun y ↦ uBeta q fv y t) (uBetaX q fv x t) x ∧
        HasDerivAt (fun y ↦ uBetaX q fv y t) (uBetaXX q fv x t) x ∧
        uBetaTT q fv x t - uBetaXX q fv x t + qCLM q x (uBeta q fv x t) = 0) ∧
      (∃ u' u'' : ℝ → Vec n,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ (fun y ↦ uBeta q fv y t) u' 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u' u'' 1 ∧
        (∀ᵐ x ∂volume.restrict (Ioo 0 t),
          uBetaTT q fv x t - u'' x + qCLM q x (uBeta q fv x t) = 0))) ∧
    (∀ {x t : ℝ}, t ≤ x → uBeta q fv x t = 0) ∧
    (∀ {t : ℝ}, 0 ≤ t → uBeta q fv 0 t = fv t) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      IsInW21On 0 t (fun x ↦ uBeta q fv x t) ∧
      ∀ u' u'' : ℝ → Vec n,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ (fun x ↦ uBeta q fv x t) u' 1 →
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t, isOpen_Ioo⟩ u' u'' 1 →
        ∃ h : ℝ → Vec n, ContinuousOn h (Icc 0 t) ∧
          (fun x ↦ -u'' x + qCLM q x (uBeta q fv x t)) =ᵐ[volume.restrict (Ioo 0 t)] h) := by
  refine ⟨fun t ht ↦ ?_, fun htx ↦ hfv.uBeta_of_ge q htx, fun ht ↦ uBeta_zero_left q fv ht,
    fun {t} ht ↦ ?_⟩
  · have h_on := theorem_solution_on hq ht (hfv.isSmoothControlOn t)
    rcases h_on with ⟨_, _, h3, _, _, _⟩
    obtain ⟨_, hae_class, u', u'', hw1, hw2, hae_pde⟩ := h3 t ht le_rfl
    have htime' : ∀ x : ℝ, 0 ≤ x →
        HasDerivAt (uBeta q fv x) (uBetaT q fv x t) t ∧
        HasDerivAt (uBetaT q fv x) (uBetaTT q fv x t) t := fun x hx ↦
      ⟨hfv.hasDerivAt_uBeta_t hq hx t, hfv.hasDerivAt_uBetaT_t hq hx t⟩
    exact ⟨htime', uBeta_hasClassicalW21DerivsOn hq hfv ht.le, hae_class, u', u'', hw1, hw2,
      hae_pde⟩
  · refine ⟨isInW21On_uBeta hq hfv ht, fun u' u'' hw1 hw2 ↦ ?_⟩
    have hae_u'' :=
      hasClassicalW21DerivsOn_ae_eq_second (uBeta_hasClassicalW21DerivsOn hq hfv ht) hw1 hw2
    refine ⟨fun x ↦ -uBetaTT q fv x t, ((hfv.continuousOn_uBetaTT hq).comp
      ((continuous_id.prodMk continuous_const).continuousOn : ContinuousOn _ (Icc 0 t))
      fun _ hx ↦ ⟨hx.1, trivial⟩).neg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_u''] with x hx hu''
    rw [hu'']
    exact eq_neg_of_add_eq_zero_right
      (by rw [← uBetaTT_sub_uBetaXX_add_q hq hfv hx.1.le hx.2.le]; abel)

end Papers.arxiv_2503_09397
