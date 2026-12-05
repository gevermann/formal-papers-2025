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

public import Papers.arxiv_2503_09397.ConvolutionLemma

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Physical-Coordinate Fubini–FTC Identities for $\tilde w$

Physical-coordinate fundamental theorem of calculus identities and slicewise second-order
classical derivatives for the regular Goursat kernel $\tilde w(x, t)$:
* Temporal FTC identity $\tilde w_t(x, t) - \tilde w_t(x, x) =
  \int_x^t \tilde w_{tt}(x, s)\,ds$ (`wtT_sub_diag_eq_integral_wtTT`).
* Spatial FTC identities `wtX_sub_zero_left_eq_integral_wtXX` and
  `wtX_sub_diag_eq_integral_wtXX`.
* Slicewise almost-everywhere classical second partial derivatives `ae_hasDerivAt_wtT_t` and
  `ae_hasDerivAt_wtX_x`.

## Main declarations

* `Papers.arxiv_2503_09397.wtT_sub_diag_eq_integral_wtTT`,
  `Papers.arxiv_2503_09397.wtX_sub_zero_left_eq_integral_wtXX`,
  `Papers.arxiv_2503_09397.wtX_sub_diag_eq_integral_wtXX`.
* `Papers.arxiv_2503_09397.ae_hasDerivAt_wtT_t`,
  `Papers.arxiv_2503_09397.ae_hasDerivAt_wtX_x`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3 (lines 388--531).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

private lemma wtTT_split {n : ℕ} (q : ℝ → Mat n) (x s : ℝ) :
    wtTT q x s =
      (1 / 4 : ℂ) • (qCLM q ((s - x) / 2)).comp (vOp q 0 (s - x)) -
      (1 / 4 : ℂ) • (qCLM q ((s + x) / 2)).comp (vOp q 0 (s + x)) +
      (1 / 8 : ℂ) • (∫ τ in (0 : ℝ)..x,
        (qCLM q τ).comp (qCLM q ((s - x) / 2 + τ) - qCLM q ((s - x) / 2))) +
      (1 / 4 : ℂ) • (∫ τ in (0 : ℝ)..x,
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (s - x) (s - x + 2 * τ))) +
      (1 / 8 : ℂ) • (∫ τ in (0 : ℝ)..((s - x) / 2),
        (qCLM q τ).comp (qCLM q ((s - x) / 2 - τ) - qCLM q ((s - x) / 2))) +
      (1 / 4 : ℂ) • (∫ τ in (0 : ℝ)..((s - x) / 2),
        (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (s - x - 2 * τ) (s - x))) +
      (1 / 8 : ℂ) • (∫ τ in x..((s + x) / 2),
        (qCLM q τ).comp (qCLM q ((s + x) / 2) - qCLM q ((s + x) / 2 - τ))) +
      (1 / 4 : ℂ) • (∫ τ in x..((s + x) / 2),
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (s + x - 2 * τ) (s + x))) := by
  rw [wtTT_def, vtXiXi_split, vtEtaEta_split, vXiEta_def,
    show ((s + x) - (s - x)) / 2 = x by ring]
  module

private lemma integral_split8 {n : ℕ} {a b : ℝ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ℝ → OpMat n}
    (h₁ : IntervalIntegrable f₁ volume a b) (h₂ : IntervalIntegrable f₂ volume a b)
    (h₃ : IntervalIntegrable f₃ volume a b) (h₄ : IntervalIntegrable f₄ volume a b)
    (h₅ : IntervalIntegrable f₅ volume a b) (h₆ : IntervalIntegrable f₆ volume a b)
    (h₇ : IntervalIntegrable f₇ volume a b) (h₈ : IntervalIntegrable f₈ volume a b) :
    ∫ s in a..b, (f₁ s - f₂ s + f₃ s + f₄ s + f₅ s + f₆ s + f₇ s + f₈ s) =
      (∫ s in a..b, f₁ s) - (∫ s in a..b, f₂ s) + (∫ s in a..b, f₃ s) + (∫ s in a..b, f₄ s) +
      (∫ s in a..b, f₅ s) + (∫ s in a..b, f₆ s) + (∫ s in a..b, f₇ s) + (∫ s in a..b, f₈ s) := by
  rw [intervalIntegral.integral_add ((((((h₁.sub h₂).add h₃).add h₄).add h₅).add h₆).add h₇) h₈,
    intervalIntegral.integral_add (((((h₁.sub h₂).add h₃).add h₄).add h₅).add h₆) h₇,
    intervalIntegral.integral_add ((((h₁.sub h₂).add h₃).add h₄).add h₅) h₆,
    intervalIntegral.integral_add (((h₁.sub h₂).add h₃).add h₄) h₅,
    intervalIntegral.integral_add ((h₁.sub h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂]

/-- Physical-coordinate Fubini--FTC identity
$\tilde w_t(x, t) - \tilde w_t(x, x) = \int_x^t \tilde w_{tt}(x, s)\,ds$ for $0 \le x \le t$. -/
theorem wtT_sub_diag_eq_integral_wtTT {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wtT q x t - wtT q x x = ∫ s in x..t, wtTT q x s := by
  have ht : 0 ≤ t := hx.trans hxt
  have hb1_int := (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * t) hxt (α := 1 / 2)
    (c := -(x / 2)) (γ₁ := fun _ ↦ 0) (γ₂ := fun s ↦ s - x) (by norm_num)
    (fun _ hs ↦ by linarith [hs.1]) continuousOn_const (by fun_prop)
    fun _ hs ↦ ⟨le_rfl, by linarith [hs.1], by linarith [hs.2]⟩).congr fun s _ ↦ by
      rw [show (1 / 2 : ℝ) * s + -(x / 2) = (s - x) / 2 by ring]
  have hb2_int := (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * t) hxt (α := 1 / 2)
    (c := x / 2) (γ₁ := fun _ ↦ 0) (γ₂ := fun s ↦ s + x) (by norm_num)
    (fun _ hs ↦ by linarith [hs.1]) continuousOn_const (by fun_prop)
    fun _ hs ↦ ⟨le_rfl, by linarith [hs.1], by linarith [hs.2]⟩).congr fun s _ ↦ by
      rw [show (1 / 2 : ℝ) * s + x / 2 = (s + x) / 2 by ring]
  obtain ⟨hQ₁, hH₁, hfub1⟩ := fubini_diag_step hq (R := 2 * t) (a := x) (b := t) (u := 0) (v := x)
    (a₁ := 1 / 2) (b₁ := 1) (c₁ := -(x / 2)) (a₂ := 1 / 2) (b₂ := 0) (c₂ := -(x / 2))
    (by positivity) (by norm_num) (by norm_num) hxt hx (c := fun _ ↦ 0) (d := fun _ ↦ x)
    (e := fun _ ↦ x) (f := fun _ ↦ t) continuous_const continuous_const (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ hx) (fun _ _ ↦ hxt)
    (fun _ hτ _ ↦ ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hτ.1, hτ.2⟩⟩)
    (q₁ := fun p ↦ (p.1 - x) / 2 + p.2) (q₂ := fun p ↦ (p.1 - x) / 2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ p.1 - x) (γ₂ := fun p ↦ p.1 - x + 2 * p.2)
    (by fun_prop) (by fun_prop) (fun p hp _ _ ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.2.1], by linarith [hp.1.2, hp.2.2]⟩⟩) (-(2 : ℂ))
  obtain ⟨hQ₂, hH₂, hfub2⟩ := fubini_diag_step hq (R := 2 * t) (a := x) (b := t) (u := 0)
    (v := (t - x) / 2) (a₁ := 1 / 2) (b₁ := -1) (c₁ := -(x / 2)) (a₂ := 1 / 2) (b₂ := 0)
    (c₂ := -(x / 2)) (by positivity) (by norm_num) (by norm_num) hxt (by linarith)
    (c := fun _ ↦ 0) (d := fun s ↦ (s - x) / 2) (e := fun τ ↦ x + 2 * τ) (f := fun _ ↦ t)
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hs ↦ by linarith [hs.2])
    (fun _ hs ↦ by linarith [hs.1]) (fun _ hτ ↦ by linarith [hτ.2])
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [hτ.1], h2, hτ.1, by linarith⟩⟩)
    (q₁ := fun p ↦ (p.1 - x) / 2 - p.2) (q₂ := fun p ↦ (p.1 - x) / 2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ p.1 - x - 2 * p.2) (γ₂ := fun p ↦ p.1 - x)
    (by fun_prop) (by fun_prop) (fun p hp _ h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith, by linarith [hp.1.2, hp.2.1]⟩, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.2]⟩⟩) (2 : ℂ)
  obtain ⟨hQ₃, hH₃, hfub3⟩ := fubini_diag_step hq (R := 2 * t) (a := x) (b := t) (u := x)
    (v := (t + x) / 2) (a₁ := 1 / 2) (b₁ := 0) (c₁ := x / 2) (a₂ := 1 / 2) (b₂ := -1)
    (c₂ := x / 2) (by positivity) (by norm_num) (by norm_num) hxt (by linarith)
    (c := fun _ ↦ x) (d := fun s ↦ (s + x) / 2) (e := fun τ ↦ 2 * τ - x) (f := fun _ ↦ t)
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hs ↦ by linarith [hs.2])
    (fun _ hs ↦ by linarith [hs.1]) (fun _ hτ ↦ by linarith [hτ.2])
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨by linarith, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [hτ.1], h2, hτ.1, by linarith⟩⟩)
    (q₁ := fun p ↦ (p.1 + x) / 2) (q₂ := fun p ↦ (p.1 + x) / 2 - p.2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ p.1 + x - 2 * p.2) (γ₂ := fun p ↦ p.1 + x)
    (by fun_prop) (by fun_prop) (fun p hp _ h2 ↦ ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith, by linarith [hp.1.2, hp.2.1]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.2]⟩⟩) (-(2 : ℂ))
  let B₁ := ∫ s in x..t, (1 / 4 : ℂ) • (qCLM q ((s - x) / 2)).comp (vOp q 0 (s - x))
  let B₂ := ∫ s in x..t, (1 / 4 : ℂ) • (qCLM q ((s + x) / 2)).comp (vOp q 0 (s + x))
  let J₁ := (1 / 8 : ℂ) • (∫ s in x..t, ∫ τ in (0 : ℝ)..x,
      (qCLM q τ).comp (qCLM q ((s - x) / 2 + τ) - qCLM q ((s - x) / 2))) +
    (1 / 4 : ℂ) • (∫ s in x..t, ∫ τ in (0 : ℝ)..x,
      (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (s - x) (s - x + 2 * τ)))
  let J₂ := (1 / 8 : ℂ) • (∫ s in x..t, ∫ τ in (0 : ℝ)..((s - x) / 2),
      (qCLM q τ).comp (qCLM q ((s - x) / 2 - τ) - qCLM q ((s - x) / 2))) +
    (1 / 4 : ℂ) • (∫ s in x..t, ∫ τ in (0 : ℝ)..((s - x) / 2),
      (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (s - x - 2 * τ) (s - x)))
  let J₃ := (1 / 8 : ℂ) • (∫ s in x..t, ∫ τ in x..((s + x) / 2),
      (qCLM q τ).comp (qCLM q ((s + x) / 2) - qCLM q ((s + x) / 2 - τ))) +
    (1 / 4 : ℂ) • (∫ s in x..t, ∫ τ in x..((s + x) / 2),
      (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (s + x - 2 * τ) (s + x)))
  have hsplit : ∫ s in x..t, wtTT q x s = B₁ - B₂ + J₁ + J₂ + J₃ := by
    simp_rw [wtTT_split]
    rw [integral_split8 hb1_int hb2_int (intervalIntegrable_smul_opMat _ hQ₁)
      (intervalIntegrable_smul_opMat _ hH₁) (intervalIntegrable_smul_opMat _ hQ₂)
      (intervalIntegrable_smul_opMat _ hH₂) (intervalIntegrable_smul_opMat _ hQ₃)
      (intervalIntegrable_smul_opMat _ hH₃)]
    dsimp only [B₁, B₂, J₁, J₂, J₃]; simp_rw [intervalIntegral.integral_smul]; abel
  have hb1_eval : B₁ =
      (1 / 2 : ℂ) • ∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
    have h0 := bdry_integral_vOp_zero_add (q := q) x t (-x)
    simp only [← sub_eq_add_neg, sub_self, zero_div] at h0; exact h0
  have hb2_eval : B₂ =
      (1 / 2 : ℂ) • ∫ τ in x..((t + x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
    have h0 := bdry_integral_vOp_zero_add (q := q) x t x
    rw [show (x + x) / 2 = x by ring] at h0; exact h0
  have hc0 : ContinuousOn (fun τ ↦ vOp q 0 (2 * τ)) (Icc 0 t) :=
    continuousOn_vOp_pair hq (R := 2 * t) continuousOn_const (by fun_prop) fun _ hτ ↦
      ⟨le_rfl, by linarith [hτ.1], by linarith [hτ.2]⟩
  have h1_eval : J₁ =
      (-(1 / 2 : ℂ)) • (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q (t - x) (t - x + 2 * τ))) -
      (-(1 / 2 : ℂ)) • (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
    dsimp only [J₁]; rw [hfub1]
    have hc1 := continuousOn_vOp_pair hq (R := 2 * t) (a := 0) (b := x)
      (γ₁ := fun _ ↦ t - x) (γ₂ := fun τ ↦ t - x + 2 * τ) continuousOn_const (by fun_prop)
      fun _ hτ ↦ ⟨by linarith, by linarith [hτ.1], by linarith [hτ.2]⟩
    exact eval_fubini_vOp_diff hq le_rfl hx (-(1 / 2 : ℂ)) _ _ hc1
      (hc0.mono (Icc_subset_Icc_right hxt)) fun τ hτ ↦ by
        have hev := eval_diagXi_add hq hτ.1 (β := -x) (a := x) (b := t) (by linarith) hxt
        simp only [← sub_eq_add_neg, sub_self, zero_add] at hev; exact hev
  have h2_eval : J₂ =
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..((t - x) / 2),
        (qCLM q τ).comp (vOp q (t - x - 2 * τ) (t - x))) -
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
    dsimp only [J₂]; rw [hfub2]
    have hc2 := continuousOn_vOp_pair hq (R := 2 * t) (a := 0) (b := (t - x) / 2)
      (γ₁ := fun τ ↦ t - x - 2 * τ) (γ₂ := fun _ ↦ t - x) (by fun_prop) continuousOn_const
      fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1], by linarith⟩
    exact eval_fubini_vOp_diff hq le_rfl (by linarith) (1 / 2 : ℂ) _ _ hc2
      (hc0.mono (Icc_subset_Icc_right (by linarith))) fun τ hτ ↦ by
        have hev := eval_diagEta_add_neg hq hτ.1 (β := -x) (a := x + 2 * τ) (b := t)
          (by linarith) (by linarith [hτ.2])
        simp only [← sub_eq_add_neg, add_sub_cancel_left, sub_self] at hev; exact hev
  have h3_eval : J₃ =
      (-(1 / 2 : ℂ)) • (∫ τ in x..((t + x) / 2),
        (qCLM q τ).comp (vOp q (t + x - 2 * τ) (t + x))) -
      (-(1 / 2 : ℂ)) • (∫ τ in x..((t + x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
    dsimp only [J₃]; rw [hfub3]
    have hc3 := continuousOn_vOp_pair hq (R := 2 * t) (a := x) (b := (t + x) / 2)
      (γ₁ := fun τ ↦ t + x - 2 * τ) (γ₂ := fun _ ↦ t + x) (by fun_prop) continuousOn_const
      fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1], by linarith⟩
    exact eval_fubini_vOp_diff hq hx (by linarith) (-(1 / 2 : ℂ)) _ _ hc3
      (hc0.mono (Icc_subset_Icc hx (by linarith))) fun τ hτ ↦ by
        have hev := eval_diagEta_add hq (hx.trans hτ.1) (β := x) (a := 2 * τ - x) (b := t)
          (by linarith) (by linarith [hτ.2])
        rw [show 2 * τ - x + x = 2 * τ by ring, sub_self] at hev; exact hev
  have hwt_diag : wtT q x x =
      (-(1 / 2 : ℂ)) • ∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
    rw [wtT_def, sub_self, vtEta_zero_left, add_zero, vtXi_zero_left,
      show (x + x) / 2 = x by ring]
  rw [hsplit, hb1_eval, hb2_eval, h1_eval, h2_eval, h3_eval, hwt_diag, wtT_def, vtXi_def,
    vtEta_def, show ((t + x) - (t - x)) / 2 = x by ring]
  module

private lemma wtX_fubini_J1 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    (1 / 8 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..y,
        (qCLM q τ).comp (qCLM q ((t - y) / 2 + τ) - qCLM q ((t - y) / 2))) +
      (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..y,
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (t - y) (t - y + 2 * τ))) =
      (-(1 / 2 : ℂ)) • (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q (t - τ) (t + τ))) -
      (-(1 / 2 : ℂ)) • (∫ τ in (0 : ℝ)..x,
        (qCLM q τ).comp (vOp q (t - x) (t - x + 2 * τ))) := by
  have ht : 0 ≤ t := hx.trans hxt
  obtain ⟨_, _, hfub1⟩ := fubini_diag_step hq (R := 2 * t) (a := 0) (b := x) (u := 0) (v := x)
    (a₁ := -(1 / 2)) (b₁ := 1) (c₁ := t / 2) (a₂ := -(1 / 2)) (b₂ := 0) (c₂ := t / 2)
    (by positivity) (by norm_num) (by norm_num) hx hx (c := fun _ ↦ 0) (d := fun y ↦ y)
    (e := fun τ ↦ τ) (f := fun _ ↦ x) continuous_const continuous_id (fun _ _ ↦ le_rfl)
    (fun _ hy ↦ hy.2.le) (fun _ hy ↦ hy.1.le) (fun _ hτ ↦ hτ.2.le)
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨h4, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hτ.1.trans h1, h2, hτ.1, h1⟩⟩)
    (q₁ := fun p ↦ (t - p.1) / 2 + p.2) (q₂ := fun p ↦ (t - p.1) / 2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ t - p.1) (γ₂ := fun p ↦ t - p.1 + 2 * p.2)
    (by fun_prop) (by fun_prop) (fun p hp _ h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2, h2]⟩,
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.1.2], by linarith [hp.2.1], by linarith [hp.1.1, hp.2.2, h2]⟩⟩) (-(2 : ℂ))
  have hc1 := continuousOn_vOp_pair hq (R := 2 * t) (a := 0) (b := x)
    (γ₁ := fun τ ↦ t - τ) (γ₂ := fun τ ↦ t + τ) (by fun_prop) (by fun_prop) fun _ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1], by linarith [hτ.2]⟩
  have hc2 := continuousOn_vOp_pair hq (R := 2 * t) (a := 0) (b := x)
    (γ₁ := fun _ ↦ t - x) (γ₂ := fun τ ↦ t - x + 2 * τ) continuousOn_const (by fun_prop)
    fun _ hτ ↦ ⟨by linarith, by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [hfub1]
  exact eval_fubini_vOp_diff hq le_rfl hx (-(1 / 2 : ℂ)) _ _ hc1 hc2 fun τ hτ ↦ by
    have hev := eval_diagXi_sub hq hτ.1 (β := t) (a := τ) (b := x) (by linarith) hτ.2
    rw [show t - τ + 2 * τ = t + τ by ring] at hev; exact hev

private lemma wtX_fubini_J2 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    (1 / 8 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..((t - y) / 2),
        (qCLM q τ).comp (qCLM q ((t - y) / 2 - τ) - qCLM q ((t - y) / 2))) +
      (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..((t - y) / 2),
        (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (t - y - 2 * τ) (t - y))) =
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(t / 2), (qCLM q τ).comp (vOp q (t - 2 * τ) t)) -
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..((t - x) / 2),
        (qCLM q τ).comp (vOp q (t - x - 2 * τ) (t - x))) -
      (1 / 2 : ℂ) • (∫ τ in ((t - x) / 2)..(t / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
  have ht : 0 ≤ t := hx.trans hxt
  obtain ⟨_, _, hfub2⟩ := fubini_diag_step hq (R := 2 * t) (a := 0) (b := x) (u := 0)
    (v := t / 2) (a₁ := -(1 / 2)) (b₁ := -1) (c₁ := t / 2) (a₂ := -(1 / 2)) (b₂ := 0)
    (c₂ := t / 2) (by positivity) (by norm_num) (by norm_num) hx (by linarith)
    (c := fun _ ↦ 0) (d := fun y ↦ (t - y) / 2) (e := fun _ ↦ 0) (f := fun τ ↦ min x (t - 2 * τ))
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hy ↦ by linarith [hy.1])
    (fun _ hy ↦ by linarith [hy.2]) (fun _ hτ ↦ le_min hx (by linarith [hτ.2]))
    (fun τ hτ _ ↦ by
      simp only [lt_min_iff]
      exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hτ.1, by linarith⟩⟩)
    (q₁ := fun p ↦ (t - p.1) / 2 - p.2) (q₂ := fun p ↦ (t - p.1) / 2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ t - p.1 - 2 * p.2) (γ₂ := fun p ↦ t - p.1)
    (by fun_prop) (by fun_prop) (fun p hp _ _ ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith, by linarith [hp.1.1, hp.2.1]⟩, ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.1]⟩⟩) (2 : ℂ)
  have hc1 := continuousOn_vOp_pair hq (R := 2 * t) (a := 0) (b := t / 2)
    (γ₁ := fun τ ↦ t - 2 * τ) (γ₂ := fun _ ↦ t) (by fun_prop) continuousOn_const fun _ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1], by linarith⟩
  have hc2 : ContinuousOn
      (fun τ ↦ vOp q (t - min x (t - 2 * τ) - 2 * τ) (t - min x (t - 2 * τ)))
      (Icc 0 (t / 2)) :=
    continuousOn_vOp_pair hq (R := 2 * t) (by fun_prop) (by fun_prop) fun τ hτ ↦
      ⟨by linarith [min_le_right x (t - 2 * τ)], by linarith [hτ.1],
        by linarith [le_min hx (by linarith [hτ.2] : 0 ≤ t - 2 * τ)]⟩
  have hsp := integral_qCLM_comp_split hq le_rfl (by linarith : 0 ≤ (t - x) / 2)
    (by linarith : (t - x) / 2 ≤ t / 2)
    (fun τ ↦ vOp q (t - min x (t - 2 * τ) - 2 * τ) (t - min x (t - 2 * τ)))
    (fun τ ↦ vOp q (t - x - 2 * τ) (t - x)) (fun τ ↦ vOp q 0 (2 * τ)) hc2
    (fun τ hτ ↦ by rw [min_eq_left (by linarith [hτ.2])])
    (fun τ hτ ↦ by
      rw [min_eq_right (by linarith [hτ.1]), show t - (t - 2 * τ) = 2 * τ by ring, sub_self])
  have hev := eval_fubini_vOp_diff hq le_rfl (by linarith : 0 ≤ t / 2) (1 / 2 : ℂ) _ _ hc1 hc2
    fun τ hτ ↦ by
      have h0 := eval_diagEta_sub_neg hq hτ.1 (β := t) (a := 0) (b := min x (t - 2 * τ))
        (by linarith [min_le_right x (t - 2 * τ)]) (le_min hx (by linarith [hτ.2]))
      simpa only [sub_zero] using h0
  rw [hfub2, hev, hsp]; module

private lemma wtX_fubini_J3 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    (1 / 8 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in y..((y + t) / 2),
        (qCLM q τ).comp (qCLM q ((y + t) / 2) - qCLM q ((y + t) / 2 - τ))) +
      (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in y..((y + t) / 2),
        (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y + t - 2 * τ) (y + t))) =
      (-(1 / 2 : ℂ)) • (∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q (t - τ) (t + τ))) -
      (1 / 2 : ℂ) • (∫ τ in x..((t + x) / 2),
        (qCLM q τ).comp (vOp q (t + x - 2 * τ) (t + x))) +
      (1 / 2 : ℂ) • (∫ τ in (0 : ℝ)..(t / 2), (qCLM q τ).comp (vOp q (t - 2 * τ) t)) +
      (1 / 2 : ℂ) • (∫ τ in (t / 2)..((t + x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))) := by
  have ht : 0 ≤ t := hx.trans hxt
  obtain ⟨_, _, hfub3⟩ := fubini_diag_step hq (R := 2 * t) (a := 0) (b := x) (u := 0)
    (v := (t + x) / 2) (a₁ := 1 / 2) (b₁ := 0) (c₁ := t / 2) (a₂ := 1 / 2) (b₂ := -1)
    (c₂ := t / 2) (by positivity) (by norm_num) (by norm_num) hx (by linarith)
    (c := fun y ↦ y) (d := fun y ↦ (y + t) / 2) (e := fun τ ↦ max 0 (2 * τ - t))
    (f := fun τ ↦ min x τ) continuous_id (by fun_prop) (fun _ hy ↦ hy.1.le)
    (fun _ hy ↦ by linarith [hy.2]) (fun _ hy ↦ by linarith [hy.2])
    (fun _ hτ ↦ max_le (le_min hx hτ.1.le) (le_min (by linarith [hτ.2]) (by linarith [hτ.2])))
    (fun _ _ _ ↦ by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h3, h4, by linarith⟩⟩)
    (q₁ := fun p ↦ (p.1 + t) / 2) (q₂ := fun p ↦ (p.1 + t) / 2 - p.2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ p.1 + t - 2 * p.2) (γ₂ := fun p ↦ p.1 + t)
    (by fun_prop) (by fun_prop) (fun p hp _ h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith, by linarith [hp.1.2, hp.2.1]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.2]⟩⟩) (-(2 : ℂ))
  have hc_top : ContinuousOn
      (fun τ ↦ vOp q (min x τ + t - 2 * τ) (min x τ + t)) (Icc 0 ((t + x) / 2)) :=
    continuousOn_vOp_pair hq (R := 2 * t) (by fun_prop) (by fun_prop) fun τ hτ ↦ by
      have hm : 2 * τ - t ≤ min x τ := le_min (by linarith [hτ.2]) (by linarith [hτ.2])
      exact ⟨by dsimp; linarith, by dsimp; linarith [hτ.1],
        by dsimp; linarith [min_le_left x τ]⟩
  have hc_bot : ContinuousOn
      (fun τ ↦ vOp q (max 0 (2 * τ - t) + t - 2 * τ) (max 0 (2 * τ - t) + t))
      (Icc 0 ((t + x) / 2)) :=
    continuousOn_vOp_pair hq (R := 2 * t) (by fun_prop) (by fun_prop) fun τ hτ ↦
      ⟨by dsimp; linarith [le_max_right 0 (2 * τ - t)], by dsimp; linarith [hτ.1],
        by dsimp; linarith [max_le hx (by linarith [hτ.2] : 2 * τ - t ≤ x)]⟩
  have hsp_top := integral_qCLM_comp_split hq le_rfl hx (by linarith : x ≤ (t + x) / 2)
    (fun τ ↦ vOp q (min x τ + t - 2 * τ) (min x τ + t))
    (fun τ ↦ vOp q (t - τ) (t + τ)) (fun τ ↦ vOp q (t + x - 2 * τ) (t + x)) hc_top
    (fun τ hτ ↦ by rw [min_eq_right hτ.2, show τ + t - 2 * τ = t - τ by ring, add_comm τ t])
    (fun τ hτ ↦ by
      rw [min_eq_left hτ.1, show x + t - 2 * τ = t + x - 2 * τ by ring, add_comm x t])
  have hsp_bot := integral_qCLM_comp_split hq le_rfl (by linarith : 0 ≤ t / 2)
    (by linarith : t / 2 ≤ (t + x) / 2)
    (fun τ ↦ vOp q (max 0 (2 * τ - t) + t - 2 * τ) (max 0 (2 * τ - t) + t))
    (fun τ ↦ vOp q (t - 2 * τ) t) (fun τ ↦ vOp q 0 (2 * τ)) hc_bot
    (fun τ hτ ↦ by rw [max_eq_left (by linarith [hτ.2]), zero_add])
    (fun τ hτ ↦ by
      rw [max_eq_right (by linarith [hτ.1]), show 2 * τ - t + t = 2 * τ by ring, sub_self])
  have hev := eval_fubini_vOp_diff hq le_rfl (by linarith : 0 ≤ (t + x) / 2)
    (-(1 / 2 : ℂ)) _ _ hc_top hc_bot fun τ hτ ↦ eval_diagEta_add hq hτ.1 (β := t)
      (by linarith [le_max_right (0 : ℝ) (2 * τ - t)])
      (max_le (le_min hx hτ.1) (le_min (by linarith [hτ.2]) (by linarith [hτ.2])))
  rw [hfub3, hev, hsp_top, hsp_bot]; module

/-- Physical-coordinate Fubini--FTC identity
$\tilde w_x(x, t) - \tilde w_x(0, t) = \int_0^x \tilde w_{xx}(y, t)\,dy$ for $0 \le x \le t$. -/
theorem wtX_sub_zero_left_eq_integral_wtXX {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wtX q x t - wtX q 0 t = ∫ y in (0 : ℝ)..x, wtXX q y t := by
  have ht : 0 ≤ t := hx.trans hxt
  have hb0_int : IntervalIntegrable (fun y ↦ (qCLM q y).comp (wOp q y t)) volume 0 x :=
    integrable_qCLM_comp_vOp_piecewise hq le_rfl hx
      ((continuousOn_wOp hq t).comp (f := fun y : ℝ ↦ (y, t)) (by fun_prop)
        fun _ hy ↦ ⟨hy.1, hy.2.trans hxt, le_rfl⟩)
  have hb1_int := (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * t) hx (α := -(1 / 2))
    (c := t / 2) (γ₁ := fun _ ↦ 0) (γ₂ := fun y ↦ t - y) (by norm_num)
    (fun _ hy ↦ by linarith [hy.2]) continuousOn_const (by fun_prop)
    fun _ hy ↦ ⟨le_rfl, by linarith [hy.2], by linarith [hy.1]⟩).congr fun y _ ↦ by
      rw [show -(1 / 2 : ℝ) * y + t / 2 = (t - y) / 2 by ring]
  have hb2_int := (intervalIntegrable_quarter_qCLM_vOp hq (R := 2 * t) hx (α := 1 / 2)
    (c := t / 2) (γ₁ := fun _ ↦ 0) (γ₂ := fun y ↦ y + t) (by norm_num)
    (fun _ hy ↦ by linarith [hy.1]) continuousOn_const (by fun_prop)
    fun _ hy ↦ ⟨le_rfl, by linarith [hy.1], by linarith [hy.2]⟩).congr fun y _ ↦ by
      rw [show (1 / 2 : ℝ) * y + t / 2 = (y + t) / 2 by ring]
  obtain ⟨hQ₁, hH₁, _⟩ := fubini_diag_step hq (R := 2 * t) (a := 0) (b := x) (u := 0) (v := x)
    (a₁ := -(1 / 2)) (b₁ := 1) (c₁ := t / 2) (a₂ := -(1 / 2)) (b₂ := 0) (c₂ := t / 2)
    (by positivity) (by norm_num) (by norm_num) hx hx (c := fun _ ↦ 0) (d := fun y ↦ y)
    (e := fun τ ↦ τ) (f := fun _ ↦ x) continuous_const continuous_id (fun _ _ ↦ le_rfl)
    (fun _ hy ↦ hy.2.le) (fun _ hy ↦ hy.1.le) (fun _ hτ ↦ hτ.2.le)
    (fun τ hτ _ ↦ ⟨fun ⟨_, h2, _, h4⟩ ↦ ⟨h4, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hτ.1.trans h1, h2, hτ.1, h1⟩⟩)
    (q₁ := fun p ↦ (t - p.1) / 2 + p.2) (q₂ := fun p ↦ (t - p.1) / 2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ t - p.1) (γ₂ := fun p ↦ t - p.1 + 2 * p.2)
    (by fun_prop) (by fun_prop) (fun p hp _ h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2, h2]⟩,
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.1.2], by linarith [hp.2.1], by linarith [hp.1.1, hp.2.2, h2]⟩⟩) (-(2 : ℂ))
  obtain ⟨hQ₂, hH₂, _⟩ := fubini_diag_step hq (R := 2 * t) (a := 0) (b := x) (u := 0)
    (v := t / 2) (a₁ := -(1 / 2)) (b₁ := -1) (c₁ := t / 2) (a₂ := -(1 / 2)) (b₂ := 0)
    (c₂ := t / 2) (by positivity) (by norm_num) (by norm_num) hx (by linarith)
    (c := fun _ ↦ 0) (d := fun y ↦ (t - y) / 2) (e := fun _ ↦ 0) (f := fun τ ↦ min x (t - 2 * τ))
    continuous_const (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ hy ↦ by linarith [hy.1])
    (fun _ hy ↦ by linarith [hy.2]) (fun _ hτ ↦ le_min hx (by linarith [hτ.2]))
    (fun τ hτ _ ↦ by
      simp only [lt_min_iff]
      exact ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hτ.1, by linarith⟩⟩)
    (q₁ := fun p ↦ (t - p.1) / 2 - p.2) (q₂ := fun p ↦ (t - p.1) / 2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ t - p.1 - 2 * p.2) (γ₂ := fun p ↦ t - p.1)
    (by fun_prop) (by fun_prop) (fun p hp _ _ ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith, by linarith [hp.1.1, hp.2.1]⟩, ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.1]⟩⟩) (2 : ℂ)
  obtain ⟨hQ₃, hH₃, _⟩ := fubini_diag_step hq (R := 2 * t) (a := 0) (b := x) (u := 0)
    (v := (t + x) / 2) (a₁ := 1 / 2) (b₁ := 0) (c₁ := t / 2) (a₂ := 1 / 2) (b₂ := -1)
    (c₂ := t / 2) (by positivity) (by norm_num) (by norm_num) hx (by linarith)
    (c := fun y ↦ y) (d := fun y ↦ (y + t) / 2) (e := fun τ ↦ max 0 (2 * τ - t))
    (f := fun τ ↦ min x τ) continuous_id (by fun_prop) (fun _ hy ↦ hy.1.le)
    (fun _ hy ↦ by linarith [hy.2]) (fun _ hy ↦ by linarith [hy.2])
    (fun _ hτ ↦ max_le (le_min hx hτ.1.le) (le_min (by linarith [hτ.2]) (by linarith [hτ.2])))
    (fun _ _ _ ↦ by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h3, h4, by linarith⟩⟩)
    (q₁ := fun p ↦ (p.1 + t) / 2) (q₂ := fun p ↦ (p.1 + t) / 2 - p.2) (fun _ ↦ by ring)
    (fun _ ↦ by ring) (γ₁ := fun p ↦ p.1 + t - 2 * p.2) (γ₂ := fun p ↦ p.1 + t)
    (by fun_prop) (by fun_prop) (fun p hp _ h2 ↦ ⟨⟨hp.2.1, by linarith [hp.2.2]⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith, by linarith [hp.1.2, hp.2.1]⟩,
      ⟨by linarith, by linarith [hp.2.1], by linarith [hp.1.2]⟩⟩) (-(2 : ℂ))
  have hsplit : ∫ y in (0 : ℝ)..x, wtXX q y t =
      (∫ y in (0 : ℝ)..x, (qCLM q y).comp (wOp q y t)) +
      (∫ y in (0 : ℝ)..x, (1 / 4 : ℂ) • (qCLM q ((t - y) / 2)).comp (vOp q 0 (t - y))) -
      (∫ y in (0 : ℝ)..x, (1 / 4 : ℂ) • (qCLM q ((y + t) / 2)).comp (vOp q 0 (y + t))) +
      ((1 / 8 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..y,
          (qCLM q τ).comp (qCLM q ((t - y) / 2 + τ) - qCLM q ((t - y) / 2))) +
        (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..y,
          (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (t - y) (t - y + 2 * τ)))) +
      ((1 / 8 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..((t - y) / 2),
          (qCLM q τ).comp (qCLM q ((t - y) / 2 - τ) - qCLM q ((t - y) / 2))) +
        (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..((t - y) / 2),
          (qCLM q τ).comp ((2 : ℂ) • vtSumChar q (t - y - 2 * τ) (t - y)))) +
      ((1 / 8 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in y..((y + t) / 2),
          (qCLM q τ).comp (qCLM q ((y + t) / 2) - qCLM q ((y + t) / 2 - τ))) +
        (1 / 4 : ℂ) • (∫ y in (0 : ℝ)..x, ∫ τ in y..((y + t) / 2),
          (qCLM q τ).comp (-(2 : ℂ) • vtSumChar q (y + t - 2 * τ) (y + t)))) := by
    let hQ₁s := intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQ₁
    let hH₁s := intervalIntegrable_smul_opMat (1 / 4 : ℂ) hH₁
    let hQ₂s := intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQ₂
    let hH₂s := intervalIntegrable_smul_opMat (1 / 4 : ℂ) hH₂
    let hQ₃s := intervalIntegrable_smul_opMat (1 / 8 : ℂ) hQ₃
    let hH₃s := intervalIntegrable_smul_opMat (1 / 4 : ℂ) hH₃
    simp_rw [wtXX_def, wtTT_split, show ∀ y : ℝ, t + y = y + t from add_comm t]
    rw [intervalIntegral.integral_add
        (((((((hb1_int.sub hb2_int).add hQ₁s).add hH₁s).add hQ₂s).add hH₂s).add hQ₃s).add hH₃s)
        hb0_int,
      integral_split8 hb1_int hb2_int hQ₁s hH₁s hQ₂s hH₂s hQ₃s hH₃s]
    simp_rw [intervalIntegral.integral_smul]; abel
  have hb1_eval : (∫ y in (0 : ℝ)..x, (1 / 4 : ℂ) • (qCLM q ((t - y) / 2)).comp (vOp q 0 (t - y))) =
      (1 / 2 : ℂ) • ∫ τ in ((t - x) / 2)..(t / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
    have h0 := bdry_integral_vOp_zero_sub (q := q) 0 x t; rw [sub_zero] at h0; exact h0
  have hb2_eval : (∫ y in (0 : ℝ)..x, (1 / 4 : ℂ) • (qCLM q ((y + t) / 2)).comp (vOp q 0 (y + t))) =
      (1 / 2 : ℂ) • ∫ τ in (t / 2)..((t + x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ)) := by
    have h0 := bdry_integral_vOp_zero_add (q := q) 0 x t
    rw [zero_add, add_comm x t] at h0; exact h0
  have hwt0 : wtX q 0 t =
      -(∫ τ in (0 : ℝ)..(t / 2), (qCLM q τ).comp (vOp q (t - 2 * τ) t)) := by
    rw [wtX_zero_left, vtXi_def, sub_self, zero_div, intervalIntegral.integral_same]; module
  rw [hsplit, hb1_eval, hb2_eval, wtX_fubini_J1 hq hx hxt, wtX_fubini_J2 hq hx hxt,
    wtX_fubini_J3 hq hx hxt, hwt0, wtX_def, vtXi_def, vtEta_def,
    show ((t + x) - (t - x)) / 2 = x by ring]
  simp_rw [wOp_def]
  set I₀ := ∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q (t - τ) (t + τ))
  set I₁ := ∫ τ in ((t - x) / 2)..(t / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))
  set I₂ := ∫ τ in (t / 2)..((t + x) / 2), (qCLM q τ).comp (vOp q 0 (2 * τ))
  set I₃ := ∫ τ in (0 : ℝ)..x, (qCLM q τ).comp (vOp q (t - x) (t - x + 2 * τ))
  set I₄ := ∫ τ in (0 : ℝ)..(t / 2), (qCLM q τ).comp (vOp q (t - 2 * τ) t)
  set I₅ := ∫ τ in (0 : ℝ)..((t - x) / 2), (qCLM q τ).comp (vOp q (t - x - 2 * τ) (t - x))
  set I₆ := ∫ τ in x..((t + x) / 2), (qCLM q τ).comp (vOp q (t + x - 2 * τ) (t + x))
  module

/-- Physical-coordinate Fubini--FTC identity
$\tilde w_x(t, t) - \tilde w_x(x, t) = \int_x^t \tilde w_{xx}(y, t)\,dy$ for $0 \le x \le t$. -/
theorem wtX_sub_diag_eq_integral_wtXX {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    wtX q t t - wtX q x t = ∫ y in x..t, wtXX q y t := by
  have ht : 0 ≤ t := hx.trans hxt
  have hi := integrableOn_wtXX_x hq ht
  have hi1 : IntervalIntegrable (fun y ↦ wtXX q y t) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (hi.mono_set (Icc_subset_Icc_right hxt))
  have hi2 : IntervalIntegrable (fun y ↦ wtXX q y t) volume x t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxt).mpr (hi.mono_set (Icc_subset_Icc_left hx))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have h0t := wtX_sub_zero_left_eq_integral_wtXX hq ht le_rfl
  have h0x := wtX_sub_zero_left_eq_integral_wtXX hq hx hxt
  calc wtX q t t - wtX q x t
      = (wtX q t t - wtX q 0 t) - (wtX q x t - wtX q 0 t) := by abel
    _ = ∫ y in x..t, wtXX q y t := by rw [h0t, h0x, ← hadd]; abel

/-- Almost-everywhere classical second time derivative
$\partial_t \tilde w_t(x, t) = \tilde w_{tt}(x, t)$ for $x \ge 0$ and a.e. $t > x$. -/
theorem ae_hasDerivAt_wtT_t {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ t ∂volume.restrict (Ioi x),
      HasDerivAt (fun s ↦ wtT q x s) (wtTT q x t) t ∧
      HasDerivAt (deriv (wtOp q x)) (wtTT q x t) t := by
  have h_each : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Ioo x (x + (k + 1 : ℕ)) →
      HasDerivAt (fun s ↦ wtT q x s) (wtTT q x t) t := by
    intro k
    have hle : x ≤ x + (k + 1 : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hint : IntervalIntegrable (fun s ↦ wtTT q x s) volume x (x + (k + 1 : ℕ)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (integrableOn_wtTT_t hq hx hle)
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht hmem
    have hmem_u : t ∈ uIcc x (x + (k + 1 : ℕ)) := by
      rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hmem
    refine ((ht hmem_u x left_mem_uIcc).const_add (wtT q x x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hmem.1] with s hs
    rw [← wtT_sub_diag_eq_integral_wtTT hq hx (le_of_lt hs)]; abel
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr h_each] with t ht hmem
  obtain ⟨k, hk⟩ := exists_nat_gt (t - x)
  have hd : HasDerivAt (fun s ↦ wtT q x s) (wtTT q x t) t := ht k ⟨hmem, by push_cast; linarith⟩
  refine ⟨hd, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds hmem] with s hs
  exact (hasDerivAt_wtOp_t hq hx hs).deriv

/-- Almost-everywhere classical second spatial derivative
$\partial_x \tilde w_x(x, t) = \tilde w_{xx}(x, t)$ for $t > 0$ and a.e. $x \in (0, t)$. -/
theorem ae_hasDerivAt_wtX_x {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 t),
      HasDerivAt (fun y ↦ wtX q y t) (wtXX q x t) x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ wtOp q z t) y) (wtXX q x t) x := by
  have hint : IntervalIntegrable (fun y ↦ wtXX q y t) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr (integrableOn_wtXX_x hq ht.le)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hint.ae_hasDerivAt_integral] with x hx hmem
  have hmem_u : x ∈ uIcc 0 t := by rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hmem
  have hd : HasDerivAt (fun y ↦ wtX q y t) (wtXX q x t) x := by
    refine ((hx hmem_u 0 left_mem_uIcc).const_add (wtX q 0 t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
    rw [← wtX_sub_zero_left_eq_integral_wtXX hq hy.1.le hy.2.le]; abel
  refine ⟨hd, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
  exact (hasDerivAt_wtOp_x hq hy.1 hy.2).deriv

end Papers.arxiv_2503_09397
