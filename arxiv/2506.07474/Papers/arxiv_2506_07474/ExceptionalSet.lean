module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2506_07474.NegOneSqLSeries
public import Papers.arxiv_2506_07474.NegOneSqSupport

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.IkeharaDelange
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Support Asymptotics of $s_q$ and Negligibility of the Totient Discrepancy Set

This module establishes the asymptotic counting formula for $A(x) = |\{1 \le q \le x \mid s_q
\neq 0\}|$ (Proposition 2.2) and the negligibility of the exceptional set
$E(x) = \{1 \le q \le x \mid |\omega(n_q) - \omega(\varphi(q))| > 1\}$ (Proposition 2.3) from
Section 2 of Sudhir Pujahari and Punya Plaban Satpathy, *"Erdős-Kac type theorem for the number of
scattering geodesics on modular surface"* (`arXiv:2506.07474`):

* analytic continuation of $(s - 1)^{1/2} F(s)$ across $\Re(s) = 1$ using the Euler-product
  factorization of $F(s)^2$ (`NegOneSqLSeries.negOneSqLSeries_sq_eq`), nonvanishing of
  $\zeta(s)$ and $L(s, \chi)$ on $\Re(s) \ge 1$, and the removable singularity of
  $(s - 1)\zeta(s)$ at $s = 1$;
* evaluation of the Mellin/Laplace integral $\int_0^\infty A(e^T) e^{-sT}\,dT = F(s)/s$ for
  $\Re(s) > 1$ and application of `LaplaceTransform.ikehara_delange_monotoneOn_halfPlane` at
  $a = 1$, $l = -1/2$ to obtain $A(x) \sim \alpha x / \sqrt{\log x}$ (`prop_sqes`,
  `tendsto_negOneSqSupportCount_div`, `tendsto_negOneSqSupportCount_div_id`);
* deduction of $|E(x)| = o(x)$ from $|E(x)| \le A(x)$ (`prop_exset`,
  `tendsto_card_totientDiscrepancySet_div`).

## Main declarations

- `Papers.arxiv_2506_07474.prop_sqes`,
  `Papers.arxiv_2506_07474.tendsto_negOneSqSupportCount_div`,
  `Papers.arxiv_2506_07474.tendsto_negOneSqSupportCount_div_id`
- `Papers.arxiv_2506_07474.prop_exset`,
  `Papers.arxiv_2506_07474.tendsto_card_totientDiscrepancySet_div`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Section 2 (lines 359–439):
- Proposition 2.2 (`\label{sqes}`, lines 359–423): `prop_sqes`,
  `tendsto_negOneSqSupportCount_div`, `tendsto_negOneSqSupportCount_div_id`.
- Proposition 2.3 (`\label{Exset}`, lines 426–439): `prop_exset`,
  `tendsto_card_totientDiscrepancySet_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07474

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Analytic Continuation of $(s - 1)^{1/2} F(s)$ to $\Re(s) \ge 1$ -/

private noncomputable def zetaShift (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

private lemma zetaShift_one : zetaShift 1 = 1 := by
  simp [zetaShift]

private lemma zetaShift_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaShift s = (s - 1) * riemannZeta s := by
  simp [zetaShift, hs]

private lemma zetaShift_analyticAt (s : ℂ) : AnalyticAt ℂ zetaShift s := by
  by_cases hs : s = 1
  · subst hs
    have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ zetaShift z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have heq : (fun w : ℂ ↦ (w - 1) * riemannZeta w) =ᶠ[𝓝 z] zetaShift := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact (zetaShift_of_ne_one hw).symm
      exact ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq heq.symm
    have hc : ContinuousAt zetaShift 1 := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, zetaShift_one]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (zetaShift_of_ne_one hw).symm
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc
  · have heq : (fun w : ℂ ↦ (w - 1) * riemannZeta w) =ᶠ[𝓝 s] zetaShift := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      exact (zetaShift_of_ne_one hw).symm
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ (w - 1) * riemannZeta w) {w : ℂ | w ≠ 1} :=
      fun w hw ↦ ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hw)).differentiableWithinAt
    exact (hdiff.analyticAt (isOpen_ne.mem_nhds hs)).congr heq

private lemma zetaShift_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : zetaShift s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, zetaShift_one]
    exact one_ne_zero
  · rw [zetaShift_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

private noncomputable def negOneSqProductH (s : ℂ) : ℂ :=
  zetaShift s * (1 + (2 : ℂ) ^ (-s)) * DirichletCharacter.LFunction modFourChar s *
    oneModFourZetaTwoFactor s / riemannZeta (2 * s)

private lemma negOneSqProductH_analyticOnNhd :
    AnalyticOnNhd ℂ negOneSqProductH {s : ℂ | 1 / 2 < s.re} := by
  have h2pow : ∀ s : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ 1 + (2 : ℂ) ^ (-w)) s := fun s ↦
    analyticAt_const.add
      ((differentiable_id.neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).analyticAt s)
  have hL : ∀ s : ℂ, AnalyticAt ℂ (DirichletCharacter.LFunction modFourChar) s := fun s ↦
    (DirichletCharacter.differentiable_LFunction modFourChar_ne_one).analyticAt s
  have hζ2_anal : AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta (2 * s)) {s : ℂ | 1 / 2 < s.re} := by
    rw [Complex.analyticOnNhd_iff_differentiableOn
      (isOpen_lt continuous_const Complex.continuous_re)]
    intro s hs
    have h2s_ne : 2 * s ≠ 1 := by
      intro h0
      have := congr_arg Complex.re h0
      simp at this
      linarith [show 1 / 2 < s.re from hs]
    exact ((differentiableAt_riemannZeta h2s_ne).comp s
      (differentiableAt_id.const_mul 2)).differentiableWithinAt
  intro s hs
  have h2s_gt : 1 < (2 * s).re := by simp; linarith [show 1 / 2 < s.re from hs]
  have hζ2_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s_gt
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦
      zetaShift w * (1 + (2 : ℂ) ^ (-w)) * DirichletCharacter.LFunction modFourChar w *
        oneModFourZetaTwoFactor w) s :=
    (((zetaShift_analyticAt s).mul (h2pow s)).mul (hL s)).mul
      (analyticOnNhd_oneModFourZetaTwoFactor s hs)
  exact hnum.div (hζ2_anal s hs) hζ2_ne

private lemma one_add_two_neg_cpow_ne_zero {s : ℂ} (hs : 0 < s.re) :
    1 + (2 : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have heq : (2 : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h0)
  have hre : (-s).re ≠ 0 := by simp; linarith
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
    simpa [Complex.neg_re] using Complex.norm_natCast_cpow_of_re_ne_zero 2 hre
  have hlt : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [heq, norm_neg, norm_one] at hnorm
  linarith

private lemma negOneSqProductH_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : negOneSqProductH s ≠ 0 := by
  have hs_pos : 0 < s.re := by linarith
  have hhalf : 1 / 2 < s.re := by linarith
  have h2s : 1 < (2 * s).re := by simp; linarith
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (zetaShift_ne_zero hs) (one_add_two_neg_cpow_ne_zero hs_pos))
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re modFourChar
      (Or.inl modFourChar_ne_one) hs))
    (oneModFourZetaTwoFactor_ne_zero hhalf))
    (riemannZeta_ne_zero_of_one_lt_re h2s)

private lemma negOneSqProductH_one :
    negOneSqProductH 1 =
      (((9 / (4 * Real.pi)) *
        ∏' p : Nat.Primes,
          if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 : ℝ) : ℂ) := by
  rw [negOneSqProductH, zetaShift_one, one_mul, show -(1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num,
    Complex.cpow_intCast, zpow_neg_one, LFunction_modFourChar_one, oneModFourZetaTwoFactor_one_eq,
    show (2 : ℂ) * 1 = 2 by norm_num, riemannZeta_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private noncomputable def negOneSqHalfSingularity (s : ℂ) : ℂ :=
  (s - 1) ^ (1 / 2 : ℂ) * negOneSqLSeries s

private lemma negOneSqLSeries_analyticOnNhd :
    AnalyticOnNhd ℂ negOneSqLSeries {s : ℂ | 1 < s.re} := by
  have hab : LSeries.abscissaOfAbsConv (fun q ↦ (negOneSqIndicator q : ℂ)) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (negOneSqIndicator_nonneg n)]
      exact negOneSqIndicator_le_one n⟩
  intro s hs
  have hlt : LSeries.abscissaOfAbsConv (fun q ↦ (negOneSqIndicator q : ℂ)) < s.re :=
    lt_of_le_of_lt hab (by exact_mod_cast hs)
  exact (LSeries_analyticOnNhd _ s hlt).congr
    (Filter.Eventually.of_forall fun w ↦ (negOneSqLSeries_def w).symm)

private lemma negOneSqHalfSingularity_analyticOnNhd :
    AnalyticOnNhd ℂ negOneSqHalfSingularity {s : ℂ | 1 < s.re} := by
  have hcpow : AnalyticOnNhd ℂ (fun s : ℂ ↦ (s - 1) ^ (1 / 2 : ℂ)) {s : ℂ | 1 < s.re} := by
    rw [Complex.analyticOnNhd_iff_differentiableOn
      (isOpen_lt continuous_const Complex.continuous_re)]
    refine (differentiable_id.sub_const 1).differentiableOn.cpow_const fun s hs ↦ ?_
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [show 1 < s.re from hs]))
  exact fun s hs ↦ (hcpow s hs).mul (negOneSqLSeries_analyticOnNhd s hs)

private lemma negOneSqHalfSingularity_sq {s : ℂ} (hs : 1 < s.re) :
    negOneSqHalfSingularity s ^ 2 = negOneSqProductH s := by
  have hs1 : s ≠ 1 := by
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    linarith
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpow2 : ((s - 1) ^ (1 / 2 : ℂ)) ^ 2 = s - 1 := by
    rw [sq, ← Complex.cpow_add _ _ hsub_ne]
    norm_num
  rw [negOneSqHalfSingularity, mul_pow, hpow2, negOneSqLSeries_sq_eq hs, negOneSqProductH,
    zetaShift_of_ne_one hs1]
  ring

private lemma exists_local_analytic_sqrt_matching {z : ℂ} (hz : z.re = 1) :
    ∃ (r : ℝ) (g : ℂ → ℂ),
      0 < r ∧
      AnalyticOnNhd ℂ g (Metric.ball z r) ∧
      Set.EqOn g negOneSqHalfSingularity (Metric.ball z r ∩ {w : ℂ | 1 < w.re}) ∧
      ∀ w ∈ Metric.ball z r, g w ^ 2 = negOneSqProductH w := by
  have hz_half : 1 / 2 < z.re := by linarith
  have hHz_ne : negOneSqProductH z ≠ 0 := negOneSqProductH_ne_zero (by linarith)
  have hcont : ContinuousAt (fun w : ℂ ↦ negOneSqProductH w / negOneSqProductH z) z :=
    (negOneSqProductH_analyticOnNhd z hz_half).continuousAt.div_const _
  have h1 : negOneSqProductH z / negOneSqProductH z ∈ Complex.slitPlane := by
    rw [div_self hHz_ne]
    exact Complex.one_mem_slitPlane
  have hnhds : {w : ℂ | negOneSqProductH w / negOneSqProductH z ∈ Complex.slitPlane} ∈ 𝓝 z :=
    hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := min r₀ (1 / 4)
  have hr_pos : 0 < r := lt_min hr₀_pos (by norm_num)
  have hr_le0 : r ≤ r₀ := min_le_left _ _
  have hr_le4 : r ≤ 1 / 4 := min_le_right _ _
  have hball_half : ∀ w ∈ Metric.ball z r, 1 / 2 < w.re := by
    intro w hw
    have hdist : |w.re - z.re| < r := by
      have h1' : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      exact lt_of_le_of_lt h1' hw
    rw [abs_sub_lt_iff] at hdist
    linarith
  have hball_slit : ∀ w ∈ Metric.ball z r,
      negOneSqProductH w / negOneSqProductH z ∈ Complex.slitPlane :=
    fun w hw ↦ hr₀ (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) hr_le0))
  let g₀ : ℂ → ℂ := fun w ↦
    (negOneSqProductH z) ^ (1 / 2 : ℂ) * (negOneSqProductH w / negOneSqProductH z) ^ (1 / 2 : ℂ)
  have hg₀_anal : AnalyticOnNhd ℂ g₀ (Metric.ball z r) := by
    rw [Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball]
    have hH_diff : DifferentiableOn ℂ negOneSqProductH (Metric.ball z r) := fun w hw ↦
      (negOneSqProductH_analyticOnNhd w (hball_half w hw)).differentiableAt.differentiableWithinAt
    exact ((hH_diff.div_const _).cpow_const hball_slit).const_mul _
  have hg₀_sq : ∀ w ∈ Metric.ball z r, g₀ w ^ 2 = negOneSqProductH w := by
    intro w hw
    have hdiv_ne : negOneSqProductH w / negOneSqProductH z ≠ 0 :=
      Complex.slitPlane_ne_zero (hball_slit w hw)
    have h1' : ((negOneSqProductH z) ^ (1 / 2 : ℂ)) ^ 2 = negOneSqProductH z := by
      rw [sq, ← Complex.cpow_add _ _ hHz_ne]
      norm_num
    have h2' : ((negOneSqProductH w / negOneSqProductH z) ^ (1 / 2 : ℂ)) ^ 2 =
        negOneSqProductH w / negOneSqProductH z := by
      rw [sq, ← Complex.cpow_add _ _ hdiv_ne]
      norm_num
    dsimp only [g₀]
    rw [mul_pow, h1', h2', mul_div_cancel₀ _ hHz_ne]
  let V : Set ℂ := Metric.ball z r ∩ {w : ℂ | 1 < w.re}
  have hV_conv : Convex ℝ V := by
    refine (convex_ball z r).inter fun x hx y hy a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · have h1 : a < a * x.re := lt_mul_of_one_lt_right ha_pos hx
      have h2 : b ≤ b * y.re := le_mul_of_one_le_right hb hy.le
      linarith
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
  have hprod : ∀ w ∈ V, (g₀ w - negOneSqHalfSingularity w) *
      (g₀ w + negOneSqHalfSingularity w) = 0 := by
    intro w hw
    have h1' := hg₀_sq w hw.1
    have h2' := negOneSqHalfSingularity_sq hw.2
    linear_combination h1' - h2'
  have hf_anal_V : AnalyticOnNhd ℂ negOneSqHalfSingularity V :=
    negOneSqHalfSingularity_analyticOnNhd.mono fun _ hw ↦ hw.2
  have hg₀_anal_V : AnalyticOnNhd ℂ g₀ V :=
    hg₀_anal.mono fun _ hw ↦ hw.1
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      (hg₀_anal_V.sub hf_anal_V) (hg₀_anal_V.add hf_anal_V) hprod hV_conv.isPreconnected with
    hplus | hminus
  · refine ⟨r, g₀, hr_pos, hg₀_anal, fun w hw ↦ sub_eq_zero.mp (hplus w hw), hg₀_sq⟩
  · refine ⟨r, -g₀, hr_pos, hg₀_anal.neg, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hmw : g₀ w + negOneSqHalfSingularity w = 0 := hminus w hw
      exact (eq_neg_of_add_eq_zero_right hmw).symm
    · simpa [Pi.neg_apply, neg_sq] using hg₀_sq w hw

private lemma local_sqrt_eq_on_overlap
    {z₁ z₂ : ℂ} (hz₁ : z₁.re = 1) (hz₂ : z₂.re = 1)
    {r₁ r₂ : ℝ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : AnalyticOnNhd ℂ g₁ (Metric.ball z₁ r₁))
    (hg₂ : AnalyticOnNhd ℂ g₂ (Metric.ball z₂ r₂))
    (hm₁ : Set.EqOn g₁ negOneSqHalfSingularity (Metric.ball z₁ r₁ ∩ {w : ℂ | 1 < w.re}))
    (hm₂ : Set.EqOn g₂ negOneSqHalfSingularity (Metric.ball z₂ r₂ ∩ {w : ℂ | 1 < w.re}))
    {w : ℂ} (hw : w ∈ Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂) :
    g₁ w = g₂ w := by
  let U : Set ℂ := Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hU_conv : Convex ℝ U := (convex_ball z₁ r₁).inter (convex_ball z₂ r₂)
  let w' : ℂ := ⟨max w.re (2 - w.re), w.im⟩
  have hw'_ge : 1 ≤ w'.re := by
    dsimp only [w']
    rcases le_total w.re 1 with h | h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left h
  have hre_sq : (w'.re - 1) ^ 2 = (w.re - 1) ^ 2 := by
    dsimp only [w']
    rcases le_total w.re 1 with h | h
    · have : max w.re (2 - w.re) = 2 - w.re := max_eq_right (by linarith)
      rw [this]
      ring
    · have : max w.re (2 - w.re) = w.re := max_eq_left (by linarith)
      rw [this]
  have hw'_ball : ∀ {z : ℂ} {r : ℝ}, z.re = 1 → w ∈ Metric.ball z r → w' ∈ Metric.ball z r := by
    intro z r hz hwz
    rw [Metric.mem_ball, Complex.dist_eq] at hwz ⊢
    have hnsq : Complex.normSq (w' - z) = Complex.normSq (w - z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hz]
      have him : w'.im = w.im := rfl
      rw [him]
      linear_combination hre_sq
    have hnorm : ‖w' - z‖ = ‖w - z‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      congr 1
      simpa [Complex.normSq_apply, sq] using hnsq
    linarith
  have hw'U : w' ∈ U := ⟨hw'_ball hz₁ hw.1, hw'_ball hz₂ hw.2⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hU_open w' hw'U
  let w₀ : ℂ := w' + ((δ / 2 : ℝ) : ℂ)
  have hw₀U : w₀ ∈ U := hδ (by
    rw [Metric.mem_ball, Complex.dist_eq, show w₀ - w' = ((δ / 2 : ℝ) : ℂ) by dsimp [w₀]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have hw₀_re : 1 < w₀.re := by
    dsimp only [w₀]
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hV_open : IsOpen (U ∩ {u : ℂ | 1 < u.re}) :=
    hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hfg : g₁ =ᶠ[𝓝 w₀] g₂ := by
    filter_upwards [hV_open.mem_nhds ⟨hw₀U, hw₀_re⟩] with u hu
    exact (hm₁ ⟨hu.1.1, hu.2⟩).trans (hm₂ ⟨hu.1.2, hu.2⟩).symm
  exact (hg₁.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg₂.mono Set.inter_subset_right) hU_conv.isPreconnected hw₀U hfg hw

private lemma exists_analytic_halfPlane_extension :
    ∃ sqH : ℂ → ℂ,
      AnalyticOnNhd ℂ sqH {s : ℂ | 1 ≤ s.re} ∧
      (∀ s : ℂ, 1 < s.re → sqH s = negOneSqHalfSingularity s) ∧
      sqH 1 = ((Real.sqrt (negOneSqProductH 1).re : ℝ) : ℂ) := by
  classical
  let loc : ∀ z : {z : ℂ // z.re = 1},
      { p : ℝ × (ℂ → ℂ) // 0 < p.1 ∧ AnalyticOnNhd ℂ p.2 (Metric.ball z.1 p.1) ∧
        Set.EqOn p.2 negOneSqHalfSingularity (Metric.ball z.1 p.1 ∩ {w : ℂ | 1 < w.re}) } :=
    fun z ↦
      let h := exists_local_analytic_sqrt_matching z.2
      ⟨(h.choose, h.choose_spec.choose),
        h.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.2.1,
        h.choose_spec.choose_spec.2.2.1⟩
  let r : {z : ℂ // z.re = 1} → ℝ := fun z ↦ (loc z).1.1
  let g : {z : ℂ // z.re = 1} → ℂ → ℂ := fun z ↦ (loc z).1.2
  have hr_pos : ∀ z, 0 < r z := fun z ↦ (loc z).2.1
  have hg_anal : ∀ z, AnalyticOnNhd ℂ (g z) (Metric.ball z.1 (r z)) := fun z ↦ (loc z).2.2.1
  have hg_match : ∀ z,
      Set.EqOn (g z) negOneSqHalfSingularity (Metric.ball z.1 (r z) ∩ {w : ℂ | 1 < w.re}) :=
    fun z ↦ (loc z).2.2.2
  let sqH : ℂ → ℂ := fun w ↦
    if 1 < w.re then negOneSqHalfSingularity w
    else if h : ∃ z : {z : ℂ // z.re = 1}, w ∈ Metric.ball z.1 (r z) then
      g h.choose w
    else 0
  have hsqH_eq_g : ∀ (z : {z : ℂ // z.re = 1}) (w : ℂ),
      w ∈ Metric.ball z.1 (r z) → sqH w = g z w := by
    intro z w hw
    dsimp only [sqH]
    by_cases hw1 : 1 < w.re
    · simp only [hw1, ↓reduceIte]
      exact (hg_match z ⟨hw, hw1⟩).symm
    · have hex : ∃ z' : {z' : ℂ // z'.re = 1}, w ∈ Metric.ball z'.1 (r z') := ⟨z, hw⟩
      simp only [hw1, ↓reduceIte, hex, ↓reduceDIte]
      exact local_sqrt_eq_on_overlap hex.choose.2 z.2 (hg_anal hex.choose) (hg_anal z)
        (hg_match hex.choose) (hg_match z) ⟨hex.choose_spec, hw⟩
  have hsqH_anal : AnalyticOnNhd ℂ sqH {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    change 1 ≤ s.re at hs
    rcases lt_or_eq_of_le hs with hs_gt | hs_eq
    · have heq : negOneSqHalfSingularity =ᶠ[𝓝 s] sqH := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_gt] with w hw
        dsimp only [sqH]
        simp only [hw, ↓reduceIte]
      exact (negOneSqHalfSingularity_analyticOnNhd s hs_gt).congr heq
    · let z : {z : ℂ // z.re = 1} := ⟨s, hs_eq.symm⟩
      have heq : g z =ᶠ[𝓝 s] sqH := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr_pos z))] with w hw
        exact (hsqH_eq_g z w hw).symm
      exact (hg_anal z s (Metric.mem_ball_self (hr_pos z))).congr heq
  have hsqH_gt : ∀ s : ℂ, 1 < s.re → sqH s = negOneSqHalfSingularity s := by
    intro s hs
    dsimp only [sqH]
    simp only [hs, ↓reduceIte]
  have hsqH_one_sq : sqH 1 ^ 2 = negOneSqProductH 1 := by
    have hcont_lhs : ContinuousAt (fun w : ℂ ↦ sqH w ^ 2) 1 :=
      (hsqH_anal 1 (by simp)).continuousAt.pow 2
    have hcont_rhs : ContinuousAt negOneSqProductH 1 :=
      (negOneSqProductH_analyticOnNhd 1 (by norm_num)).continuousAt
    have ht1 : Tendsto (fun σ : ℝ ↦ sqH (σ : ℂ) ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 (sqH 1 ^ 2)) := by
      have h := hcont_lhs.tendsto.comp
        (Complex.continuous_ofReal.continuousAt.tendsto (x := (1 : ℝ)))
      exact h.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun σ : ℝ ↦ negOneSqProductH (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (negOneSqProductH 1)) := by
      have h := hcont_rhs.tendsto.comp
        (Complex.continuous_ofReal.continuousAt.tendsto (x := (1 : ℝ)))
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσC : 1 < (σ : ℂ).re := by simpa using hσ
    rw [hsqH_gt (σ : ℂ) hσC, negOneSqHalfSingularity_sq hσC]
  have hreal_nonneg : ∀ σ : ℝ, 1 < σ →
      0 ≤ (negOneSqHalfSingularity (σ : ℂ)).re ∧
        (negOneSqHalfSingularity (σ : ℂ)).im = 0 := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hsub_pos : 0 < σ - 1 := sub_pos.mpr hσ
    have hsub_coe : ((σ : ℂ) - 1) ^ (1 / 2 : ℂ) = (((σ - 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hsub_pos.le]
    have hL_real : ∃ r : ℝ, 0 ≤ r ∧ negOneSqLSeries (σ : ℂ) = (r : ℂ) := by
      rw [negOneSqLSeries_def, LSeries]
      have hsum : Summable (LSeries.term (fun q ↦ (negOneSqIndicator q : ℂ)) (σ : ℂ)) := by
        have hab : LSeries.abscissaOfAbsConv (fun q ↦ (negOneSqIndicator q : ℂ)) ≤ 1 :=
          LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (negOneSqIndicator_nonneg n)]
            exact negOneSqIndicator_le_one n⟩
        exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt hab (by exact_mod_cast hσ))
      have hterm_coe : ∀ q : ℕ,
          LSeries.term (fun n ↦ (negOneSqIndicator n : ℂ)) (σ : ℂ) q =
            (((if q = 0 then (0 : ℝ) else negOneSqIndicator q / (q : ℝ) ^ σ : ℝ) : ℂ)) := by
        intro q
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hq0]
          simp only [hq0, ↓reduceIte]
          have hcpow : ((q : ℂ) ^ (σ : ℂ)) = ((((q : ℝ) ^ σ : ℝ)) : ℂ) := by
            simpa [Complex.ofReal_natCast] using (Complex.ofReal_cpow q.cast_nonneg σ).symm
          rw [hcpow]
          push_cast
          rfl
      have hsumR : Summable (fun q : ℕ ↦
          if q = 0 then (0 : ℝ) else negOneSqIndicator q / (q : ℝ) ^ σ) := by
        rw [← Complex.summable_ofReal]
        refine hsum.congr fun q ↦ hterm_coe q
      refine ⟨∑' q : ℕ, if q = 0 then (0 : ℝ) else negOneSqIndicator q / (q : ℝ) ^ σ,
        tsum_nonneg fun q ↦ ?_, ?_⟩
      · split_ifs
        · exact le_rfl
        · exact div_nonneg (negOneSqIndicator_nonneg q) (Real.rpow_nonneg q.cast_nonneg _)
      · rw [Complex.ofReal_tsum]
        refine tsum_congr hterm_coe
    rcases hL_real with ⟨r, hr0, hr_eq⟩
    rw [negOneSqHalfSingularity, hsub_coe, hr_eq, ← Complex.ofReal_mul]
    simp [mul_nonneg (Real.rpow_nonneg hsub_pos.le _) hr0]
  have hcont_1 : Tendsto (fun σ : ℝ ↦ sqH (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (sqH 1)) := by
    have h := (hsqH_anal 1 (by simp)).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto (x := (1 : ℝ)))
    exact h.mono_left nhdsWithin_le_nhds
  have h1_re : 0 ≤ (sqH 1).re := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hcont_1
    refine ge_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    dsimp only [Function.comp_def]
    rw [hsqH_gt (σ : ℂ) (by simpa using hσ)]
    exact (hreal_nonneg σ hσ).1
  have h1_im : (sqH 1).im = 0 := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp hcont_1
    refine tendsto_nhds_unique him (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    dsimp only [Function.comp_def]
    rw [hsqH_gt (σ : ℂ) (by simpa using hσ)]
    exact (hreal_nonneg σ hσ).2.symm
  have h1_coe : (((sqH 1).re : ℝ) : ℂ) = sqH 1 := Complex.ext rfl h1_im.symm
  have hsq_re : (sqH 1).re ^ 2 = (negOneSqProductH 1).re := by
    have h := congr_arg Complex.re hsqH_one_sq
    rw [← h1_coe, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h
  have hsqrt_re : (sqH 1).re = Real.sqrt (negOneSqProductH 1).re := by
    rw [← hsq_re, Real.sqrt_sq h1_re]
  refine ⟨sqH, hsqH_anal, hsqH_gt, ?_⟩
  rw [← h1_coe, hsqrt_re]

/-! ### Mellin / Laplace Integral Identity for $A(e^T)$ -/

private lemma negOneSqSupportCount_exp_laplace {s : ℂ} (hs : 1 < s.re) :
    (∫ T : ℝ in Ioi 0,
      ((negOneSqSupportCount (Real.exp T) : ℝ) : ℂ) * Complex.exp (-s * T)) =
      negOneSqLSeries s / s := by
  let F : ℕ → ℝ → ℂ := fun q T ↦
    if 1 ≤ q ∧ (q : ℝ) ≤ Real.exp T then
      (negOneSqIndicator q : ℂ) * Complex.exp (-s * T)
    else 0
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    linarith
  have hnorm_exp : ∀ T : ℝ, ‖Complex.exp (-s * T)‖ = Real.exp (-s.re * T) := by
    intro T
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hint_exp : ∀ c : ℝ, IntegrableOn (fun T : ℝ ↦ Complex.exp (-s * T)) (Ioi c) := by
    intro c
    have haesm : AEStronglyMeasurable (fun T : ℝ ↦ Complex.exp (-s * T))
        (volume.restrict (Ioi c)) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    have hint_r : IntegrableOn (fun T : ℝ ↦ Real.exp (-s.re * T)) (Ioi c) :=
      integrableOn_exp_mul_Ioi (by linarith) c
    exact MeasureTheory.Integrable.mono' hint_r haesm
      (Filter.Eventually.of_forall fun T ↦ (hnorm_exp T).le)
  have hF_int : ∀ q : ℕ, Integrable (F q) (volume.restrict (Ioi 0)) := by
    intro q
    rcases q with _ | _ | k
    · have h0 : F 0 = fun _ ↦ 0 := by ext T; simp [F]
      rw [h0]
      exact integrable_zero _ _ _
    · have hcongr : Set.EqOn (F 1) (fun T : ℝ ↦ Complex.exp (-s * T)) (Ioi 0) := by
        intro T hT
        have h1exp : (1 : ℝ) ≤ Real.exp T := (Real.one_lt_exp_iff.mpr hT).le
        simp [F, h1exp]
      exact ((hint_exp 0).congr_fun (fun T hT ↦ (hcongr hT).symm) measurableSet_Ioi)
    · let q := k + 2
      have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hF_ind : F q = (Ici (Real.log (q : ℝ))).indicator
          (fun T : ℝ ↦ (negOneSqIndicator q : ℂ) * Complex.exp (-s * T)) := by
        ext T
        by_cases hT : Real.log (q : ℝ) ≤ T
        · have hqexp : (q : ℝ) ≤ Real.exp T :=
            (Real.log_le_iff_le_exp hq_pos).mp hT
          dsimp only [F]
          split_ifs with h
          · rw [Set.indicator_of_mem (mem_Ici.mpr hT)]
          · exfalso; exact h ⟨by omega, hqexp⟩
        · have hqexp : ¬ (q : ℝ) ≤ Real.exp T :=
            fun h ↦ hT ((Real.log_le_iff_le_exp hq_pos).mpr h)
          dsimp only [F]
          split_ifs with h
          · exfalso; exact hqexp h.2
          · rw [Set.indicator_of_notMem (show T ∉ Ici (Real.log (q : ℝ)) from hT)]
      have hint_Ici : IntegrableOn
          (fun T : ℝ ↦ (negOneSqIndicator q : ℂ) * Complex.exp (-s * T))
          (Ici (Real.log (q : ℝ))) :=
        MeasureTheory.IntegrableOn.congr_set_ae
          ((hint_exp (Real.log (q : ℝ))).const_mul _) Ioi_ae_eq_Ici.symm
      rw [hF_ind, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ici]
      exact hint_Ici.mono_set Set.inter_subset_left
  have hF_norm_le : ∀ q : ℕ, (∫ T : ℝ in Ioi 0, ‖F q T‖) ≤ (q : ℝ) ^ (-s.re) / s.re := by
    intro q
    rcases q with _ | _ | k
    · have h0 : (fun T : ℝ ↦ ‖F 0 T‖) = fun _ ↦ 0 := by ext T; simp [F]
      rw [h0, integral_zero]
      positivity
    · have hcongr : Set.EqOn (fun T : ℝ ↦ ‖F 1 T‖) (fun T : ℝ ↦ Real.exp (-s.re * T)) (Ioi 0) := by
        intro T hT
        have h1exp : (1 : ℝ) ≤ Real.exp T := (Real.one_lt_exp_iff.mpr hT).le
        dsimp only [F]
        split_ifs with h
        · rw [negOneSqIndicator_one, Complex.ofReal_one, one_mul, hnorm_exp]
        · exfalso; exact h ⟨le_rfl, by exact_mod_cast h1exp⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_exp_mul_Ioi (by linarith : -s.re < 0) 0]
      simp [div_eq_mul_inv]
    · let q := k + 2
      have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hIci_sub : Ici (Real.log (q : ℝ)) ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le hlog_pos ht
      have hF_ind : (fun T : ℝ ↦ ‖F q T‖) =
          (Ici (Real.log (q : ℝ))).indicator
            (fun T : ℝ ↦ negOneSqIndicator q * Real.exp (-s.re * T)) := by
        ext T
        by_cases hT : Real.log (q : ℝ) ≤ T
        · have hqexp : (q : ℝ) ≤ Real.exp T :=
            (Real.log_le_iff_le_exp hq_pos).mp hT
          dsimp only [F]
          split_ifs with h
          · rw [Set.indicator_of_mem (mem_Ici.mpr hT), norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (negOneSqIndicator_nonneg q), hnorm_exp]
          · exfalso; exact h ⟨by omega, hqexp⟩
        · have hqexp : ¬ (q : ℝ) ≤ Real.exp T :=
            fun h ↦ hT ((Real.log_le_iff_le_exp hq_pos).mpr h)
          dsimp only [F]
          split_ifs with h
          · exfalso; exact hqexp h.2
          · rw [Set.indicator_of_notMem (show T ∉ Ici (Real.log (q : ℝ)) from hT), norm_zero]
      rw [hF_ind, setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hIci_sub,
        integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -s.re < 0) (Real.log (q : ℝ))]
      have hexp_eq : -Real.exp (-s.re * Real.log (q : ℝ)) / (-s.re) =
          (q : ℝ) ^ (-s.re) / s.re := by
        rw [neg_div_neg_eq, mul_comm (-s.re), ← Real.rpow_def_of_pos hq_pos]
      rw [hexp_eq]
      exact mul_le_of_le_one_left (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hs0.le)
        (negOneSqIndicator_le_one q)
  have hF_sum_norm : Summable (fun q : ℕ ↦ ∫ T : ℝ in Ioi 0, ‖F q T‖) := by
    have hnat : Summable (fun q : ℕ ↦ (q : ℝ) ^ (-s.re) / s.re) := by
      have h0 := Real.summable_nat_rpow_inv.mpr hs
      refine (h0.div_const s.re).congr fun q ↦ ?_
      simp [Real.rpow_neg (Nat.cast_nonneg q)]
    exact hnat.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  have hF_eval : ∀ q : ℕ,
      (∫ T : ℝ in Ioi 0, F q T) =
        LSeries.term (fun n ↦ (negOneSqIndicator n : ℂ)) s q / s := by
    intro q
    rcases q with _ | _ | k
    · have h0 : F 0 = fun _ ↦ 0 := by ext T; simp [F]
      simp [h0, LSeries.term_zero]
    · have hcongr : Set.EqOn (F 1) (fun T : ℝ ↦ Complex.exp (-s * T)) (Ioi 0) := by
        intro T hT
        have h1exp : (1 : ℝ) ≤ Real.exp T := (Real.one_lt_exp_iff.mpr hT).le
        simp [F, h1exp]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_exp_mul_complex_Ioi (by simp; linarith) 0,
        show (0 + 1 : ℕ) = 1 from rfl,
        LSeries.term_of_ne_zero one_ne_zero, negOneSqIndicator_one]
      simp [neg_div_neg_eq]
    · let q := k + 2
      have hq_ne : q ≠ 0 := by omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hIci_sub : Ici (Real.log (q : ℝ)) ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le hlog_pos ht
      have hF_ind : F q = (Ici (Real.log (q : ℝ))).indicator
          (fun T : ℝ ↦ (negOneSqIndicator q : ℂ) * Complex.exp (-s * T)) := by
        ext T
        by_cases hT : Real.log (q : ℝ) ≤ T
        · have hqexp : (q : ℝ) ≤ Real.exp T :=
            (Real.log_le_iff_le_exp hq_pos).mp hT
          dsimp only [F]
          split_ifs with h
          · rw [Set.indicator_of_mem (mem_Ici.mpr hT)]
          · exfalso; exact h ⟨by omega, hqexp⟩
        · have hqexp : ¬ (q : ℝ) ≤ Real.exp T :=
            fun h ↦ hT ((Real.log_le_iff_le_exp hq_pos).mpr h)
          dsimp only [F]
          split_ifs with h
          · exfalso; exact hqexp h.2
          · rw [Set.indicator_of_notMem (show T ∉ Ici (Real.log (q : ℝ)) from hT)]
      rw [hF_ind, setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hIci_sub,
        integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) (Real.log (q : ℝ)),
        LSeries.term_of_ne_zero hq_ne]
      have hcpow : Complex.exp (-s * ((Real.log (q : ℝ) : ℝ) : ℂ)) = (q : ℂ) ^ (-s) := by
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
        rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_natCast q,
          ← Complex.ofReal_log (Nat.cast_nonneg q), mul_comm]
      rw [neg_div_neg_eq, hcpow, Complex.cpow_neg, div_eq_mul_inv]
      ring
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hpoint : Set.EqOn (fun T : ℝ ↦ ∑' q : ℕ, F q T)
      (fun T : ℝ ↦ ((negOneSqSupportCount (Real.exp T) : ℝ) : ℂ) * Complex.exp (-s * T))
      (Ioi 0) := by
    intro T hT
    dsimp only
    have hsum_fin : (∑' q : ℕ, F q T) =
        ∑ q ∈ Finset.Icc 1 ⌊Real.exp T⌋₊, F q T := by
      refine tsum_eq_sum fun q hq ↦ ?_
      dsimp only [F]
      split_ifs with h
      · exfalso
        exact hq (Finset.mem_Icc.mpr ⟨h.1, Nat.le_floor h.2⟩)
      · rfl
    rw [hsum_fin]
    have hterms : ∑ q ∈ Finset.Icc 1 ⌊Real.exp T⌋₊, F q T =
        ∑ q ∈ Finset.Icc 1 ⌊Real.exp T⌋₊,
          (negOneSqIndicator q : ℂ) * Complex.exp (-s * T) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_Icc] at hq
      have hqexp : (q : ℝ) ≤ Real.exp T :=
        le_trans (Nat.cast_le.mpr hq.2) (Nat.floor_le (Real.exp_pos T).le)
      dsimp only [F]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨hq.1, hqexp⟩
    rw [hterms, ← Finset.sum_mul, negOneSqSupportCount_eq_sum (Real.exp T)]
    push_cast
    rfl
  rw [← setIntegral_congr_fun measurableSet_Ioi hpoint, ← hswap]
  simp_rw [hF_eval]
  rw [tsum_div_const, negOneSqLSeries_def, LSeries]

/-! ### Propositions 2.2 & 2.3: Support Asymptotics of $A(x)$ and Exceptional Set $|E(x)|$ -/

/-- Asymptotic formula $\frac{A(x)}{x / \sqrt{\log x}} \to \alpha$ as $x \to \infty$. -/
theorem tendsto_negOneSqSupportCount_div :
    Tendsto (fun x : ℝ ↦ (negOneSqSupportCount x : ℝ) / (x / Real.sqrt (Real.log x)))
      atTop (𝓝 negOneSqDensityConst) := by
  obtain ⟨sqH, hsqH_anal, hsqH_gt, hsqH_one⟩ := exists_analytic_halfPlane_extension
  let S : ℝ → ℝ := fun T ↦ (negOneSqSupportCount (Real.exp T) : ℝ)
  let G : ℂ → ℂ := fun s ↦ sqH s / s
  have hS_nn : ∀ T ∈ Ici (0 : ℝ), 0 ≤ S T := fun _ _ ↦ Nat.cast_nonneg _
  have hS_mono_all : Monotone S := fun _ _ h ↦ by
    dsimp only [S]
    exact_mod_cast negOneSqSupportCount_mono (Real.exp_le_exp.mpr h)
  have hS_mono : MonotoneOn S (Ici 0) := hS_mono_all.monotoneOn _
  have hS_int : ∀ σ > (1 : ℝ),
      IntegrableOn (fun T : ℝ ↦ Real.exp (-σ * T) * S T) (Ioi 0) := by
    intro σ hσ
    have hS_meas : Measurable S := hS_mono_all.measurable
    have haesm : AEStronglyMeasurable (fun T : ℝ ↦ Real.exp (-σ * T) * S T)
        (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        hS_meas).aestronglyMeasurable
    have hdom : IntegrableOn (fun T : ℝ ↦ Real.exp (-(σ - 1) * T)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine MeasureTheory.Integrable.mono' hdom haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T _
    have hSle : S T ≤ Real.exp T := negOneSqSupportCount_cast_le (Real.exp_pos T).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))]
    calc Real.exp (-σ * T) * S T
        ≤ Real.exp (-σ * T) * Real.exp T :=
          mul_le_mul_of_nonneg_left hSle (Real.exp_pos _).le
      _ = Real.exp (-(σ - 1) * T) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hG_anal : AnalyticOnNhd ℂ G {s : ℂ | (1 : ℝ) ≤ s.re} := by
    intro s hs
    have hs_ne : s ≠ 0 := by
      intro h0
      have := congr_arg Complex.re h0
      simp at this
      linarith [show (1 : ℝ) ≤ s.re from hs]
    exact (hsqH_anal s hs).div analyticAt_id hs_ne
  have hG_eq : ∀ s : ℂ, (1 : ℝ) < s.re →
      (∫ T : ℝ in Ioi 0, (S T : ℂ) * Complex.exp (-s * T)) =
        G s / (s - ((1 : ℝ) : ℂ)) ^ (((-(1 / 2 : ℝ) + 1 : ℝ) : ℂ)) := by
    intro s hs
    have hlap := negOneSqSupportCount_exp_laplace hs
    have hpow_eq : (((-(1 / 2 : ℝ) + 1 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [hlap, hpow_eq]
    dsimp only [G]
    rw [hsqH_gt s hs, negOneSqHalfSingularity]
    have hs_ne1 : s - 1 ≠ 0 := by
      intro h0
      have := congr_arg Complex.re h0
      simp at this
      linarith
    have hs_ne0 : s ≠ 0 := by
      intro h0
      have := congr_arg Complex.re h0
      simp at this
      linarith
    have hpow_ne : (s - 1) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hs_ne1)
    simp only [Complex.ofReal_one]
    field_simp [hs_ne0, hpow_ne]
  have htaub := LaplaceTransform.ikehara_delange_monotoneOn_halfPlane
    (a := (1 : ℝ)) (l := -(1 / 2 : ℝ)) zero_lt_one (by norm_num)
    hS_nn hS_mono hS_int hG_anal hG_eq
  have hlim_val : (G 1).re / Real.Gamma (-(1 / 2 : ℝ) + 1) = negOneSqDensityConst := by
    have hG1 : G 1 = ((Real.sqrt (negOneSqProductH 1).re : ℝ) : ℂ) := by
      dsimp only [G]
      rw [hsqH_one, div_one]
    have hH1 : (negOneSqProductH 1).re =
        (9 / (4 * Real.pi)) *
          ∏' p : Nat.Primes,
            if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 := by
      rw [negOneSqProductH_one, Complex.ofReal_re]
    rw [hG1, Complex.ofReal_re, hH1, show (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 by norm_num,
      Real.Gamma_one_half_eq, negOneSqDensityConst_eq]
  simp only [Complex.ofReal_one] at htaub
  rw [hlim_val] at htaub
  have hcomp := htaub.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hrpow : Real.log x ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log x) =
      x / Real.sqrt (Real.log x) := by
    rw [Real.exp_log hx0, Real.rpow_neg hlog_pos.le, ← Real.sqrt_eq_rpow,
      inv_mul_eq_div]
  dsimp only [Function.comp_def, S]
  nth_rw 1 [Real.exp_log hx0]
  rw [one_mul, hrpow]

/-- Proposition 2.2 (`sqes`): $A(x) = |\{1 \le q \le x \mid s_q \neq 0\}| \sim
\frac{\alpha x}{\sqrt{\log x}}$ as $x \to \infty$. -/
theorem prop_sqes :
    (fun x : ℝ ↦ (negOneSqSupportCount x : ℝ)) ~[atTop]
      fun x : ℝ ↦ negOneSqDensityConst * x / Real.sqrt (Real.log x) := by
  have hα_pos : 0 < negOneSqDensityConst := by
    rw [negOneSqDensityConst_eq]
    have hP : 1 ≤ ∏' p : Nat.Primes,
        if (p : ℕ) % 4 = 1 then (1 - 1 / ((p : ℕ) : ℝ) ^ 2)⁻¹ else 1 :=
      one_le_tprod_oneModFourZetaTwo
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun x : ℝ ↦
      ((negOneSqSupportCount x : ℝ) / (x / Real.sqrt (Real.log x))) / negOneSqDensityConst,
    ?_, ?_⟩
  · have hdiv := tendsto_negOneSqSupportCount_div.div_const negOneSqDensityConst
    rwa [div_self hα_pos.ne'] at hdiv
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hsqrt_ne : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    dsimp only [Pi.mul_apply]
    field_simp [hx0.ne', hsqrt_ne, hα_pos.ne']

/-- Vanishing density $A(x) / x \to 0$ as $x \to \infty$. -/
theorem tendsto_negOneSqSupportCount_div_id :
    Tendsto (fun x : ℝ ↦ (negOneSqSupportCount x : ℝ) / x) atTop (𝓝 0) := by
  have hinv_sqrt : Tendsto (fun x : ℝ ↦ (Real.sqrt (Real.log x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hprod := tendsto_negOneSqSupportCount_div.mul hinv_sqrt
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hsqrt_ne : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos hx)).ne'
  field_simp [hx0.ne', hsqrt_ne]

/-- Proportion form of Proposition 2.3: $|E(x)| / x \to 0$ as $x \to \infty$. -/
theorem tendsto_card_totientDiscrepancySet_div :
    Tendsto (fun x : ℝ ↦ ((totientDiscrepancySet x).card : ℝ) / x) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_negOneSqSupportCount_div_id
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine div_le_div_of_nonneg_right ?_ hx.le
    exact_mod_cast card_totientDiscrepancySet_le_negOneSqSupportCount x

/-- Proposition 2.3 (`Exset`): $|E(x)| = o(x)$ as $x \to \infty$. -/
theorem prop_exset :
    (fun x : ℝ ↦ ((totientDiscrepancySet x).card : ℝ)) =o[atTop] id := by
  rw [Asymptotics.isLittleO_iff_tendsto' ?_]
  · simpa only [id] using tendsto_card_totientDiscrepancySet_div
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 hx.ne'

end Papers.arxiv_2506_07474

