module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
public import Papers.arxiv_2510_17329.UniformScaling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fejér Kernel Integral and Extrapolation Length Representation

Formalizes the Fourier/Fejér integral representation of `extrapolationLength` and the canonical
`RootFactorization`-independent definition `uniformExtrapLength` of
`paper.tex` (`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».fejer_integral_eq`: normalization of the Fejér kernel integral.
* `Papers.«arxiv-2510.17329».log_diffusion_ratio_eq`,
  `Papers.«arxiv-2510.17329».integrableOn_root_log_quot`: factorization and integrability of the
  logarithmic Fourier quotient.
* `Papers.«arxiv-2510.17329».extrapolationLength_eq_integral`: integral representation of
  `extrapolationLength rf`.
* `Papers.«arxiv-2510.17329».extrapolationLength_eq_of_rootFactorization`,
  `Papers.«arxiv-2510.17329».uniformExtrapLength`: independence of `extrapolationLength` from the
  chosen `RootFactorization` and canonical uniform extrapolation length.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Subsection 2.3
  (`\ref{ellsum}`) and Section `\ref{uniform}`, Subsection 4.2 (`\ref{ellsum1}`--`\ref{ellasy}`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Fejér Kernel Integral and Extrapolation Length Representation -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsi : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      have hs := IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      convert hs using 1
      ext x
      simp
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsi,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private noncomputable def dirichletTrig (m : ℕ) (α : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * α)

private noncomputable def fejerTrig (n : ℕ) (α : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, dirichletTrig m α

private lemma one_sub_cos_mul_dirichletTrig (m : ℕ) (α : ℝ) :
    (1 - Real.cos α) * dirichletTrig m α =
      Real.cos ((m : ℝ) * α) - Real.cos (((m + 1 : ℕ) : ℝ) * α) := by
  induction m with
  | zero => simp [dirichletTrig]
  | succ m ih =>
    dsimp [dirichletTrig] at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 : Real.cos (((m + 2 : ℕ) : ℝ) * α) =
        Real.cos (((m + 1 : ℕ) : ℝ) * α + α) := by congr 1; push_cast; ring
    have h2 : Real.cos ((m : ℝ) * α) = Real.cos (((m + 1 : ℕ) : ℝ) * α - α) := by
      congr 1; push_cast; ring
    rw [h1, Real.cos_add]
    rw [h2, Real.cos_sub] at ih
    linear_combination ih

private lemma one_sub_cos_mul_fejerTrig (n : ℕ) (α : ℝ) :
    (1 - Real.cos α) * fejerTrig n α = 1 - Real.cos ((n : ℝ) * α) := by
  induction n with
  | zero => simp [fejerTrig]
  | succ n ih =>
    rw [fejerTrig, Finset.sum_range_succ, mul_add]
    change (1 - Real.cos α) * fejerTrig n α + (1 - Real.cos α) * dirichletTrig n α = _
    rw [ih, one_sub_cos_mul_dirichletTrig]; ring

private lemma abs_fejerTrig_le (n : ℕ) (α : ℝ) : |fejerTrig n α| ≤ (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp [fejerTrig]
  | succ n ih =>
    have hsum : |∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * α)| ≤ (n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans (by simp)
    have hdir : |dirichletTrig n α| ≤ 2 * (n : ℝ) + 1 := by
      dsimp [dirichletTrig]
      have htri := abs_add_le (1 : ℝ) (2 * ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * α))
      rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    rw [fejerTrig, Finset.sum_range_succ]
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 + (2 * (n : ℝ) + 1) := by push_cast; ring
    exact (abs_add_le _ _).trans (by change |fejerTrig n α| + |dirichletTrig n α| ≤ _; linarith)

private lemma integral_fejerTrig (n : ℕ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), fejerTrig n α = (n : ℝ) * (2 * Real.pi) := by
  have hint_c : ∀ k : ℕ, 0 < k → ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * α) = 0 := by
    intro k hk
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * Real.pi) Real.cos
      (Nat.cast_ne_zero.mpr hk.ne')
    rwa [smul_eq_mul, mul_zero,
      show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
      integral_cos, Real.sin_nat_mul_pi, Real.sin_zero, sub_zero, mul_zero] at h
  have hint_d : ∀ m : ℕ,
      ∫ α in (0 : ℝ)..(2 * Real.pi), dirichletTrig m α = 2 * Real.pi := fun m ↦ by
    have hc : ∀ k : ℕ, IntervalIntegrable (fun α ↦ Real.cos (((k + 1 : ℕ) : ℝ) * α)) volume 0
        (2 * Real.pi) := fun k ↦ Continuous.intervalIntegrable (by fun_prop) _ _
    have hs : IntervalIntegrable (fun α ↦ ∑ k ∈ Finset.range m,
        Real.cos (((k + 1 : ℕ) : ℝ) * α)) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h0 : ∫ α in (0 : ℝ)..(2 * Real.pi),
        ∑ k ∈ Finset.range m, Real.cos (((k + 1 : ℕ) : ℝ) * α) = 0 := by
      rw [intervalIntegral_finset_sum _ _ fun k _ ↦ hc k]
      exact Finset.sum_eq_zero fun k _ ↦ hint_c (k + 1) (Nat.succ_pos k)
    change ∫ α in (0 : ℝ)..(2 * Real.pi), (1 + 2 * ∑ k ∈ Finset.range m, _) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hs.const_mul 2),
      intervalIntegral.integral_const_mul, h0, mul_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  have hd_int : ∀ m : ℕ, IntervalIntegrable (dirichletTrig m) volume 0 (2 * Real.pi) := fun m ↦
    Continuous.intervalIntegrable (show Continuous fun α ↦ dirichletTrig m α from by
      dsimp only [dirichletTrig]; fun_prop) _ _
  change ∫ α in (0 : ℝ)..(2 * Real.pi), (∑ m ∈ Finset.range n, dirichletTrig m α) = _
  rw [intervalIntegral_finset_sum _ _ fun m _ ↦ hd_int m]
  simp_rw [hint_d, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma one_sub_cos_pos_of_Ioo {α : ℝ} (h1 : 0 < α) (h2 : α < 2 * Real.pi) :
    0 < 1 - Real.cos α := by
  have hsin : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2); have hs := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h; linarith
  linarith [sq_pos_of_pos hsin]

private lemma fejer_ratio_bounds (n : ℕ) (α : ℝ) :
    0 ≤ (1 - Real.cos ((n : ℝ) * α)) / (1 - Real.cos α) ∧
      (1 - Real.cos ((n : ℝ) * α)) / (1 - Real.cos α) ≤ (n : ℝ) ^ 2 := by
  by_cases h0 : 1 - Real.cos α = 0
  · rw [h0, div_zero]; exact ⟨le_rfl, sq_nonneg _⟩
  · have hpos : 0 < 1 - Real.cos α :=
      lt_of_le_of_ne (sub_nonneg.mpr (Real.cos_le_one α)) (Ne.symm h0)
    have heq : (1 - Real.cos ((n : ℝ) * α)) / (1 - Real.cos α) = fejerTrig n α :=
      (div_eq_iff h0).mpr (by rw [mul_comm (fejerTrig n α), one_sub_cos_mul_fejerTrig])
    exact ⟨div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hpos.le,
      heq ▸ (le_abs_self _).trans (abs_fejerTrig_le n α)⟩

/-- Exact normalization `(1 / (2 π)) ∫_0^{2π} (1 - cos(n α)) / (1 - cos α) dα = n`
of the Fejér kernel integral. -/
theorem fejer_integral_eq (n : ℕ) :
    (1 / (2 * Real.pi)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos ((n : ℝ) * α)) / (1 - Real.cos α) =
      (n : ℝ) := by
  have hae : ∀ᵐ α ∂volume, α ∈ Set.uIoc 0 (2 * Real.pi) →
      (1 - Real.cos ((n : ℝ) * α)) / (1 - Real.cos α) = fejerTrig n α := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := 2 * Real.pi))] with α hα hmem
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmem
    have hne : 1 - Real.cos α ≠ 0 :=
      (one_sub_cos_pos_of_Ioo hmem.1 (lt_of_le_of_ne hmem.2 hα)).ne'
    exact (div_eq_iff hne).mpr (by rw [mul_comm (fejerTrig n α), one_sub_cos_mul_fejerTrig])
  rw [intervalIntegral.integral_congr_ae hae, integral_fejerTrig]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi_ne]

private lemma real_log_norm_one_add_hasSum {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (u ^ (n + 1)).re)
      (Real.log ‖1 + u‖) := by
  have hneg := Complex.hasSum_taylorSeries_neg_log (z := -u) (by simpa using hu)
  have hshift := (hasSum_nat_add_iff' 1).mpr hneg
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero, sub_neg_eq_add]
    at hshift
  have hre := Complex.reCLM.hasSum hshift.neg
  rw [Complex.reCLM_apply, Complex.neg_re, Complex.neg_re, neg_neg, Complex.log_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hcast : ((((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * u ^ (n + 1)) =
      -((-u) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
    rw [neg_eq_neg_one_mul u, mul_pow, pow_succ]; push_cast; ring
  rw [Complex.reCLM_apply, ← hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma root_log_diff_hasSum {w : ℂ} (hw : ‖w‖ < 1) (α : ℝ) :
    HasSum
      (fun n : ℕ ↦ 2 * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (w ^ (n + 1)).re *
        (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)))
      (2 * Real.log ‖1 + w‖ - Real.log ‖1 + w * Complex.exp (Complex.I * α)‖ -
        Real.log ‖1 + w * Complex.exp (-(Complex.I * α))‖) := by
  have hn1 : ‖w * Complex.exp (Complex.I * α)‖ < 1 := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hw
  have hn2 : ‖w * Complex.exp (-(Complex.I * α))‖ < 1 := by
    rw [norm_mul, show -(Complex.I * (α : ℂ)) = (-α : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hw
  refine (((real_log_norm_one_add_hasSum hw).mul_left 2).sub
    (real_log_norm_one_add_hasSum hn1)).sub (real_log_norm_one_add_hasSum hn2) |>.congr_fun
      fun n ↦ ?_
  have hexp : Complex.exp (Complex.I * α) ^ (n + 1) +
      Complex.exp (-(Complex.I * α)) ^ (n + 1) =
      ((2 * Real.cos (((n + 1 : ℕ) : ℝ) * α) : ℝ) : ℂ) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((n + 1 : ℕ) : ℂ) * (Complex.I * (α : ℂ)) =
        ((((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) * -(Complex.I * (α : ℂ)) =
        (-(((n + 1 : ℕ) : ℝ) * α) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast; ring
  have hre : ((w * Complex.exp (Complex.I * α)) ^ (n + 1)).re +
      ((w * Complex.exp (-(Complex.I * α))) ^ (n + 1)).re =
      2 * (w ^ (n + 1)).re * Real.cos (((n + 1 : ℕ) : ℝ) * α) := by
    rw [← Complex.add_re, mul_pow, mul_pow, ← mul_add, hexp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  linear_combination ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * hre

private lemma summable_nat_succ_mul_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
  (summable_nat_add_iff 1).mpr (by
    simpa [Real.norm_of_nonneg hr0] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg hr0]))

private lemma fejer_term_norm_le (w : ℂ) (n : ℕ) (α : ℝ) :
    ‖(1 / (1 - Real.cos α)) * (2 * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) *
      (w ^ (n + 1)).re * (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)))‖ ≤
      2 * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1)) := by
  have hb := fejer_ratio_bounds (n + 1) α
  have hden_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hre : |(w ^ (n + 1)).re| ≤ ‖w‖ ^ (n + 1) := by
    simpa [norm_pow] using Complex.abs_re_le_norm (w ^ (n + 1))
  rw [show (1 / (1 - Real.cos α)) * (2 * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) *
      (w ^ (n + 1)).re * (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α))) =
      2 * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (w ^ (n + 1)).re *
        ((1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)) / (1 - Real.cos α)) by ring,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_pow,
    abs_neg, abs_one, one_pow, abs_of_pos hden_pos, abs_of_nonneg hb.1]
  calc 2 * (1 / ((n + 1 : ℕ) : ℝ)) * |(w ^ (n + 1)).re| *
        ((1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)) / (1 - Real.cos α))
      ≤ 2 * (1 / ((n + 1 : ℕ) : ℝ)) * ‖w‖ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hre (by positivity)) hb.2 hb.1 (by positivity)
    _ = 2 * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1)) := by field_simp [hden_pos.ne']

/-- Integrability of the single-root Fejér logarithmic quotient `(1 - cos α)⁻¹ Δ_α log ‖1 + w‖`
on `(0, 2 π]` for `‖w‖ < 1`. -/
theorem integrableOn_root_log_quot {w : ℂ} (hw : ‖w‖ < 1) :
    IntegrableOn
      (fun α : ℝ ↦ (1 / (1 - Real.cos α)) * (2 * Real.log ‖1 + w‖ -
        Real.log ‖1 + w * Complex.exp (Complex.I * α)‖ -
        Real.log ‖1 + w * Complex.exp (-(Complex.I * α))‖))
      (Set.Ioc 0 (2 * Real.pi)) := by
  have hS := (summable_nat_succ_mul_norm (norm_nonneg w) hw).mul_left 2
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (∑' n : ℕ, 2 * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
  have hsum := ((root_log_diff_hasSum hw α).mul_left (1 / (1 - Real.cos α))).tsum_eq
  have hsn : Summable (fun n : ℕ ↦ ‖(1 / (1 - Real.cos α)) * (2 * ((-1 : ℝ) ^ n /
      ((n + 1 : ℕ) : ℝ)) * (w ^ (n + 1)).re *
      (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ fejer_term_norm_le w n α) hS
  rw [← hsum]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun n ↦ fejer_term_norm_le w n α) hS)

private lemma integral_inv_one_sub_cos_mul_root_log {w : ℂ} (hw : ‖w‖ < 1) :
    (1 / (4 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      (1 / (1 - Real.cos α)) * (2 * Real.log ‖1 + w‖ -
        Real.log ‖1 + w * Complex.exp (Complex.I * α)‖ -
        Real.log ‖1 + w * Complex.exp (-(Complex.I * α))‖) =
      (w / (1 + w)).re := by
  let F : ℕ → ℝ → ℝ := fun n α ↦ (1 / (1 - Real.cos α)) *
    (2 * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (w ^ (n + 1)).re *
      (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun n ↦
    Integrable.of_bound (Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
      (2 * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1))) (ae_of_all _ fun α ↦ fejer_term_norm_le w n α)
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ α in Set.Ioc 0 (2 * Real.pi), ‖F n α‖) := by
    have hS := ((summable_nat_succ_mul_norm (norm_nonneg w) hw).mul_left 2).mul_left (2 * Real.pi)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hS
    calc ∫ α in Set.Ioc 0 (2 * Real.pi), ‖F n α‖
        ≤ ∫ _ in Set.Ioc 0 (2 * Real.pi), (2 * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1))) :=
          setIntegral_mono_on (hF_int n).norm (integrableOn_const measure_Ioc_lt_top.ne)
            measurableSet_Ioc fun α _ ↦ fejer_term_norm_le w n α
      _ = (2 * Real.pi) * (2 * (((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1))) := by
          simp [max_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul]
  have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hpt : ∀ α : ℝ, (∑' n : ℕ, F n α) =
      (1 / (1 - Real.cos α)) * (2 * Real.log ‖1 + w‖ -
        Real.log ‖1 + w * Complex.exp (Complex.I * α)‖ -
        Real.log ‖1 + w * Complex.exp (-(Complex.I * α))‖) := fun α ↦
    ((root_log_diff_hasSum hw α).mul_left (1 / (1 - Real.cos α))).tsum_eq
  simp_rw [hpt] at hfub
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← hfub,
    ← tsum_mul_left]
  have hterm : ∀ n : ℕ, (1 / (4 * Real.pi)) * ∫ α in Set.Ioc 0 (2 * Real.pi), F n α =
      (-1 : ℝ) ^ n * (w ^ (n + 1)).re := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hint_f : ∫ α in (0 : ℝ)..(2 * Real.pi),
        (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)) / (1 - Real.cos α) =
        (2 * Real.pi) * ((n + 1 : ℕ) : ℝ) := by
      have h1 := congrArg ((2 * Real.pi) * ·) (fejer_integral_eq (n + 1))
      rwa [← mul_assoc, mul_one_div_cancel hpi_ne, one_mul] at h1
    have hF_pull : ∫ α in (0 : ℝ)..(2 * Real.pi), F n α =
        (2 * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (w ^ (n + 1)).re) *
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (1 - Real.cos (((n + 1 : ℕ) : ℝ) * α)) / (1 - Real.cos α) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun α _ ↦ by dsimp [F]; ring
    rw [hF_pull, hint_f]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne, hn_ne]; norm_num
  simp_rw [hterm]
  have hre := Complex.reCLM.hasSum
    ((hasSum_geometric_of_norm_lt_one (show ‖-w‖ < 1 by simpa using hw)).mul_left w)
  rw [Complex.reCLM_apply,
    show w * (1 - -w)⁻¹ = w / (1 + w) by rw [sub_neg_eq_add, div_eq_mul_inv]] at hre
  rw [← hre.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.reCLM_apply, show w * (-w) ^ n = ((((-1 : ℝ) ^ n : ℝ) : ℂ) * w ^ (n + 1)) by
      rw [neg_eq_neg_one_mul, mul_pow]; push_cast; rw [pow_succ']; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma one_add_mul_exp_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    1 + w * Complex.exp (Complex.I * θ) ≠ 0 := by
  intro h0
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg,
    norm_one] at hn
  linarith

/-- Root-product factorization of `ln(2 D (1 - cos α) / (1 - ρ̃(α)))` over the interior zeros
on `(0, 2 π)`. -/
theorem log_diffusion_ratio_eq {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) {α : ℝ} (hα1 : 0 < α) (hα2 : α < 2 * Real.pi) :
    Real.log (2 * diffusionCoeff K ρ * (1 - Real.cos α) / (1 - stepFourier K ρ α)) =
      ∑ a : Fin (K - 1), (2 * Real.log ‖1 + rf.roots a‖ -
        Real.log ‖1 + rf.roots a * Complex.exp (Complex.I * α)‖ -
        Real.log ‖1 + rf.roots a * Complex.exp (-(Complex.I * α))‖) := by
  let z : ℂ := Complex.exp (Complex.I * α)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = Complex.exp (-(Complex.I * α)) := (Complex.exp_neg _).symm
  have hcos_pos : 0 < 1 - Real.cos α := one_sub_cos_pos_of_Ioo hα1 hα2
  have hfourier_pos : 0 < 1 - stepFourier K ρ α := by
    have := hρ.pos_one; have := one_sub_stepFourier_ge hρ α; nlinarith
  have hrat_pos : 0 < 2 * diffusionCoeff K ρ * (1 - Real.cos α) / (1 - stepFourier K ρ α) :=
    div_pos (mul_pos (mul_pos zero_lt_two (diffusionCoeff_pos hρ)) hcos_pos) hfourier_pos
  have hzz : (1 - z) * (1 - z⁻¹) = ((2 * (1 - Real.cos α) : ℝ) : ℂ) := by
    have hsum : z + Complex.exp (-(Complex.I * α)) = ((2 * Real.cos α : ℝ) : ℂ) := by
      dsimp [z]
      rw [mul_comm Complex.I (α : ℂ),
        show -(↑α * Complex.I) = (-α : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos]
      push_cast; ring
    have hmul : z * Complex.exp (-(Complex.I * α)) = 1 := by rw [← hz_inv, mul_inv_cancel₀ hz_ne]
    rw [hz_inv]; push_cast at hsum ⊢; linear_combination -hsum + hmul
  have h1az : ∀ a : Fin (K - 1), 1 + rf.roots a * z ≠ 0 := fun a ↦
    one_add_mul_exp_ne_zero (rf.norm_lt_one a) α
  have h1azi : ∀ a : Fin (K - 1), 1 + rf.roots a * z⁻¹ ≠ 0 := fun a ↦ by
    rw [hz_inv, show -(Complex.I * (α : ℂ)) = Complex.I * ((-α : ℝ) : ℂ) by push_cast; ring]
    exact one_add_mul_exp_ne_zero (rf.norm_lt_one a) (-α)
  have hden_a : ∀ a : Fin (K - 1),
      (rf.roots a + z) * (rf.roots a + z⁻¹) = (1 + rf.roots a * z) * (1 + rf.roots a * z⁻¹) :=
    fun a ↦ by linear_combination (rf.roots a ^ 2 - 1) * (mul_inv_cancel₀ hz_ne).symm
  have hD := diffusionCoeff_eq_prod hρ rf
  have hchar := charLaurent_eq_prod₂ hρ rf hz_ne
  rw [charLaurent_exp_I_mul hρ α] at hchar
  have hratio_c : ((2 * diffusionCoeff K ρ * (1 - Real.cos α) /
      (1 - stepFourier K ρ α) : ℝ) : ℂ) =
      ∏ a : Fin (K - 1), ((1 + rf.roots a) ^ 2 /
        ((1 + rf.roots a * z) * (1 + rf.roots a * z⁻¹))) := by
    have hlhs : ((2 * diffusionCoeff K ρ * (1 - Real.cos α) /
        (1 - stepFourier K ρ α) : ℝ) : ℂ) =
        (diffusionCoeff K ρ : ℂ) * ((2 * (1 - Real.cos α) : ℝ) : ℂ) /
          ((1 - stepFourier K ρ α : ℝ) : ℂ) := by push_cast; ring
    have hpre : (ρ K : ℂ) * ((1 - z) * (1 - z⁻¹)) ≠ 0 := by
      rw [hzz]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.pos_range.ne')
        (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [hlhs, ← hzz, hD, hchar,
      show ((ρ K : ℂ) * ∏ a, (1 + rf.roots a) * (1 + (rf.roots a)⁻¹)) * ((1 - z) * (1 - z⁻¹)) =
        ((ρ K : ℂ) * ((1 - z) * (1 - z⁻¹))) * ∏ a, (1 + rf.roots a) * (1 + (rf.roots a)⁻¹) by
        ring,
      show (ρ K : ℂ) * (1 - z) * (1 - z⁻¹) *
        ∏ a, (rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a =
        ((ρ K : ℂ) * ((1 - z) * (1 - z⁻¹))) *
        ∏ a, (rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a by ring,
      mul_div_mul_left _ _ hpre, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hden_a a]; field_simp [rf.ne_zero a, h1az a, h1azi a]; ring
  have hnorm := congrArg norm hratio_c
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrat_pos, norm_prod] at hnorm
  have hterm_ne : ∀ a : Fin (K - 1),
      ‖(1 + rf.roots a) ^ 2 / ((1 + rf.roots a * z) * (1 + rf.roots a * z⁻¹))‖ ≠ 0 := fun a ↦ by
    rw [norm_div, norm_pow, norm_mul]
    exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (rf.one_add_ne_zero a)))
      (mul_ne_zero (norm_ne_zero_iff.mpr (h1az a)) (norm_ne_zero_iff.mpr (h1azi a)))
  rw [hnorm, Real.log_prod fun a _ ↦ hterm_ne a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [norm_div, norm_pow, norm_mul,
    Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (rf.one_add_ne_zero a)))
      (mul_ne_zero (norm_ne_zero_iff.mpr (h1az a)) (norm_ne_zero_iff.mpr (h1azi a))),
    Real.log_pow, Real.log_mul (norm_ne_zero_iff.mpr (h1az a)) (norm_ne_zero_iff.mpr (h1azi a))]
  push_cast; simp only [z, hz_inv]; ring

/-- Exact Fourier integral representation of the extrapolation length
`extrapolationLength rf` in terms of `diffusionCoeff` and `stepFourier`. -/
theorem extrapolationLength_eq_integral {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    extrapolationLength rf =
      1 + (1 / (4 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (1 / (1 - Real.cos α)) *
          Real.log (2 * diffusionCoeff K ρ * (1 - Real.cos α) / (1 - stepFourier K ρ α)) := by
  let g : Fin (K - 1) → ℝ → ℝ := fun a α ↦ (1 / (1 - Real.cos α)) * (2 * Real.log ‖1 + rf.roots a‖ -
    Real.log ‖1 + rf.roots a * Complex.exp (Complex.I * α)‖ -
    Real.log ‖1 + rf.roots a * Complex.exp (-(Complex.I * α))‖)
  have hg_int : ∀ a : Fin (K - 1), IntervalIntegrable (g a) volume 0 (2 * Real.pi) := fun a ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (integrableOn_root_log_quot (rf.norm_lt_one a))
  have hae : ∀ᵐ α ∂volume, α ∈ Set.uIoc 0 (2 * Real.pi) →
      (1 / (1 - Real.cos α)) *
        Real.log (2 * diffusionCoeff K ρ * (1 - Real.cos α) / (1 - stepFourier K ρ α)) =
        ∑ a : Fin (K - 1), g a α := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := 2 * Real.pi))] with α hα hmem
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmem
    rw [log_diffusion_ratio_eq hρ rf hmem.1 (lt_of_le_of_ne hmem.2 hα), Finset.mul_sum]
  rw [extrapolationLength_def, intervalIntegral.integral_congr_ae hae,
    intervalIntegral_finset_sum Finset.univ g fun a _ ↦ hg_int a, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦
    (integral_inv_one_sub_cos_mul_root_log (rf.norm_lt_one a)).symm

/-- Uniqueness of `extrapolationLength rf` across all choices of `RootFactorization K ρ`. -/
theorem extrapolationLength_eq_of_rootFactorization {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf₁ rf₂ : RootFactorization K ρ) :
    extrapolationLength rf₁ = extrapolationLength rf₂ := by
  rw [extrapolationLength_eq_integral hρ rf₁, extrapolationLength_eq_integral hρ rf₂]

/-- Extrapolation length of the symmetric discrete uniform walk of range `K ≥ 1`. -/
noncomputable def uniformExtrapLength (K : ℕ) (hK : 1 ≤ K) : ℝ :=
  extrapolationLength (exists_rootFactorization (uniformStepDist_isSymmFiniteRangeStepDist hK)).some

/-- Unfolding lemma for `uniformExtrapLength`. -/
theorem uniformExtrapLength_def (K : ℕ) (hK : 1 ≤ K) :
    uniformExtrapLength K hK =
      extrapolationLength
        (exists_rootFactorization (uniformStepDist_isSymmFiniteRangeStepDist hK)).some := by
  rfl

/-- Independence of `extrapolationLength rf` from the root factorization for `uniformStepDist K`. -/
theorem extrapolationLength_uniformStepDist_eq_uniformExtrapLength {K : ℕ} (hK : 1 ≤ K)
    (rf : RootFactorization K (uniformStepDist K)) :
    extrapolationLength rf = uniformExtrapLength K hK :=
  extrapolationLength_eq_of_rootFactorization (uniformStepDist_isSymmFiniteRangeStepDist hK) rf _

end

end Papers.arxiv_2510_17329
