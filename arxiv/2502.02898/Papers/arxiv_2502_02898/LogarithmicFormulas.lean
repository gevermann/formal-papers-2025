module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Results
   on Logarithmic Coefficients for the Class of Bounded Turning Functions", arXiv:2502.02898v1,
   https://arxiv.org/abs/2502.02898v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Higher Logarithmic Coefficients, Hankel Determinants, and Fourth-Order Schur Formulas

This module establishes explicit Taylor-coefficient formulas for the first four logarithmic
coefficients $\gamma_1, \gamma_2, \gamma_3, \gamma_4$, the fourth Taylor coefficient of the local
holomorphic inverse, the first three inverse logarithmic coefficients $\Gamma_1, \Gamma_2$, and
$\Gamma_3$, the second Hankel determinants $H_{2,1}(F_f/2)$ and $H_{2,1}(F_{f^{-1}}/2)$, and the
fourth-order Carathéodory–Schur parameterization for normalized Carathéodory functions with real
nonnegative first coefficient. All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to equations `(2.2)`, `(2.3)`, `(3.2)`, `(3.4)`, `(3.5)`, and Lemma A
(eqs. `(2.5)`–`(2.7)`, extended to fourth order via Carathéodory–Schur parameterization) in
`arXiv:2502.02898v1`:

- `logCoeff_one_eq`, `logCoeff_two_eq`, `logCoeff_three_eq`, `logCoeff_four_eq`: `(2.2)`.
- `logHankelTwoOne`, `logHankelTwoOne_eq`: `(2.3)`.
- `taylorCoeffZero_four_localInv`: `(3.2)`.
- `invLogCoeff_one_eq`, `invLogCoeff_two_eq`, `invLogCoeff_three_eq`: `(3.4)`.
- `invLogHankelTwoOne`, `invLogHankelTwoOne_eq`: `(3.5)`.
- `exists_coeff_one_to_four_repr_of_nonneg`: fourth-order Carathéodory–Schur parameterization.
-/

public section

namespace Papers.arxiv_2502_02898

open Complex Filter Metric Set Topology

/-! ### Taylor-coefficient algebraic helpers -/

private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma taylorCoeffZero_four (f : ℂ → ℂ) :
    taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma taylorCoeffZero_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  simp only [taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_const (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  cases n with
  | zero => simp [taylorCoeffZero_def]
  | succ k => simp [taylorCoeffZero_def, iteratedDeriv_const]

private lemma taylorCoeffZero_id (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z) n = if n = 1 then 1 else 0 := by
  simp only [taylorCoeffZero_def, iteratedDeriv_fun_id_zero]
  split_ifs with h
  · subst h; simp
  · simp

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  simp only [taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  simp only [taylorCoeffZero_def, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private lemma taylorCoeffZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z - g z) n = taylorCoeffZero f n - taylorCoeffZero g n := by
  simp only [taylorCoeffZero_def, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne]

private lemma taylorCoeffZero_fun_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  rw [taylorCoeffZero_def, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfni : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [taylorCoeffZero_def]
  field_simp [hfi, hfni, hfn]
  rw [← hch]
  ring

private lemma analyticAt_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  have hdiff : DifferentiableOn ℂ (dslope f 0) (ball 0 r) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr
      fun _ hz ↦ (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (isOpen_ball.mem_nhds h0)

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (n : ℕ) :
    taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  have hfeq : f = fun z ↦ z * dslope f 0 z := funext fun z ↦ by
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h
    exact h.symm
  have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hmul := taylorCoeffZero_fun_mul hid (analyticAt_dslope_zero hf) (n + 1)
  rw [← hfeq] at hmul
  rw [hmul, Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    simp [taylorCoeffZero_id, hi]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

/-! ### Higher logarithmic and inverse logarithmic coefficient formulas -/

private lemma logCoeff_one_to_four_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (hg' : deriv g 0 = 1) :
    logCoeff g 1 = taylorCoeffZero g 2 / 2 ∧
      logCoeff g 2 = (taylorCoeffZero g 3 - taylorCoeffZero g 2 ^ 2 / 2) / 2 ∧
      logCoeff g 3 =
        (taylorCoeffZero g 4 - taylorCoeffZero g 2 * taylorCoeffZero g 3 +
          taylorCoeffZero g 2 ^ 3 / 3) / 2 ∧
      logCoeff g 4 =
        (taylorCoeffZero g 5 - taylorCoeffZero g 2 * taylorCoeffZero g 4 +
          taylorCoeffZero g 2 ^ 2 * taylorCoeffZero g 3 -
          taylorCoeffZero g 3 ^ 2 / 2 - taylorCoeffZero g 2 ^ 4 / 4) / 2 := by
  set q : ℂ → ℂ := dslope g 0
  set L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hq : AnalyticAt ℂ q 0 := analyticAt_dslope_zero hg
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hg']
  have hq_coeff : ∀ k : ℕ, taylorCoeffZero q k = taylorCoeffZero g (k + 1) :=
    fun k ↦ taylorCoeffZero_dslope_zero hg hg0 k
  have hL_coeff : ∀ k : ℕ, taylorCoeffZero L k = logCoeff g k := fun k ↦ by
    rw [taylorCoeffZero_def, logCoeff_def]
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
    hq.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by rw [hq0]; exact Complex.one_mem_slitPlane))
  have hL_an : AnalyticAt ℂ L 0 := by
    obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp
      (hq.eventually_analyticAt.and hslit_ev)
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    have hdiff : DifferentiableOn ℂ L (ball 0 r) := fun z hz ↦ by
      obtain ⟨hqz, hsz⟩ := hr (Metric.mem_ball.mp hz)
      exact (((Complex.hasDerivAt_log hsz).comp z
        hqz.differentiableAt.hasDerivAt).const_mul (1 / 2 : ℂ)).differentiableAt
        |>.differentiableWithinAt
    exact hdiff.analyticAt (isOpen_ball.mem_nhds h0)
  have hrel : (fun z ↦ (2 : ℂ) * (q z * deriv L z)) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [hq.eventually_analyticAt, hslit_ev] with z hqz hsz
    have hqne : q z ≠ 0 := Complex.slitPlane_ne_zero hsz
    have hLd : deriv L z = (1 / 2 : ℂ) * (deriv q z / q z) := by
      have h := (((Complex.hasDerivAt_log hsz).comp z
        hqz.differentiableAt.hasDerivAt).const_mul (1 / 2 : ℂ)).deriv
      simpa [L, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    rw [hLd]
    field_simp [hqne]
  have hstep : ∀ m : ℕ,
      2 * (∑ i ∈ Finset.range (m + 1),
        taylorCoeffZero q i * (((m - i + 1 : ℕ) : ℂ) * logCoeff g (m - i + 1))) =
        ((m + 1 : ℕ) : ℂ) * taylorCoeffZero q (m + 1) := fun m ↦ by
    have h1 := taylorCoeffZero_congr_nhds hrel m
    rw [taylorCoeffZero_const_mul, taylorCoeffZero_fun_mul hq hL_an.deriv,
      taylorCoeffZero_deriv] at h1
    simpa only [taylorCoeffZero_deriv, hL_coeff] using h1
  have h0 := hstep 0
  have h1 := hstep 1
  have h2 := hstep 2
  have h3 := hstep 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hq_coeff, taylorCoeffZero_one, hg'] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hg1 : logCoeff g 1 = taylorCoeffZero g 2 / 2 := by linear_combination h0 / 2
  have hg2 : logCoeff g 2 = (taylorCoeffZero g 3 - taylorCoeffZero g 2 ^ 2 / 2) / 2 := by
    linear_combination h1 / 2 - taylorCoeffZero g 2 * hg1 / 2
  have hg3 : logCoeff g 3 =
      (taylorCoeffZero g 4 - taylorCoeffZero g 2 * taylorCoeffZero g 3 +
        taylorCoeffZero g 2 ^ 3 / 3) / 2 := by
    linear_combination h2 / 6 - 2 * taylorCoeffZero g 2 * hg2 / 3 -
      taylorCoeffZero g 3 * hg1 / 3
  have hg4 : logCoeff g 4 =
      (taylorCoeffZero g 5 - taylorCoeffZero g 2 * taylorCoeffZero g 4 +
        taylorCoeffZero g 2 ^ 2 * taylorCoeffZero g 3 -
        taylorCoeffZero g 3 ^ 2 / 2 - taylorCoeffZero g 2 ^ 4 / 4) / 2 := by
    linear_combination h3 / 8 - 3 * taylorCoeffZero g 2 * hg3 / 4 -
      taylorCoeffZero g 3 * hg2 / 2 - taylorCoeffZero g 4 * hg1 / 4
  exact ⟨hg1, hg2, hg3, hg4⟩

private lemma analyticAt_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    AnalyticAt ℂ f 0 :=
  hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma analyticAt_of_isLocalInverseAtZero {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 := by
  have han := analyticAt_zero_of_isNormalizedAnalytic hf
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  have hg₀_an : AnalyticAt ℂ (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) 0 := by
    have := han.analyticAt_localInverse hd
    rwa [hf.map_zero] at this
  have hg₀_inv : IsLocalInverseAtZero f (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) :=
    isLocalInverseAtZero_iff.mpr ⟨hg₀_an.differentiableAt,
      by simpa [HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd),
      by have := han.hasStrictDerivAt.eventually_right_inverse hd; rwa [hf.map_zero] at this⟩
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

/-- First logarithmic coefficient formula in terms of the second Taylor coefficient. -/
theorem logCoeff_one_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 1 = taylorCoeffZero f 2 / 2 :=
  (logCoeff_one_to_four_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).1

/-- Second logarithmic coefficient formula in terms of Taylor coefficients. -/
theorem logCoeff_two_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 2 = (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 / 2) / 2 :=
  (logCoeff_one_to_four_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.1

/-- Third logarithmic coefficient formula in terms of Taylor coefficients. -/
theorem logCoeff_three_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 3 =
      (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 2 ^ 3 / 3) / 2 :=
  (logCoeff_one_to_four_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.2.1

/-- Fourth logarithmic coefficient formula in terms of Taylor coefficients. -/
theorem logCoeff_four_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 =
      (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
        taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
        taylorCoeffZero f 3 ^ 2 / 2 - taylorCoeffZero f 2 ^ 4 / 4) / 2 :=
  (logCoeff_one_to_four_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.2.2

/-- Fourth Taylor coefficient of a local holomorphic inverse at `0`. -/
theorem taylorCoeffZero_four_localInv {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 4 =
      -taylorCoeffZero f 4 + 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * taylorCoeffZero f 2 ^ 3 := by
  have hfan : AnalyticAt ℂ f 0 := analyticAt_zero_of_isNormalizedAnalytic hf
  have hgan : AnalyticAt ℂ g 0 := analyticAt_of_isLocalInverseAtZero hf hg
  have hg0 : g 0 = 0 := (isLocalInverseAtZero_iff.mp hg).2.1
  have hfg_ev : (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id := (isLocalInverseAtZero_iff.mp hg).2.2
  have hb1 : taylorCoeffZero g 1 = 1 := by
    rw [taylorCoeffZero_one]; exact hf.deriv_localInv_zero hg
  have hb2 : taylorCoeffZero g 2 = -taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, taylorCoeffZero_two]
    exact hf.iteratedDeriv_two_localInv_zero_div_two hg
  have hb3 : taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, taylorCoeffZero_two, taylorCoeffZero_three]
    exact hf.iteratedDeriv_three_localInv_zero_div_six hg
  have hcomp_an : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F 0 → AnalyticAt ℂ (fun w ↦ F (g w)) 0 :=
    fun hF ↦ (hg0.symm ▸ hF).comp hgan
  have hcomp_deriv : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F 0 →
      deriv (fun w ↦ F (g w)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ deriv F (g w) * deriv g w := by
    intro F hF
    have hF_ev : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ F (g w) :=
      hgan.continuousAt.eventually (hg0.symm ▸ hF.eventually_analyticAt)
    filter_upwards [hF_ev, hgan.eventually_analyticAt] with w hFw hgw
    exact (hFw.differentiableAt.hasDerivAt.comp w hgw.differentiableAt.hasDerivAt).deriv
  set u₁ : ℂ → ℂ := fun w ↦ deriv f (g w)
  set u₂ : ℂ → ℂ := fun w ↦ iteratedDeriv 2 f (g w)
  set u₃ : ℂ → ℂ := fun w ↦ iteratedDeriv 3 f (g w)
  set u₄ : ℂ → ℂ := fun w ↦ iteratedDeriv 4 f (g w)
  have hf2_eq : iteratedDeriv 2 f = deriv (deriv f) := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf3_eq : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := by
    ext z; rw [iteratedDeriv_succ]
  have hf4_eq : iteratedDeriv 4 f = deriv (iteratedDeriv 3 f) := by
    ext z; rw [iteratedDeriv_succ]
  have hf1_an : AnalyticAt ℂ (deriv f) 0 := hfan.deriv
  have hf2_an : AnalyticAt ℂ (iteratedDeriv 2 f) 0 := hf2_eq ▸ hf1_an.deriv
  have hf3_an : AnalyticAt ℂ (iteratedDeriv 3 f) 0 := hf3_eq ▸ hf2_an.deriv
  have hf4_an : AnalyticAt ℂ (iteratedDeriv 4 f) 0 := hf4_eq ▸ hf3_an.deriv
  have hu1_an : AnalyticAt ℂ u₁ 0 := hcomp_an hf1_an
  have hu2_an : AnalyticAt ℂ u₂ 0 := hcomp_an hf2_an
  have hu3_an : AnalyticAt ℂ u₃ 0 := hcomp_an hf3_an
  have hu4_an : AnalyticAt ℂ u₄ 0 := hcomp_an hf4_an
  have hprod1 : (fun w ↦ u₁ w * deriv g w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hcomp_deriv hfan, hfg_ev.eventuallyEq_nhds] with w hdw hev
    rw [← hdw, show (fun z ↦ f (g z)) = f ∘ g from rfl, hev.deriv_eq, deriv_id]
  have hdu1 : deriv u₁ =ᶠ[𝓝 (0 : ℂ)] fun w ↦ u₂ w * deriv g w := by
    simpa only [u₁, u₂, hf2_eq] using hcomp_deriv hf1_an
  have hdu2 : deriv u₂ =ᶠ[𝓝 (0 : ℂ)] fun w ↦ u₃ w * deriv g w := by
    simpa only [u₂, u₃, hf3_eq] using hcomp_deriv hf2_an
  have hdu3 : deriv u₃ =ᶠ[𝓝 (0 : ℂ)] fun w ↦ u₄ w * deriv g w := by
    simpa only [u₃, u₄, hf4_eq] using hcomp_deriv hf3_an
  have hu1_0 : taylorCoeffZero u₁ 0 = 1 := by simp [u₁, taylorCoeffZero_zero, hg0, hf.deriv_zero]
  have hu2_0 : taylorCoeffZero u₂ 0 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_zero, taylorCoeffZero_two]; simp [u₂, hg0]; ring
  have hu3_0 : taylorCoeffZero u₃ 0 = 6 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_zero, taylorCoeffZero_three]; simp [u₃, hg0]; ring
  have hu4_0 : taylorCoeffZero u₄ 0 = 24 * taylorCoeffZero f 4 := by
    rw [taylorCoeffZero_zero, taylorCoeffZero_four]; simp [u₄, hg0]; ring
  have hu3_1 : taylorCoeffZero u₃ 1 = 24 * taylorCoeffZero f 4 := by
    have h := taylorCoeffZero_congr_nhds hdu3 0
    rw [taylorCoeffZero_deriv, taylorCoeffZero_fun_mul hu4_an hgan.deriv] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      taylorCoeffZero_deriv, Nat.cast_one, one_mul, hb1, hu4_0] at h
    simpa using h
  have hu2_1 : taylorCoeffZero u₂ 1 = 6 * taylorCoeffZero f 3 := by
    have h := taylorCoeffZero_congr_nhds hdu2 0
    rw [taylorCoeffZero_deriv, taylorCoeffZero_fun_mul hu3_an hgan.deriv] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      taylorCoeffZero_deriv, Nat.cast_one, one_mul, hb1, hu3_0] at h
    simpa using h
  have hu2_2 : taylorCoeffZero u₂ 2 = 6 * taylorCoeffZero f 3 * taylorCoeffZero g 2 +
      12 * taylorCoeffZero f 4 := by
    have h := taylorCoeffZero_congr_nhds hdu2 1
    rw [taylorCoeffZero_deriv, taylorCoeffZero_fun_mul hu3_an hgan.deriv] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      taylorCoeffZero_deriv, hb1, hu3_0, hu3_1] at h
    norm_num at h
    linear_combination h / 2
  have hu1_1 : taylorCoeffZero u₁ 1 = 2 * taylorCoeffZero f 2 := by
    have h := taylorCoeffZero_congr_nhds hdu1 0
    rw [taylorCoeffZero_deriv, taylorCoeffZero_fun_mul hu2_an hgan.deriv] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      taylorCoeffZero_deriv, Nat.cast_one, one_mul, hb1, hu2_0] at h
    simpa using h
  have hu1_2 : taylorCoeffZero u₁ 2 = 2 * taylorCoeffZero f 2 * taylorCoeffZero g 2 +
      3 * taylorCoeffZero f 3 := by
    have h := taylorCoeffZero_congr_nhds hdu1 1
    rw [taylorCoeffZero_deriv, taylorCoeffZero_fun_mul hu2_an hgan.deriv] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      taylorCoeffZero_deriv, hb1, hu2_0, hu2_1] at h
    norm_num at h
    linear_combination h / 2
  have hu1_3 : taylorCoeffZero u₁ 3 =
      2 * taylorCoeffZero f 2 * taylorCoeffZero g 3 +
        6 * taylorCoeffZero f 3 * taylorCoeffZero g 2 + 4 * taylorCoeffZero f 4 := by
    have h := taylorCoeffZero_congr_nhds hdu1 2
    rw [taylorCoeffZero_deriv, taylorCoeffZero_fun_mul hu2_an hgan.deriv] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      taylorCoeffZero_deriv, hb1, hu2_0, hu2_1, hu2_2] at h
    norm_num at h
    linear_combination h / 3
  have htop := taylorCoeffZero_congr_nhds hprod1 3
  rw [taylorCoeffZero_fun_mul hu1_an hgan.deriv, taylorCoeffZero_const] at htop
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    taylorCoeffZero_deriv, hb1, hu1_0, hu1_1, hu1_2, hu1_3] at htop
  norm_num at htop
  rw [hb2, hb3] at htop
  linear_combination htop / 4

/-- First inverse logarithmic coefficient formula in terms of Taylor coefficients. -/
theorem invLogCoeff_one_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 1 = -taylorCoeffZero f 2 / 2 := by
  rw [taylorCoeffZero_two]
  exact hf.invLogCoeff_one

/-- Second inverse logarithmic coefficient formula in terms of Taylor coefficients. -/
theorem invLogCoeff_two_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 2 = -(taylorCoeffZero f 3 - (3 / 2 : ℂ) * taylorCoeffZero f 2 ^ 2) / 2 := by
  rw [hf.invLogCoeff_two, taylorCoeffZero_two, taylorCoeffZero_three]
  ring

/-- Third inverse logarithmic coefficient formula in terms of Taylor coefficients. -/
theorem invLogCoeff_three_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 3 =
      -(taylorCoeffZero f 4 - 4 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (10 / 3 : ℂ) * taylorCoeffZero f 2 ^ 3) / 2 := by
  set g := localInvZero f
  have hspec : IsLocalInverseAtZero f g := hf.localInvZero_spec
  have hgan : AnalyticAt ℂ g 0 := analyticAt_of_isLocalInverseAtZero hf hspec
  have hg0 : g 0 = 0 := (isLocalInverseAtZero_iff.mp hspec).2.1
  have hg' : deriv g 0 = 1 := hf.deriv_localInv_zero hspec
  have hlog3 := (logCoeff_one_to_four_of_analyticAt hgan hg0 hg').2.2.1
  have hb2 : taylorCoeffZero g 2 = -taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, taylorCoeffZero_two]
    exact hf.iteratedDeriv_two_localInv_zero_div_two hspec
  have hb3 : taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, taylorCoeffZero_two, taylorCoeffZero_three]
    exact hf.iteratedDeriv_three_localInv_zero_div_six hspec
  have hb4 := taylorCoeffZero_four_localInv hf hspec
  rw [invLogCoeff_def, hlog3, hb2, hb3, hb4]
  ring

/-! ### Second Hankel determinants of logarithmic and inverse logarithmic coefficients -/

/-- Second Hankel determinant $H_{2,1}(F_f/2) = \gamma_1 \gamma_3 - \gamma_2^2$ of the logarithmic
coefficients of `f`, instantiated from the canonical `Complex.logHankelDet`. -/
noncomputable abbrev logHankelTwoOne (f : ℂ → ℂ) : ℂ :=
  Complex.logHankelDet f 2 1

/-- Definitional formula for `logHankelTwoOne`. -/
theorem logHankelTwoOne_def :
    logHankelTwoOne = fun f ↦ logCoeff f 1 * logCoeff f 3 - logCoeff f 2 ^ 2 := by
  funext f
  exact Complex.logHankelDet_two_one f

/-- Evaluation formula for `logHankelTwoOne`. -/
theorem logHankelTwoOne_apply (f : ℂ → ℂ) :
    logHankelTwoOne f = logCoeff f 1 * logCoeff f 3 - logCoeff f 2 ^ 2 :=
  Complex.logHankelDet_two_one f

/-- Second Hankel determinant $H_{2,1}(F_{f^{-1}}/2) = \Gamma_1 \Gamma_3 - \Gamma_2^2$ of the
inverse logarithmic coefficients of `f`, instantiated from the canonical
`Complex.invLogHankelDet`. -/
noncomputable abbrev invLogHankelTwoOne (f : ℂ → ℂ) : ℂ :=
  Complex.invLogHankelDet f 2 1

/-- Definitional formula for `invLogHankelTwoOne`. -/
theorem invLogHankelTwoOne_def :
    invLogHankelTwoOne = fun f ↦ invLogCoeff f 1 * invLogCoeff f 3 - invLogCoeff f 2 ^ 2 := by
  funext f
  exact Complex.invLogHankelDet_two_one f

/-- Evaluation formula for `invLogHankelTwoOne`. -/
theorem invLogHankelTwoOne_apply (f : ℂ → ℂ) :
    invLogHankelTwoOne f = invLogCoeff f 1 * invLogCoeff f 3 - invLogCoeff f 2 ^ 2 :=
  Complex.invLogHankelDet_two_one f

/-- Taylor-coefficient expression for the logarithmic second Hankel determinant. -/
theorem logHankelTwoOne_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logHankelTwoOne f =
      (1 / 48 : ℂ) *
        (taylorCoeffZero f 2 ^ 4 - 12 * taylorCoeffZero f 3 ^ 2 +
          12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) :=
  hf.logHankelDet_two_one_eq_taylorCoeffZero

/-- Taylor-coefficient expression for the inverse logarithmic second Hankel determinant. -/
theorem invLogHankelTwoOne_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogHankelTwoOne f =
      (1 / 48 : ℂ) *
        (13 * taylorCoeffZero f 2 ^ 4 - 12 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
          12 * taylorCoeffZero f 3 ^ 2 + 12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) :=
  hf.invLogHankelDet_two_one_eq_taylorCoeffZero

/-! ### Fourth-order Carathéodory–Schur parameterization -/

/-- Fourth-order Carathéodory–Schur parameterization for normalized Carathéodory functions whose
first Taylor coefficient is real and nonnegative, derived from
`Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_repr`. -/
theorem exists_coeff_one_to_four_repr_of_nonneg {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (him : (deriv p 0).im = 0) (hre : 0 ≤ (deriv p 0).re) :
    ∃ (t₁ : ℝ) (t₂ t₃ t₄ : ℂ),
      0 ≤ t₁ ∧ t₁ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      taylorCoeffZero p 1 = 2 * (t₁ : ℂ) ∧
      taylorCoeffZero p 2 = 2 * (t₁ : ℂ) ^ 2 + 2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * t₂ ∧
      taylorCoeffZero p 3 =
        2 * (t₁ : ℂ) ^ 3 + 4 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) * t₂ -
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) * t₂ ^ 2 +
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ ∧
      taylorCoeffZero p 4 =
        2 * (t₁ : ℂ) ^ 4 + 6 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) ^ 2 * t₂ +
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - 3 * t₁ ^ 2 : ℝ) : ℂ) * t₂ ^ 2 +
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) ^ 2 * t₂ ^ 3 +
          4 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) * (1 - t₂) * t₃ -
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₂ * t₃ ^ 2 +
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ := by
  obtain ⟨z₁, t₂, t₃, t₄, hz₁, ht₂, ht₃, ht₄, hc1, hc2, hc3, hc4⟩ :=
    hp.exists_coeff_one_to_four_repr
  have hd1 : deriv p 0 = 2 * z₁ := by simpa only [taylorCoeffZero_one] using hc1
  have hz₁_im : z₁.im = 0 := by
    have := congrArg Complex.im hd1
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at this
    linarith
  have hz₁_re : 0 ≤ z₁.re := by
    have := congrArg Complex.re hd1
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at this
    linarith
  set t₁ : ℝ := z₁.re
  have hz₁_eq : z₁ = (t₁ : ℂ) := Complex.ext rfl (by simp [hz₁_im])
  have hz₁_norm : ‖z₁‖ = t₁ := by
    rw [hz₁_eq, Complex.norm_real, Real.norm_of_nonneg hz₁_re]
  have hz₁_le : t₁ ≤ 1 := by rwa [← hz₁_norm]
  refine ⟨t₁, t₂, t₃, t₄, hz₁_re, hz₁_le, ht₂, ht₃, ht₄, ?_, ?_, ?_, ?_⟩
  · rw [hc1, hz₁_eq]
  · rw [hc2, hz₁_norm, hz₁_eq]
  · rw [hc3, hz₁_norm, hz₁_eq, Complex.conj_ofReal]
  · rw [hc4, hz₁_norm, hz₁_eq, Complex.conj_ofReal]
    push_cast
    ring

end Papers.arxiv_2502_02898
