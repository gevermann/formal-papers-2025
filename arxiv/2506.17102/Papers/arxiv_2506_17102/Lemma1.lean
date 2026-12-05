module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2506_17102.FundamentalMatrix

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential $L_2$ Estimates, Column Orthogonalization, and Lemma 1

Formalization of equations `(4)`–`(26)` and Lemma 1 of Alexander Makin, *"On a necessary
condition of convergence of spectral expansions corresponding to the Dirac operators"*
(`arXiv:2506.17102v1`, lines 180–490), proved under standard Lean axioms:

* Exponential $L_2(0, \pi)$ norm bounds `(4)`–`(5)` on $\mathrm{Im}\,\lambda > -r$
  (`norm_expPlusVec_bounds`, `norm_expMinusVec_bounds`).
* Entrywise and columnwise $\mathbb{H}$-norm bounds `(6)`–`(11)` and dual bounds `(10*)`–`(11*)`
  for $Y_\pm(x, \lambda)$ and $Z_\mp(x, \lambda)$ (`fundEntry`, `fundCol`).
* Column inner-product decay `(14)`, AM–GM weight inequality `(15)`, and linear-combination lower
  bounds `(12)`–`(19)` and `(18*)`–`(19*)` (`fundCol_comb_lower_bounds`,
  `adjointFundCol_comb_lower_bounds`).
* Cross-inner product bounds `(20)`–`(26)` (`diracInner_fundCol_adjointFundCol_o1`,
  `diracInner_solution_le_eps_mul_norms`) and **Lemma 1** (`lemma1_upper`, `lemma1_uniform`,
  `lemma1`), plus an explicit non-vacuous witness (`lemma1_nonvacuous_witness`).
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Exponential $L_2(0, \pi)$ vectors and bounds `(4)`–`(5)` -/

/-- The exponential function $x \mapsto e^{i\lambda x}$ embedded in $L_2(0, \pi)$. -/
def expPlusVec (lam : ℂ) : L2Dirac :=
  ofContinuousOn1 (fun x : ℝ ↦ Complex.exp (Complex.I * lam * (x : ℂ)))
    (Continuous.continuousOn (by fun_prop))

/-- Definitional characterization of `expPlusVec`. -/
theorem expPlusVec_def (lam : ℂ) :
    expPlusVec lam = ofContinuousOn1 (fun x : ℝ ↦ Complex.exp (Complex.I * lam * (x : ℂ)))
      (Continuous.continuousOn (by fun_prop)) := by
  rw [expPlusVec]

/-- The exponential function $x \mapsto e^{-i\lambda x}$ embedded in $L_2(0, \pi)$. -/
def expMinusVec (lam : ℂ) : L2Dirac :=
  ofContinuousOn1 (fun x : ℝ ↦ Complex.exp (-Complex.I * lam * (x : ℂ)))
    (Continuous.continuousOn (by fun_prop))

/-- Definitional characterization of `expMinusVec`. -/
theorem expMinusVec_def (lam : ℂ) :
    expMinusVec lam = ofContinuousOn1 (fun x : ℝ ↦ Complex.exp (-Complex.I * lam * (x : ℂ)))
      (Continuous.continuousOn (by fun_prop)) := by
  rw [expMinusVec]

private lemma norm_exp_I_mul_sq (lam : ℂ) (x : ℝ) :
    ‖Complex.exp (Complex.I * lam * (x : ℂ))‖ ^ 2 = Real.exp (-2 * lam.im * x) := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]; congr 1; simp [Complex.mul_re]; ring

private lemma norm_exp_neg_I_mul_sq (lam : ℂ) (x : ℝ) :
    ‖Complex.exp (-Complex.I * lam * (x : ℂ))‖ ^ 2 = Real.exp (2 * lam.im * x) := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]; congr 1; simp [Complex.mul_re]; ring

/-- Integral formula for `‖expPlusVec lam‖ ^ 2` on $(0, \pi)$. -/
theorem norm_expPlusVec_sq (lam : ℂ) :
    ‖expPlusVec lam‖ ^ 2 = ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * lam.im * x) := by
  rw [expPlusVec_def, norm_ofContinuousOn1_sq]
  exact intervalIntegral.integral_congr fun x _ ↦ norm_exp_I_mul_sq lam x

/-- Integral formula for `‖expMinusVec lam‖ ^ 2` on $(0, \pi)$. -/
theorem norm_expMinusVec_sq (lam : ℂ) :
    ‖expMinusVec lam‖ ^ 2 = ∫ x in (0 : ℝ)..Real.pi, Real.exp (2 * lam.im * x) := by
  rw [expMinusVec_def, norm_ofContinuousOn1_sq]
  exact intervalIntegral.integral_congr fun x _ ↦ norm_exp_neg_I_mul_sq lam x

private lemma integral_exp_mul_eq (c : ℝ) (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..Real.pi, Real.exp (c * x) = (Real.exp (c * Real.pi) - 1) / c := by
  have hF : ∀ x ∈ Set.uIcc 0 Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul c).exp.div_const c).congr_deriv
      (by simp only [id_eq]; field_simp [hc])
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (c * x)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (c * x)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma integral_exp_pos_shift (η : ℝ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.exp (2 * η * x) =
      Real.exp (2 * Real.pi * η) * ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ Real.exp (2 * η * t)) Real.pi (a := 0) (b := Real.pi)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Symmetry `‖expPlusVec (star lam)‖ = ‖expMinusVec lam‖`. -/
theorem norm_expPlusVec_star (lam : ℂ) : ‖expPlusVec (star lam)‖ = ‖expMinusVec lam‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_expPlusVec_sq, norm_expMinusVec_sq]
  simp [Complex.conj_im]

/-- Symmetry `‖expMinusVec (star lam)‖ = ‖expPlusVec lam‖`. -/
theorem norm_expMinusVec_star (lam : ℂ) :
    ‖expMinusVec (star lam)‖ = ‖expPlusVec lam‖ := by
  simpa only [star_star] using (norm_expPlusVec_star (star lam)).symm

/-- Scaling relation `‖expMinusVec lam‖ ^ 2 = exp (2 * π * Im λ) * ‖expPlusVec lam‖ ^ 2`. -/
theorem norm_expMinusVec_sq_eq (lam : ℂ) :
    ‖expMinusVec lam‖ ^ 2 = Real.exp (2 * Real.pi * lam.im) * ‖expPlusVec lam‖ ^ 2 := by
  rw [norm_expMinusVec_sq, norm_expPlusVec_sq, integral_exp_pos_shift]

private lemma integral_const_le_of_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 Real.pi)
    {c : ℝ} (hpt : ∀ x ∈ Icc 0 Real.pi, c ≤ f x) :
    c * Real.pi ≤ ∫ x in (0 : ℝ)..Real.pi, f x :=
  calc c * Real.pi = ∫ _ in (0 : ℝ)..Real.pi, c := by simp [smul_eq_mul, mul_comm]
    _ ≤ ∫ x in (0 : ℝ)..Real.pi, f x :=
        intervalIntegral.integral_mono_on Real.pi_pos.le intervalIntegrable_const hf hpt

private lemma integral_le_const_of_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 Real.pi)
    {c : ℝ} (hpt : ∀ x ∈ Icc 0 Real.pi, f x ≤ c) :
    ∫ x in (0 : ℝ)..Real.pi, f x ≤ c * Real.pi :=
  calc ∫ x in (0 : ℝ)..Real.pi, f x
    _ ≤ ∫ _ in (0 : ℝ)..Real.pi, c :=
        intervalIntegral.integral_mono_on Real.pi_pos.le hf intervalIntegrable_const hpt
    _ = c * Real.pi := by simp [smul_eq_mul, mul_comm]

private lemma integral_exp_neg_bounds {r η : ℝ} (hr : 0 < r) (hη : -r < η) :
    let A := min (Real.pi * Real.exp (-2 * Real.pi)) (1 / 4)
    let B := max (Real.pi * Real.exp (2 * r * Real.pi) * (Real.sqrt r + 1) ^ 2)
      (max (4 * Real.pi) 2)
    A / (Real.sqrt |η| + 1) ^ 2 ≤ ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) ∧
      ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) ≤ B / (Real.sqrt |η| + 1) ^ 2 := by
  intro A B
  have hA_pi : A ≤ Real.pi * Real.exp (-2 * Real.pi) := min_le_left _ _
  have hA_q : A ≤ 1 / 4 := min_le_right _ _
  have hB1 : Real.pi * Real.exp (2 * r * Real.pi) * (Real.sqrt r + 1) ^ 2 ≤ B := le_max_left _ _
  have hB2 : 4 * Real.pi ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hA_pos : 0 < A := lt_min (by positivity) (by norm_num)
  have hden_pos : 0 < (Real.sqrt |η| + 1) ^ 2 := by positivity
  have hint_exp : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-2 * η * x)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-2 * η * x)).intervalIntegrable 0 Real.pi
  have hden_ge_one : 1 ≤ (Real.sqrt |η| + 1) ^ 2 := by
    nlinarith [Real.sqrt_nonneg |η|]
  by_cases h0 : η ≤ 0
  · have h_abs_le : |η| ≤ r := by rw [abs_of_nonpos h0]; linarith
    have hlo : Real.pi ≤ ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) := by
      simpa using integral_const_le_of_le hint_exp (c := 1)
        fun x hx ↦ Real.one_le_exp_iff.mpr (by nlinarith [hx.1, hx.2])
    have hhi : ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) ≤
        Real.pi * Real.exp (2 * r * Real.pi) := by
      simpa [mul_comm] using integral_le_const_of_le hint_exp (c := Real.exp (2 * r * Real.pi))
        fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
    have hden_le : (Real.sqrt |η| + 1) ^ 2 ≤ (Real.sqrt r + 1) ^ 2 := by
      have hs := Real.sqrt_le_sqrt h_abs_le
      nlinarith [Real.sqrt_nonneg |η|, Real.sqrt_nonneg r]
    have hA_le_pi : A ≤ Real.pi := hA_pi.trans
      (mul_le_of_le_one_right Real.pi_pos.le
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) :=
      hA_pos.le.trans (hA_le_pi.trans hlo)
    refine ⟨(div_le_iff₀ hden_pos).mpr
        ((hA_le_pi.trans hlo).trans (le_mul_of_one_le_right hint_nn hden_ge_one)),
      (le_div_iff₀ hden_pos).mpr ((mul_le_mul hhi hden_le hden_pos.le (by positivity)).trans hB1)⟩
  · push Not at h0
    have h_abs : |η| = η := abs_of_pos h0
    by_cases h1 : η ≤ 1
    · have hlo : Real.pi * Real.exp (-2 * Real.pi) ≤
          ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) := by
        simpa [mul_comm] using integral_const_le_of_le hint_exp (c := Real.exp (-2 * Real.pi))
          fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, Real.pi_pos])
      have hhi : ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) ≤ Real.pi := by
        simpa using integral_le_const_of_le hint_exp (c := 1)
          fun x hx ↦ Real.exp_le_one_iff.mpr (by nlinarith [hx.1, hx.2])
      have hden_le : (Real.sqrt |η| + 1) ^ 2 ≤ 4 := by
        have hs : Real.sqrt |η| ≤ 1 := by rw [h_abs]; exact Real.sqrt_le_one.mpr h1
        nlinarith [Real.sqrt_nonneg |η|]
      have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * η * x) :=
        hA_pos.le.trans (hA_pi.trans hlo)
      refine ⟨(div_le_iff₀ hden_pos).mpr
          ((hA_pi.trans hlo).trans (le_mul_of_one_le_right hint_nn hden_ge_one)),
        (le_div_iff₀ hden_pos).mpr
          ((mul_le_mul hhi hden_le hden_pos.le Real.pi_pos.le).trans (by linarith))⟩
    · push Not at h1
      have hc_ne : -2 * η ≠ 0 := by linarith
      rw [integral_exp_mul_eq (-2 * η) hc_ne,
        show (Real.exp (-2 * η * Real.pi) - 1) / (-2 * η) =
          (1 - Real.exp (-2 * Real.pi * η)) / (2 * η) by field_simp [hc_ne]; ring]
      have hexp_half : Real.exp (-2 * Real.pi * η) ≤ 1 / 2 := by
        have hinv : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
        exact (Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi])).trans hinv
      have hsqrt_ge : 1 ≤ Real.sqrt η := Real.one_le_sqrt.mpr h1.le
      have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt h0.le
      have hden_ge : η ≤ (Real.sqrt |η| + 1) ^ 2 := by rw [h_abs]; nlinarith [Real.sqrt_nonneg η]
      have hden_le : (Real.sqrt |η| + 1) ^ 2 ≤ 4 * η := by
        rw [h_abs]; nlinarith [Real.sqrt_nonneg η]
      refine ⟨?_, ?_⟩
      · have h_lo : 1 / (4 * η) ≤ (1 - Real.exp (-2 * Real.pi * η)) / (2 * η) := by
          rw [show (1 : ℝ) / (4 * η) = (1 / 2) / (2 * η) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h_den : A / (Real.sqrt |η| + 1) ^ 2 ≤ 1 / (4 * η) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hA_q (by positivity : 0 ≤ 4 * η)]
        exact h_den.trans h_lo
      · have h_hi : (1 - Real.exp (-2 * Real.pi * η)) / (2 * η) ≤ 1 / (2 * η) :=
          div_le_div_of_nonneg_right
            (by linarith [Real.exp_pos (-2 * Real.pi * η)]) (by positivity)
        have h_den : 1 / (2 * η) ≤ B / (Real.sqrt |η| + 1) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
        exact h_hi.trans h_den

private lemma expVec_common_bounds {r : ℝ} (hr : 0 < r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ lam : ℂ, -r < lam.im →
      (c₁ / (Real.sqrt |lam.im| + 1) ≤ ‖expPlusVec lam‖ ∧
        ‖expPlusVec lam‖ ≤ c₂ / (Real.sqrt |lam.im| + 1)) ∧
      (c₁ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ≤ ‖expMinusVec lam‖ ∧
        ‖expMinusVec lam‖ ≤ c₂ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) := by
  let A := min (Real.pi * Real.exp (-2 * Real.pi)) (1 / 4)
  let B := max (Real.pi * Real.exp (2 * r * Real.pi) * (Real.sqrt r + 1) ^ 2)
    (max (4 * Real.pi) 2)
  let A' := Real.exp (-4 * Real.pi * r) * A
  have hA : 0 < A := lt_min (by positivity) (by norm_num)
  have hA' : 0 < A' := mul_pos (Real.exp_pos _) hA
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hA'_le : A' ≤ A :=
    mul_le_of_le_one_left hA.le (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
  refine ⟨Real.sqrt A', Real.sqrt_pos.mpr hA', Real.sqrt B, Real.sqrt_pos.mpr hB,
    fun lam him ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := integral_exp_neg_bounds hr him
  rw [← norm_expPlusVec_sq lam] at hlo hhi
  have hden_nn : 0 ≤ Real.sqrt |lam.im| + 1 := by positivity
  have hden_pos : 0 < (Real.sqrt |lam.im| + 1) ^ 2 := by positivity
  have hp_lo : Real.sqrt A' / (Real.sqrt |lam.im| + 1) ≤ ‖expPlusVec lam‖ := by
    rw [← Real.sqrt_sq hden_nn, ← Real.sqrt_div hA'.le, Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, (div_le_div_of_nonneg_right hA'_le hden_pos.le).trans hlo⟩
  have hp_hi : ‖expPlusVec lam‖ ≤ Real.sqrt B / (Real.sqrt |lam.im| + 1) := by
    have := Real.sqrt_le_sqrt hhi
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div hB.le, Real.sqrt_sq hden_nn] at this
  have hexp_lo : Real.exp (-4 * Real.pi * r) * Real.exp (2 * Real.pi * |lam.im|) ≤
      Real.exp (2 * Real.pi * lam.im) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt 0 lam.im with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith [Real.pi_pos]
    · rw [abs_of_neg h0]; nlinarith [Real.pi_pos]
  have hexp_hi : Real.exp (2 * Real.pi * lam.im) ≤ Real.exp (2 * Real.pi * |lam.im|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have hexp_sq : Real.exp (2 * Real.pi * |lam.im|) = Real.exp (Real.pi * |lam.im|) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hm_lo_sq : A' * Real.exp (Real.pi * |lam.im|) ^ 2 / (Real.sqrt |lam.im| + 1) ^ 2 ≤
      ‖expMinusVec lam‖ ^ 2 := by
    rw [norm_expMinusVec_sq_eq, ← hexp_sq,
      show A' * Real.exp (2 * Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2 =
        (Real.exp (-4 * Real.pi * r) * Real.exp (2 * Real.pi * |lam.im|)) *
          (A / (Real.sqrt |lam.im| + 1) ^ 2) by dsimp [A']; ring]
    exact mul_le_mul hexp_lo hlo (by positivity) (Real.exp_pos _).le
  have hm_hi_sq : ‖expMinusVec lam‖ ^ 2 ≤
      B * Real.exp (Real.pi * |lam.im|) ^ 2 / (Real.sqrt |lam.im| + 1) ^ 2 := by
    rw [norm_expMinusVec_sq_eq, ← hexp_sq,
      show B * Real.exp (2 * Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2 =
        Real.exp (2 * Real.pi * |lam.im|) * (B / (Real.sqrt |lam.im| + 1) ^ 2) by ring]
    exact mul_le_mul hexp_hi hhi (by positivity) (Real.exp_pos _).le
  have hm_lo := Real.sqrt_le_sqrt hm_lo_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity),
    Real.sqrt_mul hA'.le, Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq hden_nn] at hm_lo
  have hm_hi := Real.sqrt_le_sqrt hm_hi_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity),
    Real.sqrt_mul hB.le, Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq hden_nn] at hm_hi
  exact ⟨⟨hp_lo, hp_hi⟩, ⟨hm_lo, hm_hi⟩⟩

/-- **Equation `(4)`**: $L_2(0, \pi)$ norm bounds for $e^{i\lambda x}$
on $\mathrm{Im}\,\lambda > -r$. -/
theorem norm_expPlusVec_bounds {r : ℝ} (hr : 0 < r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ lam : ℂ, -r < lam.im →
      c₁ / (Real.sqrt |lam.im| + 1) ≤ ‖expPlusVec lam‖ ∧
        ‖expPlusVec lam‖ ≤ c₂ / (Real.sqrt |lam.im| + 1) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := expVec_common_bounds hr
  exact ⟨c₁, hc₁, c₂, hc₂, fun lam him ↦ (h lam him).1⟩

/-- **Equation `(5)`**: $L_2(0, \pi)$ norm bounds for $e^{-i\lambda x}$
on $\mathrm{Im}\,\lambda > -r$. -/
theorem norm_expMinusVec_bounds {r : ℝ} (hr : 0 < r) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ lam : ℂ, -r < lam.im →
      c₁ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ≤ ‖expMinusVec lam‖ ∧
        ‖expMinusVec lam‖ ≤ c₂ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := expVec_common_bounds hr
  exact ⟨c₁, hc₁, c₂, hc₂, fun lam him ↦ (h lam him).2⟩

/-! ### Fundamental matrix entries and column bounds `(6)`–`(11)` and `(10*)`–`(11*)` -/

/-- Continuity of each matrix entry $Y_{\pm,jk}(\cdot, \lambda)$ on $[0, \pi]$. -/
theorem DiracAsymptoticFundMat.mat_continuousOn {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus)
    {lam : ℂ} (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0)
    (j k : Fin 2) : ContinuousOn (fun x ↦ F.mat lam j k x) (Icc 0 Real.pi) := by
  have heP : ContinuousOn (fun x : ℝ ↦ Complex.exp (Complex.I * lam * (x : ℂ))) (Icc 0 Real.pi) :=
    Continuous.continuousOn (by fun_prop)
  have heM : ContinuousOn (fun x : ℝ ↦ Complex.exp (-Complex.I * lam * (x : ℂ)))
      (Icc 0 Real.pi) := Continuous.continuousOn (by fun_prop)
  fin_cases j <;> fin_cases k
  · exact (funext (F.mat_eq_zero_zero lam)) ▸
      (continuousOn_const.add (F.rem_continuousOn lam hlam 0 0)).mul heP
  · exact (funext (F.mat_eq_zero_one lam)) ▸ (F.rem_continuousOn lam hlam 0 1).mul heM
  · exact (funext (F.mat_eq_one_zero lam)) ▸ (F.rem_continuousOn lam hlam 1 0).mul heP
  · exact (funext (F.mat_eq_one_one lam)) ▸
      (continuousOn_const.add (F.rem_continuousOn lam hlam 1 1)).mul heM

/-- The $(j, k)$-th entry $Y_{\pm,jk}(\cdot, \lambda)$ embedded in $L_2(0, \pi)$. -/
def fundEntry {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0)
    (j k : Fin 2) : L2Dirac :=
  ofContinuousOn1 (fun x ↦ F.mat lam j k x) (F.mat_continuousOn hlam j k)

/-- Definitional characterization of `fundEntry`. -/
theorem fundEntry_def {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0) (j k : Fin 2) :
    fundEntry F lam hlam j k =
      ofContinuousOn1 (fun x ↦ F.mat lam j k x) (F.mat_continuousOn hlam j k) := by
  rw [fundEntry]

/-- The $k$-th column $Y_\pm^{[k]}(\cdot, \lambda)$ embedded in $\mathbb{H}$. -/
def fundCol {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0)
    (k : Fin 2) : DiracHilbert :=
  ofContinuousOn (fun j x ↦ F.mat lam j k x) (fun j ↦ F.mat_continuousOn hlam j k)

/-- Definitional characterization of `fundCol`. -/
theorem fundCol_def {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0) (k : Fin 2) :
    fundCol F lam hlam k =
      ofContinuousOn (fun j x ↦ F.mat lam j k x) (fun j ↦ F.mat_continuousOn hlam j k) := by
  rw [fundCol]

/-- Component projection of `fundCol` equals `fundEntry`. -/
@[simp] theorem fundCol_ofLp {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0) (k j : Fin 2) :
    (fundCol F lam hlam k).ofLp j = fundEntry F lam hlam j k := by
  rw [fundCol, fundEntry, ofContinuousOn_ofLp]

/-- Every column `fundCol F lam hlam k` is an $L_2$-domain solution of the Dirac system `(1)`. -/
theorem fundCol_isDiracSolution {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0) (k : Fin 2) :
    IsDiracSolution P Q lam (fundCol F lam hlam k) :=
  (isDiracSolution_iff_exists_ac P Q lam (fundCol F lam hlam k)).mpr
    ⟨fun j x ↦ F.mat lam j k x, fun j ↦ F.mat_continuousOn hlam j k,
      F.col_isDiracACSolution lam hlam k, fundCol_def F lam hlam k⟩

/-- Conjugation preserves the dual $\Omega_\pm / \Omega_\mp$ domain membership. -/
theorem star_mem_if_omega_iff {isPlus : Bool} {r lam0 : ℝ} {lam : ℂ} :
    star lam ∈ (if !isPlus then omegaPlus r lam0 else omegaMinus r lam0) ↔
      lam ∈ (if isPlus then omegaPlus r lam0 else omegaMinus r lam0) := by
  cases isPlus <;> [exact star_mem_omegaPlus_iff; exact star_mem_omegaMinus_iff]

/-- Every column of $Z_\mp(x, \bar{\lambda})$ is an $L_2$-domain solution of `(1*)`. -/
theorem adjointFundCol_isAdjointDiracSolution {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0 (!isPlus)) (lam : ℂ)
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0) (k : Fin 2) :
    IsAdjointDiracSolution P Q lam
      (fundCol Z (star lam) (star_mem_if_omega_iff.mpr hlam) k) :=
  fundCol_isDiracSolution Z (star lam) (star_mem_if_omega_iff.mpr hlam) k

private lemma norm_l2_le_mul_of_pointwise {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 Real.pi))
    (hv : ContinuousOn v (Icc 0 Real.pi)) {c : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ x ∈ Icc 0 Real.pi, ‖u x‖ ≤ c * ‖v x‖) :
    ‖ofContinuousOn1 u hu‖ ≤ c * ‖ofContinuousOn1 v hv‖ := by
  have hsq : ‖ofContinuousOn1 u hu‖ ^ 2 ≤ (c * ‖ofContinuousOn1 v hv‖) ^ 2 := by
    rw [norm_ofContinuousOn1_sq, mul_pow, norm_ofContinuousOn1_sq,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hu.norm.pow 2 |>.intervalIntegrable_of_Icc Real.pi_pos.le)
      ((hv.norm.pow 2 |>.const_mul (c ^ 2)).intervalIntegrable_of_Icc Real.pi_pos.le)
      fun x hx ↦ ?_
    calc ‖u x‖ ^ 2 ≤ (c * ‖v x‖) ^ 2 := by gcongr; exact hpt x hx
      _ = c ^ 2 * ‖v x‖ ^ 2 := by ring
  nlinarith [norm_nonneg (ofContinuousOn1 u hu),
    mul_nonneg hc (norm_nonneg (ofContinuousOn1 v hv))]

private lemma norm_fundEntry_bounds_of_rem {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) {lam : ℂ}
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hrem : ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖F.rem lam j k x‖ ≤ δ) :
    (1 - δ) * ‖expPlusVec lam‖ ≤ ‖fundEntry F lam hlam 0 0‖ ∧
    ‖fundEntry F lam hlam 0 0‖ ≤ (1 + δ) * ‖expPlusVec lam‖ ∧
    (1 - δ) * ‖expMinusVec lam‖ ≤ ‖fundEntry F lam hlam 1 1‖ ∧
    ‖fundEntry F lam hlam 1 1‖ ≤ (1 + δ) * ‖expMinusVec lam‖ ∧
    ‖fundEntry F lam hlam 1 0‖ ≤ δ * ‖expPlusVec lam‖ ∧
    ‖fundEntry F lam hlam 0 1‖ ≤ δ * ‖expMinusVec lam‖ := by
  have heP : ContinuousOn (fun x : ℝ ↦ Complex.exp (Complex.I * lam * (x : ℂ))) (Icc 0 Real.pi) :=
    Continuous.continuousOn (by fun_prop)
  have heM : ContinuousOn (fun x : ℝ ↦ Complex.exp (-Complex.I * lam * (x : ℂ)))
      (Icc 0 Real.pi) := Continuous.continuousOn (by fun_prop)
  have h1_rem (j k : Fin 2) (x : ℝ) (hx : x ∈ Icc 0 Real.pi) :
      1 - δ ≤ ‖1 + F.rem lam j k x‖ ∧ ‖1 + F.rem lam j k x‖ ≤ 1 + δ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-F.rem lam j k x)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
    exact ⟨by linarith [hrem j k x hx],
      (norm_add_le (1 : ℂ) (F.rem lam j k x)).trans (by simpa using hrem j k x hx)⟩
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h_lower (u e : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 Real.pi))
      (he : ContinuousOn e (Icc 0 Real.pi)) (hpt : ∀ x ∈ Icc 0 Real.pi, (1 - δ) * ‖e x‖ ≤ ‖u x‖) :
      (1 - δ) * ‖ofContinuousOn1 e he‖ ≤ ‖ofContinuousOn1 u hu‖ := by
    have hrev : ‖ofContinuousOn1 e he‖ ≤ (1 - δ)⁻¹ * ‖ofContinuousOn1 u hu‖ :=
      norm_l2_le_mul_of_pointwise he hu (by positivity) fun x hx ↦ by
        calc ‖e x‖ = (1 - δ)⁻¹ * ((1 - δ) * ‖e x‖) := by field_simp [hpos.ne']
          _ ≤ (1 - δ)⁻¹ * ‖u x‖ := by gcongr; exact hpt x hx
    rwa [inv_mul_eq_div, le_div_iff₀' hpos] at hrev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [expPlusVec_def, fundEntry_def]
    exact h_lower _ _ _ heP fun x hx ↦ by
      rw [F.mat_eq_zero_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right (h1_rem 0 0 x hx).1 (norm_nonneg _)
  · rw [fundEntry_def, expPlusVec_def]
    exact norm_l2_le_mul_of_pointwise _ heP (by linarith) fun x hx ↦ by
      rw [F.mat_eq_zero_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right (h1_rem 0 0 x hx).2 (norm_nonneg _)
  · rw [expMinusVec_def, fundEntry_def]
    exact h_lower _ _ _ heM fun x hx ↦ by
      rw [F.mat_eq_one_one, norm_mul]
      exact mul_le_mul_of_nonneg_right (h1_rem 1 1 x hx).1 (norm_nonneg _)
  · rw [fundEntry_def, expMinusVec_def]
    exact norm_l2_le_mul_of_pointwise _ heM (by linarith) fun x hx ↦ by
      rw [F.mat_eq_one_one, norm_mul]
      exact mul_le_mul_of_nonneg_right (h1_rem 1 1 x hx).2 (norm_nonneg _)
  · rw [fundEntry_def, expPlusVec_def]
    exact norm_l2_le_mul_of_pointwise _ heP hδ0 fun x hx ↦ by
      rw [F.mat_eq_one_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right (hrem 1 0 x hx) (norm_nonneg _)
  · rw [fundEntry_def, expMinusVec_def]
    exact norm_l2_le_mul_of_pointwise _ heM hδ0 fun x hx ↦ by
      rw [F.mat_eq_zero_one, norm_mul]
      exact mul_le_mul_of_nonneg_right (hrem 0 1 x hx) (norm_nonneg _)

private lemma col_bounds_of_entry_exp {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) {lam : ℂ}
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0)
    (hrem : ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖F.rem lam j k x‖ ≤ 1 / 2) {a₀ b₀ a₁ b₁ : ℝ}
    (h0 : a₀ ≤ ‖expPlusVec lam‖ ∧ ‖expPlusVec lam‖ ≤ b₀)
    (h1 : a₁ ≤ ‖expMinusVec lam‖ ∧ ‖expMinusVec lam‖ ≤ b₁) :
    (a₀ / 2 ≤ ‖fundEntry F lam hlam 0 0‖ ∧ ‖fundEntry F lam hlam 0 0‖ ≤ 2 * b₀) ∧
    (a₁ / 2 ≤ ‖fundEntry F lam hlam 1 1‖ ∧ ‖fundEntry F lam hlam 1 1‖ ≤ 2 * b₁) ∧
    (a₀ / 2 ≤ ‖fundCol F lam hlam 0‖ ∧ ‖fundCol F lam hlam 0‖ ≤ 2 * b₀) ∧
    (a₁ / 2 ≤ ‖fundCol F lam hlam 1‖ ∧ ‖fundCol F lam hlam 1‖ ≤ 2 * b₁) := by
  obtain ⟨h00_l, h00_u, h11_l, h11_u, h10_u, h01_u⟩ :=
    norm_fundEntry_bounds_of_rem F hlam (by norm_num) (by norm_num) hrem
  have hcol0_l : ‖fundEntry F lam hlam 0 0‖ ≤ ‖fundCol F lam hlam 0‖ := by
    simpa only [fundCol_ofLp] using norm_ofLp_le (fundCol F lam hlam 0) 0
  have hcol0_u : ‖fundCol F lam hlam 0‖ ≤
      ‖fundEntry F lam hlam 0 0‖ + ‖fundEntry F lam hlam 1 0‖ := by
    simpa only [fundCol_ofLp] using norm_le_add_norm_ofLp (fundCol F lam hlam 0)
  have hcol1_l : ‖fundEntry F lam hlam 1 1‖ ≤ ‖fundCol F lam hlam 1‖ := by
    simpa only [fundCol_ofLp] using norm_ofLp_le (fundCol F lam hlam 1) 1
  have hcol1_u : ‖fundCol F lam hlam 1‖ ≤
      ‖fundEntry F lam hlam 0 1‖ + ‖fundEntry F lam hlam 1 1‖ := by
    simpa only [fundCol_ofLp] using norm_le_add_norm_ofLp (fundCol F lam hlam 1)
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

/-- **Equations `(6)`, `(7)`, `(10)`, `(11)`** for $Y_+(x, \lambda)$ on $\Omega_+$. -/
theorem fundMat_plus_bounds {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true) :
    ∃ c₉ > 0, ∃ c₁₀ > 0, ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ →
      (c₉ / (Real.sqrt |lam.im| + 1) ≤ ‖fundEntry F lam hlam 0 0‖ ∧
       ‖fundEntry F lam hlam 0 0‖ ≤ c₁₀ / (Real.sqrt |lam.im| + 1)) ∧
      (c₉ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ≤
         ‖fundEntry F lam hlam 1 1‖ ∧
       ‖fundEntry F lam hlam 1 1‖ ≤
         c₁₀ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) ∧
      (c₉ / (Real.sqrt |lam.im| + 1) ≤ ‖fundCol F lam hlam 0‖ ∧
       ‖fundCol F lam hlam 0‖ ≤ c₁₀ / (Real.sqrt |lam.im| + 1)) ∧
      (c₉ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ≤
         ‖fundCol F lam hlam 1‖ ∧
       ‖fundCol F lam hlam 1‖ ≤
         c₁₀ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hexp⟩ := expVec_common_bounds hr
  obtain ⟨R, hR0, hR⟩ := F.rem_tendsto_zero (1 / 2) (by norm_num)
  refine ⟨c₁ / 2, by positivity, 2 * c₂, by positivity, R, hR0, fun lam hlam hl ↦ ?_⟩
  obtain ⟨hp, hm⟩ := hexp lam ((mem_omegaPlus_iff r lam0 lam).mp hlam).1
  have hb := col_bounds_of_entry_exp F hlam (fun j k x hx ↦ (hR lam hlam hl j k x hx).le) hp hm
  simpa only [show ∀ a b : ℝ, (a / b) / 2 = a / 2 / b by intros; ring,
    show ∀ a b : ℝ, 2 * (a / b) = 2 * a / b by intros; ring,
    show ∀ a b c : ℝ, a * b / 2 / c = a / 2 * b / c by intros; ring,
    show ∀ a b c : ℝ, 2 * (a * b) / c = 2 * a * b / c by intros; ring] using hb

/-- **Equation `(8)`**: off-diagonal decay `‖Y_{+,21}(x, λ)‖_{L_2} = o(1) / (√|Im λ| + 1)`. -/
theorem fundEntry_one_zero_o1 {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ →
      ‖fundEntry F lam hlam 1 0‖ ≤ ε / (Real.sqrt |lam.im| + 1) := by
  obtain ⟨_, _, c₂, hc₂, hp⟩ := norm_expPlusVec_bounds hr
  obtain ⟨R, hR0, hR⟩ := F.rem_tendsto_zero (min (1 / 2) (ε / c₂))
    (lt_min (by norm_num) (div_pos hε hc₂))
  refine ⟨R, hR0, fun lam hlam hl ↦ ?_⟩
  have h10 := (norm_fundEntry_bounds_of_rem F hlam (by positivity)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    (fun j k x hx ↦ (hR lam hlam hl j k x hx).le)).2.2.2.2.1
  calc ‖fundEntry F lam hlam 1 0‖
    _ ≤ min (1 / 2) (ε / c₂) * ‖expPlusVec lam‖ := h10
    _ ≤ (ε / c₂) * (c₂ / (Real.sqrt |lam.im| + 1)) := mul_le_mul (min_le_right _ _)
        (hp lam ((mem_omegaPlus_iff r lam0 lam).mp hlam).1).2 (norm_nonneg _) (div_pos hε hc₂).le
    _ = ε / (Real.sqrt |lam.im| + 1) := by field_simp [hc₂.ne']

/-- **Equation `(9)`**: off-diagonal decay
`‖Y_{+,12}(x, λ)‖_{L_2} = o(1) e^{π|Im λ|} / (√|Im λ| + 1)`. -/
theorem fundEntry_zero_one_o1 {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ →
      ‖fundEntry F lam hlam 0 1‖ ≤
        ε * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) := by
  obtain ⟨_, _, c₂, hc₂, hm⟩ := norm_expMinusVec_bounds hr
  obtain ⟨R, hR0, hR⟩ := F.rem_tendsto_zero (min (1 / 2) (ε / c₂))
    (lt_min (by norm_num) (div_pos hε hc₂))
  refine ⟨R, hR0, fun lam hlam hl ↦ ?_⟩
  have h01 := (norm_fundEntry_bounds_of_rem F hlam (by positivity)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    (fun j k x hx ↦ (hR lam hlam hl j k x hx).le)).2.2.2.2.2
  calc ‖fundEntry F lam hlam 0 1‖
    _ ≤ min (1 / 2) (ε / c₂) * ‖expMinusVec lam‖ := h01
    _ ≤ (ε / c₂) * (c₂ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) :=
        mul_le_mul (min_le_right _ _) (hm lam ((mem_omegaPlus_iff r lam0 lam).mp hlam).1).2
          (norm_nonneg _) (div_pos hε hc₂).le
    _ = ε * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) := by field_simp [hc₂.ne']

/-- **Equations `(10*)`–`(11*)`**: dual column $\mathbb{H}$-norm bounds for
$Z_-(x, \bar{\lambda})$ when $\lambda \in \Omega_+$. -/
theorem adjointFundMat_minus_bounds {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0 false) :
    ∃ c₉ > 0, ∃ c₁₀ > 0, ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ →
      let hstar : star lam ∈ omegaMinus r lam0 := star_mem_omegaMinus_iff.mpr hlam
      (c₉ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ≤
         ‖fundCol Z (star lam) hstar 0‖ ∧
       ‖fundCol Z (star lam) hstar 0‖ ≤
         c₁₀ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) ∧
      (c₉ / (Real.sqrt |lam.im| + 1) ≤ ‖fundCol Z (star lam) hstar 1‖ ∧
       ‖fundCol Z (star lam) hstar 1‖ ≤ c₁₀ / (Real.sqrt |lam.im| + 1)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hexp⟩ := expVec_common_bounds hr
  obtain ⟨R, hR0, hR⟩ := Z.rem_tendsto_zero (1 / 2) (by norm_num)
  refine ⟨c₁ / 2, by positivity, 2 * c₂, by positivity, R, hR0, fun lam hlam hl ↦ ?_⟩
  have hstar : star lam ∈ omegaMinus r lam0 := star_mem_omegaMinus_iff.mpr hlam
  have hl_star : R < ‖star lam‖ := by simpa [Complex.norm_conj] using hl
  obtain ⟨hp, hm⟩ := hexp lam ((mem_omegaPlus_iff r lam0 lam).mp hlam).1
  rw [← norm_expMinusVec_star] at hp
  rw [← norm_expPlusVec_star] at hm
  have hb := col_bounds_of_entry_exp Z hstar
    (fun j k x hx ↦ (hR (star lam) hstar hl_star j k x hx).le) hm hp
  exact ⟨⟨by linarith [hb.2.2.1.1, show c₁ / 2 * Real.exp (Real.pi * |lam.im|) /
      (Real.sqrt |lam.im| + 1) = c₁ * Real.exp (Real.pi * |lam.im|) /
      (Real.sqrt |lam.im| + 1) / 2 by ring],
    by linarith [hb.2.2.1.2, show 2 * c₂ * Real.exp (Real.pi * |lam.im|) /
      (Real.sqrt |lam.im| + 1) = 2 * (c₂ * Real.exp (Real.pi * |lam.im|) /
      (Real.sqrt |lam.im| + 1)) by ring]⟩,
    ⟨by linarith [hb.2.2.2.1, show c₁ / 2 / (Real.sqrt |lam.im| + 1) =
      c₁ / (Real.sqrt |lam.im| + 1) / 2 by ring],
    by linarith [hb.2.2.2.2, show 2 * c₂ / (Real.sqrt |lam.im| + 1) =
      2 * (c₂ / (Real.sqrt |lam.im| + 1)) by ring]⟩⟩

/-! ### Orthogonalization and linear combination lower bounds `(12)`–`(19)`, `(18*)`–`(19*)` -/

private lemma half_div_add_one_le_sq_inv {c t : ℝ} (ht : 0 ≤ t) :
    c ^ 2 / 2 / (t + 1) ≤ (c / (Real.sqrt t + 1)) ^ 2 := by
  have hsq : (Real.sqrt t + 1) ^ 2 ≤ 2 * (t + 1) := by
    have := Real.sq_sqrt ht; nlinarith [sq_nonneg (Real.sqrt t - 1)]
  rw [div_pow, show c ^ 2 / 2 / (t + 1) = c ^ 2 / (2 * (t + 1)) by field_simp]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq

private lemma half_exp_div_add_one_le_sq_inv {c t : ℝ} (ht : 0 ≤ t) :
    c ^ 2 / 2 * Real.exp (2 * Real.pi * t) / (t + 1) ≤
      (c * Real.exp (Real.pi * t) / (Real.sqrt t + 1)) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right (half_div_add_one_le_sq_inv (c := c) ht)
    (Real.exp_pos (2 * Real.pi * t)).le
  have hexp : Real.exp (Real.pi * t) ^ 2 = Real.exp (2 * Real.pi * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [div_pow] at h1
  rw [div_pow, mul_pow, hexp]
  linarith [show c ^ 2 / 2 * Real.exp (2 * Real.pi * t) / (t + 1) =
      c ^ 2 / 2 / (t + 1) * Real.exp (2 * Real.pi * t) by ring,
    show c ^ 2 * Real.exp (2 * Real.pi * t) / (Real.sqrt t + 1) ^ 2 =
      c ^ 2 / (Real.sqrt t + 1) ^ 2 * Real.exp (2 * Real.pi * t) by ring]

/-- **Equation `(12)`**: weighted quadratic lower bound for $Y_+^{[1]}, Y_+^{[2]}$. -/
theorem fundCol_sq_weighted_lower {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true) :
    ∃ c₁₁ > 0, ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ → ∀ C₁ C₂ : ℂ,
      c₁₁ * (‖C₁‖ ^ 2 / (|lam.im| + 1) +
        ‖C₂‖ ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) ≤
        ‖C₁‖ ^ 2 * ‖fundCol F lam hlam 0‖ ^ 2 + ‖C₂‖ ^ 2 * ‖fundCol F lam hlam 1‖ ^ 2 := by
  obtain ⟨c₉, hc₉, _, _, R, hR0, hF⟩ := fundMat_plus_bounds hr F
  refine ⟨c₉ ^ 2 / 2, by positivity, R, hR0, fun lam hlam hl C₁ C₂ ↦ ?_⟩
  obtain ⟨_, _, hcol0, hcol1⟩ := hF lam hlam hl
  have h0 : c₉ ^ 2 / 2 / (|lam.im| + 1) ≤ ‖fundCol F lam hlam 0‖ ^ 2 :=
    (half_div_add_one_le_sq_inv (c := c₉) (abs_nonneg _)).trans (by gcongr; exact hcol0.1)
  have h1 : c₉ ^ 2 / 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) ≤
      ‖fundCol F lam hlam 1‖ ^ 2 :=
    (half_exp_div_add_one_le_sq_inv (c := c₉) (abs_nonneg _)).trans (by gcongr; exact hcol1.1)
  calc c₉ ^ 2 / 2 * (‖C₁‖ ^ 2 / (|lam.im| + 1) +
      ‖C₂‖ ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1))
    _ = ‖C₁‖ ^ 2 * (c₉ ^ 2 / 2 / (|lam.im| + 1)) +
        ‖C₂‖ ^ 2 * (c₉ ^ 2 / 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) := by ring
    _ ≤ ‖C₁‖ ^ 2 * ‖fundCol F lam hlam 0‖ ^ 2 + ‖C₂‖ ^ 2 * ‖fundCol F lam hlam 1‖ ^ 2 := by gcongr

/-- **Equation `(13)`**: expansion of `‖C₁ • Y₁ + C₂ • Y₂‖ ^ 2` in `DiracHilbert`. -/
theorem norm_smul_add_smul_sq (C₁ C₂ : ℂ) (Y₁ Y₂ : DiracHilbert) :
    ‖C₁ • Y₁ + C₂ • Y₂‖ ^ 2 =
      ‖C₁‖ ^ 2 * ‖Y₁‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₂‖ ^ 2 +
        2 * Complex.re (diracInner (C₁ • Y₁) (C₂ • Y₂)) := by
  have h := norm_add_sq (𝕜 := ℂ) (C₁ • Y₁) (C₂ • Y₂)
  have hre : RCLike.re ⟪C₁ • Y₁, C₂ • Y₂⟫_ℂ = Complex.re (diracInner (C₁ • Y₁) (C₂ • Y₂)) := by
    rw [diracInner_def, inner_re_symm]; rfl
  rw [h, hre, norm_smul, norm_smul, mul_pow, mul_pow]; ring

private lemma offdiag_quad_norm_le {δ : ℝ} {x y z w : ℂ} (hδ : δ ≤ 1 / 2)
    (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) (hz : ‖z‖ ≤ δ) (hw : ‖w‖ ≤ δ) :
    ‖(1 + x) * star y + z * star (1 + w)‖ ≤ 3 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg x).trans hx
  have h1 : ‖1 + x‖ ≤ 3 / 2 := (norm_add_le (1 : ℂ) x).trans (by rw [norm_one]; linarith)
  have h2 : ‖star (1 + w)‖ ≤ 3 / 2 := by
    rw [norm_star]; exact (norm_add_le (1 : ℂ) w).trans (by rw [norm_one]; linarith)
  calc ‖(1 + x) * star y + z * star (1 + w)‖
    _ ≤ ‖(1 + x) * star y‖ + ‖z * star (1 + w)‖ := norm_add_le _ _
    _ = ‖1 + x‖ * ‖y‖ + ‖z‖ * ‖star (1 + w)‖ := by simp only [norm_mul, norm_star]
    _ ≤ (3 / 2) * δ + δ * (3 / 2) := by gcongr
    _ = 3 * δ := by ring

private lemma norm_diracInner_of_pt_bound {u v : Fin 2 → ℝ → ℂ}
    (hu : ∀ j, ContinuousOn (u j) (Icc 0 Real.pi))
    (hv : ∀ j, ContinuousOn (v j) (Icc 0 Real.pi))
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 Real.pi)
    (hpt : ∀ x ∈ Icc 0 Real.pi, ‖u 0 x * star (v 0 x) + u 1 x * star (v 1 x)‖ ≤ g x) :
    ‖diracInner (ofContinuousOn u hu) (ofContinuousOn v hv)‖ ≤
      ∫ x in (0 : ℝ)..Real.pi, g x := by
  rw [diracInner_ofContinuousOn]
  refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ hg
  filter_upwards with x hx
  exact hpt x ⟨hx.1.le, hx.2⟩

/-- **Equation `(14)`** (column inner product decay): `‖diracInner Y_±^{[1]} Y_±^{[2]}‖ → 0`
as `‖λ‖ → ∞` in `Ω_±`. -/
theorem norm_diracInner_fundCol_zero_one_tendsto_zero {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0),
      R < ‖lam‖ → ‖diracInner (fundCol F lam hlam 0) (fundCol F lam hlam 1)‖ ≤ ε := by
  let δ := min (1 / 2 : ℝ) (ε / (3 * Real.pi))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨R, hR0, hR⟩ := F.rem_tendsto_zero δ hδ
  refine ⟨R, hR0, fun lam hlam hl ↦ ?_⟩
  rw [fundCol_def, fundCol_def]
  have hle := norm_diracInner_of_pt_bound (fun j ↦ F.mat_continuousOn hlam j 0)
    (fun j ↦ F.mat_continuousOn hlam j 1) (g := fun _ ↦ 3 * δ) intervalIntegrable_const
    fun x hx ↦ by
      have hb (j k : Fin 2) : ‖F.rem lam j k x‖ ≤ δ := (hR lam hlam hl j k x hx).le
      have h_exp : ‖Complex.exp (Complex.I * lam * (x : ℂ)) *
          star (Complex.exp (-Complex.I * lam * (x : ℂ)))‖ = 1 := by
        rw [norm_mul, norm_star, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
        simp [Complex.mul_re]
      have heq : F.mat lam 0 0 x * star (F.mat lam 0 1 x) +
          F.mat lam 1 0 x * star (F.mat lam 1 1 x) =
          ((1 + F.rem lam 0 0 x) * star (F.rem lam 0 1 x) +
            F.rem lam 1 0 x * star (1 + F.rem lam 1 1 x)) *
            (Complex.exp (Complex.I * lam * (x : ℂ)) *
              star (Complex.exp (-Complex.I * lam * (x : ℂ)))) := by
        simp only [F.mat_eq_zero_zero, F.mat_eq_zero_one, F.mat_eq_one_zero, F.mat_eq_one_one,
          star_mul']; ring
      rw [heq, norm_mul, h_exp, mul_one]
      exact offdiag_quad_norm_le (min_le_left _ _) (hb 0 0) (hb 0 1) (hb 1 0) (hb 1 1)
  calc ‖diracInner (ofContinuousOn _ _) (ofContinuousOn _ _)‖
    _ ≤ ∫ _ in (0 : ℝ)..Real.pi, 3 * δ := hle
    _ = 3 * (Real.pi * δ) := by simp [smul_eq_mul]
    _ ≤ 3 * (Real.pi * (ε / (3 * Real.pi))) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp [Real.pi_pos.ne']

/-- **Equation `(14)`** (scaled form):
`|Re ⟨C₁ Y₁, C₂ Y₂⟩| ≤ ‖⟨C₁ Y₁, C₂ Y₂⟩‖ ≤ ε ‖C₁‖ ‖C₂‖`. -/
theorem norm_diracInner_smul_fundCol_le {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0),
      R < ‖lam‖ → ∀ C₁ C₂ : ℂ,
      |Complex.re (diracInner (C₁ • fundCol F lam hlam 0) (C₂ • fundCol F lam hlam 1))| ≤
        ‖diracInner (C₁ • fundCol F lam hlam 0) (C₂ • fundCol F lam hlam 1)‖ ∧
      ‖diracInner (C₁ • fundCol F lam hlam 0) (C₂ • fundCol F lam hlam 1)‖ ≤
        ε * ‖C₁‖ * ‖C₂‖ := by
  obtain ⟨R, hR0, hR⟩ := norm_diracInner_fundCol_zero_one_tendsto_zero F hε
  refine ⟨R, hR0, fun lam hlam hl C₁ C₂ ↦ ⟨Complex.abs_re_le_norm _, ?_⟩⟩
  rw [diracInner_smul_left, diracInner_smul_right, norm_mul, norm_mul, norm_star]
  calc ‖C₁‖ * (‖C₂‖ * ‖diracInner (fundCol F lam hlam 0) (fundCol F lam hlam 1)‖)
    _ ≤ ‖C₁‖ * (‖C₂‖ * ε) := by gcongr; exact hR lam hlam hl
    _ = ε * ‖C₁‖ * ‖C₂‖ := by ring

/-- **Equation `(15)`**: AM–GM weight inequality for $a, b \ge 0$
and $t = |\mathrm{Im}\,\lambda| \ge 0$. -/
theorem two_mul_le_weighted_sq_sum {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    2 * a * b ≤ a ^ 2 * (t + 1) / Real.exp (2 * Real.pi * t) +
        b ^ 2 * Real.exp (2 * Real.pi * t) / (t + 1) ∧
      a ^ 2 * (t + 1) / Real.exp (2 * Real.pi * t) +
          b ^ 2 * Real.exp (2 * Real.pi * t) / (t + 1) ≤
        a ^ 2 / (t + 1) + b ^ 2 * Real.exp (2 * Real.pi * t) / (t + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  have hexp : 0 < Real.exp (2 * Real.pi * t) := Real.exp_pos _
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have h_amgm : 2 * a * b ≤ a ^ 2 * (t + 1) / Real.exp (2 * Real.pi * t) +
      b ^ 2 * Real.exp (2 * Real.pi * t) / (t + 1) := by
    let s := Real.sqrt ((t + 1) / Real.exp (2 * Real.pi * t))
    have hs : s ^ 2 = (t + 1) / Real.exp (2 * Real.pi * t) := Real.sq_sqrt (by positivity)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hsq : 0 ≤ (a * s - b / s) ^ 2 := sq_nonneg _
    have hexp_sq : (a * s - b / s) ^ 2 = a ^ 2 * s ^ 2 + b ^ 2 / s ^ 2 - 2 * a * b := by
      field_simp [hs_pos.ne']; ring
    rw [hexp_sq, hs] at hsq
    have heq : a ^ 2 * ((t + 1) / Real.exp (2 * Real.pi * t)) +
        b ^ 2 / ((t + 1) / Real.exp (2 * Real.pi * t)) =
        a ^ 2 * (t + 1) / Real.exp (2 * Real.pi * t) +
          b ^ 2 * Real.exp (2 * Real.pi * t) / (t + 1) := by field_simp [ht1.ne', hexp.ne']
    linarith
  have hexp_pi : t + 1 ≤ Real.exp (Real.pi * t) := by
    have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := Real.add_one_le_exp _
    nlinarith [Real.two_le_pi]
  have hsq_exp : (t + 1) ^ 2 ≤ Real.exp (2 * Real.pi * t) := by
    have h2 : (t + 1) ^ 2 ≤ Real.exp (Real.pi * t) ^ 2 := by gcongr
    have hexp2 : Real.exp (Real.pi * t) ^ 2 = Real.exp (2 * Real.pi * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hratio : (t + 1) / Real.exp (2 * Real.pi * t) ≤ 1 / (t + 1) :=
    (div_le_div_iff₀ hexp ht1).mpr (by linarith)
  have h1 : a ^ 2 * (t + 1) / Real.exp (2 * Real.pi * t) ≤ a ^ 2 / (t + 1) := by
    rw [mul_div_assoc, show a ^ 2 / (t + 1) = a ^ 2 * (1 / (t + 1)) by ring]
    exact mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
  exact ⟨h_amgm, by linarith⟩

private lemma hilbert_comb_lower_of_orth {Y₀ Y₁ : DiracHilbert} {c₁₁ A B : ℝ}
    (hc₁₁ : 0 < c₁₁) (hA : 0 ≤ A) (hB : 0 ≤ B) (hY₀ : c₁₁ * A ≤ ‖Y₀‖ ^ 2)
    (hY₁ : c₁₁ * B ≤ ‖Y₁‖ ^ 2) (h_orth : ‖diracInner Y₀ Y₁‖ ≤ c₁₁ / 4)
    (h_amgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2 * a * b ≤ a ^ 2 * A + b ^ 2 * B) (C₁ C₂ : ℂ) :
    let c₁₂ := min (c₁₁ / 2) (1 / 2)
    2 * |Complex.re (diracInner (C₁ • Y₀) (C₂ • Y₁))| ≤
        (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 ∧
      (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 ∧
      c₁₂ * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B) ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 ∧
      c₁₂ * (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖) ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ := by
  intro c₁₂
  have h12 : c₁₁ * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B) ≤
      ‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2 := by
    calc c₁₁ * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B)
      _ = ‖C₁‖ ^ 2 * (c₁₁ * A) + ‖C₂‖ ^ 2 * (c₁₁ * B) := by ring
      _ ≤ ‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2 := by gcongr
  have h14 : |Complex.re (diracInner (C₁ • Y₀) (C₂ • Y₁))| ≤ (c₁₁ / 4) * ‖C₁‖ * ‖C₂‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [diracInner_smul_left, diracInner_smul_right, norm_mul, norm_mul, norm_star]
    calc ‖C₁‖ * (‖C₂‖ * ‖diracInner Y₀ Y₁‖)
      _ ≤ ‖C₁‖ * (‖C₂‖ * (c₁₁ / 4)) := by gcongr
      _ = (c₁₁ / 4) * ‖C₁‖ * ‖C₂‖ := by ring
  have h16 : 2 * |Complex.re (diracInner (C₁ • Y₀) (C₂ • Y₁))| ≤
      (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 := by
    calc 2 * |Complex.re (diracInner (C₁ • Y₀) (C₂ • Y₁))|
      _ ≤ 2 * ((c₁₁ / 4) * ‖C₁‖ * ‖C₂‖) := by gcongr
      _ = (c₁₁ / 4) * (2 * ‖C₁‖ * ‖C₂‖) := by ring
      _ ≤ (c₁₁ / 4) * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B) := by
          gcongr; exact h_amgm ‖C₁‖ ‖C₂‖ (norm_nonneg _) (norm_nonneg _)
      _ ≤ (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 4 := by linarith
      _ ≤ (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 := by
          have : 0 ≤ ‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2 := by positivity
          linarith
  have h17 : (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 := by
    rw [norm_smul_add_smul_sq]
    linarith [neg_abs_le (Complex.re (diracInner (C₁ • Y₀) (C₂ • Y₁)))]
  have h18 : c₁₂ * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B) ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 := by
    calc c₁₂ * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B)
      _ ≤ (c₁₁ / 2) * (‖C₁‖ ^ 2 * A + ‖C₂‖ ^ 2 * B) := by gcongr; exact min_le_left _ _
      _ ≤ (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 := by linarith
      _ ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 := h17
  have h19 : c₁₂ * (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖) ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ := by
    have hc₁₂_nn : 0 ≤ c₁₂ := le_min (by positivity) (by norm_num)
    have hsq : (c₁₂ * (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖)) ^ 2 ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 := by
      have h_am : (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖) ^ 2 ≤
          2 * (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) := by
        nlinarith [sq_nonneg (‖C₁‖ * ‖Y₀‖ - ‖C₂‖ * ‖Y₁‖)]
      calc (c₁₂ * (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖)) ^ 2
        _ ≤ (1 / 2) ^ 2 * (2 * (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2)) := by
            rw [mul_pow]
            exact mul_le_mul (by gcongr; exact min_le_right _ _) h_am
              (by positivity) (by positivity)
        _ = (‖C₁‖ ^ 2 * ‖Y₀‖ ^ 2 + ‖C₂‖ ^ 2 * ‖Y₁‖ ^ 2) / 2 := by ring
        _ ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ ^ 2 := h17
    nlinarith [norm_nonneg (C₁ • Y₀ + C₂ • Y₁),
      mul_nonneg hc₁₂_nn (by positivity : 0 ≤ ‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖)]
  exact ⟨h16, h17, h18, h19⟩

/-- **Equations `(16)`–`(19)`**: linear combination lower bounds for $Y_+^{[1]}, Y_+^{[2]}$
on $\Omega_+$. -/
theorem fundCol_comb_lower_bounds {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true) :
    ∃ c₁₂ > 0, ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ → ∀ C₁ C₂ : ℂ,
      (2 * |Complex.re (diracInner (C₁ • fundCol F lam hlam 0) (C₂ • fundCol F lam hlam 1))| ≤
         (‖C₁‖ ^ 2 * ‖fundCol F lam hlam 0‖ ^ 2 +
           ‖C₂‖ ^ 2 * ‖fundCol F lam hlam 1‖ ^ 2) / 2) ∧
      ((‖C₁‖ ^ 2 * ‖fundCol F lam hlam 0‖ ^ 2 +
          ‖C₂‖ ^ 2 * ‖fundCol F lam hlam 1‖ ^ 2) / 2 ≤
         ‖C₁ • fundCol F lam hlam 0 + C₂ • fundCol F lam hlam 1‖ ^ 2) ∧
      (c₁₂ * (‖C₁‖ ^ 2 / (|lam.im| + 1) +
           ‖C₂‖ ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) ≤
         ‖C₁ • fundCol F lam hlam 0 + C₂ • fundCol F lam hlam 1‖ ^ 2) ∧
      (c₁₂ * (‖C₁‖ * ‖fundCol F lam hlam 0‖ + ‖C₂‖ * ‖fundCol F lam hlam 1‖) ≤
         ‖C₁ • fundCol F lam hlam 0 + C₂ • fundCol F lam hlam 1‖) := by
  obtain ⟨c₁₁, hc₁₁, R₁, hR₁0, h12⟩ := fundCol_sq_weighted_lower hr F
  obtain ⟨R₂, _, h_orth⟩ :=
    norm_diracInner_fundCol_zero_one_tendsto_zero F (show 0 < c₁₁ / 4 by positivity)
  refine ⟨min (c₁₁ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
    max R₁ R₂, le_max_of_le_left hR₁0, fun lam hlam hl C₁ C₂ ↦ ?_⟩
  have hl1 : R₁ < ‖lam‖ := lt_of_le_of_lt (le_max_left _ _) hl
  have hl2 : R₂ < ‖lam‖ := lt_of_le_of_lt (le_max_right _ _) hl
  have hY₀ : c₁₁ * (|lam.im| + 1)⁻¹ ≤ ‖fundCol F lam hlam 0‖ ^ 2 := by
    simpa [div_eq_mul_inv] using h12 lam hlam hl1 1 0
  have hY₁ : c₁₁ * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) ≤
      ‖fundCol F lam hlam 1‖ ^ 2 := by
    simpa [mul_div_assoc'] using h12 lam hlam hl1 0 1
  have h_amgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      2 * a * b ≤ a ^ 2 * (|lam.im| + 1)⁻¹ +
        b ^ 2 * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) := fun a b ha hb ↦ by
    have h15 := two_mul_le_weighted_sq_sum ha hb (abs_nonneg lam.im)
    have h2 := h15.1.trans h15.2
    rw [div_eq_mul_inv (a ^ 2)] at h2
    simpa only [mul_div_assoc] using h2
  have hb := hilbert_comb_lower_of_orth hc₁₁ (by positivity) (by positivity) hY₀ hY₁
    (h_orth lam hlam hl2) h_amgm C₁ C₂
  simpa only [div_eq_mul_inv, mul_assoc] using hb

/-- **Equations `(18*)`–`(19*)`**: dual linear combination lower bounds for
$Z_-^{[1]}, Z_-^{[2]}$ when $\lambda \in \Omega_+$. -/
theorem adjointFundCol_comb_lower_bounds {P Q : ℝ → ℂ} {r lam0 : ℝ} (hr : 0 < r)
    (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0 false) :
    ∃ c₁₂ > 0, ∃ R ≥ lam0, ∀ lam (hlam : lam ∈ omegaPlus r lam0), R < ‖lam‖ → ∀ D₁ D₂ : ℂ,
      let hstar : star lam ∈ omegaMinus r lam0 := star_mem_omegaMinus_iff.mpr hlam
      (c₁₂ * (‖D₁‖ ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) +
           ‖D₂‖ ^ 2 / (|lam.im| + 1)) ≤
         ‖D₁ • fundCol Z (star lam) hstar 0 + D₂ • fundCol Z (star lam) hstar 1‖ ^ 2) ∧
      (c₁₂ * (‖D₁‖ * ‖fundCol Z (star lam) hstar 0‖ +
           ‖D₂‖ * ‖fundCol Z (star lam) hstar 1‖) ≤
         ‖D₁ • fundCol Z (star lam) hstar 0 + D₂ • fundCol Z (star lam) hstar 1‖) := by
  obtain ⟨c₉, hc₉, _, _, R₁, hR₁0, hZ⟩ := adjointFundMat_minus_bounds hr Z
  let c₁₁ := c₉ ^ 2 / 2
  have hc₁₁ : 0 < c₁₁ := by positivity
  obtain ⟨R₂, _, h_orth⟩ :=
    norm_diracInner_fundCol_zero_one_tendsto_zero Z (show 0 < c₁₁ / 4 by positivity)
  refine ⟨min (c₁₁ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
    max R₁ R₂, le_max_of_le_left hR₁0, fun lam hlam hl D₁ D₂ ↦ ?_⟩
  have hstar : star lam ∈ omegaMinus r lam0 := star_mem_omegaMinus_iff.mpr hlam
  have hl1 : R₁ < ‖lam‖ := lt_of_le_of_lt (le_max_left _ _) hl
  have hl2 : R₂ < ‖star lam‖ := by
    simpa [Complex.norm_conj] using lt_of_le_of_lt (le_max_right _ _) hl
  obtain ⟨hZ0, hZ1⟩ := hZ lam hlam hl1
  have hZ₀_sq : c₁₁ * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) ≤
      ‖fundCol Z (star lam) hstar 0‖ ^ 2 := by
    simpa [c₁₁, mul_div_assoc'] using
      (half_exp_div_add_one_le_sq_inv (c := c₉) (abs_nonneg _)).trans (by gcongr; exact hZ0.1)
  have hZ₁_sq : c₁₁ * (|lam.im| + 1)⁻¹ ≤ ‖fundCol Z (star lam) hstar 1‖ ^ 2 := by
    simpa [c₁₁, div_eq_mul_inv] using
      (half_div_add_one_le_sq_inv (c := c₉) (abs_nonneg _)).trans (by gcongr; exact hZ1.1)
  have h_amgm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      2 * a * b ≤ a ^ 2 * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) +
        b ^ 2 * (|lam.im| + 1)⁻¹ := fun a b ha hb ↦ by
    have h15 := two_mul_le_weighted_sq_sum hb ha (abs_nonneg lam.im)
    have h2 := h15.1.trans h15.2
    rw [div_eq_mul_inv (b ^ 2)] at h2
    linarith [show a ^ 2 * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) +
        b ^ 2 * (|lam.im| + 1)⁻¹ =
        b ^ 2 * (|lam.im| + 1)⁻¹ +
          a ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) by ring,
      show 2 * a * b = 2 * b * a by ring]
  have hb := hilbert_comb_lower_of_orth hc₁₁ (by positivity) (by positivity) hZ₀_sq hZ₁_sq
    (h_orth (star lam) hstar hl2) h_amgm D₁ D₂
  have h1 : min (c₁₁ / 2) (1 / 2) *
      (‖D₁‖ ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) +
        ‖D₂‖ ^ 2 / (|lam.im| + 1)) ≤
      ‖D₁ • fundCol Z (star lam) hstar 0 + D₂ • fundCol Z (star lam) hstar 1‖ ^ 2 := by
    linarith [hb.2.2.1, show min (c₁₁ / 2) (1 / 2) *
        (‖D₁‖ ^ 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) +
          ‖D₂‖ ^ 2 / (|lam.im| + 1)) =
        min (c₁₁ / 2) (1 / 2) *
          (‖D₁‖ ^ 2 * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) +
            ‖D₂‖ ^ 2 * (|lam.im| + 1)⁻¹) by ring]
  exact ⟨h1, hb.2.2.2⟩

/-! ### Cross-inner product bounds `(20)`–`(26)` and Lemma 1 -/

/-- **Equations `(20)`–`(21)`**: product lower bound for linear combinations of $Y_+$
and $Z_-$. -/
theorem fundCol_adjointFundCol_comb_prod_ge {P Q : ℝ → ℂ} {r lam0 lam0' : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true)
    (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0' false) :
    ∃ c₁₆ > 0, ∃ R ≥ max lam0 lam0', ∀ lam (hlam : lam ∈ omegaPlus r lam0)
      (hlam' : lam ∈ omegaPlus r lam0'), R < ‖lam‖ → ∀ C D : Fin 2 → ℂ,
      let hstar : star lam ∈ omegaMinus r lam0' := star_mem_omegaMinus_iff.mpr hlam'
      c₁₆ * ∑ j : Fin 2, ∑ k : Fin 2,
          ‖C j‖ * ‖D k‖ * ‖fundCol F lam hlam j‖ * ‖fundCol Z (star lam) hstar k‖ ≤
        ‖C 0 • fundCol F lam hlam 0 + C 1 • fundCol F lam hlam 1‖ *
          ‖D 0 • fundCol Z (star lam) hstar 0 + D 1 • fundCol Z (star lam) hstar 1‖ := by
  obtain ⟨c₁₂, hc₁₂, R₁, hR₁0, hF⟩ := fundCol_comb_lower_bounds hr F
  obtain ⟨c₁₂', hc₁₂', R₂, hR₂0, hZ⟩ := adjointFundCol_comb_lower_bounds hr Z
  refine ⟨c₁₂ * c₁₂', mul_pos hc₁₂ hc₁₂', max R₁ R₂, max_le_max hR₁0 hR₂0,
    fun lam hlam hlam' hl C D ↦ ?_⟩
  intro hstar
  have hY := (hF lam hlam (lt_of_le_of_lt (le_max_left _ _) hl) (C 0) (C 1)).2.2.2
  have hZ' := (hZ lam hlam' (lt_of_le_of_lt (le_max_right _ _) hl) (D 0) (D 1)).2
  have hsum : (∑ j : Fin 2, ∑ k : Fin 2,
        ‖C j‖ * ‖D k‖ * ‖fundCol F lam hlam j‖ * ‖fundCol Z (star lam) hstar k‖) =
      (‖C 0‖ * ‖fundCol F lam hlam 0‖ + ‖C 1‖ * ‖fundCol F lam hlam 1‖) *
        (‖D 0‖ * ‖fundCol Z (star lam) hstar 0‖ + ‖D 1‖ * ‖fundCol Z (star lam) hstar 1‖) := by
    simp only [Fin.sum_univ_two]; ring
  rw [hsum]
  calc c₁₂ * c₁₂' * ((‖C 0‖ * ‖fundCol F lam hlam 0‖ + ‖C 1‖ * ‖fundCol F lam hlam 1‖) *
      (‖D 0‖ * ‖fundCol Z (star lam) hstar 0‖ + ‖D 1‖ * ‖fundCol Z (star lam) hstar 1‖))
    _ = (c₁₂ * (‖C 0‖ * ‖fundCol F lam hlam 0‖ + ‖C 1‖ * ‖fundCol F lam hlam 1‖)) *
        (c₁₂' * (‖D 0‖ * ‖fundCol Z (star lam) hstar 0‖ +
          ‖D 1‖ * ‖fundCol Z (star lam) hstar 1‖)) := by ring
    _ ≤ ‖C 0 • fundCol F lam hlam 0 + C 1 • fundCol F lam hlam 1‖ *
        ‖D 0 • fundCol Z (star lam) hstar 0 + D 1 • fundCol Z (star lam) hstar 1‖ :=
        mul_le_mul hY hZ' (by positivity) (norm_nonneg _)

private lemma exp_pi_mul_div_sqrt_add_one_sq_ge {t : ℝ} (ht : 1 ≤ t) :
    t / 4 ≤ Real.exp (Real.pi * t) / (Real.sqrt t + 1) ^ 2 := by
  have h1 : Real.pi * t / 2 + 1 ≤ Real.exp (Real.pi * t / 2) := Real.add_one_le_exp _
  have h2 : t ≤ Real.exp (Real.pi * t / 2) := by nlinarith [Real.two_le_pi]
  have hexp2 : Real.exp (Real.pi * t / 2) ^ 2 = Real.exp (Real.pi * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq_exp : t ^ 2 ≤ Real.exp (Real.pi * t) := by
    have hsq : t ^ 2 ≤ Real.exp (Real.pi * t / 2) ^ 2 := by gcongr
    linarith
  have hden : (Real.sqrt t + 1) ^ 2 ≤ 4 * t := by
    have := Real.sq_sqrt (by linarith : 0 ≤ t)
    have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
    nlinarith [Real.sqrt_nonneg t]
  rw [le_div_iff₀ (by positivity)]
  calc t / 4 * (Real.sqrt t + 1) ^ 2 ≤ t / 4 * (4 * t) := by gcongr
    _ = t ^ 2 := by ring
    _ ≤ Real.exp (Real.pi * t) := hsq_exp

private lemma diag_quad_norm_le {x y z w : ℂ}
    (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 + x) * star (1 + y) + z * star w‖ ≤ 3 := by
  have h1 : ‖1 + x‖ ≤ 3 / 2 := (norm_add_le (1 : ℂ) x).trans (by rw [norm_one]; linarith)
  have h2 : ‖star (1 + y)‖ ≤ 3 / 2 := by
    rw [norm_star]; exact (norm_add_le (1 : ℂ) y).trans (by rw [norm_one]; linarith)
  calc ‖(1 + x) * star (1 + y) + z * star w‖
    _ ≤ ‖(1 + x) * star (1 + y)‖ + ‖z * star w‖ := norm_add_le _ _
    _ = ‖1 + x‖ * ‖star (1 + y)‖ + ‖z‖ * ‖w‖ := by simp only [norm_mul, norm_star]
    _ ≤ (3 / 2) * (3 / 2) + (1 / 2) * (1 / 2) := by gcongr
    _ ≤ 3 := by norm_num

private lemma diracInner_fundCol_adjointFundCol_entry_bounds {P Q : ℝ → ℂ} {r lam0 lam0' : ℝ}
    (F : DiracAsymptoticFundMat P Q r lam0 true)
    (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0' false)
    {lam : ℂ} (hlam : lam ∈ omegaPlus r lam0) (hstar : star lam ∈ omegaMinus r lam0')
    (him1 : 1 ≤ lam.im) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hremF : ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖F.rem lam j k x‖ ≤ δ)
    (hremZ : ∀ j k, ∀ x ∈ Icc 0 Real.pi, ‖Z.rem (star lam) j k x‖ ≤ δ) :
    (∀ j : Fin 2, ‖diracInner (fundCol F lam hlam j) (fundCol Z (star lam) hstar j)‖ ≤
        3 * Real.pi) ∧
      ‖diracInner (fundCol F lam hlam 0) (fundCol Z (star lam) hstar 1)‖ ≤
        3 * δ / (|lam.im| + 1) ∧
      ‖diracInner (fundCol F lam hlam 1) (fundCol Z (star lam) hstar 0)‖ ≤
        3 * δ * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) := by
  have habs : |lam.im| = lam.im := abs_of_pos (by linarith)
  have hc_ne : -2 * lam.im ≠ 0 := by linarith
  have hint_neg : ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * lam.im * x) ≤ 1 / (|lam.im| + 1) := by
    rw [integral_exp_mul_eq (-2 * lam.im) hc_ne,
      show (Real.exp (-2 * lam.im * Real.pi) - 1) / (-2 * lam.im) =
        (1 - Real.exp (-2 * Real.pi * lam.im)) / (2 * lam.im) by field_simp [hc_ne]; ring, habs]
    have hnum : 1 - Real.exp (-2 * Real.pi * lam.im) ≤ 1 := by
      linarith [Real.exp_pos (-2 * Real.pi * lam.im)]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))
  have hint_pos : ∫ x in (0 : ℝ)..Real.pi, Real.exp (2 * lam.im * x) ≤
      Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hint_neg (Real.exp_pos (2 * Real.pi * lam.im)).le
    rw [integral_exp_pos_shift, habs, div_eq_mul_inv, ← one_div]
    rwa [habs] at h1
  have hexp_11 (x : ℝ) : ‖Complex.exp (Complex.I * lam * (x : ℂ)) *
      star (Complex.exp (Complex.I * star lam * (x : ℂ)))‖ = 1 := by
    rw [norm_mul, norm_star, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    simp [Complex.mul_re, Complex.conj_im]
  have hexp_22 (x : ℝ) : ‖Complex.exp (-Complex.I * lam * (x : ℂ)) *
      star (Complex.exp (-Complex.I * star lam * (x : ℂ)))‖ = 1 := by
    rw [norm_mul, norm_star, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    simp [Complex.mul_re, Complex.conj_im]
  have hexp_12 (x : ℝ) : ‖Complex.exp (Complex.I * lam * (x : ℂ)) *
      star (Complex.exp (-Complex.I * star lam * (x : ℂ)))‖ = Real.exp (-2 * lam.im * x) := by
    rw [norm_mul, norm_star, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    congr 1; simp [Complex.mul_re, Complex.conj_im]; ring
  have hexp_21 (x : ℝ) : ‖Complex.exp (-Complex.I * lam * (x : ℂ)) *
      star (Complex.exp (Complex.I * star lam * (x : ℂ)))‖ = Real.exp (2 * lam.im * x) := by
    rw [norm_mul, norm_star, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    congr 1; simp [Complex.mul_re, Complex.conj_im]; ring
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [fundCol_def, fundCol_def]
    have hle := norm_diracInner_of_pt_bound (fun l ↦ F.mat_continuousOn hlam l j)
      (fun l ↦ Z.mat_continuousOn hstar l j) (g := fun _ ↦ (3 : ℝ)) intervalIntegrable_const
      fun x hxI ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [show F.mat lam 0 0 x * star (Z.mat (star lam) 0 0 x) +
              F.mat lam 1 0 x * star (Z.mat (star lam) 1 0 x) =
              ((1 + F.rem lam 0 0 x) * star (1 + Z.rem (star lam) 0 0 x) +
                F.rem lam 1 0 x * star (Z.rem (star lam) 1 0 x)) *
                (Complex.exp (Complex.I * lam * (x : ℂ)) *
                  star (Complex.exp (Complex.I * star lam * (x : ℂ)))) by
              simp only [F.mat_eq_zero_zero, F.mat_eq_one_zero, Z.mat_eq_zero_zero,
                Z.mat_eq_one_zero, star_mul']; ring, norm_mul, hexp_11, mul_one]
          exact diag_quad_norm_le ((hremF 0 0 x hxI).trans hδhalf)
            ((hremZ 0 0 x hxI).trans hδhalf) ((hremF 1 0 x hxI).trans hδhalf)
            ((hremZ 1 0 x hxI).trans hδhalf)
        · rw [show F.mat lam 0 1 x * star (Z.mat (star lam) 0 1 x) +
              F.mat lam 1 1 x * star (Z.mat (star lam) 1 1 x) =
              ((1 + F.rem lam 1 1 x) * star (1 + Z.rem (star lam) 1 1 x) +
                F.rem lam 0 1 x * star (Z.rem (star lam) 0 1 x)) *
                (Complex.exp (-Complex.I * lam * (x : ℂ)) *
                  star (Complex.exp (-Complex.I * star lam * (x : ℂ)))) by
              simp only [F.mat_eq_zero_one, F.mat_eq_one_one, Z.mat_eq_zero_one,
                Z.mat_eq_one_one, star_mul']; ring, norm_mul, hexp_22, mul_one]
          exact diag_quad_norm_le ((hremF 1 1 x hxI).trans hδhalf)
            ((hremZ 1 1 x hxI).trans hδhalf) ((hremF 0 1 x hxI).trans hδhalf)
            ((hremZ 0 1 x hxI).trans hδhalf)
    exact hle.trans (by simp [smul_eq_mul, mul_comm])
  · rw [fundCol_def, fundCol_def]
    have hdom : IntervalIntegrable (fun x : ℝ ↦ 3 * δ * Real.exp (-2 * lam.im * x))
        volume 0 Real.pi := (continuous_const.mul (by fun_prop)).intervalIntegrable 0 Real.pi
    have hle := norm_diracInner_of_pt_bound (fun j ↦ F.mat_continuousOn hlam j 0)
      (fun j ↦ Z.mat_continuousOn hstar j 1) hdom fun x hxI ↦ by
        rw [show F.mat lam 0 0 x * star (Z.mat (star lam) 0 1 x) +
            F.mat lam 1 0 x * star (Z.mat (star lam) 1 1 x) =
            ((1 + F.rem lam 0 0 x) * star (Z.rem (star lam) 0 1 x) +
              F.rem lam 1 0 x * star (1 + Z.rem (star lam) 1 1 x)) *
              (Complex.exp (Complex.I * lam * (x : ℂ)) *
                star (Complex.exp (-Complex.I * star lam * (x : ℂ)))) by
            simp only [F.mat_eq_zero_zero, F.mat_eq_one_zero, Z.mat_eq_zero_one,
              Z.mat_eq_one_one, star_mul']; ring, norm_mul, hexp_12]
        exact mul_le_mul_of_nonneg_right
          (offdiag_quad_norm_le hδhalf (hremF 0 0 x hxI) (hremZ 0 1 x hxI)
            (hremF 1 0 x hxI) (hremZ 1 1 x hxI)) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul] at hle
    calc ‖diracInner (ofContinuousOn _ _) (ofContinuousOn _ _)‖
      _ ≤ (3 * δ) * ∫ x in (0 : ℝ)..Real.pi, Real.exp (-2 * lam.im * x) := hle
      _ ≤ (3 * δ) * (1 / (|lam.im| + 1)) := by gcongr
      _ = 3 * δ / (|lam.im| + 1) := by ring
  · rw [fundCol_def, fundCol_def]
    have hdom : IntervalIntegrable (fun x : ℝ ↦ 3 * δ * Real.exp (2 * lam.im * x))
        volume 0 Real.pi := (continuous_const.mul (by fun_prop)).intervalIntegrable 0 Real.pi
    have hle := norm_diracInner_of_pt_bound (fun j ↦ F.mat_continuousOn hlam j 1)
      (fun j ↦ Z.mat_continuousOn hstar j 0) hdom fun x hxI ↦ by
        rw [show F.mat lam 0 1 x * star (Z.mat (star lam) 0 0 x) +
            F.mat lam 1 1 x * star (Z.mat (star lam) 1 0 x) =
            ((1 + F.rem lam 1 1 x) * star (Z.rem (star lam) 1 0 x) +
              F.rem lam 0 1 x * star (1 + Z.rem (star lam) 0 0 x)) *
              (Complex.exp (-Complex.I * lam * (x : ℂ)) *
                star (Complex.exp (Complex.I * star lam * (x : ℂ)))) by
            simp only [F.mat_eq_zero_one, F.mat_eq_one_one, Z.mat_eq_zero_zero,
              Z.mat_eq_one_zero, star_mul']; ring, norm_mul, hexp_21]
        exact mul_le_mul_of_nonneg_right
          (offdiag_quad_norm_le hδhalf (hremF 1 1 x hxI) (hremZ 1 0 x hxI)
            (hremF 0 1 x hxI) (hremZ 0 0 x hxI)) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul] at hle
    calc ‖diracInner (ofContinuousOn _ _) (ofContinuousOn _ _)‖
      _ ≤ (3 * δ) * ∫ x in (0 : ℝ)..Real.pi, Real.exp (2 * lam.im * x) := hle
      _ ≤ (3 * δ) * (Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) := by gcongr
      _ = 3 * δ * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) := by ring

/-- **Equations `(22)`–`(25)`**: cross-inner product decay
`‖⟨Y_+^{[j]}, Z_-^{[k]}⟩‖ ≤ ε ‖Y_+^{[j]}‖ ‖Z_-^{[k]}‖` for all $j, k \in \{0, 1\}$. -/
theorem diracInner_fundCol_adjointFundCol_o1 {P Q : ℝ → ℂ} {r lam0 lam0' : ℝ} (hr : 0 < r)
    (F : DiracAsymptoticFundMat P Q r lam0 true)
    (Z : DiracAsymptoticFundMat (star ∘ Q) (star ∘ P) r lam0' false)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K > 0, ∀ lam : ℂ, K ≤ lam.im →
      ∀ (hlam : lam ∈ omegaPlus r lam0) (_hlam' : lam ∈ omegaPlus r lam0')
        (hstar : star lam ∈ omegaMinus r lam0'),
        ∀ j k : Fin 2,
          ‖diracInner (fundCol F lam hlam j) (fundCol Z (star lam) hstar k)‖ ≤
            ε * ‖fundCol F lam hlam j‖ * ‖fundCol Z (star lam) hstar k‖ := by
  obtain ⟨c₉, hc₉, _, _, RF, _, hF⟩ := fundMat_plus_bounds hr F
  obtain ⟨c₉', hc₉', _, _, RZ, _, hZ⟩ := adjointFundMat_minus_bounds hr Z
  let cprod := c₉ * c₉'
  have hcprod : 0 < cprod := mul_pos hc₉ hc₉'
  let δ := min (1 / 2 : ℝ) (ε * cprod / 6)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨RF', _, hRF'⟩ := F.rem_tendsto_zero δ hδ
  obtain ⟨RZ', _, hRZ'⟩ := Z.rem_tendsto_zero δ hδ
  let M₀ := max (max 1 (max RF RZ)) (max (max RF' RZ') (12 * Real.pi / (ε * cprod)))
  let K := 1 + M₀
  have hM₀_nn : 0 ≤ M₀ := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨K, by linarith, fun lam hlam_im hlam hlam' hstar j k ↦ ?_⟩
  have hM₀_le : M₀ ≤ lam.im := by simp only [K] at hlam_im; linarith
  have him1 : 1 ≤ lam.im := ((le_max_left _ _).trans (le_max_left _ _)).trans hM₀_le
  have him_abs : |lam.im| = lam.im := abs_of_pos (by linarith)
  have hnorm_ge : K ≤ ‖lam‖ := hlam_im.trans (him_abs ▸ Complex.abs_im_le_norm lam)
  have hnorm_star : K ≤ ‖star lam‖ := by simpa [Complex.norm_conj] using hnorm_ge
  have hlt_of_M₀ {X : ℝ} (hX : X ≤ M₀) : X < ‖lam‖ :=
    lt_of_lt_of_le (by simp only [K]; linarith) hnorm_ge
  have hRF_lt : RF < ‖lam‖ :=
    hlt_of_M₀ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hRZ_lt : RZ < ‖lam‖ :=
    hlt_of_M₀ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hRF'_lt : RF' < ‖lam‖ :=
    hlt_of_M₀ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hRZ'_lt : RZ' < ‖star lam‖ := lt_of_lt_of_le (by
    have : RZ' ≤ M₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    simp only [K]; linarith) hnorm_star
  have hpi_le : 12 * Real.pi / (ε * cprod) ≤ lam.im :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM₀_le
  obtain ⟨_, _, hY0, hY1⟩ := hF lam hlam hRF_lt
  obtain ⟨hZ0, hZ1⟩ := hZ lam hlam' hRZ_lt
  obtain ⟨hdiag, h01_bd, h10_bd⟩ := diracInner_fundCol_adjointFundCol_entry_bounds F Z hlam hstar
    him1 hδ.le (min_le_left _ _) (fun a b x hx ↦ (hRF' lam hlam hRF'_lt a b x hx).le)
    (fun a b x hx ↦ (hRZ' (star lam) hstar hRZ'_lt a b x hx).le)
  have hden_sq : (Real.sqrt |lam.im| + 1) ^ 2 ≤ 2 * (|lam.im| + 1) := by
    have := Real.sq_sqrt (abs_nonneg lam.im); nlinarith [sq_nonneg (Real.sqrt |lam.im| - 1)]
  have h_exp_ge : lam.im / 4 ≤ Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2 := by
    simpa [him_abs] using exp_pi_mul_div_sqrt_add_one_sq_ge him1
  have hδ_le : 3 * δ ≤ ε * cprod / 2 := by linarith [show δ ≤ ε * cprod / 6 from min_le_right _ _]
  have hden_pos : 0 < Real.sqrt |lam.im| + 1 := by positivity
  have hdiag_finish : ∀ (a : Fin 2),
      cprod * (Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2) ≤
        ‖fundCol F lam hlam a‖ * ‖fundCol Z (star lam) hstar a‖ →
      ‖diracInner (fundCol F lam hlam a) (fundCol Z (star lam) hstar a)‖ ≤
        ε * ‖fundCol F lam hlam a‖ * ‖fundCol Z (star lam) hstar a‖ := fun a hpa ↦
    calc ‖diracInner (fundCol F lam hlam a) (fundCol Z (star lam) hstar a)‖
      _ ≤ 3 * Real.pi := hdiag a
      _ ≤ ε * (cprod * (lam.im / 4)) := by
          rw [div_le_iff₀ (mul_pos hε hcprod)] at hpi_le; nlinarith
      _ ≤ ε * (cprod * (Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_exp_ge hcprod.le) hε.le
      _ ≤ ε * (‖fundCol F lam hlam a‖ * ‖fundCol Z (star lam) hstar a‖) :=
          mul_le_mul_of_nonneg_left hpa hε.le
      _ = ε * ‖fundCol F lam hlam a‖ * ‖fundCol Z (star lam) hstar a‖ := by ring
  fin_cases j <;> fin_cases k
  · refine hdiag_finish 0 ?_
    calc cprod * (Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2)
      _ = (c₉ / (Real.sqrt |lam.im| + 1)) *
          (c₉' * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) := by
          dsimp [cprod]; field_simp [hden_pos.ne']
      _ ≤ ‖fundCol F lam hlam 0‖ * ‖fundCol Z (star lam) hstar 0‖ :=
          mul_le_mul hY0.1 hZ0.1 (by positivity) (norm_nonneg _)
  · have hprod : cprod / 2 / (|lam.im| + 1) ≤
        ‖fundCol F lam hlam 0‖ * ‖fundCol Z (star lam) hstar 1‖ :=
      calc cprod / 2 / (|lam.im| + 1)
        _ = cprod / (2 * (|lam.im| + 1)) := by field_simp
        _ ≤ cprod / (Real.sqrt |lam.im| + 1) ^ 2 :=
            div_le_div_of_nonneg_left hcprod.le (by positivity) hden_sq
        _ = (c₉ / (Real.sqrt |lam.im| + 1)) * (c₉' / (Real.sqrt |lam.im| + 1)) := by
            dsimp [cprod]; field_simp [hden_pos.ne']
        _ ≤ ‖fundCol F lam hlam 0‖ * ‖fundCol Z (star lam) hstar 1‖ :=
            mul_le_mul hY0.1 hZ1.1 (by positivity) (norm_nonneg _)
    calc ‖diracInner (fundCol F lam hlam 0) (fundCol Z (star lam) hstar 1)‖
      _ ≤ 3 * δ / (|lam.im| + 1) := h01_bd
      _ ≤ (ε * cprod / 2) / (|lam.im| + 1) := div_le_div_of_nonneg_right hδ_le (by positivity)
      _ = ε * (cprod / 2 / (|lam.im| + 1)) := by ring
      _ ≤ ε * (‖fundCol F lam hlam 0‖ * ‖fundCol Z (star lam) hstar 1‖) := by gcongr
      _ = ε * ‖fundCol F lam hlam 0‖ * ‖fundCol Z (star lam) hstar 1‖ := by ring
  · have hexp : Real.exp (Real.pi * |lam.im|) ^ 2 = Real.exp (2 * Real.pi * |lam.im|) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hprod : cprod / 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) ≤
        ‖fundCol F lam hlam 1‖ * ‖fundCol Z (star lam) hstar 0‖ :=
      calc cprod / 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)
        _ = (cprod * Real.exp (2 * Real.pi * |lam.im|)) / (2 * (|lam.im| + 1)) := by field_simp
        _ ≤ (cprod * Real.exp (2 * Real.pi * |lam.im|)) / (Real.sqrt |lam.im| + 1) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
        _ = (c₉ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) *
            (c₉' * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) := by
            dsimp [cprod]; rw [← hexp]; field_simp [hden_pos.ne']
        _ ≤ ‖fundCol F lam hlam 1‖ * ‖fundCol Z (star lam) hstar 0‖ :=
            mul_le_mul hY1.1 hZ0.1 (by positivity) (norm_nonneg _)
    calc ‖diracInner (fundCol F lam hlam 1) (fundCol Z (star lam) hstar 0)‖
      _ ≤ 3 * δ * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) := h10_bd
      _ ≤ (ε * cprod / 2) * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1) := by gcongr
      _ = ε * (cprod / 2 * Real.exp (2 * Real.pi * |lam.im|) / (|lam.im| + 1)) := by ring
      _ ≤ ε * (‖fundCol F lam hlam 1‖ * ‖fundCol Z (star lam) hstar 0‖) := by gcongr
      _ = ε * ‖fundCol F lam hlam 1‖ * ‖fundCol Z (star lam) hstar 0‖ := by ring
  · refine hdiag_finish 1 ?_
    calc cprod * (Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1) ^ 2)
      _ = (c₉ * Real.exp (Real.pi * |lam.im|) / (Real.sqrt |lam.im| + 1)) *
          (c₉' / (Real.sqrt |lam.im| + 1)) := by
          dsimp [cprod]; field_simp [hden_pos.ne']
      _ ≤ ‖fundCol F lam hlam 1‖ * ‖fundCol Z (star lam) hstar 1‖ :=
          mul_le_mul hY1.1 hZ1.1 (by positivity) (norm_nonneg _)

private lemma isDiracSolution_eq_linear_comb {P Q : ℝ → ℂ} {r lam0 : ℝ} {isPlus : Bool}
    (F : DiracAsymptoticFundMat P Q r lam0 isPlus) {lam : ℂ}
    (hlam : lam ∈ if isPlus then omegaPlus r lam0 else omegaMinus r lam0)
    {y : DiracHilbert} (hy : IsDiracSolution P Q lam y) :
    ∃ C₁ C₂ : ℂ, y = C₁ • fundCol F lam hlam 0 + C₂ • fundCol F lam hlam 1 := by
  obtain ⟨u, huc, hu_ac, rfl⟩ := (isDiracSolution_iff_exists_ac P Q lam y).mp hy
  obtain ⟨C₁, C₂, hCu⟩ :=
    (F.col_isDiracACSolution lam hlam 0).exists_linear_comb_of_wronskian_ne_zero
      (F.col_isDiracACSolution lam hlam 1) hu_ac (left_mem_Icc.mpr Real.pi_pos.le)
      (F.wronskian_ne_zero lam hlam 0 (left_mem_Icc.mpr Real.pi_pos.le))
  have hc0 (j : Fin 2) : ContinuousOn (fun x ↦ C₁ * F.mat lam j 0 x) (Icc 0 Real.pi) :=
    continuousOn_const.mul (F.mat_continuousOn hlam j 0)
  have hc1 (j : Fin 2) : ContinuousOn (fun x ↦ C₂ * F.mat lam j 1 x) (Icc 0 Real.pi) :=
    continuousOn_const.mul (F.mat_continuousOn hlam j 1)
  refine ⟨C₁, C₂, ?_⟩
  calc ofContinuousOn u huc
    _ = ofContinuousOn (fun j x ↦ C₁ * F.mat lam j 0 x + C₂ * F.mat lam j 1 x)
          (fun j ↦ (hc0 j).add (hc1 j)) := ofContinuousOn_congr huc _ hCu
    _ = ofContinuousOn (fun j x ↦ C₁ * F.mat lam j 0 x) hc0 +
          ofContinuousOn (fun j x ↦ C₂ * F.mat lam j 1 x) hc1 := ofContinuousOn_add hc0 hc1
    _ = C₁ • fundCol F lam hlam 0 + C₂ • fundCol F lam hlam 1 := by
        rw [fundCol_def, fundCol_def, ← ofContinuousOn_smul C₁, ← ofContinuousOn_smul C₂]

/-- **Equation `(26)`**: for any $\varepsilon > 0$ there exists $K > 0$ such that
$|\langle \mathbf{y}, \mathbf{z} \rangle| \le \varepsilon \|\mathbf{y}\|_{\mathbb{H}}
\|\mathbf{z}\|_{\mathbb{H}}$ for all solutions $\mathbf{y}, \mathbf{z}$ of `(1)` and `(1*)`
whenever $\mathrm{Im}\,\lambda \ge K$. -/
theorem diracInner_solution_le_eps_mul_norms {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K > 0, ∀ (lam : ℂ) (y z : DiracHilbert), K ≤ lam.im →
      IsDiracSolution P Q lam y → IsAdjointDiracSolution P Q lam z →
      ‖diracInner y z‖ ≤ ε * (‖y‖ * ‖z‖) := by
  obtain ⟨lam0, _, ⟨F⟩⟩ := exists_diracAsymptoticFundMat_plus hP hQ zero_lt_one
  obtain ⟨lam0', _, ⟨Z⟩⟩ := exists_adjointDiracAsymptoticFundMat_plus hP hQ zero_lt_one
  obtain ⟨c₁₂, hc₁₂, R₁, hR₁0, hF_comb⟩ := fundCol_comb_lower_bounds zero_lt_one F
  obtain ⟨c₁₂', hc₁₂', R₂, hR₂0, hZ_comb⟩ := adjointFundCol_comb_lower_bounds zero_lt_one Z
  let δ := ε * (c₁₂ * c₁₂')
  obtain ⟨K₀, _, h_cross⟩ :=
    diracInner_fundCol_adjointFundCol_o1 zero_lt_one F Z (by positivity : 0 < δ)
  let K := 1 + max (max 0 K₀) (max R₁ R₂)
  refine ⟨K, by positivity, fun lam y z hlam_im hy hz ↦ ?_⟩
  have hK₀ : K₀ ≤ lam.im := le_trans ((le_max_right _ _).trans (le_max_left _ _))
    (by simp only [K] at hlam_im; linarith)
  have him_gt : -1 < lam.im := by
    have : 0 ≤ max (max 0 K₀) (max R₁ R₂) := (le_max_left _ _).trans (le_max_left _ _)
    simp only [K] at hlam_im; linarith
  have hnorm_ge : K ≤ ‖lam‖ := hlam_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm lam))
  have hR1 : R₁ < ‖lam‖ := lt_of_lt_of_le (by
    have : R₁ ≤ max (max 0 K₀) (max R₁ R₂) := (le_max_left _ _).trans (le_max_right _ _)
    simp only [K]; linarith) hnorm_ge
  have hR2 : R₂ < ‖lam‖ := lt_of_lt_of_le (by
    have : R₂ ≤ max (max 0 K₀) (max R₁ R₂) := (le_max_right _ _).trans (le_max_right _ _)
    simp only [K]; linarith) hnorm_ge
  have hlam : lam ∈ omegaPlus 1 lam0 := (mem_omegaPlus_iff _ _ _).mpr ⟨him_gt, hR₁0.trans_lt hR1⟩
  have hlam' : lam ∈ omegaPlus 1 lam0' :=
    (mem_omegaPlus_iff _ _ _).mpr ⟨him_gt, hR₂0.trans_lt hR2⟩
  have hstar : star lam ∈ omegaMinus 1 lam0' := star_mem_omegaMinus_iff.mpr hlam'
  obtain ⟨C₁, C₂, rfl⟩ := isDiracSolution_eq_linear_comb F hlam hy
  obtain ⟨D₁, D₂, rfl⟩ := isDiracSolution_eq_linear_comb Z hstar hz
  let Y₀ := fundCol F lam hlam 0; let Y₁ := fundCol F lam hlam 1
  let Z₀ := fundCol Z (star lam) hstar 0; let Z₁ := fundCol Z (star lam) hstar 1
  have hexp : diracInner (C₁ • Y₀ + C₂ • Y₁) (D₁ • Z₀ + D₂ • Z₁) =
      C₁ * star D₁ * diracInner Y₀ Z₀ + C₁ * star D₂ * diracInner Y₀ Z₁ +
        C₂ * star D₁ * diracInner Y₁ Z₀ + C₂ * star D₂ * diracInner Y₁ Z₁ := by
    simp only [diracInner_add_left, diracInner_add_right, diracInner_smul_left,
      diracInner_smul_right]; ring
  have h_tri : ‖diracInner (C₁ • Y₀ + C₂ • Y₁) (D₁ • Z₀ + D₂ • Z₁)‖ ≤
      ‖C₁‖ * ‖D₁‖ * ‖diracInner Y₀ Z₀‖ + ‖C₁‖ * ‖D₂‖ * ‖diracInner Y₀ Z₁‖ +
        ‖C₂‖ * ‖D₁‖ * ‖diracInner Y₁ Z₀‖ + ‖C₂‖ * ‖D₂‖ * ‖diracInner Y₁ Z₁‖ := by
    rw [hexp]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
      simp only [norm_mul, norm_star, le_rfl]
  have h00 : ‖diracInner Y₀ Z₀‖ ≤ δ * ‖Y₀‖ * ‖Z₀‖ := h_cross lam hK₀ hlam hlam' hstar 0 0
  have h01 : ‖diracInner Y₀ Z₁‖ ≤ δ * ‖Y₀‖ * ‖Z₁‖ := h_cross lam hK₀ hlam hlam' hstar 0 1
  have h10 : ‖diracInner Y₁ Z₀‖ ≤ δ * ‖Y₁‖ * ‖Z₀‖ := h_cross lam hK₀ hlam hlam' hstar 1 0
  have h11 : ‖diracInner Y₁ Z₁‖ ≤ δ * ‖Y₁‖ * ‖Z₁‖ := h_cross lam hK₀ hlam hlam' hstar 1 1
  have hY_lo : c₁₂ * (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖) ≤ ‖C₁ • Y₀ + C₂ • Y₁‖ :=
    (hF_comb lam hlam hR1 C₁ C₂).2.2.2
  have hZ_lo : c₁₂' * (‖D₁‖ * ‖Z₀‖ + ‖D₂‖ * ‖Z₁‖) ≤ ‖D₁ • Z₀ + D₂ • Z₁‖ :=
    (hZ_comb lam hlam' hR2 D₁ D₂).2
  calc ‖diracInner (C₁ • Y₀ + C₂ • Y₁) (D₁ • Z₀ + D₂ • Z₁)‖
    _ ≤ ‖C₁‖ * ‖D₁‖ * (δ * ‖Y₀‖ * ‖Z₀‖) + ‖C₁‖ * ‖D₂‖ * (δ * ‖Y₀‖ * ‖Z₁‖) +
        ‖C₂‖ * ‖D₁‖ * (δ * ‖Y₁‖ * ‖Z₀‖) + ‖C₂‖ * ‖D₂‖ * (δ * ‖Y₁‖ * ‖Z₁‖) :=
        h_tri.trans (by gcongr)
    _ = ε * ((c₁₂ * (‖C₁‖ * ‖Y₀‖ + ‖C₂‖ * ‖Y₁‖)) * (c₁₂' * (‖D₁‖ * ‖Z₀‖ + ‖D₂‖ * ‖Z₁‖))) := by
        dsimp [δ]; ring
    _ ≤ ε * (‖C₁ • Y₀ + C₂ • Y₁‖ * ‖D₁ • Z₀ + D₂ • Z₁‖) := by gcongr

/-- **Lemma 1 (upper half-plane)**: if $\langle \mathbf{y}, \mathbf{z} \rangle = 1$ for
solutions of `(1)` and `(1*)` with $\mathrm{Im}\,\lambda \ge K$, then
$\|\mathbf{y}\|_{\mathbb{H}} \|\mathbf{z}\|_{\mathbb{H}} \ge M$. -/
theorem lemma1_upper {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {M : ℝ} (hM : 0 < M) :
    ∃ K > 0, ∀ (lam : ℂ) (y z : DiracHilbert), K ≤ lam.im →
      IsDiracSolution P Q lam y → IsAdjointDiracSolution P Q lam z →
      diracInner y z = 1 → M ≤ ‖y‖ * ‖z‖ := by
  obtain ⟨K, hK, hbd⟩ := diracInner_solution_le_eps_mul_norms hP hQ (one_div_pos.mpr hM)
  refine ⟨K, hK, fun lam y z him hy hz h_inner ↦ ?_⟩
  have h1 := hbd lam y z him hy hz
  rw [h_inner, norm_one, one_div] at h1
  calc M = M * 1 := (mul_one M).symm
    _ ≤ M * (M⁻¹ * (‖y‖ * ‖z‖)) := by gcongr
    _ = ‖y‖ * ‖z‖ := by field_simp [hM.ne']

/-- **Lemma 1 (both half-planes)**: if $\langle \mathbf{y}, \mathbf{z} \rangle = 1$ for
solutions of `(1)` and `(1*)` with $|\mathrm{Im}\,\lambda| \ge K$, then
$\|\mathbf{y}\|_{\mathbb{H}} \|\mathbf{z}\|_{\mathbb{H}} \ge M$. -/
theorem lemma1_uniform {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {M : ℝ} (hM : 0 < M) :
    ∃ K > 0, ∀ (lam : ℂ) (y z : DiracHilbert), K ≤ |lam.im| →
      IsDiracSolution P Q lam y → IsAdjointDiracSolution P Q lam z →
      diracInner y z = 1 → M ≤ ‖y‖ * ‖z‖ := by
  have hP' : IntegrableOn (star ∘ Q) (Ioo 0 Real.pi) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hQ
  have hQ' : IntegrableOn (star ∘ P) (Ioo 0 Real.pi) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hP
  obtain ⟨K₁, hK₁, h1⟩ := lemma1_upper hP hQ hM
  obtain ⟨K₂, _, h2⟩ := lemma1_upper hP' hQ' hM
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left _ _), fun lam y z him hy hz h_inner ↦ ?_⟩
  rcases le_or_gt 0 lam.im with h0 | h0
  · rw [abs_of_nonneg h0] at him
    exact h1 lam y z ((le_max_left K₁ K₂).trans him) hy hz h_inner
  · rw [abs_of_neg h0] at him
    have hstar_im : K₂ ≤ (star lam).im := by
      simpa [Complex.conj_im] using (le_max_right K₁ K₂).trans him
    have hz' : IsAdjointDiracSolution (star ∘ Q) (star ∘ P) (star lam) (conjSwapHilbert z) := by
      have h := hz.conjSwapHilbert_isDiracSolution
      have hPP : star ∘ (star ∘ P) = P := funext fun x ↦ star_star (P x)
      have hQQ : star ∘ (star ∘ Q) = Q := funext fun x ↦ star_star (Q x)
      change IsDiracSolution (star ∘ (star ∘ P)) (star ∘ (star ∘ Q)) (star (star lam))
        (conjSwapHilbert z)
      rwa [hPP, hQQ, star_star]
    have h_in' : diracInner (conjSwapHilbert y) (conjSwapHilbert z) = 1 := by
      rw [diracInner_conjSwapHilbert, h_inner, star_one]
    simpa only [norm_conjSwapHilbert] using h2 (star lam) (conjSwapHilbert y) (conjSwapHilbert z)
      hstar_im hy.conjSwapHilbert hz' h_in'

/-- **Lemma 1**: if $\mathbf{y}$ and $\mathbf{z}$ solve `(1)` and `(1*)` respectively along a
filter with $|\mathrm{Im}\,\lambda| \to \infty$ and $\langle \mathbf{y}, \mathbf{z} \rangle = 1$,
then $\|\mathbf{y}\|_{\mathbb{H}} \|\mathbf{z}\|_{\mathbb{H}} \to \infty$. -/
theorem lemma1 {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    {ι : Type*} {l : Filter ι} {lam : ι → ℂ} {y z : ι → DiracHilbert}
    (h_im : Tendsto (fun i ↦ |Complex.im (lam i)|) l atTop)
    (hy : ∀ i, IsDiracSolution P Q (lam i) (y i))
    (hz : ∀ i, IsAdjointDiracSolution P Q (lam i) (z i))
    (h_inner : ∀ i, diracInner (y i) (z i) = 1) :
    Tendsto (fun i ↦ ‖y i‖ * ‖z i‖) l atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨K, _, hK⟩ := lemma1_uniform hP hQ (show 0 < max M 1 by positivity)
  filter_upwards [h_im (Ici_mem_atTop K)] with i hi
  exact (le_max_left M 1).trans (hK (lam i) (y i) (z i) hi (hy i) (hz i) (h_inner i))

private lemma ac_of_hasDerivAt_everywhere {E E' : ℝ → ℂ}
    (hE : ∀ x : ℝ, HasDerivAt E (E' x) x) (hE' : Continuous E') :
    AbsolutelyContinuousOnInterval E 0 Real.pi :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    Real.pi_pos.le hE'.integrableOn_Icc).mpr fun x _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE t)
        (hE'.intervalIntegrable 0 x)]; ring).1

/-- Non-vacuity witness for **Lemma 1** with $P = 0$, $Q = -i$, and $\lambda_n = (n + 1)i$. -/
theorem lemma1_nonvacuous_witness :
    ∃ (P Q : ℝ → ℂ) (lam : ℕ → ℂ) (y z : ℕ → DiracHilbert),
      P = 0 ∧ Q = (fun _ ↦ -Complex.I) ∧
      IntegrableOn P (Ioo 0 Real.pi) ∧ IntegrableOn Q (Ioo 0 Real.pi) ∧
      Tendsto (fun n ↦ |Complex.im (lam n)|) atTop atTop ∧
      (∀ n, IsDiracSolution P Q (lam n) (y n)) ∧
      (∀ n, IsAdjointDiracSolution P Q (lam n) (z n)) ∧
      (∀ n, diracInner (y n) (z n) = 1) ∧
      Tendsto (fun n ↦ ‖y n‖ * ‖z n‖) atTop atTop := by
  let P : ℝ → ℂ := 0
  let Q : ℝ → ℂ := fun _ ↦ -Complex.I
  let lam : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ) * Complex.I
  let u : ℕ → Fin 2 → ℝ → ℂ := fun n i x ↦ match i with
    | 0 => 0
    | 1 => (Real.exp ((n + 1 : ℝ) * x) : ℂ)
  let v : ℕ → Fin 2 → ℝ → ℂ := fun n i x ↦ match i with
    | 0 => (Complex.I / (2 * (Real.pi : ℂ) * star (lam n))) * (Real.exp (-(n + 1 : ℝ) * x) : ℂ)
    | 1 => (1 / (Real.pi : ℂ)) * (Real.exp (-(n + 1 : ℝ) * x) : ℂ)
  have huc (n : ℕ) (i : Fin 2) : ContinuousOn (u n i) (Icc 0 Real.pi) := by
    fin_cases i <;> exact Continuous.continuousOn (by fun_prop)
  have hvc (n : ℕ) (i : Fin 2) : ContinuousOn (v n i) (Icc 0 Real.pi) := by
    fin_cases i <;> exact Continuous.continuousOn (by fun_prop)
  let y : ℕ → DiracHilbert := fun n ↦ ofContinuousOn (u n) (huc n)
  let z : ℕ → DiracHilbert := fun n ↦ ofContinuousOn (v n) (hvc n)
  have hP : IntegrableOn P (Ioo 0 Real.pi) :=
    integrableOn_const (C := (0 : ℂ)) (hs := by simp [Real.volume_Ioo])
  have hQ : IntegrableOn Q (Ioo 0 Real.pi) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hexp_d (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ (Real.exp (c * t) : ℂ))
      ((c : ℂ) * (Real.exp (c * x) : ℂ)) x :=
    (((hasDerivAt_id x).const_mul c).exp.ofReal_comp).congr_deriv
      (by simp only [id_eq]; push_cast; ring)
  have hy_sol (n : ℕ) : IsDiracSolution P Q (lam n) (y n) := by
    refine (isDiracSolution_iff_exists_ac P Q (lam n) (y n)).mpr ⟨u n, huc n, ⟨?_, ?_⟩, rfl⟩
    · intro i; fin_cases i
      · exact ((LipschitzWith.const (0 : ℂ)).lipschitzOnWith).absolutelyContinuousOnInterval
      · exact ac_of_hasDerivAt_everywhere (fun x ↦ hexp_d (n + 1) x) (by fun_prop)
    · filter_upwards with x
      have hd1 : deriv (u n 1) x = ((n + 1 : ℝ) : ℂ) * (Real.exp ((n + 1 : ℝ) * x) : ℂ) :=
        (hexp_d (n + 1) x).deriv
      have hd0 : deriv (u n 0) x = 0 := by simp [u]
      simp only [u, P, Q, lam, hd0, hd1, Pi.zero_apply, mul_zero, add_zero, zero_add]
      exact ⟨by ring, by ring⟩
  have hz_sol (n : ℕ) : IsAdjointDiracSolution P Q (lam n) (z n) := by
    refine (isDiracSolution_iff_exists_ac (star ∘ Q) (star ∘ P) (star (lam n)) (z n)).mpr
      ⟨v n, hvc n, ⟨?_, ?_⟩, rfl⟩
    · intro i; fin_cases i <;>
        exact ac_of_hasDerivAt_everywhere
          (fun x ↦ (hexp_d (-(n + 1 : ℝ)) x).const_mul _) (by fun_prop)
    · filter_upwards with x
      have hlam_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hstar_lam : (starRingEnd ℂ) (lam n) = -(((n : ℂ) + 1) * Complex.I) := by simp [lam]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hd0 : deriv (v n 0) x = (Complex.I / (2 * (Real.pi : ℂ) * star (lam n))) *
          (((-(n + 1 : ℝ) : ℝ) : ℂ) * (Real.exp (-(n + 1 : ℝ) * x) : ℂ)) :=
        ((hexp_d (-(n + 1 : ℝ)) x).const_mul _).deriv
      have hd1 : deriv (v n 1) x = (1 / (Real.pi : ℂ)) *
          (((-(n + 1 : ℝ) : ℝ) : ℂ) * (Real.exp (-(n + 1 : ℝ) * x) : ℂ)) :=
        ((hexp_d (-(n + 1 : ℝ)) x).const_mul _).deriv
      simp only [Function.comp_apply, P, Q, Pi.zero_apply, star_zero, zero_mul, add_zero]
      rw [hd0, hd1]; dsimp [v]
      constructor
      · rw [hstar_lam]; field_simp [hlam_ne, hpi_ne, Complex.I_ne_zero]
        simp only [map_neg, Complex.conj_I, neg_neg]; push_cast; ring
      · rw [hstar_lam]; push_cast; ring
  have h_inner (n : ℕ) : diracInner (y n) (z n) = 1 := by
    rw [diracInner_ofContinuousOn]
    have heq : (∫ x in (0 : ℝ)..Real.pi, (u n 0 x * star (v n 0 x) + u n 1 x * star (v n 1 x))) =
        ∫ _ in (0 : ℝ)..Real.pi, (1 / (Real.pi : ℂ)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [u, v, zero_mul, zero_add, star_mul', star_div₀, star_one, Complex.star_def,
        Complex.conj_ofReal]
      rw [← mul_assoc, mul_comm (Real.exp ((n + 1 : ℝ) * x) : ℂ) (1 / (Real.pi : ℂ)),
        mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, mul_one]
    rw [heq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
  have h_im : Tendsto (fun n ↦ |Complex.im (lam n)|) atTop atTop := by
    have heq : (fun n : ℕ ↦ |Complex.im (lam n)|) = fun n : ℕ ↦ (n : ℝ) + 1 := by
      ext n; simp [lam, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    rw [heq]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ⟨P, Q, lam, y, z, rfl, rfl, hP, hQ, h_im, hy_sol, hz_sol, h_inner,
    lemma1 hP hQ h_im hy_sol hz_sol h_inner⟩

end Papers.arxiv_2506_17102
