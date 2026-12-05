module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl D. Offner, "A Best Possible General
   Form of the Master Theorem for Divide-and-Conquer Recurrences", arXiv:2507.16064,
   https://arxiv.org/abs/2507.16064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16064.AkraBazziKernel
public import Papers.arxiv_2507_16064.MasterTheorem
public import PaperLib.Analysis.Asymptotics.ORegular.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Perturbation Class, Integral Test, and Sufficiency

This module formalizes Sections 6.1, 6.3, 6.4, and Section 7 (Part 1, sufficiency) of Offner
(`arXiv:2507.16064`, `divide_and_conquer.tex`), covering:
- The perturbation class $H(\lambda, \mu)$ (`PerturbationClass`, `mem_perturbationClass_iff`,
  `perturbationClass_def`, `perturbationClass_mono_x₀`).
- Stretched O-regular variation window bounds for $g$ on $[x / M_0, x]$ and the integral kernel
  brackets `bounds_on_g_integral` (`bounds_on_g_integral_of_gt_M0`), for $p = 0$ and $p > 0$.
- Perturbation bounds `(eq1)` and `(eq2)` via `exists_x0_perturbation_bounds`.
- Multiplicative integral test for antitone nonnegative functions
  (`antitone_div_integrableOn_Ioi_iff_bdd`, `antitone_integrableOn_div_iff_summable`,
  `tendsto_zero_of_integrableOn_div_antitone`) and elementary finite/infinite product bounds
  (`prod_one_add_le_exp_sum`, `exp_neg_le_prod_one_sub`, `one_add_sum_le_prod_one_add`,
  `prod_one_sub_le_exp_neg_sum`, and their $p$-power forms).
- Bochner integrability guards (`integrableOn_T_perturbed_of_measurable`,
  `integrableOn_T_perturbed_of_recurrence`, `integrableOn_T_perturbed_dirac`) and sufficiency
  (`akra_bazzi_perturbation_sufficient_bounds`, `akra_bazzi_perturbation_sufficient`, and
  `akra_bazzi_perturbation_sufficient_of_p_zero`).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2507_16064

/-! ### 1. The Perturbation Class $H(\lambda, \mu)$ -/

/-- The class $H(\lambda, \mu)$ of perturbations $h(x, t)$ satisfying
$-x \lambda(x) \le h(x, t) \le x \mu(x)$ for all $x \ge x_0$ and $t \in [m, M]$. -/
def PerturbationClass (m M x₀ : ℝ) (lam mu : ℝ → ℝ) : Set (ℝ → ℝ → ℝ) :=
  {h | ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, -x * lam x ≤ h x t ∧ h x t ≤ x * mu x}

/-- Membership characterization for `PerturbationClass`. -/
@[simp, grind =]
theorem mem_perturbationClass_iff {m M x₀ : ℝ} {lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ} :
    h ∈ PerturbationClass m M x₀ lam mu ↔
      ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, -x * lam x ≤ h x t ∧ h x t ≤ x * mu x := Iff.rfl

/-- Definitional unfolding of `PerturbationClass`. -/
theorem perturbationClass_def (m M x₀ : ℝ) (lam mu : ℝ → ℝ) :
    PerturbationClass m M x₀ lam mu =
      {h | ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, -x * lam x ≤ h x t ∧ h x t ≤ x * mu x} := by rfl

/-- Monotonicity of `PerturbationClass` in the threshold `x₀`. -/
theorem perturbationClass_mono_x₀ {m M x₀ x₁ : ℝ} {lam mu : ℝ → ℝ} (hx : x₀ ≤ x₁) :
    PerturbationClass m M x₀ lam mu ⊆ PerturbationClass m M x₁ lam mu :=
  fun _ hh x hx₁ t ht ↦ hh x (hx.trans hx₁) t ht

/-! ### 2. Window Bounds for $g$ and `bounds_on_g_integral` -/

/-- Stretched window bounds for $g$ with ratio $M_0 > 1$ valid for all $x > \max(M_0, M_0 x_g)$
and $t \in [x / M_0, x]$. -/
theorem exists_isORegularOn_M0_of_gt {g : ℝ → ℝ} {x_g M₀ : ℝ}
    (hg : Asymptotics.IsORegularOn g x_g) (hM₀ : 1 < M₀) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧
      ∀ x > max M₀ (M₀ * x_g), ∀ t ∈ Set.Icc (x / M₀) x, A * g x ≤ g t ∧ g t ≤ B * g x := by
  obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := hg.exists_bounds_for_c hM₀
  refine ⟨A, B, hA, hA1, h1B, fun x hx t ht ↦ ?_⟩
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hxg_lt : x_g < x := (le_mul_of_one_le_left hg.x₀_nonneg hM₀.le).trans_lt
    ((le_max_right M₀ (M₀ * x_g)).trans_lt hx)
  have htxg : x_g ≤ t :=
    ((lt_div_iff₀ hM₀_pos).mpr (by linarith [le_max_right M₀ (M₀ * x_g)])).le.trans ht.1
  exact hbd x hxg_lt t htxg ht.1 ht.2

/-- Stretched window bounds for $g$ with ratio $M_0 > 1$ valid for all $x \ge x_0$ whenever
$x_0 > \max(M_0, M_0 x_g)$. -/
theorem exists_isORegularOn_M0 {g : ℝ → ℝ} {x_g M₀ x₀ : ℝ}
    (hg : Asymptotics.IsORegularOn g x_g) (hM₀ : 1 < M₀) (hx₀ : max M₀ (M₀ * x_g) < x₀) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧
      ∀ x ≥ x₀, ∀ t ∈ Set.Icc (x / M₀) x, A * g x ≤ g t ∧ g t ≤ B * g x := by
  obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := exists_isORegularOn_M0_of_gt hg hM₀
  exact ⟨A, B, hA, hA1, h1B, fun x hx ↦ hbd x (hx₀.trans_le hx)⟩

private lemma rpow_intervalIntegral_eq {p s x : ℝ} (hp : 0 ≤ p) (hs : 1 < s) (hx : 0 < x) :
    let K : ℝ := if p = 0 then Real.log s else (s ^ p - 1) / p
    0 < K ∧ ∫ u in (x / s)..x, u ^ (-p - 1) = x ^ (-p) * K := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hxs0 : 0 < x / s := div_pos hx hs0
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [↓reduceIte, neg_zero, Real.rpow_zero, one_mul, zero_sub]
    have hcongr : (fun u : ℝ ↦ u ^ (-1 : ℝ)) = fun u : ℝ ↦ u⁻¹ :=
      funext fun u ↦ Real.rpow_neg_one u
    rw [hcongr, integral_inv_of_pos hxs0 hx, div_div_eq_mul_div, mul_div_cancel_left₀ s hx.ne']
    exact ⟨Real.log_pos hs, rfl⟩
  · have hp_ne : p ≠ 0 := hp_pos.ne'
    simp only [hp_ne, ↓reduceIte]
    have hzero : (0 : ℝ) ∉ Set.uIcc (x / s) x := by
      rw [Set.uIcc_of_le (div_le_self hx.le hs.le)]
      exact fun h0 ↦ absurd h0.1 hxs0.not_ge
    refine ⟨div_pos (sub_pos.mpr (Real.one_lt_rpow hs hp_pos)) hp_pos, ?_⟩
    rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show (-p - 1 + 1 : ℝ) = -p by ring,
      show (x / s) ^ (-p) = x ^ (-p) * s ^ p by
        rw [Real.div_rpow hx.le hs0.le, Real.rpow_neg hs0.le, div_inv_eq_mul]]
    field_simp [hp_ne]; ring

private lemma rpow_intervalIntegral_const_le {p m₀ M₀ : ℝ} (hp : 0 ≤ p) (hm₀ : 1 < m₀)
    (hmM₀ : m₀ ≤ M₀) :
    (if p = 0 then Real.log m₀ else (m₀ ^ p - 1) / p) ≤
      (if p = 0 then Real.log M₀ else (M₀ ^ p - 1) / p) := by
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [↓reduceIte]; exact Real.log_le_log hm₀_pos hmM₀
  · simp only [hp_pos.ne', ↓reduceIte]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.rpow_le_rpow hm₀_pos.le hmM₀ hp_pos.le) 1) hp_pos.le

/-- Quantitative bounds on $x^p \int_{x/m_0}^x t^{-p-1} g(t)\,dt$ and
$x^p \int_{x/M_0}^x t^{-p-1} g(t)\,dt$ for all $x > \max(M_0, M_0 x_g)$, covering both
$p = 0$ and $p > 0$. -/
theorem bounds_on_g_integral_of_gt {g : ℝ → ℝ} {x_g m₀ M₀ p : ℝ}
    (hg : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hm₀ : 1 < m₀) (hmM₀ : m₀ ≤ M₀) (hp : 0 ≤ p) :
    ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ x > max M₀ (M₀ * x_g),
      C * g x ≤ x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ∧
      x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ≤
        x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ∧
      x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ≤ D * g x := by
  have hM₀ : 1 < M₀ := hm₀.trans_le hmM₀
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := exists_isORegularOn_M0_of_gt hg hM₀
  let K₀ : ℝ := if p = 0 then Real.log m₀ else (m₀ ^ p - 1) / p
  let K₁ : ℝ := if p = 0 then Real.log M₀ else (M₀ ^ p - 1) / p
  have hK₀_pos : 0 < K₀ := (rpow_intervalIntegral_eq hp hm₀ one_pos).1
  refine ⟨A * K₀, B * K₁, mul_pos hA hK₀_pos,
    mul_le_mul (hA1.trans h1B) (rpow_intervalIntegral_const_le hp hm₀ hmM₀) hK₀_pos.le
      (zero_le_one.trans h1B), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hM₀_pos.trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx)
  have hxg_M₀ : x_g ≤ x / M₀ :=
    ((lt_div_iff₀ hM₀_pos).mpr (by linarith [le_max_right M₀ (M₀ * x_g)])).le
  have hxM₀_pos : 0 < x / M₀ := div_pos hx_pos hM₀_pos
  have hdiv_le : x / M₀ ≤ x / m₀ := div_le_div_of_nonneg_left hx_pos.le hm₀_pos hmM₀
  have hxm₀_x : x / m₀ ≤ x := div_le_self hx_pos.le hm₀.le
  have hxM₀_x : x / M₀ ≤ x := hdiv_le.trans hxm₀_x
  have hφ_M₀ := hg.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable hxg_M₀ hxM₀_pos
    hxM₀_x (-p - 1)
  have hφ_m₀ := hg.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable (hxg_M₀.trans hdiv_le)
    (hxM₀_pos.trans_le hdiv_le) hxm₀_x (-p - 1)
  have hφ_mid := hg.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable hxg_M₀ hxM₀_pos
    hdiv_le (-p - 1)
  have hrpow : ∀ {a : ℝ}, 0 < a → a ≤ x →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-p - 1)) volume a x := fun {a} ha hax ↦
    ContinuousOn.intervalIntegrable_of_Icc hax
      (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ha.trans_le ht.1).ne')
  have hxp_nn : 0 ≤ x ^ p := Real.rpow_nonneg hx_pos.le p
  have hxp_inv : x ^ p * x ^ (-p) = 1 := by
    rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
  have h_low_int : (A * g x) * ∫ t in (x / m₀)..x, t ^ (-p - 1) ≤
      ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxm₀_x ((hrpow (hxM₀_pos.trans_le hdiv_le)
      hxm₀_x).const_mul _) hφ_m₀ fun t ht ↦ ?_
    rw [mul_comm (A * g x)]
    exact mul_le_mul_of_nonneg_left (hbd x hx t ⟨hdiv_le.trans ht.1, ht.2⟩).1
      (Real.rpow_nonneg ((hxM₀_pos.trans_le hdiv_le).trans_le ht.1).le _)
  have h_low : A * K₀ * g x ≤ x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t := by
    have h1 := mul_le_mul_of_nonneg_left h_low_int hxp_nn
    rw [(rpow_intervalIntegral_eq hp hm₀ hx_pos).2] at h1
    calc A * K₀ * g x = A * g x * (x ^ p * x ^ (-p) * K₀) := by rw [hxp_inv]; ring
      _ ≤ x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t := by linarith
  have h_mid : ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ≤
      ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hφ_mid hφ_m₀
    have hnn : 0 ≤ ∫ t in (x / M₀)..(x / m₀), t ^ (-p - 1) * g t :=
      intervalIntegral.integral_nonneg hdiv_le fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hxM₀_pos.trans_le ht.1).le _) (hg.nonneg (hxg_M₀.trans ht.1))
    linarith
  have h_up_int : ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ≤
      (B * g x) * ∫ t in (x / M₀)..x, t ^ (-p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxM₀_x hφ_M₀
      ((hrpow hxM₀_pos hxM₀_x).const_mul _) fun t ht ↦ ?_
    rw [mul_comm (B * g x)]
    exact mul_le_mul_of_nonneg_left (hbd x hx t ht).2
      (Real.rpow_nonneg (hxM₀_pos.trans_le ht.1).le _)
  have h_up : x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ≤ B * K₁ * g x := by
    have h1 := mul_le_mul_of_nonneg_left h_up_int hxp_nn
    rw [(rpow_intervalIntegral_eq hp hM₀ hx_pos).2] at h1
    calc x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t
        ≤ B * g x * (x ^ p * x ^ (-p) * K₁) := by linarith
      _ = B * K₁ * g x := by rw [hxp_inv]; ring
  exact ⟨h_low, mul_le_mul_of_nonneg_left h_mid hxp_nn, h_up⟩

/-- General threshold form of `bounds_on_g_integral` for $x \ge x_0$ with
$x_0 > \max(M_0, M_0 x_g)$. -/
theorem bounds_on_g_integral {g : ℝ → ℝ} {x_g m₀ M₀ x₀ p : ℝ}
    (hg : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hm₀ : 1 < m₀) (hmM₀ : m₀ ≤ M₀) (hx₀ : max M₀ (M₀ * x_g) < x₀) (hp : 0 ≤ p) :
    ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ x ≥ x₀,
      C * g x ≤ x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ∧
      x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ≤
        x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ∧
      x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ≤ D * g x := by
  obtain ⟨C, D, hC, hCD, hbd⟩ := bounds_on_g_integral_of_gt hg hg_meas hm₀ hmM₀ hp
  exact ⟨C, D, hC, hCD, fun x hx ↦ hbd x (hx₀.trans_le hx)⟩

/-- Form of `bounds_on_g_integral` for all $x > M_0$ when $x_g \le 1$. -/
theorem bounds_on_g_integral_of_gt_M0 {g : ℝ → ℝ} {x_g m₀ M₀ p : ℝ}
    (hg : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hxg : x_g ≤ 1) (hm₀ : 1 < m₀) (hmM₀ : m₀ ≤ M₀) (hp : 0 ≤ p) :
    ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ x > M₀,
      C * g x ≤ x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ∧
      x ^ p * ∫ t in (x / m₀)..x, t ^ (-p - 1) * g t ≤
        x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ∧
      x ^ p * ∫ t in (x / M₀)..x, t ^ (-p - 1) * g t ≤ D * g x := by
  obtain ⟨C, D, hC, hCD, hbd⟩ := bounds_on_g_integral_of_gt hg hg_meas hm₀ hmM₀ hp
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans (hm₀.trans_le hmM₀)
  have hmax : max M₀ (M₀ * x_g) = M₀ := max_eq_left (mul_le_of_le_one_right hM₀_pos.le hxg)
  exact ⟨C, D, hC, hCD, fun x hx ↦ hbd x (hmax.symm ▸ hx)⟩

/-! ### 3. Perturbation Bounds `(eq1)` and `(eq2)` -/

/-- Algebraic factorization relating the perturbed argument $x / t + h(x, t)$ to
$1 + t \cdot h(x, t) / x$. -/
theorem div_add_perturbation_eq {x t hxt : ℝ} (hx : x ≠ 0) (ht : t ≠ 0) :
    x / t + hxt = (x / t) * (1 + t * (hxt / x)) := by
  field_simp

/-- Deduction of `(eq1)` and `(eq2)` from explicit threshold inequalities on $\lambda$ and $\mu$. -/
theorem perturbation_eq1_eq2_of_bounds {m M m₀ M₀ x : ℝ} {lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hm : 0 < m) (hx : 0 < x)
    (hlam_nn : 0 ≤ lam x) (hmu_nn : 0 ≤ mu x)
    (hlam_bd : 1 / M₀ ≤ 1 / M - lam x) (hmu_bd : 1 / m + mu x ≤ 1 / m₀)
    (hh_bd : ∀ t ∈ Set.Icc m M, -x * lam x ≤ h x t ∧ h x t ≤ x * mu x) :
    ∀ t ∈ Set.Icc m M,
      (x / M₀ ≤ x * (1 / M - lam x) ∧
       x * (1 / M - lam x) ≤ x / t + h x t ∧
       x / t + h x t ≤ x * (1 / m + mu x) ∧
       x * (1 / m + mu x) ≤ x / m₀) ∧
      (1 - M * lam x ≤ 1 + t * (h x t / x) ∧
       1 + t * (h x t / x) ≤ 1 + M * mu x) := by
  intro t ht
  have ht_pos : 0 < t := hm.trans_le ht.1
  have hh := hh_bd t ht
  have heq1_1 : x / M₀ ≤ x * (1 / M - lam x) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hlam_bd hx.le
  have heq1_2 : x * (1 / M - lam x) ≤ x / t + h x t := by
    have hxt : x / M ≤ x / t := div_le_div_of_nonneg_left hx.le ht_pos ht.2
    linarith [show x * (1 / M - lam x) = x / M - x * lam x by ring]
  have heq1_3 : x / t + h x t ≤ x * (1 / m + mu x) := by
    have hxt : x / t ≤ x / m := div_le_div_of_nonneg_left hx.le hm ht.1
    linarith [show x * (1 / m + mu x) = x / m + x * mu x by ring]
  have heq1_4 : x * (1 / m + mu x) ≤ x / m₀ := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hmu_bd hx.le
  have heq2_1 : 1 - M * lam x ≤ 1 + t * (h x t / x) := by
    have hdiv : -lam x ≤ h x t / x := (le_div_iff₀ hx).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv ht_pos.le
    have hM_le := mul_le_mul_of_nonneg_right ht.2 hlam_nn
    linarith
  have heq2_2 : 1 + t * (h x t / x) ≤ 1 + M * mu x := by
    have hdiv : h x t / x ≤ mu x := (div_le_iff₀ hx).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv ht_pos.le
    have hM_le := mul_le_mul_of_nonneg_right ht.2 hmu_nn
    linarith
  exact ⟨⟨heq1_1, heq1_2, heq1_3, heq1_4⟩, ⟨heq2_1, heq2_2⟩⟩

/-- Existence of a threshold $x_0 \ge x_{\min}$ ($x_0 > M_0$) ensuring the uniform perturbation
bounds `(eq1)` and `(eq2)` for all $h \in H(\lambda, \mu)$ when $\lambda(x) \to 0$ and
$\mu(x) \to 0$. -/
theorem exists_x0_perturbation_bounds {m₀ m M M₀ x_min : ℝ} {lam mu : ℝ → ℝ}
    (hm₀ : 1 < m₀) (hm₀m : m₀ < m) (hmM : m ≤ M) (hMM₀ : M < M₀)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hlam_lim : Tendsto lam atTop (𝓝 0)) (hmu_lim : Tendsto mu atTop (𝓝 0)) :
    ∃ x₀ : ℝ, x_min ≤ x₀ ∧ M₀ < x₀ ∧
      (∀ x ≥ x₀,
        1 / M₀ ≤ 1 / M - lam x ∧
        M / M₀ ≤ 1 - M * lam x ∧
        0 < 1 - M * lam x ∧
        1 / m + mu x ≤ 1 / m₀) ∧
      (∀ h ∈ PerturbationClass m M x₀ lam mu, ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M,
        (x / M₀ ≤ x * (1 / M - lam x) ∧
         x * (1 / M - lam x) ≤ x / t + h x t ∧
         x / t + h x t ≤ x * (1 / m + mu x) ∧
         x * (1 / m + mu x) ≤ x / m₀) ∧
        (1 - M * lam x ≤ 1 + t * (h x t / x) ∧
         1 + t * (h x t / x) ≤ 1 + M * mu x)) := by
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  have hm_pos : 0 < m := hm₀_pos.trans hm₀m
  have hM_pos : 0 < M := hm_pos.trans_le hmM
  have hM₀_pos : 0 < M₀ := hM_pos.trans hMM₀
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hlam_lim.eventually (gt_mem_nhds (sub_pos.mpr (one_div_lt_one_div_of_lt hM_pos hMM₀))))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (hmu_lim.eventually (gt_mem_nhds (sub_pos.mpr (one_div_lt_one_div_of_lt hm₀_pos hm₀m))))
  let x₀ : ℝ := max x_min (max (M₀ + 1) (max X₁ X₂))
  have hM₀_x₀ : M₀ < x₀ :=
    (lt_add_one M₀).trans_le ((le_max_left (M₀ + 1) (max X₁ X₂)).trans (le_max_right x_min _))
  have hX₁_x₀ : X₁ ≤ x₀ :=
    ((le_max_left X₁ X₂).trans (le_max_right (M₀ + 1) _)).trans (le_max_right x_min _)
  have hX₂_x₀ : X₂ ≤ x₀ :=
    ((le_max_right X₁ X₂).trans (le_max_right (M₀ + 1) _)).trans (le_max_right x_min _)
  have h_coeff : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x ∧ M / M₀ ≤ 1 - M * lam x ∧
      0 < 1 - M * lam x ∧ 1 / m + mu x ≤ 1 / m₀ := fun x hx ↦ by
    have h1 : 1 / M₀ ≤ 1 / M - lam x := by linarith [hX₁ x (hX₁_x₀.trans hx)]
    have h2 : M / M₀ ≤ 1 - M * lam x := by
      have := mul_le_mul_of_nonneg_left h1 hM_pos.le
      rw [mul_one_div, mul_sub, mul_one_div_cancel hM_pos.ne'] at this
      exact this
    exact ⟨h1, h2, (div_pos hM_pos hM₀_pos).trans_le h2, by linarith [hX₂ x (hX₂_x₀.trans hx)]⟩
  refine ⟨x₀, le_max_left _ _, hM₀_x₀, h_coeff, fun h hh x hx t ht ↦ ?_⟩
  have hx1 : 1 ≤ x :=
    (hm₀.trans (hm₀m.trans (hmM.trans_lt hMM₀))).le.trans (hM₀_x₀.le.trans hx)
  have hc := h_coeff x hx
  exact perturbation_eq1_eq2_of_bounds hm_pos (hM₀_pos.trans (hM₀_x₀.trans_le hx))
    (hlam_nn x hx1) (hmu_nn x hx1) hc.1 hc.2.2.2 (mem_perturbationClass_iff.mp hh x hx) t ht

/-! ### 4. Integral Test for Antitone Functions and Product Bounds -/

private lemma antitoneOn_div_id {φ : ℝ → ℝ} (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x) : AntitoneOn (fun t ↦ φ t / t) (Set.Ici 1) := by
  intro x hx y hy hxy
  calc φ y / y ≤ φ x / y :=
        div_le_div_of_nonneg_right (hφ_anti hx hy hxy) (zero_lt_one.trans_le hy).le
    _ ≤ φ x / x := div_le_div_of_nonneg_left (hφ_nn x hx) (zero_lt_one.trans_le hx) hxy

private lemma antitone_div_integrableOn_Icc {φ : ℝ → ℝ} (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x) {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t ↦ φ t / t) (Set.Icc a b) volume := by
  have hsub : Set.Icc a b ⊆ Set.Ici 1 := fun _ ht ↦ ha.trans ht.1
  exact ((antitoneOn_div_id hφ_anti hφ_nn).mono hsub).integrableOn_isCompact isCompact_Icc

private lemma antitone_div_intervalIntegrable {φ : ℝ → ℝ} (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ φ t / t) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((antitone_div_integrableOn_Icc hφ_anti hφ_nn ha).mono_set Ioc_subset_Icc_self)

/-- Equivalence between `IntegrableOn (fun t ↦ φ t / t) (Set.Ioi 1)` and uniform boundedness of
finite interval integrals $\int_1^b \varphi(t) / t\,dt$ for nonnegative antitone $\varphi$. -/
theorem antitone_div_integrableOn_Ioi_iff_bdd {φ : ℝ → ℝ}
    (hφ_anti : AntitoneOn φ (Set.Ici 1)) (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x) :
    IntegrableOn (fun t ↦ φ t / t) (Set.Ioi 1) volume ↔
      ∃ B : ℝ, ∀ b ≥ 1, ∫ t in (1 : ℝ)..b, φ t / t ≤ B := by
  constructor
  · intro hint
    refine ⟨∫ t in Set.Ioi (1 : ℝ), φ t / t, fun b hb ↦ ?_⟩
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        div_nonneg (hφ_nn t ht.le) (zero_le_one.trans ht.le))
      Ioc_subset_Ioi_self.eventuallySubset
  · rintro ⟨B, hB⟩
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B 1 (b := fun n : ℕ ↦ 1 + (n : ℝ))
      (fun n ↦ (antitone_div_integrableOn_Icc hφ_anti hφ_nn le_rfl).mono_set Ioc_subset_Icc_self)
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards with n
    have hn : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : ∫ t in (1 : ℝ)..(1 + (n : ℝ)), ‖φ t / t‖ =
        ∫ t in (1 : ℝ)..(1 + (n : ℝ)), φ t / t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hn] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ_nn t ht.1) (zero_le_one.trans ht.1))]
    rw [hcongr]
    exact hB (1 + (n : ℝ)) hn

private lemma antitone_div_integral_step_bounds {φ : ℝ → ℝ}
    (hφ_anti : AntitoneOn φ (Set.Ici 1)) (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x)
    {x₀ m₀ : ℝ} (hx₀ : 1 ≤ x₀) (hm₀ : 1 < m₀) (j : ℕ) :
    φ (x₀ * m₀ ^ (j + 1)) * Real.log m₀ ≤
      ∫ t in (x₀ * m₀ ^ j)..(x₀ * m₀ ^ (j + 1)), φ t / t ∧
    ∫ t in (x₀ * m₀ ^ j)..(x₀ * m₀ ^ (j + 1)), φ t / t ≤
      φ (x₀ * m₀ ^ j) * Real.log m₀ := by
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  let a : ℝ := x₀ * m₀ ^ j
  let b : ℝ := x₀ * m₀ ^ (j + 1)
  have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le hx₀ (one_le_pow₀ hm₀.le)
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hm₀.le (Nat.le_succ j)) (zero_le_one.trans hx₀)
  have hb1 : 1 ≤ b := ha1.trans hab
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hlog : ∫ t in a..b, t⁻¹ = Real.log m₀ := by
    rw [integral_inv_of_pos ha0 hb0,
      show b / a = m₀ by dsimp [a, b]; rw [pow_succ]; field_simp [ha0.ne', (pow_pos hm₀_pos j).ne']]
  have hinv_ii : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_inv₀.mono fun _ ht ↦ (ha0.trans_le ht.1).ne')
  have hφ_ii : IntervalIntegrable (fun t ↦ φ t / t) volume a b :=
    antitone_div_intervalIntegrable hφ_anti hφ_nn ha1 hab
  constructor
  · rw [← hlog, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hinv_ii.const_mul _) hφ_ii fun t ht ↦ ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hφ_anti (ha1.trans ht.1) hb1 ht.2) (ha0.trans_le ht.1).le
  · rw [← hlog, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hφ_ii (hinv_ii.const_mul _) fun t ht ↦ ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hφ_anti ha1 (ha1.trans ht.1) ht.1) (ha0.trans_le ht.1).le

/-- Integral test comparing $\int_1^\infty \frac{\varphi(t)}{t}\,dt < \infty$ with the geometric
series $\sum_{j=0}^\infty \varphi(x_0 m_0^j)$ for nonnegative antitone $\varphi$, $x_0 \ge 1$,
and $m_0 > 1$. -/
theorem antitone_integrableOn_div_iff_summable {φ : ℝ → ℝ}
    (hφ_anti : AntitoneOn φ (Set.Ici 1)) (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x)
    {x₀ m₀ : ℝ} (hx₀ : 1 ≤ x₀) (hm₀ : 1 < m₀) :
    IntegrableOn (fun t ↦ φ t / t) (Set.Ioi 1) volume ↔
      Summable (fun j : ℕ ↦ φ (x₀ * m₀ ^ j)) := by
  have h_union : IntegrableOn (fun t ↦ φ t / t) (Set.Ioi 1) volume ↔
      IntegrableOn (fun t ↦ φ t / t) (Set.Ioi x₀) volume := by
    have hinit : IntegrableOn (fun t ↦ φ t / t) (Set.Ioc 1 x₀) volume :=
      (antitone_div_integrableOn_Icc hφ_anti hφ_nn le_rfl).mono_set Ioc_subset_Icc_self
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx₀, integrableOn_union]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hinit, h⟩⟩
  have hsum_steps : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, φ (x₀ * m₀ ^ (j + 1))) * Real.log m₀ ≤
        ∫ t in x₀..(x₀ * m₀ ^ n), φ t / t ∧
      ∫ t in x₀..(x₀ * m₀ ^ n), φ t / t ≤
        (∑ j ∈ Finset.range n, φ (x₀ * m₀ ^ j)) * Real.log m₀ := fun n ↦ by
    have h_ii : ∀ j : ℕ, IntervalIntegrable (fun t ↦ φ t / t) volume
        (x₀ * m₀ ^ j) (x₀ * m₀ ^ (j + 1)) := fun j ↦
      antitone_div_intervalIntegrable hφ_anti hφ_nn
        (one_le_mul_of_one_le_of_one_le hx₀ (one_le_pow₀ hm₀.le))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm₀.le (Nat.le_succ j))
          (zero_le_one.trans hx₀))
    have h_adj := intervalIntegral.sum_integral_adjacent_intervals (n := n)
      (a := fun j : ℕ ↦ x₀ * m₀ ^ j) fun j _ ↦ h_ii j
    simp only [pow_zero, mul_one] at h_adj
    rw [← h_adj, Finset.sum_mul, Finset.sum_mul]
    exact ⟨Finset.sum_le_sum fun j _ ↦
        (antitone_div_integral_step_bounds hφ_anti hφ_nn hx₀ hm₀ j).1,
      Finset.sum_le_sum fun j _ ↦
        (antitone_div_integral_step_bounds hφ_anti hφ_nn hx₀ hm₀ j).2⟩
  have hlog_pos : 0 < Real.log m₀ := Real.log_pos hm₀
  rw [h_union]
  constructor
  · intro hint
    have h_bdd : ∀ n : ℕ, ∑ j ∈ Finset.range n, φ (x₀ * m₀ ^ (j + 1)) ≤
        (∫ t in Set.Ioi x₀, φ t / t) / Real.log m₀ := fun n ↦ by
      refine (le_div_iff₀ hlog_pos).mpr ((hsum_steps n).1.trans ?_)
      rw [intervalIntegral.integral_of_le (le_mul_of_one_le_right (zero_le_one.trans hx₀)
        (one_le_pow₀ hm₀.le))]
      exact setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          div_nonneg (hφ_nn t (hx₀.trans ht.le)) (zero_le_one.trans (hx₀.trans ht.le)))
        Ioc_subset_Ioi_self.eventuallySubset
    have hsum1 := summable_of_sum_range_le
      (fun j ↦ hφ_nn _ (one_le_mul_of_one_le_of_one_le hx₀ (one_le_pow₀ hm₀.le))) h_bdd
    exact (summable_nat_add_iff (f := fun j : ℕ ↦ φ (x₀ * m₀ ^ j)) 1).mp hsum1
  · intro hsum
    have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((∑' j : ℕ, φ (x₀ * m₀ ^ j)) * Real.log m₀) x₀ (b := fun n : ℕ ↦ x₀ * m₀ ^ n)
      (fun _ ↦ (antitone_div_integrableOn_Icc hφ_anti hφ_nn hx₀).mono_set Ioc_subset_Icc_self)
      ((tendsto_pow_atTop_atTop_of_one_lt hm₀).const_mul_atTop hx₀_pos) ?_
    filter_upwards with n
    have hn : x₀ ≤ x₀ * m₀ ^ n := le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)
    have hcongr : ∫ t in x₀..(x₀ * m₀ ^ n), ‖φ t / t‖ = ∫ t in x₀..(x₀ * m₀ ^ n), φ t / t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hn] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ_nn t (hx₀.trans ht.1))
        (zero_le_one.trans (hx₀.trans ht.1)))]
    rw [hcongr]
    have hsum_le : ∑ j ∈ Finset.range n, φ (x₀ * m₀ ^ j) ≤ ∑' j : ℕ, φ (x₀ * m₀ ^ j) :=
      hsum.sum_le_tsum (Finset.range n) fun j _ ↦
        hφ_nn _ (one_le_mul_of_one_le_of_one_le hx₀ (one_le_pow₀ hm₀.le))
    exact (hsum_steps n).2.trans (mul_le_mul_of_nonneg_right hsum_le hlog_pos.le)

/-- Every nonnegative antitone function $\varphi$ on $[1, \infty)$ with
$\int_1^\infty \frac{\varphi(t)}{t}\,dt < \infty$ satisfies $\lim_{x \to \infty} \varphi(x) = 0$. -/
theorem tendsto_zero_of_integrableOn_div_antitone {φ : ℝ → ℝ}
    (hφ_anti : AntitoneOn φ (Set.Ici 1)) (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x)
    (hint : IntegrableOn (fun t ↦ φ t / t) (Set.Ioi 1) volume) :
    Tendsto φ atTop (𝓝 0) := by
  have hsum : Summable (fun j : ℕ ↦ φ (1 * (2 : ℝ) ^ j)) :=
    (antitone_integrableOn_div_iff_summable hφ_anti hφ_nn le_rfl one_lt_two).mp hint
  have hlim : Tendsto (fun j : ℕ ↦ φ ((2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa [one_mul] using hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨(2 : ℝ) ^ J, fun x hx ↦ ?_⟩
  have h2J : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nn x (h2J.trans hx))]
  exact (hφ_anti h2J (h2J.trans hx) hx).trans_lt (hJ J le_rfl)

/-- Upper bound $\prod_{k < n} (1 + u_k) \le \exp(\sum_{k < n} u_k)$ for $u_k \ge 0$. -/
theorem prod_one_add_le_exp_sum {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + u k) ≤ Real.exp (∑ k ∈ Finset.range n, u k) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ ↦ by linarith [hu k]) fun k _ ↦ by
    linarith [Real.add_one_le_exp (u k)]

/-- Uniform upper bound $\prod_{k < n} (1 + u_k) \le \exp(\sum_{k=0}^\infty u_k)$ when
$u_k \ge 0$ is summable. -/
theorem prod_one_add_le_exp_tsum {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hsum : Summable u) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + u k) ≤ Real.exp (∑' k, u k) :=
  (prod_one_add_le_exp_sum hu n).trans
    (Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range n) fun k _ ↦ hu k))

/-- Lower bound $1 + \sum_{k < n} u_k \le \prod_{k < n} (1 + u_k)$ for $u_k \ge 0$. -/
theorem one_add_sum_le_prod_one_add {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, u k ≤ ∏ k ∈ Finset.range n, (1 + u k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ Finset.range n, u k := Finset.sum_nonneg fun k _ ↦ hu k
    have hprod_ge : 1 ≤ ∏ k ∈ Finset.range n, (1 + u k) := by linarith
    nlinarith [hu n]

/-- Lower bound $\exp(-(1 - \delta)^{-1} \sum_{k < n} v_k) \le \prod_{k < n} (1 - v_k)$ when
$0 \le v_k \le \delta < 1$. -/
theorem exp_neg_le_prod_one_sub {v : ℕ → ℝ} {δ : ℝ} (hδ : δ < 1)
    (hv : ∀ k, 0 ≤ v k ∧ v k ≤ δ) (n : ℕ) :
    Real.exp (-(1 - δ)⁻¹ * ∑ k ∈ Finset.range n, v k) ≤
      ∏ k ∈ Finset.range n, (1 - v k) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦ ?_
  have hk := hv k
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1v : 0 < 1 - v k := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1v)
  have hfrac : (1 - v k)⁻¹ - 1 = v k / (1 - v k) := by field_simp [h1v.ne']; ring
  have hmono : v k / (1 - v k) ≤ (1 - δ)⁻¹ * v k := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hk.1 h1δ (by linarith)
  rw [Real.log_inv] at hlog
  have hexp := Real.exp_le_exp.mpr (by linarith : -(1 - δ)⁻¹ * v k ≤ Real.log (1 - v k))
  rwa [Real.exp_log h1v] at hexp

/-- Uniform positive lower bound $\exp(-(1 - \delta)^{-1} \sum_{k=0}^\infty v_k) \le
\prod_{k < n} (1 - v_k)$ when $0 \le v_k \le \delta < 1$ is summable. -/
theorem exp_neg_tsum_le_prod_one_sub {v : ℕ → ℝ} {δ : ℝ} (hδ : δ < 1)
    (hv : ∀ k, 0 ≤ v k ∧ v k ≤ δ) (hsum : Summable v) (n : ℕ) :
    Real.exp (-(1 - δ)⁻¹ * ∑' k, v k) ≤ ∏ k ∈ Finset.range n, (1 - v k) := by
  have h1δ : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hδ).le
  have hle : ∑ k ∈ Finset.range n, v k ≤ ∑' k, v k :=
    hsum.sum_le_tsum (Finset.range n) fun k _ ↦ (hv k).1
  refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_le_prod_one_sub hδ hv n)
  nlinarith

/-- Upper bound $\prod_{k < n} (1 - v_k) \le \exp(-\sum_{k < n} v_k)$ for
$0 \le v_k \le 1$. -/
theorem prod_one_sub_le_exp_neg_sum {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 - v k) ≤ Real.exp (-∑ k ∈ Finset.range n, v k) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ ↦ by linarith [(hv k).2]) fun k _ ↦
    Real.one_sub_le_exp_neg (v k)

/-- Divergence of partial sums of a nonnegative non-summable sequence. -/
theorem tendsto_sum_range_atTop_of_nonneg_of_not_summable {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hns : ¬ Summable u) : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  by_contra hno
  push Not at hno
  exact hns (summable_of_sum_range_le hu fun n ↦ by
    obtain ⟨m, hm, hlt⟩ := hno n
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      fun k _ _ ↦ hu k).trans hlt.le)

/-- For $p > 0$ and $u_k \ge 0$ non-summable, $\prod_{k < n} (1 + u_k)^p \to +\infty$. -/
theorem tendsto_prod_one_add_rpow_atTop {u : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hu : ∀ k, 0 ≤ u k)
    (hns : ¬ Summable u) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + u k) ^ p) atTop atTop := by
  have hprod_eq : ∀ n : ℕ,
      ∏ k ∈ Finset.range n, (1 + u k) ^ p = (∏ k ∈ Finset.range n, (1 + u k)) ^ p := fun n ↦
    Real.finsetProd_rpow (Finset.range n) (fun k ↦ 1 + u k) (fun k _ ↦ by linarith [hu k]) p
  simp_rw [hprod_eq]
  refine (tendsto_rpow_atTop hp).comp ?_
  have hsum_lim := tendsto_sum_range_atTop_of_nonneg_of_not_summable hu hns
  exact tendsto_atTop_mono (fun n ↦ one_add_sum_le_prod_one_add hu n)
    (tendsto_const_nhds.add_atTop hsum_lim)

/-- For $p > 0$ and $0 \le v_k \le 1$ non-summable, $\prod_{k < n} (1 - v_k)^p \to 0$. -/
theorem tendsto_prod_one_sub_rpow_zero {v : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1) (hns : ¬ Summable v) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - v k) ^ p) atTop (𝓝 0) := by
  have hprod_eq : ∀ n : ℕ,
      ∏ k ∈ Finset.range n, (1 - v k) ^ p = (∏ k ∈ Finset.range n, (1 - v k)) ^ p := fun n ↦
    Real.finsetProd_rpow (Finset.range n) (fun k ↦ 1 - v k)
      (fun k _ ↦ by linarith [(hv k).2]) p
  simp_rw [hprod_eq]
  have h_upper : Tendsto (fun n : ℕ ↦ Real.exp (-p * ∑ k ∈ Finset.range n, v k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)
      (tendsto_sum_range_atTop_of_nonneg_of_not_summable (fun k ↦ (hv k).1) hns))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun n ↦ Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ by linarith [(hv k).2]) p)
    fun n ↦ ?_
  calc (∏ k ∈ Finset.range n, (1 - v k)) ^ p
      ≤ (Real.exp (-∑ k ∈ Finset.range n, v k)) ^ p :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ by linarith [(hv k).2])
          (prod_one_sub_le_exp_neg_sum hv n) hp.le
    _ = Real.exp (-p * ∑ k ∈ Finset.range n, v k) := by rw [← Real.exp_mul]; ring_nf

/-! ### 5. Perturbation Sufficiency (Section 7, Part 1) -/

/-- Bochner integrability guard for $t \mapsto T(x / t + h(x, t))$ on $[m, M]$ when $T$ and
$h(x, \cdot)$ are measurable and $T$ is bounded on $[1, x]$ (with $x / t + h(x, t) \in [1, x]$). -/
theorem integrableOn_T_perturbed_of_measurable {μ : Measure ℝ} {m M x : ℝ}
    {T : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hT_meas : Measurable T) (hh_meas : Measurable (h x))
    (hT_bd : ∃ B : ℝ, ∀ y ∈ Set.Icc 1 x, |T y| ≤ B)
    (h_mem : ∀ t ∈ Set.Icc m M, x / t + h x t ∈ Set.Icc 1 x) :
    IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ := by
  obtain ⟨B, hB⟩ := hT_bd
  refine Integrable.of_bound
    (hT_meas.comp ((measurable_const.div measurable_id).add hh_meas)).aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hB (x / t + h x t) (h_mem t ht)

/-- Automatic local boundedness and Bochner integrability of $t \mapsto T(x / t + h(x, t))$ from
measurability of $T$, measurability of $h(x, \cdot)$, initial boundedness on $[1, m_0 x_0]$, and
the perturbed recurrence. -/
theorem integrableOn_T_perturbed_of_recurrence {μ : Measure ℝ} {m M m₀ M₀ x_g x₀ : ℝ}
    {T g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hx₀ : max M₀ (M₀ * x_g) < x₀) (hg_or : Asymptotics.IsORegularOn g x_g)
    (hT_meas : Measurable T) (hh_meas : ∀ x ≥ x₀, Measurable (h x))
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 ≤ γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hh_eq1 : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) :
    (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc 1 (x₀ * m₀ ^ (k + 1)), 0 ≤ T x ∧ T x ≤ B) ∧
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) := by
  obtain ⟨γ₀, γ₁, hγ₀, hγ₀₁, hγ_bd⟩ := hT_bd
  have hM₀ : 1 < M₀ := hm₀.trans_le (hm₀m.trans (hmM.trans hMM₀))
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hx₀_M₀ : M₀ < x₀ := (le_max_left M₀ (M₀ * x_g)).trans_lt hx₀
  have hx₀_pos : 0 < x₀ := hM₀_pos.trans hx₀_M₀
  have hx_g_x₀ : x_g ≤ x₀ :=
    (le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans
      ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀).le
  have h_dyadic : ∀ k : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc 1 (x₀ * m₀ ^ (k + 1)), 0 ≤ T x ∧ T x ≤ B := by
    intro k; induction k with
    | zero =>
      refine ⟨γ₁, hγ₀.trans hγ₀₁, fun x hx ↦ ?_⟩
      have h1 := hγ_bd x (by simpa [pow_one, mul_comm] using hx)
      exact ⟨hγ₀.trans h1.1, h1.2⟩
    | succ k ih =>
      obtain ⟨B_k, hB_k_nn, hIH⟩ := ih
      obtain ⟨G_k, hG_k⟩ := hg_or.bddAbove_Icc hx_g_x₀ (hg_or.x₀_nonneg.trans_lt
        ((le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans_lt
          ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀))) (b := x₀ * m₀ ^ (k + 2))
      refine ⟨max B_k (B_k * (μ (Set.Icc m M)).toReal + max 0 G_k),
        hB_k_nn.trans (le_max_left _ _), fun x hx ↦ ?_⟩
      by_cases hle : x ≤ x₀ * m₀ ^ (k + 1)
      · exact ⟨(hIH x ⟨hx.1, hle⟩).1, (hIH x ⟨hx.1, hle⟩).2.trans (le_max_left _ _)⟩
      · have hx_x₀ : x₀ ≤ x :=
          (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)).trans (lt_of_not_ge hle).le
        have hx_div_low : 1 ≤ x / M₀ := (le_div_iff₀ hM₀_pos).mpr (by linarith)
        have hx_div_up : x / m₀ ≤ x₀ * m₀ ^ (k + 1) :=
          (div_le_iff₀ hm₀_pos).mpr (hx.2.trans_eq (by rw [pow_succ, mul_assoc]))
        have h_mem : ∀ t ∈ Set.Icc m M, x / t + h x t ∈ Set.Icc 1 (x₀ * m₀ ^ (k + 1)) :=
          fun t ht ↦
          ⟨hx_div_low.trans (hh_eq1 x hx_x₀ t ht).1, (hh_eq1 x hx_x₀ t ht).2.trans hx_div_up⟩
        have hint : IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ := by
          refine Integrable.of_bound
            (hT_meas.comp ((measurable_const.div measurable_id).add
              (hh_meas x hx_x₀))).aestronglyMeasurable B_k ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have hmt := hIH (x / t + h x t) (h_mem t ht)
          rw [Real.norm_eq_abs, abs_of_nonneg hmt.1]; exact hmt.2
        have h_int_nn : 0 ≤ ∫ t in Set.Icc m M, T (x / t + h x t) ∂μ :=
          setIntegral_nonneg measurableSet_Icc fun t ht ↦ (hIH _ (h_mem t ht)).1
        have h_int_up := setIntegral_mono_on hint integrableOn_const measurableSet_Icc
          fun t ht ↦ (hIH _ (h_mem t ht)).2
        simp only [setIntegral_const, smul_eq_mul, Measure.real_def] at h_int_up
        have hgx_up : g x ≤ max 0 G_k :=
          (hG_k (mem_image_of_mem g ⟨hx_x₀, hx.2⟩)).trans (le_max_right 0 G_k)
        rw [hrec x hx_x₀]
        exact ⟨add_nonneg h_int_nn (hg_or.nonneg (hx_g_x₀.trans hx_x₀)),
          (add_le_add h_int_up hgx_up).trans (by rw [mul_comm B_k]; exact le_max_right _ _)⟩
  refine ⟨h_dyadic, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x / x₀) hm₀
  have hx_le : x ≤ x₀ * m₀ ^ (k + 1) := by
    have hk1 := hk.trans_le (pow_le_pow_right₀ hm₀.le (Nat.le_succ k))
    rw [div_lt_iff₀ hx₀_pos, mul_comm] at hk1; exact hk1.le
  obtain ⟨B, _, hbd⟩ := h_dyadic k
  refine integrableOn_T_perturbed_of_measurable hT_meas (hh_meas x hx)
    ⟨B, fun y hy ↦ (abs_of_nonneg (hbd y ⟨hy.1, hy.2.trans hx_le⟩).1).symm ▸
      (hbd y ⟨hy.1, hy.2.trans hx_le⟩).2⟩
    fun t ht ↦ ⟨((le_div_iff₀ hM₀_pos).mpr (by linarith)).trans (hh_eq1 x hx t ht).1,
      (hh_eq1 x hx t ht).2.trans (div_le_self (hx₀_pos.trans_le hx).le hm₀.le)⟩

/-- For any finite-sum Dirac branch measure, `IntegrableOn` holds automatically without
measurability or local boundedness hypotheses. -/
theorem integrableOn_T_perturbed_dirac {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (m M x : ℝ) (T : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) (diracBranchMeasure a b) :=
  (integrable_diracBranchMeasure a b _).integrableOn

/-- Changing the lower integration endpoint from `x₁` to `x₀` preserves the asymptotic $\Theta$
class of $x^p \bigl(1 + \int_{x_1}^x t^{-p-1} g(t)\,dt\bigr)$ whenever $x_g < x_1 \le x_0$. -/
theorem theta_integral_basepoint_change {g : ℝ → ℝ} {x_g x₁ x₀ p : ℝ}
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hx₁ : x_g < x₁) (hx₁_pos : 0 < x₁) (hx₁₀ : x₁ ≤ x₀) :
    (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₁..x, t ^ (-p - 1) * g t)) =Θ[atTop]
      (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  let φg : ℝ → ℝ := fun t ↦ t ^ (-p - 1) * g t
  have hφg_init := hg_or.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable hx₁.le hx₁_pos
    hx₁₀ (-p - 1)
  have hinit_nn : 0 ≤ ∫ t in x₁..x₀, φg t :=
    intervalIntegral.integral_nonneg hx₁₀ fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (hx₁_pos.trans_le ht.1).le _) (hg_or.nonneg (hx₁.le.trans ht.1))
  let A₀ : ℝ := 1 + ∫ t in x₁..x₀, φg t
  have hA₀_ge1 : 1 ≤ A₀ := by linarith
  have hx₀_pos : 0 < x₀ := hx₁_pos.trans_le hx₁₀
  have h_est : ∀ x ≥ x₀, 0 < x ^ p ∧ 0 < 1 + ∫ t in x₀..x, φg t ∧
      0 < 1 + ∫ t in x₁..x, φg t ∧
      x ^ p * (1 + ∫ t in x₀..x, φg t) ≤ x ^ p * (1 + ∫ t in x₁..x, φg t) ∧
      x ^ p * (1 + ∫ t in x₁..x, φg t) ≤ A₀ * (x ^ p * (1 + ∫ t in x₀..x, φg t)) := by
    intro x hx
    have htail := hg_or.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable
      (hx₁.le.trans hx₁₀) hx₀_pos hx (-p - 1)
    have hsplit : 1 + ∫ t in x₁..x, φg t = A₀ + ∫ t in x₀..x, φg t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hφg_init htail]; ring
    have htail_nn : 0 ≤ ∫ t in x₀..x, φg t :=
      intervalIntegral.integral_nonneg hx fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans_le ht.1).le _)
          (hg_or.nonneg (hx₁.le.trans (hx₁₀.trans ht.1)))
    have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos (hx₀_pos.trans_le hx) p
    refine ⟨hxp_pos, by linarith, by linarith,
      mul_le_mul_of_nonneg_left (by linarith) hxp_pos.le,
      (mul_le_mul_of_nonneg_left (by nlinarith [hA₀_ge1, htail_nn] :
        1 + ∫ t in x₁..x, φg t ≤ A₀ * (1 + ∫ t in x₀..x, φg t)) hxp_pos.le).trans_eq (by ring)⟩
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨A₀, eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩⟩
  · obtain ⟨hxp, h0, h1, _, hle⟩ := h_est x hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hxp h1), Real.norm_eq_abs,
      abs_of_pos (mul_pos hxp h0)]; exact hle
  · obtain ⟨hxp, h0, h1, hle, _⟩ := h_est x hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hxp h0), Real.norm_eq_abs,
      abs_of_pos (mul_pos hxp h1), one_mul]; exact hle

private lemma abPhi_integrableOn_of_pos {μ : Measure ℝ} {m M : ℝ} (p : ℝ) [IsFiniteMeasure μ]
    (hm : 0 < m) : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Icc m M) μ :=
  (ContinuousOn.rpow_const (s := Set.Icc m M) continuousOn_id fun _ ht ↦
    Or.inl (hm.trans_le ht.1).ne').integrableOn_compact isCompact_Icc

private lemma measure_Icc_toReal_eq_univ' {μ : Measure ℝ} {m M : ℝ}
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) :
    (μ (Set.Icc m M)).toReal = (μ Set.univ).toReal := by
  have h := measure_add_measure_compl (s := Set.Icc m M) measurableSet_Icc (μ := μ)
  rw [hμ_supp, add_zero] at h; rw [h]

private lemma g_rpow_intervalIntegrable_of_le {g : ℝ → ℝ} {x_g x₀ M₀ x : ℝ} (p a b : ℝ)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hM₀ : 1 < M₀) (hx₀ : max M₀ (M₀ * x_g) < x₀) (hx : x₀ ≤ x)
    (ha₀ : min x₀ (x / M₀) ≤ a) (ha₁ : a ≤ x)
    (hb₀ : min x₀ (x / M₀) ≤ b) (hb₁ : b ≤ x) :
    IntervalIntegrable (fun s ↦ s ^ (-p - 1) * g s) volume a b := by
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hx₀_pos : 0 < x₀ := hM₀_pos.trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx₀)
  have hxg_M₀ : x_g < x₀ / M₀ := (lt_div_iff₀ hM₀_pos).mpr
    (by linarith [le_max_right M₀ (M₀ * x_g)])
  have hxg_min : x_g < min x₀ (x / M₀) := lt_min
    ((le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans_lt
      ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀))
    (hxg_M₀.trans_le (div_le_div_of_nonneg_right hx hM₀_pos.le))
  have hmin_x : min x₀ (x / M₀) ≤ x := (min_le_left _ _).trans hx
  have hint := hg_or.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable hxg_min.le
    (lt_min hx₀_pos (div_pos (hx₀_pos.trans_le hx) hM₀_pos)) hmin_x (-p - 1)
  have hsub : Set.uIcc a b ⊆ Set.uIcc (min x₀ (x / M₀)) x := by
    rw [Set.uIcc_of_le hmin_x]
    exact Set.Icc_subset_Icc (le_min ha₀ hb₀) (max_le ha₁ hb₁)
  exact hint.mono_set hsub

private lemma perturbation_F_init_bounds {g : ℝ → ℝ} {x_g m₀ M₀ x₀ p : ℝ}
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hm₀ : 1 < m₀) (hmM₀ : m₀ ≤ M₀) (hx₀ : max M₀ (M₀ * x_g) < x₀) (hp : 0 ≤ p) :
    let F : ℝ → ℝ := fun x ↦ x ^ p * (1 + ∫ s in x₀..(max x₀ x), s ^ (-p - 1) * g s)
    let K_init : ℝ := 1 + ∫ s in x₀..(x₀ * m₀), s ^ (-p - 1) * g s
    1 ≤ K_init ∧
      (∀ x ≥ 1, 1 ≤ 1 + ∫ s in x₀..(max x₀ x), s ^ (-p - 1) * g s ∧ 1 ≤ F x) ∧
      (∀ x ∈ Set.Ico 1 (x₀ * m₀), F x ≤ (x₀ * m₀) ^ p * K_init) := by
  have hM₀ : 1 < M₀ := hm₀.trans_le hmM₀
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hx₀_pos : 0 < x₀ := hM₀_pos.trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx₀)
  have hx_g_x₀ : x_g ≤ x₀ :=
    (le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans
      ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀).le
  have hx₀_m₀ : x₀ ≤ x₀ * m₀ := le_mul_of_one_le_right hx₀_pos.le hm₀.le
  have hinit_nn : 0 ≤ ∫ s in x₀..(x₀ * m₀), s ^ (-p - 1) * g s :=
    intervalIntegral.integral_nonneg hx₀_m₀ fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans_le hs.1).le _) (hg_or.nonneg (hx_g_x₀.trans hs.1))
  refine ⟨by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h_nn : 0 ≤ ∫ s in x₀..(max x₀ x), s ^ (-p - 1) * g s :=
      intervalIntegral.integral_nonneg (le_max_left x₀ x) fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans_le hs.1).le _)
          (hg_or.nonneg (hx_g_x₀.trans hs.1))
    exact ⟨by linarith, one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx hp) (by linarith)⟩
  · have hmax_le : max x₀ x ≤ x₀ * m₀ := max_le hx₀_m₀ hx.2.le
    have h_ii1 := hg_or.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable hx_g_x₀ hx₀_pos
      (le_max_left x₀ x) (-p - 1)
    have h_ii2 := hg_or.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable
      (hx_g_x₀.trans (le_max_left x₀ x)) (hx₀_pos.trans_le (le_max_left x₀ x)) hmax_le (-p - 1)
    have h_split := intervalIntegral.integral_add_adjacent_intervals h_ii1 h_ii2
    have htail_nn : 0 ≤ ∫ s in (max x₀ x)..(x₀ * m₀), s ^ (-p - 1) * g s :=
      intervalIntegral.integral_nonneg hmax_le fun s hs ↦
        mul_nonneg (Real.rpow_nonneg ((hx₀_pos.trans_le (le_max_left _ _)).trans_le hs.1).le _)
          (hg_or.nonneg (hx_g_x₀.trans ((le_max_left _ _).trans hs.1)))
    have h_max_nn : 0 ≤ ∫ s in x₀..(max x₀ x), s ^ (-p - 1) * g s :=
      intervalIntegral.integral_nonneg (le_max_left x₀ x) fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans_le hs.1).le _)
          (hg_or.nonneg (hx_g_x₀.trans hs.1))
    exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hx.1) hx.2.le hp)
      (by linarith) (by linarith) (Real.rpow_nonneg (hx₀_pos.le.trans hx₀_m₀) p)

private lemma perturbation_g_integral_lower {g : ℝ → ℝ} {x_g M₀ x₀ p x y : ℝ}
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hM₀ : 1 < M₀) (hx₀ : max M₀ (M₀ * x_g) < x₀) (hx : x₀ ≤ x)
    (hy_low : x / M₀ ≤ y) (hy_up : y ≤ x) :
    1 + (∫ s in x₀..x, s ^ (-p - 1) * g s) - (∫ s in (x / M₀)..x, s ^ (-p - 1) * g s) ≤
      1 + ∫ s in x₀..(max x₀ y), s ^ (-p - 1) * g s := by
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hx₀_pos : 0 < x₀ := hM₀_pos.trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx₀)
  have hxg_xM₀ : x_g < x / M₀ := ((lt_div_iff₀ hM₀_pos).mpr
    (by linarith [le_max_right M₀ (M₀ * x_g)])).trans_le (div_le_div_of_nonneg_right hx hM₀_pos.le)
  have hmax_le : max x₀ y ≤ x := max_le hx hy_up
  have h_min_max : min x₀ (x / M₀) ≤ max x₀ y := (min_le_left _ _).trans (le_max_left _ _)
  have h_ii1 := g_rpow_intervalIntegrable_of_le p x₀ (max x₀ y) hg_or hg_meas hM₀ hx₀ hx
    (min_le_left _ _) hx h_min_max hmax_le
  have h_ii2 := g_rpow_intervalIntegrable_of_le p (max x₀ y) x hg_or hg_meas hM₀ hx₀ hx
    h_min_max hmax_le ((min_le_left _ _).trans hx) le_rfl
  have h_ii3 := g_rpow_intervalIntegrable_of_le p (x / M₀) (max x₀ y) hg_or hg_meas hM₀ hx₀ hx
    (min_le_right _ _) (div_le_self (hx₀_pos.trans_le hx).le hM₀.le) h_min_max hmax_le
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h_ii1 h_ii2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h_ii3 h_ii2
  have hnonneg : 0 ≤ ∫ s in (x / M₀)..(max x₀ y), s ^ (-p - 1) * g s :=
    intervalIntegral.integral_nonneg (hy_low.trans (le_max_right _ _)) fun s hs ↦
      mul_nonneg (Real.rpow_nonneg ((div_pos (hx₀_pos.trans_le hx) hM₀_pos).trans_le hs.1).le _)
        (hg_or.nonneg (hxg_xM₀.le.trans hs.1))
  have h_eq : (∫ s in x₀..x, s ^ (-p - 1) * g s) - (∫ s in (x / M₀)..x, s ^ (-p - 1) * g s) =
      (∫ s in x₀..(max x₀ y), s ^ (-p - 1) * g s) -
        (∫ s in (x / M₀)..(max x₀ y), s ^ (-p - 1) * g s) := by
    rw [← hs1, ← hs2]; ring
  linarith

private lemma perturbation_g_integral_upper {g : ℝ → ℝ} {x_g m₀ M₀ x₀ p x y : ℝ}
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hm₀ : 1 < m₀) (hmM₀ : m₀ ≤ M₀) (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hx_step : x₀ * m₀ ≤ x) (hy_low : x / M₀ ≤ y) (hy_up : y ≤ x / m₀) :
    1 + ∫ s in x₀..(max x₀ y), s ^ (-p - 1) * g s ≤
      1 + (∫ s in x₀..x, s ^ (-p - 1) * g s) - (∫ s in (x / m₀)..x, s ^ (-p - 1) * g s) := by
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  have hM₀ : 1 < M₀ := hm₀.trans_le hmM₀
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hx₀_pos : 0 < x₀ := hM₀_pos.trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx₀)
  have hx : x₀ ≤ x := (le_mul_of_one_le_right hx₀_pos.le hm₀.le).trans hx_step
  have hxg_xM₀ : x_g < x / M₀ := ((lt_div_iff₀ hM₀_pos).mpr
    (by linarith [le_max_right M₀ (M₀ * x_g)])).trans_le (div_le_div_of_nonneg_right hx hM₀_pos.le)
  have hx₀_xm₀ : x₀ ≤ x / m₀ := (le_div_iff₀ hm₀_pos).mpr hx_step
  have hmax_xm₀ : max x₀ y ≤ x / m₀ := max_le hx₀_xm₀ hy_up
  have hxm₀_x : x / m₀ ≤ x := div_le_self (hx₀_pos.le.trans hx) hm₀.le
  have h_min_max : min x₀ (x / M₀) ≤ max x₀ y := (min_le_left _ _).trans (le_max_left _ _)
  have h_min_xm₀ : min x₀ (x / M₀) ≤ x / m₀ := (min_le_left _ _).trans hx₀_xm₀
  have h_ii1 := g_rpow_intervalIntegrable_of_le p x₀ (max x₀ y) hg_or hg_meas hM₀ hx₀ hx
    (min_le_left _ _) hx h_min_max (hmax_xm₀.trans hxm₀_x)
  have h_ii2 := g_rpow_intervalIntegrable_of_le p (max x₀ y) x hg_or hg_meas hM₀ hx₀ hx
    h_min_max (hmax_xm₀.trans hxm₀_x) ((min_le_left _ _).trans hx) le_rfl
  have h_ii3 := g_rpow_intervalIntegrable_of_le p (max x₀ y) (x / m₀) hg_or hg_meas hM₀ hx₀ hx
    h_min_max (hmax_xm₀.trans hxm₀_x) h_min_xm₀ hxm₀_x
  have h_ii4 := g_rpow_intervalIntegrable_of_le p (x / m₀) x hg_or hg_meas hM₀ hx₀ hx
    h_min_xm₀ hxm₀_x ((min_le_left _ _).trans hx) le_rfl
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h_ii1 h_ii2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h_ii3 h_ii4
  have hnonneg : 0 ≤ ∫ s in (max x₀ y)..(x / m₀), s ^ (-p - 1) * g s :=
    intervalIntegral.integral_nonneg hmax_xm₀ fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans_le ((le_max_left _ _).trans hs.1)).le _)
        (hg_or.nonneg (hxg_xM₀.le.trans ((hy_low.trans (le_max_right _ _)).trans hs.1)))
  have h_eq : (∫ s in x₀..x, s ^ (-p - 1) * g s) - (∫ s in (x / m₀)..x, s ^ (-p - 1) * g s) =
      (∫ s in x₀..(max x₀ y), s ^ (-p - 1) * g s) +
        (∫ s in (max x₀ y)..(x / m₀), s ^ (-p - 1) * g s) := by
    rw [← hs1, ← hs2]; ring
  linarith

private lemma perturbation_prod_bounds {m₀ M M₀ x₀ p γ₀ Γ₀ : ℝ} {lam mu : ℝ → ℝ}
    (hm₀ : 1 < m₀) (hM_pos : 0 < M) (hM₀_pos : 0 < M₀)
    (hx₀_pos : 0 < x₀) (hx₀_ge1 : 1 ≤ x₀) (hp_nn : 0 ≤ p) (hγ₀_pos : 0 < γ₀) (hΓ₀_pos : 0 < Γ₀)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x)
    (hlam_case : p = 0 ∨
      (AntitoneOn lam (Set.Ici 1) ∧ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume))
    (hmu_case : p = 0 ∨
      (AntitoneOn mu (Set.Ici 1) ∧ IntegrableOn (fun t ↦ mu t / t) (Set.Ioi 1) volume)) :
    let α : ℕ → ℝ := fun k ↦ if p = 0 then 1 else (1 - M * lam (x₀ * m₀ ^ (k + 1))) ^ p
    let β : ℕ → ℝ := fun k ↦ if p = 0 then 1 else (1 + M * mu (x₀ * m₀ ^ (k + 1))) ^ p
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ γ₀ ∧ Γ₀ ≤ c₂ ∧
      ∀ j : ℕ, c₁ ≤ γ₀ * ∏ k ∈ Finset.range j, α k ∧
        Γ₀ * ∏ k ∈ Finset.range j, β k ≤ c₂ := by
  intro α β
  rcases eq_or_lt_of_le hp_nn with rfl | hp_pos
  · refine ⟨γ₀, Γ₀, hγ₀_pos, le_rfl, le_rfl, fun j ↦ ?_⟩
    simp [α, β]
  · have hp_ne : p ≠ 0 := hp_pos.ne'
    have hk_ge : ∀ k : ℕ, x₀ ≤ x₀ * m₀ ^ (k + 1) := fun k ↦
      le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)
    have hlam_sum : Summable (fun k : ℕ ↦ M * lam (x₀ * m₀ ^ (k + 1))) :=
      ((summable_nat_add_iff (f := fun k ↦ lam (x₀ * m₀ ^ k)) 1).mpr
        ((antitone_integrableOn_div_iff_summable (hlam_case.resolve_left hp_ne).1
          hlam_nn hx₀_ge1 hm₀).mp (hlam_case.resolve_left hp_ne).2)).const_smul M
    have hmu_sum : Summable (fun k : ℕ ↦ M * mu (x₀ * m₀ ^ (k + 1))) :=
      ((summable_nat_add_iff (f := fun k ↦ mu (x₀ * m₀ ^ k)) 1).mpr
        ((antitone_integrableOn_div_iff_summable (hmu_case.resolve_left hp_ne).1
          hmu_nn hx₀_ge1 hm₀).mp (hmu_case.resolve_left hp_ne).2)).const_smul M
    let δ : ℝ := 1 - M / M₀
    have hδ_lt : δ < 1 := by linarith [div_pos hM_pos hM₀_pos]
    have hv_bd : ∀ k : ℕ, 0 ≤ M * lam (x₀ * m₀ ^ (k + 1)) ∧ M * lam (x₀ * m₀ ^ (k + 1)) ≤ δ :=
      fun k ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hlam_bd _ (hk_ge k)) hM_pos.le
      rw [mul_one_div, mul_sub, mul_one_div_cancel hM_pos.ne'] at h1
      exact ⟨mul_nonneg hM_pos.le (hlam_nn _ (hx₀_ge1.trans (hk_ge k))), by dsimp [δ]; linarith⟩
    have hu_nn : ∀ k : ℕ, 0 ≤ M * mu (x₀ * m₀ ^ (k + 1)) := fun k ↦
      mul_nonneg hM_pos.le (hmu_nn _ (hx₀_ge1.trans (hk_ge k)))
    let S₁ : ℝ := ∑' k : ℕ, M * lam (x₀ * m₀ ^ (k + 1))
    let S₂ : ℝ := ∑' k : ℕ, M * mu (x₀ * m₀ ^ (k + 1))
    let c₁ : ℝ := γ₀ * Real.exp (-p * (1 - δ)⁻¹ * S₁)
    let c₂ : ℝ := Γ₀ * Real.exp (p * S₂)
    have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun k ↦ (hv_bd k).1
    have hS₂_nn : 0 ≤ S₂ := tsum_nonneg hu_nn
    have hc₁_le : c₁ ≤ γ₀ := mul_le_of_le_one_right hγ₀_pos.le (Real.exp_le_one_iff.mpr (by
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp_nn)
        (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hδ_lt).le) hS₁_nn)))
    have hc₂_ge : Γ₀ ≤ c₂ := le_mul_of_one_le_right hΓ₀_pos.le
      (Real.one_le_exp (mul_nonneg hp_nn hS₂_nn))
    refine ⟨c₁, c₂, mul_pos hγ₀_pos (Real.exp_pos _), hc₁_le, hc₂_ge, fun j ↦ ?_⟩
    have hα_eq : ∏ k ∈ Finset.range j, α k =
        (∏ k ∈ Finset.range j, (1 - M * lam (x₀ * m₀ ^ (k + 1)))) ^ p := by
      have h_rw : ∀ k ∈ Finset.range j, α k = (1 - M * lam (x₀ * m₀ ^ (k + 1))) ^ p :=
        fun k _ ↦ by simp [α, hp_ne]
      rw [Finset.prod_congr rfl h_rw, Real.finsetProd_rpow (Finset.range j)
        (fun k ↦ 1 - M * lam (x₀ * m₀ ^ (k + 1)))
        (fun k _ ↦ by linarith [(hv_bd k).2, hδ_lt]) p]
    have hβ_eq : ∏ k ∈ Finset.range j, β k =
        (∏ k ∈ Finset.range j, (1 + M * mu (x₀ * m₀ ^ (k + 1)))) ^ p := by
      have h_rw : ∀ k ∈ Finset.range j, β k = (1 + M * mu (x₀ * m₀ ^ (k + 1))) ^ p :=
        fun k _ ↦ by simp [β, hp_ne]
      rw [Finset.prod_congr rfl h_rw, Real.finsetProd_rpow (Finset.range j)
        (fun k ↦ 1 + M * mu (x₀ * m₀ ^ (k + 1)))
        (fun k _ ↦ by linarith [hu_nn k]) p]
    have h_low_p : Real.exp (-p * (1 - δ)⁻¹ * S₁) ≤ ∏ k ∈ Finset.range j, α k := by
      rw [hα_eq, show -p * (1 - δ)⁻¹ * S₁ = (-(1 - δ)⁻¹ * S₁) * p by ring, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le
        (exp_neg_tsum_le_prod_one_sub hδ_lt hv_bd hlam_sum j) hp_nn
    have h_up_p : ∏ k ∈ Finset.range j, β k ≤ Real.exp (p * S₂) := by
      rw [hβ_eq, show p * S₂ = S₂ * p by ring, Real.exp_mul]
      exact Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ by linarith [hu_nn k])
        (prod_one_add_le_exp_tsum hu_nn hmu_sum j) hp_nn
    exact ⟨mul_le_mul_of_nonneg_left h_low_p hγ₀_pos.le,
      mul_le_mul_of_nonneg_left h_up_p hΓ₀_pos.le⟩

private lemma perturbation_core_bounds {μ : Measure ℝ} {m M m₀ M₀ x_g x₀ : ℝ}
    {T g lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x)
    (hmu_bd : ∀ x ≥ x₀, 1 / m + mu x ≤ 1 / m₀)
    (hh : h ∈ PerturbationClass m M x₀ lam mu)
    (hT_bd : ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x)
    (hlam_case : abExponent μ m M = 0 ∨
      (AntitoneOn lam (Set.Ici 1) ∧ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume))
    (hmu_case : abExponent μ m M = 0 ∨
      (AntitoneOn mu (Set.Ici 1) ∧ IntegrableOn (fun t ↦ mu t / t) (Set.Ioi 1) volume)) :
    let p := abExponent μ m M
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x ≥ x₀,
      c₁ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) ≤ T x ∧
      T x ≤ c₂ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  intro p
  have hm_one : 1 < m := hm₀.trans_le hm₀m
  have hm₀_pos : 0 < m₀ := zero_lt_one.trans hm₀
  have hm_pos : 0 < m := hm₀_pos.trans_le hm₀m
  have hM_pos : 0 < M := hm_pos.trans_le hmM
  have hM₀ : 1 < M₀ := hm_one.trans_le (hmM.trans hMM₀)
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans hM₀
  have hx₀_M₀ : M₀ < x₀ := (le_max_left M₀ (M₀ * x_g)).trans_lt hx₀
  have hx₀_pos : 0 < x₀ := hM₀_pos.trans hx₀_M₀
  have hx₀_ge1 : 1 ≤ x₀ := hM₀.le.trans hx₀_M₀.le
  have hxg_x₀ : x_g ≤ x₀ :=
    (le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans
      ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀).le
  obtain ⟨hp_nn, hp_eq⟩ := abExponent_spec hm_one (by rwa [measure_Icc_toReal_eq_univ' hμ_supp])
  obtain ⟨C, D, hC, hCD, hg_int_bd⟩ :=
    bounds_on_g_integral hg_or hg_meas hm₀ (hm₀m.trans (hmM.trans hMM₀)) hx₀ hp_nn
  obtain ⟨a₀, a₁, ha₀, ha₀₁, ha_bd⟩ := hT_bd
  let F : ℝ → ℝ := fun x ↦ x ^ p * (1 + ∫ s in x₀..(max x₀ x), s ^ (-p - 1) * g s)
  let K_init : ℝ := 1 + ∫ s in x₀..(x₀ * m₀), s ^ (-p - 1) * g s
  obtain ⟨hK_ge1, hF_ge1, hF_init_le⟩ :=
    perturbation_F_init_bounds hg_or hg_meas hm₀ (hm₀m.trans (hmM.trans hMM₀)) hx₀ hp_nn
  have h_lam_pos_step : ∀ x ≥ x₀, 0 < 1 - M * lam x ∧ 1 - M * lam x ≤ 1 := fun x hx ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hlam_bd x hx) hM_pos.le
    rw [mul_one_div, mul_sub, mul_one_div_cancel hM_pos.ne'] at h1
    exact ⟨(div_pos hM_pos hM₀_pos).trans_le h1,
      by linarith [mul_nonneg hM_pos.le (hlam_nn x (hx₀_ge1.trans hx))]⟩
  have hD_pos : 0 < D := hC.trans_le hCD
  have hden_pos : 0 < (x₀ * m₀) ^ p * K_init :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos hx₀_pos hm₀_pos) p) (zero_lt_one.trans_le hK_ge1)
  let γ₀ : ℝ := min (a₀ / ((x₀ * m₀) ^ p * K_init)) (1 / (2 * D * (2 : ℝ) ^ p))
  have hγ₀_pos : 0 < γ₀ := lt_min (div_pos ha₀ hden_pos) (div_pos one_pos (by positivity))
  have hγ₀_D : γ₀ * D ≤ 1 := by
    have h1 : γ₀ * D ≤ D / (2 * D * (2 : ℝ) ^ p) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le).trans_eq (by ring)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := Real.one_le_rpow one_le_two hp_nn
    have h2 : D / (2 * D * (2 : ℝ) ^ p) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  let Γ₀ : ℝ := max a₁ ((2 ^ p + 1) / C)
  have hΓ₀_pos : 0 < Γ₀ := (ha₀.trans_le ha₀₁).trans_le (le_max_left _ _)
  have hΓ₀_C : 1 ≤ Γ₀ * C := by
    have h2 : 2 ^ p + 1 ≤ Γ₀ * C := (div_le_iff₀ hC).mp (le_max_right _ _)
    linarith [Real.rpow_nonneg zero_le_two p]
  let α : ℕ → ℝ := fun k ↦ if p = 0 then 1 else (1 - M * lam (x₀ * m₀ ^ (k + 1))) ^ p
  let β : ℕ → ℝ := fun k ↦ if p = 0 then 1 else (1 + M * mu (x₀ * m₀ ^ (k + 1))) ^ p
  have hα_bd : ∀ k : ℕ, 0 < α k ∧ α k ≤ 1 := fun k ↦ by
    dsimp [α]; split_ifs with hp0
    · exact ⟨zero_lt_one, le_rfl⟩
    · have hl := h_lam_pos_step (x₀ * m₀ ^ (k + 1))
        (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le))
      exact ⟨Real.rpow_pos_of_pos hl.1 p, Real.rpow_le_one hl.1.le hl.2 hp_nn⟩
  have hβ_bd : ∀ k : ℕ, 1 ≤ β k := fun k ↦ by
    dsimp [β]; split_ifs with hp0
    · exact le_rfl
    · have hk_ge1 : 1 ≤ x₀ * m₀ ^ (k + 1) :=
        hx₀_ge1.trans (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le))
      exact Real.one_le_rpow (by linarith [mul_nonneg hM_pos.le (hmu_nn _ hk_ge1)]) hp_nn
  let γ : ℕ → ℝ := fun j ↦ γ₀ * ∏ k ∈ Finset.range j, α k
  let Γ : ℕ → ℝ := fun j ↦ Γ₀ * ∏ k ∈ Finset.range j, β k
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦
    mul_pos hγ₀_pos (Finset.prod_pos fun k _ ↦ (hα_bd k).1)
  have hγ_le_init : ∀ j, γ j ≤ γ₀ := fun j ↦ mul_le_of_le_one_right hγ₀_pos.le
    (Finset.prod_le_one₀ (fun k _ ↦ (hα_bd k).1.le) fun k _ ↦ (hα_bd k).2)
  have hγ_anti : ∀ j, γ (j + 1) ≤ γ j := fun j ↦ by
    dsimp [γ]; rw [Finset.prod_range_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (hγ_pos j).le (hα_bd j).2
  have hΓ_ge_init : ∀ j, Γ₀ ≤ Γ j := fun j ↦ le_mul_of_one_le_right hΓ₀_pos.le
    (Finset.prod_induction β (fun z ↦ 1 ≤ z)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k _ ↦ hβ_bd k)
  have hΓ_mono : ∀ j, Γ j ≤ Γ (j + 1) := fun j ↦ by
    dsimp [Γ]; rw [Finset.prod_range_succ, ← mul_assoc]
    exact le_mul_of_one_le_right (hΓ₀_pos.le.trans (hΓ_ge_init j)) (hβ_bd j)
  have hstep_y : ∀ j : ℕ, ∀ x, x₀ ≤ x → x < x₀ * m₀ ^ (j + 2) → ∀ t ∈ Set.Icc m M,
      let y := x / t + h x t
      (1 ≤ y ∧ y < x₀ * m₀ ^ (j + 1)) ∧ (x / M₀ ≤ y ∧ y ≤ x / m₀) ∧
      (1 - M * lam x ≤ 1 + t * (h x t / x) ∧ 1 + t * (h x t / x) ≤ 1 + M * mu x) ∧
      y ^ p = t ^ (-p) * x ^ p * (1 + t * (h x t / x)) ^ p := by
    intro j x hx_x₀ hx_lt t ht
    have ht_pos : 0 < t := hm_pos.trans_le ht.1
    have hx_pos : 0 < x := hx₀_pos.trans_le hx_x₀
    have heq := perturbation_eq1_eq2_of_bounds hm_pos hx_pos (hlam_nn x (hx₀_ge1.trans hx_x₀))
      (hmu_nn x (hx₀_ge1.trans hx_x₀)) (hlam_bd x hx_x₀) (hmu_bd x hx_x₀)
      (mem_perturbationClass_iff.mp hh x hx_x₀) t ht
    have hy_low : x / M₀ ≤ x / t + h x t := heq.1.1.trans heq.1.2.1
    have hy_up : x / t + h x t ≤ x / m₀ := heq.1.2.2.1.trans heq.1.2.2.2
    have hy_ge1 : 1 ≤ x / t + h x t := ((le_div_iff₀ hM₀_pos).mpr (by linarith)).trans hy_low
    have hy_lt : x / t + h x t < x₀ * m₀ ^ (j + 1) := hy_up.trans_lt
      ((div_lt_iff₀ hm₀_pos).mpr (hx_lt.trans_eq (by rw [pow_succ, mul_assoc])))
    have hy_pow : (x / t + h x t) ^ p = t ^ (-p) * x ^ p * (1 + t * (h x t / x)) ^ p := by
      rw [div_add_perturbation_eq hx_pos.ne' ht_pos.ne', Real.mul_rpow (div_nonneg hx_pos.le
        ht_pos.le) (by linarith [(h_lam_pos_step x hx_x₀).1, heq.2.1]), Real.div_rpow hx_pos.le
        ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]; ring
    exact ⟨⟨hy_ge1, hy_lt⟩, ⟨hy_low, hy_up⟩, heq.2, hy_pow⟩
  have h_lower_ind : ∀ j : ℕ, ∀ x ∈ Set.Ico 1 (x₀ * m₀ ^ (j + 1)), γ j * F x ≤ T x := by
    intro j; induction j with
    | zero =>
      intro x hx
      have hx_Icc : x ∈ Set.Icc 1 (m₀ * x₀) := ⟨hx.1, hx.2.le.trans_eq (by simp [mul_comm])⟩
      have hγ₀_le : γ₀ ≤ a₀ / ((x₀ * m₀) ^ p * K_init) := min_le_left _ _
      have h1 := mul_le_mul hγ₀_le (hF_init_le x (by simpa [pow_one] using hx))
        (zero_le_one.trans (hF_ge1 x hx.1).2) (div_nonneg ha₀.le hden_pos.le)
      rw [div_mul_cancel₀ a₀ hden_pos.ne'] at h1
      have hγ₀_eq : γ 0 = γ₀ := by dsimp [γ]; simp
      rw [hγ₀_eq]
      exact h1.trans (ha_bd x hx_Icc).1
    | succ j ih =>
      intro x hx
      by_cases hlt : x < x₀ * m₀ ^ (j + 1)
      · exact (mul_le_mul_of_nonneg_right (hγ_anti j)
          (zero_le_one.trans (hF_ge1 x hx.1).2)).trans (ih x ⟨hx.1, hlt⟩)
      · have hx_step : x₀ * m₀ ^ (j + 1) ≤ x := le_of_not_gt hlt
        have hx_x₀ : x₀ ≤ x :=
          (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)).trans hx_step
        have hx_pos : 0 < x := hx₀_pos.trans_le hx_x₀
        let L_int : ℝ := 1 + (∫ s in x₀..x, s ^ (-p - 1) * g s) -
          (∫ s in (x / M₀)..x, s ^ (-p - 1) * g s)
        have hpt : ∀ t ∈ Set.Icc m M,
            (γ (j + 1) * x ^ p * L_int) * t ^ (-p) ≤ T (x / t + h x t) := fun t ht ↦ by
          obtain ⟨hy_mem, hy_eq1, heq2, hy_pow⟩ := hstep_y j x hx_x₀ hx.2 t ht
          have hstep_fac : α j ≤ (1 + t * (h x t / x)) ^ p := by
            dsimp [α]; split_ifs with hp0
            · rw [hp0, Real.rpow_zero]
            · have hk_x₀ : x₀ ≤ x₀ * m₀ ^ (j + 1) :=
                le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le (n := j + 1))
              have hlam_le := (hlam_case.resolve_left hp0).1 (hx₀_ge1.trans hk_x₀)
                (hx₀_ge1.trans hx_x₀) hx_step
              exact Real.rpow_le_rpow (h_lam_pos_step _ hk_x₀).1.le
                (by linarith [heq2.1, mul_le_mul_of_nonneg_left hlam_le hM_pos.le]) hp_nn
          have hL_le := perturbation_g_integral_lower (p := p) hg_or hg_meas hM₀ hx₀ hx_x₀ hy_eq1.1
            (hy_eq1.2.trans (div_le_self hx_pos.le hm₀.le))
          have hγ_eq : γ (j + 1) = γ j * α j := by
            dsimp [γ]; rw [Finset.prod_range_succ, mul_assoc]
          have h1 : α j * L_int ≤ (1 + t * (h x t / x)) ^ p *
              (1 + ∫ s in x₀..(max x₀ (x / t + h x t)), s ^ (-p - 1) * g s) :=
            (mul_le_mul_of_nonneg_left hL_le (hα_bd j).1.le).trans
              (mul_le_mul_of_nonneg_right hstep_fac (zero_le_one.trans (hF_ge1 _ hy_mem.1).1))
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hγ_pos j).le
            (mul_nonneg (Real.rpow_nonneg (hm_pos.trans_le ht.1).le (-p))
              (Real.rpow_nonneg hx_pos.le p)))
          calc (γ (j + 1) * x ^ p * L_int) * t ^ (-p)
              = γ j * (t ^ (-p) * x ^ p) * (α j * L_int) := by rw [hγ_eq]; ring
            _ ≤ γ j * (t ^ (-p) * x ^ p) * ((1 + t * (h x t / x)) ^ p *
                  (1 + ∫ s in x₀..(max x₀ (x / t + h x t)), s ^ (-p - 1) * g s)) := h2
            _ = γ j * F (x / t + h x t) := by dsimp [F]; rw [hy_pow]; ring
            _ ≤ T (x / t + h x t) := ih _ hy_mem
        have h_int_mono := setIntegral_mono_on
          ((abPhi_integrableOn_of_pos p hm_pos).const_mul _) (hInt x hx_x₀)
          measurableSet_Icc hpt
        rw [integral_const_mul, ← abPhi_def, hp_eq, mul_one] at h_int_mono
        have hγD_le : γ (j + 1) * D ≤ 1 :=
          (mul_le_mul_of_nonneg_right (hγ_le_init (j + 1)) hD_pos.le).trans hγ₀_D
        have h_err : γ (j + 1) * (x ^ p * ∫ s in (x / M₀)..x, s ^ (-p - 1) * g s) ≤ g x :=
          (mul_le_mul_of_nonneg_left (hg_int_bd x hx_x₀).2.2 (hγ_pos (j + 1)).le).trans
            ((mul_le_mul_of_nonneg_right hγD_le (hg_or.nonneg (hxg_x₀.trans hx_x₀))).trans_eq'
              (by ring) |>.trans_eq (one_mul _))
        rw [hrec x hx_x₀, show F x = x ^ p * (1 + ∫ s in x₀..x, s ^ (-p - 1) * g s) by
          dsimp [F]; rw [max_eq_right hx_x₀]]
        have h_alg : γ (j + 1) * x ^ p * L_int =
            γ (j + 1) * (x ^ p * (1 + ∫ s in x₀..x, s ^ (-p - 1) * g s)) -
              γ (j + 1) * (x ^ p * ∫ s in (x / M₀)..x, s ^ (-p - 1) * g s) := by
          dsimp [L_int]; ring
        linarith
  have h_upper_ind : ∀ j : ℕ, ∀ x ∈ Set.Ico 1 (x₀ * m₀ ^ (j + 1)), T x ≤ Γ j * F x := by
    intro j; induction j with
    | zero =>
      intro x hx
      have hx_Icc : x ∈ Set.Icc 1 (m₀ * x₀) := ⟨hx.1, hx.2.le.trans_eq (by simp [mul_comm])⟩
      have h_le_Γ₀ : a₁ ≤ Γ₀ * F x :=
        (le_max_left a₁ _).trans (le_mul_of_one_le_right hΓ₀_pos.le (hF_ge1 x hx.1).2)
      exact ((ha_bd x hx_Icc).2.trans h_le_Γ₀).trans_eq (by dsimp [Γ]; simp)
    | succ j ih =>
      intro x hx
      by_cases hlt : x < x₀ * m₀ ^ (j + 1)
      · exact (ih x ⟨hx.1, hlt⟩).trans
          (mul_le_mul_of_nonneg_right (hΓ_mono j) (zero_le_one.trans (hF_ge1 x hx.1).2))
      · have hx_step : x₀ * m₀ ^ (j + 1) ≤ x := le_of_not_gt hlt
        have hm₀_pow : m₀ ≤ m₀ ^ (j + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ hm₀.le (Nat.succ_pos j)
        have hx_m₀_x : x₀ * m₀ ≤ x := (mul_le_mul_of_nonneg_left hm₀_pow hx₀_pos.le).trans hx_step
        have hx_x₀ : x₀ ≤ x := (le_mul_of_one_le_right hx₀_pos.le hm₀.le).trans hx_m₀_x
        have hx_pos : 0 < x := hx₀_pos.trans_le hx_x₀
        let U_int : ℝ := 1 + (∫ s in x₀..x, s ^ (-p - 1) * g s) -
          (∫ s in (x / m₀)..x, s ^ (-p - 1) * g s)
        have hU_pos : 0 ≤ U_int := by
          have h_ex : x₀ ≤ x / m₀ := (le_div_iff₀ hm₀_pos).mpr hx_m₀_x
          have hxm₀_x : x / m₀ ≤ x := div_le_self hx_pos.le hm₀.le
          have h_min_xm₀ : min x₀ (x / M₀) ≤ x / m₀ := (min_le_left _ _).trans h_ex
          have h_ii1 := g_rpow_intervalIntegrable_of_le p x₀ (x / m₀) hg_or hg_meas hM₀ hx₀ hx_x₀
            (min_le_left _ _) hx_x₀ h_min_xm₀ hxm₀_x
          have h_ii2 := g_rpow_intervalIntegrable_of_le p (x / m₀) x hg_or hg_meas hM₀ hx₀ hx_x₀
            h_min_xm₀ hxm₀_x ((min_le_left _ _).trans hx_x₀) le_rfl
          have hsplit := intervalIntegral.integral_add_adjacent_intervals h_ii1 h_ii2
          have hnn : 0 ≤ ∫ s in x₀..(x / m₀), s ^ (-p - 1) * g s :=
            intervalIntegral.integral_nonneg h_ex fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans_le hs.1).le _)
                (hg_or.nonneg (hxg_x₀.trans hs.1))
          have h_eq : U_int = 1 + ∫ s in x₀..(x / m₀), s ^ (-p - 1) * g s := by
            dsimp [U_int]; rw [← hsplit]; ring
          linarith
        have hpt : ∀ t ∈ Set.Icc m M,
            T (x / t + h x t) ≤ (Γ (j + 1) * x ^ p * U_int) * t ^ (-p) := fun t ht ↦ by
          obtain ⟨hy_mem, hy_eq1, heq2, hy_pow⟩ := hstep_y j x hx_x₀ hx.2 t ht
          have hstep_fac : (1 + t * (h x t / x)) ^ p ≤ β j := by
            dsimp [β]; split_ifs with hp0
            · rw [hp0, Real.rpow_zero]
            · have hk_ge1 : 1 ≤ x₀ * m₀ ^ (j + 1) :=
                hx₀_ge1.trans (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le (n := j + 1)))
              have hmu_le := (hmu_case.resolve_left hp0).1 hk_ge1 (hx₀_ge1.trans hx_x₀) hx_step
              exact Real.rpow_le_rpow ((h_lam_pos_step x hx_x₀).1.le.trans heq2.1)
                (by linarith [heq2.2, mul_le_mul_of_nonneg_left hmu_le hM_pos.le]) hp_nn
          have hU_ge := perturbation_g_integral_upper (p := p) hg_or hg_meas hm₀
            (hm₀m.trans (hmM.trans hMM₀)) hx₀ hx_m₀_x hy_eq1.1 hy_eq1.2
          have hΓ_eq : Γ (j + 1) = Γ j * β j := by
            dsimp [Γ]; rw [Finset.prod_range_succ, mul_assoc]
          have h1 : (1 + t * (h x t / x)) ^ p *
              (1 + ∫ s in x₀..(max x₀ (x / t + h x t)), s ^ (-p - 1) * g s) ≤ β j * U_int :=
            (mul_le_mul_of_nonneg_left hU_ge (Real.rpow_nonneg
              ((h_lam_pos_step x hx_x₀).1.le.trans heq2.1) p)).trans
              (mul_le_mul_of_nonneg_right hstep_fac hU_pos)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hΓ₀_pos.le.trans (hΓ_ge_init j))
            (mul_nonneg (Real.rpow_nonneg (hm_pos.trans_le ht.1).le (-p))
              (Real.rpow_nonneg hx_pos.le p)))
          calc T (x / t + h x t) ≤ Γ j * F (x / t + h x t) := ih _ hy_mem
            _ = Γ j * (t ^ (-p) * x ^ p) * ((1 + t * (h x t / x)) ^ p *
                  (1 + ∫ s in x₀..(max x₀ (x / t + h x t)), s ^ (-p - 1) * g s)) := by
                dsimp [F]; rw [hy_pow]; ring
            _ ≤ Γ j * (t ^ (-p) * x ^ p) * (β j * U_int) := h2
            _ = (Γ (j + 1) * x ^ p * U_int) * t ^ (-p) := by rw [hΓ_eq]; ring
        have h_int_mono := setIntegral_mono_on (hInt x hx_x₀)
          ((abPhi_integrableOn_of_pos p hm_pos).const_mul _) measurableSet_Icc hpt
        rw [integral_const_mul, ← abPhi_def, hp_eq, mul_one] at h_int_mono
        have hΓC_ge : 1 ≤ Γ (j + 1) * C :=
          hΓ₀_C.trans (mul_le_mul_of_nonneg_right (hΓ_ge_init (j + 1)) hC.le)
        have h_err : g x ≤ Γ (j + 1) * (x ^ p * ∫ s in (x / m₀)..x, s ^ (-p - 1) * g s) := by
          have h1 := mul_le_mul_of_nonneg_right hΓC_ge (hg_or.nonneg (hxg_x₀.trans hx_x₀))
          have h2 := mul_le_mul_of_nonneg_left (hg_int_bd x hx_x₀).1
            (hΓ₀_pos.le.trans (hΓ_ge_init (j + 1)))
          linarith
        rw [hrec x hx_x₀, show F x = x ^ p * (1 + ∫ s in x₀..x, s ^ (-p - 1) * g s) by
          dsimp [F]; rw [max_eq_right hx_x₀]]
        have h_alg : Γ (j + 1) * x ^ p * U_int =
            Γ (j + 1) * (x ^ p * (1 + ∫ s in x₀..x, s ^ (-p - 1) * g s)) -
              Γ (j + 1) * (x ^ p * ∫ s in (x / m₀)..x, s ^ (-p - 1) * g s) := by
          dsimp [U_int]; ring
        linarith
  obtain ⟨c₁, c₂, hc₁_pos, hc₁_γ₀, hΓ₀_c₂, hc_bd⟩ := perturbation_prod_bounds hm₀ hM_pos hM₀_pos
    hx₀_pos hx₀_ge1 hp_nn hγ₀_pos hΓ₀_pos hlam_nn hmu_nn hlam_bd hlam_case hmu_case
  have hγ₀_Γ₀ : γ₀ ≤ Γ₀ := by
    have hden_ge1 := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hx₀_ge1 hm₀.le) hp_nn) hK_ge1
    exact (min_le_left _ _).trans
      ((div_le_self ha₀.le hden_ge1).trans (ha₀₁.trans (le_max_left _ _)))
  refine ⟨c₁, c₂, hc₁_pos, hc₁_γ₀.trans (hγ₀_Γ₀.trans hΓ₀_c₂), fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x / x₀) hm₀
  have hx_lt : x < x₀ * m₀ ^ (j + 1) := by
    have hj1 := hj.trans_le (pow_le_pow_right₀ hm₀.le (Nat.le_succ j))
    rw [div_lt_iff₀ hx₀_pos, mul_comm] at hj1; exact hj1
  have hx_ge1 : 1 ≤ x := hx₀_ge1.trans hx
  have hF_nn : 0 ≤ F x := zero_le_one.trans (hF_ge1 x hx_ge1).2
  have h_ind := And.intro (h_lower_ind j x ⟨hx_ge1, hx_lt⟩) (h_upper_ind j x ⟨hx_ge1, hx_lt⟩)
  rw [show x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t) = F x by dsimp [F]; rw [max_eq_right hx]]
  exact ⟨(mul_le_mul_of_nonneg_right (hc_bd j).1 hF_nn).trans h_ind.1,
    h_ind.2.trans (mul_le_mul_of_nonneg_right (hc_bd j).2 hF_nn)⟩

private lemma akra_bazzi_theta_of_bounds {x₀ x_g p : ℝ} {T g : ℝ → ℝ}
    (hg_or : Asymptotics.IsORegularOn g x_g) (hx_g_x₀ : x_g ≤ x₀) (hx₀_pos : 0 < x₀)
    (hbd_ex : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x ≥ x₀,
      c₁ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) ≤ T x ∧
      T x ≤ c₂ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t))) :
    T =Θ[atTop] (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ := hbd_ex
  have hF_pos : ∀ x ≥ x₀, 0 < x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t) := fun x hx ↦ by
    have hG_nn : 0 ≤ ∫ t in x₀..x, t ^ (-p - 1) * g t :=
      intervalIntegral.integral_nonneg hx fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hx₀_pos.le.trans ht.1) _) (hg_or.nonneg (hx_g_x₀.trans ht.1))
    exact mul_pos (Real.rpow_pos_of_pos (hx₀_pos.trans_le hx) p) (by linarith)
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨c₂, eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨c₁⁻¹, eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩⟩
  · have hFx := hF_pos x hx
    rw [Real.norm_eq_abs, abs_of_pos ((mul_pos hc₁ hFx).trans_le (hbd x hx).1),
      Real.norm_eq_abs, abs_of_pos hFx]; exact (hbd x hx).2
  · have hFx := hF_pos x hx
    rw [Real.norm_eq_abs, abs_of_pos hFx, Real.norm_eq_abs,
      abs_of_pos ((mul_pos hc₁ hFx).trans_le (hbd x hx).1)]
    exact (le_inv_mul_iff₀ hc₁).mpr (hbd x hx).1

/-- Explicit two-sided quantitative bounds for perturbed Akra–Bazzi recurrences when
$\lambda, \mu$ are nonnegative antitone on $[1, \infty)$ with finite integrals
$\int_1^\infty \frac{\lambda(t)}{t}\,dt$ and $\int_1^\infty \frac{\mu(t)}{t}\,dt$. -/
theorem akra_bazzi_perturbation_sufficient_bounds {μ : Measure ℝ} {m M m₀ M₀ x_g x₀ : ℝ}
    {T g lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_int : IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume)
    (hmu_anti : AntitoneOn mu (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hmu_int : IntegrableOn (fun t ↦ mu t / t) (Set.Ioi 1) volume)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x)
    (hmu_bd : ∀ x ≥ x₀, 1 / m + mu x ≤ 1 / m₀)
    (hh : h ∈ PerturbationClass m M x₀ lam mu)
    (hT_bd : ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) :
    let p := abExponent μ m M
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x ≥ x₀,
      c₁ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) ≤ T x ∧
      T x ≤ c₂ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) :=
  perturbation_core_bounds hm₀ hm₀m hmM hMM₀ hμ_supp hμ_ge hx₀ hg_or hg_meas
    hlam_nn hmu_nn hlam_bd hmu_bd hh hT_bd hInt hrec
    (Or.inr ⟨hlam_anti, hlam_int⟩) (Or.inr ⟨hmu_anti, hmu_int⟩)

/-- Perturbation sufficiency theorem (Section 7, Part 1): if $\lambda, \mu$ are nonnegative
antitone on $[1, \infty)$ with $\int_1^\infty \frac{\lambda(t)}{t}\,dt < \infty$ and
$\int_1^\infty \frac{\mu(t)}{t}\,dt < \infty$, then every solution $T$ to the perturbed
recurrence with $h \in H(\lambda, \mu)$ satisfies the Akra–Bazzi $\Theta$ asymptotic. -/
theorem akra_bazzi_perturbation_sufficient {μ : Measure ℝ} {m M m₀ M₀ x_g x₀ : ℝ}
    {T g lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_int : IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume)
    (hmu_anti : AntitoneOn mu (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hmu_int : IntegrableOn (fun t ↦ mu t / t) (Set.Ioi 1) volume)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x)
    (hmu_bd : ∀ x ≥ x₀, 1 / m + mu x ≤ 1 / m₀)
    (hh : h ∈ PerturbationClass m M x₀ lam mu)
    (hT_bd : ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) :
    let p := abExponent μ m M
    T =Θ[atTop] (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  have hM₀ : 1 < M₀ := hm₀.trans_le (hm₀m.trans (hmM.trans hMM₀))
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hM₀).trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx₀)
  have hxg_x₀ : x_g ≤ x₀ :=
    (le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans
      ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀).le
  exact akra_bazzi_theta_of_bounds hg_or hxg_x₀ hx₀_pos
    (akra_bazzi_perturbation_sufficient_bounds hm₀ hm₀m hmM hMM₀ hμ_supp hμ_ge hx₀ hg_or
      hg_meas hlam_anti hlam_nn hlam_int hmu_anti hmu_nn hmu_int hlam_bd hmu_bd hh hT_bd hInt hrec)

/-- Boundary sufficiency when `abExponent μ m M = 0` ($\|\mu\| = 1$): convergence
$\lambda(x) \to 0$ and $\mu(x) \to 0$ alone already suffices for quantitative two-sided bounds,
without requiring antitonicity or integrability of $\lambda(t)/t$ or $\mu(t)/t$. -/
theorem akra_bazzi_perturbation_sufficient_of_p_zero_bounds {μ : Measure ℝ}
    {m M m₀ M₀ x_g x₀ : ℝ} {T g lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hp0 : abExponent μ m M = 0)
    (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x)
    (hmu_bd : ∀ x ≥ x₀, 1 / m + mu x ≤ 1 / m₀)
    (hh : h ∈ PerturbationClass m M x₀ lam mu)
    (hT_bd : ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x ≥ x₀,
      c₁ * (1 + ∫ t in x₀..x, t ^ (-1 : ℝ) * g t) ≤ T x ∧
      T x ≤ c₂ * (1 + ∫ t in x₀..x, t ^ (-1 : ℝ) * g t) := by
  have hbd := perturbation_core_bounds hm₀ hm₀m hmM hMM₀ hμ_supp hμ_ge hx₀ hg_or hg_meas
    hlam_nn hmu_nn hlam_bd hmu_bd hh hT_bd hInt hrec (Or.inl hp0) (Or.inl hp0)
  simpa [hp0] using hbd

/-- Boundary sufficiency when `abExponent μ m M = 0` ($\|\mu\| = 1$):
$T(x) = \Theta\bigl(1 + \int_{x_0}^x g(t)\,\frac{dt}{t}\bigr)$ holds without requiring
antitonicity or integrability of $\lambda(t)/t$ or $\mu(t)/t$. -/
theorem akra_bazzi_perturbation_sufficient_of_p_zero {μ : Measure ℝ} {m M m₀ M₀ x_g x₀ : ℝ}
    {T g lam mu : ℝ → ℝ} {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hp0 : abExponent μ m M = 0)
    (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x)
    (hmu_bd : ∀ x ≥ x₀, 1 / m + mu x ≤ 1 / m₀)
    (hh : h ∈ PerturbationClass m M x₀ lam mu)
    (hT_bd : ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) :
    T =Θ[atTop] (fun x : ℝ ↦ x ^ (abExponent μ m M) *
      (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t)) := by
  have hM₀ : 1 < M₀ := hm₀.trans_le (hm₀m.trans (hmM.trans hMM₀))
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hM₀).trans ((le_max_left M₀ (M₀ * x_g)).trans_lt hx₀)
  have hxg_x₀ : x_g ≤ x₀ :=
    (le_mul_of_one_le_left hg_or.x₀_nonneg hM₀.le).trans
      ((le_max_right M₀ (M₀ * x_g)).trans_lt hx₀).le
  exact akra_bazzi_theta_of_bounds hg_or hxg_x₀ hx₀_pos
    (perturbation_core_bounds hm₀ hm₀m hmM hMM₀ hμ_supp hμ_ge hx₀ hg_or hg_meas
      hlam_nn hmu_nn hlam_bd hmu_bd hh hT_bd hInt hrec (Or.inl hp0) (Or.inl hp0))

end Papers.arxiv_2507_16064
