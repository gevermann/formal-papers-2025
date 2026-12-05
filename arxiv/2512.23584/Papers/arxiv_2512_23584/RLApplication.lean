module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.DirichletLyapunov
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2512_23584.Preliminaries
public import Papers.arxiv_2512_23584.MeasurableSelections
public import Papers.arxiv_2512_23584.BasicProperties
public import Papers.arxiv_2512_23584.RegularSelections

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Riemann–Liouville Differential Inclusion Application

Formalizes the Riemann–Liouville fractional differential inclusion application of order
$\alpha \in (1, 2]$ (`New_Arxiv_Version.tex:930-931`) of Subhash Chandra and Syed Abbas,
*Set-valued Riemann-Liouville integral and some regular selections* (`arXiv:2512.23584v2`),
under standard Lean axioms: Case-1 counterexamples to literal weighted-limit initial conditions,
canonical Riemann–Liouville equivalence for $\alpha \in (1, 2)$, classical endpoint $\alpha = 2$,
regular and Lipschitz selection theorems via Theorem 3.7, and a joint
non-vacuity witness `nonvacuity_rl_application`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Case-1 Counterexamples to Literal Weighted-Limit Initial Conditions -/

private lemma not_tendsto_nhds_of_atTop {f : ℝ → ℝ} {l c : ℝ}
    (hf : Tendsto f (𝓝[>] l) atTop) : ¬ Tendsto f (𝓝[>] l) (𝓝 c) := fun hc ↦ by
  obtain ⟨_, h1, h2⟩ := ((hf.eventually (eventually_gt_atTop (c + 1))).and
    (hc.eventually (eventually_lt_nhds (by linarith : c < c + 1)))).exists
  exact lt_irrefl _ (h2.trans h1)

private lemma not_tendsto_nhds_of_atBot {f : ℝ → ℝ} {l c : ℝ}
    (hf : Tendsto f (𝓝[>] l) atBot) : ¬ Tendsto f (𝓝[>] l) (𝓝 c) := fun hc ↦ by
  obtain ⟨_, h1, h2⟩ := ((hf.eventually (eventually_lt_atBot (c - 1))).and
    (hc.eventually (eventually_gt_nhds (by linarith : c - 1 < c)))).exists
  exact lt_irrefl _ (h1.trans h2)

private lemma gamma_two_eq : Real.Gamma 2 = 1 := by simp

private lemma gamma_three_halves_lt_one : Real.Gamma (3 / 2 : ℝ) < 1 := by
  let δ : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 4)).indicator fun _ ↦ Real.exp (-1) / 8
  have hi1 := Real.GammaIntegral_convergent one_pos
  have hi2 := Real.GammaIntegral_convergent two_pos
  have hi3 := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)
  have hiδ : IntegrableOn δ (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
    exact integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hpt : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x) * x ^ ((3 / 2 : ℝ) - 1) ≤
      (Real.exp (-x) * x ^ ((1 : ℝ) - 1) + Real.exp (-x) * x ^ ((2 : ℝ) - 1)) / 2 - δ x :=
    fun x (hx : 0 < x) ↦ by
    have hx2 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_zero, Real.rpow_one]
    by_cases hx4 : x ∈ Ioo (0 : ℝ) (1 / 4)
    · have hlt : x ^ (1 / 2 : ℝ) < 1 / 2 := by
        rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hx4.2])
      have hexp := Real.exp_le_exp.mpr (by linarith [hx4.2] : -1 ≤ -x)
      simp only [δ, indicator_of_mem hx4]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - x ^ (1 / 2 : ℝ))] :
        x ^ (1 / 2 : ℝ) ≤ (1 + x) / 2 - 1 / 8) (Real.exp_pos (-x)).le]
    · simp only [δ, indicator_of_notMem hx4, sub_zero]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - x ^ (1 / 2 : ℝ))] :
        x ^ (1 / 2 : ℝ) ≤ (1 + x) / 2) (Real.exp_pos (-x)).le]
  have hmono : Real.Gamma (3 / 2 : ℝ) ≤
      (Real.Gamma 1 + Real.Gamma 2) / 2 - ∫ x in Ioi (0 : ℝ), δ x := by
    have hsum : (Real.Gamma 1 + Real.Gamma 2) / 2 - ∫ x in Ioi (0 : ℝ), δ x =
        ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) * x ^ ((1 : ℝ) - 1) +
          Real.exp (-x) * x ^ ((2 : ℝ) - 1)) / 2 - δ x) := by
      have hi12 : IntegrableOn (fun x ↦ (Real.exp (-x) * x ^ ((1 : ℝ) - 1) +
          Real.exp (-x) * x ^ ((2 : ℝ) - 1)) / 2) (Ioi 0) := (hi1.add hi2).div_const 2
      rw [Real.Gamma_eq_integral one_pos, Real.Gamma_eq_integral two_pos, ← integral_add hi1 hi2,
        ← integral_div, ← integral_sub hi12 hiδ]
    rw [Real.Gamma_eq_integral (by norm_num), hsum]
    exact setIntegral_mono_on hi3 (((hi1.add hi2).div_const _).sub hiδ) measurableSet_Ioi hpt
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num), sub_zero, Real.Gamma_one, gamma_two_eq] at hmono
  linarith [Real.exp_pos (-1)]

/-- Case-1 counterexample (`New_Arxiv_Version.tex:930-931`) for $\alpha = 3/2, t_0 = 0, T = 1,
c_0 = 0, c_1 = 1, v = 0$. -/
theorem counterexample_literal_rl_weighted_initial_conditions :
    let α : ℝ := 3 / 2
    let u : ℝ → ℝ := fun t ↦ (t - 0) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)
    (∀ t ∈ Ioc (0 : ℝ) 1, u t = 0 * ((t - 0) ^ (α - 1) / Real.Gamma α) +
      1 * ((t - 0) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α 0 0 t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, riemannLiouvilleDerivOrder 2 α 0 u t = 0) ∧
    Tendsto (fun t ↦ (t - 0) ^ (1 - α) * u t) (𝓝[>] 0) atTop ∧
    ¬ Tendsto (fun t ↦ (t - 0) ^ (1 - α) * u t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t ↦ (t - 0) ^ (2 - α) * deriv u t) (𝓝[>] 0) atBot ∧
    ¬ Tendsto (fun t ↦ (t - 0) ^ (2 - α) * deriv u t) (𝓝[>] 0) (𝓝 1) := by
  intro α u
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have ht1 : Tendsto (fun t ↦ (t - 0) ^ (1 - α) * u t) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hG)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); dsimp only [u, α]
    rw [sub_zero, mul_div_assoc', ← Real.rpow_add ht,
      show (1 : ℝ) - 3 / 2 + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  have ht2 : Tendsto (fun t ↦ (t - 0) ^ (2 - α) * deriv u t) (𝓝[>] 0) atBot := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity) : -(2 * Real.Gamma (1 / 2))⁻¹ < 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hd := (((hasDerivAt_id' t).sub_const 0).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (sub_ne_zero.mpr ht.ne'))).div_const (Real.Gamma (1 / 2))
    rw [hd.deriv]; dsimp only [α]
    rw [sub_zero, one_mul, show (2 : ℝ) - 3 / 2 = (1 / 2 : ℝ) by norm_num,
      show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
      ← show t ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) = t⁻¹ by
        rw [← Real.rpow_add ht, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]]
    rw [neg_mul, mul_inv]; ring
  refine ⟨fun t _ ↦ by dsimp only [u, α]; rw [zero_mul, one_mul, zero_add,
      riemannLiouvilleIntegral_zero, add_zero, show (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num],
    fun t ht ↦ ?_, ht1, not_tendsto_nhds_of_atTop ht1, ht2, not_tendsto_nhds_of_atBot ht2⟩
  have hrl : riemannLiouvilleIntegral ((2 : ℕ) - α) 0 u =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hpow := riemannLiouvilleIntegral_sub_rpow (α := 1 / 2) (β := -(1 / 2)) (a := 0) (x := s)
      (by norm_num) (by norm_num) hs.1
    rw [show u = (Real.Gamma (1 / 2))⁻¹ • fun r : ℝ ↦ (r - 0) ^ (-(1 / 2 : ℝ)) by
        ext r; dsimp only [u]; rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul],
      show ((2 : ℕ) : ℝ) - α = 1 / 2 by norm_num [α], riemannLiouvilleIntegral_const_smul,
      smul_eq_mul, hpow, show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + -(1 / 2) + 1 = 1 by norm_num, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hG.ne']
  rw [riemannLiouvilleDerivOrder_def, hrl.iteratedDeriv_eq 2, iteratedDeriv_const]; simp

/-- Case-1 counterexample (`New_Arxiv_Version.tex:930-931`) for $\alpha = 3/2, t_0 = 0, T = 1,
c_0 = 1, c_1 = 0, v = 0$. -/
theorem counterexample_literal_rl_weighted_initial_conditions_c1_zero :
    let α : ℝ := 3 / 2
    let u : ℝ → ℝ := fun t ↦ (t - 0) ^ (α - 1) / Real.Gamma α
    (∀ t ∈ Ioc (0 : ℝ) 1, u t = 1 * ((t - 0) ^ (α - 1) / Real.Gamma α) +
      0 * ((t - 0) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α 0 0 t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, riemannLiouvilleDerivOrder 2 α 0 u t = 0) ∧
    Tendsto (fun t ↦ (t - 0) ^ (1 - α) * u t) (𝓝[>] 0) (𝓝 (Real.Gamma α)⁻¹) ∧
    ¬ Tendsto (fun t ↦ (t - 0) ^ (1 - α) * u t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t ↦ (t - 0) ^ (2 - α) * deriv u t) (𝓝[>] 0) (𝓝 (2 * Real.Gamma α)⁻¹) ∧
    ¬ Tendsto (fun t ↦ (t - 0) ^ (2 - α) * deriv u t) (𝓝[>] 0) (𝓝 0) := by
  intro α u
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by norm_num [α])
  have ht1 : Tendsto (fun t ↦ (t - 0) ^ (1 - α) * u t) (𝓝[>] 0) (𝓝 (Real.Gamma α)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); dsimp only [u, α]
    rw [sub_zero, mul_div_assoc', ← Real.rpow_add ht,
      show (1 : ℝ) - 3 / 2 + (3 / 2 - 1) = 0 by norm_num, Real.rpow_zero, one_div]
  have ht2 : Tendsto (fun t ↦ (t - 0) ^ (2 - α) * deriv u t) (𝓝[>] 0)
      (𝓝 (2 * Real.Gamma α)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hd := (((hasDerivAt_id' t).sub_const 0).rpow_const (p := α - 1)
      (Or.inl (sub_ne_zero.mpr ht.ne'))).div_const (Real.Gamma α)
    rw [hd.deriv]; dsimp only [α]
    rw [sub_zero, one_mul, show (2 : ℝ) - 3 / 2 = (1 / 2 : ℝ) by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      mul_div_assoc', mul_left_comm (t ^ (1 / 2 : ℝ)),
      show t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 by rw [← Real.rpow_add ht]; norm_num,
      mul_one, mul_inv]; ring
  refine ⟨fun t _ ↦ by simp only [u, α, one_mul, zero_mul, add_zero, riemannLiouvilleIntegral_zero],
    fun t ht ↦ ?_, ht1, fun hc ↦ ne_of_gt (one_lt_inv₀ hG |>.mpr gamma_three_halves_lt_one)
      (tendsto_nhds_unique ht1 hc),
    ht2, fun hc ↦ inv_ne_zero (mul_ne_zero two_ne_zero hG.ne') (tendsto_nhds_unique ht2 hc)⟩
  have hrl : riemannLiouvilleIntegral ((2 : ℕ) - α) 0 u =ᶠ[𝓝 t] id := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hpow := riemannLiouvilleIntegral_sub_rpow (α := 1 / 2) (β := 1 / 2) (a := 0) (x := s)
      (by norm_num) (by norm_num) hs.1
    rw [show u = (Real.Gamma α)⁻¹ • fun r : ℝ ↦ (r - 0) ^ (1 / 2 : ℝ) by
        ext r; dsimp only [u, α]
        rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num],
      show ((2 : ℕ) : ℝ) - α = 1 / 2 by norm_num [α], riemannLiouvilleIntegral_const_smul,
      smul_eq_mul, hpow, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 / 2 + 1 = 2 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      gamma_two_eq, div_one, Real.rpow_one, sub_zero, show (3 / 2 : ℝ) = α by norm_num [α],
      ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]; rfl
  rw [riemannLiouvilleDerivOrder_def, hrl.iteratedDeriv_eq 2, iteratedDeriv_id]; simp

/-- Case-1 counterexample (`New_Arxiv_Version.tex:930-931`) at $\alpha = 2, t_0 = 0, T = 1,
c_0 = 1, c_1 = 0, v = 0$. -/
theorem counterexample_literal_rl_weighted_initial_conditions_alpha_two :
    let u : ℝ → ℝ := fun t ↦ t
    (∀ t ∈ Ioc (0 : ℝ) 1, u t = 1 * ((t - 0) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
      0 * ((t - 0) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) + riemannLiouvilleIntegral 2 0 0 t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 u t = 0) ∧
    Tendsto (fun t ↦ (t - 0) ^ (1 - (2 : ℝ)) * u t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t ↦ (t - 0) ^ (2 - (2 : ℝ)) * deriv u t) (𝓝[>] 0) (𝓝 1) ∧
    ¬ Tendsto (fun t ↦ (t - 0) ^ (2 - (2 : ℝ)) * deriv u t) (𝓝[>] 0) (𝓝 0) := by
  intro u
  have ht1 : Tendsto (fun t ↦ (t - 0) ^ (1 - (2 : ℝ)) * u t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); dsimp only [u]
      rw [sub_zero, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ ht.ne'])
  have ht2 : Tendsto (fun t ↦ (t - 0) ^ (2 - (2 : ℝ)) * deriv u t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _; dsimp only [u]
      rw [sub_self, Real.rpow_zero, deriv_id'', one_mul])
  exact ⟨fun t _ ↦ by
      dsimp only [u]
      rw [sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, gamma_two_eq, div_one,
        one_mul, zero_mul, add_zero, riemannLiouvilleIntegral_zero, add_zero],
    fun _ _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const],
    ht1, ht2, fun hc ↦ one_ne_zero (tendsto_nhds_unique ht2 hc)⟩

/-! ### Sharp Repair: Canonical Riemann–Liouville Equivalence for $\alpha \in (1, 2)$ -/

private lemma rlIntegrable_of_cont_int {γ t₀ T : ℝ} {u : ℝ → ℝ}
    (hγ : 0 < γ) (hu_int : IntegrableOn u (Ioo t₀ T) volume) (hu_cont : ContinuousOn u (Ioc t₀ T)) :
    ∀ t ∈ Ioc t₀ T, RiemannLiouvilleIntegrable γ t₀ u t := fun t ht ↦ by
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  let m : ℝ := (t₀ + t) / 2
  have ht₀m : t₀ < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith [ht.1]
  rw [riemannLiouvilleIntegrable_iff, (Ioo_union_Ico_eq_Ioo ht₀m hmt.le).symm]
  refine IntegrableOn.union ?_ ?_
  · have hu_m := hu_int.mono_set (Ioo_subset_Ioo_right (hmt.le.trans ht.2))
    have hmeas : AEStronglyMeasurable (fun s ↦ ((t - s) ^ (γ - 1) / Real.Gamma γ) • u s)
        (volume.restrict (Ioo t₀ m)) :=
      ((((continuousOn_const (s := Ioo t₀ m)).sub continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (hs.2.trans hmt).ne')).div_const _
        |>.aestronglyMeasurable measurableSet_Ioo).smul hu_m.aestronglyMeasurable
    let C : ℝ := max ((t - m) ^ (γ - 1)) ((t - t₀) ^ (γ - 1)) / Real.Gamma γ
    refine (hu_m.abs.const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr (hs.2.trans hmt)
    have hpow : (t - s) ^ (γ - 1) ≤ max ((t - m) ^ (γ - 1)) ((t - t₀) ^ (γ - 1)) := by
      rcases le_total 0 (γ - 1) with hp | hp
      · exact (Real.rpow_le_rpow hts.le (by linarith [hs.1]) hp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmt) (by linarith [hs.2]) hp).trans
          (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hG.le) (abs_nonneg _)
  · have hrl := (hu_cont.mono fun s (hs : s ∈ Icc m t) ↦
      ⟨ht₀m.trans_le hs.1, hs.2.trans ht.2⟩).riemannLiouvilleIntegrable hγ
    rw [riemannLiouvilleIntegrable_iff] at hrl; exact hrl.congr_set_ae Ioo_ae_eq_Ico.symm

private lemma rlIntegrable_sub_rpow {α β : ℝ} (hα : 0 < α) (hβ : -1 < β) (a x : ℝ) :
    RiemannLiouvilleIntegrable α a (fun t : ℝ ↦ (t - a) ^ β) x := by
  by_cases hax : a < x
  · have hint : IntegrableOn (fun t : ℝ ↦ (t - a) ^ β) (Ioo a x) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp (by
        simpa using (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b :=
          x - a)).comp_sub_right a)
    have hcont : ContinuousOn (fun t : ℝ ↦ (t - a) ^ β) (Ioc a x) :=
      (continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦ Or.inl (sub_pos.mpr hs.1).ne'
    exact rlIntegrable_of_cont_int hα hint hcont x (right_mem_Ioc.mpr hax)
  · exact riemannLiouvilleIntegrable_of_le (le_of_not_gt hax) _

/-- If $u \in L^1((t_0, T)) \cap C((t_0, T])$ and $\alpha < 2$, then $u$ is Riemann–Liouville
integrable of order $2 - \alpha$ anchored at $t_0$ at every $t \in (t_0, T]$. -/
theorem riemannLiouvilleIntegrable_two_sub_of_continuousOn_integrableOn
    {α t₀ T : ℝ} {u : ℝ → ℝ} (hα2 : α < 2) (hu_int : IntegrableOn u (Ioo t₀ T) volume)
    (hu_cont : ContinuousOn u (Ioc t₀ T)) :
    ∀ t ∈ Ioc t₀ T, RiemannLiouvilleIntegrable (2 - α) t₀ u t :=
  rlIntegrable_of_cont_int (sub_pos.mpr hα2) hu_int hu_cont

/-- Fubini inversion for $h \in L^1((t_0, T))$ when $1 < \alpha < 2$: for all $x \in (t_0, T)$,
$$({}_{t_0} J^{\alpha - 1} ({}_{t_0} J^{2 - \alpha} h))(x) = \int_{(t_0, x)} h(s)\,\mathrm{d}s.$$ -/
theorem riemannLiouvilleIntegral_sub_one_two_sub {α t₀ T x : ℝ} {h : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hh : IntegrableOn h (Ioo t₀ T) volume) (hx : x ∈ Ioo t₀ T) :
    riemannLiouvilleIntegral (α - 1) t₀ (riemannLiouvilleIntegral (2 - α) t₀ h) x =
      ∫ s in Ioo t₀ x, h s := by
  have hh_x := hh.mono_set (Ioo_subset_Ioo_right hx.2.le)
  let μ : Measure ℝ := volume.restrict (Ioo t₀ x)
  let g : ℝ → ℝ := hh_x.aestronglyMeasurable.mk h
  have hhg_ae : h =ᵐ[μ] g := hh_x.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hh_x.congr hhg_ae
  have hG1 : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα2)
  let ker : ℝ → ℝ → ℝ := fun s t ↦ ((x - t) ^ (α - 2) / Real.Gamma (α - 1)) * (t - s) ^ (1 - α)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ (ker p.1 p.2 / Real.Gamma (2 - α)) * g p.1
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (Measurable.indicator ((((((measurable_const.sub measurable_snd).pow_const _).div_const _).mul
      ((measurable_snd.sub measurable_fst).pow_const _)).div_const _).mul
        (hh_x.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_fst))
      (isOpen_lt continuous_fst continuous_snd).measurableSet).aestronglyMeasurable
  have hF_slice : ∀ s ∈ Ioo t₀ x, ∀ t ∈ Ioo t₀ x, F (s, t) =
      (Ioo s x).indicator (fun t ↦ (g s / Real.Gamma (2 - α)) * ker s t) t := fun s _ t ht ↦ by
    dsimp only [F, ker]
    by_cases hst : s < t
    · rw [indicator_of_mem (show (s, t) ∈ S from hst),
        indicator_of_mem (show t ∈ Ioo s x from ⟨hst, ht.2⟩)]; ring
    · rw [indicator_of_notMem (show (s, t) ∉ S from hst),
        indicator_of_notMem (show t ∉ Ioo s x from fun hm ↦ hst hm.1)]
  have hker_int : ∀ s : ℝ, IntegrableOn (ker s) (Ioo s x) volume := fun s ↦ by
    have hrl := rlIntegrable_sub_rpow (by linarith : 0 < α - 1)
      (by linarith : -1 < 1 - α) s x
    rw [riemannLiouvilleIntegrable_iff] at hrl
    simpa only [ker, smul_eq_mul, show (α - 1) - 1 = α - 2 by ring] using hrl
  have hker_val : ∀ s ∈ Ioo t₀ x, ∫ t in Ioo s x, ker s t = Real.Gamma (2 - α) := fun s hs ↦ by
    have hpow := riemannLiouvilleIntegral_sub_rpow (by linarith : 0 < α - 1)
      (by linarith : -1 < 1 - α) hs.2
    rw [riemannLiouvilleIntegral_def] at hpow
    simpa only [ker, smul_eq_mul, show (α - 1) - 1 = α - 2 by ring,
      show 1 - α + 1 = 2 - α by ring, show α - 1 + (1 - α) + 1 = 1 by ring,
      show α - 1 + (1 - α) = 0 by ring, zero_add, Real.Gamma_one, div_one, Real.rpow_zero,
      mul_one] using hpow
  have hF_int : IntegrableOn F (Ioo t₀ x ×ˢ Ioo t₀ x) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hF_meas]
    refine ⟨?_, hg_int.norm.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hint : Integrable ((Ioo s x).indicator fun t ↦ (g s / Real.Gamma (2 - α)) * ker s t) μ :=
        (integrable_indicator_iff measurableSet_Ioo).mpr (by
          rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
          exact (hker_int s).const_mul _)
      exact hint.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                           exact (hF_slice s hs t ht).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have heq_norm : ∫ t, ‖F (s, t)‖ ∂μ =
        ∫ t in Ioo s x, (|g s| / Real.Gamma (2 - α)) * ker s t := by
        conv_rhs => rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
          ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [hF_slice s hs t ht, norm_indicator_eq_indicator_norm]
        by_cases hst : t ∈ Ioo s x
        · rw [indicator_of_mem hst, indicator_of_mem hst, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos hG2, abs_of_nonneg (mul_nonneg
              (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hst.2).le _) hG1.le)
              (Real.rpow_nonneg (sub_pos.mpr hst.1).le _))]
        · simp only [indicator_of_notMem hst]
      rw [heq_norm, integral_const_mul, hker_val s hs, div_mul_cancel₀ _ hG2.ne', Real.norm_eq_abs]
  have hrhs_swap : ∫ s in Ioo t₀ x, ∫ t in Ioo t₀ x, F (s, t) = ∫ s in Ioo t₀ x, h s := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hF_slice s hs t ht,
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
        integral_const_mul, hker_val s hs, div_mul_cancel₀ _ hG2.ne']]
    exact integral_congr_ae hhg_ae.symm
  have hlhs_swap : riemannLiouvilleIntegral (α - 1) t₀ (riemannLiouvilleIntegral (2 - α) t₀ h) x =
      ∫ t in Ioo t₀ x, ∫ s in Ioo t₀ x, F (s, t) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsub : Ioo t₀ t ⊆ Ioo t₀ x := Ioo_subset_Ioo_right ht.2.le
    have hrl_eq : riemannLiouvilleIntegral (2 - α) t₀ h t =
        riemannLiouvilleIntegral (2 - α) t₀ g t := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      exact integral_congr_ae (by
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hhg_ae] with s hs; rw [hs])
    have hslice : ∫ s in Ioo t₀ x, F (s, t) =
        ∫ s in Ioo t₀ x, (Ioo t₀ t).indicator (fun s ↦
          ((x - t) ^ ((α - 1) - 1) / Real.Gamma (α - 1)) *
            (((t - s) ^ ((2 - α) - 1) / Real.Gamma (2 - α)) * g s)) s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [F, ker]
        by_cases hst : s < t
        · rw [indicator_of_mem (show (s, t) ∈ S from hst),
            indicator_of_mem (show s ∈ Ioo t₀ t from ⟨hs.1, hst⟩),
            show (α - 1) - 1 = α - 2 by ring, show (2 - α) - 1 = 1 - α by ring]; ring
        · rw [indicator_of_notMem (show (s, t) ∉ S from hst),
            indicator_of_notMem (show s ∉ Ioo t₀ t from fun hm ↦ hst hm.2)]
    rw [hrl_eq, hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub, integral_const_mul, riemannLiouvilleIntegral_def]
    congr 1
  calc riemannLiouvilleIntegral (α - 1) t₀ (riemannLiouvilleIntegral (2 - α) t₀ h) x
      = ∫ t in Ioo t₀ x, ∫ s in Ioo t₀ x, (fun z : ℝ × ℝ ↦ F z.swap) (t, s) := hlhs_swap
    _ = ∫ z in Ioo t₀ x ×ˢ Ioo t₀ x, F z.swap ∂(volume.prod volume) :=
        (setIntegral_prod _ hF_int.swap).symm
    _ = ∫ z in Ioo t₀ x ×ˢ Ioo t₀ x, F z ∂(volume.prod volume) := setIntegral_prod_swap _ _ F
    _ = ∫ s in Ioo t₀ x, ∫ t in Ioo t₀ x, F (s, t) := setIntegral_prod F hF_int
    _ = ∫ s in Ioo t₀ x, h s := hrhs_swap

/-- Image of the homogeneous Riemann–Liouville kernel terms under ${}_{t_0} J^{2 - \alpha}$ for
$1 < \alpha < 2$ and $t > t_0$. -/
theorem riemannLiouvilleIntegral_two_sub_homogeneous {α t₀ c₀ c₁ t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : t₀ < t) :
    riemannLiouvilleIntegral (2 - α) t₀
      (fun s ↦ c₀ * ((s - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((s - t₀) ^ (α - 2) / Real.Gamma (α - 1))) t = c₁ + c₀ * (t - t₀) := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have hG0 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hfun : (fun s ↦ c₀ * ((s - t₀) ^ (α - 1) / Real.Gamma α) +
      c₁ * ((s - t₀) ^ (α - 2) / Real.Gamma (α - 1))) =
      (c₀ / Real.Gamma α) • (fun s ↦ (s - t₀) ^ (α - 1)) +
        (c₁ / Real.Gamma (α - 1)) • (fun s ↦ (s - t₀) ^ (α - 2)) := by
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, riemannLiouvilleIntegral_add
      ((rlIntegrable_sub_rpow h2α (by linarith : -1 < α - 1) t₀ t).smul _)
      ((rlIntegrable_sub_rpow h2α (by linarith : -1 < α - 2) t₀ t).smul _),
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul,
    riemannLiouvilleIntegral_sub_rpow h2α (by linarith) ht,
    riemannLiouvilleIntegral_sub_rpow h2α (by linarith) ht]
  simp only [smul_eq_mul]
  rw [show (α - 1) + 1 = α by ring, show (2 - α) + (α - 1) + 1 = 2 by ring,
    show (2 - α) + (α - 1) = 1 by ring, show (α - 2) + 1 = α - 1 by ring,
    show (2 - α) + (α - 2) + 1 = 1 by ring, show (2 - α) + (α - 2) = 0 by ring,
    gamma_two_eq, Real.Gamma_one, div_one, div_one, Real.rpow_one, Real.rpow_zero, mul_one,
    ← mul_assoc, div_mul_cancel₀ _ hG0.ne', div_mul_cancel₀ _ hG1.ne']; ring

private lemma volterra_rl_eq_two_sub {α t₀ T c₀ c₁ : ℝ} {u v : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T) (hv : ContinuousOn v (Icc t₀ T))
    (heq : ∀ t ∈ Ioc t₀ T,
      u t = c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α t₀ v t) :
    ∀ t ∈ Ioc t₀ T, riemannLiouvilleIntegral (2 - α) t₀ u t =
      c₁ + c₀ * (t - t₀) + riemannLiouvilleIntegral (2 : ℝ) t₀ v t := fun t ht ↦ by
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  have heq_f : (fun s ↦ c₀ * ((s - t₀) ^ (α - 1) / Real.Gamma α) +
      c₁ * ((s - t₀) ^ (α - 2) / Real.Gamma (α - 1))) =
      (c₀ / Real.Gamma α) • (fun s ↦ (s - t₀) ^ (α - 1)) +
        (c₁ / Real.Gamma (α - 1)) • (fun s ↦ (s - t₀) ^ (α - 2)) := by
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hint_hom : RiemannLiouvilleIntegrable (2 - α) t₀
      (fun s ↦ c₀ * ((s - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((s - t₀) ^ (α - 2) / Real.Gamma (α - 1))) t := by
    rw [heq_f]
    exact ((rlIntegrable_sub_rpow h2α (by linarith : -1 < α - 1) t₀ t).smul _).add
      ((rlIntegrable_sub_rpow h2α (by linarith : -1 < α - 2) t₀ t).smul _)
  have hint_v := ((continuousOn_riemannLiouvilleIntegral (by linarith : 0 < α) ht₀T.le hv).mono
    (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable h2α
  rw [riemannLiouvilleIntegral_congr (fun s hs ↦ heq s ⟨hs.1, hs.2.le.trans ht.2⟩)]
  change riemannLiouvilleIntegral (2 - α) t₀
      ((fun s ↦ c₀ * ((s - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((s - t₀) ^ (α - 2) / Real.Gamma (α - 1))) + riemannLiouvilleIntegral α t₀ v) t = _
  rw [riemannLiouvilleIntegral_add hint_hom hint_v,
    riemannLiouvilleIntegral_two_sub_homogeneous hα1 hα2 ht.1,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral h2α (by linarith : 0 < α) hv ⟨ht.1.le, ht.2⟩,
    show (2 - α) + α = 2 by ring]

private lemma rl_two_eq_one_one {t₀ T t : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc t₀ T)) (ht : t ∈ Icc t₀ T) :
    riemannLiouvilleIntegral (2 : ℝ) t₀ v t =
      riemannLiouvilleIntegral 1 t₀ (riemannLiouvilleIntegral 1 t₀ v) t := by
  rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos one_pos hv ht]; norm_num

private lemma hasDerivAt_rl1 {t₀ T x : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc t₀ T)) (hx : x ∈ Ioo t₀ T) :
    HasDerivAt (riemannLiouvilleIntegral 1 t₀ v) (v x) x := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hv.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hv.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_rl2 {t₀ T x : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc t₀ T)) (hx : x ∈ Ioo t₀ T) :
    HasDerivAt (riemannLiouvilleIntegral (2 : ℝ) t₀ v) (riemannLiouvilleIntegral 1 t₀ v x) x := by
  have hv1 := continuousOn_riemannLiouvilleIntegral one_pos (hx.1.le.trans hx.2.le) hv
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hv1.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hv1.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hv1.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [rl_two_eq_one_one hv (Ioo_subset_Icc_self hy), riemannLiouvilleIntegral_one,
    intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]

private lemma contDiffOn_rl2 {t₀ T : ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (Icc t₀ T)) :
    ContDiffOn ℝ 2 (riemannLiouvilleIntegral (2 : ℝ) t₀ v) (Ioo t₀ T) := by
  have hcd1 : ContDiffOn ℝ 1 (riemannLiouvilleIntegral 1 t₀ v) (Ioo t₀ T) :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
      ⟨fun x hx ↦ (hasDerivAt_rl1 hv hx).differentiableAt.differentiableWithinAt,
       fun h ↦ by simp at h,
       (contDiffOn_zero.mpr (hv.mono Ioo_subset_Icc_self)).congr fun x hx ↦
         (hasDerivAt_rl1 hv hx).deriv⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr
    ⟨fun x hx ↦ (hasDerivAt_rl2 hv hx).differentiableAt.differentiableWithinAt,
     fun h ↦ by simp at h, hcd1.congr fun x hx ↦ (hasDerivAt_rl2 hv hx).deriv⟩

/-- Automatic $C^2$ regularity of ${}_{t_0} J^{2 - \alpha} u$ on $(t_0, T)$ whenever $u$ satisfies
the Volterra integral equation on $(t_0, T]$ with continuous $v \in C([t_0, T])$. -/
theorem contDiffOn_riemannLiouvilleIntegral_two_sub_of_volterra
    {α t₀ T c₀ c₁ : ℝ} {u v : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T) (hv : ContinuousOn v (Icc t₀ T))
    (heq : ∀ t ∈ Ioc t₀ T,
      u t = c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α t₀ v t) :
    ContDiffOn ℝ 2 (riemannLiouvilleIntegral (2 - α) t₀ u) (Ioo t₀ T) :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn.add
    (contDiffOn_rl2 hv)).congr fun t ht ↦
      volterra_rl_eq_two_sub hα1 hα2 ht₀T hv heq t (Ioo_subset_Ioc_self ht)

private lemma iteratedDeriv_two_affine_add_rl2 {t₀ T c₀ c₁ t : ℝ} {f v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc t₀ T)) (ht : t ∈ Ioo t₀ T)
    (hev : f =ᶠ[𝓝 t] fun s ↦ c₁ + c₀ * (s - t₀) + riemannLiouvilleIntegral (2 : ℝ) t₀ v s) :
    iteratedDeriv 2 f t = v t := by
  have hd1 : deriv f =ᶠ[𝓝 t] fun s ↦ c₀ + riemannLiouvilleIntegral 1 t₀ v s := by
    refine hev.deriv.trans ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have haff : HasDerivAt (fun y : ℝ ↦ c₁ + c₀ * (y - t₀)) c₀ s := by
      simpa using (((hasDerivAt_id' s).sub_const t₀).const_mul c₀).const_add c₁
    exact (haff.add (hasDerivAt_rl2 hv hs)).deriv
  have haff0 : HasDerivAt (fun s : ℝ ↦ c₀ + riemannLiouvilleIntegral 1 t₀ v s) (v t) t := by
    convert (hasDerivAt_const t c₀).add (hasDerivAt_rl1 hv ht) using 1
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, haff0.deriv]

private lemma eq_zero_on_Ioc_of_setIntegral_eq_zero {t₀ T : ℝ} {h : ℝ → ℝ}
    (ht₀T : t₀ < T) (hh_int : IntegrableOn h (Ioo t₀ T) volume)
    (hh_cont : ContinuousOn h (Ioc t₀ T))
    (hint0 : ∀ x ∈ Ioo t₀ T, ∫ s in Ioo t₀ x, h s = 0) : ∀ x ∈ Ioc t₀ T, h x = 0 := by
  have hIoo : EqOn h 0 (Ioo t₀ T) := fun x hx ↦ by
    let m : ℝ := (t₀ + x) / 2
    have hm_lo : t₀ < m := by dsimp [m]; linarith [hx.1]
    have hm_hi : m < x := by dsimp [m]; linarith [hx.1]
    have hcont_m : ContinuousOn h (Icc m T) := hh_cont.mono fun s hs ↦ ⟨hm_lo.trans_le hs.1, hs.2⟩
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      ((hcont_m.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hm_hi.le)
      ((hcont_m.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hm_hi, hx.2⟩)
      (hcont_m.continuousAt (Icc_mem_nhds hm_hi hx.2))
    have hev : (fun y ↦ ∫ s in m..y, h s) =ᶠ[𝓝 x] fun _ ↦ -(∫ s in Ioo t₀ m, h s) := by
      filter_upwards [Ioo_mem_nhds hm_hi hx.2] with y hy
      have hsplit : ∫ s in Ioo t₀ y, h s = (∫ s in Ioo t₀ m, h s) + ∫ s in Ioo m y, h s := by
        rw [(Ioo_union_Ico_eq_Ioo hm_lo hy.1.le).symm,
          setIntegral_union (disjoint_left.mpr fun s (hs1 : s ∈ Ioo t₀ m) (hs2 : s ∈ Ico m y) ↦
              not_lt_of_ge hs2.1 hs1.2)
            measurableSet_Ico (hh_int.mono_set (Ioo_subset_Ioo_right (hm_hi.le.trans hx.2.le)))
            (hh_int.mono_set (Ico_subset_Ioo_left hm_lo |>.trans
              (Ioo_subset_Ioo_right hy.2.le))),
          integral_Ico_eq_integral_Ioo]
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
      linarith [hint0 y ⟨hm_lo.trans hy.1, hy.2⟩]
    exact (hderiv.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const x _)
  exact hIoo.of_subset_closure hh_cont continuousOn_const Ioo_subset_Ioc_self
    (by rw [closure_Ioo ht₀T.ne]; exact Ioc_subset_Icc_self)

private lemma eq_add_riemannLiouvilleIntegral_one_of_tendsto_nhdsGT {t₀ T c : ℝ} {f g : ℝ → ℝ}
    (ht₀T : t₀ < T) (hf_cont : ContinuousOn f (Ioo t₀ T))
    (hf_diff : DifferentiableOn ℝ f (Ioo t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hf_deriv : ∀ s ∈ Ioo t₀ T, deriv f s = g s) (hf0 : Tendsto f (𝓝[>] t₀) (𝓝 c)) :
    ∀ t ∈ Ioo t₀ T, f t = c + riemannLiouvilleIntegral 1 t₀ g t := fun t ht ↦ by
  have hev : (fun ε ↦ f t - f ε) =ᶠ[𝓝[>] t₀]
      fun ε ↦ riemannLiouvilleIntegral 1 t₀ g t - riemannLiouvilleIntegral 1 t₀ g ε := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
    have hsub : Icc ε t ⊆ Ioo t₀ T := fun s hs ↦ ⟨hε.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    have hint_g : IntervalIntegrable g volume ε t :=
      (hg_cont.mono (hsub.trans Ioo_subset_Icc_self)).intervalIntegrable_of_Icc hε.2.le
    have hεt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le (hf_cont.mono hsub)
      (fun s hs ↦ by
        have hs' := hsub (Ioo_subset_Icc_self hs); rw [← hf_deriv s hs']
        exact ((hf_diff s hs').differentiableAt (Ioo_mem_nhds hs'.1 hs'.2)).hasDerivAt) hint_g
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Icc_subset_Icc_right (hε.2.le.trans ht.2.le))).intervalIntegrable_of_Icc
        hε.1.le) hint_g
    rw [intervalIntegral.integral_of_le hε.1.le, integral_Ioc_eq_integral_Ioo,
      ← riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo, ← riemannLiouvilleIntegral_one] at hadd
    linarith
  linarith [tendsto_nhds_unique ((tendsto_const_nhds.sub hf0).congr' hev)
    (tendsto_const_nhds.sub (tendsto_riemannLiouvilleIntegral_nhdsGT_left one_pos ht₀T hg_cont))]

/-- **Canonical Riemann–Liouville equivalence for $\alpha \in (1, 2)$**. -/
theorem rlDerivOrder_two_iff_riemannLiouvilleIntegral {α t₀ T c₀ c₁ : ℝ} {u v : ℝ → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T) (hu_int : IntegrableOn u (Ioo t₀ T) volume)
    (hu_cont : ContinuousOn u (Ioc t₀ T))
    (hw_cd : ContDiffOn ℝ 2 (riemannLiouvilleIntegral (2 - α) t₀ u) (Ioo t₀ T))
    (hv : ContinuousOn v (Icc t₀ T)) :
    ((∀ t ∈ Ioo t₀ T, riemannLiouvilleDerivOrder 2 α t₀ u t = v t) ∧
      Tendsto (riemannLiouvilleIntegral (2 - α) t₀ u) (𝓝[>] t₀) (𝓝 c₁) ∧
      Tendsto (deriv (riemannLiouvilleIntegral (2 - α) t₀ u)) (𝓝[>] t₀) (𝓝 c₀)) ↔
    (∀ t ∈ Ioc t₀ T,
      u t = c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α t₀ v t) := by
  let w : ℝ → ℝ := riemannLiouvilleIntegral (2 - α) t₀ u
  let u_rhs : ℝ → ℝ := fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
    c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α t₀ v t
  constructor
  · rintro ⟨hrl, hw0, hw1⟩
    obtain ⟨hw_diff, -, hw'_cd⟩ :=
      (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mp hw_cd
    have hderiv_w : ∀ t ∈ Ioo t₀ T, deriv w t = c₀ + riemannLiouvilleIntegral 1 t₀ v t :=
      eq_add_riemannLiouvilleIntegral_one_of_tendsto_nhdsGT ht₀T hw'_cd.continuousOn
        (hw'_cd.differentiableOn (by norm_num)) hv (fun s hs ↦ by
          have h := hrl s hs; rwa [riemannLiouvilleDerivOrder_def, Nat.cast_ofNat,
            iteratedDeriv_succ, iteratedDeriv_one] at h) hw1
    have hw_aff : ∀ t ∈ Ioo t₀ T,
        w t = c₁ + c₀ * (t - t₀) + riemannLiouvilleIntegral (2 : ℝ) t₀ v t := fun t ht ↦ by
      have hw_add : w t = c₁ + riemannLiouvilleIntegral 1 t₀
          ((fun _ ↦ c₀) + riemannLiouvilleIntegral 1 t₀ v) t :=
        eq_add_riemannLiouvilleIntegral_one_of_tendsto_nhdsGT ht₀T hw_diff.continuousOn hw_diff
          (continuousOn_const.add (continuousOn_riemannLiouvilleIntegral one_pos ht₀T.le hv))
          hderiv_w hw0 t ht
      have hadd := riemannLiouvilleIntegral_add
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c₀) (Icc t₀ t)).riemannLiouvilleIntegrable
          one_pos)
        (((continuousOn_riemannLiouvilleIntegral one_pos ht₀T.le hv).mono
          (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable one_pos)
      rw [riemannLiouvilleIntegral_const one_pos ht.1.le c₀, Real.rpow_one,
        show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq, div_one, smul_eq_mul,
        mul_comm (t - t₀), ← rl_two_eq_one_one hv (Ioo_subset_Icc_self ht)] at hadd
      rw [hw_add, hadd]; ring
    have hrp_int : ∀ p : ℝ, -1 < p → IntegrableOn (fun t ↦ (t - t₀) ^ p) (Ioo t₀ T) volume :=
      fun _ hp ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀T.le).mp (by
        simpa using (intervalIntegral.intervalIntegrable_rpow' hp
          (a := 0) (b := T - t₀)).comp_sub_right t₀)
    have hu_rhs_int : IntegrableOn u_rhs (Ioo t₀ T) volume :=
      ((((hrp_int _ (by linarith)).div_const _).const_mul _).add
        (((hrp_int _ (by linarith)).div_const _).const_mul _)).add
        ((continuousOn_riemannLiouvilleIntegral (by linarith : 0 < α)
          ht₀T.le hv).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hne0 : ∀ t ∈ Ioc t₀ T, t - t₀ ≠ 0 := fun t ht ↦ (sub_pos.mpr ht.1).ne'
    have hu_rhs_cont : ContinuousOn u_rhs (Ioc t₀ T) :=
      ((continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).rpow_const
        fun t ht ↦ Or.inl (hne0 t ht)).div_const _)).add
        (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).rpow_const
          fun t ht ↦ Or.inl (hne0 t ht)).div_const _))).add
        ((continuousOn_riemannLiouvilleIntegral (by linarith : 0 < α) ht₀T.le hv).mono
          Ioc_subset_Icc_self)
    have hint0 : ∀ x ∈ Ioo t₀ T, ∫ s in Ioo t₀ x, (u - u_rhs) s = 0 := fun x hx ↦ by
      rw [← riemannLiouvilleIntegral_sub_one_two_sub hα1 hα2 (hu_int.sub hu_rhs_int) hx]
      have hcongr : riemannLiouvilleIntegral (α - 1) t₀
          (riemannLiouvilleIntegral (2 - α) t₀ (u - u_rhs)) x =
          riemannLiouvilleIntegral (α - 1) t₀ 0 x := riemannLiouvilleIntegral_congr fun t ht ↦ by
        have ht' : t ∈ Ioo t₀ T := ⟨ht.1, ht.2.trans hx.2⟩
        rw [riemannLiouvilleIntegral_sub
          (riemannLiouvilleIntegrable_two_sub_of_continuousOn_integrableOn hα2 hu_int hu_cont t
            (Ioo_subset_Ioc_self ht'))
          (riemannLiouvilleIntegrable_two_sub_of_continuousOn_integrableOn hα2 hu_rhs_int
            hu_rhs_cont t (Ioo_subset_Ioc_self ht'))]
        change w t - riemannLiouvilleIntegral (2 - α) t₀ u_rhs t = 0
        rw [hw_aff t ht', volterra_rl_eq_two_sub hα1 hα2 ht₀T hv (fun _ _ ↦ rfl) t
            (Ioo_subset_Ioc_self ht'), sub_self]
      rw [hcongr, riemannLiouvilleIntegral_zero]
    exact fun t ht ↦ sub_eq_zero.mp (eq_zero_on_Ioc_of_setIntegral_eq_zero ht₀T
      (hu_int.sub hu_rhs_int) (hu_cont.sub hu_rhs_cont) hint0 t ht)
  · intro heq
    have hw_eq : ∀ t ∈ Ioo t₀ T, w t =
      c₁ + c₀ * (t - t₀) + riemannLiouvilleIntegral (2 : ℝ) t₀ v t :=
      fun t ht ↦ volterra_rl_eq_two_sub hα1 hα2 ht₀T hv heq t (Ioo_subset_Ioc_self ht)
    have hev : ∀ t ∈ Ioo t₀ T,
        w =ᶠ[𝓝 t] fun s ↦ c₁ + c₀ * (s - t₀) + riemannLiouvilleIntegral (2 : ℝ) t₀ v s :=
      fun t ht ↦ Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo t₀ T, Ioo_mem_nhds ht.1 ht.2, hw_eq⟩
    refine ⟨fun t ht ↦ by
        rw [riemannLiouvilleDerivOrder_def, Nat.cast_ofNat]
        exact iteratedDeriv_two_affine_add_rl2 hv ht (hev t ht), ?_, ?_⟩
    · have hlin : Tendsto (fun t ↦ t - t₀) (𝓝[>] t₀) (𝓝 0) := by
        simpa only [Pi.sub_def, id_eq, sub_self] using ((continuous_id.sub
          (continuous_const : Continuous fun _ : ℝ ↦ t₀)).tendsto t₀).mono_left
          (nhdsWithin_le_nhds (s := Ioi t₀))
      have htend := ((tendsto_const_nhds (x := c₁)).add
        ((tendsto_const_nhds (x := c₀)).mul hlin)).add
        (tendsto_riemannLiouvilleIntegral_nhdsGT_left two_pos ht₀T hv)
      rw [mul_zero, add_zero, add_zero] at htend
      exact htend.congr' (by filter_upwards [Ioo_mem_nhdsGT ht₀T] with t ht using (hw_eq t ht).symm)
    · have htend := (tendsto_const_nhds (x := c₀)).add
        (tendsto_riemannLiouvilleIntegral_nhdsGT_left one_pos ht₀T hv)
      rw [add_zero] at htend
      refine htend.congr' (by filter_upwards [Ioo_mem_nhdsGT ht₀T] with t ht
                              have haff : HasDerivAt (fun s : ℝ ↦ c₁ + c₀ * (s - t₀)) c₀ t := by
                                simpa using
                                  ((hasDerivAt_id' t).sub_const t₀).const_mul c₀ |>.const_add c₁
                              exact ((haff.add (hasDerivAt_rl2 hv ht)).congr_of_eventuallyEq
                                (hev t ht)).deriv.symm)

/-- Exact differential-inclusion to Volterra-integral-inclusion equivalence for $\alpha \in (1, 2)$
on $(t_0, T]$, mirroring `caputo_diff_inclusion_iff_integral_inclusion`. -/
theorem rl_diff_inclusion_iff_integral_inclusion {α t₀ T c₀ c₁ : ℝ} {u : ℝ → ℝ}
    {F : ℝ → ℝ → Set ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ht₀T : t₀ < T)
    (hu_int : IntegrableOn u (Ioo t₀ T) volume) (hu_cont : ContinuousOn u (Ioc t₀ T))
    (hw_cd : ContDiffOn ℝ 2 (riemannLiouvilleIntegral (2 - α) t₀ u) (Ioo t₀ T))
    (hl₀ : ∃ l₀ : ℝ, Tendsto (riemannLiouvilleDerivOrder 2 α t₀ u) (𝓝[>] t₀) (𝓝 l₀))
    (hl₁ : ∃ l₁ : ℝ, Tendsto (riemannLiouvilleDerivOrder 2 α t₀ u) (𝓝[<] T) (𝓝 l₁)) :
    ((∀ t ∈ Ioo t₀ T, riemannLiouvilleDerivOrder 2 α t₀ u t ∈ F t (u t)) ∧
      Tendsto (riemannLiouvilleIntegral (2 - α) t₀ u) (𝓝[>] t₀) (𝓝 c₁) ∧
      Tendsto (deriv (riemannLiouvilleIntegral (2 - α) t₀ u)) (𝓝[>] t₀) (𝓝 c₀)) ↔
    (∃ v : ℝ → ℝ, ContinuousOn v (Icc t₀ T) ∧ (∀ s ∈ Ioo t₀ T, v s ∈ F s (u s)) ∧
      ∀ t ∈ Ioc t₀ T,
        u t = c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
          c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + riemannLiouvilleIntegral α t₀ v t) := by
  constructor
  · rintro ⟨hmem, hw0, hw1⟩
    obtain ⟨l₀, hl₀⟩ := hl₀; obtain ⟨l₁, hl₁⟩ := hl₁
    let f : ℝ → ℝ := riemannLiouvilleDerivOrder 2 α t₀ u
    let v : ℝ → ℝ := fun t ↦ if t = t₀ then l₀ else if t = T then l₁ else f t
    have hf_cont : ContinuousOn f (Ioo t₀ T) := by
      have hc := (hw_cd.continuousOn_iteratedDerivWithin (m := 2) le_rfl
        isOpen_Ioo.uniqueDiffOn).congr
        fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          (hw_cd.contDiffAt (Ioo_mem_nhds ht.1 ht.2)) ht).symm
      exact hc.congr fun t _ ↦ by simp only [f, riemannLiouvilleDerivOrder_def, Nat.cast_ofNat]
    have hv_eq : EqOn v f (Ioo t₀ T) := fun t ht ↦ by
      dsimp only [v]
      split_ifs with h1 h2
      · exact (ht.1.ne' h1).elim
      · exact (ht.2.ne h2).elim
      · rfl
    have hv_cont : ContinuousOn v (Icc t₀ T) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_lo
      · have hv0 : v t₀ = l₀ := by
          dsimp only [v]; split_ifs with h <;> first | rfl | exact (h rfl).elim
        have hI : insert t₀ (Ioi t₀) = Ici t₀ := by ext x; simp [le_iff_lt_or_eq]
        rw [ContinuousWithinAt, hv0]
        exact ((tendsto_pure_left.mpr (by rw [hv0]; exact pure_le_nhds l₀)).sup
          (hl₀.congr' (by filter_upwards [Ioo_mem_nhdsGT ht₀T] with s hs using
            (hv_eq hs).symm))).mono_left
          ((nhdsWithin_mono t₀ Icc_subset_Ici_self).trans_eq (by rw [← hI, nhdsWithin_insert]))
      · rcases eq_or_lt_of_le ht.2 with htT | ht_hi
        · have hvT : v T = l₁ := by
            dsimp only [v]; split_ifs with h1 h2 <;>
              first | rfl | exact (ht₀T.ne' h1).elim | exact (h2 rfl).elim
          have hI : insert T (Iio T) = Iic T := by ext x; simp [le_iff_lt_or_eq]
          rw [ContinuousWithinAt, htT, hvT]
          exact ((tendsto_pure_left.mpr (by rw [hvT]; exact pure_le_nhds l₁)).sup
            (hl₁.congr' (by filter_upwards [Ioo_mem_nhdsLT ht₀T] with s hs using
              (hv_eq hs).symm))).mono_left
            ((nhdsWithin_mono T Icc_subset_Iic_self).trans_eq (by rw [← hI, nhdsWithin_insert]))
        · exact (((hf_cont t ⟨ht_lo, ht_hi⟩).continuousAt (Ioo_mem_nhds ht_lo ht_hi)).congr
            (Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Ioo t₀ T, Ioo_mem_nhds ht_lo ht_hi, hv_eq.symm⟩)).continuousWithinAt
    refine ⟨v, hv_cont, fun s hs ↦ by rw [hv_eq hs]; exact hmem s hs,
      (rlDerivOrder_two_iff_riemannLiouvilleIntegral hα1 hα2 ht₀T hu_int hu_cont hw_cd hv_cont).mp
        ⟨fun t ht ↦ (hv_eq ht).symm, hw0, hw1⟩⟩
  · rintro ⟨v, hv_cont, hv_mem, heq⟩
    obtain ⟨hrl, hw0, hw1⟩ :=
      (rlDerivOrder_two_iff_riemannLiouvilleIntegral hα1 hα2 ht₀T hu_int hu_cont hw_cd
        hv_cont).mpr heq
    exact ⟨fun t ht ↦ by rw [hrl t ht]; exact hv_mem t ht, hw0, hw1⟩

/-! ### Classical Boundary Case $\alpha = 2$ -/

/-- At $\alpha = 2$, the Riemann–Liouville homogeneous kernel term equals $c_1 + c_0 (t - t_0)$. -/
theorem rlHomogeneous_two_eq (t₀ c₀ c₁ t : ℝ) :
    c₀ * ((t - t₀) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
      c₁ * ((t - t₀) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) = c₁ + c₀ * (t - t₀) := by
  rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    gamma_two_eq, Real.Gamma_one, Real.rpow_one, Real.rpow_zero]; ring

/-- Classical boundary equivalence at $\alpha = 2$ (`New_Arxiv_Version.tex:930`). -/
theorem secondDeriv_iff_riemannLiouvilleIntegral_two {t₀ T c₀ c₁ : ℝ} {u v : ℝ → ℝ}
    (ht₀T : t₀ < T) (hu : ContDiffOn ℝ 2 u (Icc t₀ T)) (hv : ContinuousOn v (Icc t₀ T)) :
    ((∀ t ∈ Ioo t₀ T, iteratedDeriv 2 u t = v t) ∧
      u t₀ = c₁ ∧ derivWithin u (Icc t₀ T) t₀ = c₀) ↔
    (∀ t ∈ Icc t₀ T,
      u t = c₀ * ((t - t₀) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
        c₁ * ((t - t₀) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) +
          riemannLiouvilleIntegral 2 t₀ v t) := by
  have hu' : ContDiffOn ℝ 1 (derivWithin u (Icc t₀ T)) (Icc t₀ T) :=
    hu.derivWithin (uniqueDiffOn_Icc ht₀T) (by norm_num)
  have hdw_Ioo : ∀ s ∈ Ioo t₀ T, derivWithin u (Icc t₀ T) s = deriv u s :=
    fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  constructor
  · rintro ⟨h2, hu0, hu1⟩ t ht
    rw [rlHomogeneous_two_eq]
    have hdu_eq : ∀ s ∈ Icc t₀ T,
        derivWithin u (Icc t₀ T) s = c₀ + riemannLiouvilleIntegral 1 t₀ v s := fun s hs ↦ by
      have hder : ∀ r ∈ Ioo t₀ s, HasDerivAt (derivWithin u (Icc t₀ T)) (v r) r := fun r hr ↦ by
        have hr' : r ∈ Ioo t₀ T := ⟨hr.1, hr.2.trans_le hs.2⟩
        have hev : derivWithin u (Icc t₀ T) =ᶠ[𝓝 r] deriv u :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo t₀ T, Ioo_mem_nhds hr'.1 hr'.2, hdw_Ioo⟩
        rw [← h2 r hr', iteratedDeriv_succ, iteratedDeriv_one, ← hev.deriv_eq]
        exact ((hu'.differentiableOn (by norm_num) r
          (Ioo_subset_Icc_self hr')).differentiableAt (Icc_mem_nhds hr'.1 hr'.2)).hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hu'.continuousOn.mono (Icc_subset_Icc_right hs.2)) hder
        ((hv.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
      rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo,
        ← riemannLiouvilleIntegral_one] at hftc
      linarith
    have hv1_int : IntervalIntegrable (riemannLiouvilleIntegral 1 t₀ v) volume t₀ t :=
      ((continuousOn_riemannLiouvilleIntegral one_pos ht₀T.le hv).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hs' : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hda := ((hu.differentiableOn (by norm_num) s
          (Ioo_subset_Icc_self hs')).differentiableAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt
        rwa [← hdw_Ioo s hs', hdu_eq s (Ioo_subset_Icc_self hs')] at hda)
      (intervalIntegrable_const.add hv1_int)
    rw [intervalIntegral.integral_add intervalIntegrable_const hv1_int,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀),
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← riemannLiouvilleIntegral_one, ← rl_two_eq_one_one hv ht] at hftc2
    linarith
  · intro heq
    have hev : ∀ t ∈ Ioo t₀ T,
        u =ᶠ[𝓝 t] fun s ↦ c₁ + c₀ * (s - t₀) + riemannLiouvilleIntegral (2 : ℝ) t₀ v s :=
      fun t ht ↦ by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
                    rw [heq s hs, rlHomogeneous_two_eq]
    have hderiv_Ioo : ∀ t ∈ Ioo t₀ T,
        derivWithin u (Icc t₀ T) t = c₀ + riemannLiouvilleIntegral 1 t₀ v t := fun t ht ↦ by
      have haff : HasDerivAt (fun s : ℝ ↦ c₁ + c₀ * (s - t₀)) c₀ t := by
        simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul c₀ |>.const_add c₁
      rw [hdw_Ioo t ht]
      exact ((haff.add (hasDerivAt_rl2 hv ht)).congr_of_eventuallyEq (hev t ht)).deriv
    have hderiv_Icc := EqOn.of_subset_closure hderiv_Ioo hu'.continuousOn
      (continuousOn_const.add (continuousOn_riemannLiouvilleIntegral one_pos ht₀T.le hv))
      Ioo_subset_Icc_self (by rw [closure_Ioo ht₀T.ne])
    refine ⟨fun t ht ↦ iteratedDeriv_two_affine_add_rl2 hv ht (hev t ht),
      by have h0 := heq t₀ (left_mem_Icc.mpr ht₀T.le)
         rw [rlHomogeneous_two_eq, riemannLiouvilleIntegral_same] at h0; linarith,
      by simpa [riemannLiouvilleIntegral_same] using hderiv_Icc (left_mem_Icc.mpr ht₀T.le)⟩

/-- Classical boundary equivalence at $\alpha = 2$ between $u''(t) \in F(t, u(t))$ and the
continuous-selection Volterra integral inclusion on $[t_0, T]$. -/
theorem secondDeriv_diff_inclusion_iff_integral_inclusion {t₀ T c₀ c₁ : ℝ} {u : ℝ → ℝ}
    {F : ℝ → ℝ → Set ℝ} (ht₀T : t₀ < T) (hu : ContDiffOn ℝ 2 u (Icc t₀ T)) :
    ((∀ t ∈ Ioo t₀ T, iteratedDeriv 2 u t ∈ F t (u t)) ∧
      u t₀ = c₁ ∧ derivWithin u (Icc t₀ T) t₀ = c₀) ↔
    (∃ v : ℝ → ℝ, ContinuousOn v (Icc t₀ T) ∧ (∀ s ∈ Ioo t₀ T, v s ∈ F s (u s)) ∧
      ∀ t ∈ Icc t₀ T,
        u t = c₀ * ((t - t₀) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
          c₁ * ((t - t₀) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) +
            riemannLiouvilleIntegral 2 t₀ v t) := by
  constructor
  · rintro ⟨hmem, hu0, hu1⟩
    let v : ℝ → ℝ := iteratedDerivWithin 2 u (Icc t₀ T)
    have hv_cont := hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc ht₀T)
    have hv_eq : ∀ t ∈ Ioo t₀ T, iteratedDeriv 2 u t = v t := fun t ht ↦
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht₀T)
        ((hu.contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le le_rfl) (Ioo_subset_Icc_self ht)).symm
    exact ⟨v, hv_cont, fun s hs ↦ by rw [← hv_eq s hs]; exact hmem s hs,
      (secondDeriv_iff_riemannLiouvilleIntegral_two ht₀T hu hv_cont).mp ⟨hv_eq, hu0, hu1⟩⟩
  · rintro ⟨v, hv_cont, hv_mem, heq⟩
    obtain ⟨h2, hu0, hu1⟩ := (secondDeriv_iff_riemannLiouvilleIntegral_two ht₀T hu hv_cont).mpr heq
    exact ⟨fun t ht ↦ by rw [h2 t ht]; exact hv_mem t ht, hu0, hu1⟩

/-! ### Application of Theorem 3.7 to the RL Integral Operator -/

private lemma continuousOn_of_lipschitzOn {a b L : ℝ} {φ : ℝ → ℝ}
    (hL : 0 ≤ L) (hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |φ s - φ t| ≤ L * |s - t|) :
    ContinuousOn φ (Icc a b) :=
  Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ⟨ε / (L + 1), by positivity, fun s hs hst ↦ by
    rw [Real.dist_eq] at hst ⊢
    exact (hLip s hs t ht).trans_lt (by
      calc L * |s - t| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hst.le hL
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity))⟩

private lemma boundedVariationOn_of_lipschitzOn {a b L : ℝ} {φ : ℝ → ℝ}
    (hL : 0 ≤ L) (hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |φ s - φ t| ≤ L * |s - t|) :
    BoundedVariationOn φ (Icc a b) := by
  by_cases hab : a ≤ b
  · rw [BoundedVariationOn]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (L * (b - a))) ENNReal.ofReal_ne_top
      (by rw [eVariationOn]; refine iSup_le fun ⟨n, s, hs_mono, hs_mem⟩ ↦ ?_
          calc ∑ i ∈ Finset.range n, edist (φ (s (i + 1))) (φ (s i))
              ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * s (i + 1) - L * s i) :=
                Finset.sum_le_sum fun i _ ↦ by
                  have habs := hLip (s (i + 1)) (hs_mem (i + 1)) (s i) (hs_mem i)
                  rw [abs_of_nonneg (sub_nonneg.mpr (hs_mono (Nat.le_succ i)))] at habs
                  rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
            _ = ENNReal.ofReal (L * s n - L * s 0) := by
                rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by nlinarith [hs_mono (Nat.le_succ i)],
                  Finset.sum_range_sub (fun i ↦ L * s i) n]
            _ ≤ ENNReal.ofReal (L * (b - a)) :=
                ENNReal.ofReal_le_ofReal (by nlinarith [(hs_mem 0).1, (hs_mem n).2]))
  · rw [BoundedVariationOn, eVariationOn]
    exact ne_top_of_le_ne_top (b := 0) ENNReal.zero_ne_top
      (iSup_le fun ⟨_, _, _, hm⟩ ↦ (hab ((hm 0).1.trans (hm 0).2)).elim)

private lemma boundedVariationOn_const_mul {a b : ℝ} (c : ℝ) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Icc a b)) : BoundedVariationOn (fun t ↦ c * g t) (Icc a b) := by
  rw [BoundedVariationOn] at hg ⊢
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal |c| * eVariationOn g (Icc a b))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg)
    (by rw [eVariationOn]; refine iSup_le fun ⟨n, s, hs_mono, hs_mem⟩ ↦ ?_
        calc ∑ i ∈ Finset.range n, edist (c * g (s (i + 1))) (c * g (s i))
            ≤ ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (g (s (i + 1))) (g (s i)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
                rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
                  ENNReal.ofReal_mul (abs_nonneg _)]
          _ ≤ ENNReal.ofReal |c| * eVariationOn g (Icc a b) := by
              gcongr; exact eVariationOn.sum_le hs_mono hs_mem)

private lemma boundedVariationOn_add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hg : BoundedVariationOn g (Icc a b)) :
    BoundedVariationOn (fun t ↦ f t + g t) (Icc a b) := by
  by_cases hab : a ≤ b
  · rw [BoundedVariationOn] at hf hg ⊢
    refine ne_top_of_le_ne_top (b := eVariationOn f (Icc a b) + eVariationOn g (Icc a b))
      (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) ?_
    rw [eVariationOn]
    refine iSup_le fun ⟨n, s, hs_mono, hs_mem⟩ ↦ ?_
    calc ∑ i ∈ Finset.range n, edist (f (s (i + 1)) + g (s (i + 1))) (f (s i) + g (s i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f (s (i + 1))) (f (s i)) + edist (g (s (i + 1))) (g (s i))) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
              ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (f (s (i + 1)) + g (s (i + 1))) - (f (s i) + g (s i)) =
              (f (s (i + 1)) - f (s i)) + (g (s (i + 1)) - g (s i)) by ring]
            exact abs_add_le _ _
      _ = (∑ i ∈ Finset.range n, edist (f (s (i + 1))) (f (s i))) +
            ∑ i ∈ Finset.range n, edist (g (s (i + 1))) (g (s i)) := Finset.sum_add_distrib
      _ ≤ eVariationOn f (Icc a b) + eVariationOn g (Icc a b) :=
          add_le_add (eVariationOn.sum_le hs_mono hs_mem) (eVariationOn.sum_le hs_mono hs_mem)
  · rw [BoundedVariationOn, eVariationOn]
    exact ne_top_of_le_ne_top (b := 0) ENNReal.zero_ne_top
      (iSup_le fun ⟨_, _, _, hm⟩ ↦ (hab ((hm 0).1.trans (hm 0).2)).elim)

private lemma rpow_sub_lipschitzOn_Icc {t₀ t₁ T γ : ℝ} (ht₀t₁ : t₀ < t₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc t₁ T, ∀ v ∈ Icc t₁ T,
      |(u - t₀) ^ γ - (v - t₀) ^ γ| ≤ L * |u - v| := by
  by_cases ht₁T : t₁ ≤ T
  · refine ⟨|γ| * max ((t₁ - t₀) ^ (γ - 1)) ((T - t₀) ^ (γ - 1)),
      mul_nonneg (abs_nonneg _) (le_trans (Real.rpow_nonneg (sub_pos.mpr ht₀t₁).le _)
        (le_max_left _ _)), fun u hu v hv ↦ ?_⟩
    wlog huv : u ≤ v generalizing u v
    · rw [abs_sub_comm, abs_sub_comm u v]; exact this v hv u hu (le_of_not_ge huv)
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨ξ, ⟨huξ, hξv⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (s - t₀) ^ γ)
        (fun s ↦ γ * (s - t₀) ^ (γ - 1)) hlt
        ((continuousOn_id.sub continuousOn_const).rpow_const (fun s hs ↦
          Or.inl (sub_pos.mpr (ht₀t₁.trans_le (hu.1.trans hs.1))).ne'))
        (fun s hs ↦ by
          convert ((hasDerivAt_id' s).sub_const t₀).rpow_const (p := γ)
            (Or.inl (sub_pos.mpr (ht₀t₁.trans_le (hu.1.trans hs.1.le))).ne') using 1
          ring)
      have heq : (v - t₀) ^ γ - (u - t₀) ^ γ = γ * (ξ - t₀) ^ (γ - 1) * (v - u) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      have hpow_le : (ξ - t₀) ^ (γ - 1) ≤ max ((t₁ - t₀) ^ (γ - 1)) ((T - t₀) ^ (γ - 1)) := by
        rcases le_total 0 (γ - 1) with hp | hp
        · exact (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hv.2]) hp).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht₀t₁) (by linarith [hu.1]) hp).trans
            (le_max_left _ _)
      rw [abs_sub_comm, heq, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _), abs_sub_comm u v]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
        (abs_nonneg _)
  · exact ⟨0, le_rfl, fun _ hu ↦ (ht₁T (hu.1.trans hu.2)).elim⟩

private lemma rlHomogeneous_lipschitzOn_subinterval {α t₀ t₁ T c₀ c₁ : ℝ} (ht₀t₁ : t₀ < t₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc t₁ T, ∀ v ∈ Icc t₁ T,
      |(c₀ * ((u - t₀) ^ (α - 1) / Real.Gamma α) +
          c₁ * ((u - t₀) ^ (α - 2) / Real.Gamma (α - 1))) -
        (c₀ * ((v - t₀) ^ (α - 1) / Real.Gamma α) +
          c₁ * ((v - t₀) ^ (α - 2) / Real.Gamma (α - 1)))| ≤ L * |u - v| := by
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := rpow_sub_lipschitzOn_Icc (T := T) (γ := α - 1) ht₀t₁
  obtain ⟨L₂, hL₂_nn, hL₂⟩ := rpow_sub_lipschitzOn_Icc (T := T) (γ := α - 2) ht₀t₁
  refine ⟨|c₀ / Real.Gamma α| * L₁ + |c₁ / Real.Gamma (α - 1)| * L₂,
    add_nonneg (mul_nonneg (abs_nonneg _) hL₁_nn) (mul_nonneg (abs_nonneg _) hL₂_nn),
    fun u hu v hv ↦ ?_⟩
  rw [show (c₀ * ((u - t₀) ^ (α - 1) / Real.Gamma α) +
      c₁ * ((u - t₀) ^ (α - 2) / Real.Gamma (α - 1))) -
      (c₀ * ((v - t₀) ^ (α - 1) / Real.Gamma α) +
        c₁ * ((v - t₀) ^ (α - 2) / Real.Gamma (α - 1))) =
      (c₀ / Real.Gamma α) * ((u - t₀) ^ (α - 1) - (v - t₀) ^ (α - 1)) +
        (c₁ / Real.Gamma (α - 1)) * ((u - t₀) ^ (α - 2) - (v - t₀) ^ (α - 2)) by ring]
  calc |(c₀ / Real.Gamma α) * ((u - t₀) ^ (α - 1) - (v - t₀) ^ (α - 1)) +
        (c₁ / Real.Gamma (α - 1)) * ((u - t₀) ^ (α - 2) - (v - t₀) ^ (α - 2))|
      ≤ |c₀ / Real.Gamma α| * |(u - t₀) ^ (α - 1) - (v - t₀) ^ (α - 1)| +
          |c₁ / Real.Gamma (α - 1)| * |(u - t₀) ^ (α - 2) - (v - t₀) ^ (α - 2)| := by
        simpa only [abs_mul] using
          abs_add_le ((c₀ / Real.Gamma α) * ((u - t₀) ^ (α - 1) - (v - t₀) ^ (α - 1)))
            ((c₁ / Real.Gamma (α - 1)) * ((u - t₀) ^ (α - 2) - (v - t₀) ^ (α - 2)))
    _ ≤ (|c₀ / Real.Gamma α| * L₁ + |c₁ / Real.Gamma (α - 1)| * L₂) * |u - v| := by
        have h1 := mul_le_mul_of_nonneg_left (hL₁ u hu v hv) (abs_nonneg (c₀ / Real.Gamma α))
        have h2 := mul_le_mul_of_nonneg_left (hL₂ u hu v hv) (abs_nonneg (c₁ / Real.Gamma (α - 1)))
        linarith

/-- Application (`New_Arxiv_Version.tex:930-931`), continuous BV selection on $[t_1, T]$
($t_0 < t_1$). -/
theorem rl_application_integral_operator_regular_selection_subinterval
    {α t₀ t₁ T c₀ c₁ : ℝ} {u : ℝ → ℝ} {F : ℝ → ℝ → Set ℝ}
    (hα1 : 1 < α) (ht₀t₁ : t₀ < t₁)
    (hne : ∀ s ∈ Icc t₀ T, (F s (u s)).Nonempty) (hcomp : ∀ s ∈ Icc t₀ T, IsCompact (F s (u s)))
    (hconv : ∀ s ∈ Icc t₀ T, Convex ℝ (F s (u s)))
    (hB : IsBorelSetValuedOn (fun s ↦ F s (u s)) t₀ T)
    (hIB : IsIntegrablyBoundedOn (fun s ↦ F s (u s)) t₀ T)
    (hBV : IsHausdorffBoundedVariationOn (fun s ↦ F s (u s)) t₀ T) :
    ∃ w : ℝ → ℝ, IsSelectionOn
        (fun t ↦ (fun y ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
          c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + y) ''
          setValuedRLIntegral α t₀ T (fun s ↦ F s (u s)) t) w t₁ T ∧
      ContinuousOn w (Icc t₁ T) ∧ BoundedVariationOn w (Icc t₁ T) := by
  obtain ⟨g, hg_sel, hg_cont, hg_bv, -⟩ := theorem_maintheorem_bv hα1 hne hcomp hconv hB hIB hBV
  obtain ⟨L, hL_nn, hL⟩ :=
    rlHomogeneous_lipschitzOn_subinterval (α := α) (c₀ := c₀) (c₁ := c₁) (T := T) ht₀t₁
  have hsub : Icc t₁ T ⊆ Icc t₀ T := Icc_subset_Icc_left ht₀t₁.le
  exact ⟨fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
      c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + g t,
    isSelectionOn_iff.mpr fun t ht ↦ ⟨g t, isSelectionOn_iff.mp hg_sel t (hsub ht), rfl⟩,
    (continuousOn_of_lipschitzOn hL_nn hL).add (hg_cont.mono hsub),
    boundedVariationOn_add (boundedVariationOn_of_lipschitzOn hL_nn hL) (hg_bv.mono hsub)⟩

/-- Application (`New_Arxiv_Version.tex:930-931`), continuous BV selection on $[t_0, T]$ when
$c_1 = 0$ and $\alpha > 1$. -/
theorem rl_application_integral_operator_regular_selection_of_c1_zero
    {α t₀ T c₀ : ℝ} {u : ℝ → ℝ} {F : ℝ → ℝ → Set ℝ} (hα1 : 1 < α)
    (hne : ∀ s ∈ Icc t₀ T, (F s (u s)).Nonempty) (hcomp : ∀ s ∈ Icc t₀ T, IsCompact (F s (u s)))
    (hconv : ∀ s ∈ Icc t₀ T, Convex ℝ (F s (u s)))
    (hB : IsBorelSetValuedOn (fun s ↦ F s (u s)) t₀ T)
    (hIB : IsIntegrablyBoundedOn (fun s ↦ F s (u s)) t₀ T)
    (hBV : IsHausdorffBoundedVariationOn (fun s ↦ F s (u s)) t₀ T) :
    ∃ w : ℝ → ℝ, IsSelectionOn
        (fun t ↦ (fun y ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
          (0 : ℝ) * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + y) ''
          setValuedRLIntegral α t₀ T (fun s ↦ F s (u s)) t) w t₀ T ∧
      ContinuousOn w (Icc t₀ T) ∧ BoundedVariationOn w (Icc t₀ T) := by
  obtain ⟨g, hg_sel, hg_cont, hg_bv, -⟩ := theorem_maintheorem_bv hα1 hne hcomp hconv hB hIB hBV
  let ψ : ℝ → ℝ := fun t ↦ (t - t₀) ^ (α - 1)
  have hψ_cont : ContinuousOn ψ (Icc t₀ T) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hα1).le
  have hψ_bv : BoundedVariationOn ψ (Icc t₀ T) := by
    by_cases ht₀T : t₀ ≤ T
    · refine MonotoneOn.boundedVariationOn
        (fun s hs t _ hst ↦ Real.rpow_le_rpow (sub_nonneg.mpr hs.1) (sub_le_sub_right hst t₀)
          (sub_pos.mpr hα1).le) (C := (T - t₀) ^ (α - 1)) fun t ht ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 t₀) (sub_pos.mpr hα1).le
    · rw [BoundedVariationOn, eVariationOn]
      exact ne_top_of_le_ne_top (b := 0) ENNReal.zero_ne_top
        (iSup_le fun ⟨_, _, _, hm⟩ ↦ (ht₀T ((hm 0).1.trans (hm 0).2)).elim)
  have hφ_eq : (fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
      (0 : ℝ) * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1))) = fun t ↦ (c₀ / Real.Gamma α) * ψ t := by
    ext t; simp only [ψ, zero_mul, add_zero]; ring
  have hφ_cont : ContinuousOn (fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
      (0 : ℝ) * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1))) (Icc t₀ T) := by
    rw [hφ_eq]; exact continuousOn_const.mul hψ_cont
  have hφ_bv : BoundedVariationOn (fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
      (0 : ℝ) * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1))) (Icc t₀ T) := by
    rw [hφ_eq]; exact boundedVariationOn_const_mul (c₀ / Real.Gamma α) hψ_bv
  exact ⟨fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
      (0 : ℝ) * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + g t,
    isSelectionOn_iff.mpr fun t ht ↦ ⟨g t, isSelectionOn_iff.mp hg_sel t ht, rfl⟩,
    hφ_cont.add hg_cont, boundedVariationOn_add hφ_bv hg_bv⟩

/-- Application (`New_Arxiv_Version.tex:930-931`), Lipschitz selection on $[t_1, T]$
($t_0 < t_1$). -/
theorem rl_application_integral_operator_lipschitz_selection_subinterval
    {α t₀ t₁ T c₀ c₁ : ℝ} {u : ℝ → ℝ} {F : ℝ → ℝ → Set ℝ}
    (hα1 : 1 < α) (ht₀t₁ : t₀ < t₁)
    (hne : ∀ s ∈ Icc t₀ T, (F s (u s)).Nonempty) (hcomp : ∀ s ∈ Icc t₀ T, IsCompact (F s (u s)))
    (hB : IsBorelSetValuedOn (fun s ↦ F s (u s)) t₀ T)
    (hIB : IsIntegrablyBoundedOn (fun s ↦ F s (u s)) t₀ T)
    (hLip : IsHausdorffLipschitzOn (fun s ↦ F s (u s)) t₀ T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ w : ℝ → ℝ, IsSelectionOn
        (fun t ↦ (fun y ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
          c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1)) + y) ''
          setValuedRLIntegral α t₀ T (fun s ↦ F s (u s)) t) w t₁ T ∧
        ∀ s ∈ Icc t₁ T, ∀ t ∈ Icc t₁ T, |w s - w t| ≤ L * |s - t| := by
  obtain ⟨g, hg_sel, ⟨L₁, hL₁_nn, hg_lip⟩, -⟩ :=
    theorem_maintheorem_lipschitz hα1 hne hcomp hB hIB hLip
  obtain ⟨L₀, hL₀_nn, hφ_lip⟩ :=
    rlHomogeneous_lipschitzOn_subinterval (α := α) (c₀ := c₀) (c₁ := c₁) (T := T) ht₀t₁
  have hsub : Icc t₁ T ⊆ Icc t₀ T := Icc_subset_Icc_left ht₀t₁.le
  let φ : ℝ → ℝ := fun t ↦ c₀ * ((t - t₀) ^ (α - 1) / Real.Gamma α) +
    c₁ * ((t - t₀) ^ (α - 2) / Real.Gamma (α - 1))
  refine ⟨L₀ + L₁, add_nonneg hL₀_nn hL₁_nn, fun t ↦ φ t + g t,
    isSelectionOn_iff.mpr fun t ht ↦ ⟨g t, isSelectionOn_iff.mp hg_sel t (hsub ht), rfl⟩,
    fun s hs t ht ↦ ?_⟩
  rw [show (φ s + g s) - (φ t + g t) = (φ s - φ t) + (g s - g t) by ring]
  calc |(φ s - φ t) + (g s - g t)| ≤ |φ s - φ t| + |g s - g t| := abs_add_le _ _
    _ ≤ L₀ * |s - t| + L₁ * |s - t| :=
      add_le_add (hφ_lip s hs t ht) (hg_lip s (hsub hs) t (hsub ht))
    _ = (L₀ + L₁) * |s - t| := by ring

/-- Application (`New_Arxiv_Version.tex:930-931`) at $\alpha = 2$: continuous BV and Lipschitz
selections on $[t_0, T]$. -/
theorem rl_application_integral_operator_alpha_two_selections
    {t₀ T c₀ c₁ : ℝ} {u : ℝ → ℝ} {F : ℝ → ℝ → Set ℝ}
    (hne : ∀ s ∈ Icc t₀ T, (F s (u s)).Nonempty) (hcomp : ∀ s ∈ Icc t₀ T, IsCompact (F s (u s)))
    (hB : IsBorelSetValuedOn (fun s ↦ F s (u s)) t₀ T)
    (hIB : IsIntegrablyBoundedOn (fun s ↦ F s (u s)) t₀ T) :
    ((∀ s ∈ Icc t₀ T, Convex ℝ (F s (u s))) →
      IsHausdorffBoundedVariationOn (fun s ↦ F s (u s)) t₀ T →
      ∃ w : ℝ → ℝ, IsSelectionOn
          (fun t ↦ (fun y ↦ c₀ * ((t - t₀) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
            c₁ * ((t - t₀) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) + y) ''
            setValuedRLIntegral 2 t₀ T (fun s ↦ F s (u s)) t) w t₀ T ∧
        ContinuousOn w (Icc t₀ T) ∧ BoundedVariationOn w (Icc t₀ T)) ∧
    (IsHausdorffLipschitzOn (fun s ↦ F s (u s)) t₀ T →
      ∃ L : ℝ, 0 ≤ L ∧ ∃ w : ℝ → ℝ, IsSelectionOn
          (fun t ↦ (fun y ↦ c₀ * ((t - t₀) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
            c₁ * ((t - t₀) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) + y) ''
            setValuedRLIntegral 2 t₀ T (fun s ↦ F s (u s)) t) w t₀ T ∧
        ∀ s ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T, |w s - w t| ≤ L * |s - t|) := by
  have heq_op : ∀ t,
      ((fun y ↦ c₀ * ((t - t₀) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
          c₁ * ((t - t₀) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) + y) ''
        setValuedRLIntegral 2 t₀ T (fun s ↦ F s (u s)) t) =
      ((fun y ↦ c₁ + c₀ * (t - t₀) + y) ''
        setValuedRLIntegral 2 t₀ T (fun s ↦ F s (u s)) t) := fun t ↦ by
    congr 1; ext y; rw [rlHomogeneous_two_eq]
  refine ⟨fun hconv hBV ↦ ?_, fun hLip ↦ ?_⟩
  · obtain ⟨w, hw_sel, hw_cont, hw_bv⟩ := application_integral_operator_regular_selection
      (α := 2) (u₀ := c₁) (u₁ := c₀) one_lt_two hne hcomp hconv hB hIB hBV
    exact ⟨w, isSelectionOn_iff.mpr fun t ht ↦ heq_op t ▸ isSelectionOn_iff.mp hw_sel t ht,
      hw_cont, hw_bv⟩
  · obtain ⟨L, hL_nn, w, hw_sel, hw_lip⟩ := application_integral_operator_lipschitz_selection
      (α := 2) (u₀ := c₁) (u₁ := c₀) one_lt_two hne hcomp hB hIB hLip
    exact ⟨L, hL_nn, w,
      isSelectionOn_iff.mpr fun t ht ↦ heq_op t ▸ isSelectionOn_iff.mp hw_sel t ht,
      hw_lip⟩

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for the Riemann–Liouville differential inclusion application at both
$\alpha = 3/2$ and $\alpha = 2$ on $F(s, y) = [s, s + 1]$ over $[0, 1]$ with $c_0 = c_1 = 1$. -/
theorem nonvacuity_rl_application :
    let F : ℝ → ℝ → Set ℝ := fun s _ ↦ Icc s (s + 1)
    let u : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) +
      t ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) + t ^ (5 / 2 : ℝ) / Real.Gamma (7 / 2)
    let u₂ : ℝ → ℝ := fun t ↦ 1 + t + t ^ 3 / 6
    IntegrableOn u (Ioo 0 1) volume ∧ ContinuousOn u (Ioc 0 1) ∧
    ContDiffOn ℝ 2 (riemannLiouvilleIntegral (2 - (3 / 2 : ℝ)) 0 u) (Ioo 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, riemannLiouvilleDerivOrder 2 (3 / 2) 0 u t ∈ F t (u t)) ∧
    Tendsto (riemannLiouvilleDerivOrder 2 (3 / 2) 0 u) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (riemannLiouvilleDerivOrder 2 (3 / 2) 0 u) (𝓝[<] 1) (𝓝 1) ∧
    Tendsto (riemannLiouvilleIntegral (2 - (3 / 2 : ℝ)) 0 u) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (deriv (riemannLiouvilleIntegral (2 - (3 / 2 : ℝ)) 0 u)) (𝓝[>] 0) (𝓝 1) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, u t = 1 * ((t - 0) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) +
      1 * ((t - 0) ^ ((3 / 2 : ℝ) - 2) / Real.Gamma ((3 / 2 : ℝ) - 1)) +
      riemannLiouvilleIntegral (3 / 2) 0 id t) ∧
    ContDiffOn ℝ 2 u₂ (Icc 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 u₂ t ∈ F t (u₂ t)) ∧
    u₂ 0 = 1 ∧ derivWithin u₂ (Icc 0 1) 0 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, u₂ t = 1 * ((t - 0) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
      1 * ((t - 0) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) + riemannLiouvilleIntegral 2 0 id t) ∧
    IsBorelSetValuedOn (fun s ↦ F s (u s)) 0 1 ∧
    IsIntegrablyBoundedOn (fun s ↦ F s (u s)) 0 1 ∧
    IsHausdorffBoundedVariationOn (fun s ↦ F s (u s)) 0 1 ∧
    IsHausdorffLipschitzOn (fun s ↦ F s (u s)) 0 1 := by
  intro F u u₂
  have heq_u : ∀ t ∈ Ioc (0 : ℝ) 1,
      u t = 1 * ((t - 0) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) +
        1 * ((t - 0) ^ ((3 / 2 : ℝ) - 2) / Real.Gamma ((3 / 2 : ℝ) - 1)) +
        riemannLiouvilleIntegral (3 / 2) 0 id t := fun t ht ↦ by
    have hpow := riemannLiouvilleIntegral_sub_rpow (α := 3 / 2) (β := 1) (a := 0) (x := t)
      (by norm_num) (by norm_num) ht.1
    rw [riemannLiouvilleIntegral_congr (g := fun s : ℝ ↦ (s - 0) ^ (1 : ℝ))
        (fun s _ ↦ by simp [Real.rpow_one]), hpow, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num,
      gamma_two_eq, show (3 / 2 : ℝ) + 1 + 1 = 7 / 2 by norm_num,
      show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, one_div,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) by norm_num]
    simp only [u, one_mul, div_eq_inv_mul]
  have hint_rp : ∀ p : ℝ, -1 < p → IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 1) volume :=
    fun _ hp ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hu_int : IntegrableOn u (Ioo 0 1) volume :=
    (((hint_rp (1 / 2) (by norm_num)).div_const _).add
      ((hint_rp (-(1 / 2)) (by norm_num)).div_const _)).add
      ((hint_rp (5 / 2) (by norm_num)).div_const _)
  have hcont_rp : ∀ p : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ p) (Ioc 0 1) := fun _ ↦
    continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'
  have hu_cont : ContinuousOn u (Ioc 0 1) :=
    (((hcont_rp (1 / 2)).div_const _).add ((hcont_rp (-(1 / 2))).div_const _)).add
      ((hcont_rp (5 / 2)).div_const _)
  have hw_cd := contDiffOn_riemannLiouvilleIntegral_two_sub_of_volterra (by norm_num) (by norm_num)
    zero_lt_one continuousOn_id heq_u
  obtain ⟨hrl, hw0, hw1⟩ := (rlDerivOrder_two_iff_riemannLiouvilleIntegral (by norm_num)
    (by norm_num) zero_lt_one hu_int hu_cont hw_cd continuousOn_id).mpr heq_u
  have hlim₀ : Tendsto (riemannLiouvilleDerivOrder 2 (3 / 2) 0 u) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (continuous_id.tendsto (0 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (hrl t ht).symm
  have hlim₁ : Tendsto (riemannLiouvilleDerivOrder 2 (3 / 2) 0 u) (𝓝[<] 1) (𝓝 1) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ))
      (continuous_id.tendsto (1 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (hrl t ht).symm
  obtain ⟨-, -, -, -, hB, -, hIB, hBV, hLip, -⟩ := nonvacuity_main_theorems
  have hu₂_cd : ContDiffOn ℝ 2 u₂ (Icc 0 1) :=
    ((contDiff_const.add contDiff_id).add ((contDiff_id.pow 3).div_const 6)).contDiffOn
  have heq_u₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      u₂ t = 1 * ((t - 0) ^ ((2 : ℝ) - 1) / Real.Gamma 2) +
        1 * ((t - 0) ^ ((2 : ℝ) - 2) / Real.Gamma (2 - 1)) +
        riemannLiouvilleIntegral 2 0 id t := fun t ht ↦ by
    rw [rlHomogeneous_two_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [u₂]
    · have hpow := riemannLiouvilleIntegral_sub_rpow (α := 2) (β := 1) (a := 0) (x := t)
        two_pos (by norm_num) ht0
      have hG4 : Real.Gamma 4 = 6 := by
        rw [show (4 : ℝ) = ((3 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
      rw [riemannLiouvilleIntegral_congr (g := fun s : ℝ ↦ (s - 0) ^ (1 : ℝ))
          (fun s _ ↦ by simp [Real.rpow_one]), hpow, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num,
        gamma_two_eq, show (2 : ℝ) + 1 + 1 = 4 by norm_num, hG4,
        show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [u₂, one_mul]; ring
  obtain ⟨h2, hu₂0, hu₂1⟩ := (secondDeriv_iff_riemannLiouvilleIntegral_two zero_lt_one hu₂_cd
    continuousOn_id).mpr heq_u₂
  exact ⟨hu_int, hu_cont, hw_cd, fun t ht ↦ by rw [hrl t ht]; exact ⟨le_rfl, by simp [id]⟩,
    hlim₀, hlim₁, hw0, hw1, heq_u, hu₂_cd,
    fun t ht ↦ by rw [h2 t ht]; exact ⟨le_rfl, by simp [id]⟩, hu₂0, hu₂1, heq_u₂,
    hB, hIB, hBV, hLip⟩

end Papers.arxiv_2512_23584

end
