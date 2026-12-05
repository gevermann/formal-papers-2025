module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.BlowUpAndLifespan
public import Papers.arxiv_2507_16411.LocalExistence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Iterated Mild-Solution Lower Bounds and Finite-Time Blow-Up (Theorem 1.4)

Establishes the heat semigroup lower bound, the iterated nonlocal lower bounds `(b1)` and `(b2)`
on Korányi balls, capacity-integral lower bounds, and Theorem 1.4: every nontrivial
nonnegative mild solution of the mixed local–nonlocal semilinear heat equation on $\mathbf{H}_n$
(`arXiv:2507.16411`) blows up in finite time whenever $p_1 \le p_1^*(n, \gamma)$ or
$p_2 \le p_2^*(n)$.

## Main declarations

* `Papers.arxiv_2507_16411.exists_ball_lower_bound_of_nonneg_ne`.
* `Papers.arxiv_2507_16411.heisenbergHeatSemigroupZeroAtInfty_le_of_isMildSolutionOn`.
* `Papers.arxiv_2507_16411.mildSolution_lower_bound_b1`,
  `Papers.arxiv_2507_16411.mildSolution_lower_bound_b2`.
* `Papers.arxiv_2507_16411.cap_rhs_nonlocal_sqrt`,
  `Papers.arxiv_2507_16411.cap_rhs_local_sqrt`,
  `Papers.arxiv_2507_16411.local_capacity_integral_lower_bound`.
* `Papers.arxiv_2507_16411.blowup_theorem`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Theorem 1.4 (`\label{T4}`, lines 233–236) and Section 4 (`\label{sec4}`, lines 623–644):
  heat semigroup and iterated lower bounds `(b1)`–`(b2)`, capacity-method finite-time blow-up in
  all subcritical and critical regimes $p_1 \le p_1^*$ and $p_2 \le p_2^*$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

private instance instSigmaFiniteVolumeBlowUp (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private instance instIsHaarMeasureVolumeBlowUp (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

/-! ### 1. Integrability and Ball Helpers -/

section Helpers

private lemma unitKoranyiBallVol_toReal_pos (n : ℕ) : 0 < (unitKoranyiBallVol n).toReal :=
  ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne

private lemma volume_real_closedBall_eq {n : ℕ} (η : HeisenbergGroupN n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall η r) = (unitKoranyiBallVol n).toReal * r ^ (2 * n + 2) := by
  rw [Measure.real_def, volume_closedBall_eq η hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

private lemma integrable_zeroAtInfty_mul_heatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    Integrable (fun ξ : HeisenbergGroupN n ↦ v ξ * heisenbergHeatKernel n t (ξ⁻¹ * η)) := by
  have hk_int : Integrable (fun ξ : HeisenbergGroupN n ↦ heisenbergHeatKernel n t (ξ⁻¹ * η)) :=
    ((integrable_heisenbergHeatKernel hn ht).comp_mul_left η⁻¹).congr (Eventually.of_forall
      fun ξ ↦ by
        dsimp only
        rw [← HeisenbergGroupN.heisenbergHeatKernel_inv hn t (η⁻¹ * ξ), mul_inv_rev, inv_inv])
  refine (hk_int.const_mul ‖v‖).mono' ((map_continuous v).mul ((continuous_heisenbergHeatKernel hn
    ht).comp (continuous_inv.mul continuous_const))).aestronglyMeasurable (Eventually.of_forall
    fun ξ ↦ ?_)
  have hv_le : |v ξ| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      BoundedContinuousFunction.norm_coe_le_norm v.toBCF ξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t _)]
  exact mul_le_mul_of_nonneg_right hv_le (heisenbergHeatKernel_nonneg hn t _)

private lemma integrable_spaceTime_of_continuous_support {n : ℕ} {T R : ℝ} (hT : 0 < T)
    {F : ℝ → HeisenbergGroupN n → ℝ}
    (hF_cont : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ F p.1 p.2))
    (hF_supp : ∀ t ∈ Icc 0 T, ∀ η ∉ closedBall (1 : HeisenbergGroupN n) R, F t η = 0) :
    (∀ t ∈ Icc 0 T, Integrable (fun η ↦ F t η)) ∧
      IntervalIntegrable (fun t ↦ ∫ η, F t η) volume 0 T := by
  let B : Set (HeisenbergGroupN n) := closedBall 1 R
  have hB_fin : volume B < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R
  obtain ⟨MF₀, hMF₀⟩ := ((isCompact_Icc.prod (isCompact_closedBall_one (n := n) R) :
    IsCompact (Icc 0 T ×ˢ B))).exists_bound_of_continuousOn hF_cont.continuousOn
  have hdom : ∀ t ∈ Icc 0 T, ∀ η, ‖F t η‖ ≤ B.indicator (fun _ ↦ max MF₀ 0) η := fun t ht η ↦ by
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη]; exact (hMF₀ (t, η) ⟨ht, hη⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hη, hF_supp t ht η hη, norm_zero]
  have hint_t : ∀ t ∈ Icc 0 T, Integrable (fun η ↦ F t η) := fun t ht ↦
    ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator
      isClosed_closedBall.measurableSet).mono' (hF_cont.comp ((continuous_const (y := t)).prodMk
      continuous_id)).aestronglyMeasurable (Eventually.of_forall (hdom t ht))
  refine ⟨hint_t, ContinuousOn.intervalIntegrable ?_⟩; rw [uIcc_of_le hT.le]
  exact continuousOn_of_dominated (bound := B.indicator fun _ ↦ max MF₀ 0)
    (fun t ht ↦ (hint_t t ht).aestronglyMeasurable) (fun t ht ↦ Eventually.of_forall (hdom t ht))
    ((integrableOn_const (hs := hB_fin.ne)).integrable_indicator isClosed_closedBall.measurableSet)
    (Eventually.of_forall fun η ↦
      (hF_cont.comp (continuous_id.prodMk (continuous_const (y := η)))).continuousOn)

private noncomputable def clamp0T (T t : ℝ) : ℝ := max 0 (min t T)
private lemma clamp0T_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp0T T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
private lemma clamp0T_eq_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp0T T t = t := by
  simp [clamp0T, min_eq_left ht.2, max_eq_right ht.1]

private lemma continuous_eval_clamped {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T)) :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦ u (clamp0T T p.1) p.2) := by
  have hu_c : Continuous (fun t : ℝ ↦ u (clamp0T T t)) :=
    hu.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) (clamp0T_mem hT)
  rw [Metric.continuous_iff]; intro p₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp hu_c p₀.1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp (map_continuous (u (clamp0T T p₀.1)))
    p₀.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hd ↦ ?_⟩; rw [Real.dist_eq]
  have ha0 : |(u (clamp0T T p.1) - u (clamp0T T p₀.1)) p.2| ≤
      ‖u (clamp0T T p.1) - u (clamp0T T p₀.1)‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm
      (u (clamp0T T p.1) - u (clamp0T T p₀.1)).toBCF p.2
  have ha := ha0.trans_lt (by simpa [dist_eq_norm] using h1 p.1 ((le_max_left _ _).trans_lt
    ((Prod.dist_eq (x := p) (y := p₀) ▸ hd).trans_le (min_le_left _ _))))
  have hb := h2 p.2 ((le_max_right _ _).trans_lt
    ((Prod.dist_eq (x := p) (y := p₀) ▸ hd).trans_le (min_le_right _ _)))
  rw [Real.dist_eq] at hb; simp only [FunLike.coe_sub, Pi.sub_apply] at ha
  linarith [abs_sub_le (u (clamp0T T p.1) p.2) (u (clamp0T T p₀.1) p.2) (u (clamp0T T p₀.1) p₀.2)]

private lemma intervalIntegral_subinterval_le {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hf_int : IntervalIntegrable f volume a b)
    (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t) : ∫ t in c..d, f t ≤ ∫ t in a..b, f t := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have h1 := hf_int.mono_set (by
    rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc_right (hcd.trans hdb))
  have h2 := hf_int.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hac hdb)
  have h3 := hf_int.mono_set (by
    rw [uIcc_of_le hdb, uIcc_of_le hab]; exact Icc_subset_Icc_left (hac.trans hcd))
  have hhead : (0 : ℝ) ≤ ∫ t in a..c, f t :=
    intervalIntegral.integral_nonneg hac fun t ht ↦ hf_nn t ⟨ht.1, ht.2.trans (hcd.trans hdb)⟩
  have htail : (0 : ℝ) ≤ ∫ t in d..b, f t :=
    intervalIntegral.integral_nonneg hdb fun t ht ↦ hf_nn t ⟨(hac.trans hcd).trans ht.1, ht.2⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]

private lemma rescaledKoranyiCutoff_continuous {n : ℕ} (R : ℝ) (m : ℕ) :
    Continuous (rescaledKoranyiCutoff (n := n) R m) :=
  (contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp homeomorphProd.continuous

private lemma closedBall_sqrt_subset {n : ℕ} {T s : ℝ} {η₀ : HeisenbergGroupN n}
    (hs : s ≤ T / 4) (hT : 4 * koranyiNorm η₀ ^ 2 + 4 ≤ T) :
    closedBall η₀ (Real.sqrt s) ⊆ closedBall (1 : HeisenbergGroupN n) (Real.sqrt T) := by
  intro η hη
  have h4 : Real.sqrt (T / 4) = Real.sqrt T / 2 := by
    rw [Real.sqrt_div (by linarith [sq_nonneg (koranyiNorm η₀)]),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hη₀_le : koranyiNorm η₀ ≤ Real.sqrt T / 2 := h4 ▸ by
    simpa [Real.sqrt_sq (koranyiNorm_nonneg η₀)] using
      Real.sqrt_le_sqrt (by linarith : koranyiNorm η₀ ^ 2 ≤ T / 4)
  rw [mem_closedBall, HeisenbergGroupN.dist_one_right]
  calc koranyiNorm η = dist η 1 := (HeisenbergGroupN.dist_one_right η).symm
    _ ≤ dist η η₀ + dist η₀ 1 := dist_triangle _ _ _
    _ ≤ Real.sqrt s + koranyiNorm η₀ :=
        add_le_add (mem_closedBall.mp hη) (HeisenbergGroupN.dist_one_right η₀).le
    _ ≤ Real.sqrt T := by linarith [h4 ▸ Real.sqrt_le_sqrt hs]

/-- Extracts a positive Korányi ball lower bound $u_0 \ge m_0 > 0$ on $\overline{B}(\eta_0, r_0)$
from nontrivial nonnegative continuous initial data $u_0 \in C_0(\mathbf{H}_n, \mathbb{R})$. -/
theorem exists_ball_lower_bound_of_nonneg_ne {n : ℕ} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    (hu₀_nn : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η)
    (hu₀_ne : ∃ η₀ : HeisenbergGroupN n, u₀ η₀ ≠ 0) :
    ∃ η₀ : HeisenbergGroupN n, ∃ r₀ m₀ : ℝ,
      0 < r₀ ∧ 0 < m₀ ∧ ∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ := by
  obtain ⟨η₀, hη₀⟩ := hu₀_ne
  have hpos : 0 < u₀ η₀ := lt_of_le_of_ne (hu₀_nn η₀) (Ne.symm hη₀)
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuous_iff.mp (map_continuous u₀) η₀ (u₀ η₀ / 2)
    (half_pos hpos)
  refine ⟨η₀, δ / 2, u₀ η₀ / 2, half_pos hδ, half_pos hpos, fun ξ hξ ↦ ?_⟩
  have h1 := hδ_lt ξ ((mem_closedBall.mp hξ).trans_lt (half_lt_self hδ))
  rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]

end Helpers

/-! ### 2. Heat Semigroup and Iterated Mild-Solution Lower Bounds -/

section IteratedLowerBounds

/-- Pointwise linear heat-semigroup lower bound
$(e^{t \Delta_{\mathrm{H}}} u_0)(\eta) \le u(t, \eta)$ for any mild solution on $[0, T]$ with
nonnegative initial data $u_0 \ge 0$ (`arXiv:2507.16411`, Section 4). -/
theorem heisenbergHeatSemigroupZeroAtInfty_le_of_isMildSolutionOn {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ T : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ : γ < 1) (hT : 0 < T)
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀ : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      heisenbergHeatSemigroupZeroAtInfty n hn t u₀ η ≤ u t η := by
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ hT hu₀ hu
  intro t ht η; rw [hu.2 t ht]
  exact heatSemigroup_le_duhamelOperator hn (isPowerLipschitz_signedPower hp₁) hp₁
    (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂)
    hγ ht.1 ht.2 u₀ hu.1 hu_nn
    (fun a ha ↦ signedPower_of_nonneg (zero_lt_one.trans hp₁) ha ▸ Real.rpow_nonneg ha p₁)
    (fun a ha ↦ signedPower_of_nonneg (zero_lt_one.trans hp₂) ha ▸ Real.rpow_nonneg ha p₂) η

private lemma heatKernel_lower_bound_Icc_one_two {n : ℕ} (hn : 1 ≤ n) {D : ℝ} :
    ∃ k₀ > 0, ∀ {t : ℝ} {x : HeisenbergGroupN n}, t ∈ Icc 1 2 → koranyiNorm x ≤ D →
      k₀ ≤ heisenbergHeatKernel n t x := by
  obtain ⟨cK, CK, hcK, hCK, hlb⟩ := exists_heisenbergHeatKernel_lower_bound hn
  refine ⟨cK * (2 : ℝ) ^ (-(n + 1 : ℤ)) * Real.exp (-CK * D ^ 2), by positivity,
    fun {t x} ht hx ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hdiv : CK * koranyiNorm x ^ 2 / t ≤ CK * D ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (koranyiNorm_nonneg _) hx 2) hCK.le) ht_pos.le).trans
      (div_le_self (by positivity) ht.1)
  have hzp : (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ t ^ (-(n + 1 : ℤ)) := by
    rw [show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos ht_pos _) (pow_le_pow_left₀ ht_pos.le ht.2 _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hzp hcK.le) (Real.exp_le_exp.mpr (by
    linarith [neg_le_neg hdiv,
      show -CK * koranyiNorm x ^ 2 / t = -(CK * koranyiNorm x ^ 2 / t) by ring]))
    (Real.exp_nonneg _) (by positivity)).trans (hlb ht_pos x)

private lemma heatSemigroup_ball_lower_bound {n : ℕ} (hn : 1 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c₀ > 0, ∀ {t m₀ : ℝ} {η₀ : HeisenbergGroupN n} {u₀ : C₀(HeisenbergGroupN n, ℝ)},
      t ∈ Icc 1 2 → 0 < m₀ → (∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) →
      (∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ) →
      ∀ ζ ∈ closedBall η₀ 1, c₀ * m₀ ≤ heisenbergHeatSemigroupZeroAtInfty n hn t u₀ ζ := by
  obtain ⟨k₀, hk₀, hk₀_bd⟩ := heatKernel_lower_bound_Icc_one_two hn (D := 1 + r₀)
  let c₀ : ℝ := k₀ * (unitKoranyiBallVol n).toReal * r₀ ^ (2 * n + 2)
  have hc₀ : 0 < c₀ := by have := unitKoranyiBallVol_toReal_pos n; dsimp [c₀]; positivity
  refine ⟨c₀, hc₀, fun {t m₀ η₀ u₀} ht hm₀ hu₀_nn hu₀_ball ζ hζ ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  rw [heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_of_pos ht_pos]
  let B : Set (HeisenbergGroupN n) := closedBall η₀ r₀
  have hint := integrable_zeroAtInfty_mul_heatKernel hn ht_pos u₀ ζ
  have hc_int : (∫ _ in B, (k₀ * m₀ : ℝ)) = c₀ * m₀ := by
    rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_eq η₀ hr₀.le]; dsimp [c₀]; ring
  calc c₀ * m₀ = ∫ _ in B, (k₀ * m₀ : ℝ) := hc_int.symm
    _ ≤ ∫ ξ in B, u₀ ξ * heisenbergHeatKernel n t (ξ⁻¹ * ζ) := setIntegral_mono_on
        (integrableOn_const (hs := (volume_closedBall_lt_top η₀ r₀).ne)) hint.integrableOn
        isClosed_closedBall.measurableSet fun ξ hξ ↦ (mul_le_mul (hk₀_bd ht (by
          rw [← dist_eq ζ ξ]; exact (dist_triangle ζ η₀ ξ).trans (add_le_add (mem_closedBall.mp hζ)
            (by rw [dist_comm]; exact mem_closedBall.mp hξ)))) (hu₀_ball ξ hξ) hm₀.le
          (heisenbergHeatKernel_nonneg hn t _)).trans_eq (mul_comm _ _)
    _ ≤ ∫ ξ, u₀ ξ * heisenbergHeatKernel n t (ξ⁻¹ * ζ) := setIntegral_le_integral hint
        (Eventually.of_forall fun ξ ↦ mul_nonneg (hu₀_nn ξ) (heisenbergHeatKernel_nonneg hn t _))

private lemma mildSolution_lower_bound_of_subinterval {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ γ T m₀ c₀ a b s K_h : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hm₀ : 0 < m₀) (hc₀ : 0 < c₀)
    (ha : 3 ≤ a) (hab : a ≤ b) (hbs : b < s) (hsT : s ≤ T) (hKh : 0 ≤ K_h)
    {η₀ η : HeisenbergGroupN n} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    (hu₀_nn : ∀ ξ : HeisenbergGroupN n, 0 ≤ u₀ ξ)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u)
    (h12 : ∀ σ ∈ Icc (1 : ℝ) 2, ∀ ζ ∈ closedBall η₀ 1, c₀ * m₀ ≤ u σ ζ)
    (hker : ∀ τ ∈ Icc a b, ∀ ζ ∈ closedBall η₀ 1,
      K_h ≤ heisenbergHeatKernel n (s - τ) (ζ⁻¹ * η)) :
    (b - a) * (unitKoranyiBallVol n).toReal * K_h * (c₀ * m₀) ^ p₁ * s ^ (-γ) ≤ u s η := by
  have hs_pos : 0 < s := by linarith
  have hs_mem : s ∈ Icc 0 T := ⟨hs_pos.le, hsT⟩
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ (hs_pos.trans_le hsT) hu₀_nn hu
  let hf := isPowerLipschitz_signedPower hp₁; let hg := isPowerLipschitz_signedPower hp₂
  have hmem_nn : ∀ τ ∈ Icc 0 s, ∀ ξ : HeisenbergGroupN n,
      0 ≤ memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ ξ := fun τ hτ ξ ↦ by
    rw [memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ (intervalIntegrable_memory_integrand hf
      hp₁ (signedPower_zero p₁) hγ₁ hτ.1 (hτ.2.trans hsT) hu.1) ξ]
    exact intervalIntegral.integral_nonneg hτ.1 fun σ hσ ↦ mul_nonneg (Real.rpow_nonneg
      (sub_nonneg.mpr hσ.2) _) ((signedPower_zero p₁) ▸
        (monotone_signedPower hp₁).imp (hu_nn σ ⟨hσ.1, (hσ.2.trans hτ.2).trans hsT⟩ ξ))
  have hdu_ge : ∫ τ in (0 : ℝ)..s, heisenbergHeatSemigroupZeroAtInfty n hn (s - τ)
      (memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ) η ≤ u s η := by
    rw [hu.2 s hs_mem, duhamelOperator_apply hn hf hp₁ (signedPower_zero p₁)
      hg hp₂ (signedPower_zero p₂) hγ₁ hs_mem.1 hs_mem.2 u₀ hu.1 η]
    have hloc_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, heisenbergHeatSemigroupZeroAtInfty n hn (s - τ)
        (hg.compZeroAtInfty hp₂ (signedPower_zero p₂) (u τ)) η :=
      intervalIntegral.integral_nonneg hs_mem.1 fun τ hτ ↦
        heisenbergHeatSemigroupZeroAtInfty_nonneg hn (s - τ) (fun ξ ↦ by
          change 0 ≤ signedPower p₂ (u τ ξ)
          rw [signedPower_of_nonneg (zero_lt_one.trans hp₂) (hu_nn τ ⟨hτ.1, hτ.2.trans hsT⟩ ξ)]
          exact Real.rpow_nonneg (hu_nn τ ⟨hτ.1, hτ.2.trans hsT⟩ ξ) p₂) η
    linarith [heisenbergHeatSemigroupZeroAtInfty_nonneg hn s hu₀_nn η, hloc_nn]
  have hint_mem_s : IntervalIntegrable (fun τ : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn
      (s - τ) (memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ) η) volume 0 s := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hs_mem.1]
    exact (zeroAtInftyEvalCLM n η).continuous.comp_continuousOn
      ((continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          ((continuousOn_memoryTerm hf hp₁ (signedPower_zero p₁) hγ₁ hu.1).mono
            (Icc_subset_Icc_right hsT))))
  have hsub_τ := (intervalIntegral_subinterval_le (by linarith : (0 : ℝ) ≤ a) hab hbs.le
    hint_mem_s fun τ hτ ↦ heisenbergHeatSemigroupZeroAtInfty_nonneg hn (s - τ)
      (hmem_nn τ hτ) η).trans hdu_ge
  let B := closedBall η₀ 1
  let val := (unitKoranyiBallVol n).toReal * K_h * (c₀ * m₀) ^ p₁ * s ^ (-γ)
  have hpt_τ : ∀ τ ∈ Icc a b, val ≤ heisenbergHeatSemigroupZeroAtInfty n hn (s - τ)
      (memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ) η := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := by linarith [hτ.1]
    have hτ_mem : τ ∈ Icc 0 s := ⟨hτ_pos.le, hτ.2.trans hbs.le⟩
    have hstau_pos : 0 < s - τ := sub_pos.mpr (hτ.2.trans_lt hbs)
    rw [heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_of_pos hstau_pos]
    have hint_ζ := integrable_zeroAtInfty_mul_heatKernel hn hstau_pos
      (memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ) η
    calc val = ∫ _ in B, K_h * ((c₀ * m₀) ^ p₁ * s ^ (-γ)) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_eq η₀ zero_le_one, one_pow,
            mul_one]; dsimp [val]; ring
      _ ≤ ∫ ζ in B, memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ ζ *
            heisenbergHeatKernel n (s - τ) (ζ⁻¹ * η) := setIntegral_mono_on
          (integrableOn_const (hs := (volume_closedBall_lt_top η₀ 1).ne)) hint_ζ.integrableOn
          isClosed_closedBall.measurableSet fun ζ hζ ↦ by
            have hiu := intervalIntegrable_memory_integrand hf hp₁ (signedPower_zero p₁) hγ₁
              hτ_pos.le (hτ_mem.2.trans hsT) hu.1
            have hiu_pt : IntervalIntegrable (fun σ : ℝ ↦ (τ - σ) ^ (-γ) * signedPower p₁
                (u σ ζ)) volume 0 τ := (intervalIntegrable_iff_integrableOn_Ioc_of_le
              hτ_pos.le).mpr ((zeroAtInftyEvalCLM n ζ).integrable_comp
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_pos.le).mp hiu))
            have hmem_ge : (c₀ * m₀) ^ p₁ * s ^ (-γ) ≤
                memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ ζ := by
              rw [memoryTerm_apply hf hp₁ (signedPower_zero p₁) γ hiu ζ]
              have hsub_σ := intervalIntegral_subinterval_le (a := 0) (b := τ) (c := 1) (d := 2)
                zero_le_one (by norm_num) (by linarith [hτ.1]) hiu_pt fun σ hσ ↦ mul_nonneg
                (Real.rpow_nonneg (sub_nonneg.mpr hσ.2) _) ((signedPower_zero p₁) ▸
                  (monotone_signedPower hp₁).imp (hu_nn σ ⟨hσ.1,
                    hσ.2.trans (hτ_mem.2.trans hsT)⟩ ζ))
              refine ((by norm_num : ∫ _ in (1 : ℝ)..2, ((c₀ * m₀) ^ p₁ * s ^ (-γ) : ℝ) =
                  (c₀ * m₀) ^ p₁ * s ^ (-γ)) ▸ intervalIntegral.integral_mono_on
                (by norm_num : (1 : ℝ) ≤ 2) intervalIntegrable_const (hiu_pt.mono_set (by
                  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le hτ_pos.le]
                  exact Icc_subset_Icc zero_le_one (by linarith [hτ.1]))) fun σ hσ ↦ ?_).trans
                hsub_σ
              have hτσ_pos : 0 < τ - σ := by linarith [hτ.1, hσ.2]
              have hr2 : (c₀ * m₀) ^ p₁ ≤ signedPower p₁ (u σ ζ) := by
                rw [signedPower_of_nonneg hp₁0 (hu_nn σ ⟨by linarith [hσ.1],
                  by linarith [hσ.2, hτ.1, hτ_mem.2, hsT]⟩ ζ)]
                exact Real.rpow_le_rpow (mul_pos hc₀ hm₀).le (h12 σ hσ ζ hζ) hp₁0.le
              exact (mul_le_mul (Real.rpow_le_rpow_of_nonpos hτσ_pos (by linarith [hσ.1, hτ_mem.2])
                (neg_nonpos.mpr hγ₀)) hr2 (Real.rpow_nonneg (mul_pos hc₀ hm₀).le p₁)
                (Real.rpow_nonneg hτσ_pos.le _)).trans_eq' (mul_comm _ _)
            exact (mul_le_mul (hker τ hτ ζ hζ) hmem_ge (by positivity)
              (hKh.trans (hker τ hτ ζ hζ))).trans_eq (mul_comm _ _)
      _ ≤ ∫ ζ, memoryTerm hf hp₁ (signedPower_zero p₁) γ u τ ζ *
            heisenbergHeatKernel n (s - τ) (ζ⁻¹ * η) := setIntegral_le_integral hint_ζ
          (Eventually.of_forall fun ζ ↦
            mul_nonneg (hmem_nn τ hτ_mem ζ) (heisenbergHeatKernel_nonneg hn (s - τ) _))
  exact (by simp [val]; ring : ∫ _ in a..b, val =
      (b - a) * (unitKoranyiBallVol n).toReal * K_h * (c₀ * m₀) ^ p₁ * s ^ (-γ)) ▸
    (intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint_mem_s.mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le hs_pos.le]; exact Icc_subset_Icc (by linarith) hbs.le))
      hpt_τ).trans hsub_τ

/-- **First iterated lower bound `(b1)`**: for `1 ≤ n`, `1 < p₁`, `r₀ > 0`, there exists
`c_b1 > 0` (depending only on `n`, `p₁`, `r₀`) such that any mild solution on `[0, T]` with
`T ≥ 5`, `u₀ ≥ 0`, and `u₀ ≥ m₀ > 0` on `closedBall η₀ r₀` satisfies
$u(s, \eta) \ge c_{b1} m_0^{p_1} s^{-\gamma}$ for all $s \in [5, T]$ and
$\eta \in \overline{B}(\eta_0, 1)$. -/
theorem mildSolution_lower_bound_b1 {n : ℕ} (hn : 1 ≤ n) {p₁ : ℝ} (hp₁ : 1 < p₁)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c_b1 > 0, ∀ {p₂ γ T m₀ : ℝ} {η₀ : HeisenbergGroupN n}
      {u₀ : C₀(HeisenbergGroupN n, ℝ)} {u : ℝ → C₀(HeisenbergGroupN n, ℝ)},
      (hp₂ : 1 < p₂) → 0 ≤ γ → γ < 1 → 5 ≤ T → (∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) →
      (∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ) → 0 < m₀ →
      IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u →
      ∀ s ∈ Icc 5 T, ∀ η ∈ closedBall η₀ 1, c_b1 * m₀ ^ p₁ * s ^ (-γ) ≤ u s η := by
  obtain ⟨c₀, hc₀, hc₀_bd⟩ := heatSemigroup_ball_lower_bound hn hr₀
  obtain ⟨k₁, hk₁, hk₁_bd⟩ := heatKernel_lower_bound_Icc_one_two hn (D := 2)
  let c_b1 : ℝ := (unitKoranyiBallVol n).toReal * k₁ * c₀ ^ p₁
  have hc_b1 : 0 < c_b1 := by have := unitKoranyiBallVol_toReal_pos n; dsimp [c_b1]; positivity
  refine ⟨c_b1, hc_b1, fun {p₂ γ T m₀ η₀ u₀ u} hp₂ hγ₀ hγ₁ hT hu₀_nn hu₀_ball hm₀ hu
      s hs η hη ↦ ?_⟩
  have hsem := heisenbergHeatSemigroupZeroAtInfty_le_of_isMildSolutionOn hn hp₁ hp₂ hγ₁
    (by linarith : 0 < T) hu₀_nn hu
  have hmain := mildSolution_lower_bound_of_subinterval hn hp₁ hp₂ hγ₀ hγ₁ hm₀ hc₀
    (by linarith [hs.1] : 3 ≤ s - 2) (by linarith) (by linarith : s - 1 < s) hs.2 hk₁.le hu₀_nn hu
    (fun σ hσ ζ hζ ↦ (hc₀_bd hσ hm₀ hu₀_nn hu₀_ball ζ hζ).trans
      (hsem σ ⟨by linarith [hσ.1], by linarith [hσ.2, hT]⟩ ζ))
    (fun τ hτ ζ hζ ↦ hk₁_bd ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ (by
      rw [← dist_eq η ζ]
      exact (dist_triangle η η₀ ζ).trans
        ((add_le_add (mem_closedBall.mp hη) (mem_closedBall'.mp hζ)).trans_eq (by norm_num))))
  refine le_trans ?_ hmain
  rw [Real.mul_rpow hc₀.le hm₀.le]; dsimp [c_b1]
  linarith [show ((s - 1) - (s - 2)) = (1 : ℝ) by ring]

/-- **Second iterated lower bound `(b2)`**: for `1 ≤ n`, `1 < p₁`, `r₀ > 0`, there exists
`c_b2 > 0` (depending only on `n`, `p₁`, `r₀`) such that any mild solution on `[0, T]` with
`T ≥ 16`, `u₀ ≥ 0`, and `u₀ ≥ m₀ > 0` on `closedBall η₀ r₀` satisfies
$u(s, \eta) \ge c_{b2} m_0^{p_1} s^{1 - \gamma - Q / 2}$ for all $s \in [16, T]$ and
$\eta \in \overline{B}(\eta_0, \sqrt{s})$. -/
theorem mildSolution_lower_bound_b2 {n : ℕ} (hn : 1 ≤ n) {p₁ : ℝ} (hp₁ : 1 < p₁)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c_b2 > 0, ∀ {p₂ γ T m₀ : ℝ} {η₀ : HeisenbergGroupN n}
      {u₀ : C₀(HeisenbergGroupN n, ℝ)} {u : ℝ → C₀(HeisenbergGroupN n, ℝ)},
      (hp₂ : 1 < p₂) → 0 ≤ γ → γ < 1 → 16 ≤ T → (∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) →
      (∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ) → 0 < m₀ →
      IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u →
      ∀ s ∈ Icc 16 T, ∀ η ∈ closedBall η₀ (Real.sqrt s),
        c_b2 * m₀ ^ p₁ * s ^ (1 - γ - (homDimNat n : ℝ) / 2) ≤ u s η := by
  obtain ⟨c₀, hc₀, hc₀_bd⟩ := heatSemigroup_ball_lower_bound hn hr₀
  obtain ⟨cK, CK, hcK, hCK, hlb⟩ := exists_heisenbergHeatKernel_lower_bound hn
  let k₂ : ℝ := cK * Real.exp (-8 * CK)
  have hk₂ : 0 < k₂ := by dsimp [k₂]; positivity
  let c_b2 : ℝ := (unitKoranyiBallVol n).toReal * k₂ * c₀ ^ p₁ / 4
  have hc_b2 : 0 < c_b2 := by have := unitKoranyiBallVol_toReal_pos n; dsimp [c_b2]; positivity
  refine ⟨c_b2, hc_b2, fun {p₂ γ T m₀ η₀ u₀ u} hp₂ hγ₀ hγ₁ hT hu₀_nn hu₀_ball hm₀ hu
      s hs η hη ↦ ?_⟩
  have hs_pos : 0 < s := by linarith [hs.1]
  have hsem := heisenbergHeatSemigroupZeroAtInfty_le_of_isMildSolutionOn hn hp₁ hp₂ hγ₁
    (by linarith : 0 < T) hu₀_nn hu
  let Q : ℝ := (homDimNat n : ℝ); let K_h : ℝ := k₂ * s ^ (-(Q / 2))
  have hker : ∀ τ ∈ Icc (s / 4) (s / 2), ∀ ζ ∈ closedBall η₀ 1,
      K_h ≤ heisenbergHeatKernel n (s - τ) (ζ⁻¹ * η) := fun τ hτ ζ hζ ↦ by
    have hst_ge : s / 2 ≤ s - τ := by linarith [hτ.2]
    have hst_pos : 0 < s - τ := by linarith [hs.1, hst_ge]
    have h1_sqrt : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt (by linarith [hs.1] : 1 ≤ s)
    have hd : koranyiNorm (ζ⁻¹ * η) ≤ 2 * Real.sqrt s := by
      rw [← dist_eq η ζ]
      exact (dist_triangle η η₀ ζ).trans
        ((add_le_add (mem_closedBall.mp hη) (mem_closedBall'.mp hζ)).trans (by linarith))
    have hsq : koranyiNorm (ζ⁻¹ * η) ^ 2 ≤ 4 * s := (pow_le_pow_left₀ (koranyiNorm_nonneg _)
      hd 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring)
    have hdiv : CK * koranyiNorm (ζ⁻¹ * η) ^ 2 / (s - τ) ≤ 8 * CK := (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hsq hCK.le) (by positivity) hst_ge).trans_eq
      (by field_simp [hs_pos.ne']; norm_num)
    have hzp : s ^ (-(Q / 2)) ≤ (s - τ) ^ (-(n + 1 : ℤ)) := by
      have hQ_eq : Q / 2 = ((n + 1 : ℕ) : ℝ) := by
        change ((2 * n + 2 : ℕ) : ℝ) / 2 = ((n + 1 : ℕ) : ℝ); push_cast; ring
      rw [hQ_eq, Real.rpow_neg hs_pos.le, Real.rpow_natCast,
        show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hst_pos _) (pow_le_pow_left₀ hst_pos.le (by linarith [hτ.1]) _)
    have hexp : Real.exp (-8 * CK) ≤ Real.exp (-CK * koranyiNorm (ζ⁻¹ * η) ^ 2 / (s - τ)) :=
      Real.exp_le_exp.mpr (by
        linarith [neg_le_neg hdiv, show -CK * koranyiNorm (ζ⁻¹ * η) ^ 2 / (s - τ) =
          -(CK * koranyiNorm (ζ⁻¹ * η) ^ 2 / (s - τ)) by ring])
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left hzp hcK.le) hexp (Real.exp_nonneg _)
      (by positivity)).trans (hlb hst_pos (ζ⁻¹ * η))).trans_eq' (by dsimp [K_h, k₂]; ring)
  have hmain := mildSolution_lower_bound_of_subinterval hn hp₁ hp₂ hγ₀ hγ₁ hm₀ hc₀
    (by linarith [hs.1] : 3 ≤ s / 4) (by linarith [hs.1] : s / 4 ≤ s / 2)
    (by linarith [hs.1] : s / 2 < s) hs.2 (by dsimp [K_h]; positivity) hu₀_nn hu
    (fun σ hσ ζ hζ ↦ (hc₀_bd hσ hm₀ hu₀_nn hu₀_ball ζ hζ).trans
      (hsem σ ⟨by linarith [hσ.1], by linarith [hσ.2, hT]⟩ ζ)) hker
  have hpow_s : s * s ^ (-(Q / 2)) * s ^ (-γ) = s ^ (1 - γ - Q / 2) := by
    nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; congr 1; ring
  exact (show c_b2 * m₀ ^ p₁ * s ^ (1 - γ - Q / 2) = (s / 2 - s / 4) *
    (unitKoranyiBallVol n).toReal * K_h * (c₀ * m₀) ^ p₁ * s ^ (-γ) by
      dsimp [c_b2, K_h]; rw [← hpow_s, Real.mul_rpow hc₀.le hm₀.le]; ring).le.trans hmain

end IteratedLowerBounds

/-! ### 3. Capacity Integral Lower Bounds and Finite-Time Blow-Up (Theorem 1.4) -/

section BlowUp

private lemma sqrt_rpow_eq {T x : ℝ} (hT : 0 ≤ T) : (Real.sqrt T) ^ x = T ^ (x / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT, show (1 / 2 : ℝ) * x = x / 2 by ring]

private lemma sqrt_pow_homDimNat {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt s ^ (2 * n + 2) = s ^ ((homDimNat n : ℝ) / 2) := by
  have hQ_eq : (homDimNat n : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) := by
    change ((2 * n + 2 : ℕ) : ℝ) / 2 = ((n + 1 : ℕ) : ℝ); push_cast; ring
  rw [hQ_eq, Real.rpow_natCast, show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, Real.sq_sqrt hs]

/-- Exact simplification of the nonlocal capacity inequality right-hand side at $R = \sqrt{T}$. -/
theorem cap_rhs_nonlocal_sqrt {n : ℕ} {p₁ γ C T : ℝ} (hp₁ : 1 < p₁) (hT : 0 < T) :
    C * (Real.sqrt T) ^ (homDim n) *
      (T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) +
        T ^ (1 - (1 - γ) / (p₁ - 1)) * (Real.sqrt T) ^ (-2 * p₁ / (p₁ - 1))) =
      2 * C * T ^ ((homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1)) := by
  have hsub : p₁ - 1 ≠ 0 := (sub_pos.mpr hp₁).ne'
  rw [homDim_apply, sqrt_rpow_eq hT.le, sqrt_rpow_eq hT.le,
    show (-2 * p₁ / (p₁ - 1)) / 2 = -p₁ / (p₁ - 1) by field_simp [hsub], mul_add,
    mul_assoc C (T ^ _), mul_assoc C (T ^ _), ← Real.rpow_add hT, ← Real.rpow_add hT,
    ← Real.rpow_add hT, show (homDimNat n : ℝ) / 2 + (1 - (p₁ + 1 - γ) / (p₁ - 1)) =
      (homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1) by field_simp [hsub]; ring,
    show (homDimNat n : ℝ) / 2 + (1 - (1 - γ) / (p₁ - 1) + -p₁ / (p₁ - 1)) =
      (homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1) by field_simp [hsub]; ring]; ring

/-- Exact simplification of the local capacity inequality right-hand side at $R = \sqrt{T}$. -/
theorem cap_rhs_local_sqrt {n : ℕ} {p₂ C T : ℝ} (hp₂ : 1 < p₂) (hT : 0 < T) :
    C * (Real.sqrt T) ^ (homDim n) *
      (T ^ (1 - p₂ / (p₂ - 1)) + T * (Real.sqrt T) ^ (-2 * p₂ / (p₂ - 1))) =
      2 * C * T ^ ((homDimNat n : ℝ) / 2 - 1 / (p₂ - 1)) := by
  have hsub : p₂ - 1 ≠ 0 := (sub_pos.mpr hp₂).ne'
  rw [homDim_apply, sqrt_rpow_eq hT.le, sqrt_rpow_eq hT.le,
    show (-2 * p₂ / (p₂ - 1)) / 2 = -p₂ / (p₂ - 1) by field_simp [hsub],
    show T * T ^ (-p₂ / (p₂ - 1)) = T ^ (1 : ℝ) * T ^ (-p₂ / (p₂ - 1)) by rw [Real.rpow_one],
    mul_add, mul_assoc C (T ^ _), mul_assoc C (T ^ _), ← Real.rpow_add hT, ← Real.rpow_add hT,
    ← Real.rpow_add hT, show (homDimNat n : ℝ) / 2 + (1 - p₂ / (p₂ - 1)) =
      (homDimNat n : ℝ) / 2 - 1 / (p₂ - 1) by field_simp [hsub]; ring,
    show (homDimNat n : ℝ) / 2 + (1 + -p₂ / (p₂ - 1)) =
      (homDimNat n : ℝ) / 2 - 1 / (p₂ - 1) by field_simp [hsub]; ring]; ring

private lemma intervalIntegrable_const_mul_inv {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ c * s⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun s hs ↦ (ha.trans_le hs.1).ne'))

private lemma intervalIntegral_const_mul_inv {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, c * s⁻¹ = c * Real.log (b / a) := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]

private lemma ceil_add_two_mul_le {a b : ℝ} (hb : 0 < b) :
    a ≤ ((Nat.ceil (a / b) + 2 : ℕ) : ℝ) * b :=
  (div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2))

private lemma ball_capacity_integral_lower_bound {n : ℕ} {T R p α_t a b : ℝ} {m : ℕ}
    (hT : 0 < T) (hR : 0 < R) (hm : 1 ≤ m) (hp : 0 < p) (hαt : 0 ≤ α_t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {η₀ : HeisenbergGroupN n} {r g : ℝ → ℝ}
    (hr_nn : ∀ s ∈ Icc a b, 0 ≤ r s)
    (hball : ∀ s ∈ Icc a b, closedBall η₀ (r s) ⊆ closedBall (1 : HeisenbergGroupN n) R)
    (hg_int : IntervalIntegrable
      (fun s ↦ (unitKoranyiBallVol n).toReal * r s ^ (2 * n + 2) * g s) volume a b)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_nn : ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η)
    (hpt : ∀ s ∈ Icc a b, ∀ η ∈ closedBall η₀ (r s), g s ≤ (u s η) ^ p * (1 - s / T) ^ α_t) :
    ∫ s in a..b, (unitKoranyiBallVol n).toReal * r s ^ (2 * n + 2) * g s ≤
      ∫ s in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
        (u s η) ^ p * (1 - s / T) ^ α_t * rescaledKoranyiCutoff R m η := by
  let F : ℝ → HeisenbergGroupN n → ℝ := fun s η ↦
    (u (clamp0T T s) η) ^ p * (1 - clamp0T T s / T) ^ α_t * rescaledKoranyiCutoff R m η
  have hF_cont : Continuous (fun q : ℝ × HeisenbergGroupN n ↦ F q.1 q.2) :=
    (((continuous_eval_clamped hT.le hu_cont).rpow_const fun _ ↦ Or.inr hp.le).mul
      ((continuous_const.sub ((continuous_const.max (continuous_fst.min continuous_const)).div_const
        T)).rpow_const fun _ ↦ Or.inr hαt)).mul
      (((contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp
        homeomorphProd.continuous).comp continuous_snd)
  have hF_int := integrable_spaceTime_of_continuous_support hT hF_cont (fun _ _ η hη ↦ by
    dsimp only [F]; rw [rescaledKoranyiCutoff_eq_zero hR hm (le_of_lt (by
      simpa [mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη)), mul_zero])
  rw [show (∫ s in (0 : ℝ)..T, ∫ η, (u s η) ^ p * (1 - s / T) ^ α_t *
      rescaledKoranyiCutoff R m η) = ∫ s in (0 : ℝ)..T, ∫ η, F s η from
    intervalIntegral.integral_congr fun s hs ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      dsimp only [F]; rw [clamp0T_eq_of_mem (uIcc_of_le hT.le ▸ hs)])]
  have hF_nn : ∀ s ∈ Icc 0 T, ∀ η, 0 ≤ F s η := fun s hs η ↦ by
    dsimp only [F]; rw [clamp0T_eq_of_mem hs]; exact mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (hu_nn s hs η) _) (Real.rpow_nonneg (sub_nonneg.mpr
        ((div_le_one hT).mpr hs.2)) _)) (rescaledKoranyiCutoff_nonneg R m η)
  have hsub_s := intervalIntegral_subinterval_le ha hab hb hF_int.2 fun s hs ↦
    integral_nonneg (hF_nn s hs)
  have hpt_s : ∀ s ∈ Icc a b,
      (unitKoranyiBallVol n).toReal * r s ^ (2 * n + 2) * g s ≤ ∫ η, F s η := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 T := ⟨ha.trans hs.1, hs.2.trans hb⟩
    calc (unitKoranyiBallVol n).toReal * r s ^ (2 * n + 2) * g s =
          ∫ _ in closedBall η₀ (r s), g s := by
          rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_eq η₀ (hr_nn s hs)]
      _ ≤ ∫ η in closedBall η₀ (r s), F s η := setIntegral_mono_on
          (integrableOn_const (hs := (volume_closedBall_lt_top η₀ (r s)).ne))
          (hF_int.1 s hs_mem).integrableOn isClosed_closedBall.measurableSet fun η hη ↦ by
            dsimp only [F]; rw [clamp0T_eq_of_mem hs_mem, rescaledKoranyiCutoff_eq_one hR (by
              simpa [mem_closedBall, HeisenbergGroupN.dist_one_right] using hball s hs hη), mul_one]
            exact hpt s hs η hη
      _ ≤ ∫ η, F s η :=
          setIntegral_le_integral (hF_int.1 s hs_mem) (Eventually.of_forall (hF_nn s hs_mem))
  exact (intervalIntegral.integral_mono_on hab hg_int (hF_int.2.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hT.le]; exact Icc_subset_Icc ha hb)) hpt_s).trans hsub_s

/-- Reusable lower bound on the space-time capacity integral for `rescaledSpaceTimeCutoff` at
$R = \sqrt{T}$ derived from `(b2)` on $s \in [16, T / 4]$ and $\overline{B}(\eta_0, \sqrt{s})$. -/
theorem local_capacity_integral_lower_bound {n : ℕ} (hn : 1 ≤ n) {p₁ : ℝ} (hp₁ : 1 < p₁)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c_b2 > 0, ∀ {p₂ γ : ℝ} (hp₂ : 1 < p₂), 0 ≤ γ → γ < 1 →
      -1 < (homDimNat n : ℝ) / 2 + p₂ * (1 - γ - (homDimNat n : ℝ) / 2) →
      ∀ (ℓ m : ℕ), 1 ≤ m → ∀ {η₀ : HeisenbergGroupN n} {m₀ T : ℝ}
      {u₀ : C₀(HeisenbergGroupN n, ℝ)} {u : ℝ → C₀(HeisenbergGroupN n, ℝ)},
      0 < m₀ → max 128 (4 * koranyiNorm η₀ ^ 2 + 4) ≤ T →
      (∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) → (∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ) →
      IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u →
      let Q : ℝ := (homDimNat n : ℝ)
      let α : ℝ := Q / 2 + p₂ * (1 - γ - Q / 2)
      (unitKoranyiBallVol n).toReal * c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ * m₀ ^ (p₁ * p₂) *
          (((T / 4) ^ (α + 1) - 16 ^ (α + 1)) / (α + 1)) ≤
        ∫ t in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
          (u t η) ^ p₂ * rescaledSpaceTimeCutoff T (Real.sqrt T) ℓ m t η := by
  obtain ⟨c_b2, hc_b2, hb2⟩ := mildSolution_lower_bound_b2 hn hp₁ hr₀
  refine ⟨c_b2, hc_b2, fun {p₂ γ} hp₂ hγ₀ hγ₁ hα ℓ m hm {η₀ m₀ T u₀ u} hm₀ hT hu₀_nn hu₀_ball
      hu ↦ ?_⟩
  dsimp only; let Q : ℝ := (homDimNat n : ℝ); let α : ℝ := Q / 2 + p₂ * (1 - γ - Q / 2)
  have hT_128 : 128 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have h16_le : (16 : ℝ) ≤ T / 4 := by linarith
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT_pos hu₀_nn hu
  let c₀ := (unitKoranyiBallVol n).toReal * c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ * m₀ ^ (p₁ * p₂)
  let g : ℝ → ℝ :=
    fun s ↦ c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ * m₀ ^ (p₁ * p₂) * s ^ (p₂ * (1 - γ - Q / 2))
  have hprod_eq : ∀ s ∈ Icc (16 : ℝ) (T / 4),
      (unitKoranyiBallVol n).toReal * Real.sqrt s ^ (2 * n + 2) * g s = c₀ * s ^ α := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    rw [sqrt_pow_homDimNat hs_pos.le]; dsimp [c₀, g, α]; rw [Real.rpow_add hs_pos]; ring
  have hball_lb := ball_capacity_integral_lower_bound (m := m) hT_pos (Real.sqrt_pos.mpr hT_pos)
    hm hp₂0 (Nat.cast_nonneg ℓ) (by norm_num) h16_le (by linarith) (fun s _ ↦ Real.sqrt_nonneg s)
    (fun s hs ↦ closedBall_sqrt_subset hs.2 ((le_max_right _ _).trans hT))
    (((intervalIntegral.intervalIntegrable_rpow' (a := 16) (b := T / 4) hα).const_mul c₀).congr
      fun s hs ↦ (hprod_eq s (by have := uIoc_of_le h16_le ▸ hs; exact ⟨this.1.le,
        this.2⟩)).symm) hu.1 hu_nn fun s hs η hη ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hu_pow := Real.rpow_le_rpow (by positivity) (hb2 hp₂ hγ₀ hγ₁ (by linarith) hu₀_nn
        hu₀_ball hm₀ hu s ⟨hs.1, by linarith [hs.2]⟩ η hη) hp₂0.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _), Real.mul_rpow hc_b2.le
        (Real.rpow_nonneg hm₀.le _), ← Real.rpow_mul hm₀.le, ← Real.rpow_mul hs_pos.le,
        mul_comm (1 - γ - Q / 2) p₂] at hu_pow
      have h1s_pow : (3 / 4 : ℝ) ^ (ℓ : ℝ) ≤ (1 - s / T) ^ (ℓ : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]; exact pow_le_pow_left₀ (by norm_num) (by
          have : s / T ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith [hs.2]); linarith) ℓ
      exact (mul_le_mul hu_pow h1s_pow (by positivity) (Real.rpow_nonneg (hu_nn s ⟨hs_pos.le,
        by linarith [hs.2]⟩ η) _)).trans_eq' (by dsimp [g]; rw [Real.rpow_natCast]; ring)
  have heval : ∫ s in (16 : ℝ)..(T / 4), (unitKoranyiBallVol n).toReal * Real.sqrt s ^ (2 * n + 2) *
      g s = c₀ * (((T / 4) ^ (α + 1) - 16 ^ (α + 1)) / (α + 1)) := by
    rw [intervalIntegral.integral_congr fun s hs ↦ hprod_eq s (uIcc_of_le h16_le ▸ hs),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα)]
  have hrhs_eq : (∫ s in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
        (u s η) ^ p₂ * (1 - s / T) ^ (ℓ : ℝ) * rescaledKoranyiCutoff (Real.sqrt T) m η) =
      ∫ t in (0 : ℝ)..T, ∫ η : HeisenbergGroupN n,
        (u t η) ^ p₂ * rescaledSpaceTimeCutoff T (Real.sqrt T) ℓ m t η :=
    intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae (Eventually.of_forall fun η ↦ by
      simp only [rescaledSpaceTimeCutoff_apply, Real.rpow_natCast, mul_assoc])
  linarith [heval, hball_lb, hrhs_eq]

private lemma log_div_contradiction {A M d Tmin : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hbd : ∀ T ≥ max Tmin 1, A * Real.log (T / d) ≤ M) : False := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hd)) ((M + 1) / A))
  let T : ℝ := max T₀ (max Tmin 1)
  have h1 := hbd T (le_max_right _ _)
  have h2 : M + 1 ≤ A * Real.log (T / d) := (mul_le_mul_of_nonneg_left
    (by simpa using hT₀ T (le_max_left _ _)) hA.le).trans_eq' (by field_simp [hA.ne'])
  linarith

private lemma blowup_nonlocal_le_one {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ r₀ m₀ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hγp₁ : γ * p₁ ≤ 1)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) {η₀ : HeisenbergGroupN n} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hu₀_ball : ∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ)
    (hglob : ∀ T > 0, IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) : False := by
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  let ℓ := Nat.ceil ((p₁ + 1 - γ) / (p₁ - 1)) + 2; let m := Nat.ceil (2 * p₁ / (p₁ - 1)) + 2
  obtain ⟨C₁, hC₁, hcap⟩ := nonlinear_capacity_inequality_nonlocal hn hp₁ hp₂ hγ₀ hγ₁
    (ℓ := ℓ) (m := m) (by omega) (by omega) (ceil_add_two_mul_le hp₁_sub)
    (ceil_add_two_mul_le hp₁_sub)
  obtain ⟨c_b1, hc_b1, hb1⟩ := mildSolution_lower_bound_b1 hn hp₁ hr₀
  let R : ℝ := koranyiNorm η₀ + 1
  have hR : 0 < R := by dsimp [R]; linarith [koranyiNorm_nonneg η₀]
  have hβ_pos := ProbabilityTheory.beta_pos (sub_pos.mpr hγ₁) (by positivity : (0 : ℝ) < ℓ + 1)
  have hexp_nn : 0 ≤ (ℓ : ℝ) + 1 - γ := by linarith
  let c₀ := (unitKoranyiBallVol n).toReal * (c_b1 * m₀ ^ p₁) ^ p₁ * (1 / 2 : ℝ) ^ ((ℓ : ℝ) + 1 - γ)
  let A := (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * c₀
  have hA_pos : 0 < A := by have := unitKoranyiBallVol_toReal_pos n; dsimp [A, c₀]; positivity
  let M_rhs := C₁ * R ^ (homDim n) * (1 + R ^ (-2 * p₁ / (p₁ - 1)))
  refine log_div_contradiction hA_pos (by norm_num : (0 : ℝ) < 10) (Tmin := 20) (M := M_rhs)
    fun T hT_ge ↦ ?_
  have hT : 20 ≤ T := (le_max_left _ _).trans hT_ge
  have hT_pos : 0 < T := by linarith
  have h5_le : (5 : ℝ) ≤ T / 2 := by linarith
  have hu := hglob T hT_pos
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT_pos hu₀_nn hu
  let g : ℝ → ℝ := fun s ↦ (c_b1 * m₀ ^ p₁) ^ p₁ * (1 / 2 : ℝ) ^ ((ℓ : ℝ) + 1 - γ) * s⁻¹
  have hcongr : ∀ s, (unitKoranyiBallVol n).toReal * (1 : ℝ) ^ (2 * n + 2) * g s = c₀ * s⁻¹ :=
    fun s ↦ by dsimp [c₀, g]; ring
  have hball_lb := ball_capacity_integral_lower_bound (m := m) hT_pos hR (by omega) hp₁0 hexp_nn
    (by norm_num) h5_le (by linarith) (fun _ _ ↦ zero_le_one) (fun _ _ η hη ↦ by
      rw [mem_closedBall]; exact (dist_triangle η η₀ 1).trans ((add_le_add (mem_closedBall.mp hη)
        (HeisenbergGroupN.dist_one_right η₀).le).trans_eq (by dsimp [R]; ring)))
    ((intervalIntegrable_const_mul_inv (c := c₀) (by norm_num) h5_le).congr
      fun s _ ↦ (hcongr s).symm) hu.1 hu_nn fun s hs η hη ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hu_pow := Real.rpow_le_rpow (by positivity) (hb1 hp₂ hγ₀ hγ₁ (by linarith) hu₀_nn
        hu₀_ball hm₀ hu s ⟨hs.1, by linarith [hs.2]⟩ η hη) hp₁0.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le, neg_mul] at hu_pow
      have hs_inv : s⁻¹ ≤ s ^ (-(γ * p₁)) := (Real.rpow_neg_one s) ▸
        Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (by linarith)
      have h1s : (1 / 2 : ℝ) ^ ((ℓ : ℝ) + 1 - γ) ≤ (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) :=
        Real.rpow_le_rpow (by norm_num) (by
          have : s / T ≤ 1 / 2 := (div_le_iff₀ hT_pos).mpr (by linarith [hs.2]); linarith) hexp_nn
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_inv (by positivity))
        (by positivity)).trans (mul_le_mul hu_pow h1s (by positivity)
        (Real.rpow_nonneg (hu_nn s ⟨hs_pos.le, by linarith [hs.2]⟩ η) _)) |>.trans_eq'
        (by dsimp [g]; ring)
  have heval : ∫ s in (5 : ℝ)..(T / 2), (unitKoranyiBallVol n).toReal * (1 : ℝ) ^ (2 * n + 2) *
      g s = c₀ * Real.log (T / 10) := by
    rw [intervalIntegral.integral_congr fun s _ ↦ hcongr s,
      intervalIntegral_const_mul_inv (by norm_num) h5_le, show (T / 2) / 5 = T / 10 by ring]
  have hineq := hcap hT_pos hR hu₀_nn hu
  have hinit_nn : 0 ≤ ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η :=
    integral_nonneg fun η ↦ mul_nonneg (hu₀_nn η) (rescaledKoranyiCutoff_nonneg R m η)
  have hmul := mul_le_mul_of_nonneg_left (heval.symm.le.trans hball_lb) (by positivity :
    0 ≤ (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ))
  have hexp1 : 1 - (p₁ + 1 - γ) / (p₁ - 1) ≤ 1 - γ := by
    rw [show 1 - (p₁ + 1 - γ) / (p₁ - 1) = -(2 - γ) / (p₁ - 1) by field_simp [hp₁_sub.ne']; ring]
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hp₁_sub.le).trans (sub_nonneg.mpr hγ₁.le)
  have hexp2 : 1 - (1 - γ) / (p₁ - 1) ≤ 1 - γ := by
    linarith [(le_div_iff₀ hp₁_sub).mpr (by nlinarith : γ * (p₁ - 1) ≤ 1 - γ)]
  have hsum : T ^ (1 - (p₁ + 1 - γ) / (p₁ - 1)) + T ^ (1 - (1 - γ) / (p₁ - 1)) *
      R ^ (-2 * p₁ / (p₁ - 1)) ≤ T ^ (1 - γ) * (1 + R ^ (-2 * p₁ / (p₁ - 1))) := by
    nlinarith [Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) hexp1,
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) hexp2,
      Real.rpow_nonneg hR.le (-2 * p₁ / (p₁ - 1))]
  have hsc := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₁.le (Real.rpow_nonneg hR.le (homDim n)))
  exact le_of_mul_le_mul_left (by dsimp [A, M_rhs] at *; linarith)
    (Real.rpow_pos_of_pos hT_pos (1 - γ))

private lemma blowup_nonlocal_pGamma {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ r₀ m₀ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hpG : p₁ ≤ pGamma n γ)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) {η₀ : HeisenbergGroupN n} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hu₀_ball : ∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ)
    (hglob : ∀ T > 0, IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) : False := by
  let Q : ℝ := (homDimNat n : ℝ)
  have hQ_ge : 4 ≤ Q := by
    change 4 ≤ ((2 * n + 2 : ℕ) : ℝ); push_cast; linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)]
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  let ℓ := Nat.ceil ((p₁ + 1 - γ) / (p₁ - 1)) + 2; let m := Nat.ceil (2 * p₁ / (p₁ - 1)) + 2
  obtain ⟨C₁, hC₁, hcap⟩ := nonlinear_capacity_inequality_nonlocal hn hp₁ hp₂ hγ₀ hγ₁
    (ℓ := ℓ) (m := m) (by omega) (by omega) (ceil_add_two_mul_le hp₁_sub)
    (ceil_add_two_mul_le hp₁_sub)
  obtain ⟨c_b2, hc_b2, hb2⟩ := mildSolution_lower_bound_b2 hn hp₁ hr₀
  have hβ_pos := ProbabilityTheory.beta_pos (sub_pos.mpr hγ₁) (by positivity : (0 : ℝ) < ℓ + 1)
  have hexp_nn : 0 ≤ (ℓ : ℝ) + 1 - γ := by linarith
  have hexp_ge : -1 - Q / 2 ≤ p₁ * (1 - γ - Q / 2) := by
    have hden : 0 < Q - 2 + 2 * γ := by linarith
    rw [pGamma_def] at hpG
    have hcancel : Q / 2 + (1 + 2 * (2 - γ) / (Q - 2 + 2 * γ)) * (1 - γ - Q / 2) = -1 := by
      field_simp [hden.ne']; ring
    linarith [mul_le_mul_of_nonpos_right hpG (by linarith : 1 - γ - Q / 2 ≤ 0)]
  let c₀ := (unitKoranyiBallVol n).toReal * (c_b2 * m₀ ^ p₁) ^ p₁ * (3 / 4 : ℝ) ^ ((ℓ : ℝ) + 1 - γ)
  let A := (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * c₀
  have hA_pos : 0 < A := by have := unitKoranyiBallVol_toReal_pos n; dsimp [A, c₀]; positivity
  refine log_div_contradiction hA_pos (by norm_num : (0 : ℝ) < 64)
    (Tmin := max 128 (4 * koranyiNorm η₀ ^ 2 + 4)) (M := 2 * C₁) fun T hT_ge ↦ ?_
  have hT : max 128 (4 * koranyiNorm η₀ ^ 2 + 4) ≤ T := (le_max_left _ _).trans hT_ge
  have hT_pos : 0 < T := by linarith [(le_max_left _ _).trans hT]
  have h16_le : (16 : ℝ) ≤ T / 4 := by linarith [(le_max_left _ _).trans hT]
  have hu := hglob T hT_pos
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT_pos hu₀_nn hu
  let g : ℝ → ℝ :=
    fun s ↦ (c_b2 * m₀ ^ p₁) ^ p₁ * (3 / 4 : ℝ) ^ ((ℓ : ℝ) + 1 - γ) * s ^ (-1 - Q / 2)
  have hprod_eq : ∀ s ∈ Icc (16 : ℝ) (T / 4),
      (unitKoranyiBallVol n).toReal * Real.sqrt s ^ (2 * n + 2) * g s = c₀ * s⁻¹ := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    rw [sqrt_pow_homDimNat hs_pos.le, ← Real.rpow_neg_one s,
      show (-1 : ℝ) = Q / 2 + (-1 - Q / 2) by ring, Real.rpow_add hs_pos]; dsimp [c₀, g]; ring
  have hball_lb := ball_capacity_integral_lower_bound (m := m) hT_pos (Real.sqrt_pos.mpr hT_pos)
    (by omega) hp₁0 hexp_nn (by norm_num) h16_le (by linarith) (fun s _ ↦ Real.sqrt_nonneg s)
    (fun s hs ↦ closedBall_sqrt_subset hs.2 ((le_max_right _ _).trans hT))
    ((intervalIntegrable_const_mul_inv (c := c₀) (by norm_num) h16_le).congr
      fun s hs ↦ (hprod_eq s (by have := uIoc_of_le h16_le ▸ hs; exact ⟨this.1.le,
        this.2⟩)).symm) hu.1 hu_nn fun s hs η hη ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hu_pow := Real.rpow_le_rpow (by positivity) (hb2 hp₂ hγ₀ hγ₁ (by linarith) hu₀_nn
        hu₀_ball hm₀ hu s ⟨hs.1, by linarith [hs.2]⟩ η hη) hp₁0.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le, mul_comm (1 - γ - Q / 2) p₁] at hu_pow
      have hs_rpow := Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1] : 1 ≤ s) hexp_ge
      have h1s : (3 / 4 : ℝ) ^ ((ℓ : ℝ) + 1 - γ) ≤ (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) :=
        Real.rpow_le_rpow (by norm_num) (by
          have : s / T ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith [hs.2]); linarith) hexp_nn
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_rpow (by positivity))
        (by positivity)).trans (mul_le_mul hu_pow h1s (by positivity)
        (Real.rpow_nonneg (hu_nn s ⟨hs_pos.le, by linarith [hs.2]⟩ η) _)) |>.trans_eq'
        (by dsimp [g]; ring)
  have heval : ∫ s in (16 : ℝ)..(T / 4), (unitKoranyiBallVol n).toReal * Real.sqrt s ^ (2 * n + 2) *
      g s = c₀ * Real.log (T / 64) := by
    rw [intervalIntegral.integral_congr fun s hs ↦ hprod_eq s (uIcc_of_le h16_le ▸ hs),
      intervalIntegral_const_mul_inv (by norm_num) h16_le, show (T / 4) / 16 = T / 64 by ring]
  have hineq := hcap hT_pos (Real.sqrt_pos.mpr hT_pos) hu₀_nn hu
  have hinit_nn : 0 ≤ ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff (Real.sqrt T) m η :=
    integral_nonneg fun η ↦ mul_nonneg (hu₀_nn η) (rescaledKoranyiCutoff_nonneg (Real.sqrt T) m η)
  have hmul := mul_le_mul_of_nonneg_left (heval.symm.le.trans hball_lb) (by positivity :
    0 ≤ (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ))
  have hexp_le : Q / 2 - (2 - γ) / (p₁ - 1) ≤ 1 - γ := by
    have hden : 0 < Q - 2 + 2 * γ := by linarith
    rw [pGamma_def] at hpG
    have h2 : (p₁ - 1) * (Q - 2 + 2 * γ) ≤ 2 * (2 - γ) := (le_div_iff₀ hden).mp (by linarith)
    linarith [(le_div_iff₀ hp₁_sub).mpr (by linarith : (Q / 2 - (1 - γ)) * (p₁ - 1) ≤ 2 - γ)]
  have hrhs_le := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [(le_max_left _ _).trans hT] : 1 ≤ T) hexp_le) (by positivity : 0 ≤ 2 * C₁)
  rw [← cap_rhs_nonlocal_sqrt hp₁ hT_pos (C := C₁) (γ := γ)] at hrhs_le
  exact le_of_mul_le_mul_left (by dsimp [A] at *; linarith)
    (Real.rpow_pos_of_pos hT_pos (1 - γ))

private lemma blowup_local_p2Star {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ r₀ m₀ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp2 : p₂ ≤ p2Star n)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) {η₀ : HeisenbergGroupN n} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu₀_nn : ∀ η, 0 ≤ u₀ η)
    (hu₀_ball : ∀ ξ ∈ closedBall η₀ r₀, m₀ ≤ u₀ ξ)
    (hglob : ∀ T > 0, IsMildSolutionOn hn hp₁ hp₂ γ u₀ T u) : False := by
  let Q : ℝ := (homDimNat n : ℝ)
  have hQ_ge : 4 ≤ Q := by
    change 4 ≤ ((2 * n + 2 : ℕ) : ℝ); push_cast; linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)]
  have hQ_pos : 0 < Q := by linarith
  have hp₂_sub : 0 < p₂ - 1 := sub_pos.mpr hp₂
  let ℓ := Nat.ceil (p₂ / (p₂ - 1)) + 2; let m := Nat.ceil (2 * p₂ / (p₂ - 1)) + 2
  obtain ⟨C₂, hC₂, hcap⟩ := nonlinear_capacity_inequality_local hn hp₁ hp₂ hγ₀ hγ₁
    (ℓ := ℓ) (m := m) (by omega) (by omega) (ceil_add_two_mul_le hp₂_sub)
    (ceil_add_two_mul_le hp₂_sub)
  obtain ⟨c_b2, hc_b2, hlb⟩ := local_capacity_integral_lower_bound hn hp₁ hr₀
  let α : ℝ := Q / 2 + p₂ * (1 - γ - Q / 2)
  have hα : -1 < α := by
    have hstar : Q / 2 + p2Star n * (1 - γ - Q / 2) = (1 + 2 / Q) * (1 - γ) - 1 := by
      rw [p2Star_def, show (homDimNat n : ℝ) = Q from rfl]; field_simp [hQ_pos.ne']; ring
    have hmul := mul_le_mul_of_nonpos_right hp2 (by linarith : 1 - γ - Q / 2 ≤ 0)
    linarith [mul_pos (by positivity : 0 < 1 + 2 / Q) (sub_pos.mpr hγ₁),
      show (1 + 2 / Q) * (1 - γ) - 1 ≤ α by dsimp [α]; rw [← hstar]; linarith]
  have hα1 : 0 < α + 1 := by linarith
  let B_loc : ℝ := (1 / 2) * ((unitKoranyiBallVol n).toReal * c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ *
    m₀ ^ (p₁ * p₂)) / (α + 1)
  have hB_pos : 0 < B_loc := by have := unitKoranyiBallVol_toReal_pos n; dsimp [B_loc]; positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop hα1).comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)))
    (16 ^ (α + 1) + (2 * C₂ + 1) / B_loc))
  let T : ℝ := max T₀ (max 128 (4 * koranyiNorm η₀ ^ 2 + 4))
  have hT : max 128 (4 * koranyiNorm η₀ ^ 2 + 4) ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith [(le_max_left _ _).trans hT]
  have hlb_T := hlb hp₂ hγ₀ hγ₁ hα ℓ m (by omega) hm₀ hT hu₀_nn hu₀_ball (hglob T hT_pos)
  have hineq := hcap hT_pos (Real.sqrt_pos.mpr hT_pos) hu₀_nn (hglob T hT_pos)
  have hinit_nn : 0 ≤ ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff (Real.sqrt T) m η :=
    integral_nonneg fun η ↦ mul_nonneg (hu₀_nn η) (rescaledKoranyiCutoff_nonneg (Real.sqrt T) m η)
  have hmul := mul_le_mul_of_nonneg_left hlb_T (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hB_eq : B_loc * ((T / 4) ^ (α + 1) - 16 ^ (α + 1)) = (1 / 2) * ((unitKoranyiBallVol
      n).toReal * c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ * m₀ ^ (p₁ * p₂) *
      (((T / 4) ^ (α + 1) - 16 ^ (α + 1)) / (α + 1))) := by dsimp [B_loc]; ring
  have hexp_le : Q / 2 - 1 / (p₂ - 1) ≤ 0 := by
    rw [p2Star_def, show (homDimNat n : ℝ) = Q from rfl] at hp2
    linarith [(le_div_iff₀ hp₂_sub).mpr (by
      linarith [(le_div_iff₀ hQ_pos).mp (by linarith : p₂ - 1 ≤ 2 / Q)] : (Q / 2) * (p₂ - 1) ≤ 1)]
  have hpow : T ^ (Q / 2 - 1 / (p₂ - 1)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [(le_max_left _ _).trans hT] : 1 ≤ T)
      hexp_le
  have hrhs_le := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * C₂)
  rw [← cap_rhs_local_sqrt hp₂ hT_pos (C := C₂)] at hrhs_le
  have hT₀_T : 16 ^ (α + 1) + (2 * C₂ + 1) / B_loc ≤ (T / 4) ^ (α + 1) := by
    simpa using hT₀ T (le_max_left _ _)
  have hpow_gt : 2 * C₂ + 1 ≤ B_loc * ((T / 4) ^ (α + 1) - 16 ^ (α + 1)) :=
    (mul_le_mul_of_nonneg_left (by linarith) hB_pos.le).trans_eq' (by field_simp [hB_pos.ne'])
  dsimp only [Q, α] at hmul hB_eq ⊢; linarith

/-- **Theorem 1.4 (Finite-time blow-up)**: for $n \ge 1$, $p_1, p_2 > 1$,
$\gamma \in [0, 1)$, and nontrivial nonnegative initial data $u_0 \in C_0(\mathbf{H}_n)$,
if $p_1 \le p_1^*(n, \gamma)$ or $p_2 \le p_2^*(n)$, then the maximal mild solution blows up in
finite time ($T_{\max} < \infty$ with $\|u\|_{L^\infty((0, t), L^\infty(\mathbf{H}_n))} \to \infty$
as $t \to T_{\max}^-$) (`FK22072025.tex`, lines 233–236 and Section 4). -/
theorem blowup_theorem {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (u₀ : C₀(HeisenbergGroupN n, ℝ)) (hu₀_nn : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η)
    (hu₀_ne : ∃ η₀ : HeisenbergGroupN n, u₀ η₀ ≠ 0)
    (hcrit : ENNReal.ofReal p₁ ≤ p1StarENNReal n γ ∨ p₂ ≤ p2Star n) :
    let Tmax := maximalExistenceTime hn
      (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
      (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀
    let u := maximalMildSolution hn hp₁ hp₂ γ u₀
    Tmax < ⊤ ∧
      Tendsto (fun t : ℝ ↦ sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t))
        (𝓝[<] Tmax.toReal) atTop ∧
      liminf (fun t : ℝ ↦ ENNReal.ofReal (sSup ((fun s : ℝ ↦ ‖u s‖) '' Ioo 0 t)))
        (𝓝[<] Tmax.toReal) = ⊤ := by
  dsimp only; have hloc := local_existence_theorem hn hp₁ hp₂ hγ₁ u₀
  suffices hnot_top : maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁) hp₁
      (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ u₀ ≠
      ⊤ from hloc.2.2.2.2.1.elim (fun ⟨htop, _⟩ ↦ absurd htop hnot_top) id
  intro htop
  have hglob : ∀ T > 0, IsMildSolutionOn hn hp₁ hp₂ γ u₀ T (maximalMildSolution hn hp₁ hp₂ γ u₀) :=
    fun T hT ↦ hloc.2.2.1 T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)
  obtain ⟨η₀, r₀, m₀, hr₀, hm₀, hu₀_ball⟩ := exists_ball_lower_bound_of_nonneg_ne hu₀_nn hu₀_ne
  rcases hcrit with hp1_crit | hp2_crit
  · rcases (ofReal_le_p1StarENNReal_iff hγ₀ hγ₁).mp hp1_crit with hγp₁ | hpG
    · exact blowup_nonlocal_le_one hn hp₁ hp₂ hγ₀ hγ₁ hγp₁ hr₀ hm₀ hu₀_nn hu₀_ball hglob
    · exact blowup_nonlocal_pGamma hn hp₁ hp₂ hγ₀ hγ₁ hpG hr₀ hm₀ hu₀_nn hu₀_ball hglob
  · exact blowup_local_p2Star hn hp₁ hp₂ hγ₀ hγ₁ hp2_crit hr₀ hm₀ hu₀_nn hu₀_ball hglob

end BlowUp

end Papers.arxiv_2507_16411
