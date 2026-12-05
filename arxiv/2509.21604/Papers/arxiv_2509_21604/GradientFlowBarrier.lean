module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2509_21604.TubularNeighborhood

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tubular Capture and Gradient-Flow Lower Barrier (`Lemmas 2.4–2.5`)

Tubular neighborhood capture near the regular zero hypersurface $\Sigma_0 \subset D$ and the
gradient-flow lower barrier for $|\Omega(x)|$ away from $U_\Theta(\Sigma_0)$, following
Alexey Elokhin, *Asymptotics for a class of singular integrals of quotients with highly degenerate
denominators* (`arXiv:2509.21604v1`), Section 2 (`Lemma 2.4`, and
`Lemma 2.5`).

## Main declarations

* `Papers.arxiv_2509_21604.mem_tubularNeighborhood_of_infDist_le`: tubular capture lemma showing
  that `x \in D \setminus \{0\}` with `\mathrm{dist}(x, \Sigma_0) \leq \alpha \|x\|^q` belongs to
  `U_\Theta(\Sigma_0)` (`Lemma 2.4`).
* `Papers.arxiv_2509_21604.gradientFlow_barrier_rpow`: gradient-flow lower barrier
  `|\Omega(x)| \geq C \|x\|^{2q}` on `B_s \setminus U_\Theta(\Sigma_0)` (`Lemma 2.5`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section TubularCapture

variable {d : ℕ}

/-- Second-order Taylor remainder bound for a `C^2` scalar function `Ω` on
`EuclideanSpace ℝ (Fin d)` using a local Lipschitz constant `L_grad` on `Metric.closedBall a R`. -/
private lemma abs_sub_taylor_one_le {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 2 Ω)
    {a w : EuclideanSpace ℝ (Fin d)} {R L_grad : ℝ} (hwR : ‖w‖ ≤ R) (hL : 0 ≤ L_grad)
    (hlip : ∀ z ∈ Metric.closedBall a R, ‖gradient Ω z - gradient Ω a‖ ≤ L_grad * ‖z - a‖) :
    |Ω (a + w) - (Ω a + inner ℝ (gradient Ω a) w)| ≤ L_grad * ‖w‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Ω (a + t • w)
  have hgrad_cont : Continuous (gradient Ω) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (gradient Ω (a + t • w)) w) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ a + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add a
    have h2 : HasGradientAt Ω (gradient Ω (a + t • w)) (a + t • w) :=
      ((hΩ.differentiable (by decide)).differentiableAt (x := a + t • w)).hasGradientAt
    have h3 := h2.hasFDerivAt.comp_hasDerivAt t h1
    change HasDerivAt φ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient Ω (a + t • w)) w) t at h3
    simpa [InnerProductSpace.toDual_apply_apply] using h3
  have hcont : Continuous (fun t : ℝ ↦ inner ℝ (gradient Ω (a + t • w)) w) :=
    Continuous.inner (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  have hφ1 : φ 1 = Ω (a + w) := by simp [φ]
  have hφ0 : φ 0 = Ω a := by simp [φ]
  have hconst : (∫ _ in (0 : ℝ)..1, inner ℝ (gradient Ω a) w) = inner ℝ (gradient Ω a) w := by
    simp
  have hdiff : φ 1 - (φ 0 + inner ℝ (gradient Ω a) w) =
      (φ 1 - φ 0) - inner ℝ (gradient Ω a) w := by ring
  rw [← hφ1, ← hφ0, hdiff, ← hftc, ← hconst,
    ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc ‖∫ t in Ioc (0 : ℝ) 1,
          (inner ℝ (gradient Ω (a + t • w)) w - inner ℝ (gradient Ω a) w)‖
      ≤ ∫ t in Ioc (0 : ℝ) 1,
          ‖inner ℝ (gradient Ω (a + t • w)) w - inner ℝ (gradient Ω a) w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (L_grad * ‖w‖ ^ 2) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc ?_
        · exact ((hcont.sub continuous_const).norm).integrableOn_Ioc
        · intro t ht
          rw [Real.norm_eq_abs, ← inner_sub_left]
          have hmem : a + t • w ∈ Metric.closedBall a R := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos ht.1]
            nlinarith [ht.2, norm_nonneg w]
          calc |inner ℝ (gradient Ω (a + t • w) - gradient Ω a) w|
              ≤ ‖gradient Ω (a + t • w) - gradient Ω a‖ * ‖w‖ := abs_real_inner_le_norm _ _
            _ ≤ (L_grad * ‖(a + t • w) - a‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (hlip _ hmem) (norm_nonneg w)
            _ = L_grad * (|t| * ‖w‖) * ‖w‖ := by
                rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            _ ≤ L_grad * (1 * ‖w‖) * ‖w‖ := by
                have ht1 : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
                gcongr
            _ = L_grad * ‖w‖ ^ 2 := by ring
    _ = L_grad * ‖w‖ ^ 2 := by simp

private lemma dist_min_zeroSet_orth_gradient
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {a x : EuclideanSpace ℝ (Fin d)} (haD : a ∈ D) (ha_zero : Ω a = 0)
    (ha_grad_pos : 0 < ‖gradient Ω a‖)
    (ha_min : ∀ y ∈ zeroLevelSet Ω ∩ D, dist x a ≤ dist x y) :
    x - a ∈ Submodule.span ℝ {gradient Ω a} := by
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {gradient Ω a})]
  intro v hv
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let N := gradient Ω a
  have hN_pos : 0 < ‖N‖ := ha_grad_pos
  obtain ⟨r_a, hr_a_pos, hr_a_sub⟩ := Metric.isOpen_iff.mp hD_open a haD
  obtain ⟨r₁, hr₁_def⟩ : ∃ r : ℝ, r = min r_a 1 := ⟨_, rfl⟩
  have hr₁_pos : 0 < r₁ := by rw [hr₁_def]; exact lt_min hr_a_pos zero_lt_one
  have hr₁_le_ra : r₁ ≤ r_a := by rw [hr₁_def]; exact min_le_left _ _
  have hgrad_cd : ContDiff ℝ 1 (gradient Ω) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5))
  have hDf_cont : Continuous (fderiv ℝ (gradient Ω)) :=
    (hgrad_cd.fderiv_right (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  obtain ⟨B_df, hB_df⟩ :=
    (isCompact_closedBall a r₁).exists_bound_of_continuousOn hDf_cont.continuousOn
  obtain ⟨L_grad, hL_def⟩ : ∃ c : ℝ, c = max B_df 0 + 1 := ⟨_, rfl⟩
  have hL_pos : 0 < L_grad := by rw [hL_def]; positivity
  have hlip : ∀ z ∈ Metric.closedBall a r₁, ‖gradient Ω z - gradient Ω a‖ ≤ L_grad * ‖z - a‖ := by
    intro z hz
    have hconv := (convex_closedBall a r₁).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hgrad_cd.differentiable (by decide)).differentiableAt)
      (fun w hw ↦ le_trans (hB_df w hw) (by linarith [le_max_left B_df 0]))
      (Metric.mem_closedBall_self hr₁_pos.le) hz
    exact le_trans hconv (mul_le_mul_of_nonneg_right
      (by rw [hL_def]; linarith [le_max_left B_df 0]) (norm_nonneg _))
  obtain ⟨C_s, hCs_def⟩ : ∃ c : ℝ, c = (2 * L_grad * (‖v‖ ^ 2 + 1)) / ‖N‖ ^ 2 := ⟨_, rfl⟩
  have hCs_pos : 0 < C_s := by rw [hCs_def]; positivity
  have hsign_of_small : ∀ t : ℝ, t ≠ 0 →
      |t| * ‖v‖ + (C_s * t ^ 2) * ‖N‖ < r₁ →
      2 * L_grad * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2) < L_grad →
      ∃ s ∈ Icc (-(C_s * t ^ 2)) (C_s * t ^ 2),
        Ω (a + t • v + s • N) = 0 := by
    intro t ht0 hsmall hquad
    obtain ⟨s₀, hs₀_def⟩ : ∃ c : ℝ, c = C_s * t ^ 2 := ⟨_, rfl⟩
    have hs₀_pos : 0 < s₀ := by rw [hs₀_def]; positivity
    have h_eval : ∀ s ∈ Icc (-s₀) s₀,
        |Ω (a + t • v + s • N) - s * ‖N‖ ^ 2| ≤
          L_grad * (2 * (t ^ 2 * ‖v‖ ^ 2 + s ^ 2 * ‖N‖ ^ 2)) := by
      intro s hs
      let w := t • v + s • N
      have hwR : ‖w‖ ≤ r₁ := by
        calc ‖t • v + s • N‖ ≤ ‖t • v‖ + ‖s • N‖ := norm_add_le _ _
          _ = |t| * ‖v‖ + |s| * ‖N‖ := by simp [norm_smul, Real.norm_eq_abs]
          _ ≤ |t| * ‖v‖ + s₀ * ‖N‖ := by
              have habs_s : |s| ≤ s₀ := abs_le.mpr hs
              gcongr
          _ ≤ r₁ := by rw [hs₀_def]; exact hsmall.le
      have htay := abs_sub_taylor_one_le (hΩ.of_le (by norm_cast)) hwR hL_pos.le hlip
      have hlin : Ω a + inner ℝ (gradient Ω a) w = s * ‖N‖ ^ 2 := by
        rw [ha_zero, zero_add]
        change inner ℝ N (t • v + s • N) = s * ‖N‖ ^ 2
        rw [inner_add_right, inner_smul_right, inner_smul_right, hv, mul_zero, zero_add,
          real_inner_self_eq_norm_sq]
      have hw_sq : ‖w‖ ^ 2 ≤ 2 * (t ^ 2 * ‖v‖ ^ 2 + s ^ 2 * ‖N‖ ^ 2) := by
        have htri : ‖w‖ ≤ |t| * ‖v‖ + |s| * ‖N‖ := by
          calc ‖t • v + s • N‖ ≤ ‖t • v‖ + ‖s • N‖ := norm_add_le _ _
            _ = |t| * ‖v‖ + |s| * ‖N‖ := by simp [norm_smul, Real.norm_eq_abs]
        have hsq1 : ‖w‖ ^ 2 ≤ (|t| * ‖v‖ + |s| * ‖N‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 : (|t| * ‖v‖ + |s| * ‖N‖) ^ 2 ≤
            2 * ((|t| * ‖v‖) ^ 2 + (|s| * ‖N‖) ^ 2) := by
          have := sq_nonneg (|t| * ‖v‖ - |s| * ‖N‖)
          linarith [show (|t| * ‖v‖ + |s| * ‖N‖) ^ 2 + (|t| * ‖v‖ - |s| * ‖N‖) ^ 2 =
            2 * ((|t| * ‖v‖) ^ 2 + (|s| * ‖N‖) ^ 2) by ring]
        have hsq3 : (|t| * ‖v‖) ^ 2 + (|s| * ‖N‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 + s ^ 2 * ‖N‖ ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs]
        linarith
      have hadd : a + w = a + t • v + s • N := by simp [w, add_assoc]
      rw [hadd, hlin] at htay
      exact le_trans htay (mul_le_mul_of_nonneg_left hw_sq hL_pos.le)
    have hpos_val : 0 < Ω (a + t • v + s₀ • N) := by
      have h1 := (abs_sub_le_iff.mp (h_eval s₀ ⟨by linarith, le_rfl⟩)).2
      have hsN : s₀ * ‖N‖ ^ 2 = 2 * L_grad * (‖v‖ ^ 2 + 1) * t ^ 2 := by
        rw [hs₀_def, hCs_def]; field_simp
      have hrhs : L_grad * (2 * (t ^ 2 * ‖v‖ ^ 2 + s₀ ^ 2 * ‖N‖ ^ 2)) =
          2 * L_grad * t ^ 2 * ‖v‖ ^ 2 + 2 * L_grad * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2) * t ^ 2 := by
        rw [hs₀_def]; ring
      have hstrict : L_grad * (2 * (t ^ 2 * ‖v‖ ^ 2 + s₀ ^ 2 * ‖N‖ ^ 2)) < s₀ * ‖N‖ ^ 2 := by
        rw [hsN, hrhs]
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have hLt2_pos : 0 < L_grad * t ^ 2 := mul_pos hL_pos ht2_pos
        have hstep := add_lt_add_left (mul_lt_mul_of_pos_right hquad ht2_pos)
          (2 * L_grad * t ^ 2 * ‖v‖ ^ 2)
        have hdist : 2 * L_grad * (‖v‖ ^ 2 + 1) * t ^ 2 =
            2 * L_grad * t ^ 2 + 2 * L_grad * t ^ 2 * ‖v‖ ^ 2 := by ring
        linarith
      linarith
    have hneg_val : Ω (a + t • v + (-s₀) • N) < 0 := by
      have h1 := (abs_sub_le_iff.mp (h_eval (-s₀) ⟨le_rfl, by linarith⟩)).1
      have hsN : (-s₀) * ‖N‖ ^ 2 = -(2 * L_grad * (‖v‖ ^ 2 + 1) * t ^ 2) := by
        rw [hs₀_def, hCs_def]; field_simp
      have hrhs : L_grad * (2 * (t ^ 2 * ‖v‖ ^ 2 + (-s₀) ^ 2 * ‖N‖ ^ 2)) =
          2 * L_grad * t ^ 2 * ‖v‖ ^ 2 + 2 * L_grad * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2) * t ^ 2 := by
        rw [hs₀_def]; ring
      have hstrict : L_grad * (2 * (t ^ 2 * ‖v‖ ^ 2 + (-s₀) ^ 2 * ‖N‖ ^ 2)) <
          2 * L_grad * (‖v‖ ^ 2 + 1) * t ^ 2 := by
        rw [hrhs]
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have hLt2_pos : 0 < L_grad * t ^ 2 := mul_pos hL_pos ht2_pos
        have hstep := add_lt_add_left (mul_lt_mul_of_pos_right hquad ht2_pos)
          (2 * L_grad * t ^ 2 * ‖v‖ ^ 2)
        have hdist : 2 * L_grad * (‖v‖ ^ 2 + 1) * t ^ 2 =
            2 * L_grad * t ^ 2 + 2 * L_grad * t ^ 2 * ‖v‖ ^ 2 := by ring
        linarith
      linarith
    have hcont_s : Continuous (fun s : ℝ ↦ Ω (a + t • v + s • N)) :=
      hΩ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hivt := intermediate_value_Icc (show -s₀ ≤ s₀ by linarith) hcont_s.continuousOn
    rw [hs₀_def] at hivt hneg_val hpos_val
    exact hivt ⟨hneg_val.le, hpos_val.le⟩
  have hinner_le_of_sign : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      sgn * inner ℝ (x - a) v ≤ 0 := by
    intro sgn hsgn
    by_contra hpos_inner
    push Not at hpos_inner
    obtain ⟨δ_t, hδt_def⟩ : ∃ δ : ℝ, δ = min 1 (min (r₁ / (2 * (‖v‖ + C_s * ‖N‖ + 1)))
        (min (1 / (2 * C_s * ‖N‖ + 1))
          ((sgn * inner ℝ (x - a) v) /
            (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1)))) := ⟨_, rfl⟩
    have hδt_pos : 0 < δ_t := by
      rw [hδt_def]
      exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hδt_le_one : δ_t ≤ 1 := by rw [hδt_def]; exact min_le_left _ _
    have hδt_le_r₁ : δ_t ≤ r₁ / (2 * (‖v‖ + C_s * ‖N‖ + 1)) := by
      rw [hδt_def]; exact le_trans (min_le_right 1 _) (min_le_left _ _)
    have hδt_le_half : δ_t ≤ 1 / (2 * C_s * ‖N‖ + 1) := by
      rw [hδt_def]
      exact le_trans (min_le_right 1 _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδt_le_inner : δ_t ≤ (sgn * inner ℝ (x - a) v) /
        (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1) := by
      rw [hδt_def]
      exact le_trans (min_le_right 1 _) (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨t, ht_def⟩ : ∃ c : ℝ, c = sgn * δ_t := ⟨_, rfl⟩
    have ht0 : t ≠ 0 := by rcases hsgn with rfl | rfl <;> simp [ht_def, hδt_pos.ne']
    have habs_t : |t| = δ_t := by rcases hsgn with rfl | rfl <;> simp [ht_def, abs_of_pos hδt_pos]
    have ht2_le : t ^ 2 ≤ δ_t := by
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ = δ_t ^ 2 := by rw [habs_t]
        _ ≤ δ_t * 1 := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hδt_le_one hδt_pos.le
        _ = δ_t := mul_one _
    have hsmall : |t| * ‖v‖ + (C_s * t ^ 2) * ‖N‖ < r₁ := by
      rw [habs_t]
      have h2 : δ_t * (‖v‖ + C_s * ‖N‖ + 1) ≤ r₁ / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖v‖ + C_s * ‖N‖ + 1))).mp hδt_le_r₁
        linarith
      have hterm : (C_s * t ^ 2) * ‖N‖ ≤ δ_t * (C_s * ‖N‖) := by
        calc (C_s * t ^ 2) * ‖N‖ = (C_s * ‖N‖) * t ^ 2 := by ring
          _ ≤ (C_s * ‖N‖) * δ_t := mul_le_mul_of_nonneg_left ht2_le (by positivity)
          _ = δ_t * (C_s * ‖N‖) := by ring
      have hδ_nn : 0 ≤ δ_t := hδt_pos.le
      linarith [show 0 < r₁ from hr₁_pos]
    have hquad : 2 * L_grad * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2) < L_grad := by
      have hdenom_pos : 0 < 2 * C_s * ‖N‖ + 1 := by positivity
      have h2 : δ_t * (2 * C_s * ‖N‖ + 1) ≤ 1 := (le_div_iff₀ hdenom_pos).mp hδt_le_half
      have h3 : C_s * ‖N‖ * δ_t ≤ 1 / 2 := by
        have hδ_nn : 0 ≤ δ_t := hδt_pos.le
        linarith
      have h4 : (C_s * ‖N‖ * δ_t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have h5 : 2 * C_s ^ 2 * ‖N‖ ^ 2 * t ^ 2 ≤ 1 / 2 := by
        have hsq_le : t ^ 2 ≤ δ_t ^ 2 := by rw [← sq_abs, habs_t]
        calc 2 * C_s ^ 2 * ‖N‖ ^ 2 * t ^ 2
            ≤ 2 * C_s ^ 2 * ‖N‖ ^ 2 * δ_t ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = 2 * (C_s * ‖N‖ * δ_t) ^ 2 := by ring
          _ ≤ 2 * (1 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h4 two_pos.le
          _ = 1 / 2 := by norm_num
      have h6 : 2 * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2) < 1 := by linarith
      calc 2 * L_grad * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2)
          = L_grad * (2 * (C_s ^ 2 * t ^ 2 * ‖N‖ ^ 2)) := by ring
        _ < L_grad * 1 := mul_lt_mul_of_pos_left h6 hL_pos
        _ = L_grad := mul_one L_grad
    obtain ⟨s, hs_mem, hs_zero⟩ := hsign_of_small t ht0 hsmall hquad
    obtain ⟨y, hy_def⟩ : ∃ z : EuclideanSpace ℝ (Fin d), z = a + t • v + s • N := ⟨_, rfl⟩
    have hyD : y ∈ D := by
      apply hr_a_sub
      rw [Metric.mem_ball, dist_eq_norm, (show y - a = t • v + s • N by rw [hy_def]; abel)]
      calc ‖t • v + s • N‖ ≤ ‖t • v‖ + ‖s • N‖ := norm_add_le _ _
        _ = |t| * ‖v‖ + |s| * ‖N‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * ‖v‖ + (C_s * t ^ 2) * ‖N‖ := by
            have := abs_le.mpr hs_mem; gcongr
        _ < r₁ := hsmall
        _ ≤ r_a := hr₁_le_ra
    have hy_min : ‖x - a‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have := ha_min y ⟨by rw [hy_def]; exact hs_zero, hyD⟩
      rw [dist_eq_norm, dist_eq_norm] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have hdiff_eq : x - y = (x - a) - (t • v + s • N) := by rw [hy_def]; abel
    have hexpand : ‖x - y‖ ^ 2 = ‖x - a‖ ^ 2 - 2 * inner ℝ (x - a) (t • v + s • N) +
        ‖t • v + s • N‖ ^ 2 := by rw [hdiff_eq, norm_sub_sq_real]
    have hinner_decomp : inner ℝ (x - a) (t • v + s • N) =
        t * inner ℝ (x - a) v + s * inner ℝ (x - a) N := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have habs_s : |s| ≤ C_s * t ^ 2 := abs_le.mpr hs_mem
    have hrem_bound : ‖t • v + s • N‖ ^ 2 - 2 * s * inner ℝ (x - a) N ≤
        (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1) * t ^ 2 := by
      have hw_le : ‖t • v + s • N‖ ≤ (‖v‖ + C_s * ‖N‖) * |t| := by
        calc ‖t • v + s • N‖ ≤ |t| * ‖v‖ + |s| * ‖N‖ := by
              calc ‖t • v + s • N‖ ≤ ‖t • v‖ + ‖s • N‖ := norm_add_le _ _
                _ = |t| * ‖v‖ + |s| * ‖N‖ := by simp [norm_smul, Real.norm_eq_abs]
          _ ≤ |t| * ‖v‖ + (C_s * t ^ 2) * ‖N‖ := by gcongr
          _ ≤ |t| * ‖v‖ + (C_s * |t|) * ‖N‖ := by
              have ht_le1 : |t| ≤ 1 := by rw [habs_t]; exact hδt_le_one
              have : t ^ 2 ≤ |t| := by
                calc t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
                  _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right ht_le1 (abs_nonneg t)
                  _ = |t| := one_mul _
              gcongr
          _ = (‖v‖ + C_s * ‖N‖) * |t| := by ring
      have hw_sq : ‖t • v + s • N‖ ^ 2 ≤ (‖v‖ + C_s * ‖N‖) ^ 2 * t ^ 2 := by
        calc ‖t • v + s • N‖ ^ 2 ≤ ((‖v‖ + C_s * ‖N‖) * |t|) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw_le 2
          _ = (‖v‖ + C_s * ‖N‖) ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
      have hs_inner : -2 * s * inner ℝ (x - a) N ≤ 2 * ‖x - a‖ * C_s * ‖N‖ * t ^ 2 := by
        calc -2 * s * inner ℝ (x - a) N ≤ 2 * (|s| * |inner ℝ (x - a) N|) := by
              have := neg_le_abs (s * inner ℝ (x - a) N)
              rw [abs_mul] at this
              linarith
          _ ≤ 2 * ((C_s * t ^ 2) * (‖x - a‖ * ‖N‖)) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = 2 * ‖x - a‖ * C_s * ‖N‖ * t ^ 2 := by ring
      have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
      have hterm1 : ‖t • v + s • N‖ ^ 2 - 2 * s * inner ℝ (x - a) N ≤
          (‖v‖ + C_s * ‖N‖) ^ 2 * t ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ * t ^ 2 := by
        linarith [hw_sq, hs_inner]
      have hterm2 : (‖v‖ + C_s * ‖N‖) ^ 2 * t ^ 2 ≤
          (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 1) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (‖v‖ + C_s * ‖N‖)]) ht2_nonneg
      have hsplit_rhs : (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1) * t ^ 2 =
          (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 1) * t ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ * t ^ 2 := by ring
      linarith
    have hlin_term : 2 * t * inner ℝ (x - a) v =
        2 * δ_t * (sgn * inner ℝ (x - a) v) := by rw [ht_def]; ring
    have hdom : (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1) * t ^ 2 ≤
        δ_t * (sgn * inner ℝ (x - a) v) := by
      have hK_pos : 0 < 2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1 := by positivity
      have hcoeff : δ_t * (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1) ≤
          sgn * inner ℝ (x - a) v := (le_div_iff₀ hK_pos).mp hδt_le_inner
      have ht2_eq : t ^ 2 = δ_t ^ 2 := by rw [← sq_abs, habs_t]
      calc (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1) * t ^ 2
          = δ_t * (δ_t * (2 * (‖v‖ + C_s * ‖N‖) ^ 2 + 2 * ‖x - a‖ * C_s * ‖N‖ + 1)) := by
            rw [ht2_eq]; ring
        _ ≤ δ_t * (sgn * inner ℝ (x - a) v) := mul_le_mul_of_nonneg_left hcoeff hδt_pos.le
    have hcontra : ‖x - y‖ ^ 2 < ‖x - a‖ ^ 2 := by
      have hrew : ‖x - y‖ ^ 2 = ‖x - a‖ ^ 2 - 2 * t * inner ℝ (x - a) v +
          (‖t • v + s • N‖ ^ 2 - 2 * s * inner ℝ (x - a) N) := by
        rw [hexpand, hinner_decomp]; ring
      rw [hrew, hlin_term]
      have hpos_prod : 0 < δ_t * (sgn * inner ℝ (x - a) v) := mul_pos hδt_pos hpos_inner
      linarith
    exact not_lt_of_ge hy_min hcontra
  have h1 := hinner_le_of_sign 1 (Or.inl rfl)
  have h2 := hinner_le_of_sign (-1) (Or.inr rfl)
  rw [real_inner_comm]
  linarith

/-- **Lemma 2.4**: Any point `x \in D \setminus \{0\}` whose
Euclidean distance to `\Sigma_0` satisfies `\mathrm{dist}(x, \Sigma_0) \leq \alpha \|x\|^q`
for sufficiently small `\alpha \in (0, 1)` belongs to the tubular neighborhood
`U_\Theta(\Sigma_0)`. -/
theorem mem_tubularNeighborhood_of_infDist_le
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) (h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hΩ0 : Ω 0 = 0)
    {q c_low : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hD_prop : ∀ x ∈ D,
      zeroLevelSet Ω ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D))
    (hSigma₀_ne : (regularZeroEuclidean D Ω).Nonempty)
    {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ D, x ≠ 0 →
      Metric.infDist x (regularZeroEuclidean D Ω) ≤ α * ‖x‖ ^ q →
        x ∈ tubularNeighborhood D Ω Θ := by
  obtain ⟨α, hα_def⟩ : ∃ c : ℝ, c = min (1 / 2) ((c_low * Θ) / (2 * (2 ^ q + 1))) := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_def]; exact lt_min (by norm_num) (by positivity)
  have hα_half : α ≤ 1 / 2 := by rw [hα_def]; exact min_le_left _ _
  have hα_lt1 : α < 1 := by linarith
  refine ⟨α, ⟨hα_pos, hα_lt1⟩, fun x hxD hx0 hdist_reg ↦ ?_⟩
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx_norm_lt1 : ‖x‖ < 1 := hD_unit x hxD
  have hSigma₀_sub : regularZeroEuclidean D Ω ⊆ zeroLevelSet Ω ∩ D :=
    fun y hy ↦ ⟨hy.2.1, hy.1⟩
  have hdist_zero_le : Metric.infDist x (zeroLevelSet Ω ∩ D) ≤ α * ‖x‖ ^ q :=
    le_trans (Metric.infDist_le_infDist_of_subset hSigma₀_sub hSigma₀_ne) hdist_reg
  have hzero_cl : IsClosed (zeroLevelSet Ω) := isClosed_eq hΩ.continuous continuous_const
  have hD_sub_ball : D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hD_unit y hy).le
  have hcl_comp : IsCompact (closure (zeroLevelSet Ω ∩ D)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      isClosed_closure
      (Metric.isClosed_closedBall.closure_subset_iff.mpr (inter_subset_right.trans hD_sub_ball))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ zeroLevelSet Ω ∩ D := ⟨hΩ0, h0D⟩
  obtain ⟨a, ha_cl, ha_dist⟩ :=
    hcl_comp.exists_infDist_eq_dist (closure_nonempty_iff.mpr ⟨0, h0_mem⟩) x
  rw [Metric.infDist_closure] at ha_dist
  have ha_zero : a ∈ zeroLevelSet Ω :=
    hzero_cl.closure_subset (closure_mono inter_subset_left ha_cl)
  have ha_clD : a ∈ closure D := closure_mono inter_subset_right ha_cl
  have haD : a ∈ D := by
    rw [closure_eq_self_union_frontier] at ha_clD
    rcases ha_clD with haD | ha_fr
    · exact haD
    · exfalso
      have ha_fr_mem : a ∈ zeroLevelSet Ω ∩ frontier D := ⟨ha_zero, ha_fr⟩
      rcases hD_prop x hxD with hemp | hlt
      · rw [hemp] at ha_fr_mem; exact ha_fr_mem
      · have hle_fr : Metric.infDist x (zeroLevelSet Ω ∩ frontier D) ≤ dist x a :=
          Metric.infDist_le_dist_of_mem ha_fr_mem
        linarith
  have ha_min : ∀ y ∈ zeroLevelSet Ω ∩ D, dist x a ≤ dist x y := by
    intro y hy
    rw [← ha_dist]
    exact Metric.infDist_le_dist_of_mem hy
  have ha0 : a ≠ 0 := by
    intro ha_eq0
    have hxq_le : ‖x‖ ^ q ≤ ‖x‖ := by
      conv_rhs => rw [← Real.rpow_one ‖x‖]
      exact Real.rpow_le_rpow_of_exponent_ge hx_norm_pos hx_norm_lt1.le hq
    have hdist0 : dist x a = ‖x‖ := by rw [ha_eq0, dist_zero_right]
    have hmul : α * ‖x‖ ^ q ≤ (1 / 2) * ‖x‖ :=
      mul_le_mul hα_half hxq_le (Real.rpow_nonneg hx_norm_pos.le q) (by norm_num)
    linarith
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have ha_grad_pos : 0 < ‖gradient Ω a‖ :=
    lt_of_lt_of_le (by positivity) (hgrad_lower a haD)
  have ha_reg : a ∈ regularZeroEuclidean D Ω :=
    ⟨haD, ha_zero, norm_pos_iff.mp ha_grad_pos⟩
  have horth := dist_min_zeroSet_orth_gradient hD_open hΩ haD ha_zero ha_grad_pos ha_min
  rw [Submodule.mem_span_singleton] at horth
  obtain ⟨θ, hθ_eq⟩ := horth
  have habs_θ : |θ| < Θ := by
    have hxa_norm : ‖x - a‖ ≤ α * ‖x‖ ^ q := by
      rw [← dist_eq_norm, ← ha_dist]
      exact hdist_zero_le
    have hx_le_2a : ‖x‖ ≤ 2 * ‖a‖ := by
      have hxq_le : ‖x‖ ^ q ≤ ‖x‖ := by
        conv_rhs => rw [← Real.rpow_one ‖x‖]
        exact Real.rpow_le_rpow_of_exponent_ge hx_norm_pos hx_norm_lt1.le hq
      have htri : ‖x‖ ≤ ‖a‖ + ‖x - a‖ := by
        have := norm_add_le a (x - a)
        rwa [add_sub_cancel] at this
      have hmul : α * ‖x‖ ^ q ≤ (1 / 2) * ‖x‖ :=
        mul_le_mul hα_half hxq_le (Real.rpow_nonneg hx_norm_pos.le q) (by norm_num)
      linarith
    have hxq_2a : ‖x‖ ^ q ≤ 2 ^ q * ‖a‖ ^ q := by
      calc ‖x‖ ^ q ≤ (2 * ‖a‖) ^ q := Real.rpow_le_rpow hx_norm_pos.le hx_le_2a (by linarith)
        _ = 2 ^ q * ‖a‖ ^ q := Real.mul_rpow (by norm_num) ha_norm_pos.le
    have hθ_grad : |θ| * ‖gradient Ω a‖ = ‖x - a‖ := by
      rw [← hθ_eq, norm_smul, Real.norm_eq_abs]
    have hα_bound : α * 2 ^ q < c_low * Θ := by
      have hα_le : α ≤ (c_low * Θ) / (2 * (2 ^ q + 1)) := by
        rw [hα_def]; exact min_le_right _ _
      have h1 : α * (2 * (2 ^ q + 1)) ≤ c_low * Θ :=
        (le_div_iff₀ (by positivity)).mp hα_le
      have h2 : α * 2 ^ q ≤ α * (2 ^ q + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
      have h3 : 0 < α * (2 ^ q + 1) := by positivity
      linarith
    have hgrad_a : c_low * ‖a‖ ^ q ≤ ‖gradient Ω a‖ := hgrad_lower a haD
    have haq_pos : 0 < ‖a‖ ^ q := Real.rpow_pos_of_pos ha_norm_pos q
    have hmul_lt : |θ| * (c_low * ‖a‖ ^ q) < Θ * (c_low * ‖a‖ ^ q) := by
      calc |θ| * (c_low * ‖a‖ ^ q) ≤ |θ| * ‖gradient Ω a‖ :=
            mul_le_mul_of_nonneg_left hgrad_a (abs_nonneg θ)
        _ = ‖x - a‖ := hθ_grad
        _ ≤ α * ‖x‖ ^ q := hxa_norm
        _ ≤ α * (2 ^ q * ‖a‖ ^ q) := mul_le_mul_of_nonneg_left hxq_2a hα_pos.le
        _ = (α * 2 ^ q) * ‖a‖ ^ q := by ring
        _ < (c_low * Θ) * ‖a‖ ^ q := mul_lt_mul_of_pos_right hα_bound haq_pos
        _ = Θ * (c_low * ‖a‖ ^ q) := by ring
    exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
  refine ⟨hxD, a, ha_reg, θ, abs_lt.mp habs_θ, ?_⟩
  rw [normalParamMap_def, normalVec_def, hθ_eq, add_sub_cancel]

end TubularCapture

section GradientFlowBarrier

variable {d : ℕ}

private lemma rpow_two_q_const {r : ℝ} (hr : 0 < r) (q c_low α₀ : ℝ) :
    (c_low * (2 : ℝ) ^ (-q - 1) * α₀) * r ^ (2 * q) =
      c_low * ((r / 2) ^ q * ((α₀ / 2) * r ^ q)) := by
  have hdiv : (r / 2) ^ q = (2 : ℝ) ^ (-q) * r ^ q := by
    rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    ring
  have h2pow : (2 : ℝ) ^ (-q - 1) = (2 : ℝ) ^ (-q) * (2 : ℝ)⁻¹ := by
    have : -q - 1 = -q + (-1 : ℝ) := by ring
    rw [this, Real.rpow_add (by positivity), Real.rpow_neg_one]
  have hxq : r ^ (2 * q) = r ^ q * r ^ q := by
    have : 2 * q = q + q := by ring
    rw [this, Real.rpow_add hr]
  rw [hdiv, h2pow, hxq]
  ring

/-- Positive-sign branch of **Lemma 2.5**: if `x \in B_s \setminus
U_\Theta(\Sigma_0)` and `\Phi(x) > 0`, integrating along the gradient descent flow
`z'(t) = -\nabla\Phi(z(t))` yields `\Phi(x) \geq C \|x\|^{2q}`. -/
private lemma gradientFlow_barrier_rpow_pos
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) (h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ContDiff ℝ 5 Φ) (hΦ0 : Φ 0 = 0)
    {q c_low : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Φ x‖)
    (hD_prop : ∀ x ∈ D,
      zeroLevelSet Φ ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Φ ∩ D) < Metric.infDist x (zeroLevelSet Φ ∩ frontier D))
    {Θ s : ℝ} (hΘ : 0 < Θ) (hs : 0 < s) (hs_sub : Metric.closedBall 0 (2 * s) ⊆ D) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s \
        tubularNeighborhood D Φ Θ,
      0 < Φ x → C * ‖x‖ ^ (2 * q) ≤ Φ x := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun x _ hΦx ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, hΦ0] at hΦx
    exact False.elim (lt_irrefl 0 hΦx)
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hs_half : s < 1 / 2 := by
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hmem : (2 * s) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * s) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), he₀, mul_one]
    have hlt := hD_unit ((2 * s) • e₀) (hs_sub hmem)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he₀, mul_one] at hlt
    linarith
  have hα₀_ex : ∃ α₀ ∈ Ioo (0 : ℝ) 1,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s \ tubularNeighborhood D Φ Θ,
        0 < Φ x → α₀ * ‖x‖ ^ q ≤ Metric.infDist x (zeroLevelSet Φ ∩ D) := by
    by_cases hSigma₀ : (regularZeroEuclidean D Φ).Nonempty
    · obtain ⟨α, hα_mem, hα_prop⟩ := mem_tubularNeighborhood_of_infDist_le hD_open hD_unit h0D
        hΦ hΦ0 hq hc_low hgrad_lower hD_prop hSigma₀ hΘ
      refine ⟨α, hα_mem, fun x hx hΦx ↦ ?_⟩
      have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s := hx.1
      have hx_not_tub : x ∉ tubularNeighborhood D Φ Θ := hx.2
      have hxD : x ∈ D := hs_sub (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hx_ball))
      have hx0 : x ≠ 0 := fun h ↦ by rw [h, hΦ0] at hΦx; exact lt_irrefl 0 hΦx
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_norm_lt1 : ‖x‖ < 1 := hD_unit x hxD
      have hreg_gt : α * ‖x‖ ^ q < Metric.infDist x (regularZeroEuclidean D Φ) :=
        lt_of_not_ge fun hle ↦ hx_not_tub (hα_prop x hxD hx0 hle)
      have hzero_ne : (zeroLevelSet Φ ∩ D).Nonempty := ⟨0, hΦ0, h0D⟩
      let _ : Nonempty ↑(zeroLevelSet Φ ∩ D) := hzero_ne.to_subtype
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun ⟨y, hy⟩ ↦ ?_
      by_cases hy0 : y = 0
      · subst hy0
        rw [dist_zero_right]
        have hxq_le : ‖x‖ ^ q ≤ ‖x‖ := by
          conv_rhs => rw [← Real.rpow_one ‖x‖]
          exact Real.rpow_le_rpow_of_exponent_ge hx_norm_pos hx_norm_lt1.le hq
        nlinarith [hα_mem.2, Real.rpow_pos_of_pos hx_norm_pos q]
      · have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hy_grad_pos : 0 < ‖gradient Φ y‖ :=
          lt_of_lt_of_le (by positivity) (hgrad_lower y hy.2)
        have hy_reg : y ∈ regularZeroEuclidean D Φ :=
          ⟨hy.2, hy.1, norm_pos_iff.mp hy_grad_pos⟩
        exact le_trans hreg_gt.le (Metric.infDist_le_dist_of_mem hy_reg)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x hx hΦx ↦ ?_⟩
      have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s := hx.1
      have hxD : x ∈ D := hs_sub (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hx_ball))
      have hx0 : x ≠ 0 := fun h ↦ by rw [h, hΦ0] at hΦx; exact lt_irrefl 0 hΦx
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_norm_lt1 : ‖x‖ < 1 := hD_unit x hxD
      have hzero_eq : zeroLevelSet Φ ∩ D = {0} := by
        ext y
        simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy]; exact ⟨hΦ0, h0D⟩⟩
        by_contra hy0
        have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hy_grad_pos : 0 < ‖gradient Φ y‖ :=
          lt_of_lt_of_le (by positivity) (hgrad_lower y hy.2)
        exact hSigma₀ ⟨y, hy.2, hy.1, norm_pos_iff.mp hy_grad_pos⟩
      rw [hzero_eq, Metric.infDist_singleton, dist_zero_right]
      have hxq_le : ‖x‖ ^ q ≤ ‖x‖ := by
        conv_rhs => rw [← Real.rpow_one ‖x‖]
        exact Real.rpow_le_rpow_of_exponent_ge hx_norm_pos hx_norm_lt1.le hq
      nlinarith [Real.rpow_pos_of_pos hx_norm_pos q]
  obtain ⟨α₀, hα₀_mem, hα₀_bound⟩ := hα₀_ex
  have hgrad_cd : ContDiff ℝ 1 (gradient Φ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hΦ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5))
  have hDf_cont : Continuous (fderiv ℝ (gradient Φ)) :=
    (hgrad_cd.fderiv_right (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  let R_cut : ℝ := 2 * s + 1
  have hR_pos : 0 < R_cut := by positivity
  obtain ⟨B_g, hB_g⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut).exists_bound_of_continuousOn
      hgrad_cd.continuous.continuousOn
  obtain ⟨B_df, hB_df⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut).exists_bound_of_continuousOn
      hDf_cont.continuousOn
  let M_grad : ℝ := max B_g 0 + 1
  let L_grad : ℝ := max B_df 0 + 1
  have hM_pos : 0 < M_grad := by positivity
  have hL_pos : 0 < L_grad := by positivity
  have hgrad_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut,
      ‖gradient Φ z‖ ≤ M_grad := fun z hz ↦
    le_trans (hB_g z hz) (by dsimp only [M_grad]; linarith [le_max_left B_g 0])
  have hgrad_lip : ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut,
        ‖gradient Φ z₁ - gradient Φ z₂‖ ≤ L_grad * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hconv :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ (hgrad_cd.differentiable (by decide)).differentiableAt)
        (fun w hw ↦ le_trans (hB_df w hw) (by linarith [le_max_left B_df 0]))
        hz₂ hz₁
    exact le_trans hconv (mul_le_mul_of_nonneg_right
      (by dsimp only [L_grad]; linarith [le_max_left B_df 0]) (norm_nonneg _))
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ max 0 (min 1 (R_cut - ‖z‖))
  have hχ_nonneg : ∀ z, 0 ≤ χ z := fun _ ↦ le_max_left _ _
  have hχ_le1 : ∀ z, χ z ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  have hχ_one : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * s), χ z = 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 : 1 ≤ R_cut - ‖z‖ := by dsimp only [R_cut]; linarith
    simp [χ, min_eq_left h1]
  have hχ_zero : ∀ z, R_cut ≤ ‖z‖ → χ z = 0 := by
    intro z hz
    have h1 : min 1 (R_cut - ‖z‖) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
    simp [χ, max_eq_left h1]
  have hχ_lip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d), |χ z₁ - χ z₂| ≤ ‖z₁ - z₂‖ := by
    intro z₁ z₂
    let u₁ : ℝ := R_cut - ‖z₁‖
    let u₂ : ℝ := R_cut - ‖z₂‖
    have h1 : |u₁ - u₂| ≤ ‖z₁ - z₂‖ := by
      have : u₁ - u₂ = -(‖z₁‖ - ‖z₂‖) := by dsimp only [u₁, u₂]; ring
      rw [this, abs_neg]
      exact abs_norm_sub_norm_le z₁ z₂
    have h2 : |min 1 u₁ - min 1 u₂| ≤ |u₁ - u₂| := by
      rcases le_total 1 u₁ with h_1 | h_1 <;> rcases le_total 1 u₂ with h_2 | h_2
      · simp [min_eq_left h_1, min_eq_left h_2]
      · rw [min_eq_left h_1, min_eq_right h_2, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h_1, min_eq_left h_2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right h_1, min_eq_right h_2]
    have h3 : |max 0 (min 1 u₁) - max 0 (min 1 u₂)| ≤ |min 1 u₁ - min 1 u₂| := by
      set v₁ := min 1 u₁
      set v₂ := min 1 u₂
      rcases le_total 0 v₁ with h_1 | h_1 <;> rcases le_total 0 v₂ with h_2 | h_2
      · simp [max_eq_right h_1, max_eq_right h_2]
      · rw [max_eq_right h_1, max_eq_left h_2, sub_zero, abs_of_nonneg h_1,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left h_1, max_eq_right h_2, zero_sub, abs_neg, abs_of_nonneg h_2,
          abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left h_1, max_eq_left h_2]
    exact le_trans h3 (le_trans h2 h1)
  let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ -(χ z • gradient Φ z)
  have hV_bd : ∀ z, ‖V z‖ ≤ M_grad := by
    intro z
    dsimp only [V]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg z)]
    by_cases hzR : ‖z‖ ≤ R_cut
    · have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hzR
      calc χ z * ‖gradient Φ z‖ ≤ 1 * M_grad :=
            mul_le_mul (hχ_le1 z) (hgrad_bd z hz_mem) (norm_nonneg _) zero_le_one
        _ = M_grad := one_mul _
    · push Not at hzR
      rw [hχ_zero z hzR.le, zero_mul]
      exact hM_pos.le
  let K_nn : ℝ≥0 := ⟨M_grad + L_grad, by positivity⟩
  have hV_lip : LipschitzWith K_nn V := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro z₁ z₂
    change ‖V z₁ - V z₂‖ ≤ (M_grad + L_grad) * ‖z₁ - z₂‖
    dsimp only [V]
    rw [neg_sub_neg]
    by_cases hz₁ : ‖z₁‖ ≤ R_cut
    · have hz₁_mem : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hz₁
      by_cases hz₂ : ‖z₂‖ ≤ R_cut
      · have hz₂_mem : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hz₂
        have hsplit : χ z₂ • gradient Φ z₂ - χ z₁ • gradient Φ z₁ =
            (χ z₂ - χ z₁) • gradient Φ z₂ + χ z₁ • (gradient Φ z₂ - gradient Φ z₁) := by
          rw [sub_smul, smul_sub]
          abel
        rw [hsplit]
        calc ‖(χ z₂ - χ z₁) • gradient Φ z₂ + χ z₁ • (gradient Φ z₂ - gradient Φ z₁)‖
            ≤ ‖(χ z₂ - χ z₁) • gradient Φ z₂‖ + ‖χ z₁ • (gradient Φ z₂ - gradient Φ z₁)‖ :=
              norm_add_le _ _
          _ = |χ z₁ - χ z₂| * ‖gradient Φ z₂‖ + |χ z₁| * ‖gradient Φ z₁ - gradient Φ z₂‖ := by
              simp [norm_smul, Real.norm_eq_abs, norm_sub_rev]
          _ ≤ ‖z₁ - z₂‖ * M_grad + 1 * (L_grad * ‖z₁ - z₂‖) := by
              rw [abs_of_nonneg (hχ_nonneg z₁)]
              gcongr
              · exact hχ_lip z₁ z₂
              · exact hgrad_bd z₂ hz₂_mem
              · exact hχ_le1 z₁
              · exact hgrad_lip z₁ hz₁_mem z₂ hz₂_mem
          _ = (M_grad + L_grad) * ‖z₁ - z₂‖ := by ring
      · push Not at hz₂
        rw [hχ_zero z₂ hz₂.le, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hχ_nonneg z₁)]
        have hχ₁_sub : χ z₁ = |χ z₁ - χ z₂| := by
          rw [hχ_zero z₂ hz₂.le, sub_zero, abs_of_nonneg (hχ_nonneg z₁)]
        calc χ z₁ * ‖gradient Φ z₁‖ = |χ z₁ - χ z₂| * ‖gradient Φ z₁‖ := by rw [← hχ₁_sub]
          _ ≤ ‖z₁ - z₂‖ * M_grad :=
              mul_le_mul (hχ_lip z₁ z₂) (hgrad_bd z₁ hz₁_mem) (norm_nonneg _) (norm_nonneg _)
          _ ≤ (M_grad + L_grad) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
    · push Not at hz₁
      by_cases hz₂ : ‖z₂‖ ≤ R_cut
      · have hz₂_mem : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_cut := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hz₂
        rw [hχ_zero z₁ hz₁.le, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hχ_nonneg z₂)]
        have hχ₂_sub : χ z₂ = |χ z₁ - χ z₂| := by
          rw [hχ_zero z₁ hz₁.le, zero_sub, abs_neg, abs_of_nonneg (hχ_nonneg z₂)]
        calc χ z₂ * ‖gradient Φ z₂‖ = |χ z₁ - χ z₂| * ‖gradient Φ z₂‖ := by rw [← hχ₂_sub]
          _ ≤ ‖z₁ - z₂‖ * M_grad :=
              mul_le_mul (hχ_lip z₁ z₂) (hgrad_bd z₂ hz₂_mem) (norm_nonneg _) (norm_nonneg _)
          _ ≤ (M_grad + L_grad) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
      · push Not at hz₂
        simp only [hχ_zero z₁ hz₁.le, hχ_zero z₂ hz₂.le, zero_smul, sub_zero, norm_zero]
        positivity
  let C_bar : ℝ := c_low * (2 : ℝ) ^ (-q - 1) * α₀
  have hC_bar_pos : 0 < C_bar :=
    mul_pos (mul_pos hc_low (Real.rpow_pos_of_pos zero_lt_two _)) hα₀_mem.1
  refine ⟨C_bar, hC_bar_pos, fun x hx hΦx ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s := hx.1
  rw [Metric.mem_ball, dist_zero_right] at hx_ball
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, hΦ0] at hΦx; exact lt_irrefl 0 hΦx
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let ℓ₀ : ℝ := Metric.infDist x (zeroLevelSet Φ ∩ D)
  have hℓ₀_lo : α₀ * ‖x‖ ^ q ≤ ℓ₀ := hα₀_bound x hx hΦx
  have hℓ₀_pos : 0 < ℓ₀ :=
    lt_of_lt_of_le (mul_pos hα₀_mem.1 (Real.rpow_pos_of_pos hx_norm_pos q)) hℓ₀_lo
  have hℓ₀_hi : ℓ₀ ≤ ‖x‖ := by
    have := Metric.infDist_le_dist_of_mem (x := x) (s := zeroLevelSet Φ ∩ D) (y := 0) ⟨hΦ0, h0D⟩
    rwa [dist_zero_right] at this
  let r₀ : ℝ := (α₀ / 2) * ‖x‖ ^ q
  have hr₀_pos : 0 < r₀ :=
    mul_pos (half_pos hα₀_mem.1) (Real.rpow_pos_of_pos hx_norm_pos q)
  have hr₀_half_ell : r₀ ≤ ℓ₀ / 2 := by
    dsimp only [r₀]; linarith
  have hr₀_lt_ell : r₀ < ℓ₀ := lt_of_le_of_lt hr₀_half_ell (half_lt_self hℓ₀_pos)
  have hxq_le_x : ‖x‖ ^ q ≤ ‖x‖ := by
    conv_rhs => rw [← Real.rpow_one ‖x‖]
    exact Real.rpow_le_rpow_of_exponent_ge hx_norm_pos (by linarith) hq
  have hr₀_lt_half_x : r₀ < ‖x‖ / 2 := by
    dsimp only [r₀]
    nlinarith [hα₀_mem.2, Real.rpow_pos_of_pos hx_norm_pos q]
  let T : ℝ := (Φ x + 1) / (c_low ^ 2 * (‖x‖ / 2) ^ (2 * q))
  have hT_pos : 0 < T :=
    div_pos (by linarith) (mul_pos (sq_pos_of_pos hc_low)
      (Real.rpow_pos_of_pos (half_pos hx_norm_pos) _))
  let t₀_pt : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT_pos.le⟩⟩
  let a_nn : ℝ≥0 := ⟨M_grad * T + 1, by positivity⟩
  let L_nn : ℝ≥0 := ⟨M_grad, hM_pos.le⟩
  have hpl : IsPicardLindelof (fun _ ↦ V) t₀_pt x a_nn 0 L_nn K_nn := by
    refine IsPicardLindelof.of_time_independent (fun z _ ↦ hV_bd z) (hV_lip.lipschitzOnWith) ?_
    change M_grad * max (T - 0) (0 - 0) ≤ (M_grad * T + 1) - 0
    rw [sub_zero, sub_self, max_eq_left hT_pos.le, sub_zero]
    linarith
  obtain ⟨α_fun, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hpl
    (Metric.mem_closedBall_self le_rfl)
  let α_next := ODE.FunSpace.next hpl (Metric.mem_closedBall_self le_rfl) α_fun
  let z : ℝ → EuclideanSpace ℝ (Fin d) := α_next.compProj
  have hz_cont : Continuous z := α_next.continuous_compProj
  have hz_eq_α : z = α_fun.compProj := by
    dsimp only [z, α_next]
    rw [hα_fix]
  have hz0 : z 0 = x := by
    change α_next (projIcc 0 T hT_pos.le 0) = x
    have hp0 : projIcc 0 T hT_pos.le 0 = t₀_pt := by
      ext; simp [t₀_pt]
    rw [hp0]
    exact ODE.FunSpace.apply_of_zero α_next
  have hz_pic : ∀ t ∈ Icc (0 : ℝ) T, z t = ODE.picard (fun _ ↦ V) 0 x z t := by
    intro t ht
    change α_next (projIcc 0 T hT_pos.le t) = _
    rw [ODE.FunSpace.next_apply, projIcc_of_mem _ ht, ← hz_eq_α]
  have hz_deriv_within : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (V (z t)) (Icc 0 T) t := by
    intro t ht
    refine (ODE.hasDerivWithinAt_picard_Icc (f := fun _ ↦ V) (u := univ)
      ⟨le_rfl, hT_pos.le⟩ (hV_lip.continuous.comp continuous_snd).continuousOn
      hz_cont.continuousOn (fun _ _ ↦ trivial) x ht).congr_of_eventuallyEq ?_ (hz_pic t ht)
    exact Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ hz_pic s hs
  have hz_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt z (V (z t)) t := fun t ht ↦
    (hz_deriv_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let lam : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, ‖V (z τ)‖
  have hVz_cont : Continuous (fun τ ↦ ‖V (z τ)‖) := (hV_lip.continuous.comp hz_cont).norm
  have hlam_deriv : ∀ t : ℝ, HasDerivAt lam ‖V (z t)‖ t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hVz_cont.intervalIntegrable _ _)
      (hVz_cont.stronglyMeasurableAtFilter _ _) hVz_cont.continuousAt
  have hlam_cont : Continuous lam := continuous_iff_continuousAt.mpr fun t ↦
    (hlam_deriv t).continuousAt
  have hlam0 : lam 0 = 0 := intervalIntegral.integral_same
  have hlam_mono : Monotone lam := monotone_of_deriv_nonneg
    (fun t ↦ (hlam_deriv t).differentiableAt)
    (fun t ↦ by rw [(hlam_deriv t).deriv]; exact norm_nonneg _)
  have hz_sub_lam : ∀ t ∈ Icc (0 : ℝ) T, ‖z t - x‖ ≤ lam t := by
    intro t ht
    have hsub : z t - x = ∫ τ in (0 : ℝ)..t, V (z τ) := by
      have hp := hz_pic t ht
      simp only [ODE.picard_apply] at hp
      rw [hp, add_sub_cancel_left]
    rw [hsub]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ Φ (z τ)) (inner ℝ (gradient Φ (z t)) (V (z t))) t := by
    intro t ht
    have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (z t)) (z t) :=
      ((hΦ.differentiable (by decide)).differentiableAt (x := z t)).hasFDerivAt
    have hcomp := hΦ_at.comp_hasDerivAt t (hz_deriv t ht)
    have heval : (fderiv ℝ Φ (z t)) (V (z t)) = inner ℝ (gradient Φ (z t)) (V (z t)) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rwa [heval] at hcomp
  have hstep : ∀ t ∈ Icc (0 : ℝ) T, lam t ≤ r₀ →
      z t ∈ Metric.closedBall 0 (2 * s) ∧ z t ∈ D ∧ V (z t) = -gradient Φ (z t) ∧
      ‖x‖ - lam t ≤ ‖z t‖ ∧ ‖x‖ / 2 ≤ ‖z t‖ ∧
      c_low * (‖x‖ / 2) ^ q ≤ ‖gradient Φ (z t)‖ := by
    intro t ht hlam_le
    have hzx_le : ‖z t - x‖ ≤ r₀ := le_trans (hz_sub_lam t ht) hlam_le
    have hzt_lt_2s : ‖z t‖ < 2 * s := by
      calc ‖z t‖ = ‖(z t - x) + x‖ := by congr 1; abel
        _ ≤ ‖z t - x‖ + ‖x‖ := norm_add_le _ _
        _ < r₀ + s := add_lt_add_of_le_of_lt hzx_le hx_ball
        _ < 2 * s := by linarith
    have hzt_cb : z t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * s) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hzt_lt_2s.le
    have hzt_D : z t ∈ D := hs_sub hzt_cb
    have hVt : V (z t) = -gradient Φ (z t) := by
      dsimp only [V]; rw [hχ_one (z t) hzt_cb, one_smul]
    have hzt_lo1 : ‖x‖ - lam t ≤ ‖z t‖ := by
      have hrev : ‖x‖ - ‖z t - x‖ ≤ ‖z t‖ := by
        have htri : ‖x‖ ≤ ‖z t‖ + ‖z t - x‖ := by
          calc ‖x‖ = ‖z t - (z t - x)‖ := by congr 1; abel
            _ ≤ ‖z t‖ + ‖z t - x‖ := norm_sub_le _ _
        linarith
      linarith [hz_sub_lam t ht]
    have hzt_lo2 : ‖x‖ / 2 ≤ ‖z t‖ := by linarith
    have hgrad_lo : c_low * (‖x‖ / 2) ^ q ≤ ‖gradient Φ (z t)‖ := by
      calc c_low * (‖x‖ / 2) ^ q ≤ c_low * ‖z t‖ ^ q := by
            gcongr
        _ ≤ ‖gradient Φ (z t)‖ := hgrad_lower (z t) hzt_D
    exact ⟨hzt_cb, hzt_D, hVt, hzt_lo1, hzt_lo2, hgrad_lo⟩
  have hex_r₀ : ∃ t₁ ∈ Icc (0 : ℝ) T, r₀ ≤ lam t₁ := by
    by_contra hno
    push Not at hno
    have hΦz_cont : ContinuousOn (fun τ ↦ Φ (z τ)) (Icc 0 T) :=
      ((hΦ.continuous).comp hz_cont).continuousOn
    have hΦz_diff : ∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun τ ↦ Φ (z τ)) t := fun t ht ↦
      (hΦ_deriv t ht).differentiableAt
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ Φ (z τ))
      (fun τ ↦ inner ℝ (gradient Φ (z τ)) (V (z τ))) hT_pos hΦz_cont
      (fun t ht ↦ hΦ_deriv t ht)
    have hc_Icc : c ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hc_mem
    obtain ⟨_, _, hVc, _, _, hgrad_c⟩ := hstep c hc_Icc (hno c hc_Icc).le
    have hderiv_c_le : inner ℝ (gradient Φ (z c)) (V (z c)) ≤
        -(c_low ^ 2 * (‖x‖ / 2) ^ (2 * q)) := by
      rw [hVc, inner_neg_right, real_inner_self_eq_norm_sq]
      have hsq_ge : c_low ^ 2 * (‖x‖ / 2) ^ (2 * q) ≤ ‖gradient Φ (z c)‖ ^ 2 := by
        have hpos1 : 0 ≤ c_low * (‖x‖ / 2) ^ q := by positivity
        have hmul := mul_self_le_mul_self hpos1 hgrad_c
        have hpow : ((‖x‖ / 2) ^ q) ^ 2 = (‖x‖ / 2) ^ (2 * q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring_nf
        nlinarith
      linarith
    have hΦT_neg : Φ (z T) < 0 := by
      rw [hz0] at hc_slope
      have hmul_eq : Φ (z T) - Φ x = inner ℝ (gradient Φ (z c)) (V (z c)) * T := by
        rw [hc_slope, sub_zero, div_mul_cancel₀ _ hT_pos.ne']
      have hprod_le : inner ℝ (gradient Φ (z c)) (V (z c)) * T ≤ -(Φ x + 1) := by
        calc inner ℝ (gradient Φ (z c)) (V (z c)) * T
            ≤ -(c_low ^ 2 * (‖x‖ / 2) ^ (2 * q)) * T :=
              mul_le_mul_of_nonneg_right hderiv_c_le hT_pos.le
          _ = -(Φ x + 1) := by
              dsimp only [T]
              have hden : c_low ^ 2 * (‖x‖ / 2) ^ (2 * q) ≠ 0 := by positivity
              field_simp [hden]
      linarith
    have h0_mem : (0 : ℝ) ∈ Icc (Φ (z T)) (Φ (z 0)) := ⟨hΦT_neg.le, by rw [hz0]; exact hΦx.le⟩
    obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := intermediate_value_Icc' hT_pos.le hΦz_cont h0_mem
    obtain ⟨_, ht₁_D, _, _, _, _⟩ := hstep t₁ ht₁_mem (hno t₁ ht₁_mem).le
    have ht₁_in : z t₁ ∈ zeroLevelSet Φ ∩ D := ⟨ht₁_zero, ht₁_D⟩
    have hell_le : ℓ₀ ≤ r₀ := by
      calc ℓ₀ ≤ dist x (z t₁) := Metric.infDist_le_dist_of_mem ht₁_in
        _ = ‖z t₁ - x‖ := by rw [dist_comm, dist_eq_norm]
        _ ≤ lam t₁ := hz_sub_lam t₁ ht₁_mem
        _ ≤ r₀ := (hno t₁ ht₁_mem).le
    linarith
  obtain ⟨t₁, ht₁_mem, ht₁_ge⟩ := hex_r₀
  have hr₀_mem : r₀ ∈ Icc (lam 0) (lam t₁) := ⟨by rw [hlam0]; exact hr₀_pos.le, ht₁_ge⟩
  obtain ⟨t_star, ht_star_le, ht_star_eq⟩ := intermediate_value_Icc ht₁_mem.1
    hlam_cont.continuousOn hr₀_mem
  have ht_star_Icc : t_star ∈ Icc (0 : ℝ) T := ⟨ht_star_le.1, le_trans ht_star_le.2 ht₁_mem.2⟩
  have hΦ_star_nonneg : 0 ≤ Φ (z t_star) := by
    by_contra hneg
    push Not at hneg
    have h0_mem : (0 : ℝ) ∈ Icc (Φ (z t_star)) (Φ (z 0)) := ⟨hneg.le, by rw [hz0]; exact hΦx.le⟩
    obtain ⟨t₂, ht₂_le, ht₂_zero⟩ := intermediate_value_Icc' ht_star_le.1
      ((hΦ.continuous).comp hz_cont).continuousOn h0_mem
    have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) T := ⟨ht₂_le.1, le_trans ht₂_le.2 ht_star_Icc.2⟩
    have hlam_t₂ : lam t₂ ≤ r₀ := by
      rw [← ht_star_eq]; exact hlam_mono ht₂_le.2
    obtain ⟨_, ht₂_D, _, _, _, _⟩ := hstep t₂ ht₂_Icc hlam_t₂
    have hell_le : ℓ₀ ≤ r₀ := by
      calc ℓ₀ ≤ dist x (z t₂) := Metric.infDist_le_dist_of_mem ⟨ht₂_zero, ht₂_D⟩
        _ = ‖z t₂ - x‖ := by rw [dist_comm, dist_eq_norm]
        _ ≤ lam t₂ := hz_sub_lam t₂ ht₂_Icc
        _ ≤ r₀ := hlam_t₂
    linarith
  let G : ℝ → ℝ := fun τ ↦ Φ (z τ) - c_low * ((‖x‖ - lam τ) ^ (q + 1) / (q + 1))
  have hG_diff : ∀ τ ∈ Ioo (0 : ℝ) t_star, HasDerivAt G
      (inner ℝ (gradient Φ (z τ)) (V (z τ)) +
        c_low * (‖x‖ - lam τ) ^ q * ‖V (z τ)‖) τ := by
    intro τ hτ
    have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, le_trans hτ.2.le ht_star_Icc.2⟩
    have hlam_τ : lam τ ≤ r₀ := by rw [← ht_star_eq]; exact hlam_mono hτ.2.le
    obtain ⟨_, _, _, _, hzt_lo2, _⟩ := hstep τ hτ_Icc hlam_τ
    have hu_pos : 0 < ‖x‖ - lam τ := by linarith
    have hu_deriv : HasDerivAt (fun s ↦ ‖x‖ - lam s) (-‖V (z τ)‖) τ :=
      ((hasDerivAt_const τ ‖x‖).sub (hlam_deriv τ)).congr_deriv (by ring)
    have hpow_deriv : HasDerivAt (fun r : ℝ ↦ r ^ (q + 1) / (q + 1)) ((‖x‖ - lam τ) ^ q)
        (‖x‖ - lam τ) := by
      have h1 := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hu_pos.ne')
      have h2 := h1.div_const (q + 1)
      have hq1 : q + 1 ≠ 0 := by linarith
      have hq_sub : q + 1 - 1 = q := by ring
      rw [hq_sub, mul_div_cancel_left₀ _ hq1] at h2
      exact h2
    have hcomp := hpow_deriv.comp τ hu_deriv
    have hscaled : HasDerivAt (fun s ↦ c_low * ((‖x‖ - lam s) ^ (q + 1) / (q + 1)))
        (-(c_low * (‖x‖ - lam τ) ^ q * ‖V (z τ)‖)) τ :=
      (hcomp.const_mul c_low).congr_deriv (by ring)
    exact ((hΦ_deriv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht_star_Icc.2⟩).sub hscaled).congr_deriv
      (by ring)
  have hG_tstar_le : G t_star ≤ G 0 := by
    by_cases ht_star0 : t_star = 0
    · rw [ht_star0]
    have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_le.1 (Ne.symm ht_star0)
    have hG_cont : ContinuousOn G (Icc 0 t_star) := by
      refine (((hΦ.continuous).comp hz_cont).continuousOn).sub ?_
      refine continuousOn_const.mul ((ContinuousOn.rpow
        (continuousOn_const.sub hlam_cont.continuousOn) continuousOn_const ?_).div_const _)
      intro τ hτ
      left
      dsimp only [Pi.sub_apply]
      have hlam_τ : lam τ ≤ r₀ := by rw [← ht_star_eq]; exact hlam_mono hτ.2
      intro h0
      linarith
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope G _ ht_star_pos hG_cont hG_diff
    have hξ_Icc : ξ ∈ Icc (0 : ℝ) T := ⟨hξ_mem.1.le, le_trans hξ_mem.2.le ht_star_Icc.2⟩
    have hlam_ξ : lam ξ ≤ r₀ := by rw [← ht_star_eq]; exact hlam_mono hξ_mem.2.le
    obtain ⟨_, hξ_D, hVξ, hzt_lo1, _, _⟩ := hstep ξ hξ_Icc hlam_ξ
    have hgrad_ξ_lo : c_low * (‖x‖ - lam ξ) ^ q ≤ ‖gradient Φ (z ξ)‖ := by
      have hu_nonneg : 0 ≤ ‖x‖ - lam ξ := by linarith
      calc c_low * (‖x‖ - lam ξ) ^ q ≤ c_low * ‖z ξ‖ ^ q := by
            gcongr
        _ ≤ ‖gradient Φ (z ξ)‖ := hgrad_lower (z ξ) hξ_D
    have hderiv_ξ_nonpos : inner ℝ (gradient Φ (z ξ)) (V (z ξ)) +
        c_low * (‖x‖ - lam ξ) ^ q * ‖V (z ξ)‖ ≤ 0 := by
      rw [hVξ, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg (gradient Φ (z ξ))]
    have hsub_eq : G t_star - G 0 = (inner ℝ (gradient Φ (z ξ)) (V (z ξ)) +
        c_low * (‖x‖ - lam ξ) ^ q * ‖V (z ξ)‖) * t_star := by
      rw [hξ_slope, sub_zero, div_mul_cancel₀ _ ht_star_pos.ne']
    have hprod_nonpos : (inner ℝ (gradient Φ (z ξ)) (V (z ξ)) +
        c_low * (‖x‖ - lam ξ) ^ q * ‖V (z ξ)‖) * t_star ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hderiv_ξ_nonpos ht_star_pos.le
    linarith
  have hG_diff_expanded : c_low * (‖x‖ ^ (q + 1) / (q + 1) - (‖x‖ - r₀) ^ (q + 1) / (q + 1)) ≤
      Φ x := by
    dsimp only [G] at hG_tstar_le
    rw [hz0, hlam0, sub_zero, ht_star_eq] at hG_tstar_le
    linarith
  let F_rad : ℝ → ℝ := fun r ↦ r ^ (q + 1) / (q + 1)
  have hF_rad_cont : ContinuousOn F_rad (Icc (‖x‖ - r₀) ‖x‖) := by
    refine (ContinuousOn.rpow continuousOn_id continuousOn_const ?_).div_const _
    intro r hr
    left
    dsimp only [id_eq]
    have : 0 < ‖x‖ - r₀ := by linarith
    intro h0
    linarith [hr.1]
  have hF_rad_deriv : ∀ r ∈ Ioo (‖x‖ - r₀) ‖x‖, HasDerivAt F_rad (r ^ q) r := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have h1 := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hr_pos.ne')
    have h2 := h1.div_const (q + 1)
    have hq1 : q + 1 ≠ 0 := by linarith
    have hq_sub : q + 1 - 1 = q := by ring
    rw [hq_sub, mul_div_cancel_left₀ _ hq1] at h2
    exact h2
  obtain ⟨r_mvt, hr_mvt_mem, hr_mvt_slope⟩ := exists_hasDerivAt_eq_slope F_rad _
    (by linarith : ‖x‖ - r₀ < ‖x‖) hF_rad_cont hF_rad_deriv
  have hr_mvt_ge : (‖x‖ / 2) ^ q ≤ r_mvt ^ q := by
    have h1 : ‖x‖ / 2 ≤ r_mvt := by linarith [hr_mvt_mem.1]
    gcongr
  have hF_diff_ge : (‖x‖ / 2) ^ q * r₀ ≤ F_rad ‖x‖ - F_rad (‖x‖ - r₀) := by
    have hden : ‖x‖ - (‖x‖ - r₀) = r₀ := by ring
    rw [hden] at hr_mvt_slope
    have heq : F_rad ‖x‖ - F_rad (‖x‖ - r₀) = r_mvt ^ q * r₀ := by
      rw [hr_mvt_slope, div_mul_cancel₀ _ hr₀_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hr_mvt_ge hr₀_pos.le
  have hC_eq : C_bar * ‖x‖ ^ (2 * q) = c_low * ((‖x‖ / 2) ^ q * r₀) :=
    rpow_two_q_const hx_norm_pos q c_low α₀
  have hmul_le : c_low * ((‖x‖ / 2) ^ q * r₀) ≤ c_low * (F_rad ‖x‖ - F_rad (‖x‖ - r₀)) :=
    mul_le_mul_of_nonneg_left hF_diff_ge hc_low.le
  exact le_trans (le_of_eq hC_eq) (le_trans hmul_le hG_diff_expanded)

/-- **Lemma 2.5**: For sufficiently small `s > 0` such that
`\overline{B_{2s}} \subset D`, there exists a constant `C > 0` uniform in
`x \in B_s \setminus U_\Theta(\Sigma_0)` such that `|\Omega(x)| \geq C \|x\|^{2q}`. -/
theorem gradientFlow_barrier_rpow
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) (h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hΩ0 : Ω 0 = 0)
    {q c_low : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hD_prop : ∀ x ∈ D,
      zeroLevelSet Ω ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D))
    {Θ s : ℝ} (hΘ : 0 < Θ) (hs : 0 < s) (hs_sub : Metric.closedBall 0 (2 * s) ⊆ D) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s \
        tubularNeighborhood D Ω Θ,
      C * ‖x‖ ^ (2 * q) ≤ |Ω x| := by
  obtain ⟨C₁, hC₁, hpos⟩ := gradientFlow_barrier_rpow_pos hD_open hD_unit h0D hΩ hΩ0
    hq hc_low hgrad_lower hD_prop hΘ hs hs_sub
  have hneg_grad : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient (-Ω) x‖ := by
    intro x hx
    have hgrad_neg : gradient (-Ω) x = -gradient Ω x := by
      unfold gradient
      rw [fderiv_neg, map_neg]
    rw [hgrad_neg, norm_neg]
    exact hgrad_lower x hx
  have hneg_zero : zeroLevelSet (-Ω) = zeroLevelSet Ω := by
    ext x
    simp [mem_zeroLevelSet]
  have hneg_tub : tubularNeighborhood D (-Ω) Θ = tubularNeighborhood D Ω Θ := by
    ext x
    simp only [mem_tubularNeighborhood]
    refine ⟨fun ⟨hxD, y, hy, θ, hθ, hpi⟩ ↦ ?_, fun ⟨hxD, y, hy, θ, hθ, hpi⟩ ↦ ?_⟩
    · have hgrad_neg : gradient (-Ω) y = -gradient Ω y := by
        unfold gradient; rw [fderiv_neg, map_neg]
      have hy' : y ∈ regularZeroEuclidean D Ω := by
        rcases mem_regularZeroEuclidean.mp hy with ⟨hyD, hy0, hyg⟩
        rw [Pi.neg_apply, neg_eq_zero] at hy0
        rw [hgrad_neg, neg_ne_zero] at hyg
        exact mem_regularZeroEuclidean.mpr ⟨hyD, hy0, hyg⟩
      refine ⟨hxD, y, hy', -θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [normalParamMap_def, normalVec_def] at hpi ⊢
      dsimp only at hpi ⊢
      rw [hgrad_neg, smul_neg, ← neg_smul] at hpi
      exact hpi
    · have hgrad_neg : gradient (-Ω) y = -gradient Ω y := by
        unfold gradient; rw [fderiv_neg, map_neg]
      have hy' : y ∈ regularZeroEuclidean D (-Ω) := by
        rcases mem_regularZeroEuclidean.mp hy with ⟨hyD, hy0, hyg⟩
        refine mem_regularZeroEuclidean.mpr ⟨hyD, ?_, ?_⟩
        · simp [hy0]
        · rw [hgrad_neg, neg_ne_zero]; exact hyg
      refine ⟨hxD, y, hy', -θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [normalParamMap_def, normalVec_def] at hpi ⊢
      dsimp only at hpi ⊢
      rw [hgrad_neg, neg_smul, smul_neg, neg_neg]
      exact hpi
  have hneg_prop : ∀ x ∈ D,
      zeroLevelSet (-Ω) ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet (-Ω) ∩ D) <
        Metric.infDist x (zeroLevelSet (-Ω) ∩ frontier D) := by
    intro x hx
    rw [hneg_zero]
    exact hD_prop x hx
  obtain ⟨C₂, hC₂, hneg⟩ := gradientFlow_barrier_rpow_pos hD_open hD_unit h0D hΩ.neg
    (by simp [hΩ0]) hq hc_low hneg_grad hneg_prop hΘ hs hs_sub
  refine ⟨min C₁ C₂, lt_min hC₁ hC₂, fun x hx ↦ ?_⟩
  rcases lt_trichotomy (Ω x) 0 with hlt | heq | hgt
  · have hneg_pos : 0 < (-Ω) x := by simp [hlt]
    have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s \ tubularNeighborhood D (-Ω) Θ := by
      rwa [hneg_tub]
    have hbd := hneg x hx' hneg_pos
    rw [abs_of_neg hlt]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) (by positivity)) hbd
  · rw [heq, abs_zero]
    by_cases hx0 : x = 0
    · subst hx0
      have hq_pos : 0 < 2 * q := by linarith
      rw [norm_zero, Real.zero_rpow hq_pos.ne', mul_zero]
    · have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_not_tub : x ∉ tubularNeighborhood D Ω Θ := hx.2
      have hxD : x ∈ D := hs_sub (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hx.1))
      have hreg_mem : x ∈ regularZeroEuclidean D Ω :=
        ⟨hxD, heq, norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hgrad_lower x hxD)).ne'⟩
      obtain ⟨α, hα_mem, hα_prop⟩ := mem_tubularNeighborhood_of_infDist_le hD_open hD_unit h0D
        hΩ hΩ0 hq hc_low hgrad_lower hD_prop ⟨x, hreg_mem⟩ hΘ
      have hdist0 : Metric.infDist x (regularZeroEuclidean D Ω) = 0 :=
        Metric.infDist_zero_of_mem hreg_mem
      exact False.elim (hx_not_tub (hα_prop x hxD hx0
        (by rw [hdist0]; exact mul_nonneg hα_mem.1.le (by positivity))))
  · rw [abs_of_pos hgt]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) (by positivity)) (hpos x hx hgt)

end GradientFlowBarrier

end Papers.arxiv_2509_21604

