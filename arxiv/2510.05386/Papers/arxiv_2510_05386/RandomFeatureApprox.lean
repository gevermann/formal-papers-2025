module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.DudleyTail
public import Papers.arxiv_2510_05386.FourierSmoothness
public import Papers.arxiv_2510_05386.OptimalFeatureRep
public import Papers.arxiv_2510_05386.OptimizationConstants
public import Papers.arxiv_2510_05386.RandomFeatureMeasure
public import Papers.arxiv_2510_05386.SphereIntegrals

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Bases

/-!
# Random Feature $L^\infty$ Approximation Bound (Proposition 1)

This module formalizes Proposition 1 (`\label{prop:generalApproximation}`) of Foss and Lamperski
(`arXiv:2510.05386v1`): for any $n, m \ge 1$, $R > 0$, $\rho \ge 0$, and $g \in L^1(\mathbb{R}^n)$
with $\|g\|_{F^{n+3}} \le \rho$, there exists a measurable coefficient selector
$\bm{c}(\bm{w}, \bm{b}) \in \Theta = \{c \in \mathbb{R}^m : |c_i| \le C_\Theta / m\}$ (uniformly
in $\delta \in (0, 1)$) such that with probability at least $1 - \delta$ under
`rfParamMeasure n m R`, the random feature network approximates $g$ in $L^\infty(B_R)$ to within
$$
\frac{\kappa}{\sqrt{m}} \left(\sqrt{n} + \sqrt{\log(\delta^{-1})}\right).
$$

## Main declarations

- `prop_generalApproximation_uniform_ae`: Proposition 1 with a $\delta$-independent measurable
  coefficient selector $\bm{c}$ and simultaneous `a.e.` and `eLpNormEssSup` $L^\infty(B_R)$ bounds.
- `prop_generalApproximation_ae`: $\delta$-indexed formulation of Proposition 1 (`a.e.` and
  `eLpNormEssSup` on $\overline{B}_R(0)$).
- `prop_generalApproximation_uniform_of_continuous`, `prop_generalApproximation_of_continuous`:
  pointwise-everywhere $L^\infty(\overline{B}_R(0))$ strengthening when $g$ is continuous.
- `prop_generalApproximation_exists_ae`, `prop_generalApproximation_exists_of_continuous`:
  deterministic parameter existence corollaries since $1 - \delta > 0$.
- `prop_generalApproximation_finite_ae`: finiteness formulation assuming
  `fourierSmoothnessNormReal (n + 3) g < ⊤`.

## Source correspondence

- `algorithm.tex` (`\label{prop:generalApproximation}`),
  `approximation.tex` (Section `apss:approximationPf`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform NNReal ProbabilityTheory

public section

/-! ### Private Cores for `0 < ρ` (Dudley + McDiarmid) and `ρ = 0` -/

private lemma prop_generalApproximation_uniform_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m))
      (S : Set (EuclideanSpace ℝ (Fin n))),
      Measurable c ∧
      (∀ wb, c wb ∈ paramBox m (paramBoundConst n R ρ)) ∧
      S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S) = 0 ∧
      (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R), x ∈ S) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
          MeasurableSet E ∧
          1 - δ ≤ (rfParamMeasure n m R).real E ∧
          ∀ wb ∈ E,
            ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
              (∀ i, |(wb i).2| ≤ R)) ∧
            c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
            ∀ x ∈ S,
              |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
                (approxConst n R ρ / Real.sqrt m) *
                  (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  classical
  have := isProbabilityMeasure_rfSingleFeatureMeasure hn hR
  have := isProbabilityMeasure_rfParamMeasure (m := m) hn hR
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  obtain ⟨hg_inv_bd, hg_inv_lip, _, hg_ae⟩ :=
    fourierInv_fourier_ofReal_spec hn hρ.le hg_int hg_smooth
  let g_inv : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (𝓕⁻ (𝓕 (fun y ↦ (g y : ℂ))) x).re
  let B : ℝ := (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ
  have hB_pos : 0 < B :=
    mul_pos (div_pos (mul_pos zero_lt_two (sphereArea_pos n)) (pow_pos (by positivity) n)) hρ
  obtain ⟨ℓ, hℓ_meas, hℓ_bd, hℓ_rep⟩ := exists_noAffine_rep hn hR hρ.le hg_int hg_smooth
  let M : ℝ :=
    (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
      (2 / (2 * Real.pi) ^ n) * ρ
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2) := by positivity
    have h2 : 0 ≤ 2 * (1 + R) / R ^ 2 := by positivity
    dsimp [M]; positivity
  let dom : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-R) R
  have hdom_meas : MeasurableSet dom :=
    Metric.isClosed_sphere.measurableSet.prod measurableSet_Icc
  let ℓ₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := dom.indicator (Function.uncurry ℓ)
  have hℓ₀_meas : Measurable ℓ₀ := hℓ_meas.indicator hdom_meas
  have hℓ₀_bd : ∀ p, |ℓ₀ p| ≤ M := fun p ↦ by
    dsimp [ℓ₀]
    by_cases hp : p ∈ dom
    · rw [indicator_of_mem hp]
      exact hℓ_bd p.1 hp.1 p.2 hp.2
    · rw [indicator_of_notMem hp, abs_zero]
      exact hM0
  let c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun wb ↦ WithLp.toLp 2 (fun i ↦ (2 * R * sphereArea n * ℓ₀ (wb i)) / (m : ℝ))
  have hc_meas : Measurable c :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦
        (measurable_const.mul (hℓ₀_meas.comp (measurable_pi_apply i))).div_const _)
  have hc_box : ∀ wb, c wb ∈ paramBox m (paramBoundConst n R ρ) := fun wb ↦ by
    rw [mem_paramBox_iff]
    intro i
    change |(2 * R * sphereArea n * ℓ₀ (wb i)) / (m : ℝ)| ≤ paramBoundConst n R ρ / (m : ℝ)
    have hs0 : 0 ≤ 2 * R * sphereArea n := mul_nonneg (by positivity) (sphereArea_pos n).le
    rw [abs_div, abs_of_pos hm_pos, abs_mul, abs_of_nonneg hs0]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    exact (mul_le_mul_of_nonneg_left (hℓ₀_bd (wb i)) hs0).trans
      (two_mul_R_mul_sphereArea_noAffine_le_paramBoundConst hR hρ.le)
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R |
      g x = g_inv x ∧
      (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ b in Icc (-R) R, ℓ w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) = g x}
  have hS_ball : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun _ hx ↦ hx.1
  have hS_ae : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae hg_ae, hℓ_rep] with x hx h1 h2
    exact ⟨hx, h1, h2⟩
  have hS_null : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S) = 0 := by
    rw [show Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S =
      Sᶜ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R by ext; simp [and_comm],
      ← Measure.restrict_apply' measurableSet_closedBall]
    exact ae_iff.mp hS_ae
  obtain ⟨hS_ne, _⟩ := closedBall_subset_closure_of_volume_sdiff_eq_zero hR hS_null
  let β : ℝ := 4 * R ^ 2 * sphereArea n * M + B
  let L : ℝ := 2 * R * sphereArea n * M + B
  have hβ_pos : 0 < β := by
    have h1 : 0 ≤ 4 * R ^ 2 * sphereArea n * M :=
      mul_nonneg (mul_nonneg (by positivity) (sphereArea_pos n).le) hM0
    linarith
  have hL_pos : 0 < L := by
    have h1 : 0 ≤ 2 * R * sphereArea n * M :=
      mul_nonneg (mul_nonneg (by positivity) (sphereArea_pos n).le) hM0
    linarith
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun x p ↦
    2 * R * sphereArea n * ℓ₀ p * Real.relu (inner ℝ p.1 x + p.2) - g_inv x
  have hψ_meas : ∀ x, Measurable (ψ x) := fun x ↦
    ((measurable_const.mul hℓ₀_meas).mul
      (Real.lipschitzWith_relu.continuous.measurable.comp
        ((continuous_fst.inner continuous_const).add continuous_snd).measurable)).sub
      measurable_const
  have hψ_bd : ∀ x ∈ S, ∀ p, |ψ x p| ≤ β := fun x hx p ↦ by
    dsimp [ψ]
    by_cases hp : p ∈ dom
    · have hp1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hS_ball hx)
      have harg : |inner ℝ p.1 x + p.2| ≤ 2 * R := by
        have hin : |inner ℝ p.1 x| ≤ R :=
          (abs_real_inner_le_norm p.1 x).trans (by rw [hp1, one_mul]; exact hxR)
        linarith [abs_add_le (inner ℝ p.1 x) p.2, abs_le.mpr hp.2]
      have hrelu : |Real.relu (inner ℝ p.1 x + p.2)| ≤ 2 * R := by
        rw [abs_of_nonneg (Real.relu_nonneg _)]
        exact (Real.relu_le_abs _).trans harg
      have hterm1 : |2 * R * sphereArea n * ℓ₀ p * Real.relu (inner ℝ p.1 x + p.2)| ≤
          4 * R ^ 2 * sphereArea n * M := by
        have hs0 : 0 ≤ 2 * R * sphereArea n := mul_nonneg (by positivity) (sphereArea_pos n).le
        rw [abs_mul, abs_mul, abs_of_nonneg hs0]
        calc
          2 * R * sphereArea n * |ℓ₀ p| * |Real.relu (inner ℝ p.1 x + p.2)|
            ≤ (2 * R * sphereArea n * M) * (2 * R) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hℓ₀_bd p) hs0) hrelu (abs_nonneg _)
                (mul_nonneg hs0 hM0)
          _ = 4 * R ^ 2 * sphereArea n * M := by ring
      exact (abs_sub _ _).trans (add_le_add hterm1 (hg_inv_bd x))
    · have hzero : ℓ₀ p = 0 := indicator_of_notMem hp _
      rw [hzero, mul_zero, zero_mul, zero_sub, abs_neg]
      have h1 : 0 ≤ 4 * R ^ 2 * sphereArea n * M :=
        mul_nonneg (mul_nonneg (by positivity) (sphereArea_pos n).le) hM0
      exact (hg_inv_bd x).trans (by dsimp [β]; linarith)
  have hψ_lip : ∀ x y p, |ψ x p - ψ y p| ≤ L * dist x y := fun x y p ↦ by
    have hdiff : ψ x p - ψ y p =
        2 * R * sphereArea n * ℓ₀ p *
          (Real.relu (inner ℝ p.1 x + p.2) - Real.relu (inner ℝ p.1 y + p.2)) -
        (g_inv x - g_inv y) := by
      dsimp [ψ]; ring
    rw [hdiff]
    by_cases hp : p ∈ dom
    · have hp1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
      have hrelu_diff :
          |Real.relu (inner ℝ p.1 x + p.2) - Real.relu (inner ℝ p.1 y + p.2)| ≤ dist x y := by
        have h1 := Real.lipschitzWith_relu.dist_le_mul (inner ℝ p.1 x + p.2) (inner ℝ p.1 y + p.2)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
        have h2 : |(inner ℝ p.1 x + p.2) - (inner ℝ p.1 y + p.2)| = |inner ℝ p.1 (x - y)| := by
          rw [show (inner ℝ p.1 x + p.2) - (inner ℝ p.1 y + p.2) =
            inner ℝ p.1 x - inner ℝ p.1 y by ring, ← inner_sub_right]
        have h3 := abs_real_inner_le_norm p.1 (x - y)
        rw [hp1, one_mul, ← dist_eq_norm] at h3
        exact h1.trans (h2 ▸ h3)
      have hs0 : 0 ≤ 2 * R * sphereArea n := mul_nonneg (by positivity) (sphereArea_pos n).le
      have hterm1 : |2 * R * sphereArea n * ℓ₀ p *
            (Real.relu (inner ℝ p.1 x + p.2) - Real.relu (inner ℝ p.1 y + p.2))| ≤
          (2 * R * sphereArea n * M) * dist x y := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hℓ₀_bd p) hs0) hrelu_diff (abs_nonneg _)
          (mul_nonneg hs0 hM0)
      calc
        |2 * R * sphereArea n * ℓ₀ p *
              (Real.relu (inner ℝ p.1 x + p.2) - Real.relu (inner ℝ p.1 y + p.2)) -
            (g_inv x - g_inv y)|
          ≤ |2 * R * sphereArea n * ℓ₀ p *
                (Real.relu (inner ℝ p.1 x + p.2) - Real.relu (inner ℝ p.1 y + p.2))| +
              |g_inv x - g_inv y| := abs_sub _ _
        _ ≤ (2 * R * sphereArea n * M) * dist x y + B * dist x y :=
            add_le_add hterm1 (hg_inv_lip x y)
        _ = L * dist x y := by dsimp [L]; ring
    · have hzero : ℓ₀ p = 0 := indicator_of_notMem hp _
      rw [hzero, mul_zero, zero_mul, zero_sub, abs_neg]
      have h1 : 0 ≤ 2 * R * sphereArea n * M :=
        mul_nonneg (mul_nonneg (by positivity) (sphereArea_pos n).le) hM0
      exact (hg_inv_lip x y).trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg)
  have hψ_mean : ∀ x ∈ S, ∫ p, ψ x p ∂rfSingleFeatureMeasure n R = 0 := fun x hx ↦ by
    rcases hx with ⟨hx_ball, hx_ginv, hx_int⟩
    let t1 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ 2 * R * sphereArea n * ℓ₀ p * Real.relu (inner ℝ p.1 x + p.2)
    have ht1_meas : Measurable t1 :=
      (measurable_const.mul hℓ₀_meas).mul
        (Real.lipschitzWith_relu.continuous.measurable.comp
          ((continuous_fst.inner continuous_const).add continuous_snd).measurable)
    have ht1_int : Integrable t1 (rfSingleFeatureMeasure n R) := by
      refine integrable_rfSingleFeatureMeasure_of_bounded (C := 4 * R ^ 2 * sphereArea n * M)
        hn hR ht1_meas fun w hw b hb ↦ ?_
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx_ball
      have hrelu : |Real.relu (inner ℝ w x + b)| ≤ 2 * R := by
        rw [abs_of_nonneg (Real.relu_nonneg _)]
        have hin : |inner ℝ w x| ≤ R :=
          (abs_real_inner_le_norm w x).trans (by rw [hw1, one_mul]; exact hxR)
        exact (Real.relu_le_abs _).trans
          ((abs_add_le _ _).trans (by linarith [abs_le.mpr hb]))
      have hs0 : 0 ≤ 2 * R * sphereArea n := mul_nonneg (by positivity) (sphereArea_pos n).le
      dsimp [t1]
      rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hℓ₀_bd (w, b)) hs0) hrelu
        (abs_nonneg _) (mul_nonneg hs0 hM0)).trans_eq (by ring)
    have ht1_eq : ∫ p, t1 p ∂rfSingleFeatureMeasure n R = g x := by
      rw [integral_rfSingleFeatureMeasure hn hR ht1_int]
      have hinner_eq :
          (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (∫ b in Icc (-R) R, t1 (w, b)) ∂μHE[n - 1]) =
          (2 * R * sphereArea n) *
            ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              (∫ b in Icc (-R) R, ℓ w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1] := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w hw ↦ ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun b hb ↦ ?_
        have hℓ₀_wb : ℓ₀ (w, b) = ℓ w b :=
          indicator_of_mem (show (w, b) ∈ dom from ⟨hw, hb⟩) (Function.uncurry ℓ)
        dsimp [t1]
        rw [hℓ₀_wb]
        ring
      have hne : 2 * R * sphereArea n ≠ 0 := mul_ne_zero (by positivity) (sphereArea_pos n).ne'
      rw [hinner_eq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      exact hx_int
    have hsub_eq : (fun p ↦ ψ x p) = fun p ↦ t1 p - g_inv x := funext fun _ ↦ rfl
    rw [hsub_eq, integral_sub ht1_int (integrable_const (g_inv x)), ht1_eq, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hx_ginv, sub_self]
  let γ : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun wb x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ψ x (wb i)
  let f : EuclideanSpace ℝ (Fin n) × Bool →
      (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → ℝ :=
    fun p wb ↦ (if p.2 then (1 : ℝ) else -1) * γ wb p.1
  have hf_meas : ∀ p, Measurable (f p) := fun p ↦
    measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hψ_meas p.1).comp (measurable_pi_apply i)))
  have hγ_bd : ∀ wb, ∀ x ∈ S, |γ wb x| ≤ β := fun wb x hx ↦ by
    dsimp [γ]
    rw [abs_mul, abs_inv, abs_of_pos hm_pos]
    calc
      (m : ℝ)⁻¹ * |∑ i : Fin m, ψ x (wb i)|
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |ψ x (wb i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, β :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hψ_bd x hx (wb i))
            (inv_nonneg.mpr hm_pos.le)
      _ = β := by simp [hm_pos.ne']
  have hf_bd : ∀ p, p.1 ∈ S → ∀ wb, |f p wb| ≤ β := fun p hp wb ↦ by
    dsimp [f]
    rw [abs_mul]
    have hsgn : |(if p.2 then (1 : ℝ) else -1)| = 1 := by cases p.2 <;> norm_num
    rw [hsgn, one_mul]
    exact hγ_bd wb p.1 hp
  have hγ_lip : ∀ wb x y, |γ wb x - γ wb y| ≤ L * dist x y := fun wb x y ↦ by
    dsimp [γ]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hm_pos]
    calc
      (m : ℝ)⁻¹ * |∑ i : Fin m, (ψ x (wb i) - ψ y (wb i))|
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |ψ x (wb i) - ψ y (wb i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, L * dist x y :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hψ_lip x y (wb i))
            (inv_nonneg.mpr hm_pos.le)
      _ = L * dist x y := by simp [hm_pos.ne']
  have hf_mean : ∀ p, p.1 ∈ S → ∫ wb, f p wb ∂rfParamMeasure n m R = 0 := fun p hp ↦ by
    have hterm_int : ∀ i : Fin m,
        Integrable (fun wb : Fin m → EuclideanSpace ℝ (Fin n) × ℝ ↦ ψ p.1 (wb i))
          (rfParamMeasure n m R) := fun i ↦
      Integrable.of_bound ((hψ_meas p.1).comp (measurable_pi_apply i)).aestronglyMeasurable β
        (ae_of_all _ fun wb ↦ (Real.norm_eq_abs _).trans_le (hψ_bd p.1 hp (wb i)))
    have hsum_eq :
        (∫ wb, f p wb ∂rfParamMeasure n m R) =
          (if p.2 then (1 : ℝ) else -1) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ wb, ψ p.1 (wb i) ∂rfParamMeasure n m R) := by
      dsimp [f, γ]
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i)]
    rw [hsum_eq]
    have hcoord0 : ∀ i : Fin m, ∫ wb, ψ p.1 (wb i) ∂rfParamMeasure n m R = 0 := fun i ↦ by
      rw [integral_eval_rfParamMeasure hn hR i (hψ_meas p.1).aestronglyMeasurable, hψ_mean p.1 hp]
    simp [hcoord0]
  have hf_subg_marg : ∀ p, p.1 ∈ S →
      ProbabilityTheory.HasSubgaussianMGF (f p) (Real.toNNReal (β / Real.sqrt m) ^ 2)
        (rfParamMeasure n m R) := fun p hp ↦ by
    let φp : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦ (if p.2 then (1 : ℝ) else -1) * ψ p.1 q
    have hφp_meas : Measurable φp := measurable_const.mul (hψ_meas p.1)
    have hφp_bd : ∀ q, |φp q| ≤ β := fun q ↦ by
      have hsgn : |(if p.2 then (1 : ℝ) else -1)| = 1 := by cases p.2 <;> norm_num
      dsimp [φp]
      rw [abs_mul, hsgn, one_mul]
      exact hψ_bd p.1 hp q
    have hφp_mean : ∫ q, φp q ∂rfSingleFeatureMeasure n R = 0 := by
      dsimp [φp]
      rw [integral_const_mul, hψ_mean p.1 hp, mul_zero]
    have hfeq : f p = fun wb ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, φp (wb i) := by
      ext wb; dsimp [f, γ, φp]; simp [Finset.mul_sum]
    rw [hfeq]
    exact hasSubgaussianMGF_avg_of_abs_le hn hm hR hβ_pos.le hφp_meas hφp_bd hφp_mean
  have hf_subg_inc : ∀ p, p.1 ∈ S → ∀ q, q.1 ∈ S →
      ProbabilityTheory.HasSubgaussianMGF (fun wb ↦ f p wb - f q wb)
        (Real.toNNReal (signAugDist L R β m p q) ^ 2) (rfParamMeasure n m R) := by
    intro p hp q hq
    let φpq : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
      (if p.2 then (1 : ℝ) else -1) * ψ p.1 z - (if q.2 then (1 : ℝ) else -1) * ψ q.1 z
    have hφpq_meas : Measurable φpq :=
      (measurable_const.mul (hψ_meas p.1)).sub (measurable_const.mul (hψ_meas q.1))
    have hφpq_mean : ∫ z, φpq z ∂rfSingleFeatureMeasure n R = 0 := by
      have hi1 : Integrable (fun z ↦ (if p.2 then (1 : ℝ) else -1) * ψ p.1 z)
          (rfSingleFeatureMeasure n R) :=
        integrable_rfSingleFeatureMeasure_of_bounded hn hR (measurable_const.mul (hψ_meas p.1))
          fun w _ b _ ↦ by
            have hsgn : |(if p.2 then (1 : ℝ) else -1)| = 1 := by cases p.2 <;> norm_num
            rw [abs_mul, hsgn, one_mul]; exact hψ_bd p.1 hp (w, b)
      have hi2 : Integrable (fun z ↦ (if q.2 then (1 : ℝ) else -1) * ψ q.1 z)
          (rfSingleFeatureMeasure n R) :=
        integrable_rfSingleFeatureMeasure_of_bounded hn hR (measurable_const.mul (hψ_meas q.1))
          fun w _ b _ ↦ by
            have hsgn : |(if q.2 then (1 : ℝ) else -1)| = 1 := by cases q.2 <;> norm_num
            rw [abs_mul, hsgn, one_mul]; exact hψ_bd q.1 hq (w, b)
      dsimp [φpq]
      rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hψ_mean p.1 hp,
        hψ_mean q.1 hq, mul_zero, mul_zero, sub_zero]
    have hsub_eq : (fun wb ↦ f p wb - f q wb) = fun wb ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, φpq (wb i) := by
      ext wb
      dsimp [f, γ, φpq]
      simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    rw [hsub_eq]
    by_cases hpq : p.2 = q.2
    · rw [signAugDist_of_eq L R β m hpq]
      have hA0 : 0 ≤ L * dist p.1 q.1 := mul_nonneg hL_pos.le dist_nonneg
      have hφpq_bd : ∀ z, |φpq z| ≤ L * dist p.1 q.1 := fun z ↦ by
        dsimp [φpq]
        rw [hpq, ← mul_sub, abs_mul]
        have hsgn : |(if q.2 then (1 : ℝ) else -1)| = 1 := by cases q.2 <;> norm_num
        rw [hsgn, one_mul]
        exact hψ_lip p.1 q.1 z
      exact hasSubgaussianMGF_avg_of_abs_le hn hm hR hA0 hφpq_meas hφpq_bd hφpq_mean
    · rw [signAugDist_of_ne L R β m hpq]
      have hA0 : 0 ≤ max (2 * β) (2 * L * R) := le_max_of_le_left (by positivity)
      have hφpq_bd : ∀ z, |φpq z| ≤ max (2 * β) (2 * L * R) := fun z ↦ by
        dsimp [φpq]
        have h1 : |(if p.2 then (1 : ℝ) else -1) * ψ p.1 z| ≤ β := by
          have hsgn : |(if p.2 then (1 : ℝ) else -1)| = 1 := by cases p.2 <;> norm_num
          rw [abs_mul, hsgn, one_mul]; exact hψ_bd p.1 hp z
        have h2 : |(if q.2 then (1 : ℝ) else -1) * ψ q.1 z| ≤ β := by
          have hsgn : |(if q.2 then (1 : ℝ) else -1)| = 1 := by cases q.2 <;> norm_num
          rw [abs_mul, hsgn, one_mul]; exact hψ_bd q.1 hq z
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (by
          rw [← two_mul]; exact le_max_left _ _))
      exact hasSubgaussianMGF_avg_of_abs_le hn hm hR hA0 hφpq_meas hφpq_bd hφpq_mean
  have hf_lip_aug : ∀ᵐ wb ∂rfParamMeasure n m R, ∀ p : EuclideanSpace ℝ (Fin n) × Bool, p.1 ∈ S →
      ∀ q : EuclideanSpace ℝ (Fin n) × Bool, q.1 ∈ S →
        |f p wb - f q wb| ≤ Real.sqrt m * signAugDist L R β m p q := by
    refine ae_of_all _ fun wb p hp q hq ↦ ?_
    by_cases hpq : p.2 = q.2
    · rw [signAugDist_of_eq L R β m hpq]
      have heq_mul : Real.sqrt m * (L * dist p.1 q.1 / Real.sqrt m) = L * dist p.1 q.1 := by
        field_simp [hsqrt_m.ne']
      rw [heq_mul]
      dsimp [f]
      rw [hpq, ← mul_sub, abs_mul]
      have hsgn : |(if q.2 then (1 : ℝ) else -1)| = 1 := by cases q.2 <;> norm_num
      rw [hsgn, one_mul]
      exact hγ_lip wb p.1 q.1
    · rw [signAugDist_of_ne L R β m hpq]
      have heq_mul : Real.sqrt m * (max (2 * β) (2 * L * R) / Real.sqrt m) =
          max (2 * β) (2 * L * R) := by
        field_simp [hsqrt_m.ne']
      rw [heq_mul]
      exact (abs_sub _ _).trans ((add_le_add (hf_bd p hp wb) (hf_bd q hq wb)).trans (by
        rw [← two_mul]; exact le_max_left _ _))
  have hZ_exp := dudley_signAugDomain_bound hn hm hS_ne hL_pos hR hβ_pos.le hS_ball
    hf_lip_aug (fun p _ ↦ hf_meas p) hf_mean hf_subg_marg hf_subg_inc
  let Z : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → ℝ := fun wb ↦
    sSup ((fun p : EuclideanSpace ℝ (Fin n) × Bool ↦ f p wb) '' (S ×ˢ (Set.univ : Set Bool)))
  obtain ⟨D, hD_cnt, hD_sub, hS_clD⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hD_ne : D.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    by_contra hemp
    have hcl := hS_clD hx₀
    simp [Set.not_nonempty_iff_eq_empty.mp hemp] at hcl
  let I : Set (EuclideanSpace ℝ (Fin n) × Bool) := D ×ˢ (Set.univ : Set Bool)
  have hI_cnt : Countable I := (hD_cnt.prod Set.countable_univ).to_subtype
  obtain ⟨d₀, hd₀⟩ := hD_ne
  have hI_ne : Nonempty I := ⟨⟨(d₀, true), hd₀, trivial⟩⟩
  have hZ_eq_iSup : ∀ wb, Z wb = ⨆ q : I, f q.1 wb := fun wb ↦ by
    have hbdd_S : BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × Bool ↦ f p wb) ''
        (S ×ˢ (Set.univ : Set Bool))) :=
      ⟨β, by rintro _ ⟨p, hp, rfl⟩; exact (le_abs_self _).trans (hf_bd p hp.1 wb)⟩
    have hbdd_I : BddAbove (Set.range fun q : I ↦ f q.1 wb) :=
      ⟨β, by rintro _ ⟨q, rfl⟩; exact (le_abs_self _).trans (hf_bd q.1 (hD_sub q.2.1) wb)⟩
    refine le_antisymm (csSup_le ((hS_ne.prod ⟨true, trivial⟩).image _) ?_)
      (ciSup_le fun q ↦ le_csSup hbdd_S ⟨q.1, ⟨hD_sub q.2.1, trivial⟩, rfl⟩)
    rintro _ ⟨p, hp, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcl := Metric.mem_closure_iff.mp (hS_clD hp.1) (ε / (L + 1)) (div_pos hε (by linarith))
    obtain ⟨y, hyD, hxy⟩ := hcl
    let q : I := ⟨(y, p.2), hyD, trivial⟩
    have hdiff : f p wb - f q.1 wb ≤ ε := by
      have hsgn : |(if p.2 then (1 : ℝ) else -1)| = 1 := by cases p.2 <;> norm_num
      have h1 : |f p wb - f q.1 wb| ≤ L * dist p.1 y := by
        dsimp [f, q]
        rw [← mul_sub, abs_mul, hsgn, one_mul]
        exact hγ_lip wb p.1 y
      have h2 : L * dist p.1 y ≤ L * (ε / (L + 1)) :=
        mul_le_mul_of_nonneg_left hxy.le hL_pos.le
      have h3 : L * (ε / (L + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < L + 1)]
        nlinarith
      exact (le_abs_self _).trans (h1.trans (h2.trans h3))
    have hle_sup : f q.1 wb ≤ ⨆ q' : I, f q'.1 wb := le_ciSup hbdd_I q
    linarith
  have hZ_meas : Measurable Z := by
    have h_eq : Z = fun wb ↦ (⨆ q : I, ((f q.1 wb : EReal))).toReal := by
      ext wb
      have hbdd_I : BddAbove (Set.range fun q : I ↦ f q.1 wb) :=
        ⟨β, by rintro _ ⟨q, rfl⟩; exact (le_abs_self _).trans (hf_bd q.1 (hD_sub q.2.1) wb)⟩
      rw [hZ_eq_iSup wb, iSup_eq_toReal_iSup_ereal hbdd_I]
    rw [h_eq]
    exact (Measurable.iSup fun q : I ↦ (hf_meas q.1).coe_real_ereal).ereal_toReal
  have hZ_bd_diff :
      ProbabilityTheory.HasBoundedDifferences Z (fun _ : Fin m ↦ 2 * β / (m : ℝ)) := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]
    intro i wb wb' hwb
    have hbdd : ∀ wb0, BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × Bool ↦ f p wb0) ''
        (S ×ˢ (Set.univ : Set Bool))) := fun wb0 ↦
      ⟨β, by rintro _ ⟨p, hp, rfl⟩; exact (le_abs_self _).trans (hf_bd p hp.1 wb0)⟩
    have hZ_le : ∀ wb₁ wb₂, (∀ j, j ≠ i → wb₁ j = wb₂ j) →
        Z wb₁ ≤ Z wb₂ + 2 * β / (m : ℝ) := fun wb₁ wb₂ h₁₂ ↦ by
      refine csSup_le ((hS_ne.prod ⟨true, trivial⟩).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hpt : |f p wb₁ - f p wb₂| ≤ 2 * β / (m : ℝ) := by
        dsimp [f, γ]
        rw [← mul_sub, abs_mul]
        have hsgn : |(if p.2 then (1 : ℝ) else -1)| = 1 := by cases p.2 <;> norm_num
        rw [hsgn, one_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv,
          abs_of_pos hm_pos]
        have hsum : ∑ j : Fin m, (ψ p.1 (wb₁ j) - ψ p.1 (wb₂ j)) =
            ψ p.1 (wb₁ i) - ψ p.1 (wb₂ i) := by
          refine Finset.sum_eq_single i (fun j _ hji ↦ ?_)
            (fun hi' ↦ absurd (Finset.mem_univ i) hi')
          rw [h₁₂ j hji, sub_self]
        rw [hsum, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        exact (abs_sub _ _).trans
          ((add_le_add (hψ_bd p.1 hp.1 (wb₁ i)) (hψ_bd p.1 hp.1 (wb₂ i))).trans
            (by rw [← two_mul]))
      have hsup_le : f p wb₂ ≤ Z wb₂ := le_csSup (hbdd wb₂) ⟨p, hp, rfl⟩
      linarith [(le_abs_self _).trans hpt]
    exact abs_sub_le_iff.mpr ⟨by linarith [hZ_le wb wb' hwb],
      by linarith [hZ_le wb' wb (fun j hj ↦ (hwb j hj).symm)]⟩
  refine ⟨c, S, hc_meas, hc_box, hS_ball, hS_null, hS_ae, ?_⟩
  intro δ hδ0 hδ1
  have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  let ε : ℝ := (4 * β / Real.sqrt m) * Real.sqrt (Real.log δ⁻¹)
  have hε0 : 0 ≤ ε := by positivity
  let goodSet : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
    {wb | Z wb < (∫ y, Z y ∂rfParamMeasure n m R) + ε}
  have hgood_meas : MeasurableSet goodSet := measurableSet_lt hZ_meas measurable_const
  let E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) := validRFParamSet n m R ∩ goodSet
  have hE_meas : MeasurableSet E := (measurableSet_validRFParamSet n m R).inter hgood_meas
  have hcompl_eq : goodSetᶜ = {wb | ε ≤ Z wb - ∫ y, Z y ∂rfParamMeasure n m R} := by
    ext wb
    simp only [mem_compl_iff, mem_ofPred_eq, goodSet, not_lt]
    constructor <;> intro h <;> linarith
  have hMcDiarmid := hZ_bd_diff.measureReal_sub_integral_ge_le
    (fun _ : Fin m ↦ rfSingleFeatureMeasure n R) hZ_meas hε0
  rw [← rfParamMeasure_def] at hMcDiarmid
  have hexp_le : Real.exp (-2 * ε ^ 2 / ∑ _i : Fin m, (2 * β / (m : ℝ)) ^ 2) ≤ δ := by
    have hsum_eq : ∑ _i : Fin m, (2 * β / (m : ℝ)) ^ 2 = 4 * β ^ 2 / (m : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']; ring
    have hε_sq : ε ^ 2 = (16 * β ^ 2 / (m : ℝ)) * Real.log δ⁻¹ := by
      dsimp [ε]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hlog_pos.le]; ring
    have hden_ne : 4 * β ^ 2 / (m : ℝ) ≠ 0 :=
      (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hβ_pos)) hm_pos).ne'
    have hexp_val : -2 * ε ^ 2 / ∑ _i : Fin m, (2 * β / (m : ℝ)) ^ 2 = -8 * Real.log δ⁻¹ := by
      rw [hsum_eq, hε_sq]; field_simp [hden_ne]; ring
    calc
      Real.exp (-2 * ε ^ 2 / ∑ _i : Fin m, (2 * β / (m : ℝ)) ^ 2)
        = Real.exp (-8 * Real.log δ⁻¹) := by rw [hexp_val]
      _ ≤ Real.exp (-Real.log δ⁻¹) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hδ0), inv_inv]
  have hgood_compl_le : (rfParamMeasure n m R).real goodSetᶜ ≤ δ :=
    hcompl_eq ▸ (hMcDiarmid.trans hexp_le)
  have hE_prob : 1 - δ ≤ (rfParamMeasure n m R).real E := by
    have hE_eq_diff : E = goodSet \ (goodSet \ validRFParamSet n m R) := by
      ext wb; simp only [E, mem_inter_iff, mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun _ ↦ h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 h1, h1⟩⟩
    have hdiff_null : (rfParamMeasure n m R) (goodSet \ validRFParamSet n m R) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) (rfParamMeasure_validRFParamSet_compl hn hR)
    have hmeas_E_eq : (rfParamMeasure n m R).real E = (rfParamMeasure n m R).real goodSet := by
      rw [Measure.real, Measure.real, hE_eq_diff, measure_sdiff_null hdiff_null]
    rw [hmeas_E_eq]
    have hcompl : (rfParamMeasure n m R).real goodSetᶜ = 1 - (rfParamMeasure n m R).real goodSet :=
      MeasureTheory.probReal_compl_eq_one_sub hgood_meas
    linarith
  refine ⟨E, hE_meas, hE_prob, fun wb hwb ↦ ?_⟩
  have hvalid_wb := hwb.1
  rw [validRFParamSet_def] at hvalid_wb
  refine ⟨hvalid_wb, hc_box wb, fun x hx ↦ ?_⟩
  have hnet_eq : rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x = γ wb x := by
    rw [rfNet_eq_sum]
    have hcoef : ∀ i : Fin m, (c wb).ofLp i = (2 * R * sphereArea n * ℓ₀ (wb i)) / (m : ℝ) :=
      fun _ ↦ rfl
    simp_rw [hcoef]
    dsimp [γ, ψ]
    rw [← hx.2.1]
    have hconst_sum : ∑ _i : Fin m, g x = (m : ℝ) * g x := by simp [nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hconst_sum, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hm_pos.ne', one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hγ_le_Z : |γ wb x| ≤ Z wb := by
    have hbdd_S : BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × Bool ↦ f p wb) ''
        (S ×ˢ (Set.univ : Set Bool))) :=
      ⟨β, by rintro _ ⟨p, hp, rfl⟩; exact (le_abs_self _).trans (hf_bd p hp.1 wb)⟩
    have hpos_le : γ wb x ≤ Z wb := by
      have h1 : f (x, true) wb = γ wb x := by simp [f]
      rw [← h1]; exact le_csSup hbdd_S ⟨(x, true), ⟨hx, trivial⟩, rfl⟩
    have hneg_le : -(γ wb x) ≤ Z wb := by
      have h1 : f (x, false) wb = -(γ wb x) := by simp [f]
      rw [← h1]; exact le_csSup hbdd_S ⟨(x, false), ⟨hx, trivial⟩, rfl⟩
    exact abs_le.mpr ⟨by linarith, hpos_le⟩
  have hdudley_const :
      (3 * β + 3 * R * L / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) ≤
        (approxConst n R ρ / Real.sqrt m) * Real.sqrt n := by
    rw [Real.sqrt_div (Nat.cast_nonneg n),
      show (3 * β + 3 * R * L / 2) * (Real.sqrt n / Real.sqrt m) =
        ((3 * β + 3 * R * L / 2) / Real.sqrt m) * Real.sqrt n by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (dudley_three_beta_add_le_approxConst hR hρ.le) hsqrt_m.le)
      (Real.sqrt_nonneg n)
  have hhoeff_const :
      ε ≤ (approxConst n R ρ / Real.sqrt m) * Real.sqrt (Real.log δ⁻¹) := by
    dsimp [ε]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (four_mul_beta_le_approxConst hR hρ.le) hsqrt_m.le)
      (Real.sqrt_nonneg _)
  have hZ_lt : Z wb < (∫ y, Z y ∂rfParamMeasure n m R) + ε := hwb.2
  rw [hnet_eq]
  calc
    |γ wb x| ≤ Z wb := hγ_le_Z
    _ ≤ (∫ y, Z y ∂rfParamMeasure n m R) + ε := hZ_lt.le
    _ ≤ (approxConst n R ρ / Real.sqrt m) * Real.sqrt n +
          (approxConst n R ρ / Real.sqrt m) * Real.sqrt (Real.log δ⁻¹) :=
        add_le_add (hZ_exp.trans hdudley_const) hhoeff_const
    _ = (approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by ring

private lemma prop_generalApproximation_uniform_zero {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal 0) :
    ∃ (c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m))
      (S : Set (EuclideanSpace ℝ (Fin n))),
      Measurable c ∧
      (∀ wb, c wb ∈ paramBox m (paramBoundConst n R 0)) ∧
      S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S) = 0 ∧
      (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R), x ∈ S) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
          MeasurableSet E ∧
          1 - δ ≤ (rfParamMeasure n m R).real E ∧
          ∀ wb ∈ E,
            ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
              (∀ i, |(wb i).2| ≤ R)) ∧
            c wb ∈ paramBox m (paramBoundConst n R 0) ∧
            ∀ x ∈ S,
              |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
                (approxConst n R 0 / Real.sqrt m) *
                  (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  have := isProbabilityMeasure_rfParamMeasure (m := m) hn hR
  obtain ⟨hg_inv_bd, _, _, hg_ae⟩ :=
    fourierInv_fourier_ofReal_spec hn le_rfl hg_int hg_smooth
  let g_inv : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (𝓕⁻ (𝓕 (fun y ↦ (g y : ℂ))) x).re
  have hg_inv0 : ∀ x, g_inv x = 0 := fun x ↦ by
    have hbd := hg_inv_bd x
    rw [mul_zero] at hbd
    exact abs_nonpos_iff.mp hbd
  let c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m) := fun _ ↦ 0
  have hc_box : ∀ wb, c wb ∈ paramBox m (paramBoundConst n R 0) := fun wb ↦ by
    rw [mem_paramBox_iff]
    intro i
    simp [c, paramBoundConst_def]
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R | g x = g_inv x}
  have hS_ball : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun _ hx ↦ hx.1
  have hS_ae : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hg_ae] with x hx h1
    exact ⟨hx, h1⟩
  have hS_null : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S) = 0 := by
    rw [show Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S =
      Sᶜ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R by ext; simp [and_comm],
      ← Measure.restrict_apply' measurableSet_closedBall]
    exact ae_iff.mp hS_ae
  refine ⟨c, S, measurable_const, hc_box, hS_ball, hS_null, hS_ae, ?_⟩
  intro δ hδ0 _
  refine ⟨validRFParamSet n m R, measurableSet_validRFParamSet n m R,
    by rw [rfParamMeasure_real_validRFParamSet hn hR]; linarith, fun wb hwb ↦ ?_⟩
  rw [validRFParamSet_def] at hwb
  refine ⟨hwb, hc_box wb, fun x hx ↦ ?_⟩
  have hnet0 : rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x = 0 := by
    rw [rfNet_eq_sum]
    simp [c]
  have hgx0 : g x = 0 := hx.2.trans (hg_inv0 x)
  rw [hnet0, hgx0, sub_zero, abs_zero, approxConst_def]
  simp

private lemma prop_generalApproximation_uniform_set {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m))
      (S : Set (EuclideanSpace ℝ (Fin n))),
      Measurable c ∧
      (∀ wb, c wb ∈ paramBox m (paramBoundConst n R ρ)) ∧
      S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ S) = 0 ∧
      (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R), x ∈ S) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
          MeasurableSet E ∧
          1 - δ ≤ (rfParamMeasure n m R).real E ∧
          ∀ wb ∈ E,
            ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
              (∀ i, |(wb i).2| ≤ R)) ∧
            c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
            ∀ x ∈ S,
              |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
                (approxConst n R ρ / Real.sqrt m) *
                  (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · exact prop_generalApproximation_uniform_zero hn hm hR hg_int hg_smooth
  · exact prop_generalApproximation_uniform_pos hn hm hR hρ_pos hg_int hg_smooth

/-! ### Proposition 1 (`\label{prop:generalApproximation}`): Random Feature $L^\infty$ Bounds -/

/-- Uniform-in-$\delta$ random feature $L^\infty(B_R)$ approximation bound
(`\label{prop:generalApproximation}`): for $n, m \ge 1$, $R > 0$, $\rho \ge 0$, and
$g \in L^1(\mathbb{R}^n)$ with $\|g\|_{F^{n+3}} \le \rho$, there is a single measurable
coefficient selector $\bm{c}(\bm{w}, \bm{b}) \in \Theta$ such that for every $\delta \in (0, 1)$,
with probability at least $1 - \delta$ under `rfParamMeasure n m R`, the random feature network
approximates $g$ almost everywhere on $\overline{B}_R(0)$ (and in `eLpNormEssSup`) within
$\frac{\kappa}{\sqrt{m}}(\sqrt{n} + \sqrt{\log(\delta^{-1})})$. -/
theorem prop_generalApproximation_uniform_ae {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m),
      Measurable c ∧
      (∀ wb, c wb ∈ paramBox m (paramBoundConst n R ρ)) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
          MeasurableSet E ∧
          1 - δ ≤ (rfParamMeasure n m R).real E ∧
          ∀ wb ∈ E,
            ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
              (∀ i, |(wb i).2| ≤ R)) ∧
            c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
            (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
              |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
                (approxConst n R ρ / Real.sqrt m) *
                  (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) ∧
            eLpNormEssSup
              (fun x ↦ rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x)
              (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) ≤
                ENNReal.ofReal
                  ((approxConst n R ρ / Real.sqrt m) *
                    (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) := by
  obtain ⟨c, S, hc_meas, hc_box, _, _, hS_ae, hδ⟩ :=
    prop_generalApproximation_uniform_set hn hm hR hρ hg_int hg_smooth
  refine ⟨c, hc_meas, hc_box, fun δ hδ0 hδ1 ↦ ?_⟩
  obtain ⟨E, hE_meas, hE_prob, hE_mem⟩ := hδ δ hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun wb hwb ↦ ?_⟩
  obtain ⟨hvalid, hbox, hS_bd⟩ := hE_mem wb hwb
  have hae : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
        (approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
    filter_upwards [hS_ae] with x hx
    exact hS_bd x hx
  have hess : eLpNormEssSup
      (fun x ↦ rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x)
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) ≤
      ENNReal.ofReal
        ((approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) := by
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hae] with x hx
    rwa [Real.norm_eq_abs]
  exact ⟨hvalid, hbox, hae, hess⟩

/-- Random feature $L^\infty(B_R)$ approximation bound (`\label{prop:generalApproximation}`) for a
fixed confidence level $\delta \in (0, 1)$, yielding a measurable event $E$ of probability at
least $1 - \delta$ and a measurable coefficient selector $\bm{c} \in \Theta$. -/
theorem prop_generalApproximation_ae {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ δ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ))
      (c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m)),
      MeasurableSet E ∧
      Measurable c ∧
      1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E,
        ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
          (∀ i, |(wb i).2| ≤ R)) ∧
        c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
        (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
          |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
            (approxConst n R ρ / Real.sqrt m) *
              (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) ∧
        eLpNormEssSup
          (fun x ↦ rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x)
          (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) ≤
            ENNReal.ofReal
              ((approxConst n R ρ / Real.sqrt m) *
                (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) := by
  obtain ⟨c, hc_meas, _, hδ⟩ :=
    prop_generalApproximation_uniform_ae hn hm hR hρ hg_int hg_smooth
  obtain ⟨E, hE_meas, hE_prob, hE_mem⟩ := hδ δ hδ0 hδ1
  exact ⟨E, c, hE_meas, hc_meas, hE_prob, hE_mem⟩

/-- Pointwise-everywhere uniform-in-$\delta$ strengthening of Proposition 1 on $\overline{B}_R(0)$
when $g$ is continuous. -/
theorem prop_generalApproximation_uniform_of_continuous {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume) (hg_cont : Continuous g)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m),
      Measurable c ∧
      (∀ wb, c wb ∈ paramBox m (paramBoundConst n R ρ)) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
          MeasurableSet E ∧
          1 - δ ≤ (rfParamMeasure n m R).real E ∧
          ∀ wb ∈ E,
            ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
              (∀ i, |(wb i).2| ≤ R)) ∧
            c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
            ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
              |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
                (approxConst n R ρ / Real.sqrt m) *
                  (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  obtain ⟨c, S, hc_meas, hc_box, _, hS_null, _, hδ⟩ :=
    prop_generalApproximation_uniform_set hn hm hR hρ hg_int hg_smooth
  obtain ⟨_, hclS⟩ := closedBall_subset_closure_of_volume_sdiff_eq_zero hR hS_null
  refine ⟨c, hc_meas, hc_box, fun δ hδ0 hδ1 ↦ ?_⟩
  obtain ⟨E, hE_meas, hE_prob, hE_mem⟩ := hδ δ hδ0 hδ1
  refine ⟨E, hE_meas, hE_prob, fun wb hwb ↦ ?_⟩
  obtain ⟨hvalid, hbox, hS_bd⟩ := hE_mem wb hwb
  refine ⟨hvalid, hbox, fun x hx ↦ ?_⟩
  let err : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) y - g y|
  have herr_cont : Continuous err :=
    continuous_abs.comp ((continuous_rfNet_right _ _ _).sub hg_cont)
  have hclosed : IsClosed {y | err y ≤
      (approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))} :=
    isClosed_le herr_cont continuous_const
  exact hclosed.closure_subset_iff.mpr hS_bd (hclS hx)

/-- Pointwise-everywhere Proposition 1 bound on $\overline{B}_R(0)$ for a fixed confidence level
$\delta \in (0, 1)$ when $g$ is continuous. -/
theorem prop_generalApproximation_of_continuous {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ δ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume) (hg_cont : Continuous g)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ))
      (c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m)),
      MeasurableSet E ∧
      Measurable c ∧
      1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E,
        ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
          (∀ i, |(wb i).2| ≤ R)) ∧
        c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
            (approxConst n R ρ / Real.sqrt m) *
              (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  obtain ⟨c, hc_meas, _, hδ⟩ :=
    prop_generalApproximation_uniform_of_continuous hn hm hR hρ hg_int hg_cont hg_smooth
  obtain ⟨E, hE_meas, hE_prob, hE_mem⟩ := hδ δ hδ0 hδ1
  exact ⟨E, c, hE_meas, hc_meas, hE_prob, hE_mem⟩

/-- Deterministic existence corollary of Proposition 1 (`a.e.` on $\overline{B}_R(0)$): since
$1 - \delta > 0$, there exists a parameter realization $(w, b, \tilde{\theta})$ with
$w_i \in \mathbb{S}^{n-1}$, $|b_i| \le R$, and $\tilde{\theta} \in \Theta$ achieving the
Proposition 1 approximation bound. -/
theorem prop_generalApproximation_exists_ae {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ δ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (θTilde : EuclideanSpace ℝ (Fin m)),
      (∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      (∀ i, |b i| ≤ R) ∧
      θTilde ∈ paramBox m (paramBoundConst n R ρ) ∧
      (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
        |rfNet w b θTilde x - g x| ≤
          (approxConst n R ρ / Real.sqrt m) *
            (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) ∧
      eLpNormEssSup
        (fun x ↦ rfNet w b θTilde x - g x)
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) ≤
          ENNReal.ofReal
            ((approxConst n R ρ / Real.sqrt m) *
              (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) := by
  obtain ⟨E, c, _, _, hE_prob, hE_mem⟩ :=
    prop_generalApproximation_ae hn hm hR hρ hδ0 hδ1 hg_int hg_smooth
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hE_prob
    linarith
  obtain ⟨wb, hwb⟩ := hE_ne
  obtain ⟨⟨hw, hb⟩, hbox, hae, hess⟩ := hE_mem wb hwb
  exact ⟨fun i ↦ (wb i).1, fun i ↦ (wb i).2, c wb, hw, hb, hbox, hae, hess⟩

/-- Deterministic existence corollary of Proposition 1 (everywhere on $\overline{B}_R(0)$ when $g$
is continuous). -/
theorem prop_generalApproximation_exists_of_continuous {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R ρ δ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume) (hg_cont : Continuous g)
    (hg_smooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ) :
    ∃ (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (θTilde : EuclideanSpace ℝ (Fin m)),
      (∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      (∀ i, |b i| ≤ R) ∧
      θTilde ∈ paramBox m (paramBoundConst n R ρ) ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        |rfNet w b θTilde x - g x| ≤
          (approxConst n R ρ / Real.sqrt m) *
            (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  obtain ⟨E, c, _, _, hE_prob, hE_mem⟩ :=
    prop_generalApproximation_of_continuous hn hm hR hρ hδ0 hδ1 hg_int hg_cont hg_smooth
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hE_prob
    linarith
  obtain ⟨wb, hwb⟩ := hE_ne
  obtain ⟨⟨hw, hb⟩, hbox, hpt⟩ := hE_mem wb hwb
  exact ⟨fun i ↦ (wb i).1, fun i ↦ (wb i).2, c wb, hw, hb, hbox, hpt⟩

/-- Finiteness formulation of Proposition 1 (`\label{prop:generalApproximation}`), matching the
printed hypothesis $\|g\|_{F^{n+3}} < \infty$ with $\rho = \|g\|_{F^{n+3}}.\mathrm{toReal}$. -/
theorem prop_generalApproximation_finite_ae {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g volume)
    (hg_fin : fourierSmoothnessNormReal (n + 3) g < ⊤) :
    let ρ : ℝ := (fourierSmoothnessNormReal (n + 3) g).toReal
    ∃ c : (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin m),
      Measurable c ∧
      (∀ wb, c wb ∈ paramBox m (paramBoundConst n R ρ)) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
          MeasurableSet E ∧
          1 - δ ≤ (rfParamMeasure n m R).real E ∧
          ∀ wb ∈ E,
            ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
              (∀ i, |(wb i).2| ≤ R)) ∧
            c wb ∈ paramBox m (paramBoundConst n R ρ) ∧
            (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
              |rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x| ≤
                (approxConst n R ρ / Real.sqrt m) *
                  (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) ∧
            eLpNormEssSup
              (fun x ↦ rfNet (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) (c wb) x - g x)
              (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) ≤
                ENNReal.ofReal
                  ((approxConst n R ρ / Real.sqrt m) *
                    (Real.sqrt n + Real.sqrt (Real.log δ⁻¹))) := by
  intro ρ
  have hsmooth : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ := by
    rw [ENNReal.ofReal_toReal hg_fin.ne]
  exact prop_generalApproximation_uniform_ae hn hm hR ENNReal.toReal_nonneg hg_int hsmooth

end

end Papers.arxiv_2510_05386
