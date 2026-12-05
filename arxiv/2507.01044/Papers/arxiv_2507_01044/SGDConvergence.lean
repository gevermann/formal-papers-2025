module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Smooth Descent and Robbins–Monro Stochastic Gradient Convergence

Formalizes the deterministic and stochastic gradient descent machinery for Section V of Vivek S.
Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), under standard Lean axioms:

1. **Smooth gradient descent and convex first-order optimality**: `sgdStep` API, quadratic
   Taylor bound (`abs_sub_sub_inner_gradient_le_of_lipschitz`), smooth descent inequalities
   (`descent_lemma_sgdStep`, `descent_lemma_gradient_step`), convex first-order optimality
   (`inner_gradient_le_sub_of_convexOn`), and differentiation under the expectation
   (`expectedRisk`, `hasGradientAt_expectedRisk`, `gradient_expectedRisk_lipschitz`,
   `norm_gradient_expectedRisk_le`).
2. **Robbins–Monro SGD descent engine and expected convergence**: deterministic Robbins–Monro
   descent (`summable_mul_of_sgd_descent`, `exists_tendsto_of_sgd_descent`,
   `not_eventually_ge_pos_of_sgd_descent`, `frequently_lt_of_sgd_descent`,
   `tendsto_grad_sq_zero_of_sgd_descent_of_tendsto`, `tendsto_grad_sq_zero_of_sgd_descent`) and
   stochastic SGD expected-risk convergence (`asymptotic_sgd_expected_loss_and_grad_sq_tendsto`).
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset MeasureTheory ProbabilityTheory Function
open scoped RealInnerProductSpace

variable {p d : ℕ}

/-! ### 1. Smooth Gradient Descent and Convex First-Order Optimality -/

section SGDStep
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One stochastic gradient descent step `β - a • grad`. -/
def sgdStep (a : ℝ) (β grad : E) : E := β - a • grad

theorem sgdStep_def (a : ℝ) (β grad : E) : sgdStep a β grad = β - a • grad := by rfl

@[simp, grind =] theorem sgdStep_zero_step (β grad : E) : sgdStep 0 β grad = β := by simp [sgdStep]

@[simp, grind =] theorem sgdStep_zero_grad (a : ℝ) (β : E) : sgdStep a β 0 = β := by simp [sgdStep]

theorem sgdStep_sub_self (a : ℝ) (β grad : E) : sgdStep a β grad - β = -(a • grad) := by
  rw [sgdStep_def, sub_sub_cancel_left]

end SGDStep

theorem norm_sgdStep_sub_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (β grad : E) : ‖sgdStep a β grad - β‖ = |a| * ‖grad‖ := by
  rw [sgdStep_sub_self, norm_neg, norm_smul, Real.norm_eq_abs]

private lemma hasDerivAt_comp_add_smul {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {g β h : EuclideanSpace ℝ (Fin p)} {t : ℝ} (hgrad : HasGradientAt F g (β + t • h)) :
    HasDerivAt (fun s : ℝ ↦ F (β + s • h)) ⟪g, h⟫ t := by
  have hf := (hasGradientAt_iff_hasFDerivAt.mp hgrad).comp_hasDerivAt t
    (by simpa only [zero_add, one_smul] using ((hasDerivAt_id t).smul_const h).const_add β)
  rwa [InnerProductSpace.toDual_apply_apply] at hf

/-- Quadratic Taylor bound for an `L`-smooth function `F : ℝ^p → ℝ` via the mean value theorem. -/
theorem abs_sub_sub_inner_gradient_le_of_lipschitz {F : EuclideanSpace ℝ (Fin p) → ℝ} {L : ℝ}
    (hgrad : ∀ u, HasGradientAt F (gradient F u) u)
    (hLip : ∀ u v, ‖gradient F u - gradient F v‖ ≤ L * ‖u - v‖)
    (β h : EuclideanSpace ℝ (Fin p)) :
    |F (β + h) - F β - ⟪gradient F β, h⟫| ≤ (L / 2) * ‖h‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ F (β + t • h) - F β - t * ⟪gradient F β, h⟫
  have hφ_d (t : ℝ) : HasDerivAt φ ⟪gradient F (β + t • h) - gradient F β, h⟫ t := by
    have hsub := ((hasDerivAt_comp_add_smul (hgrad (β + t • h))).sub_const (F β)).fun_sub
      (by simpa using (hasDerivAt_id t).mul_const ⟪gradient F β, h⟫)
    rwa [(hasGradientAt_iff_hasFDerivAt.mp (hgrad β)).fderiv,
      InnerProductSpace.toDual_apply_apply, ← inner_sub_left] at hsub
  have hq_d (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖h‖ ^ 2) (L * t * ‖h‖ ^ 2) t := by
    convert (((by simpa using hasDerivAt_pow 2 t) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t)
      |>.const_mul (L / 2)).mul_const (‖h‖ ^ 2) using 1; ring
  have hsign : ∀ σ : ℝ, |σ| ≤ 1 → σ * φ 1 ≤ (L / 2) * ‖h‖ ^ 2 := fun σ hσ ↦ by
    let ψ : ℝ → ℝ := fun t ↦ (L / 2) * t ^ 2 * ‖h‖ ^ 2 - σ * φ t
    have hψ_d (t : ℝ) : HasDerivAt ψ
        (L * t * ‖h‖ ^ 2 - σ * ⟪gradient F (β + t • h) - gradient F β, h⟫) t :=
      (hq_d t).fun_sub ((hφ_d t).const_mul σ)
    have hmono : MonotoneOn ψ (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hψ_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hψ_d t).deriv]
        have ht0 : 0 ≤ t := (Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)).1
        have hb : |⟪gradient F (β + t • h) - gradient F β, h⟫| ≤ L * t * ‖h‖ ^ 2 :=
          (abs_real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_right (hLip _ _) (norm_nonneg h)).trans_eq <| by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]; ring
        have hmul : σ * ⟪gradient F (β + t • h) - gradient F β, h⟫ ≤ L * t * ‖h‖ ^ 2 :=
          (le_abs_self _).trans <| by
            rw [abs_mul]; exact (mul_le_mul hσ hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith
    have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp only [ψ] at hle; rw [show φ 0 = 0 by simp [φ]] at hle; nlinarith
  rw [← show φ 1 = F (β + h) - F β - ⟪gradient F β, h⟫ by simp [φ], abs_le]
  exact ⟨by linarith [hsign (-1) (by norm_num)], by linarith [hsign 1 (by norm_num)]⟩

/-- Smooth descent inequality for a general SGD step `sgdStep a β g`. -/
theorem descent_lemma_sgdStep {F : EuclideanSpace ℝ (Fin p) → ℝ} {L : ℝ}
    (hgrad : ∀ u, HasGradientAt F (gradient F u) u)
    (hLip : ∀ u v, ‖gradient F u - gradient F v‖ ≤ L * ‖u - v‖)
    (a : ℝ) (β g : EuclideanSpace ℝ (Fin p)) :
    F (sgdStep a β g) ≤ F β - a * ⟪gradient F β, g⟫ + (L / 2) * a ^ 2 * ‖g‖ ^ 2 := by
  have hb := abs_sub_sub_inner_gradient_le_of_lipschitz hgrad hLip β (-(a • g))
  rw [show β + -(a • g) = sgdStep a β g by rw [sgdStep_def, sub_eq_add_neg], inner_neg_right,
    real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb
  linarith [(abs_le.mp hb).2]

/-- Smooth descent inequality for an exact gradient step `sgdStep a β (gradient F β)`. -/
theorem descent_lemma_gradient_step {F : EuclideanSpace ℝ (Fin p) → ℝ} {L : ℝ}
    (hgrad : ∀ u, HasGradientAt F (gradient F u) u)
    (hLip : ∀ u v, ‖gradient F u - gradient F v‖ ≤ L * ‖u - v‖)
    (a : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    F (sgdStep a β (gradient F β)) ≤
      F β - a * ‖gradient F β‖ ^ 2 + (L / 2) * a ^ 2 * ‖gradient F β‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using descent_lemma_sgdStep hgrad hLip a β (gradient F β)

/-- First-order supporting-hyperplane inequality for a convex differentiable function on `D`. -/
theorem inner_gradient_le_sub_of_convexOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ConvexOn ℝ D f) {β : EuclideanSpace ℝ (Fin p)}
    (hβ : β ∈ D) (hgrad : HasGradientAt f (gradient f β) β) :
    ∀ y ∈ D, ⟪gradient f β, y - β⟫ ≤ f y - f β := fun y hy ↦ by
  have hd : HasDerivAt (fun s : ℝ ↦ f (β + s • (y - β))) ⟪gradient f β, y - β⟫ 0 := by
    simpa using hasDerivAt_comp_add_smul
      (by simpa using hgrad : HasGradientAt f (gradient f β) (β + (0 : ℝ) • (y - β)))
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Filter.Eventually.and self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one))] with t ⟨ht0, ht1⟩
  have hconv : f (β + t • (y - β)) ≤ (1 - t) * f β + t * f y := by
    rw [show β + t • (y - β) = (1 - t) • β + t • y by module]
    simpa only [smul_eq_mul] using hf.2 hβ hy (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  simp only [zero_add, smul_eq_mul, zero_smul, add_zero]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : f (β + t • (y - β)) - f β ≤ t * (f y - f β))
    (inv_nonneg.mpr ht0.le)
  rwa [inv_mul_cancel_left₀ ht0.ne'] at hmul

/-- Population expected risk `E[F_β(X)]`. -/
noncomputable def expectedRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ ω, F β (X ω) ∂μ

theorem expectedRisk_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin p)) :
    expectedRisk μ F X β = ∫ ω, F β (X ω) ∂μ := by rfl

section ExpectedRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
  (hgrad : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradient (fun v ↦ F v x) u) u)
  (hLip : ∀ x u v, ‖gradient (fun w ↦ F w x) u - gradient (fun w ↦ F w x) v‖ ≤ L * ‖u - v‖)
  (hF_int : ∀ u, Integrable (fun ω ↦ F u (X ω)) μ)

include hL hgrad hLip hF_int

/-- Differentiation under the expectation for `expectedRisk μ F X` under uniform `L`-smoothness. -/
theorem hasGradientAt_expectedRisk {β : EuclideanSpace ℝ (Fin p)}
    (hg_int : Integrable (fun ω ↦ gradient (fun v ↦ F v (X ω)) β) μ) :
    HasGradientAt (expectedRisk μ F X) (∫ ω, gradient (fun v ↦ F v (X ω)) β ∂μ) β := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin p))
    (div_pos hc (by linarith : (0 : ℝ) < L / 2 + 1))] with h hh
  have hh_lt : ‖h‖ < c / (L / 2 + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ h
  have hT_comm : (∫ ω, ⟪gradient (fun v ↦ F v (X ω)) β, h⟫ ∂μ) =
      ⟪∫ ω, gradient (fun v ↦ F v (X ω)) β ∂μ, h⟫ := by
    simpa only [T, InnerProductSpace.toDual_apply_apply, real_inner_comm h] using
      T.integral_comp_comm hg_int
  have hT_int : Integrable (fun ω ↦ ⟪gradient (fun v ↦ F v (X ω)) β, h⟫) μ := by
    simpa only [T, InnerProductSpace.toDual_apply_apply, real_inner_comm h] using
      T.integrable_comp hg_int
  have hF_sub : Integrable (fun ω ↦ F (β + h) (X ω) - F β (X ω)) μ :=
    (hF_int (β + h)).sub (hF_int β)
  have hbound : ‖expectedRisk μ F X (β + h) - expectedRisk μ F X β -
      ⟪∫ ω, gradient (fun v ↦ F v (X ω)) β ∂μ, h⟫‖ ≤ (L / 2) * ‖h‖ ^ 2 := by
    rw [expectedRisk_def, expectedRisk_def, ← hT_comm, ← integral_sub (hF_int (β + h)) (hF_int β),
      ← integral_sub hF_sub hT_int]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono (hF_sub.sub hT_int).norm (integrable_const _) fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_sub_sub_inner_gradient_le_of_lipschitz
          (fun u ↦ hgrad u (X ω)) (fun u v ↦ hLip (X ω) u v) β h).trans_eq <| by
        simp [integral_const, probReal_univ]
  have hmul : ‖h‖ * (L / 2 + 1) < c :=
    (lt_div_iff₀ (by linarith : (0 : ℝ) < L / 2 + 1)).mp hh_lt
  calc
    ‖expectedRisk μ F X (β + h) - expectedRisk μ F X β -
        ⟪∫ ω, gradient (fun v ↦ F v (X ω)) β ∂μ, h⟫‖
      ≤ (L / 2) * ‖h‖ ^ 2 := hbound
    _ = (L / 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ (‖h‖ * (L / 2 + 1)) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (norm_nonneg h)
    _ ≤ c * ‖h‖ := by gcongr

/-- Uniform `L`-smoothness transfers to `expectedRisk μ F X`. -/
theorem gradient_expectedRisk_lipschitz
    (hg_int : ∀ u, Integrable (fun ω ↦ gradient (fun v ↦ F v (X ω)) u) μ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    ‖gradient (expectedRisk μ F X) u - gradient (expectedRisk μ F X) v‖ ≤ L * ‖u - v‖ := by
  rw [(hasGradientAt_expectedRisk hL hgrad hLip hF_int (hg_int u)).gradient,
    (hasGradientAt_expectedRisk hL hgrad hLip hF_int (hg_int v)).gradient,
    ← integral_sub (hg_int u) (hg_int v)]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono ((hg_int u).sub (hg_int v)).norm (integrable_const _) fun ω ↦
      hLip (X ω) u v).trans_eq <| by simp [integral_const, probReal_univ]

/-- Uniform gradient norm bound transfers to `expectedRisk μ F X`. -/
theorem norm_gradient_expectedRisk_le {G : ℝ}
    (hg_int : ∀ u, Integrable (fun ω ↦ gradient (fun v ↦ F v (X ω)) u) μ)
    (hG : ∀ u x, ‖gradient (fun v ↦ F v x) u‖ ≤ G) (u : EuclideanSpace ℝ (Fin p)) :
    ‖gradient (expectedRisk μ F X) u‖ ≤ G := by
  rw [(hasGradientAt_expectedRisk hL hgrad hLip hF_int (hg_int u)).gradient]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono (hg_int u).norm (integrable_const _) fun ω ↦ hG u (X ω)).trans_eq <| by
      simp [integral_const, probReal_univ]

end ExpectedRisk

/-! ### 2. Robbins–Monro SGD Descent Engine and Genuine Stochastic SGD Convergence -/

section SGDDescent

variable {a e g : ℕ → ℝ} {C : ℝ}
  (ha : ProbabilityTheory.IsRobbinsMonroStepSize a) (he : ∀ n, 0 ≤ e n) (hg : ∀ n, 0 ≤ g n)
  (hC : 0 ≤ C) (hdesc : ∀ n, e (n + 1) ≤ e n - a n * g n + C * a n ^ 2)

include ha he hg hC hdesc

/-- Under Robbins–Monro step sizes and the SGD descent recurrence, `∑ a_n g_n < ∞`. -/
theorem summable_mul_of_sgd_descent : Summable (fun n ↦ a n * g n) :=
  summable_of_sum_range_le (c := e 0 + C * ∑' k, a k ^ 2)
    (fun n ↦ mul_nonneg (ha.nonneg n) (hg n)) fun N ↦ by
      have htel : ∑ k ∈ Finset.range N, a k * g k ≤
          e 0 - e N + C * ∑ k ∈ Finset.range N, a k ^ 2 := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [hdesc N]
      have hCmul := mul_le_mul_of_nonneg_left
        (ha.summable_sq.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg (a k)) hC
      linarith [he N]

/-- Under Robbins–Monro step sizes and the SGD descent recurrence, `e n → eInf` for some `eInf ≥ 0`.
-/
theorem exists_tendsto_of_sgd_descent : ∃ eInf ≥ 0, Tendsto e atTop (𝓝 eInf) := by
  let v : ℕ → ℝ := fun n ↦ e n - C * ∑ k ∈ Finset.range n, a k ^ 2
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [v]; rw [Finset.sum_range_succ]; linarith [hdesc n, mul_nonneg (ha.nonneg n) (hg n)]
  have hv_bdd : BddBelow (Set.range v) := ⟨-(C * ∑' k, a k ^ 2), by
    rintro _ ⟨n, rfl⟩
    have := mul_le_mul_of_nonneg_left
      (ha.summable_sq.sum_le_tsum (Finset.range n) fun k _ ↦ sq_nonneg (a k)) hC
    dsimp only [v]; linarith [he n]⟩
  have he_lim : Tendsto e atTop (𝓝 ((⨅ n, v n) + C * ∑' k, a k ^ 2)) :=
    ((tendsto_atTop_ciInf hv_anti hv_bdd).add
      (ha.summable_sq.hasSum.tendsto_sum_nat.const_mul C)).congr fun n ↦ by dsimp only [v]; ring
  exact ⟨_, ge_of_tendsto he_lim (Eventually.of_forall he), he_lim⟩

/-- Along an SGD descent trajectory, `g n` cannot remain eventually bounded below by `ε > 0`. -/
theorem not_eventually_ge_pos_of_sgd_descent {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ᶠ n in atTop, ε ≤ g n := fun hev ↦ by
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  have hsum_shift : Summable (fun n ↦ a (n + N)) := Summable.of_nonneg_of_le
    (fun n ↦ ha.nonneg (n + N)) (fun n ↦ by
      have hmul : ε * a (n + N) ≤ a (n + N) * g (n + N) := by
        rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (hN _ (Nat.le_add_left N n)) (ha.nonneg _)
      have hle := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
      rwa [inv_mul_cancel_left₀ hε.ne'] at hle)
    (((summable_nat_add_iff N).mpr (summable_mul_of_sgd_descent ha he hg hC hdesc)).mul_left ε⁻¹)
  exact ha.not_summable ((summable_nat_add_iff N).mp hsum_shift)

/-- Along an SGD descent trajectory, `g n < ε` holds frequently for every `ε > 0`. -/
theorem frequently_lt_of_sgd_descent {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, g n < ε :=
  (Filter.not_eventually.mp (not_eventually_ge_pos_of_sgd_descent ha he hg hC hdesc hε)).mono
    fun _ hn ↦ lt_of_not_ge hn

/-- If `g n` converges along an SGD descent trajectory, its limit must be `0`. -/
theorem tendsto_grad_sq_zero_of_sgd_descent_of_tendsto {L : ℝ} (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto g atTop (𝓝 0) := by
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L :=
      lt_of_le_of_ne (ge_of_tendsto hlim (Eventually.of_forall hg)) (Ne.symm hne)
    exact not_eventually_ge_pos_of_sgd_descent ha he hg hC hdesc (half_pos hL_pos)
      ((hlim.eventually (lt_mem_nhds (half_lt_self hL_pos))).mono fun _ h ↦ h.le)
  rwa [hL0] at hlim

/-- Robbins–Monro gradient vanishing theorem: if `|g (n + 1) - g n| ≤ K * a n`, then `g n → 0`. -/
theorem tendsto_grad_sq_zero_of_sgd_descent {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ n, |g (n + 1) - g n| ≤ K * a n) : Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  have hfreq_ge : ∃ᶠ n in atTop, ε ≤ g n := Filter.frequently_atTop.mpr fun N ↦ by
    rcases hnot N with ⟨n, hn, hd⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg n)] at hd
    exact ⟨n, hn, hd⟩
  have hsum_ag := summable_mul_of_sgd_descent ha he hg hC hdesc
  rcases eventually_atTop.mp ((tendsto_sum_nat_add (fun n ↦ a n * g n)).eventually
    (gt_mem_nhds (by positivity : 0 < (ε / 2) ^ 2 / (K + 1)))) with ⟨N, hN⟩
  rcases Filter.frequently_atTop.mp hfreq_ge N with ⟨m, hmN, hgm⟩
  have hex_lt : ∃ n, m ≤ n ∧ g n < ε / 2 :=
    Filter.frequently_atTop.mp (frequently_lt_of_sgd_descent ha he hg hC hdesc (half_pos hε)) m
  classical
  let n : ℕ := Nat.find hex_lt
  obtain ⟨hmn, hgn⟩ : m ≤ n ∧ g n < ε / 2 := Nat.find_spec hex_lt
  have hge_mid : ∀ k ∈ Finset.Ico m n, ε / 2 ≤ g k := fun k hk ↦ by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex_lt (Finset.mem_Ico.mp hk).2 ⟨(Finset.mem_Ico.mp hk).1, hlt⟩
  have htel_g : g m - g n = ∑ k ∈ Finset.Ico m n, (g k - g (k + 1)) := by
    have := Finset.sum_Ico_sub (f := g) hmn
    have hneg : ∑ k ∈ Finset.Ico m n, (g k - g (k + 1)) =
        -(∑ k ∈ Finset.Ico m n, (g (k + 1) - g k)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsum_a_gt : ε / 2 < (K + 1) * ∑ k ∈ Finset.Ico m n, a k := by
    have : g m - g n ≤ (K + 1) * ∑ k ∈ Finset.Ico m n, a k := by
      rw [htel_g, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : g k - g (k + 1) ≤ |g (k + 1) - g k| := by
        rw [← abs_neg, neg_sub]; exact le_abs_self _
      nlinarith [hstep k, ha.nonneg k]
    linarith
  have hsum_ag_le : (ε / 2) * ∑ k ∈ Finset.Ico m n, a k ≤ ∑' k, a (k + N) * g (k + N) := calc
    (ε / 2) * ∑ k ∈ Finset.Ico m n, a k = ∑ k ∈ Finset.Ico m n, a k * (ε / 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ k ∈ Finset.Ico m n, a k * g k :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hge_mid k hk) (ha.nonneg k)
    _ ≤ ∑ k ∈ Finset.Ico N n, a k * g k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hmN)
            fun k _ _ ↦ mul_nonneg (ha.nonneg k) (hg k)
    _ = ∑ k ∈ Finset.range (n - N), a (k + N) * g (k + N) := by
          rw [Finset.sum_Ico_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
    _ ≤ ∑' k, a (k + N) * g (k + N) :=
          ((summable_nat_add_iff N).mpr hsum_ag).sum_le_tsum _ fun _ _ ↦
            mul_nonneg (ha.nonneg _) (hg _)
  have hlt := (lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp (hsum_ag_le.trans_lt (hN N le_rfl))
  have hgt := mul_lt_mul_of_pos_left hsum_a_gt (half_pos hε)
  linarith [sq (ε / 2)]

end SGDDescent

/-- Stochastic SGD convergence theorem: for nonnegative uniformly `L`-smooth `F : ℝ^p → ℝ^d → ℝ`
with uniformly bounded continuous gradients `‖∇_β F(β, x)‖ ≤ G`, identically distributed inputs
`X_n`, Robbins–Monro step sizes `a_n`, and SGD iterates `β_{n+1} = β_n - a_n ∇_β F(β_n, X_{n+1})`
with `β_n ⟂ X_{n+1}`, the expected risk `E[F̄(β_n)]` converges and `E[‖∇ F̄(β_n)‖²] → 0`. -/
theorem asymptotic_sgd_expected_loss_and_grad_sq_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hF_nn : ∀ u x, 0 ≤ F u x)
    (hgrad : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradient (fun v ↦ F v x) u) u)
    (hLip : ∀ x u v, ‖gradient (fun w ↦ F w x) u - gradient (fun w ↦ F w x) v‖ ≤ L * ‖u - v‖)
    (hgrad_bdd : ∀ u x, ‖gradient (fun v ↦ F v x) u‖ ≤ G)
    (hgrad_cont : Continuous (Function.uncurry fun u x ↦ gradient (fun v ↦ F v x) u))
    (hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ) (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hrec : ∀ n ω,
      β (n + 1) ω = sgdStep (a n) (β n ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω)))
    (hind : ∀ n, IndepFun (β n) (X (n + 1)) μ)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X n) μ)
    (hRisk_int : ∀ n, Integrable (fun ω ↦ expectedRisk μ F (X 0) (β n ω)) μ)
    (hF_int : ∀ u, Integrable (fun ω ↦ F u (X 0 ω)) μ) :
    (∃ eInf ≥ 0, Tendsto (fun n ↦ ∫ ω, expectedRisk μ F (X 0) (β n ω) ∂μ) atTop (𝓝 eInf)) ∧
      Tendsto (fun n ↦ ∫ ω, ‖gradient (expectedRisk μ F (X 0)) (β n ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let Fbar := expectedRisk μ F (X 0)
  let gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun u x ↦ gradient (fun v ↦ F v x) u
  have hg_int : ∀ u, Integrable (fun ω ↦ gradF u (X 0 ω)) μ := fun u ↦
    Integrable.of_bound ((hgrad_cont.comp (continuous_const.prodMk continuous_id)).measurable
      |>.comp_aemeasurable (hX_aem 0)).aestronglyMeasurable G
      (Eventually.of_forall fun ω ↦ hgrad_bdd u (X 0 ω))
  have hFbar_grad_eq : ∀ u, gradient Fbar u = ∫ ω, gradF u (X 0 ω) ∂μ := fun u ↦
    (hasGradientAt_expectedRisk hL hgrad hLip hF_int (hg_int u)).gradient
  have hFbar_grad : ∀ u, HasGradientAt Fbar (gradient Fbar u) u := fun u ↦ by
    rw [hFbar_grad_eq u]; exact hasGradientAt_expectedRisk hL hgrad hLip hF_int (hg_int u)
  have hFbar_Lip := gradient_expectedRisk_lipschitz hL hgrad hLip hF_int hg_int
  have hFbar_bdd := norm_gradient_expectedRisk_le hL hgrad hLip hF_int hg_int hgrad_bdd
  have hFbar_grad_cont : Continuous (gradient Fbar) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hFbar_Lip u v).continuous
  let e : ℕ → ℝ := fun n ↦ ∫ ω, Fbar (β n ω) ∂μ
  let g : ℕ → ℝ := fun n ↦ ∫ ω, ‖gradient Fbar (β n ω)‖ ^ 2 ∂μ
  let Φ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ⟪gradient Fbar q.1, gradF q.1 q.2⟫
  have hΦ_cont : Continuous Φ := (hFbar_grad_cont.comp continuous_fst).inner hgrad_cont
  have hΦ_bdd : ∀ q, ‖Φ q‖ ≤ G ^ 2 := fun q ↦ by
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (hFbar_bdd q.1) (hgrad_bdd q.1 q.2) (norm_nonneg _) hG).trans_eq (sq G).symm
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦
    integral_nonneg fun ω ↦ integral_nonneg fun ω' ↦ hF_nn (β n ω) (X 0 ω')
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hgnorm_int : ∀ n, Integrable (fun ω ↦ ‖gradient Fbar (β n ω)‖ ^ 2) μ := fun n ↦
    Integrable.of_bound (((hFbar_grad_cont.norm).pow 2).measurable.comp_aemeasurable
      (hβ_aem n)).aestronglyMeasurable (G ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFbar_bdd (β n ω)) 2)
  have hcross_eq : ∀ n,
      (∫ ω, ⟪gradient Fbar (β n ω), gradF (β n ω) (X (n + 1) ω)⟫ ∂μ) = g n := fun n ↦ by
    have hmap_prod :
        μ.map (fun ω ↦ (β n ω, X (n + 1) ω)) = (μ.map (β n)).prod (μ.map (X 0)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hβ_aem n) (hX_aem (n + 1))).mp (hind n),
        (hIdent (n + 1)).map_eq]
    have : IsProbabilityMeasure (μ.map (β n)) :=
      (Measure.isProbabilityMeasure_map_iff (hβ_aem n)).mpr inferInstance
    have : IsProbabilityMeasure (μ.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hX_aem 0)).mpr inferInstance
    have hinner_eval : ∀ u, (∫ x, ⟪gradient Fbar u, gradF u x⟫ ∂(μ.map (X 0))) =
        ‖gradient Fbar u‖ ^ 2 := fun u ↦ by
      rw [integral_map (hX_aem 0) (continuous_const.inner
        (hgrad_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable]
      let T : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ (gradient Fbar u)
      simpa only [T, InnerProductSpace.toDual_apply_apply, ← hFbar_grad_eq u,
        real_inner_self_eq_norm_sq] using T.integral_comp_comm (hg_int u)
    calc
      (∫ ω, ⟪gradient Fbar (β n ω), gradF (β n ω) (X (n + 1) ω)⟫ ∂μ)
          = ∫ q, Φ q ∂(μ.map (fun ω ↦ (β n ω, X (n + 1) ω))) :=
            (integral_map ((hβ_aem n).prodMk (hX_aem (n + 1))) hΦ_cont.aestronglyMeasurable).symm
      _ = ∫ u, (∫ x, ⟪gradient Fbar u, gradF u x⟫ ∂(μ.map (X 0))) ∂(μ.map (β n)) := by
            rw [hmap_prod, integral_prod Φ (Integrable.of_bound hΦ_cont.aestronglyMeasurable
              (G ^ 2) (Eventually.of_forall hΦ_bdd))]
      _ = g n := by
            simp_rw [hinner_eval]
            exact integral_map (hβ_aem n) ((hFbar_grad_cont.norm).pow 2).aestronglyMeasurable
  have hdesc : ∀ n, e (n + 1) ≤ e n - a n * g n + (L / 2 * G ^ 2) * a n ^ 2 := fun n ↦ by
    have hcross_int : Integrable (fun ω ↦ ⟪gradient Fbar (β n ω),
        gradF (β n ω) (X (n + 1) ω)⟫) μ :=
      Integrable.of_bound (hΦ_cont.measurable.comp_aemeasurable
        ((hβ_aem n).prodMk (hX_aem (n + 1)))).aestronglyMeasurable
        (G ^ 2) (Eventually.of_forall fun ω ↦ hΦ_bdd (β n ω, X (n + 1) ω))
    have hsub_int : Integrable (fun ω ↦
        Fbar (β n ω) - a n * ⟪gradient Fbar (β n ω), gradF (β n ω) (X (n + 1) ω)⟫) μ :=
      (hRisk_int n).sub (hcross_int.const_mul (a n))
    have hadd_int : Integrable (fun ω ↦
        Fbar (β n ω) - a n * ⟪gradient Fbar (β n ω), gradF (β n ω) (X (n + 1) ω)⟫ +
          (L / 2 * G ^ 2) * a n ^ 2) μ := hsub_int.add (integrable_const _)
    refine (integral_mono (hRisk_int (n + 1)) hadd_int fun ω ↦ by
      rw [hrec n ω]
      have h1 := descent_lemma_sgdStep hFbar_grad hFbar_Lip (a n) (β n ω)
        (gradF (β n ω) (X (n + 1) ω))
      have h2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd (β n ω) (X (n + 1) ω)) 2)
        (by positivity : 0 ≤ (L / 2) * a n ^ 2)
      dsimp only [gradF] at h1 h2 ⊢; linarith).trans_eq ?_
    rw [integral_add hsub_int (integrable_const _),
      integral_sub (hRisk_int n) (hcross_int.const_mul (a n)), integral_const_mul, hcross_eq n,
      integral_const, probReal_univ, one_smul]
  have hstep_g : ∀ n, |g (n + 1) - g n| ≤ (2 * L * G ^ 2) * a n := fun n ↦ by
    have hdiff_int : Integrable
        (fun ω ↦ ‖gradient Fbar (β (n + 1) ω)‖ ^ 2 - ‖gradient Fbar (β n ω)‖ ^ 2) μ :=
      (hgnorm_int (n + 1)).sub (hgnorm_int n)
    rw [(integral_sub (hgnorm_int (n + 1)) (hgnorm_int n)).symm, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono hdiff_int.norm (integrable_const ((2 * L * G ^ 2) * a n)) fun ω ↦ by
        rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
        have hsum : |‖gradient Fbar (β (n + 1) ω)‖ + ‖gradient Fbar (β n ω)‖| ≤ 2 * G := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          linarith [hFbar_bdd (β (n + 1) ω), hFbar_bdd (β n ω)]
        have hsub : |‖gradient Fbar (β (n + 1) ω)‖ - ‖gradient Fbar (β n ω)‖| ≤ L * (a n * G) :=
          (abs_norm_sub_norm_le _ _).trans <| (hFbar_Lip _ _).trans <| by
            rw [hrec n ω, norm_sgdStep_sub_self, abs_of_nonneg (ha.nonneg n)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hgrad_bdd _ _) (ha.nonneg n)) hL
        exact (mul_le_mul hsum hsub (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans_eq
        (by simp [integral_const, probReal_univ])
  exact ⟨exists_tendsto_of_sgd_descent ha he_nn hg_nn (by positivity) hdesc,
    tendsto_grad_sq_zero_of_sgd_descent ha he_nn hg_nn (by positivity) hdesc (by positivity)
      hstep_g⟩

end Papers.arxiv_2507_01044
