module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Non-Expansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806v4,
   https://arxiv.org/abs/2501.10806v4, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2501_10806.CoreLyapunov

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Almost-Sure Convergence for Unified Two-Time-Scale Stochastic Approximation

This module proves almost-sure convergence of the coupled two-time-scale iteration (covering both
the unprojected iteration `P_X = id, X = Set.univ` and the projected variant onto a nonempty
closed convex set `X`) using the Robbins–Siegmund almost-supermartingale convergence theorem
(`MeasureTheory.IsAlmostSupermartingale`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Fast tracking convergence**: `‖x k ω - xHat (y k ω)‖ → 0` almost surely, deduced by applying
   `IsAlmostSupermartingale.ae_summable_and_exists_tendsto_of_summable_integral` to
   `V k ω = ‖x k ω - xHat (y k ω)‖ ^ 2` with integrable uniform Lyapunov bound from
   `integral_twoTimeScale_lyapunov_le`.
2. **Slow iterate convergence to the fixed-point set**: under `[ProperSpace E₂]`, extracting a
   countable dense subset of `{y | g (xHat y) y = y}`, applying
   `IsAlmostSupermartingale.ae_summable_and_exists_tendsto` simultaneously to
   `‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - q‖ ^ 2` across all countable dense centers `q`, and
   combining weighted residual summability with compactness of closed balls yields almost surely
   `∃ yStar, g (xHat yStar) yStar = yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)`, and
   consequently `Tendsto (fun k ↦ Metric.infDist (y k ω) {y | g (xHat y) y = y}) atTop (𝓝 0)`.
3. **Arbitrary initialization**: shifting the iteration by one step via `isMainStepSize_add_one`
   and `isMartingaleDifference_shift_one` removes the `x 0 ∈ X` requirement.

## Main declarations

* `Papers.arxiv_2501_10806.twoTimeScale_ae_tendsto_fast`
* `Papers.arxiv_2501_10806.twoTimeScale_ae_tendsto`
* `Papers.arxiv_2501_10806.twoTimeScale_ae_tendsto_infDist`
* `Papers.arxiv_2501_10806.twoTimeScale_ae_tendsto_arbitrary_init`

## Source correspondence

* Theorem 2.1 (second bullet), Theorem 2.2 (second bullet), and Lemma 3.4(a) in
  `article_arXiv.tex`.

## Formalization notes

The almost-sure convergence proof is mechanized directly via Robbins–Siegmund without
invoking ODE-limit theorems.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2501_10806

/-! ### 1. Deterministic Sequence Convergence Helpers -/

section DetHelpers

private lemma tendsto_zero_of_tendsto_of_summable_nonneg_mul
    {w u : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_ns : ¬ Summable w)
    {v : ℝ} (hv_nn : 0 ≤ v)
    (hu_lim : Tendsto u atTop (𝓝 v))
    (hsum : Summable (fun k ↦ w k * u k)) :
    v = 0 := by
  by_contra hv_ne
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hu_lim.eventually (Metric.ball_mem_nhds v (by positivity : 0 < v / 2)))
  have hle : ∀ k ≥ N, (v / 2) * w k ≤ w k * u k := fun k hk ↦ by
    have hk_ball := hN k hk
    rw [Real.dist_eq, abs_lt] at hk_ball
    have hu_ge : v / 2 ≤ u k := by linarith
    nlinarith [hw_nn k]
  have hsum_tail : Summable (fun k ↦ w (k + N)) := by
    have hsum_wu_tail : Summable (fun k ↦ w (k + N) * u (k + N)) :=
      (summable_nat_add_iff N).mpr hsum
    have hsum_scaled : Summable (fun k ↦ (v / 2) * w (k + N)) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (by positivity) (hw_nn (k + N)))
        (fun k ↦ hle (k + N) (Nat.le_add_left N k))
        hsum_wu_tail
    have hscaled := hsum_scaled.mul_left (v / 2)⁻¹
    convert hscaled using 1
    ext k
    field_simp [(by positivity : v / 2 ≠ 0)]
  exact hw_ns ((summable_nat_add_iff N).mp hsum_tail)

private lemma exists_subseq_tendsto_zero_of_summable_weighted_sq
    {w u : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_ns : ¬ Summable w)
    (hu_nn : ∀ k, 0 ≤ u k) (hsum : Summable (fun k ↦ w k * u k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ u (φ n)) atTop (𝓝 0) := by
  have hinf : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k ≥ N, u k < ε := by
    intro N ε hε
    by_contra hnone
    push Not at hnone
    have hsum_tail : Summable (fun k ↦ ε * w (k + N)) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg hε.le (hw_nn (k + N)))
        (fun k ↦ by
          have hk := hnone (k + N) (Nat.le_add_left N k)
          have h1 := mul_le_mul_of_nonneg_left hk (hw_nn (k + N))
          linarith)
        ((summable_nat_add_iff N).mpr hsum)
    have hw_tail : Summable (fun k ↦ w (k + N)) := by
      have hscaled := hsum_tail.mul_left ε⁻¹
      convert hscaled using 1
      ext k
      field_simp [hε.ne']
    exact hw_ns ((summable_nat_add_iff N).mp hw_tail)
  classical
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hinf 0 1 one_pos))
    (fun n prev ↦ Classical.choose (hinf (prev + 1) (1 / ((n : ℝ) + 2)) (by positivity)))
  have hstep_strict : StrictMono step := strictMono_nat_of_lt_succ fun n ↦ by
    have hge : step n + 1 ≤
        Classical.choose (hinf (step n + 1) (1 / ((n : ℝ) + 2)) (by positivity)) :=
      (Classical.choose_spec (hinf (step n + 1) (1 / ((n : ℝ) + 2)) (by positivity))).1
    exact Nat.lt_of_succ_le hge
  refine ⟨step, hstep_strict, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    have hlt : u (step (m + 1)) < 1 / ((m : ℝ) + 2) :=
      (Classical.choose_spec (hinf (step m + 1) (1 / ((m : ℝ) + 2)) (by positivity))).2
    have hdiv_le : 1 / ((m : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_succ_le_succ hn
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn _)]
    exact hlt.trans (hdiv_le.trans_lt hN)

end DetHelpers

/-! ### 2. Almost-Sure Convergence via Robbins–Siegmund -/

section AlmostSureCore

variable {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
  {P_X : E₁ → E₁} {X : Set E₁}
  (hP_mem : ∀ z, P_X z ∈ X) (hP_idem : ∀ z ∈ X, P_X z = z)
  (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0)
  {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
  (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
  (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
    L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
  (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
  {xHat : E₂ → E₁} (hxHat : ∀ y, P_X (f (xHat y) y) = xHat y)
  (hh : ∀ y₁ y₂, ‖g (xHat y₁) y₁ - g (xHat y₂) y₂‖ ≤ ‖y₁ - y₂‖)
  {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
  {α β a b K₁ : ℝ} (hstep : IsMainStepSize α β a b K₁)
  (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
  (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
  (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
  (hx_rec : ∀ k ω, x (k + 1) ω = P_X (x k ω +
    polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω)))
  (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
    polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
  (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
  (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
  (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
    fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))

include hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα
  hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar

/-- Almost-sure convergence of the fast-time-scale tracking error `‖x_k - xHat(y_k)‖ → 0`
together with almost-sure summability of `α_k * ‖x_k - xHat(y_k)‖ ^ 2` along the unified
two-time-scale iteration. -/
theorem twoTimeScale_ae_tendsto_fast {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ polyStepSize α K₁ a k * ‖x k ω - xHat (y k ω)‖ ^ 2)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0) := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨Γ₁, _, hΓ₁, _, hcond⟩ := condExp_twoTimeScale_inter_bounds hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  obtain ⟨κ₁, hκ₁, hlyap⟩ := integral_twoTimeScale_lyapunov_le hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  have hxHat_adp : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ xHat (y k ω)) := fun k ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k).1
  have hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat (y k ω)) 2 P := fun k ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k).2
  set μ' : ℝ := 1 - μ
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ1
  let V : ℕ → Ω → ℝ := fun k ω ↦ ‖x k ω - xHat (y k ω)‖ ^ 2
  let β_rs : ℕ → Ω → ℝ := fun k _ ↦ Γ₁ * polyStepSize α K₁ a k ^ 2
  let D : ℕ → Ω → ℝ := fun k ω ↦ μ' * polyStepSize α K₁ a k * ‖x k ω - xHat (y k ω)‖ ^ 2
  let ξ : ℕ → Ω → ℝ := fun k ω ↦
    Γ₁ * polyStepSize α K₁ a k ^ 2 * (1 + ‖y k ω - yStar‖ ^ 2)
  have hV_adp : StronglyAdapted ℱ V := fun k ↦ ((hx_adp k).sub (hxHat_adp k)).norm.pow 2
  have hV_int : ∀ k, Integrable (V k) P := fun k ↦
    ((hx_L2 k).sub (hxHat_L2 k)).integrable_norm_pow (by norm_num)
  have hyStar_sq_int : ∀ k, Integrable (fun ω ↦ ‖y k ω - yStar‖ ^ 2) P := fun k ↦
    ((hy_L2 k).sub (memLp_const yStar)).integrable_norm_pow (by norm_num)
  have hξ_int : ∀ k, Integrable (ξ k) P := fun k ↦
    ((integrable_const (1 : ℝ)).add (hyStar_sq_int k)).const_mul _
  have hsm : IsAlmostSupermartingale V β_rs D ξ ℱ P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_adp, fun _ ↦ stronglyMeasurable_const,
      fun k ↦ (hV_adp k).const_mul (μ' * polyStepSize α K₁ a k),
      fun k ↦ (stronglyMeasurable_const.add
        (((hy_adp k).sub stronglyMeasurable_const).norm.pow 2)).const_mul _,
      hV_int, fun _ ↦ ae_of_all P fun _ ↦ sq_nonneg _,
      fun k ↦ ae_of_all P fun _ ↦ mul_nonneg hΓ₁.le (sq_nonneg _),
      fun k ↦ ae_of_all P fun _ ↦ mul_nonneg (mul_nonneg hμ'_pos.le (hstep.alpha_seq_pos k).le)
        (sq_nonneg _),
      fun k ↦ ae_of_all P fun _ ↦ mul_nonneg (mul_nonneg hΓ₁.le (sq_nonneg _)) (by positivity),
      fun k ↦ ?_⟩
    filter_upwards [(hcond k).1] with ω hω
    dsimp only [V, β_rs, D, ξ, μ'] at hω ⊢
    linarith only [hω]
  set Γ₃ : ℝ := κ₁ * (κ₁ + ∫ ω, (‖x 0 ω - xHat (y 0 ω)‖ ^ 2 + ‖y 0 ω - yStar‖ ^ 2) ∂P)
  have hΓ₃_nn : 0 ≤ Γ₃ :=
    mul_nonneg hκ₁.le (add_nonneg hκ₁.le (integral_nonneg fun _ ↦ by positivity))
  have hβ_sum : Summable (fun k ↦ ∫ ω, β_rs k ω ∂P) := by
    simp only [β_rs, integral_const, probReal_univ, one_smul]
    exact hstep.summable_alpha_sq.mul_left Γ₁
  have hξ_sum : Summable (fun k ↦ ∫ ω, ξ k ω ∂P) := by
    have hbd : ∀ k, ∫ ω, ξ k ω ∂P ≤ Γ₁ * (1 + Γ₃) * polyStepSize α K₁ a k ^ 2 := fun k ↦ by
      have hy_int_le : ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P ≤ Γ₃ := by
        have hadd :=
          integral_add (f := fun ω ↦ ‖x k ω - xHat (y k ω)‖ ^ 2) (hV_int k) (hyStar_sq_int k)
        have hx_nn : 0 ≤ ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith only [hadd, hlyap k, hx_nn]
      have hξ_eq : ∫ ω, ξ k ω ∂P =
          Γ₁ * polyStepSize α K₁ a k ^ 2 * (1 + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P) := by
        dsimp only [ξ]
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hyStar_sq_int k),
          integral_const, probReal_univ, one_smul]
      rw [hξ_eq]
      have h1 : 1 + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P ≤ 1 + Γ₃ := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hΓ₁.le (sq_nonneg (polyStepSize α K₁ a k)))
      linarith
    exact Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg hΓ₁.le (sq_nonneg _)) (by positivity))
      hbd (hstep.summable_alpha_sq.mul_left (Γ₁ * (1 + Γ₃)))
  obtain ⟨_, _, hD_sum, hV_lim⟩ :=
    hsm.ae_summable_and_exists_tendsto_of_summable_integral
      (fun _ ↦ integrable_const _) hξ_int hβ_sum hξ_sum
  have hα_sum_ae : ∀ᵐ ω ∂P, Summable (fun k ↦ polyStepSize α K₁ a k * V k ω) := by
    filter_upwards [hD_sum] with ω hω
    have hscaled := hω.mul_left μ'⁻¹
    convert hscaled using 1
    ext k
    simp only [V, D]
    field_simp [hμ'_pos.ne']
  refine ⟨hα_sum_ae, ?_⟩
  filter_upwards [hα_sum_ae, hV_lim] with ω hω_sum ⟨v, hv_nn, hv_lim⟩
  have hv_zero : v = 0 := tendsto_zero_of_tendsto_of_summable_nonneg_mul
    (fun k ↦ (hstep.alpha_seq_pos k).le) hstep.isRobbinsMonro_alpha_seq.not_summable
    hv_nn hv_lim hω_sum
  have hsq_zero : Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖ ^ 2) atTop (𝓝 0) :=
    hv_zero ▸ hv_lim
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq_zero.sqrt

private lemma ae_summable_and_exists_tendsto_lyapunov_at
    (yStar : E₂) (hyStar : g (xHat yStar) yStar = yStar) (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ polyStepSize β K₁ b k * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2)) ∧
      ∀ᵐ ω ∂P, ∃ v ≥ 0,
        Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) atTop (𝓝 v) := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, hcond⟩ := condExp_twoTimeScale_inter_bounds hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  have hxHat_adp : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ xHat (y k ω)) := fun k ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k).1
  have hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat (y k ω)) 2 P := fun k ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k).2
  let V : ℕ → Ω → ℝ := fun k ω ↦ ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2
  let β_rs : ℕ → Ω → ℝ := fun k _ ↦ (Γ₁ + Γ₂) * polyStepSize α K₁ a k ^ 2
  let D : ℕ → Ω → ℝ := fun k ω ↦
    polyStepSize β K₁ b k * (1 - polyStepSize β K₁ b k) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2
  let ξ : ℕ → Ω → ℝ := fun k _ ↦ (Γ₁ + Γ₂) * polyStepSize α K₁ a k ^ 2
  have hV_adp : StronglyAdapted ℱ V := fun k ↦
    (((hx_adp k).sub (hxHat_adp k)).norm.pow 2).add
      (((hy_adp k).sub stronglyMeasurable_const).norm.pow 2)
  have hV_int : ∀ k, Integrable (V k) P := fun k ↦
    (((hx_L2 k).sub (hxHat_L2 k)).integrable_norm_pow (by norm_num)).add
      (((hy_L2 k).sub (memLp_const yStar)).integrable_norm_pow (by norm_num))
  have hD_adp : StronglyAdapted ℱ D := fun k ↦ by
    obtain ⟨_, hg_meas, _, _⟩ := fg_mem_adapted_memLp hL hc₁ hx_adp hy_adp hx_L2 hy_L2 k
    exact (((hy_adp k).sub hg_meas).norm.pow 2).const_mul _
  have hsm : IsAlmostSupermartingale V β_rs D ξ ℱ P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨hV_adp, fun _ ↦ stronglyMeasurable_const, hD_adp, fun _ ↦ stronglyMeasurable_const,
      hV_int, fun _ ↦ ae_of_all P fun _ ↦ by positivity,
      fun k ↦ ae_of_all P fun _ ↦ mul_nonneg (by linarith) (sq_nonneg _),
      fun k ↦ ae_of_all P fun _ ↦
        mul_nonneg (mul_nonneg (hstep.beta_seq_pos k).le (by linarith [hstep.beta_seq_le_half k]))
          (sq_nonneg _),
      fun k ↦ ae_of_all P fun _ ↦ mul_nonneg (by linarith) (sq_nonneg _),
      fun k ↦ ?_⟩
    have h1_int : Integrable (fun ω ↦ ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2) P :=
      ((hx_L2 (k + 1)).sub (hxHat_L2 (k + 1))).integrable_norm_pow (by norm_num)
    have h2_int : Integrable (fun ω ↦ ‖y (k + 1) ω - yStar‖ ^ 2) P :=
      ((hy_L2 (k + 1)).sub (memLp_const yStar)).integrable_norm_pow (by norm_num)
    filter_upwards [condExp_add h1_int h2_int (ℱ k), (hcond k).1, (hcond k).2] with ω hadd h1 h2
    change P[fun ω' ↦ ‖x (k + 1) ω' - xHat (y (k + 1) ω')‖ ^ 2 +
          ‖y (k + 1) ω' - yStar‖ ^ 2 | ℱ k] ω =
        P[fun ω' ↦ ‖x (k + 1) ω' - xHat (y (k + 1) ω')‖ ^ 2 | ℱ k] ω +
        P[fun ω' ↦ ‖y (k + 1) ω' - yStar‖ ^ 2 | ℱ k] ω at hadd
    dsimp only [V, β_rs, D, ξ]
    linarith only [hadd, h1, h2]
  have hβ_sum_ae : ∀ᵐ ω ∂P, Summable (fun k ↦ β_rs k ω) :=
    ae_of_all P fun _ ↦ hstep.summable_alpha_sq.mul_left (Γ₁ + Γ₂)
  obtain ⟨hD_sum, hV_lim⟩ := hsm.ae_summable_and_exists_tendsto hβ_sum_ae hβ_sum_ae
  refine ⟨?_, hV_lim⟩
  filter_upwards [hD_sum] with ω hω
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (hstep.beta_seq_pos k).le (sq_nonneg _))
    (fun k ↦ ?_) (hω.mul_left 2)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - polyStepSize β K₁ b k := by linarith [hstep.beta_seq_le_half k]
  have h1 : (1 / 2 : ℝ) * (polyStepSize β K₁ b k * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) ≤
      D k ω := by
    have hm := mul_le_mul_of_nonneg_left hhalf (hstep.beta_seq_pos k).le
    have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖y k ω - g (x k ω) (y k ω)‖)
    dsimp only [D]
    linarith
  linarith

/-- **Full almost-sure convergence theorem** (Theorem 2.1 and Theorem 2.2,
second bullets) under `[ProperSpace E₂]`: `‖x k ω - xHat (y k ω)‖ → 0` and `y k ω` converges
almost surely to a fixed point `yStar ∈ {y | g (xHat y) y = y}`. -/
theorem twoTimeScale_ae_tendsto [ProperSpace E₂]
    (hY_ne : ∃ yStar : E₂, g (xHat yStar) yStar = yStar)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∃ yStar : E₂,
        g (xHat yStar) yStar = yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar) := by
  obtain ⟨y₀, hy₀⟩ := hY_ne
  obtain ⟨hα_sum_ae, hfast_ae⟩ := twoTimeScale_ae_tendsto_fast hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hy₀ hx0_mem
  obtain ⟨hβ_gy_sum_ae, _⟩ := ae_summable_and_exists_tendsto_lyapunov_at hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar y₀ hy₀ hx0_mem
  let Y_set : Set E₂ := {y : E₂ | g (xHat y) y = y}
  obtain ⟨Ssub, hSsub_count, hSsub_dense⟩ := TopologicalSpace.exists_countable_dense (↥Y_set)
  let S : Set E₂ := Subtype.val '' Ssub
  have hS_sub : S ⊆ Y_set := fun y ⟨q, _, hq⟩ ↦ hq ▸ q.2
  have hS_ne : S.Nonempty := by
    have : Nonempty (↥Y_set) := ⟨⟨y₀, hy₀⟩⟩
    obtain ⟨q, hq⟩ := hSsub_dense.nonempty
    exact ⟨q.1, q, hq, rfl⟩
  have hS_closure : Y_set ⊆ closure S := fun y hy ↦ by
    have hmem : (⟨y, hy⟩ : ↥Y_set) ∈ closure Ssub := hSsub_dense.closure_eq ▸ Set.mem_univ _
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hqS, hqd⟩ := Metric.mem_closure_iff.mp hmem ε hε
    exact ⟨q.1, ⟨q, hqS, rfl⟩, hqd⟩
  have : Countable S := (hSsub_count.image Subtype.val).to_subtype
  have hlyap_all : ∀ᵐ ω ∂P, ∀ q : S, ∃ v ≥ 0,
      Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - q.1‖ ^ 2) atTop (𝓝 v) :=
    ae_all_iff.mpr fun q ↦
      (ae_summable_and_exists_tendsto_lyapunov_at hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL hc₁
        hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
        hM_md hM'_md hM_L2 hM'_L2 hvar q.1 (hS_sub q.2) hx0_mem).2
  refine ⟨hfast_ae, ?_⟩
  obtain ⟨_, _, hL'⟩ := joint_lipschitz_nonneg hL
  set L' : ℝ := max L 0
  have hh_cont : Continuous (fun y ↦ g (xHat y) y) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hh y₁ y₂).continuous
  filter_upwards [hfast_ae, hα_sum_ae, hβ_gy_sum_ae, hlyap_all] with
    ω hfast hα_sum hβ_gy_sum hlyap
  have hβ_hy_sum :
      Summable (fun k ↦ polyStepSize β K₁ b k * ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2) := by
    have hpt : ∀ k, polyStepSize β K₁ b k * ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ≤
        2 * L' ^ 2 * (polyStepSize α K₁ a k * ‖x k ω - xHat (y k ω)‖ ^ 2) +
          2 * (polyStepSize β K₁ b k * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) := fun k ↦ by
      have hgl : ‖g (xHat (y k ω)) (y k ω) - g (x k ω) (y k ω)‖ ≤
          L' * ‖x k ω - xHat (y k ω)‖ := by
        have h1 := hL' (xHat (y k ω)) (x k ω) (y k ω) (y k ω)
        rw [sub_self, norm_zero, add_zero, norm_sub_rev (xHat (y k ω))] at h1
        linarith [norm_nonneg (f (xHat (y k ω)) (y k ω) - f (x k ω) (y k ω))]
      have hsub_sq : ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ≤
          2 * L' ^ 2 * ‖x k ω - xHat (y k ω)‖ ^ 2 + 2 * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 := by
        have htri : ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ≤
            ‖g (xHat (y k ω)) (y k ω) - g (x k ω) (y k ω)‖ + ‖y k ω - g (x k ω) (y k ω)‖ := by
          rw [show g (xHat (y k ω)) (y k ω) - y k ω =
            (g (xHat (y k ω)) (y k ω) - g (x k ω) (y k ω)) - (y k ω - g (x k ω) (y k ω)) by abel]
          exact norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hb := (pow_le_pow_left₀ (norm_nonneg _) hgl 2).trans_eq (mul_pow _ _ 2)
        nlinarith [sq_nonneg (‖g (xHat (y k ω)) (y k ω) - g (x k ω) (y k ω)‖ -
          ‖y k ω - g (x k ω) (y k ω)‖)]
      have hβ_le_α := mul_le_mul_of_nonneg_right (hstep.beta_le_alpha k)
        (mul_nonneg (sq_nonneg L') (sq_nonneg ‖x k ω - xHat (y k ω)‖))
      have hm := mul_le_mul_of_nonneg_left hsub_sq (hstep.beta_seq_pos k).le
      nlinarith [hβ_le_α]
    exact Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hstep.beta_seq_pos k).le (sq_nonneg _))
      hpt ((hα_sum.mul_left (2 * L' ^ 2)).add (hβ_gy_sum.mul_left 2))
  obtain ⟨φ, hφ_mono, hφ_zero⟩ := exists_subseq_tendsto_zero_of_summable_weighted_sq
    (fun k ↦ (hstep.beta_seq_pos k).le) hstep.isRobbinsMonro_beta_seq.not_summable
    (fun _ ↦ sq_nonneg _) hβ_hy_sum
  have hnorm_lim : ∀ q : S, ∃ r ≥ 0, Tendsto (fun k ↦ ‖y k ω - q.1‖) atTop (𝓝 r) := fun q ↦ by
    obtain ⟨v, hv_nn, hv_lim⟩ := hlyap q
    have hfast_sq : Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hfast.pow 2
    have hsub : Tendsto (fun k ↦ ‖y k ω - q.1‖ ^ 2) atTop (𝓝 (v - 0)) := by
      simpa only [add_sub_cancel_left] using hv_lim.sub hfast_sq
    rw [sub_zero] at hsub
    exact ⟨Real.sqrt v, Real.sqrt_nonneg _, by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hsub.sqrt⟩
  obtain ⟨q₀, hq₀S⟩ := hS_ne
  obtain ⟨r₀, _, hr₀_lim⟩ := hnorm_lim ⟨q₀, hq₀S⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hr₀_lim.eventually (Metric.ball_mem_nhds r₀ zero_lt_one))
  let R : ℝ := max (r₀ + 1)
    ((Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ‖y k ω - q₀‖)
  have hy_bdd : ∀ k : ℕ, y k ω ∈ Metric.closedBall q₀ R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hk : N₀ ≤ k
    · have hk_ball := hN₀ k hk
      rw [Real.dist_eq, abs_lt] at hk_ball
      exact (by linarith : ‖y k ω - q₀‖ ≤ r₀ + 1).trans (le_max_left _ _)
    · have hk_lt : k ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun k ↦ ‖y k ω - q₀‖) hk_lt).trans (le_max_right _ _)
  have hcomp : IsCompact (Metric.closedBall q₀ R) := isCompact_closedBall q₀ R
  obtain ⟨yStar, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.tendsto_subseq (fun n ↦ hy_bdd (φ n))
  have hyStar_mem : yStar ∈ Y_set := by
    have hdiff_lim : Tendsto (fun n ↦ g (xHat (y (φ (ψ n)) ω)) (y (φ (ψ n)) ω) -
        y (φ (ψ n)) ω) atTop (𝓝 (g (xHat yStar) yStar - yStar)) :=
      (hh_cont.sub continuous_id).continuousAt.tendsto.comp hψ_lim
    have hnorm_sub : Tendsto (fun n ↦ ‖g (xHat (y (φ (ψ n)) ω)) (y (φ (ψ n)) ω) -
        y (φ (ψ n)) ω‖) atTop (𝓝 0) := by
      have hsq_sub : Tendsto (fun n ↦ ‖g (xHat (y (φ (ψ n)) ω)) (y (φ (ψ n)) ω) -
          y (φ (ψ n)) ω‖ ^ 2) atTop (𝓝 0) := hφ_zero.comp hψ_mono.tendsto_atTop
      simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq_sub.sqrt
    have hnorm_lim2 : Tendsto (fun n ↦ ‖g (xHat (y (φ (ψ n)) ω)) (y (φ (ψ n)) ω) -
        y (φ (ψ n)) ω‖) atTop (𝓝 ‖g (xHat yStar) yStar - yStar‖) := hdiff_lim.norm
    have hzero : ‖g (xHat yStar) yStar - yStar‖ = 0 := tendsto_nhds_unique hnorm_lim2 hnorm_sub
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨yStar, hyStar_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨q, hqS, hq_dist⟩ :=
    Metric.mem_closure_iff.mp (hS_closure hyStar_mem) (ε / 4) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hq_dist
  obtain ⟨r_q, _, hr_q_lim⟩ := hnorm_lim ⟨q, hqS⟩
  have hsub_dist : Tendsto (fun n ↦ ‖y (φ (ψ n)) ω - q‖) atTop (𝓝 ‖yStar - q‖) :=
    (hψ_lim.sub tendsto_const_nhds).norm
  have hr_q_eq : r_q = ‖yStar - q‖ :=
    tendsto_nhds_unique (hr_q_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hsub_dist
  have hr_q_lt : r_q < ε / 4 := by
    rw [hr_q_eq, norm_sub_rev]
    exact hq_dist
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hr_q_lim.eventually (Metric.ball_mem_nhds r_q (by positivity : 0 < ε / 4)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_ball := hN k hk
  rw [Real.dist_eq, abs_lt] at hk_ball
  have hk_lt : ‖y k ω - q‖ < r_q + ε / 4 := by
    change -(ε / 4) < ‖y k ω - q‖ - r_q ∧ ‖y k ω - q‖ - r_q < ε / 4 at hk_ball
    linarith
  rw [dist_eq_norm]
  calc ‖y k ω - yStar‖ = ‖(y k ω - q) + (q - yStar)‖ := by abel_nf
    _ ≤ ‖y k ω - q‖ + ‖q - yStar‖ := norm_add_le _ _
    _ < (r_q + ε / 4) + ε / 4 := add_lt_add hk_lt hq_dist
    _ < ε := by linarith

/-- Almost-sure distance convergence `Metric.infDist (y k ω) {y | g (xHat y) y = y} → 0`
deduced directly from `twoTimeScale_ae_tendsto`. -/
theorem twoTimeScale_ae_tendsto_infDist [ProperSpace E₂]
    (hY_ne : ∃ yStar : E₂, g (xHat yStar) yStar = yStar)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xHat y) y = y}) atTop (𝓝 0) := by
  filter_upwards [(twoTimeScale_ae_tendsto hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL hc₁
    hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
    hM_md hM'_md hM_L2 hM'_L2 hvar hY_ne hx0_mem).2] with ω ⟨yStar, hyStar, hlim⟩
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hyStar).trans_lt (hN k hk)

/-- Almost-sure convergence without requiring `x 0 ∈ X`: applying `twoTimeScale_ae_tendsto` to
the one-step shifted iterates `(x (· + 1), y (· + 1))` guarantees `x_1 ∈ X` everywhere and
transfers convergence back to `(x, y)`. -/
theorem twoTimeScale_ae_tendsto_arbitrary_init [ProperSpace E₂]
    (hY_ne : ∃ yStar : E₂, g (xHat yStar) yStar = yStar) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∃ yStar : E₂,
        g (xHat yStar) yStar = yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xHat y) y = y})
        atTop (𝓝 0) := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  let ℱ' : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (k + 1), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h 1), fun k ↦ ℱ.le (k + 1)⟩
  have hx_rec' : ∀ k ω, x (k + 1 + 1) ω = P_X (x (k + 1) ω +
      polyStepSize α (K₁ + 1) a k • (f (x (k + 1) ω) (y (k + 1) ω) - x (k + 1) ω + M (k + 1) ω)) :=
    fun k ω ↦ by
      have hs : polyStepSize α (K₁ + 1) a k = polyStepSize α K₁ a (k + 1) := by
        rw [polyStepSize_apply, polyStepSize_apply]; push_cast; ring_nf
      rw [hs]; exact hx_rec (k + 1) ω
  have hy_rec' : ∀ k ω, y (k + 1 + 1) ω = y (k + 1) ω +
      polyStepSize β (K₁ + 1) b k • (g (x (k + 1) ω) (y (k + 1) ω) - y (k + 1) ω + M' (k + 1) ω) :=
    fun k ω ↦ by
      have hs : polyStepSize β (K₁ + 1) b k = polyStepSize β K₁ b (k + 1) := by
        rw [polyStepSize_apply, polyStepSize_apply]; push_cast; ring_nf
      rw [hs]; exact hy_rec (k + 1) ω
  have hx1_mem : ∀ᵐ ω ∂P, x 1 ω ∈ X := ae_of_all P fun ω ↦ by rw [hx_rec 0 ω]; exact hP_mem _
  have hsh := twoTimeScale_ae_tendsto (ℱ := ℱ') (P := P) hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL
    hc₁ hxHat hh (isMainStepSize_add_one hstep) hβα (hx_adp 1) (hx_L2 1) (hy_adp 1) (hy_L2 1)
    hx_rec' hy_rec' (isMartingaleDifference_shift_one hM_md)
    (isMartingaleDifference_shift_one hM'_md) (fun k ↦ hM_L2 (k + 1)) (fun k ↦ hM'_L2 (k + 1))
    (fun k ↦ hvar (k + 1)) hY_ne hx1_mem
  have hsh_dist := twoTimeScale_ae_tendsto_infDist (ℱ := ℱ') (P := P) hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh (isMainStepSize_add_one hstep) hβα (hx_adp 1) (hx_L2 1)
    (hy_adp 1) (hy_L2 1) hx_rec' hy_rec' (isMartingaleDifference_shift_one hM_md)
    (isMartingaleDifference_shift_one hM'_md) (fun k ↦ hM_L2 (k + 1)) (fun k ↦ hM'_L2 (k + 1))
    (fun k ↦ hvar (k + 1)) hY_ne hx1_mem
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsh.1] with ω hω
    exact (tendsto_add_atTop_iff_nat 1).mp hω
  · filter_upwards [hsh.2] with ω ⟨yStar, hyStar, hω⟩
    exact ⟨yStar, hyStar, (tendsto_add_atTop_iff_nat 1).mp hω⟩
  · filter_upwards [hsh_dist] with ω hω
    exact (tendsto_add_atTop_iff_nat 1).mp hω

end AlmostSureCore

end Papers.arxiv_2501_10806
