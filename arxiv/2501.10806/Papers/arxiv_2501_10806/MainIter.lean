module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10806.AlmostSure

/-!
# Main Non-Expansive Two-Time-Scale Finite-Time Analysis

This module completes the finite-time and almost-sure convergence analysis for the main
unprojected two-time-scale stochastic approximation scheme, together with the
unified `(P_X, X, xHat)` finite-time rate engine shared with the projected variant:

1. **Averaged martingale noise and Krasnoselskii–Mann helper sequence** (`averagedNoiseSeq`,
   `lemma_h_results`): defines `U_0 = 0`, `U_{k+1} = (1 - β_k) U_k + β_k M'_{k+1}`, identifies `U_k`
   with a weighted martingale-difference partial sum (`MeasureTheory.weightedNoiseSum`) to prove
   `𝔼[‖U_k‖^2] ≤ Γ₅ β_k` (`O(β_k)`), defines `z_k = y_k - U_k`, bounds
   `∑_{i=0}^k β_i 𝔼[‖h(z_i) - z_i‖^2] ≤ Γ₆`, and proves the backward KM residual bound
   `𝔼[‖h(z_i) - z_i‖^2] ≥ 𝔼[‖h(z_k) - z_k‖^2] - Γ₇ ∑_{j=i}^{k-1} β_j α_j` via
   `inexact_km_residual_step`.
2. **Unified finite-time rate theorem** (`twoTimeScale_finite_time_rate`): derives
   `𝔼[‖x_k - xHat(y_k)‖^2] ≤ C₁ / (k + 1)^a` and
   `𝔼[‖g(xHat(y_k), y_k) - y_k‖^2] ≤ C₂ / (k + 1)^(1 - b)` for all `k` under `x_0 ∈ X` a.s.
3. **Main unprojected theorem and optimal rates** (`lemma_wp1_and_bound`, `theorem_main`,
   `theorem_main_optimal`, `theorem_main_optimal_66`): proves `\label{lemma:wp1_and_bound}` and
   `\label{thm:main}` (both the `O((k + 1)^(-a))` / `O((k + 1)^(-(1 - b)))` finite-time bounds
   and almost-sure convergence under `[ProperSpace E₂]`), together with the optimal rate
   `O(1 / (k + 1)^(1 / 4 - ε))` for `a = 1 / 2 + (2 / 3) * ε` (and `a = 1 / 2 + 0.66 * ε`),
   `b = 3 / 4 + ε`.
4. **Nontrivial witness** (`exists_nontrivial_mainIter_convergent`): fair-coin Rademacher noise
   witness on `E₁ = E₂ = ℝ` with `f(x, y) = x / 2 + y / 4` (`μ = 1 / 2`),
   `g(x, y) = x / 2 + 3 * y / 4` (`g(x*(y), y) = y`, genuinely non-expansive and non-contractive).

## Main declarations

* `Papers.arxiv_2501_10806.averagedNoiseSeq`,
  `Papers.arxiv_2501_10806.averagedNoiseSeq_zero`,
  `Papers.arxiv_2501_10806.averagedNoiseSeq_succ`,
  `Papers.arxiv_2501_10806.averagedNoiseSeq_eq_weightedNoiseSum`
* `Papers.arxiv_2501_10806.lemma_h_results`
* `Papers.arxiv_2501_10806.twoTimeScale_finite_time_rate`
* `Papers.arxiv_2501_10806.lemma_wp1_and_bound`
* `Papers.arxiv_2501_10806.theorem_main`,
  `Papers.arxiv_2501_10806.theorem_main_optimal`,
  `Papers.arxiv_2501_10806.theorem_main_optimal_66`
* `Papers.arxiv_2501_10806.exists_nontrivial_mainIter_convergent`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{lemma:wp1_and_bound}`: `lemma_wp1_and_bound`.
* `\label{lemma:h-results}` and Appendix A.5 (`lines 766–843`): `averagedNoiseSeq`,
  `lemma_h_results`.
* `\label{thm:main}` (`lines 176–183`) and Appendix A.6 (`lines 844–870`): `theorem_main`.
* Optimal rate discussion (`lines 185–191`, Corollaries 5.2/5.4/5.6): `theorem_main_optimal`,
  `theorem_main_optimal_66`.

## Formalization Notes

* In `\label{thm:main}` (line 175) and `\label{app:main-proof}` (line 739), `γ₂` uses `μ * α`
  instead of `(1 - μ) * α` (Erratum 1; see `Errata.lean`); we use the repaired threshold
  `(2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁`.
* The ratio threshold `β / α ≤ (1 - μ) / (2 * L ^ 2)` is written division-free as
  `2 * L ^ 2 * β ≤ (1 - μ) * α` (covering `L = 0`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

/-! ### 1. Averaged Martingale Noise Sequence `U_k` -/

section AveragedNoise

/-- Averaged martingale-difference error sequence `U_0 = 0`,
`U_{k+1} = (1 - β_k) • U_k + β_k • M'_k` used to extract the inexact KM recursion `z_k = y_k - U_k`.
-/
@[expose] def averagedNoiseSeq {Ω E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂]
    (βs : ℕ → ℝ) (M' : ℕ → Ω → E₂) : ℕ → Ω → E₂
  | 0, _ => 0
  | k + 1, ω => (1 - βs k) • averagedNoiseSeq βs M' k ω + βs k • M' k ω

/-- At step `0`, `averagedNoiseSeq` vanishes identically. -/
@[simp] lemma averagedNoiseSeq_zero {Ω E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂]
    (βs : ℕ → ℝ) (M' : ℕ → Ω → E₂) (ω : Ω) :
    averagedNoiseSeq βs M' 0 ω = 0 :=
  rfl

/-- One-step recurrence for `averagedNoiseSeq`. -/
@[simp] lemma averagedNoiseSeq_succ {Ω E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂]
    (βs : ℕ → ℝ) (M' : ℕ → Ω → E₂) (k : ℕ) (ω : Ω) :
    averagedNoiseSeq βs M' (k + 1) ω =
      (1 - βs k) • averagedNoiseSeq βs M' k ω + βs k • M' k ω :=
  rfl

/-- Exact weighted-sum expansion of `averagedNoiseSeq`:
`U_k = ∑_{i=0}^{k-1} β_i (∏_{j=i+1}^{k-1} (1 - β_j)) • M'_i`. -/
lemma averagedNoiseSeq_eq_weightedNoiseSum {Ω E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂]
    (βs : ℕ → ℝ) (M' : ℕ → Ω → E₂) (k : ℕ) (ω : Ω) :
    averagedNoiseSeq βs M' k ω =
      weightedNoiseSum (fun i _ ↦ βs i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j)) M' k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [averagedNoiseSeq_succ, ih, weightedNoiseSum_def, weightedNoiseSum_def,
      Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i + 1 ≤ k := Finset.mem_range.mp hi
    rw [Finset.prod_Ico_succ_top hik, smul_smul]
    congr 1
    ring

private lemma averagedNoiseSeq_memLp_two {Ω E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {P : Measure Ω} [IsFiniteMeasure P]
    (βs : ℕ → ℝ) {M' : ℕ → Ω → E₂} (hM'_L2 : ∀ k, MemLp (M' k) 2 P) (k : ℕ) :
    MemLp (averagedNoiseSeq βs M' k) 2 P := by
  induction k with
  | zero => exact memLp_const (0 : E₂)
  | succ k ih =>
    have hfn : averagedNoiseSeq βs M' (k + 1) =
        fun ω ↦ (1 - βs k) • averagedNoiseSeq βs M' k ω + βs k • M' k ω :=
      funext (averagedNoiseSeq_succ βs M' k)
    rw [hfn]
    exact (ih.const_smul _).add ((hM'_L2 k).const_smul _)

private lemma norm_sub_sq_nonexp_swap {E₂ : Type*} [NormedAddCommGroup E₂] {h : E₂ → E₂}
    (hh_lip : ∀ y₁ y₂, ‖h y₁ - h y₂‖ ≤ ‖y₁ - y₂‖) (u v : E₂) :
    ‖h u - u‖ ^ 2 ≤ 2 * ‖h v - v‖ ^ 2 + 8 * ‖v - u‖ ^ 2 := by
  have htri : ‖h u - u‖ ≤ ‖h v - v‖ + 2 * ‖v - u‖ := by
    have h1 : ‖h u - u‖ ≤ ‖h v - v‖ + ‖h u - h v‖ + ‖v - u‖ := by
      rw [show h u - u = ((h v - v) + (h u - h v)) + (v - u) by abel]
      have ha := norm_add_le (h v - v) (h u - h v)
      have hb := norm_add_le ((h v - v) + (h u - h v)) (v - u)
      linarith
    have h2 : ‖h u - h v‖ ≤ ‖v - u‖ := by
      simpa only [norm_sub_rev u v] using hh_lip u v
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖h v - v‖ - 2 * ‖v - u‖)]

end AveragedNoise

/-! ### 2. Lemma `h-results` and Unified Finite-Time Convergence Engine -/

section FiniteTimeCore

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

/-- Unified form of `\label{lemma:h-results}` for `U_k = averagedNoiseSeq β_seq M' k` and
`z_k = y_k - U_k`:
(a) `𝔼[‖y_k - z_k‖^2] = 𝔼[‖U_k‖^2] ≤ Γ₅ β_k`,
(b) `∑_{i=0}^k β_i 𝔼[‖h(z_i) - z_i‖^2] ≤ Γ₆`,
(c) `𝔼[‖h(z_i) - z_i‖^2] ≥ 𝔼[‖h(z_k) - z_k‖^2] - Γ₇ ∑_{j=i}^{k-1} β_j α_j` for all `i ≤ k`. -/
theorem lemma_h_results {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hK₁_fast : (2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁)
    (hK₁_slow : (2 * b / β) ^ (1 / (1 - b)) ≤ K₁)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    let βs : ℕ → ℝ := polyStepSize β K₁ b
    let αs : ℕ → ℝ := polyStepSize α K₁ a
    let U : ℕ → Ω → E₂ := averagedNoiseSeq βs M'
    let z : ℕ → Ω → E₂ := fun k ω ↦ y k ω - U k ω
    let h : E₂ → E₂ := fun w ↦ g (xHat w) w
    ∃ Γ₅ Γ₆ Γ₇ : ℝ, 0 < Γ₅ ∧ 0 < Γ₆ ∧ 0 < Γ₇ ∧
      (∀ k : ℕ, ∫ ω, ‖y k ω - z k ω‖ ^ 2 ∂P = ∫ ω, ‖U k ω‖ ^ 2 ∂P ∧
        ∫ ω, ‖U k ω‖ ^ 2 ∂P ≤ Γ₅ * βs k) ∧
      (∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P ≤ Γ₆) ∧
      ∀ i k : ℕ, i ≤ k →
        ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P - Γ₇ * ∑ j ∈ Finset.Ico i k, βs j * αs j ≤
          ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P := by
  intro βs αs U z h
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨κ₁, hκ₁, hlyap⟩ := integral_twoTimeScale_lyapunov_le hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  obtain ⟨D₃, Γ₄, hD₃_pos, hΓ₄_pos, hfast_wsum⟩ :=
    integral_twoTimeScale_fast_and_weighted_sum_le hP_mem hP_idem hP_inner
      hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
      hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hK₁_fast hx0_mem
  obtain ⟨ζ₂, hζ₂, htech⟩ :=
    one_add_norm_sq_add_norm_sq_le hP_mem hP_inner hμ1 hμ hL hxHat yStar
  have hc₂0 := nonneg_of_condExp_var_le hvar
  obtain ⟨_, _, hL'⟩ := joint_lipschitz_nonneg hL
  set L' : ℝ := max L 0
  set Γ₃ : ℝ := κ₁ * (κ₁ + ∫ ω, (‖x 0 ω - xHat (y 0 ω)‖ ^ 2 + ‖y 0 ω - yStar‖ ^ 2) ∂P)
  have hΓ₃_nn : 0 ≤ Γ₃ :=
    mul_nonneg hκ₁.le (add_nonneg hκ₁.le (integral_nonneg fun _ ↦ by positivity))
  set D₄ : ℝ := c₂ * ζ₂ * (1 + Γ₃) + 1
  have hD₄_pos : 0 < D₄ := by positivity
  have hM'_int_le : ∀ i : ℕ, ∫ ω, ‖M' i ω‖ ^ 2 ∂P ≤ D₄ := fun i ↦ by
    have hxHat_L2 := (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 i).2
    have hx_int : Integrable (fun ω ↦ ‖x i ω - xHat (y i ω)‖ ^ 2) P :=
      ((hx_L2 i).sub hxHat_L2).integrable_norm_pow (by norm_num)
    have hy_int : Integrable (fun ω ↦ ‖y i ω - yStar‖ ^ 2) P :=
      ((hy_L2 i).sub (memLp_const yStar)).integrable_norm_pow (by norm_num)
    have hrhs_int : Integrable
        (fun ω ↦ c₂ * ζ₂ * (1 + ‖x i ω - xHat (y i ω)‖ ^ 2 + ‖y i ω - yStar‖ ^ 2)) P :=
      (((integrable_const (1 : ℝ)).add hx_int).add hy_int).const_mul (c₂ * ζ₂)
    have hvar_ae : P[fun ω ↦ ‖M' i ω‖ ^ 2 | ℱ i] ≤ᵐ[P]
        fun ω ↦ c₂ * ζ₂ * (1 + ‖x i ω - xHat (y i ω)‖ ^ 2 + ‖y i ω - yStar‖ ^ 2) := by
      filter_upwards [(condExp_norm_sq_split hM_L2 hM'_L2 hvar i).2] with ω hω
      exact hω.trans ((mul_le_mul_of_nonneg_left (htech (x i ω) (y i ω)) hc₂0).trans_eq (by ring))
    have hint_le : ∫ ω, ‖M' i ω‖ ^ 2 ∂P ≤
        c₂ * ζ₂ * (1 + ∫ ω, (‖x i ω - xHat (y i ω)‖ ^ 2 + ‖y i ω - yStar‖ ^ 2) ∂P) := by
      rw [← integral_condExp (ℱ.le i)]
      refine (integral_mono_ae integrable_condExp hrhs_int hvar_ae).trans_eq ?_
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ 1 + ‖x i ω - xHat (y i ω)‖ ^ 2)
          ((integrable_const (1 : ℝ)).add hx_int) hy_int,
        integral_add (integrable_const (1 : ℝ)) hx_int,
        integral_const, probReal_univ, one_smul, integral_add hx_int hy_int]
      ring
    have hlyap_le : 1 + ∫ ω, (‖x i ω - xHat (y i ω)‖ ^ 2 + ‖y i ω - yStar‖ ^ 2) ∂P ≤ 1 + Γ₃ := by
      linarith [hlyap i]
    have hmul := mul_le_mul_of_nonneg_left hlyap_le (mul_nonneg hc₂0 hζ₂.le)
    dsimp only [D₄]
    linarith
  set Γ₅ : ℝ := 2 * D₄
  have hΓ₅_pos : 0 < Γ₅ := by positivity
  have hU_bd : ∀ k : ℕ, ∫ ω, ‖U k ω‖ ^ 2 ∂P ≤ Γ₅ * βs k := fun k ↦ by
    let c_w : ℕ → ℝ := fun i ↦ βs i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j)
    let w : ℕ → Ω → ℝ := fun i _ ↦ c_w i
    have hU_eq : U k = weightedNoiseSum w M' k :=
      funext fun ω ↦ averagedNoiseSeq_eq_weightedNoiseSum βs M' k ω
    have hw_adp : StronglyAdapted ℱ w := fun _ ↦ stronglyMeasurable_const
    have hw_L2 : ∀ i, MemLp (fun ω ↦ w i ω • M' i ω) 2 P :=
      fun i ↦ (hM'_L2 i).const_smul (c_w i)
    rw [hU_eq, hM'_md.integral_norm_weightedNoiseSum_sq_eq hw_adp hw_L2 k]
    have hterm_le : ∀ i ∈ Finset.range k,
        ∫ ω, w i ω ^ 2 * ‖M' i ω‖ ^ 2 ∂P ≤
          D₄ * (βs i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j)) := fun i _ ↦ by
      set P_prod : ℝ := ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j)
      have hP_nn : 0 ≤ P_prod := Finset.prod_nonneg fun j _ ↦ by linarith [hstep.beta_seq_le_half j]
      have hP_le1 : P_prod ≤ 1 := Finset.prod_le_one₀
        (fun j _ ↦ by linarith [hstep.beta_seq_le_half j])
        (fun j _ ↦ by linarith [hstep.beta_seq_pos j])
      have hP_sq : P_prod ^ 2 ≤ P_prod := by rw [sq]; exact mul_le_of_le_one_right hP_nn hP_le1
      have hw_const : ∀ ω, w i ω = βs i * P_prod := fun _ ↦ rfl
      have hM'sq_nn : 0 ≤ ∫ ω, ‖M' i ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hint_eq : ∫ ω, w i ω ^ 2 * ‖M' i ω‖ ^ 2 ∂P =
          (βs i ^ 2 * P_prod ^ 2) * ∫ ω, ‖M' i ω‖ ^ 2 ∂P := by
        simp_rw [hw_const, mul_pow, integral_const_mul]
      rw [hint_eq]
      calc (βs i ^ 2 * P_prod ^ 2) * ∫ ω, ‖M' i ω‖ ^ 2 ∂P
          ≤ (βs i ^ 2 * P_prod ^ 2) * D₄ := mul_le_mul_of_nonneg_left (hM'_int_le i) (by positivity)
        _ ≤ (βs i ^ 2 * P_prod) * D₄ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_sq (sq_nonneg _)) hD₄_pos.le
        _ = D₄ * (βs i ^ 2 * P_prod) := by ring
    have hsum_prod := sum_sq_mul_prod_one_sub_le (r := 1) zero_lt_one hstep.beta_pos
      (by linarith [hstep.half_lt_a, hstep.a_lt_b]) hstep.b_lt_one hstep.one_le_K₁
      (by simpa only [one_mul] using hK₁_slow)
      (by simpa only [one_mul] using (hstep.beta_seq_le_half 0).trans (by norm_num)) k
    have hsum_prod' : ∑ i ∈ Finset.range k, βs i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j) ≤
        (2 / 1) * βs k := by
      dsimp only [βs]
      simpa only [one_mul] using hsum_prod
    calc ∑ i ∈ Finset.range k, ∫ ω, w i ω ^ 2 * ‖M' i ω‖ ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range k, D₄ * (βs i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j)) :=
          Finset.sum_le_sum hterm_le
      _ = D₄ * ∑ i ∈ Finset.range k, βs i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - βs j) := by
          rw [← Finset.mul_sum]
      _ ≤ D₄ * ((2 / 1) * βs k) := mul_le_mul_of_nonneg_left hsum_prod' hD₄_pos.le
      _ = Γ₅ * βs k := by dsimp [Γ₅]; ring
  have hy_sub_z : ∀ k ω, y k ω - z k ω = U k ω := fun k ω ↦ by dsimp [z]; abel
  have hz_L2 : ∀ k, MemLp (z k) 2 P :=
    fun k ↦ (hy_L2 k).sub (averagedNoiseSeq_memLp_two βs hM'_L2 k)
  have hL2_hsub : ∀ {w : ℕ → Ω → E₂}, (∀ k, MemLp (w k) 2 P) → ∀ k,
      Integrable (fun ω ↦ ‖h (w k ω) - w k ω‖ ^ 2) P := fun {w} hw_L2 k ↦ by
    have hh_cont : Continuous h :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hh y₁ y₂).continuous
    have hmeas : AEStronglyMeasurable (fun ω ↦ h (w k ω) - w k ω) P :=
      ((hh_cont.comp_aestronglyMeasurable (hw_L2 k).aestronglyMeasurable).sub
        (hw_L2 k).aestronglyMeasurable)
    have hw_int_L2 : MemLp (fun ω ↦ h (w k ω) - w k ω) 2 P :=
      memLp_two_of_norm_le_linear (C₁ := 2) (C₂ := ‖h 0‖) (memLp_const (0 : ℝ)) (hw_L2 k) hmeas
        fun ω ↦ by
          have h1 : ‖h (w k ω) - h 0‖ ≤ ‖w k ω‖ := by simpa only [sub_zero] using hh (w k ω) 0
          calc ‖h (w k ω) - w k ω‖
              ≤ ‖h (w k ω) - h 0‖ + ‖h 0‖ + ‖w k ω‖ := by
                have ht := norm_add_le ((h (w k ω) - h 0) + h 0) (-w k ω)
                have h2 : ((h (w k ω) - h 0) + h 0) + (-w k ω) = h (w k ω) - w k ω := by abel
                have ha := norm_add_le (h (w k ω) - h 0) (h 0)
                rw [h2, norm_neg] at ht
                linarith
            _ ≤ 2 * (1 + ‖(0 : ℝ)‖ + ‖w k ω‖) + ‖h 0‖ := by
                rw [norm_zero, add_zero]; linarith
    exact hw_int_L2.integrable_norm_pow (by norm_num)
  have hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ 2) P := fun k ↦
    (averagedNoiseSeq_memLp_two βs hM'_L2 k).integrable_norm_pow (by norm_num)
  set Γ₆ : ℝ := 2 * Γ₄ + 8 * Γ₅ * ∑' i, βs i ^ 2
  have hΓ₆_pos : 0 < Γ₆ := by
    have : 0 ≤ 8 * Γ₅ * ∑' i, βs i ^ 2 :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
    dsimp [Γ₆]
    linarith
  have hsum_z_le : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P ≤ Γ₆ := fun k ↦ by
    have hpt_int : ∀ i : ℕ, ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖h (y i ω) - y i ω‖ ^ 2 ∂P + 8 * ∫ ω, ‖U i ω‖ ^ 2 ∂P := fun i ↦ by
      have hpt : ∀ ω, ‖h (z i ω) - z i ω‖ ^ 2 ≤
          2 * ‖h (y i ω) - y i ω‖ ^ 2 + 8 * ‖U i ω‖ ^ 2 := fun ω ↦ by
        simpa only [hy_sub_z i ω] using norm_sub_sq_nonexp_swap (h := h) hh (z i ω) (y i ω)
      have hi1 := hL2_hsub hz_L2 i
      have hi2 := hL2_hsub hy_L2 i
      have hi3 := hU_int i
      refine (integral_mono hi1 ((hi2.const_mul 2).add (hi3.const_mul 8)) hpt).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add (f := fun ω ↦ 2 * ‖h (y i ω) - y i ω‖ ^ 2)
          (hi2.const_mul 2) (hi3.const_mul 8),
        integral_const_mul, integral_const_mul]
    calc ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range (k + 1),
            (2 * (βs i * ∫ ω, ‖h (y i ω) - y i ω‖ ^ 2 ∂P) + 8 * (βs i * ∫ ω, ‖U i ω‖ ^ 2 ∂P)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := mul_le_mul_of_nonneg_left (hpt_int i) (hstep.beta_seq_pos i).le
            linarith
      _ = 2 * ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖h (y i ω) - y i ω‖ ^ 2 ∂P +
            8 * ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖U i ω‖ ^ 2 ∂P := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * Γ₄ + 8 * ∑ i ∈ Finset.range (k + 1), βs i * (Γ₅ * βs i) := by
          have h1 := (hfast_wsum k).2
          have h2 : ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖U i ω‖ ^ 2 ∂P ≤
              ∑ i ∈ Finset.range (k + 1), βs i * (Γ₅ * βs i) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hU_bd i) (hstep.beta_seq_pos i).le
          linarith
      _ = 2 * Γ₄ + 8 * Γ₅ * ∑ i ∈ Finset.range (k + 1), βs i ^ 2 := by
          rw [show ∑ i ∈ Finset.range (k + 1), βs i * (Γ₅ * βs i) =
              Γ₅ * ∑ i ∈ Finset.range (k + 1), βs i ^ 2 by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
          ring
      _ ≤ Γ₆ := by
          have hts := hstep.summable_beta_sq.sum_le_tsum (Finset.range (k + 1))
            fun _ _ ↦ sq_nonneg _
          have := mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ 8 * Γ₅)
          dsimp [Γ₆]
          linarith
  set Γ₇ : ℝ := 4 * (L' ^ 2 * D₃ + Γ₅)
  have hΓ₇_pos : 0 < Γ₇ := by positivity
  have hstep_res : ∀ j : ℕ, ∫ ω, ‖h (z (j + 1) ω) - z (j + 1) ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖h (z j ω) - z j ω‖ ^ 2 ∂P + Γ₇ * (βs j * αs j) := fun j ↦ by
    let e : Ω → E₂ := fun ω ↦ g (x j ω) (y j ω) - h (z j ω)
    have hz_rec : ∀ ω, z (j + 1) ω = z j ω + βs j • (h (z j ω) - z j ω + e ω) := fun ω ↦ by
      dsimp only [z, U, e]
      rw [hy_rec j ω, averagedNoiseSeq_succ]
      simp only [sub_smul, one_smul, smul_add, smul_sub]
      abel
    have he_pt : ∀ ω, ‖e ω‖ ^ 2 ≤ 2 * L' ^ 2 * ‖x j ω - xHat (y j ω)‖ ^ 2 + 2 * ‖U j ω‖ ^ 2 :=
      fun ω ↦ by
        have hgl : ‖g (x j ω) (y j ω) - g (xHat (y j ω)) (y j ω)‖ ≤
            L' * ‖x j ω - xHat (y j ω)‖ := by
          have h1 := hL' (x j ω) (xHat (y j ω)) (y j ω) (y j ω)
          rw [sub_self, norm_zero, add_zero] at h1
          linarith [norm_nonneg (f (x j ω) (y j ω) - f (xHat (y j ω)) (y j ω))]
        have hhyz : ‖h (y j ω) - h (z j ω)‖ ≤ ‖U j ω‖ := by
          simpa only [hy_sub_z j ω] using hh (y j ω) (z j ω)
        have htri : ‖e ω‖ ≤ L' * ‖x j ω - xHat (y j ω)‖ + ‖U j ω‖ := by
          have h1 : e ω = (g (x j ω) (y j ω) - h (y j ω)) + (h (y j ω) - h (z j ω)) := by
            dsimp only [e, h]; abel
          rw [h1]
          exact (norm_add_le _ _).trans (add_le_add hgl hhyz)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (L' * ‖x j ω - xHat (y j ω)‖ - ‖U j ω‖)]
    have hrhs_pt : ∀ ω, ‖h (z (j + 1) ω) - z (j + 1) ω‖ ^ 2 ≤ ‖h (z j ω) - z j ω‖ ^ 2 +
        2 * βs j * (2 * L' ^ 2 * ‖x j ω - xHat (y j ω)‖ ^ 2 + 2 * ‖U j ω‖ ^ 2) := fun ω ↦ by
      have hkm := inexact_km_residual_step hh (hstep.beta_seq_pos j)
        (hstep.beta_seq_le_half j) (hz_rec ω)
      have h2 := mul_le_mul_of_nonneg_left (he_pt ω)
        (mul_nonneg zero_le_two (hstep.beta_seq_pos j).le)
      linarith
    have hxHat_L2 := (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 j).2
    have h1_int := hL2_hsub hz_L2 (j + 1)
    have h0_int := hL2_hsub hz_L2 j
    have hx_int : Integrable (fun ω ↦ ‖x j ω - xHat (y j ω)‖ ^ 2) P :=
      ((hx_L2 j).sub hxHat_L2).integrable_norm_pow (by norm_num)
    have hu_int := hU_int j
    have hterm_int : Integrable (fun ω ↦ 2 * βs j *
        (2 * L' ^ 2 * ‖x j ω - xHat (y j ω)‖ ^ 2 + 2 * ‖U j ω‖ ^ 2)) P :=
      ((hx_int.const_mul (2 * L' ^ 2)).add (hu_int.const_mul 2)).const_mul (2 * βs j)
    have hint := integral_mono h1_int (h0_int.add hterm_int) hrhs_pt
    dsimp only [Pi.add_apply] at hint
    rw [integral_add (f := fun ω ↦ ‖h (z j ω) - z j ω‖ ^ 2) h0_int hterm_int,
      integral_const_mul,
      integral_add (f := fun ω ↦ 2 * L' ^ 2 * ‖x j ω - xHat (y j ω)‖ ^ 2)
        (hx_int.const_mul (2 * L' ^ 2)) (hu_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    have hfast := (hfast_wsum j).1
    have hU := hU_bd j
    have hβ_le_α := hstep.beta_le_alpha j
    have h1 : 2 * L' ^ 2 * ∫ ω, ‖x j ω - xHat (y j ω)‖ ^ 2 ∂P + 2 * ∫ ω, ‖U j ω‖ ^ 2 ∂P ≤
        2 * (L' ^ 2 * D₃ + Γ₅) * αs j := by
      have hm1 := mul_le_mul_of_nonneg_left hfast (by positivity : 0 ≤ 2 * L' ^ 2)
      have hm2 := mul_le_mul_of_nonneg_left hU (zero_le_two : (0 : ℝ) ≤ 2)
      have hm3 := mul_le_mul_of_nonneg_left hβ_le_α (by positivity : 0 ≤ 2 * Γ₅)
      linarith
    have hm4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (hstep.beta_seq_pos j).le)
    dsimp [Γ₇]
    linarith
  refine ⟨Γ₅, Γ₆, Γ₇, hΓ₅_pos, hΓ₆_pos, hΓ₇_pos,
    fun k ↦ ⟨by simp_rw [hy_sub_z], hU_bd k⟩, hsum_z_le, fun i k hik ↦ ?_⟩
  have hsum : ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P - ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P ≤
      Γ₇ * ∑ j ∈ Finset.Ico i k, βs j * αs j := by
    have htele : ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P - ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P =
        ∑ j ∈ Finset.Ico i k, (∫ ω, ‖h (z (j + 1) ω) - z (j + 1) ω‖ ^ 2 ∂P -
          ∫ ω, ‖h (z j ω) - z j ω‖ ^ 2 ∂P) := by
      rw [Finset.sum_Ico_eq_sub _ hik,
        Finset.sum_range_sub (fun n ↦ ∫ ω, ‖h (z n ω) - z n ω‖ ^ 2 ∂P),
        Finset.sum_range_sub (fun n ↦ ∫ ω, ‖h (z n ω) - z n ω‖ ^ 2 ∂P)]
      ring
    rw [htele, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by linarith [hstep_res j]
  linarith

/-- Unified finite-time convergence bounds for the coupled `(P_X, X, xHat)` iteration under
`x 0 ∈ X` a.s.:
`𝔼[‖x_k - xHat(y_k)‖^2] ≤ C₁ / (k + 1)^a` and
`𝔼[‖g(xHat(y_k), y_k) - y_k‖^2] ≤ C₂ / (k + 1)^(1 - b)` for all `k : ℕ`. -/
theorem twoTimeScale_finite_time_rate {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hK₁_fast : (2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁)
    (hK₁_slow : (2 * b / β) ^ (1 / (1 - b)) ≤ K₁)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 - b) := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨D₃, _, hD₃_pos, _, hfast_wsum⟩ :=
    integral_twoTimeScale_fast_and_weighted_sum_le hP_mem hP_idem hP_inner
      hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
      hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hK₁_fast hx0_mem
  obtain ⟨Γ₅, Γ₆, Γ₇, hΓ₅_pos, hΓ₆_pos, hΓ₇_pos, hU_bd, hsum_z, hback⟩ :=
    lemma_h_results hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα
      hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar
      hyStar hK₁_fast hK₁_slow hx0_mem
  obtain ⟨D₅, hD₅_pos, hdsum⟩ := hstep.exists_double_sum_bound
  set βs : ℕ → ℝ := polyStepSize β K₁ b
  set αs : ℕ → ℝ := polyStepSize α K₁ a
  set U : ℕ → Ω → E₂ := averagedNoiseSeq βs M'
  set z : ℕ → Ω → E₂ := fun k ω ↦ y k ω - U k ω
  set h : E₂ → E₂ := fun w ↦ g (xHat w) w
  have hz_L2 : ∀ k, MemLp (z k) 2 P :=
    fun k ↦ (hy_L2 k).sub (averagedNoiseSeq_memLp_two βs hM'_L2 k)
  have hL2_hsub : ∀ {w : ℕ → Ω → E₂}, (∀ k, MemLp (w k) 2 P) → ∀ k,
      Integrable (fun ω ↦ ‖h (w k ω) - w k ω‖ ^ 2) P := fun {w} hw_L2 k ↦ by
    have hh_cont : Continuous h :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hh y₁ y₂).continuous
    have hmeas : AEStronglyMeasurable (fun ω ↦ h (w k ω) - w k ω) P :=
      ((hh_cont.comp_aestronglyMeasurable (hw_L2 k).aestronglyMeasurable).sub
        (hw_L2 k).aestronglyMeasurable)
    have hw_int_L2 : MemLp (fun ω ↦ h (w k ω) - w k ω) 2 P :=
      memLp_two_of_norm_le_linear (C₁ := 2) (C₂ := ‖h 0‖) (memLp_const (0 : ℝ)) (hw_L2 k) hmeas
        fun ω ↦ by
          have h1 : ‖h (w k ω) - h 0‖ ≤ ‖w k ω‖ := by simpa only [sub_zero] using hh (w k ω) 0
          calc ‖h (w k ω) - w k ω‖
              ≤ ‖h (w k ω) - h 0‖ + ‖h 0‖ + ‖w k ω‖ := by
                have ht := norm_add_le ((h (w k ω) - h 0) + h 0) (-w k ω)
                have h2 : ((h (w k ω) - h 0) + h 0) + (-w k ω) = h (w k ω) - w k ω := by abel
                have ha := norm_add_le (h (w k ω) - h 0) (h 0)
                rw [h2, norm_neg] at ht
                linarith
            _ ≤ 2 * (1 + ‖(0 : ℝ)‖ + ‖w k ω‖) + ‖h 0‖ := by
                rw [norm_zero, add_zero]; linarith
    exact hw_int_L2.integrable_norm_pow (by norm_num)
  have hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ 2) P := fun k ↦
    (averagedNoiseSeq_memLp_two βs hM'_L2 k).integrable_norm_pow (by norm_num)
  set C₁ : ℝ := D₃ * α
  set C₂ : ℝ := 2 * (Γ₆ + Γ₇ * D₅) * (K₁ ^ b / β) + 8 * Γ₅ * β
  have hC₁_pos : 0 < C₁ := mul_pos hD₃_pos hstep.alpha_pos
  have hC₂_pos : 0 < C₂ := by
    have hKpow : 0 < K₁ ^ b := Real.rpow_pos_of_pos hstep.K₁_pos b
    have h1 : 0 < 2 * (Γ₆ + Γ₇ * D₅) * (K₁ ^ b / β) :=
      mul_pos (mul_pos zero_lt_two (by positivity)) (div_pos hKpow hstep.beta_pos)
    have h2 : 0 ≤ 8 * Γ₅ * β := mul_nonneg (mul_nonneg (by norm_num) hΓ₅_pos.le) hstep.beta_pos.le
    linarith
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun k ↦ ⟨?_, ?_⟩⟩
  · calc ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P
        ≤ D₃ * αs k := (hfast_wsum k).1
      _ ≤ D₃ * (α / ((k : ℝ) + 1) ^ a) :=
          mul_le_mul_of_nonneg_left (hstep.alpha_seq_le_div_rpow k) hD₃_pos.le
      _ = C₁ / ((k : ℝ) + 1) ^ a := by dsimp [C₁]; ring
  · have hsum_z_lower :
        (∑ i ∈ Finset.range (k + 1), βs i) * ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P ≤
          Γ₆ + Γ₇ * D₅ := by
      have hterm : ∀ i ∈ Finset.range (k + 1),
          βs i * ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P ≤
            βs i * ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P +
              Γ₇ * (βs i * ∑ j ∈ Finset.Ico i k, βs j * αs j) := fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hm := mul_le_mul_of_nonneg_left (hback i k hik) (hstep.beta_seq_pos i).le
        linarith
      calc (∑ i ∈ Finset.range (k + 1), βs i) * ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P
          = ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), (βs i * ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P +
              Γ₇ * (βs i * ∑ j ∈ Finset.Ico i k, βs j * αs j)) := Finset.sum_le_sum hterm
        _ = ∑ i ∈ Finset.range (k + 1), βs i * ∫ ω, ‖h (z i ω) - z i ω‖ ^ 2 ∂P +
              Γ₇ * ∑ i ∈ Finset.range (k + 1), βs i * ∑ j ∈ Finset.Ico i k, βs j * αs j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ Γ₆ + Γ₇ * D₅ := by
            have := mul_le_mul_of_nonneg_left (hdsum k) hΓ₇_pos.le
            linarith [hsum_z k]
    have hz_k_le : ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P ≤
        (Γ₆ + Γ₇ * D₅) * (K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b) := by
      have hden_pos : 0 < ((k : ℝ) + 1) * βs k :=
        mul_pos (by positivity) (hstep.beta_seq_pos k)
      have hz_nn : 0 ≤ ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hmul_le : (((k : ℝ) + 1) * βs k) * ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P ≤ Γ₆ + Γ₇ * D₅ :=
        (mul_le_mul_of_nonneg_right (hstep.mul_beta_le_sum_beta k) hz_nn).trans hsum_z_lower
      have hdiv : ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P ≤
          (Γ₆ + Γ₇ * D₅) * (1 / (((k : ℝ) + 1) * βs k)) := by
        simpa only [mul_one_div] using (le_div_iff₀ hden_pos).mpr (by linarith)
      exact hdiv.trans ((mul_le_mul_of_nonneg_left (hstep.one_div_mul_beta_le k)
        (by positivity : 0 ≤ Γ₆ + Γ₇ * D₅)).trans_eq (by ring))
    have hy_k_split : ∫ ω, ‖h (y k ω) - y k ω‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖h (z k ω) - z k ω‖ ^ 2 ∂P + 8 * ∫ ω, ‖U k ω‖ ^ 2 ∂P := by
      have hpt : ∀ ω, ‖h (y k ω) - y k ω‖ ^ 2 ≤
          2 * ‖h (z k ω) - z k ω‖ ^ 2 + 8 * ‖U k ω‖ ^ 2 := fun ω ↦ by
        have hsub : z k ω - y k ω = -U k ω := by dsimp [z]; abel
        have h1 := norm_sub_sq_nonexp_swap (h := h) hh (y k ω) (z k ω)
        rwa [hsub, norm_neg] at h1
      have hi1 := hL2_hsub hy_L2 k
      have hi2 := hL2_hsub hz_L2 k
      have hi3 := hU_int k
      refine (integral_mono hi1 ((hi2.const_mul 2).add (hi3.const_mul 8)) hpt).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add (f := fun ω ↦ 2 * ‖h (z k ω) - z k ω‖ ^ 2)
          (hi2.const_mul 2) (hi3.const_mul 8),
        integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hz_k_le (zero_le_two : (0 : ℝ) ≤ 2)
    have h2 : 8 * ∫ ω, ‖U k ω‖ ^ 2 ∂P ≤
        (8 * Γ₅ * β) / ((k : ℝ) + 1) ^ (1 - b) := by
      have ha := mul_le_mul_of_nonneg_left (hU_bd k).2 (by positivity : (0 : ℝ) ≤ 8)
      have hb := mul_le_mul_of_nonneg_left (hstep.beta_seq_le_div_rpow_one_sub k)
        (by positivity : 0 ≤ 8 * Γ₅)
      linarith [show 8 * Γ₅ * (β / ((k : ℝ) + 1) ^ (1 - b)) =
        (8 * Γ₅ * β) / ((k : ℝ) + 1) ^ (1 - b) by ring]
    dsimp [h, C₂] at hy_k_split h1 h2 ⊢
    linarith [show 2 * ((Γ₆ + Γ₇ * D₅) * (K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b)) +
        (8 * Γ₅ * β) / ((k : ℝ) + 1) ^ (1 - b) =
      (2 * (Γ₆ + Γ₇ * D₅) * (K₁ ^ b / β) + 8 * Γ₅ * β) / ((k : ℝ) + 1) ^ (1 - b) by ring]

end FiniteTimeCore

/-! ### 3. Unprojected Main Results: `lemma:wp1_and_bound` and `thm:main` -/

section UnprojectedMain

variable {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
  {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
  (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
  (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
    L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
  (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
  (hh : ∀ y₁ y₂, ‖g (fixedPointMap f hμ0 hμ1 hμ y₁) y₁ -
    g (fixedPointMap f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖)
  {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
  {α β a b K₁ : ℝ} (hstep : IsMainStepSize α β a b K₁)
  (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
  (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
  (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
  (hx_rec : ∀ k ω, x (k + 1) ω = x k ω +
    polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
  (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
    polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
  (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
  (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
  (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
    fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))

include hμ0 hμ1 hμ hL hc₁ hh hstep hβα
  hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar

/-- **Lemma `lemma:wp1_and_bound`**: under `[ProperSpace E₂]` and the repaired step-size threshold
`(2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁`,
(a) `‖x_k - x*(y_k)‖ → 0` and `y_k → Y*` almost surely, and
(b) `𝔼[‖x_k - x*(y_k)‖^2] ≤ C₁ / (k + 1)^a` and
`∑_{i=0}^k β_i 𝔼[‖g(x*(y_i), y_i) - y_i‖^2] ≤ Γ₄` for all `k`. -/
theorem lemma_wp1_and_bound [ProperSpace E₂]
    (hY_ne : ∃ yStar : E₂, g (fixedPointMap f hμ0 hμ1 hμ yStar) yStar = yStar)
    (hK₁_fast : (2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁) :
    let xStar := fixedPointMap f hμ0 hμ1 hμ
    ((∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∃ yStar : E₂,
        g (xStar yStar) yStar = yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xStar y) y = y}) atTop (𝓝 0)) ∧
    ∃ C₁ Γ₄ : ℝ, 0 < C₁ ∧ 0 < Γ₄ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ a ∧
      ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i *
        ∫ ω, ‖g (xStar (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P ≤ Γ₄ := by
  intro xStar
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hP_mem : ∀ z : E₁, id z ∈ (Set.univ : Set E₁) := fun _ ↦ Set.mem_univ _
  have hP_idem : ∀ z ∈ (Set.univ : Set E₁), id z = z := fun _ _ ↦ rfl
  have hP_inner : ∀ z : E₁, ∀ w ∈ (Set.univ : Set E₁), ⟪z - id z, w - id z⟫_ℝ ≤ 0 :=
    fun z _ _ ↦ by simp
  have hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ (Set.univ : Set E₁) := ae_of_all P fun _ ↦ Set.mem_univ _
  have hxStar : ∀ y : E₂, id (f (xStar y) y) = xStar y := fun y ↦ fixedPointMap_eq f hμ0 hμ1 hμ y
  have hae := twoTimeScale_ae_tendsto (P_X := id) (X := Set.univ) hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxStar hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
    hM_md hM'_md hM_L2 hM'_L2 hvar ⟨y₀, hy₀⟩ hx0_mem
  have hdist := twoTimeScale_ae_tendsto_infDist (P_X := id) (X := Set.univ) hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxStar hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
    hM_md hM'_md hM_L2 hM'_L2 hvar ⟨y₀, hy₀⟩ hx0_mem
  obtain ⟨D₃, Γ₄, hD₃_pos, hΓ₄_pos, hbd⟩ :=
    integral_twoTimeScale_fast_and_weighted_sum_le (P_X := id) (X := Set.univ)
      hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL hc₁ hxStar hh hstep hβα
      hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
      hvar hy₀ hK₁_fast hx0_mem
  refine ⟨⟨hae.1, hae.2, hdist⟩, D₃ * α, Γ₄, mul_pos hD₃_pos hstep.alpha_pos, hΓ₄_pos,
    fun k ↦ ⟨?_, (hbd k).2⟩⟩
  calc ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P
      ≤ D₃ * polyStepSize α K₁ a k := (hbd k).1
    _ ≤ D₃ * (α / ((k : ℝ) + 1) ^ a) :=
        mul_le_mul_of_nonneg_left (hstep.alpha_seq_le_div_rpow k) hD₃_pos.le
    _ = (D₃ * α) / ((k : ℝ) + 1) ^ a := by ring

/-- **Main Theorem**: for the unprojected two-time-scale stochastic
approximation iteration under Assumptions `\ref{f-contrac}`–`\ref{assu:stepsize}` with
`2 * L ^ 2 * β ≤ (1 - μ) * α` and the repaired threshold
`max ((2 * a / ((1 - μ) * α)) ^ (1 / (1 - a))) ((2 * b / β) ^ (1 / (1 - b))) ≤ K₁`:
* `∃ C₁ C₂ > 0`, for all `k : ℕ`, `𝔼[‖x_k - x*(y_k)‖^2] ≤ C₁ / (k + 1)^a` and
  `𝔼[‖g(x*(y_k), y_k) - y_k‖^2] ≤ C₂ / (k + 1)^(1 - b)`;
* Under `[ProperSpace E₂]`, `‖x_k - x*(y_k)‖ → 0` and `y_k` converges almost surely to a fixed
  point in `Y* = {y | g (x*(y), y) = y}` (and `dist(y_k, Y*) → 0` almost surely). -/
theorem theorem_main [ProperSpace E₂]
    (hY_ne : ∃ yStar : E₂, g (fixedPointMap f hμ0 hμ1 hμ yStar) yStar = yStar)
    (hK₁_ge : max ((2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)))
      ((2 * b / β) ^ (1 / (1 - b))) ≤ K₁) :
    let xStar := fixedPointMap f hμ0 hμ1 hμ
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖g (xStar (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 - b)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂,
      g (xStar yStar) yStar = yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xStar y) y = y}) atTop (𝓝 0) := by
  intro xStar
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hP_mem : ∀ z : E₁, id z ∈ (Set.univ : Set E₁) := fun _ ↦ Set.mem_univ _
  have hP_idem : ∀ z ∈ (Set.univ : Set E₁), id z = z := fun _ _ ↦ rfl
  have hP_inner : ∀ z : E₁, ∀ w ∈ (Set.univ : Set E₁), ⟪z - id z, w - id z⟫_ℝ ≤ 0 :=
    fun z _ _ ↦ by simp
  have hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ (Set.univ : Set E₁) := ae_of_all P fun _ ↦ Set.mem_univ _
  have hxStar : ∀ y : E₂, id (f (xStar y) y) = xStar y := fun y ↦ fixedPointMap_eq f hμ0 hμ1 hμ y
  have hrate := twoTimeScale_finite_time_rate (P_X := id) (X := Set.univ) hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxStar hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
    hM_md hM'_md hM_L2 hM'_L2 hvar hy₀ (le_of_max_le_left hK₁_ge) (le_of_max_le_right hK₁_ge)
    hx0_mem
  have hae := twoTimeScale_ae_tendsto (P_X := id) (X := Set.univ) hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxStar hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
    hM_md hM'_md hM_L2 hM'_L2 hvar ⟨y₀, hy₀⟩ hx0_mem
  have hdist := twoTimeScale_ae_tendsto_infDist (P_X := id) (X := Set.univ) hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxStar hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec
    hM_md hM'_md hM_L2 hM'_L2 hvar ⟨y₀, hy₀⟩ hx0_mem
  exact ⟨hrate, hae.1, hae.2, hdist⟩

end UnprojectedMain

/-! ### 4. Optimal-Rate Corollaries (`a = 1 / 2 + (2 / 3) * ε` / `0.66 * ε`, `b = 3 / 4 + ε`) -/

section OptimalRates

/-- Lower-exponent bound: an `O((k + 1) ^ (-a))` rate with `1 / 2 ≤ a` implies
`O((k + 1) ^ (-1 / 2))`. -/
lemma rate_half_le_of_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : MeasureTheory.Measure Ω} {u : ℕ → Ω → E} {C a : ℝ}
    (hC : 0 ≤ C) (ha : 1 / 2 ≤ a)
    (hle : ∀ k : ℕ, ∫ ω, ‖u k ω‖ ^ 2 ∂P ≤ C / ((k : ℝ) + 1) ^ a) (k : ℕ) :
    ∫ ω, ‖u k ω‖ ^ 2 ∂P ≤ C / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) + 1) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hk1 ha
  exact (hle k).trans (div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by positivity) _) hpow)

/-- Optimal-rate specialization of `theorem_main` with `a = 1 / 2 + (2 / 3) * ε` and
`b = 3 / 4 + ε` (`0 < ε < 1 / 4`), yielding `O(1 / (k + 1) ^ (1 / 2))` fast tracking error and
`O(1 / (k + 1) ^ (1 / 4 - ε))` slow residual error alongside almost-sure convergence. -/
theorem theorem_main_optimal {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    (hh : ∀ y₁ y₂, ‖g (fixedPointMap f hμ0 hμ1 hμ y₁) y₁ -
      g (fixedPointMap f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖)
    (hY_ne : ∃ yStar : E₂, g (fixedPointMap f hμ0 hμ1 hμ yStar) yStar = yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    {ε α β K₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβ2α3 : β ^ 2 ≤ α ^ 3) (hK₁ : 1 ≤ K₁) (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
    (hK₁_ge : max ((2 * (1 / 2 + (2 / 3) * ε) / ((1 - μ) * α)) ^
        (1 / (1 - (1 / 2 + (2 / 3) * ε))))
      ((2 * (3 / 4 + ε) / β) ^ (1 / (1 - (3 / 4 + ε)))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = x k ω +
      polyStepSize α K₁ (1 / 2 + (2 / 3) * ε) k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ (3 / 4 + ε) k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :
    let xStar := fixedPointMap f hμ0 hμ1 hμ
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
      ∫ ω, ‖g (xStar (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂, g (xStar yStar) yStar = yStar ∧
      Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xStar y) y = y}) atTop (𝓝 0) := by
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    theorem_main hμ0 hμ1 hμ hL hc₁ hh
      (isMainStepSize_optimal hε0 hε1 hα0 hα1 hβ0 hβ1 hβ2α3 hK₁)
      hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
      hvar hY_ne hK₁_ge
  refine ⟨⟨C₁, C₂, hC₁, hC₂, fun k ↦ ⟨rate_half_le_of_le hC₁.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_⟩⟩, hfast_ae, hy_ae, hdist_ae⟩
  simpa only [show 1 - (3 / 4 + ε) = 1 / 4 - ε by ring] using (hbd k).2

/-- Optimal-rate specialization of `theorem_main` with `a = 1 / 2 + (66 / 100) * ε` and
`b = 3 / 4 + ε` (`0 < ε < 1 / 4`), matching the step-size exponents stated in the paper's
application corollaries. -/
theorem theorem_main_optimal_66 {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    (hh : ∀ y₁ y₂, ‖g (fixedPointMap f hμ0 hμ1 hμ y₁) y₁ -
      g (fixedPointMap f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖)
    (hY_ne : ∃ yStar : E₂, g (fixedPointMap f hμ0 hμ1 hμ yStar) yStar = yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    {ε α β K₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβ2α3 : β ^ 2 ≤ α ^ 3) (hK₁ : 1 ≤ K₁) (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
    (hK₁_ge : max ((2 * (1 / 2 + (66 / 100) * ε) / ((1 - μ) * α)) ^
        (1 / (1 - (1 / 2 + (66 / 100) * ε))))
      ((2 * (3 / 4 + ε) / β) ^ (1 / (1 - (3 / 4 + ε)))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = x k ω +
      polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ (3 / 4 + ε) k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :
    let xStar := fixedPointMap f hμ0 hμ1 hμ
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
      ∫ ω, ‖g (xStar (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂, g (xStar yStar) yStar = yStar ∧
      Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xStar y) y = y}) atTop (𝓝 0) := by
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    theorem_main hμ0 hμ1 hμ hL hc₁ hh
      (isMainStepSize_optimal_66 hε0 hε1 hα0 hα1 hβ0 hβ1 hβ2α3 hK₁)
      hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
      hvar hY_ne hK₁_ge
  refine ⟨⟨C₁, C₂, hC₁, hC₂, fun k ↦ ⟨rate_half_le_of_le hC₁.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_⟩⟩, hfast_ae, hy_ae, hdist_ae⟩
  simpa only [show 1 - (3 / 4 + ε) = 1 / 4 - ε by ring] using (hbd k).2

end OptimalRates

/-! ### 5. Nontrivial Non-Vacuity Witness -/

section Witness

private noncomputable def mainFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def mainFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_mainFairCoinMeasure :
    IsProbabilityMeasure mainFairCoinMeasure where
  measure_univ := by
    simp [mainFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_mainFairCoinMeasure (φ : Bool → ℝ) :
    ∫ b, φ b ∂mainFairCoinMeasure = (1 / 2 : ℝ) * φ true + (1 / 2 : ℝ) * φ false := by
  rw [mainFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def mainRademacherNoise : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private noncomputable def mainWitnessSeq (α β K₁ a b : ℝ) : ℕ → Bool → ℝ × ℝ
  | 0, _ => (1, 1)
  | k + 1, ω =>
    let xy := mainWitnessSeq α β K₁ a b k ω
    let αk := polyStepSize α K₁ a k
    let βk := polyStepSize β K₁ b k
    (xy.1 + αk * (((1 / 2 : ℝ) * xy.1 + (1 / 4 : ℝ) * xy.2) - xy.1 + mainRademacherNoise k ω),
     xy.2 + βk * (((1 / 2 : ℝ) * xy.1 + (3 / 4 : ℝ) * xy.2) - xy.2 + mainRademacherNoise k ω))

/-- Non-vacuity witness for `theorem_main` and `theorem_main_optimal` on `E₁ = E₂ = ℝ` and the
fair-coin space over `Bool`: `f(x, y) = x / 2 + y / 4` (`1 / 2`-contractive in `x`, `x*(y) = y / 2`)
and `g(x, y) = x / 2 + 3 * y / 4` (`g(x*(y), y) = y`, genuinely non-expansive and non-contractive),
with nonzero Rademacher noise and optimal step-size exponents `a = 7 / 12`, `b = 7 / 8`
(`ε = 1 / 8`), verifying all finite-time bounds and almost-sure convergence jointly. -/
theorem exists_nontrivial_mainIter_convergent :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f g : ℝ → ℝ → ℝ) (M M' : ℕ → Bool → ℝ) (x y : ℕ → Bool → ℝ) (C₁ C₂ : ℝ),
      IsProbabilityMeasure P ∧ IsMartingaleDifference M ℱ P ∧ IsMartingaleDifference M' ℱ P ∧
      M ≠ 0 ∧ M' ≠ 0 ∧
      (∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖) ∧
      (∀ y, f ((1 / 2 : ℝ) * y) y = (1 / 2 : ℝ) * y) ∧
      x 0 true = 1 ∧ y 0 true = 1 ∧
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ k : ℕ, ∫ ω, ‖x k ω - (1 / 2 : ℝ) * y k ω‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
        ∫ ω, ‖g ((1 / 2 : ℝ) * y k ω) (y k ω) - y k ω‖ ^ 2 ∂P ≤
          C₂ / ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - (1 / 2 : ℝ) * y k ω‖) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∃ yStar : ℝ, Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar) := by
  let : IsProbabilityMeasure mainFairCoinMeasure := isProbabilityMeasure_mainFairCoinMeasure
  have hM_md :
      IsMartingaleDifference mainRademacherNoise mainFairCoinFiltration mainFairCoinMeasure := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change mainFairCoinMeasure[mainRademacherNoise 0 | ⊥] =ᵐ[mainFairCoinMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by
        rw [integral_mainFairCoinMeasure]; simp only [mainRademacherNoise, Pi.zero_apply]; norm_num
    | succ k => rw [show mainRademacherNoise (k + 1) = 0 by ext; rfl, condExp_zero]
  let f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  let g : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (3 / 4 : ℝ) * y
  have hμ : ∀ x₁ x₂ y : ℝ, ‖f x₁ y - f x₂ y‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    have hsub : f x₁ y - f x₂ y = (1 / 2 : ℝ) * (x₁ - x₂) := by dsimp [f]; ring
    rw [hsub, norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hL : ∀ x₁ x₂ y₁ y₂ : ℝ, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      (1 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := fun x₁ x₂ y₁ y₂ ↦ by
    have h1 : ‖f x₁ y₁ - f x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
      have hs : f x₁ y₁ - f x₂ y₂ = (1 / 2 : ℝ) * (x₁ - x₂) + (1 / 4 : ℝ) * (y₁ - y₂) := by
        dsimp [f]; ring
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul,
        show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num,
        show ‖(1 / 4 : ℝ)‖ = 1 / 4 by norm_num]
    have h2 : ‖g x₁ y₁ - g x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (3 / 4 : ℝ) * ‖y₁ - y₂‖ := by
      have hs : g x₁ y₁ - g x₂ y₂ = (1 / 2 : ℝ) * (x₁ - x₂) + (3 / 4 : ℝ) * (y₁ - y₂) := by
        dsimp [g]; ring
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul,
        show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num,
        show ‖(3 / 4 : ℝ)‖ = 3 / 4 by norm_num]
    linarith
  have hc₁ : ∀ x y : ℝ, ‖f x y‖ + ‖g x y‖ ≤ (1 : ℝ) * (1 + ‖x‖ + ‖y‖) := fun x y ↦ by
    have hf0 : f 0 0 = 0 := by norm_num [f]
    have hg0 : g 0 0 = 0 := by norm_num [g]
    have hl := hL x 0 y 0
    rw [hf0, hg0, sub_zero, sub_zero, sub_zero, sub_zero] at hl
    linarith [norm_nonneg x, norm_nonneg y]
  have hxStar_eq : ∀ y : ℝ, fixedPointMap f (by norm_num) (by norm_num) hμ y = (1 / 2 : ℝ) * y :=
    fun y ↦ (fixedPointMap_unique f (by norm_num) (by norm_num) hμ
      (show f ((1 / 2 : ℝ) * y) y = (1 / 2 : ℝ) * y by dsimp [f]; ring)).symm
  have hh : ∀ y₁ y₂ : ℝ, ‖g (fixedPointMap f (by norm_num) (by norm_num) hμ y₁) y₁ -
      g (fixedPointMap f (by norm_num) (by norm_num) hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    simp only [hxStar_eq, g]; ring_nf; exact le_rfl
  let K₁ : ℝ := (14 : ℝ) ^ 8
  let x : ℕ → Bool → ℝ := fun k ω ↦ (mainWitnessSeq (1 / 2) (1 / 8) K₁ (7 / 12) (7 / 8) k ω).1
  let y : ℕ → Bool → ℝ := fun k ω ↦ (mainWitnessSeq (1 / 2) (1 / 8) K₁ (7 / 12) (7 / 8) k ω).2
  have hM_var : ∀ k : ℕ, mainFairCoinMeasure[fun ω ↦
      ‖mainRademacherNoise k ω‖ ^ 2 + ‖mainRademacherNoise k ω‖ ^ 2 |
      mainFairCoinFiltration k] ≤ᵐ[mainFairCoinMeasure]
      fun ω ↦ (2 : ℝ) * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := fun k ↦ by
    have hpt : (fun ω ↦ ‖mainRademacherNoise k ω‖ ^ 2 + ‖mainRademacherNoise k ω‖ ^ 2) ≤
        fun _ ↦ (2 : ℝ) := fun ω ↦ by
      cases k with
      | zero => cases ω <;> norm_num [mainRademacherNoise]
      | succ _ => norm_num [mainRademacherNoise]
    filter_upwards [condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)]
      with ω hω
    rw [condExp_const (mainFairCoinFiltration.le k) (2 : ℝ)] at hω
    have h1 : 1 ≤ 1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2 := by
      linarith [sq_nonneg ‖x k ω‖, sq_nonneg ‖y k ω‖]
    linarith
  have hK₁_ge : max ((2 * (1 / 2 + (2 / 3) * (1 / 8 : ℝ)) / ((1 - 1 / 2) * (1 / 2))) ^
        (1 / (1 - (1 / 2 + (2 / 3) * (1 / 8 : ℝ)))))
      ((2 * (3 / 4 + (1 / 8 : ℝ)) / (1 / 8)) ^ (1 / (1 - (3 / 4 + (1 / 8 : ℝ))))) ≤ K₁ := by
    refine max_le ?_ ?_
    · have hexp1 : (1 : ℝ) / (1 - (1 / 2 + (2 / 3) * (1 / 8 : ℝ))) = (12 / 5 : ℝ) := by norm_num
      have hbase1 : 2 * (1 / 2 + (2 / 3) * (1 / 8 : ℝ)) / ((1 - 1 / 2) * (1 / 2)) = 14 / 3 := by
        norm_num
      rw [hbase1, hexp1]
      have hle : (14 / 3 : ℝ) ^ (12 / 5 : ℝ) ≤ (14 / 3 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hpow : (14 / 3 : ℝ) ^ (3 : ℝ) = (14 / 3 : ℝ) ^ (3 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (14 / 3 : ℝ) 3
      dsimp only [K₁]
      linarith [show (14 / 3 : ℝ) ^ (3 : ℕ) ≤ (14 : ℝ) ^ 8 by norm_num]
    · have hexp2 : (1 : ℝ) / (1 - (3 / 4 + (1 / 8 : ℝ))) = ((8 : ℕ) : ℝ) := by norm_num
      have hbase2 : 2 * (3 / 4 + (1 / 8 : ℝ)) / (1 / 8) = 14 := by norm_num
      rw [hbase2, hexp2, Real.rpow_natCast]
  have ha_eq : (1 / 2 : ℝ) + (2 / 3) * (1 / 8) = 7 / 12 := by norm_num
  have hb_eq : (3 / 4 : ℝ) + (1 / 8 : ℝ) = 7 / 8 := by norm_num
  have h14_eq : (1 / 4 : ℝ) - (1 / 8 : ℝ) = 1 / 8 := by norm_num
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hy_ae, _⟩ :=
    theorem_main_optimal (Ω := Bool) (E₁ := ℝ) (E₂ := ℝ) (P := mainFairCoinMeasure)
      (ℱ := mainFairCoinFiltration) (x := x) (y := y)
      (M := mainRademacherNoise) (M' := mainRademacherNoise)
      (ε := 1 / 8) (α := 1 / 2) (β := 1 / 8) (K₁ := K₁)
      (by norm_num) (by norm_num) hμ hL hc₁ hh ⟨0, by rw [hxStar_eq 0]; norm_num [g]⟩
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by dsimp [K₁]; norm_num) (by norm_num) hK₁_ge
      (stronglyMeasurable_const : StronglyMeasurable[mainFairCoinFiltration 0] (x 0))
      (memLp_const 1)
      (stronglyMeasurable_const : StronglyMeasurable[mainFairCoinFiltration 0] (y 0))
      (memLp_const 1)
      (fun k ω ↦ by simp only [x, y, mainWitnessSeq, ha_eq]; rfl)
      (fun k ω ↦ by simp only [x, y, mainWitnessSeq, hb_eq]; rfl)
      hM_md hM_md (fun _ ↦ MemLp.of_discrete) (fun _ ↦ MemLp.of_discrete) hM_var
  simp_rw [hxStar_eq, h14_eq] at hbd hfast_ae hy_ae
  refine ⟨mainFairCoinMeasure, mainFairCoinFiltration, f, g, mainRademacherNoise,
    mainRademacherNoise, x, y, C₁, C₂, isProbabilityMeasure_mainFairCoinMeasure, hM_md, hM_md,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [mainRademacherNoise] at h,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [mainRademacherNoise] at h,
    hμ, fun y ↦ by dsimp [f]; ring,
    rfl, rfl, hC₁, hC₂, hbd, hfast_ae, ?_⟩
  filter_upwards [hy_ae] with ω ⟨yStar, _, hlim⟩
  exact ⟨yStar, hlim⟩

end Witness

end Papers.arxiv_2501_10806
