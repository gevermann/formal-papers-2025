module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent-Daniel Yun, "Sharpness-Aware
   Minimization with Z-Score Gradient Filtering", arXiv:2505.02369 (v1),
   https://arxiv.org/abs/2505.02369. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_02369/README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2505_02369.OneStepAnalysis

/-!
# Convergence Guarantees for ZSharp-SAM

Formalizes Theorem 1 and Corollary 1 from Section 4
(`contents/4-theoretical-analysis.tex:54-83`) and Appendix A
(`contents/appendix/a-convergence.tex:292-419`) of Vincent-Daniel Yun, *Sharpness-Aware
Minimization with Z-Score Gradient Filtering* (`arXiv:2505.02369v1`), together with their
layered Euclidean specializations and an explicit non-degenerate joint witness under standard Lean
axioms:
- `ergodic_grad_norm_sq_bound`: ergodic `O(1 / (T * η))` stationary-point convergence rate for
  constant step size `η` and coupled ascent radius `r ≤ η / 16`.
- `summable_step_mul_expected_grad_norm_sq`: summability of `∑ t, η t * 𝔼‖∇L(w_t)‖²` under
  square-summable step sizes and lower-bounded loss (`\label{corollary}`, Part 1).
- `liminf_expected_grad_norm_sq_eq_zero`: `liminf_{t → ∞} 𝔼‖∇L(w_t)‖² = 0` when additionally
  `∑ t, η t = ∞` (`\label{corollary}`, Part 2).
- `zSharp_layered_ergodic_bound`, `zSharp_layered_liminf_grad_sq_eq_zero`, and
  `exists_nontrivial_zSharp_layered_witness`: layered ZSharp-SAM specializations and joint
  satisfiability witness on `LayeredEuclidean 2 ![2, 2]`.
-/

public section

namespace Papers.arxiv_2505_02369

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

/-! ### Telescoping sum of per-step expected gradient norms -/

private lemma sum_range_step_grad_norm_sq_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (w gFilt gFiltPop gDesc : ℕ → Ω → E)
    (η r : ℕ → ℝ) (σ_Ω b : ℝ) (T : ℕ)
    (hη0 : ∀ t, 0 < η t) (hηβ : ∀ t, 4 * η t * β ≤ 1) (hr0 : ∀ t, 0 ≤ r t)
    (hrη : ∀ t, r t ≤ η t / 16) (hb : 0 < b)
    (hstep : ∀ t ω, w (t + 1) ω = zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) (r t) (η t))
    (hint_Lw : ∀ t, Integrable (fun ω ↦ L (w t ω)) μ)
    (hint_Lhalf : ∀ t, Integrable (fun ω ↦ L (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) μ)
    (hint_gw : ∀ t, Integrable (fun ω ↦ ‖g (w t ω)‖ ^ 2) μ)
    (hint_ghalf : ∀ t,
      Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_g_pop : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFiltPop t ω)) μ)
    (hint_g_diff : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω)) μ)
    (hint_pop_sq : ∀ t, Integrable (fun ω ↦ ‖gFiltPop t ω‖ ^ 2) μ)
    (hint_diff_sq : ∀ t, Integrable (fun ω ↦ ‖gFilt t ω - gFiltPop t ω‖ ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦ inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω)) μ)
    (hint_desc_diff : ∀ t, Integrable
      (fun ω ↦ ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_desc_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
        (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))) μ)
    (horth_inner : ∀ t, ∫ ω, inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω) ∂μ = 0)
    (horth_var : ∀ t, ∫ ω, inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω) ∂μ = 0)
    (horth_desc : ∀ t, ∫ ω, inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
      (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) ∂μ = 0)
    (hvar_filt : ∀ t, ∫ ω, ‖gFilt t ω - gFiltPop t ω‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∀ t, ∫ ω,
      ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hpop_le : ∀ t ω, ‖gFiltPop t ω‖ ≤ ‖g (w t ω)‖) :
    ∑ t ∈ Finset.range T, η t * ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ ≤
      8 * (∫ ω, L (w 0 ω) ∂μ - ∫ ω, L (w T ω) ∂μ) +
        (4 * β ^ 2 * σ_Ω ^ 2 / b) * ∑ t ∈ Finset.range T, η t * (r t) ^ 2 +
        (8 * β * σ_Ω ^ 2 / b) * ∑ t ∈ Finset.range T, (η t) ^ 2 := by
  have hterm : ∀ t ∈ Finset.range T,
      η t * ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ ≤
        8 * (∫ ω, L (w t ω) ∂μ - ∫ ω, L (w (t + 1) ω) ∂μ) +
          (4 * β ^ 2 * σ_Ω ^ 2 / b) * (η t * (r t) ^ 2) +
          (8 * β * σ_Ω ^ 2 / b) * (η t) ^ 2 := by
    intro t _
    have hint_next : Integrable
        (fun ω ↦ L (zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) (r t) (η t))) μ := by
      simpa only [hstep] using hint_Lw (t + 1)
    have h1 := expected_loss_oneStep_descent_simplified hL (w t) (gFilt t) (gFiltPop t) (gDesc t)
      (r t) (η t) σ_Ω b (hr0 t) (hη0 t) (hηβ t) (hrη t) (hint_Lw t) (hint_Lhalf t) hint_next
      (hint_gw t) (hint_ghalf t) (hint_g_pop t) (hint_g_diff t) (hint_pop_sq t) (hint_diff_sq t)
      (hint_cross t) (hint_desc_diff t) (hint_desc_cross t) (horth_inner t) (horth_var t)
      (horth_desc t) (hvar_filt t) (hvar_desc t) (hpop_le t) hb
    have hstep_eq : ∫ ω, L (w (t + 1) ω) ∂μ =
        ∫ ω, L (zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) (r t) (η t)) ∂μ := by
      simp only [hstep]
    have h1' : ∫ ω, L (w (t + 1) ω) ∂μ ≤
        ∫ ω, L (w t ω) ∂μ - (η t / 8) * ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ +
          (η t * β ^ 2 * (r t) ^ 2 / (2 * b)) * σ_Ω ^ 2 + ((η t) ^ 2 * β / b) * σ_Ω ^ 2 := by
      linarith
    have halg : 8 * ((η t * β ^ 2 * (r t) ^ 2 / (2 * b)) * σ_Ω ^ 2 +
          ((η t) ^ 2 * β / b) * σ_Ω ^ 2) =
        (4 * β ^ 2 * σ_Ω ^ 2 / b) * (η t * (r t) ^ 2) +
          (8 * β * σ_Ω ^ 2 / b) * (η t) ^ 2 := by field_simp [hb.ne']; ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ ∫ ω, L (w t ω) ∂μ) T] at hsum

/-! ### Theorem 1: Ergodic stationary-point convergence rate -/

/-- Ergodic `O(1 / (T * η))` stationary-point convergence rate for ZSharp-SAM (`\label{theorem5}`;
`contents/4-theoretical-analysis.tex:54-68`, `contents/appendix/a-convergence.tex:292-357`) under
constant step size `η` and coupled ascent radius `r ≤ η / 16`. -/
theorem ergodic_grad_norm_sq_bound {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (w gFilt gFiltPop gDesc : ℕ → Ω → E)
    (r η σ_Ω b : ℝ) (T : ℕ)
    (hr0 : 0 ≤ r) (hη0 : 0 < η) (hηβ : 4 * η * β ≤ 1) (hrη : r ≤ η / 16) (hb : 0 < b) (hT : 0 < T)
    (hstep : ∀ t ω, w (t + 1) ω = zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) r η)
    (hint_Lw : ∀ t, Integrable (fun ω ↦ L (w t ω)) μ)
    (hint_Lhalf : ∀ t, Integrable (fun ω ↦ L (zSharpAscentIterate (w t ω) (gFilt t ω) r)) μ)
    (hint_gw : ∀ t, Integrable (fun ω ↦ ‖g (w t ω)‖ ^ 2) μ)
    (hint_ghalf : ∀ t, Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w t ω) (gFilt t ω) r)‖ ^ 2) μ)
    (hint_g_pop : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFiltPop t ω)) μ)
    (hint_g_diff : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω)) μ)
    (hint_pop_sq : ∀ t, Integrable (fun ω ↦ ‖gFiltPop t ω‖ ^ 2) μ)
    (hint_diff_sq : ∀ t, Integrable (fun ω ↦ ‖gFilt t ω - gFiltPop t ω‖ ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦ inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω)) μ)
    (hint_desc_diff : ∀ t, Integrable
      (fun ω ↦ ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r)‖ ^ 2) μ)
    (hint_desc_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r))
        (g (zSharpAscentIterate (w t ω) (gFilt t ω) r))) μ)
    (horth_inner : ∀ t, ∫ ω, inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω) ∂μ = 0)
    (horth_var : ∀ t, ∫ ω, inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω) ∂μ = 0)
    (horth_desc : ∀ t, ∫ ω, inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r))
      (g (zSharpAscentIterate (w t ω) (gFilt t ω) r)) ∂μ = 0)
    (hvar_filt : ∀ t, ∫ ω, ‖gFilt t ω - gFiltPop t ω‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∀ t, ∫ ω,
      ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r)‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hpop_le : ∀ t ω, ‖gFiltPop t ω‖ ≤ ‖g (w t ω)‖) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ ≤
      (8 / ((T : ℝ) * η)) * (∫ ω, L (w 0 ω) ∂μ - ∫ ω, L (w T ω) ∂μ) +
        (4 * β ^ 2 * r ^ 2 / b) * σ_Ω ^ 2 + (8 * η * β / b) * σ_Ω ^ 2 := by
  have hsum := sum_range_step_grad_norm_sq_le hL w gFilt gFiltPop gDesc (fun _ ↦ η) (fun _ ↦ r)
    σ_Ω b T (fun _ ↦ hη0) (fun _ ↦ hηβ) (fun _ ↦ hr0) (fun _ ↦ hrη) hb hstep hint_Lw hint_Lhalf
    hint_gw hint_ghalf hint_g_pop hint_g_diff hint_pop_sq hint_diff_sq hint_cross hint_desc_diff
    hint_desc_cross horth_inner horth_var horth_desc hvar_filt hvar_desc hpop_le
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / ((T : ℝ) * η))
  have hlhs : (1 / ((T : ℝ) * η)) * (η * ∑ t ∈ Finset.range T, ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ := by
    field_simp [hT_pos.ne', hη0.ne']
  have hrhs : (1 / ((T : ℝ) * η)) *
      (8 * (∫ ω, L (w 0 ω) ∂μ - ∫ ω, L (w T ω) ∂μ) +
        (4 * β ^ 2 * σ_Ω ^ 2 / b) * ((T : ℝ) * (η * r ^ 2)) +
        (8 * β * σ_Ω ^ 2 / b) * ((T : ℝ) * η ^ 2)) =
      (8 / ((T : ℝ) * η)) * (∫ ω, L (w 0 ω) ∂μ - ∫ ω, L (w T ω) ∂μ) +
        (4 * β ^ 2 * r ^ 2 / b) * σ_Ω ^ 2 + (8 * η * β / b) * σ_Ω ^ 2 := by
    field_simp [hT_pos.ne', hη0.ne', hb.ne']
  linarith

/-! ### Corollary 1: Convergence with diminishing step sizes -/

/-- Summability of `∑ t, η t * 𝔼‖∇L(w_t)‖²` for ZSharp-SAM with diminishing step sizes and
lower-bounded objective (`\label{corollary}`, Part 1; `contents/4-theoretical-analysis.tex:70-81`,
`contents/appendix/a-convergence.tex:360-413`). -/
theorem summable_step_mul_expected_grad_norm_sq {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℝ} {L : E → ℝ} {g : E → E} (hL : TauCeti.HasLipschitzGrad β L g)
    (w gFilt gFiltPop gDesc : ℕ → Ω → E) (η r : ℕ → ℝ) (σ_Ω b L_inf : ℝ)
    (hL_inf : ∀ x, L_inf ≤ L x)
    (hη0 : ∀ t, 0 < η t) (hηβ : ∀ t, 4 * η t * β ≤ 1) (hr0 : ∀ t, 0 ≤ r t)
    (hrη : ∀ t, r t ≤ η t / 16) (hb : 0 < b)
    (hsum_η2 : Summable (fun t ↦ (η t) ^ 2)) (hsum_ηr2 : Summable (fun t ↦ η t * (r t) ^ 2))
    (hstep : ∀ t ω, w (t + 1) ω = zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) (r t) (η t))
    (hint_Lw : ∀ t, Integrable (fun ω ↦ L (w t ω)) μ)
    (hint_Lhalf : ∀ t, Integrable (fun ω ↦ L (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) μ)
    (hint_gw : ∀ t, Integrable (fun ω ↦ ‖g (w t ω)‖ ^ 2) μ)
    (hint_ghalf : ∀ t,
      Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_g_pop : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFiltPop t ω)) μ)
    (hint_g_diff : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω)) μ)
    (hint_pop_sq : ∀ t, Integrable (fun ω ↦ ‖gFiltPop t ω‖ ^ 2) μ)
    (hint_diff_sq : ∀ t, Integrable (fun ω ↦ ‖gFilt t ω - gFiltPop t ω‖ ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦ inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω)) μ)
    (hint_desc_diff : ∀ t, Integrable
      (fun ω ↦ ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_desc_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
        (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))) μ)
    (horth_inner : ∀ t, ∫ ω, inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω) ∂μ = 0)
    (horth_var : ∀ t, ∫ ω, inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω) ∂μ = 0)
    (horth_desc : ∀ t, ∫ ω, inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
      (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) ∂μ = 0)
    (hvar_filt : ∀ t, ∫ ω, ‖gFilt t ω - gFiltPop t ω‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∀ t, ∫ ω,
      ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hpop_le : ∀ t ω, ‖gFiltPop t ω‖ ≤ ‖g (w t ω)‖) :
    Summable (fun t ↦ η t * ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ) := by
  refine summable_of_sum_range_le
    (fun t ↦ mul_nonneg (hη0 t).le (integral_nonneg fun ω ↦ sq_nonneg _))
    (c := 8 * (∫ ω, L (w 0 ω) ∂μ - L_inf) +
      (4 * β ^ 2 * σ_Ω ^ 2 / b) * ∑' t, η t * (r t) ^ 2 +
      (8 * β * σ_Ω ^ 2 / b) * ∑' t, (η t) ^ 2) fun T ↦ ?_
  have hsum := sum_range_step_grad_norm_sq_le hL w gFilt gFiltPop gDesc η r σ_Ω b T
    hη0 hηβ hr0 hrη hb hstep hint_Lw hint_Lhalf hint_gw hint_ghalf hint_g_pop hint_g_diff
    hint_pop_sq hint_diff_sq hint_cross hint_desc_diff hint_desc_cross horth_inner horth_var
    horth_desc hvar_filt hvar_desc hpop_le
  have hL_lower : L_inf ≤ ∫ ω, L (w T ω) ∂μ := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const L_inf) (hint_Lw T) fun ω ↦ hL_inf (w T ω)
  have htsum_r : ∑ t ∈ Finset.range T, η t * (r t) ^ 2 ≤ ∑' t, η t * (r t) ^ 2 :=
    hsum_ηr2.sum_le_tsum (Finset.range T) fun t _ ↦ mul_nonneg (hη0 t).le (sq_nonneg (r t))
  have htsum_η : ∑ t ∈ Finset.range T, (η t) ^ 2 ≤ ∑' t, (η t) ^ 2 :=
    hsum_η2.sum_le_tsum (Finset.range T) fun t _ ↦ sq_nonneg (η t)
  have hc1 : 0 ≤ 4 * β ^ 2 * σ_Ω ^ 2 / b := by have := hL.nonneg; positivity
  have hc2 : 0 ≤ 8 * β * σ_Ω ^ 2 / b := by have := hL.nonneg; positivity
  have hm1 := mul_le_mul_of_nonneg_left htsum_r hc1
  have hm2 := mul_le_mul_of_nonneg_left htsum_η hc2
  linarith

/-- Stationary-point `liminf` convergence `liminf_{t → ∞} 𝔼‖∇L(w_t)‖² = 0` for ZSharp-SAM
under diminishing step sizes with `∑ t, η t = ∞` (`\label{corollary}`, Part 2;
`contents/4-theoretical-analysis.tex:70-81`, `contents/appendix/a-convergence.tex:414-419`). -/
theorem liminf_expected_grad_norm_sq_eq_zero {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℝ} {L : E → ℝ} {g : E → E} (hL : TauCeti.HasLipschitzGrad β L g)
    (w gFilt gFiltPop gDesc : ℕ → Ω → E) (η r : ℕ → ℝ) (σ_Ω b L_inf : ℝ)
    (hL_inf : ∀ x, L_inf ≤ L x)
    (hη0 : ∀ t, 0 < η t) (hηβ : ∀ t, 4 * η t * β ≤ 1) (hr0 : ∀ t, 0 ≤ r t)
    (hrη : ∀ t, r t ≤ η t / 16) (hb : 0 < b) (hnot_sum_η : ¬ Summable η)
    (hsum_η2 : Summable (fun t ↦ (η t) ^ 2)) (hsum_ηr2 : Summable (fun t ↦ η t * (r t) ^ 2))
    (hstep : ∀ t ω, w (t + 1) ω = zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) (r t) (η t))
    (hint_Lw : ∀ t, Integrable (fun ω ↦ L (w t ω)) μ)
    (hint_Lhalf : ∀ t, Integrable (fun ω ↦ L (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) μ)
    (hint_gw : ∀ t, Integrable (fun ω ↦ ‖g (w t ω)‖ ^ 2) μ)
    (hint_ghalf : ∀ t,
      Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_g_pop : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFiltPop t ω)) μ)
    (hint_g_diff : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω)) μ)
    (hint_pop_sq : ∀ t, Integrable (fun ω ↦ ‖gFiltPop t ω‖ ^ 2) μ)
    (hint_diff_sq : ∀ t, Integrable (fun ω ↦ ‖gFilt t ω - gFiltPop t ω‖ ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦ inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω)) μ)
    (hint_desc_diff : ∀ t, Integrable
      (fun ω ↦ ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_desc_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
        (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))) μ)
    (horth_inner : ∀ t, ∫ ω, inner ℝ (g (w t ω)) (gFilt t ω - gFiltPop t ω) ∂μ = 0)
    (horth_var : ∀ t, ∫ ω, inner ℝ (gFilt t ω - gFiltPop t ω) (gFiltPop t ω) ∂μ = 0)
    (horth_desc : ∀ t, ∫ ω, inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
      (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) ∂μ = 0)
    (hvar_filt : ∀ t, ∫ ω, ‖gFilt t ω - gFiltPop t ω‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∀ t, ∫ ω,
      ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hpop_le : ∀ t ω, ‖gFiltPop t ω‖ ≤ ‖g (w t ω)‖) :
    Filter.liminf (fun t ↦ ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ) Filter.atTop = 0 := by
  have hsum := summable_step_mul_expected_grad_norm_sq hL w gFilt gFiltPop gDesc η r σ_Ω b L_inf
    hL_inf hη0 hηβ hr0 hrη hb hsum_η2 hsum_ηr2 hstep hint_Lw hint_Lhalf hint_gw hint_ghalf
    hint_g_pop hint_g_diff hint_pop_sq hint_diff_sq hint_cross hint_desc_diff hint_desc_cross
    horth_inner horth_var horth_desc hvar_filt hvar_desc hpop_le
  set a : ℕ → ℝ := fun t ↦ ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ
  have ha_nonneg : ∀ t, 0 ≤ a t := fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hbnd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall ha_nonneg)⟩
  have hlim_nonneg : 0 ≤ Filter.liminf a Filter.atTop := by
    by_cases hcobdd : BddAbove {x : ℝ | ∀ᶠ t in Filter.atTop, x ≤ a t}
    · exact Filter.le_liminf_of_le hcobdd (Filter.Eventually.of_forall ha_nonneg)
    · exact (Real.sSup_of_not_bddAbove hcobdd).ge
  refine le_antisymm ?_ hlim_nonneg
  by_contra! hlim_pos
  set ε : ℝ := Filter.liminf a Filter.atTop / 2
  have hε_pos : 0 < ε := half_pos hlim_pos
  have hev := Filter.eventually_lt_of_lt_liminf (half_lt_self hlim_pos) hbnd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hsum_scaled : Summable (fun k ↦ ε * η (k + N)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hε_pos.le (hη0 (k + N)).le) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hsum)
    have hmul := mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)).le (hη0 (k + N)).le
    simpa only [ε, a, mul_comm] using hmul
  have hsum_η_tail : Summable (fun k ↦ η (k + N)) := by
    have hmul := hsum_scaled.mul_left ε⁻¹
    have heq : (fun k ↦ ε⁻¹ * (ε * η (k + N))) = fun k ↦ η (k + N) :=
      funext fun k ↦ inv_mul_cancel_left₀ hε_pos.ne' (η (k + N))
    rwa [heq] at hmul
  exact hnot_sum_η ((summable_nat_add_iff N).mp hsum_η_tail)

/-! ### Layered ZSharp-SAM convergence and joint non-vacuity witness -/

/-- Layered ZSharp-SAM ergodic convergence rate on `LayeredEuclidean L d`, discharging the
population filtered gradient contraction via `norm_zScoreFilter_le`. -/
theorem zSharp_layered_ergodic_bound {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : ℝ} {f : LayeredEuclidean L d → ℝ} {g : LayeredEuclidean L d → LayeredEuclidean L d}
    (hf : TauCeti.HasLipschitzGrad β f g) (w gFilt gDesc : ℕ → Ω → LayeredEuclidean L d)
    (qp r η σ_Ω b : ℝ) (T : ℕ)
    (hr0 : 0 ≤ r) (hη0 : 0 < η) (hηβ : 4 * η * β ≤ 1) (hrη : r ≤ η / 16) (hb : 0 < b) (hT : 0 < T)
    (hstep : ∀ t ω, w (t + 1) ω = zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) r η)
    (hint_fw : ∀ t, Integrable (fun ω ↦ f (w t ω)) μ)
    (hint_fhalf : ∀ t, Integrable (fun ω ↦ f (zSharpAscentIterate (w t ω) (gFilt t ω) r)) μ)
    (hint_gw : ∀ t, Integrable (fun ω ↦ ‖g (w t ω)‖ ^ 2) μ)
    (hint_ghalf : ∀ t, Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w t ω) (gFilt t ω) r)‖ ^ 2) μ)
    (hint_g_pop : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (zScoreFilter (g (w t ω)) qp)) μ)
    (hint_g_diff : ∀ t,
      Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFilt t ω - zScoreFilter (g (w t ω)) qp)) μ)
    (hint_pop_sq : ∀ t, Integrable (fun ω ↦ ‖zScoreFilter (g (w t ω)) qp‖ ^ 2) μ)
    (hint_diff_sq : ∀ t, Integrable (fun ω ↦ ‖gFilt t ω - zScoreFilter (g (w t ω)) qp‖ ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gFilt t ω - zScoreFilter (g (w t ω)) qp) (zScoreFilter (g (w t ω)) qp)) μ)
    (hint_desc_diff : ∀ t, Integrable
      (fun ω ↦ ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r)‖ ^ 2) μ)
    (hint_desc_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r))
        (g (zSharpAscentIterate (w t ω) (gFilt t ω) r))) μ)
    (horth_inner : ∀ t,
      ∫ ω, inner ℝ (g (w t ω)) (gFilt t ω - zScoreFilter (g (w t ω)) qp) ∂μ = 0)
    (horth_var : ∀ t, ∫ ω,
      inner ℝ (gFilt t ω - zScoreFilter (g (w t ω)) qp) (zScoreFilter (g (w t ω)) qp) ∂μ = 0)
    (horth_desc : ∀ t, ∫ ω, inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r))
      (g (zSharpAscentIterate (w t ω) (gFilt t ω) r)) ∂μ = 0)
    (hvar_filt : ∀ t, ∫ ω, ‖gFilt t ω - zScoreFilter (g (w t ω)) qp‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∀ t, ∫ ω,
      ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) r)‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ ≤
      (8 / ((T : ℝ) * η)) * (∫ ω, f (w 0 ω) ∂μ - ∫ ω, f (w T ω) ∂μ) +
        (4 * β ^ 2 * r ^ 2 / b) * σ_Ω ^ 2 + (8 * η * β / b) * σ_Ω ^ 2 :=
  ergodic_grad_norm_sq_bound hf w gFilt (fun t ω ↦ zScoreFilter (g (w t ω)) qp) gDesc
    r η σ_Ω b T hr0 hη0 hηβ hrη hb hT hstep hint_fw hint_fhalf hint_gw hint_ghalf hint_g_pop
    hint_g_diff hint_pop_sq hint_diff_sq hint_cross hint_desc_diff hint_desc_cross horth_inner
    horth_var horth_desc hvar_filt hvar_desc fun t ω ↦ norm_zScoreFilter_le (g (w t ω)) qp

/-- Layered ZSharp-SAM stationary-point `liminf` convergence on `LayeredEuclidean L d`,
discharging the population filtered gradient contraction via `norm_zScoreFilter_le`. -/
theorem zSharp_layered_liminf_grad_sq_eq_zero {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : ℝ} {f : LayeredEuclidean L d → ℝ}
    {g : LayeredEuclidean L d → LayeredEuclidean L d} (hf : TauCeti.HasLipschitzGrad β f g)
    (w gFilt gDesc : ℕ → Ω → LayeredEuclidean L d) (qp : ℝ) (η r : ℕ → ℝ) (σ_Ω b f_inf : ℝ)
    (hf_inf : ∀ x, f_inf ≤ f x)
    (hη0 : ∀ t, 0 < η t) (hηβ : ∀ t, 4 * η t * β ≤ 1) (hr0 : ∀ t, 0 ≤ r t)
    (hrη : ∀ t, r t ≤ η t / 16) (hb : 0 < b) (hnot_sum_η : ¬ Summable η)
    (hsum_η2 : Summable (fun t ↦ (η t) ^ 2)) (hsum_ηr2 : Summable (fun t ↦ η t * (r t) ^ 2))
    (hstep : ∀ t ω, w (t + 1) ω = zSharpDescentIterate (w t ω) (gFilt t ω) (gDesc t ω) (r t) (η t))
    (hint_fw : ∀ t, Integrable (fun ω ↦ f (w t ω)) μ)
    (hint_fhalf : ∀ t, Integrable (fun ω ↦ f (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) μ)
    (hint_gw : ∀ t, Integrable (fun ω ↦ ‖g (w t ω)‖ ^ 2) μ)
    (hint_ghalf : ∀ t,
      Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_g_pop : ∀ t, Integrable (fun ω ↦ inner ℝ (g (w t ω)) (zScoreFilter (g (w t ω)) qp)) μ)
    (hint_g_diff : ∀ t,
      Integrable (fun ω ↦ inner ℝ (g (w t ω)) (gFilt t ω - zScoreFilter (g (w t ω)) qp)) μ)
    (hint_pop_sq : ∀ t, Integrable (fun ω ↦ ‖zScoreFilter (g (w t ω)) qp‖ ^ 2) μ)
    (hint_diff_sq : ∀ t, Integrable (fun ω ↦ ‖gFilt t ω - zScoreFilter (g (w t ω)) qp‖ ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gFilt t ω - zScoreFilter (g (w t ω)) qp) (zScoreFilter (g (w t ω)) qp)) μ)
    (hint_desc_diff : ∀ t, Integrable
      (fun ω ↦ ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2) μ)
    (hint_desc_cross : ∀ t, Integrable (fun ω ↦
      inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
        (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))) μ)
    (horth_inner : ∀ t,
      ∫ ω, inner ℝ (g (w t ω)) (gFilt t ω - zScoreFilter (g (w t ω)) qp) ∂μ = 0)
    (horth_var : ∀ t, ∫ ω,
      inner ℝ (gFilt t ω - zScoreFilter (g (w t ω)) qp) (zScoreFilter (g (w t ω)) qp) ∂μ = 0)
    (horth_desc : ∀ t, ∫ ω, inner ℝ (gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t)))
      (g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))) ∂μ = 0)
    (hvar_filt : ∀ t, ∫ ω, ‖gFilt t ω - zScoreFilter (g (w t ω)) qp‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∀ t, ∫ ω,
      ‖gDesc t ω - g (zSharpAscentIterate (w t ω) (gFilt t ω) (r t))‖ ^ 2 ∂μ ≤ σ_Ω ^ 2 / b) :
    Filter.liminf (fun t ↦ ∫ ω, ‖g (w t ω)‖ ^ 2 ∂μ) Filter.atTop = 0 :=
  liminf_expected_grad_norm_sq_eq_zero hf w gFilt (fun t ω ↦ zScoreFilter (g (w t ω)) qp) gDesc
    η r σ_Ω b f_inf hf_inf hη0 hηβ hr0 hrη hb hnot_sum_η hsum_η2 hsum_ηr2 hstep hint_fw
    hint_fhalf hint_gw hint_ghalf hint_g_pop hint_g_diff hint_pop_sq hint_diff_sq hint_cross
    hint_desc_diff hint_desc_cross horth_inner horth_var horth_desc hvar_filt hvar_desc
    fun t ω ↦ norm_zScoreFilter_le (g (w t ω)) qp

private def witnessStepSize (t : ℕ) : ℝ := 1 / (4 * ((t : ℝ) + 1))

private def witnessAscentRadius (t : ℕ) : ℝ := witnessStepSize t / 16

private def witnessIterateSeq : ℕ → LayeredEuclidean 2 ![2, 2]
  | 0 => WithLp.toLp 2 (fun _ ↦ 1)
  | t + 1 =>
      have : Nonempty (Σ ℓ : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) ℓ)) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
      let wt := witnessIterateSeq t
      let gFilt := zScoreFilter (id wt) (95 / 100)
      let gDesc := id (zSharpAscentIterate wt gFilt (witnessAscentRadius t))
      zSharpDescentIterate wt gFilt gDesc (witnessAscentRadius t) (witnessStepSize t)

private lemma not_summable_witnessStepSize : ¬ Summable witnessStepSize := by
  intro hsum
  have hshift : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) := by
    have heq : (fun t : ℕ ↦ 4 * witnessStepSize t) = fun t : ℕ ↦ 1 / ((t : ℝ) + 1) := by
      ext t; rw [witnessStepSize]; have ht : (t : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ht]
    simpa only [heq] using hsum.mul_left 4
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using hshift))

private lemma summable_witnessStepSize_sq : Summable (fun t ↦ (witnessStepSize t) ^ 2) := by
  have hshift : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have heq : (fun t ↦ (witnessStepSize t) ^ 2) =
      fun t : ℕ ↦ (1 / 16 : ℝ) * (1 / ((t : ℝ) + 1) ^ 2) := by
    ext t; rw [witnessStepSize]; have ht : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ht]; ring
  rw [heq]; exact hshift.mul_left (1 / 16)

private lemma summable_witnessStepSize_mul_radius_sq :
    Summable (fun t ↦ witnessStepSize t * (witnessAscentRadius t) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun t ↦ by simp only [witnessStepSize, witnessAscentRadius]
                                              positivity) (fun t ↦ ?_) summable_witnessStepSize_sq
  have hη_pos : 0 < witnessStepSize t := by simp only [witnessStepSize]; positivity
  have hη_le : witnessStepSize t ≤ 1 := by
    simp only [witnessStepSize]
    have ht : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [div_le_one (by positivity)]; linarith
  simp only [witnessAscentRadius]
  nlinarith [sq_nonneg (witnessStepSize t)]

/-- Joint non-vacuity witness for `zSharp_layered_liminf_grad_sq_eq_zero`: on the non-degenerate
2-layer Euclidean space `LayeredEuclidean 2 ![2, 2]` with quadratic loss `w ↦ ‖w‖ ^ 2 / 2`,
uniform probability measure on `Bool`, diminishing step sizes `η t = 1 / (4 * (t + 1))`, and
ascent radii `r t = η t / 16`, all hypotheses of `zSharp_layered_liminf_grad_sq_eq_zero` hold
simultaneously from a nonzero initialization and `liminf_{t → ∞} 𝔼‖∇f(w_t)‖² = 0`. -/
theorem exists_nontrivial_zSharp_layered_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (w : ℕ → Bool → LayeredEuclidean 2 ![2, 2]),
      w 0 true ≠ 0 ∧
      Filter.liminf (fun t ↦ ∫ ω, ‖id (w t ω)‖ ^ 2 ∂μ) Filter.atTop = 0 := by
  have : Nonempty (Σ ℓ : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) ℓ)) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
  let μ : Measure Bool := ProbabilityTheory.uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ :=
    ⟨ProbabilityTheory.uniformOn_self (Set.toFinite _) Set.univ_nonempty⟩
  let w : ℕ → Bool → LayeredEuclidean 2 ![2, 2] := fun t _ ↦ witnessIterateSeq t
  let gFilt : ℕ → Bool → LayeredEuclidean 2 ![2, 2] :=
    fun t _ ↦ zScoreFilter (id (witnessIterateSeq t)) (95 / 100)
  let gDesc : ℕ → Bool → LayeredEuclidean 2 ![2, 2] :=
    fun t _ ↦ id (zSharpAscentIterate (witnessIterateSeq t)
      (zScoreFilter (id (witnessIterateSeq t)) (95 / 100)) (witnessAscentRadius t))
  have hint_const : ∀ {c : ℝ}, Integrable (fun _ : Bool ↦ c) μ := fun {_} ↦ integrable_const _
  refine ⟨μ, hprob, w, ?_, ?_⟩
  · intro h0
    have hc := congr_arg (fun v : LayeredEuclidean 2 ![2, 2] ↦ v ⟨0, ⟨0, by decide⟩⟩) h0
    simp [w, witnessIterateSeq] at hc
  · refine zSharp_layered_liminf_grad_sq_eq_zero
      (f := fun x : LayeredEuclidean 2 ![2, 2] ↦ ‖x‖ ^ 2 / 2) (g := id)
      TauCeti.hasLipschitzGrad_half_norm_sq w gFilt gDesc (95 / 100)
      witnessStepSize witnessAscentRadius 0 1 0
      (fun x ↦ by positivity)
      (fun t ↦ by simp only [witnessStepSize]; positivity)
      (fun t ↦ by
        simp only [witnessStepSize]
        have ht : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
        rw [mul_one_div, mul_one, div_le_one (by positivity)]; linarith)
      (fun t ↦ by simp only [witnessAscentRadius, witnessStepSize]; positivity)
      (fun _ ↦ le_rfl) zero_lt_one
      not_summable_witnessStepSize summable_witnessStepSize_sq
      summable_witnessStepSize_mul_radius_sq (fun _ _ ↦ rfl)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ ↦ by simp [w, gFilt]) (fun _ ↦ by simp [w, gFilt])
      (fun _ ↦ by simp [w, gFilt, gDesc]) (fun _ ↦ by simp [w, gFilt])
      (fun _ ↦ by simp [w, gFilt, gDesc])
    all_goals intro _; dsimp only [w, gFilt, gDesc]; exact hint_const

end

end Papers.arxiv_2505_02369
