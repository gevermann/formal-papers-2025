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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_02369.ZScoreFilter

/-!
# One-Step Ascent-Descent Analysis for ZSharp-SAM

Formalizes Section 3 (`contents/4-theoretical-analysis.tex`) and Appendix C
(`contents/appendix/a-convergence.tex`) of Vincent-Daniel Yun,
*Sharpness-Aware Minimization with Z-Score Gradient Filtering* (`arXiv:2505.02369v1`) under
standard Lean axioms:
- `zSharpAscentIterate`, `zSharpDescentIterate`: ascent/descent iterates `w_{t+1/2}`, `w_{t+1}`.
- `inner_grad_sub_ge_neg_mul_norm_sq`: Lemma 1 (`contents/4-theoretical-analysis.tex:15-22`,
  `contents/appendix/a-convergence.tex:20-48`).
- `integrable_norm_sq_of_orthogonal`, `integral_norm_sq_eq_add_variance`: Bochner
  second-moment decomposition `𝔼‖X‖² = 𝔼‖Y‖² + 𝔼‖X - Y‖²`.
- `expected_inner_grad_ascent_ge`: Lemma 2 (`contents/4-theoretical-analysis.tex:25-36`,
  `contents/appendix/a-convergence.tex:52-143`).
- `expected_loss_oneStep_exact`, `expected_loss_oneStep_descent`,
  `expected_loss_oneStep_descent_simplified`, `zSharp_layered_oneStep_descent`: Lemma 3
  (`contents/4-theoretical-analysis.tex:38-52`, `contents/appendix/a-convergence.tex:147-286`; see
  `README.md#formalization-notes` for `r ≤ η/16`).
-/

public section

namespace Papers.arxiv_2505_02369

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

/-! ### ZSharp-SAM ascent and descent iterates -/

/-- ZSharp-SAM ascent iterate `w_{t+1/2} = w_t + r • gFilt_t`. -/
@[expose] def zSharpAscentIterate {E : Type*} [AddCommGroup E] [Module ℝ E] (w_t gFilt_t : E)
    (r : ℝ) : E := w_t + r • gFilt_t
/-- Defining formula for `zSharpAscentIterate`. -/
lemma zSharpAscentIterate_def {E : Type*} [AddCommGroup E] [Module ℝ E] (w_t gFilt_t : E) (r : ℝ) :
    zSharpAscentIterate w_t gFilt_t r = w_t + r • gFilt_t := rfl
/-- ZSharp-SAM full ascent-descent iterate `w_{t+1} = (w_t + r • gFilt_t) - η • gDesc_t`. -/
@[expose] def zSharpDescentIterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w_t gFilt_t gDesc_t : E) (r η : ℝ) : E := (w_t + r • gFilt_t) - η • gDesc_t
/-- Defining formula for `zSharpDescentIterate`. -/
lemma zSharpDescentIterate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w_t gFilt_t gDesc_t : E) (r η : ℝ) :
    zSharpDescentIterate w_t gFilt_t gDesc_t r η = (w_t + r • gFilt_t) - η • gDesc_t := rfl
/-- Expresses `zSharpDescentIterate` as a descent step from `zSharpAscentIterate`. -/
lemma zSharpDescentIterate_eq_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w_t gFilt_t gDesc_t : E) (r η : ℝ) :
    zSharpDescentIterate w_t gFilt_t gDesc_t r η =
      zSharpAscentIterate w_t gFilt_t r - η • gDesc_t := rfl

/-! ### Smoothness inner-product bound (Lemma 1) -/

/-- For a `β`-smooth objective `L` with gradient `g`, `-(β * ‖u - v‖ ^ 2) ≤ ⟪g u - g v, u - v⟫`. -/
theorem inner_grad_sub_ge_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (u v : E) :
    -(β * ‖u - v‖ ^ 2) ≤ inner ℝ (g u - g v) (u - v) := by
  have hcs := real_inner_le_norm (g u - g v) (v - u)
  have hlip : ‖g u - g v‖ * ‖v - u‖ ≤ β * ‖u - v‖ ^ 2 := by
    calc ‖g u - g v‖ * ‖v - u‖ ≤ (β * ‖u - v‖) * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right (hL.lipschitz u v) (norm_nonneg _)
      _ = β * ‖u - v‖ ^ 2 := by rw [norm_sub_rev v u]; ring
  have hneg : inner ℝ (g u - g v) (v - u) = -inner ℝ (g u - g v) (u - v) := by
    rw [show v - u = -(u - v) by abel, inner_neg_right]
  linarith

/-! ### Bochner second-moment variance decomposition -/

private lemma norm_sq_eq_diff_add_two_inner_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    ‖x‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) y + ‖y‖ ^ 2 := by
  simpa only [sub_add_cancel] using norm_add_sq_real (x - y) y

/-- Integrability of `ω ↦ ‖X ω‖ ^ 2` from integrability of `‖Y ω‖ ^ 2`, `‖X ω - Y ω‖ ^ 2`, and
the cross inner product `⟪X ω - Y ω, Y ω⟫`. -/
theorem integrable_norm_sq_of_orthogonal {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {ℙ : Measure Ω} {X Y : Ω → E}
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ℙ) (hDiff : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) ℙ)
    (hCross : Integrable (fun ω ↦ inner ℝ (X ω - Y ω) (Y ω)) ℙ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ := by
  have heq : (fun ω ↦ ‖X ω‖ ^ 2) = fun ω ↦
      ‖X ω - Y ω‖ ^ 2 + 2 * inner ℝ (X ω - Y ω) (Y ω) + ‖Y ω‖ ^ 2 :=
    funext fun ω ↦ norm_sq_eq_diff_add_two_inner_add_norm_sq (X ω) (Y ω)
  rw [heq]; exact (hDiff.add (hCross.const_mul 2)).add hY

/-- Second-moment decomposition `∫ ω, ‖X ω‖ ^ 2 ∂ℙ = ∫ ω, ‖Y ω‖ ^ 2 ∂ℙ + ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂ℙ`
when the residual `X - Y` is orthogonal to `Y` in expectation. -/
theorem integral_norm_sq_eq_add_variance {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {ℙ : Measure Ω} {X Y : Ω → E}
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) ℙ) (hDiff : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) ℙ)
    (hCross : Integrable (fun ω ↦ inner ℝ (X ω - Y ω) (Y ω)) ℙ)
    (horth : ∫ ω, inner ℝ (X ω - Y ω) (Y ω) ∂ℙ = 0) :
    ∫ ω, ‖X ω‖ ^ 2 ∂ℙ = ∫ ω, ‖Y ω‖ ^ 2 ∂ℙ + ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂ℙ := by
  have heq : (fun ω ↦ ‖X ω‖ ^ 2) = fun ω ↦
      (‖X ω - Y ω‖ ^ 2 + 2 * inner ℝ (X ω - Y ω) (Y ω)) + ‖Y ω‖ ^ 2 :=
    funext fun ω ↦ norm_sq_eq_diff_add_two_inner_add_norm_sq (X ω) (Y ω)
  rw [heq, integral_add (f := fun ω ↦ ‖X ω - Y ω‖ ^ 2 + 2 * inner ℝ (X ω - Y ω) (Y ω))
      (g := fun ω ↦ ‖Y ω‖ ^ 2) (hDiff.add (hCross.const_mul 2)) hY,
    integral_add (f := fun ω ↦ ‖X ω - Y ω‖ ^ 2)
      (g := fun ω ↦ 2 * inner ℝ (X ω - Y ω) (Y ω)) hDiff (hCross.const_mul 2),
    integral_const_mul, horth]; ring

/-! ### Ascent gradient inner-product lower bound (Lemma 2) -/

private lemma norm_sq_grad_ascent_diff_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (w gFilt : E) (r : ℝ) :
    ‖g (w + r • gFilt) - g w‖ ^ 2 ≤ β ^ 2 * r ^ 2 * ‖gFilt‖ ^ 2 := by
  have h1 : ‖g (w + r • gFilt) - g w‖ ≤ β * (|r| * ‖gFilt‖) := by
    calc ‖g (w + r • gFilt) - g w‖ ≤ β * ‖(w + r • gFilt) - w‖ := hL.lipschitz _ _
      _ = β * (|r| * ‖gFilt‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc ‖g (w + r • gFilt) - g w‖ ^ 2 ≤ (β * (|r| * ‖gFilt‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = β ^ 2 * |r| ^ 2 * ‖gFilt‖ ^ 2 := by ring
    _ = β ^ 2 * r ^ 2 * ‖gFilt‖ ^ 2 := by rw [sq_abs]

private lemma inner_ascent_pointwise_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (w gFilt : E) (r : ℝ) :
    (1 / 2 : ℝ) * ‖g w‖ ^ 2 - (β ^ 2 * r ^ 2 / 2) * ‖gFilt‖ ^ 2 ≤
      inner ℝ (g (w + r • gFilt)) (g w) := by
  set Δ : E := g (w + r • gFilt) - g w
  have hsplit : inner ℝ (g (w + r • gFilt)) (g w) = ‖g w‖ ^ 2 + inner ℝ Δ (g w) := by
    rw [(sub_add_cancel (g (w + r • gFilt)) (g w)).symm, inner_add_left,
      real_inner_self_eq_norm_sq, add_comm]
  have hyoung : -((1 / 2 : ℝ) * ‖Δ‖ ^ 2 + (1 / 2 : ℝ) * ‖g w‖ ^ 2) ≤ inner ℝ Δ (g w) := by
    have hcs := real_inner_le_norm (-Δ) (g w); rw [inner_neg_left, norm_neg] at hcs
    have := sq_nonneg (‖Δ‖ - ‖g w‖); nlinarith
  have hΔ := norm_sq_grad_ascent_diff_le hL w gFilt r
  linarith

/-- Expected inner-product lower bound for the ascent step (Lemma 2):
`(1 / 2) * 𝔼‖g(w_t)‖² - (β² r² / 2) * 𝔼‖gFiltPop‖² - β² r² σ_Ω² / (2b) ≤`
`𝔼⟪g(w_t + r • gFilt_t), g(w_t)⟫`. -/
theorem expected_inner_grad_ascent_ge {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {ℙ : Measure Ω} {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (w_t gFilt_t gFiltPop : Ω → E) (r σ_Ω b : ℝ)
    (hint_gw : Integrable (fun ω ↦ ‖g (w_t ω)‖ ^ 2) ℙ)
    (hint_pop : Integrable (fun ω ↦ ‖gFiltPop ω‖ ^ 2) ℙ)
    (hint_diff : Integrable (fun ω ↦ ‖gFilt_t ω - gFiltPop ω‖ ^ 2) ℙ)
    (hint_cross : Integrable (fun ω ↦ inner ℝ (gFilt_t ω - gFiltPop ω) (gFiltPop ω)) ℙ)
    (hint_inner : Integrable (fun ω ↦ inner ℝ (g (w_t ω + r • gFilt_t ω)) (g (w_t ω))) ℙ)
    (horth : ∫ ω, inner ℝ (gFilt_t ω - gFiltPop ω) (gFiltPop ω) ∂ℙ = 0)
    (hvar : ∫ ω, ‖gFilt_t ω - gFiltPop ω‖ ^ 2 ∂ℙ ≤ σ_Ω ^ 2 / b) :
    (1 / 2 : ℝ) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ - (β ^ 2 * r ^ 2 / 2) * ∫ ω, ‖gFiltPop ω‖ ^ 2 ∂ℙ -
        β ^ 2 * r ^ 2 * σ_Ω ^ 2 / (2 * b) ≤
      ∫ ω, inner ℝ (g (w_t ω + r • gFilt_t ω)) (g (w_t ω)) ∂ℙ := by
  have hint_filt := integrable_norm_sq_of_orthogonal hint_pop hint_diff hint_cross
  have hdecomp := integral_norm_sq_eq_add_variance hint_pop hint_diff hint_cross horth
  have h1 := hint_gw.const_mul (1 / 2 : ℝ); have h2 := hint_filt.const_mul (β ^ 2 * r ^ 2 / 2)
  have hmono := integral_mono (h1.sub h2) hint_inner
    fun ω ↦ inner_ascent_pointwise_lower hL (w_t ω) (gFilt_t ω) r
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, hdecomp] at hmono
  have := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ β ^ 2 * r ^ 2 / 2)
  linarith [show (β ^ 2 * r ^ 2 / 2) * (σ_Ω ^ 2 / b) = β ^ 2 * r ^ 2 * σ_Ω ^ 2 / (2 * b) by ring]

/-! ### One-step ascent-descent bounds (Lemma 3) -/

private lemma norm_sq_grad_ascent_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} {L : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad β L g) (w gFilt : E) (r : ℝ) :
    (1 / 2 : ℝ) * ‖g w‖ ^ 2 - β ^ 2 * r ^ 2 * ‖gFilt‖ ^ 2 ≤ ‖g (w + r • gFilt)‖ ^ 2 := by
  have htri : ‖g w‖ ^ 2 ≤ 2 * ‖g (w + r • gFilt)‖ ^ 2 + 2 * ‖g (w + r • gFilt) - g w‖ ^ 2 := by
    have h1 : ‖g w‖ ≤ ‖g (w + r • gFilt)‖ + ‖g (w + r • gFilt) - g w‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (g (w + r • gFilt)) (g (w + r • gFilt) - g w)
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have := sq_nonneg (‖g (w + r • gFilt)‖ - ‖g (w + r • gFilt) - g w‖); nlinarith
  have hlip := norm_sq_grad_ascent_diff_le hL w gFilt r; linarith

private lemma coupled_stepsize_descent_coeff {β r η : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r)
    (hηβ : 4 * η * β ≤ 1) (hrη : r ≤ η / 16) :
    η / 8 ≤ η / 4 - r * (1 + β * r / 2) - η * β ^ 2 * r ^ 2 / 2 := by
  have hβr_le : β * r ≤ 1 / 64 := by have := mul_le_mul_of_nonneg_left hrη hβ; linarith
  have hβr2_le : β ^ 2 * r ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ (mul_nonneg hβ hr0) hβr_le 2
    nlinarith [show β ^ 2 * r ^ 2 = (β * r) ^ 2 by ring]
  nlinarith

section OneStepBounds

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {ℙ : Measure Ω} {β : ℝ} {L : E → ℝ} {g : E → E}
  (hL : TauCeti.HasLipschitzGrad β L g) (w_t gFilt_t gFiltPop gDesc_t : Ω → E) (r η σ_Ω b : ℝ)
  (hr0 : 0 ≤ r) (hη0 : 0 < η) (hηβ : 4 * η * β ≤ 1) (hrη : r ≤ η / 16)
  (hint_Lw : Integrable (fun ω ↦ L (w_t ω)) ℙ)
  (hint_Lhalf : Integrable (fun ω ↦ L (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)) ℙ)
  (hint_Lnext : Integrable (fun ω ↦ L (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η)) ℙ)
  (hint_gw : Integrable (fun ω ↦ ‖g (w_t ω)‖ ^ 2) ℙ)
  (hint_ghalf : Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)‖ ^ 2) ℙ)
  (hint_g_pop : Integrable (fun ω ↦ inner ℝ (g (w_t ω)) (gFiltPop ω)) ℙ)
  (hint_g_diff : Integrable (fun ω ↦ inner ℝ (g (w_t ω)) (gFilt_t ω - gFiltPop ω)) ℙ)
  (hint_pop_sq : Integrable (fun ω ↦ ‖gFiltPop ω‖ ^ 2) ℙ)
  (hint_diff_sq : Integrable (fun ω ↦ ‖gFilt_t ω - gFiltPop ω‖ ^ 2) ℙ)
  (hint_cross : Integrable (fun ω ↦ inner ℝ (gFilt_t ω - gFiltPop ω) (gFiltPop ω)) ℙ)
  (hint_desc_diff : Integrable
    (fun ω ↦ ‖gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)‖ ^ 2) ℙ)
  (hint_desc_cross : Integrable (fun ω ↦
    inner ℝ (gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r))
      (g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r))) ℙ)
  (horth_inner : ∫ ω, inner ℝ (g (w_t ω)) (gFilt_t ω - gFiltPop ω) ∂ℙ = 0)
  (horth_var : ∫ ω, inner ℝ (gFilt_t ω - gFiltPop ω) (gFiltPop ω) ∂ℙ = 0)
  (horth_desc : ∫ ω, inner ℝ (gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r))
    (g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)) ∂ℙ = 0)
  (hvar_filt : ∫ ω, ‖gFilt_t ω - gFiltPop ω‖ ^ 2 ∂ℙ ≤ σ_Ω ^ 2 / b)
  (hvar_desc : ∫ ω,
    ‖gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)‖ ^ 2 ∂ℙ ≤ σ_Ω ^ 2 / b)
  (hpop_le : ∀ ω, ‖gFiltPop ω‖ ≤ ‖g (w_t ω)‖)

include hint_gw hint_pop_sq hint_diff_sq hint_cross horth_var hvar_filt hpop_le in
private lemma integral_norm_sq_filt_le :
    ∫ ω, ‖gFilt_t ω‖ ^ 2 ∂ℙ ≤ ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + σ_Ω ^ 2 / b := by
  have hpop_sq_le : ∫ ω, ‖gFiltPop ω‖ ^ 2 ∂ℙ ≤ ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ :=
    integral_mono hint_pop_sq hint_gw fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hpop_le ω) 2
  rw [integral_norm_sq_eq_add_variance hint_pop_sq hint_diff_sq hint_cross horth_var]
  exact add_le_add hpop_sq_le hvar_filt

include hL gFiltPop hr0 hint_Lw hint_Lhalf hint_gw hint_g_pop hint_g_diff hint_pop_sq
  hint_diff_sq hint_cross horth_inner horth_var hvar_filt hpop_le in
private lemma ascent_step_expected_bound :
    ∫ ω, L (zSharpAscentIterate (w_t ω) (gFilt_t ω) r) ∂ℙ ≤
      ∫ ω, L (w_t ω) ∂ℙ + r * (1 + β * r / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ +
        (β * r ^ 2 / (2 * b)) * σ_Ω ^ 2 := by
  have hint_filt_sq := integrable_norm_sq_of_orthogonal hint_pop_sq hint_diff_sq hint_cross
  have hsplit_inner : (fun ω ↦ inner ℝ (g (w_t ω)) (gFilt_t ω)) =
      fun ω ↦ inner ℝ (g (w_t ω)) (gFilt_t ω - gFiltPop ω) + inner ℝ (g (w_t ω)) (gFiltPop ω) :=
    funext fun ω ↦ by rw [← inner_add_right, sub_add_cancel]
  have hint_g_filt : Integrable (fun ω ↦ inner ℝ (g (w_t ω)) (gFilt_t ω)) ℙ := by
    rw [hsplit_inner]; exact hint_g_diff.add hint_g_pop
  have hpt : ∀ ω, L (zSharpAscentIterate (w_t ω) (gFilt_t ω) r) ≤
      L (w_t ω) + r * inner ℝ (g (w_t ω)) (gFilt_t ω) + (β * r ^ 2 / 2) * ‖gFilt_t ω‖ ^ 2 := by
    intro ω; rw [zSharpAscentIterate_def]
    have hsm := hL.apply_le_add_inner_add_div_norm_sq (w_t ω) (w_t ω + r • gFilt_t ω)
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hr0] at hsm
    linarith [show β / 2 * (r * ‖gFilt_t ω‖) ^ 2 = (β * r ^ 2 / 2) * ‖gFilt_t ω‖ ^ 2 by ring]
  have hi1 := hint_Lw.add (hint_g_filt.const_mul r)
  have hi2 := hint_filt_sq.const_mul (β * r ^ 2 / 2)
  have hint_ineq := integral_mono hint_Lhalf (hi1.add hi2) hpt
  simp only [Pi.add_apply] at hint_ineq
  rw [integral_add (f := fun ω ↦ L (w_t ω) + r * inner ℝ (g (w_t ω)) (gFilt_t ω))
      (g := fun ω ↦ (β * r ^ 2 / 2) * ‖gFilt_t ω‖ ^ 2) hi1 hi2,
    integral_add (f := fun ω ↦ L (w_t ω)) (g := fun ω ↦ r * inner ℝ (g (w_t ω)) (gFilt_t ω))
      hint_Lw (hint_g_filt.const_mul r), integral_const_mul, integral_const_mul] at hint_ineq
  have hinner_eq : ∫ ω, inner ℝ (g (w_t ω)) (gFilt_t ω) ∂ℙ =
      ∫ ω, inner ℝ (g (w_t ω)) (gFiltPop ω) ∂ℙ := by
    rw [hsplit_inner, integral_add hint_g_diff hint_g_pop, horth_inner, zero_add]
  have hinner_le : ∫ ω, inner ℝ (g (w_t ω)) (gFiltPop ω) ∂ℙ ≤ ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ := by
    refine integral_mono hint_g_pop hint_gw fun ω ↦ ?_
    have := real_inner_le_norm (g (w_t ω)) (gFiltPop ω)
    have := mul_le_mul_of_nonneg_left (hpop_le ω) (norm_nonneg (g (w_t ω)))
    linarith [sq ‖g (w_t ω)‖]
  have hfilt_bound : (β * r ^ 2 / 2) * ∫ ω, ‖gFilt_t ω‖ ^ 2 ∂ℙ ≤
      (β * r ^ 2 / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + (β * r ^ 2 / (2 * b)) * σ_Ω ^ 2 := by
    have := mul_le_mul_of_nonneg_left (integral_norm_sq_filt_le w_t gFilt_t gFiltPop σ_Ω b
      hint_gw hint_pop_sq hint_diff_sq hint_cross horth_var hvar_filt hpop_le)
      (div_nonneg (mul_nonneg hL.nonneg (sq_nonneg r)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [show (β * r ^ 2 / 2) * (∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + σ_Ω ^ 2 / b) =
      (β * r ^ 2 / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + (β * r ^ 2 / (2 * b)) * σ_Ω ^ 2 by ring]
  have := mul_le_mul_of_nonneg_left (hinner_eq ▸ hinner_le) hr0
  linarith [show r * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + (β * r ^ 2 / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ =
    r * (1 + β * r / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ by ring]

include hL gFiltPop hη0 hηβ hint_Lhalf hint_Lnext hint_gw hint_ghalf hint_pop_sq hint_diff_sq
  hint_cross hint_desc_diff hint_desc_cross horth_var horth_desc hvar_filt hvar_desc hpop_le in
private lemma descent_step_expected_bound :
    ∫ ω, L (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η) ∂ℙ ≤
      ∫ ω, L (zSharpAscentIterate (w_t ω) (gFilt_t ω) r) ∂ℙ -
        (η / 4 - η * β ^ 2 * r ^ 2 / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ +
        ((η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b)) * σ_Ω ^ 2 := by
  set w_half : Ω → E := fun ω ↦ zSharpAscentIterate (w_t ω) (gFilt_t ω) r
  have hint_desc_sq := integrable_norm_sq_of_orthogonal hint_ghalf hint_desc_diff hint_desc_cross
  have hsplit_desc : (fun ω ↦ inner ℝ (g (w_half ω)) (gDesc_t ω)) =
      fun ω ↦ inner ℝ (gDesc_t ω - g (w_half ω)) (g (w_half ω)) + ‖g (w_half ω)‖ ^ 2 :=
    funext fun ω ↦ by rw [real_inner_comm (gDesc_t ω), ← real_inner_self_eq_norm_sq,
      ← inner_add_left, sub_add_cancel]
  have hint_g_desc : Integrable (fun ω ↦ inner ℝ (g (w_half ω)) (gDesc_t ω)) ℙ := by
    rw [hsplit_desc]; exact hint_desc_cross.add hint_ghalf
  have hpt : ∀ ω, L (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η) ≤
      L (w_half ω) - η * inner ℝ (g (w_half ω)) (gDesc_t ω) +
        (η ^ 2 * β / 2) * ‖gDesc_t ω‖ ^ 2 := by
    intro ω; have hsm := hL.apply_le_add_inner_add_div_norm_sq (w_half ω)
      (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η)
    have hdiff : zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η - w_half ω =
        -(η • gDesc_t ω) := by simp only [w_half, zSharpDescentIterate_eq_sub]; abel
    rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη0.le] at hsm
    linarith [show β / 2 * (η * ‖gDesc_t ω‖) ^ 2 = (η ^ 2 * β / 2) * ‖gDesc_t ω‖ ^ 2 by ring]
  have hi1 := hint_Lhalf.sub (hint_g_desc.const_mul η)
  have hi2 := hint_desc_sq.const_mul (η ^ 2 * β / 2)
  have hint_ineq := integral_mono hint_Lnext (hi1.add hi2) hpt
  simp only [Pi.add_apply, Pi.sub_apply] at hint_ineq
  rw [integral_add (f := fun ω ↦ L (w_half ω) - η * inner ℝ (g (w_half ω)) (gDesc_t ω))
      (g := fun ω ↦ (η ^ 2 * β / 2) * ‖gDesc_t ω‖ ^ 2) hi1 hi2,
    integral_sub hint_Lhalf (hint_g_desc.const_mul η), integral_const_mul,
    integral_const_mul] at hint_ineq
  have hdesc_inner_eq : ∫ ω, inner ℝ (g (w_half ω)) (gDesc_t ω) ∂ℙ =
      ∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ := by
    rw [hsplit_desc, integral_add hint_desc_cross hint_ghalf, horth_desc, zero_add]
  have hdesc_sq_bound : (η ^ 2 * β / 2) * ∫ ω, ‖gDesc_t ω‖ ^ 2 ∂ℙ ≤
      (η ^ 2 * β / 2) * ∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ + (η ^ 2 * β / (2 * b)) * σ_Ω ^ 2 := by
    rw [integral_norm_sq_eq_add_variance hint_ghalf hint_desc_diff hint_desc_cross horth_desc]
    have := mul_le_mul_of_nonneg_left (add_le_add_left hvar_desc (∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ))
      (div_nonneg (mul_nonneg (sq_nonneg η) hL.nonneg) (by norm_num : (0 : ℝ) ≤ 2))
    linarith [show (η ^ 2 * β / 2) * (∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ + σ_Ω ^ 2 / b) =
      (η ^ 2 * β / 2) * ∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ + (η ^ 2 * β / (2 * b)) * σ_Ω ^ 2 by ring]
  have hghalf_drop : -(η - η ^ 2 * β / 2) * ∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ ≤
      -(η / 2) * ∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ := by
    have : η / 2 ≤ η - η ^ 2 * β / 2 := by nlinarith
    nlinarith [integral_nonneg (μ := ℙ) fun ω ↦ sq_nonneg ‖g (w_half ω)‖]
  have hint_filt_sq := integrable_norm_sq_of_orthogonal hint_pop_sq hint_diff_sq hint_cross
  have hf1 := hint_gw.const_mul (1 / 2 : ℝ); have hf2 := hint_filt_sq.const_mul (β ^ 2 * r ^ 2)
  have hghalf_lower := integral_mono (hf1.sub hf2) hint_ghalf
    fun ω ↦ norm_sq_grad_ascent_lower hL (w_t ω) (gFilt_t ω) r
  simp only [Pi.sub_apply] at hghalf_lower
  rw [integral_sub hf1 hf2, integral_const_mul, integral_const_mul] at hghalf_lower
  have hfilt_le := mul_le_mul_of_nonneg_left (integral_norm_sq_filt_le w_t gFilt_t gFiltPop σ_Ω b
    hint_gw hint_pop_sq hint_diff_sq hint_cross horth_var hvar_filt hpop_le)
    (by positivity : 0 ≤ β ^ 2 * r ^ 2)
  have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ -
      β ^ 2 * r ^ 2 * (∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + σ_Ω ^ 2 / b) ≤
      ∫ ω, ‖g (w_half ω)‖ ^ 2 ∂ℙ by linarith) (div_nonneg hη0.le (by norm_num : (0 : ℝ) ≤ 2))
  rw [hdesc_inner_eq] at hint_ineq
  linarith [show (η / 2) * ((1 / 2 : ℝ) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ -
      β ^ 2 * r ^ 2 * (∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ + σ_Ω ^ 2 / b)) =
    (η / 4 - η * β ^ 2 * r ^ 2 / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ -
      (η * β ^ 2 * r ^ 2 / (2 * b)) * σ_Ω ^ 2 by ring,
    show ((η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b)) * σ_Ω ^ 2 =
      (η * β ^ 2 * r ^ 2 / (2 * b)) * σ_Ω ^ 2 + (η ^ 2 * β / (2 * b)) * σ_Ω ^ 2 by ring]

include hL gFiltPop hr0 hη0 hηβ hint_Lw hint_Lhalf hint_Lnext hint_gw hint_ghalf hint_g_pop
  hint_g_diff hint_pop_sq hint_diff_sq hint_cross hint_desc_diff hint_desc_cross horth_inner
  horth_var horth_desc hvar_filt hvar_desc hpop_le in
/-- Exact one-step expected objective inequality for ZSharp-SAM combining smoothness at both
the ascent step `w_{t+1/2} = w_t + r • gFilt_t` and the descent step
`w_{t+1} = w_{t+1/2} - η • gDesc_t`. -/
theorem expected_loss_oneStep_exact :
    ∫ ω, L (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η) ∂ℙ ≤
      ∫ ω, L (w_t ω) ∂ℙ -
        (η / 4 - r * (1 + β * r / 2) - η * β ^ 2 * r ^ 2 / 2) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ +
        ((β * r ^ 2 + η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b)) * σ_Ω ^ 2 := by
  have hasc := ascent_step_expected_bound hL w_t gFilt_t gFiltPop r σ_Ω b hr0 hint_Lw hint_Lhalf
    hint_gw hint_g_pop hint_g_diff hint_pop_sq hint_diff_sq hint_cross horth_inner horth_var
    hvar_filt hpop_le
  have hdesc := descent_step_expected_bound hL w_t gFilt_t gFiltPop gDesc_t r η σ_Ω b hη0 hηβ
    hint_Lhalf hint_Lnext hint_gw hint_ghalf hint_pop_sq hint_diff_sq hint_cross hint_desc_diff
    hint_desc_cross horth_var horth_desc hvar_filt hvar_desc hpop_le
  linarith [show ((β * r ^ 2 + η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b)) * σ_Ω ^ 2 =
    (β * r ^ 2 / (2 * b)) * σ_Ω ^ 2 + ((η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b)) * σ_Ω ^ 2
    by ring]

section Coupled
include hL gFiltPop hr0 hη0 hηβ hrη hint_Lw hint_Lhalf hint_Lnext hint_gw hint_ghalf hint_g_pop
  hint_g_diff hint_pop_sq hint_diff_sq hint_cross hint_desc_diff hint_desc_cross horth_inner
  horth_var horth_desc hvar_filt hvar_desc hpop_le
/-- Sharp coupled-stepsize one-step expected descent inequality (Lemma 3): under `4 * η * β ≤ 1`
and the coupled ascent radius `r ≤ η / 16` (which automatically yields `β ^ 2 * r ^ 2 ≤ 1 / 4`),
the expected descent coefficient is at least `η / 8`. -/
theorem expected_loss_oneStep_descent :
    ∫ ω, L (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η) ∂ℙ ≤
      ∫ ω, L (w_t ω) ∂ℙ - (η / 8) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ +
        ((β * r ^ 2 + η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b)) * σ_Ω ^ 2 := by
  have hexact := expected_loss_oneStep_exact hL w_t gFilt_t gFiltPop gDesc_t r η σ_Ω b hr0 hη0 hηβ
    hint_Lw hint_Lhalf hint_Lnext hint_gw hint_ghalf hint_g_pop hint_g_diff hint_pop_sq
    hint_diff_sq hint_cross hint_desc_diff hint_desc_cross horth_inner horth_var horth_desc
    hvar_filt hvar_desc hpop_le
  have hcoeff := coupled_stepsize_descent_coeff hL.nonneg hr0 hηβ hrη
  nlinarith [integral_nonneg (μ := ℙ) fun ω ↦ sq_nonneg ‖g (w_t ω)‖]

/-- Simplified coupled-stepsize one-step expected descent bound combining `β * r ^ 2 ≤ η ^ 2 * β`
into `(η * β ^ 2 * r ^ 2 / (2 * b)) * σ_Ω ^ 2 + (η ^ 2 * β / b) * σ_Ω ^ 2`. -/
theorem expected_loss_oneStep_descent_simplified (hb : 0 < b) :
    ∫ ω, L (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η) ∂ℙ ≤
      ∫ ω, L (w_t ω) ∂ℙ - (η / 8) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ +
        (η * β ^ 2 * r ^ 2 / (2 * b)) * σ_Ω ^ 2 + (η ^ 2 * β / b) * σ_Ω ^ 2 := by
  have hdesc := expected_loss_oneStep_descent hL w_t gFilt_t gFiltPop gDesc_t r η σ_Ω b hr0 hη0
    hηβ hrη hint_Lw hint_Lhalf hint_Lnext hint_gw hint_ghalf hint_g_pop hint_g_diff hint_pop_sq
    hint_diff_sq hint_cross hint_desc_diff hint_desc_cross horth_inner horth_var horth_desc
    hvar_filt hvar_desc hpop_le
  have hβr2 : β * r ^ 2 ≤ η ^ 2 * β := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 (show r ≤ η by linarith) 2) hL.nonneg
    linarith [show β * η ^ 2 = η ^ 2 * β by ring]
  have hcoeff : (β * r ^ 2 + η * β ^ 2 * r ^ 2 + η ^ 2 * β) / (2 * b) ≤
      η * β ^ 2 * r ^ 2 / (2 * b) + η ^ 2 * β / b := by
    rw [div_le_iff₀ (by positivity)]
    have := (by field_simp [hb.ne'] : (η * β ^ 2 * r ^ 2 / (2 * b) + η ^ 2 * β / b) * (2 * b) =
      η * β ^ 2 * r ^ 2 + 2 * (η ^ 2 * β)); linarith
  nlinarith [sq_nonneg σ_Ω]
end Coupled
end OneStepBounds

/-- Layered ZSharp-SAM specialization of the coupled-stepsize one-step expected descent bound on
`LayeredEuclidean L d`, discharging `‖zScoreFilter (g (w_t ω)) qp‖ ≤ ‖g (w_t ω)‖` via
`norm_zScoreFilter_le`. -/
theorem zSharp_layered_oneStep_descent {L : ℕ} {d : Fin L → ℕ}
    [Nonempty (Σ ℓ : Fin L, Fin (d ℓ))] {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {β : ℝ} {f : LayeredEuclidean L d → ℝ} {g : LayeredEuclidean L d → LayeredEuclidean L d}
    (hf : TauCeti.HasLipschitzGrad β f g) (w_t gFilt_t gDesc_t : Ω → LayeredEuclidean L d)
    (qp r η σ_Ω b : ℝ) (hr0 : 0 ≤ r) (hη0 : 0 < η) (hηβ : 4 * η * β ≤ 1) (hrη : r ≤ η / 16)
    (hb : 0 < b) (hint_fw : Integrable (fun ω ↦ f (w_t ω)) ℙ)
    (hint_fhalf : Integrable (fun ω ↦ f (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)) ℙ)
    (hint_fnext : Integrable
      (fun ω ↦ f (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η)) ℙ)
    (hint_gw : Integrable (fun ω ↦ ‖g (w_t ω)‖ ^ 2) ℙ)
    (hint_ghalf : Integrable (fun ω ↦ ‖g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)‖ ^ 2) ℙ)
    (hint_g_pop : Integrable (fun ω ↦ inner ℝ (g (w_t ω)) (zScoreFilter (g (w_t ω)) qp)) ℙ)
    (hint_g_diff : Integrable
      (fun ω ↦ inner ℝ (g (w_t ω)) (gFilt_t ω - zScoreFilter (g (w_t ω)) qp)) ℙ)
    (hint_pop_sq : Integrable (fun ω ↦ ‖zScoreFilter (g (w_t ω)) qp‖ ^ 2) ℙ)
    (hint_diff_sq : Integrable (fun ω ↦ ‖gFilt_t ω - zScoreFilter (g (w_t ω)) qp‖ ^ 2) ℙ)
    (hint_cross : Integrable
      (fun ω ↦ inner ℝ (gFilt_t ω - zScoreFilter (g (w_t ω)) qp) (zScoreFilter (g (w_t ω)) qp)) ℙ)
    (hint_desc_diff : Integrable
      (fun ω ↦ ‖gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)‖ ^ 2) ℙ)
    (hint_desc_cross : Integrable (fun ω ↦
      inner ℝ (gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r))
        (g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r))) ℙ)
    (horth_inner : ∫ ω, inner ℝ (g (w_t ω)) (gFilt_t ω - zScoreFilter (g (w_t ω)) qp) ∂ℙ = 0)
    (horth_var : ∫ ω, inner ℝ (gFilt_t ω - zScoreFilter (g (w_t ω)) qp)
      (zScoreFilter (g (w_t ω)) qp) ∂ℙ = 0)
    (horth_desc : ∫ ω, inner ℝ (gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r))
      (g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)) ∂ℙ = 0)
    (hvar_filt : ∫ ω, ‖gFilt_t ω - zScoreFilter (g (w_t ω)) qp‖ ^ 2 ∂ℙ ≤ σ_Ω ^ 2 / b)
    (hvar_desc : ∫ ω,
      ‖gDesc_t ω - g (zSharpAscentIterate (w_t ω) (gFilt_t ω) r)‖ ^ 2 ∂ℙ ≤ σ_Ω ^ 2 / b) :
    ∫ ω, f (zSharpDescentIterate (w_t ω) (gFilt_t ω) (gDesc_t ω) r η) ∂ℙ ≤
      ∫ ω, f (w_t ω) ∂ℙ - (η / 8) * ∫ ω, ‖g (w_t ω)‖ ^ 2 ∂ℙ +
        (η * β ^ 2 * r ^ 2 / (2 * b)) * σ_Ω ^ 2 + (η ^ 2 * β / b) * σ_Ω ^ 2 := by
  convert expected_loss_oneStep_descent_simplified hf w_t gFilt_t
    (fun ω ↦ zScoreFilter (g (w_t ω)) qp) gDesc_t r η σ_Ω b hr0 hη0 hηβ hrη hint_fw hint_fhalf
    hint_fnext hint_gw hint_ghalf hint_g_pop hint_g_diff hint_pop_sq hint_diff_sq hint_cross
    hint_desc_diff hint_desc_cross horth_inner horth_var horth_desc hvar_filt hvar_desc
    (fun ω ↦ norm_zScoreFilter_le (g (w_t ω)) qp) hb

end
end Papers.arxiv_2505_02369
