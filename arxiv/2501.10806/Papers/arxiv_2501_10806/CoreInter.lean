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

public import Papers.arxiv_2501_10806.CoreAdapted

/-!
# Conditional and Expectation Intermediate Recursive Bounds for Two-Time-Scale SA

Conditional-expectation and unconditional expectation intermediate coupled recursions for
`‖x_k - xHat(y_k)‖^2` and `‖y_k - yStar‖^2` along the unified unprojected/projected
two-time-scale iteration.

## Main declarations

* `Papers.arxiv_2501_10806.condExp_twoTimeScale_inter_bounds`
* `Papers.arxiv_2501_10806.integral_twoTimeScale_inter_bounds`

## Source correspondence

* `\label{lemma:inter}` and `\label{app:projected-proof}` (lines 951–963) in
  `article_arXiv.tex`.

## Formalization Notes

* The ratio threshold `β / α ≤ (1 - μ) / (2 * L^2)` is stated division-free as
  `2 * L ^ 2 * β ≤ (1 - μ) * α`, avoiding `x / 0 = 0` when `L = 0`.
* In `\label{app:projected-proof}` (line 955), the source omits `ζ₂` on `4 * (1 + c₁)` in
  `Γ_{1,p}`; we multiply the full linear-growth coefficient by `ζ₂`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma nonneg_of_linear_growth {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {c₁ : ℝ}
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖)) : 0 ≤ c₁ := by
  have h0 := hc₁ 0 0
  simp only [norm_zero, add_zero, mul_one] at h0
  linarith [norm_nonneg (f 0 0), norm_nonneg (g 0 0)]

/-! ### 5. Conditional and Unconditional Intermediate Bounds -/

section IntermediateBoundsHelpers

private lemma two_mul_le_weighted_sq {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    2 * a * b ≤ θ * a ^ 2 + (1 / θ) * b ^ 2 := by
  have h1 : 0 ≤ (Real.sqrt θ * a - (1 / Real.sqrt θ) * b) ^ 2 := sq_nonneg _
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  have hprod : Real.sqrt θ * (1 / Real.sqrt θ) = 1 := by
    rw [mul_one_div, div_self (Real.sqrt_pos.mpr hθ).ne']
  have hexp : (Real.sqrt θ * a - (1 / Real.sqrt θ) * b) ^ 2 =
      Real.sqrt θ ^ 2 * a ^ 2 - 2 * (Real.sqrt θ * (1 / Real.sqrt θ)) * (a * b) +
        ((1 / Real.sqrt θ) ^ 2) * b ^ 2 := by ring
  rw [hexp, div_pow, one_pow, hsq, hprod] at h1
  linarith

private lemma two_mul_inner_le_weighted_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {θ : ℝ} (hθ : 0 < θ) (u v : E) :
    2 * ⟪u, v⟫_ℝ ≤ θ * ‖u‖ ^ 2 + (1 / θ) * ‖v‖ ^ 2 := by
  have hcs : 2 * ⟪u, v⟫_ℝ ≤ 2 * ‖u‖ * ‖v‖ := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (real_inner_le_norm u v) zero_le_two
  exact hcs.trans (two_mul_le_weighted_sq hθ ‖u‖ ‖v‖)

/-- Adaptedness and `L²(P)` membership of `ω ↦ f (x k ω) (y k ω)` and `ω ↦ g (x k ω) (y k ω)`
under joint Lipschitzness and linear growth. -/
lemma fg_mem_adapted_memLp {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L c₁ : ℝ}
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hx_adp : StronglyAdapted ℱ x) (hy_adp : StronglyAdapted ℱ y)
    (hx_L2 : ∀ k, MemLp (x k) 2 P) (hy_L2 : ∀ k, MemLp (y k) 2 P) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ f (x k ω) (y k ω)) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ g (x k ω) (y k ω)) ∧
      MemLp (fun ω ↦ f (x k ω) (y k ω)) 2 P ∧
      MemLp (fun ω ↦ g (x k ω) (y k ω)) 2 P := by
  obtain ⟨hf_cont, hg_cont⟩ := continuous_prod_of_joint_lipschitz hL
  have hfm := hf_cont.comp_stronglyMeasurable ((hx_adp k).prodMk (hy_adp k))
  have hgm := hg_cont.comp_stronglyMeasurable ((hx_adp k).prodMk (hy_adp k))
  refine ⟨hfm, hgm, memLp_two_of_norm_le_linear (C₁ := c₁) (C₂ := 0) (hx_L2 k) (hy_L2 k)
      (hfm.mono (ℱ.le k)).aestronglyMeasurable (fun ω ↦ by
        rw [add_zero]; linarith [hc₁ (x k ω) (y k ω), norm_nonneg (g (x k ω) (y k ω))]),
    memLp_two_of_norm_le_linear (C₁ := c₁) (C₂ := 0) (hx_L2 k) (hy_L2 k)
      (hgm.mono (ℱ.le k)).aestronglyMeasurable fun ω ↦ by
        rw [add_zero]; linarith [hc₁ (x k ω) (y k ω), norm_nonneg (f (x k ω) (y k ω))]⟩

section InterShared

variable {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
  {P_X : E₁ → E₁} {X : Set E₁}
  (hP_mem : ∀ z, P_X z ∈ X)
  (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0)
  {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
  (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
  (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
    L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
  (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
  {xHat : E₂ → E₁} (hxHat : ∀ y, P_X (f (xHat y) y) = xHat y)
  {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
  {α β a b K₁ : ℝ} (hstep : IsMainStepSize α β a b K₁)
  (hx_adp : StronglyAdapted ℱ x) (hy_adp : StronglyAdapted ℱ y)
  (hx_L2 : ∀ k, MemLp (x k) 2 P) (hy_L2 : ∀ k, MemLp (y k) 2 P)
  (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
    polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
  (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
  (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
    fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))

include hP_mem hP_inner hμ1 hμ hL hc₁ hxHat hstep hx_adp hy_adp hx_L2 hy_L2 hy_rec hM_L2
  hM'_L2 hvar

private lemma condExp_fast_inter_bound [CompleteSpace E₁]
    (hP_idem : ∀ z ∈ X, P_X z = z) (hμ0 : 0 ≤ μ)
    (hx_rec : ∀ k ω, x (k + 1) ω = P_X (x k ω +
      polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω)))
    (hM_md : IsMartingaleDifference M ℱ P) (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) (yStar : E₂) :
    ∃ Γ₁ > 0, ∀ k : ℕ,
      P[fun ω ↦ ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦
        (1 - (1 - μ) * polyStepSize α K₁ a k) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          Γ₁ * polyStepSize α K₁ a k ^ 2 *
            (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) := by
  have hc₁0 := nonneg_of_linear_growth hc₁
  have hc₂0 := nonneg_of_condExp_var_le hvar
  have hP_lip := lipschitz_of_inner_proj hP_mem hP_inner
  obtain ⟨hxHat_mem, _⟩ := norm_xHat_sub_le_and_mem hP_mem hP_inner hμ1 hμ hL hxHat
  obtain ⟨ζ₁, hζ₁, htech_a⟩ := condExp_norm_fixedPoint_succ_sub_sq_le hP_mem hP_inner hμ1 hμ hL
    hc₁ hxHat hx_adp hy_adp hx_L2 hy_L2 hy_rec hM_L2 hM'_L2 hvar
  obtain ⟨ζ₂, hζ₂, htech_b⟩ :=
    one_add_norm_sq_add_norm_sq_le hP_mem hP_inner hμ1 hμ hL hxHat yStar
  set μ' : ℝ := 1 - μ
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ1
  have hμ'_le1 : μ' ≤ 1 := by dsimp [μ']; linarith
  set L₀ : ℝ := max L 0 / μ'
  set Γ₁ : ℝ := (6 * (c₁ + 1) ^ 2 + 2 * c₂ + 2 * L₀ ^ 2 * ζ₁ + L₀ ^ 2 * ζ₁ / μ') * ζ₂
  have hΓ₁_pos : 0 < Γ₁ := by
    have h6 : 0 < 6 * (c₁ + 1) ^ 2 := by positivity
    have hL₀_nn : 0 ≤ L₀ := div_nonneg (le_max_right _ _) hμ'_pos.le
    have hrest : 0 ≤ 2 * c₂ + 2 * L₀ ^ 2 * ζ₁ + L₀ ^ 2 * ζ₁ / μ' := by positivity
    exact mul_pos (by linarith) hζ₂
  refine ⟨Γ₁, hΓ₁_pos, fun k ↦ ?_⟩
  set αk := polyStepSize α K₁ a k
  set βk := polyStepSize β K₁ b k
  have hαk_pos := hstep.alpha_seq_pos k
  have hμα_pos : 0 < μ' * αk := mul_pos hμ'_pos hαk_pos
  have hμα_le_half : μ' * αk ≤ 1 / 2 :=
    (mul_le_mul hμ'_le1 (hstep.alpha_seq_le_half k) hαk_pos.le zero_le_one).trans_eq (one_mul _)
  obtain ⟨hfm, _, hf_L2, _⟩ := fg_mem_adapted_memLp hL hc₁ hx_adp hy_adp hx_L2 hy_L2 k
  obtain ⟨hxHat_k_meas, hxHat_k_L2⟩ :=
    xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k
  obtain ⟨_, hxHat_succ_L2⟩ :=
    xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 (k + 1)
  let z : Ω → E₁ := fun ω ↦ x k ω + αk • (f (x k ω) (y k ω) - x k ω)
  have hz_meas : StronglyMeasurable[ℱ k] z := (hx_adp k).add ((hfm.sub (hx_adp k)).const_smul αk)
  have hz_L2 : MemLp z 2 P := (hx_L2 k).add ((hf_L2.sub (hx_L2 k)).const_smul αk)
  have hz_diff_meas : StronglyMeasurable[ℱ k] (fun ω ↦ z ω - xHat (y k ω)) :=
    hz_meas.sub hxHat_k_meas
  have hz_diff_L2 : MemLp (fun ω ↦ z ω - xHat (y k ω)) 2 P := hz_L2.sub hxHat_k_L2
  have hlhs_int : Integrable (fun ω ↦ ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2) P :=
    ((hx_L2 (k + 1)).sub hxHat_succ_L2).integrable_norm_pow (by norm_num)
  have hz_diff_int : Integrable (fun ω ↦ ‖z ω - xHat (y k ω)‖ ^ 2) P :=
    hz_diff_L2.integrable_norm_pow (by norm_num)
  have hM_sq_int : Integrable (fun ω ↦ ‖M k ω‖ ^ 2) P := (hM_L2 k).integrable_norm_pow (by norm_num)
  have hdrift_int : Integrable (fun ω ↦ ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2) P :=
    (hxHat_succ_L2.sub hxHat_k_L2).integrable_norm_pow (by norm_num)
  have hcross_int : Integrable (fun ω ↦ (2 * αk) * ⟪z ω - xHat (y k ω), M k ω⟫_ℝ) P :=
    (hM_md.integrable_inner_left hz_diff_L2 (hM_L2 k)).const_mul (2 * αk)
  let rhs : Ω → ℝ := fun ω ↦
    (1 + μ' * αk) * ‖z ω - xHat (y k ω)‖ ^ 2 + 2 * αk ^ 2 * ‖M k ω‖ ^ 2 +
      (2 + 1 / (μ' * αk)) * ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2 +
      (2 * αk) * ⟪z ω - xHat (y k ω), M k ω⟫_ℝ
  have hrhs_int : Integrable rhs P :=
    (((hz_diff_int.const_mul _).add (hM_sq_int.const_mul _)).add
      (hdrift_int.const_mul _)).add hcross_int
  have hpt : ∀ ω, ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2 ≤ rhs ω := fun ω ↦ by
    have hsplit : x k ω + αk • (f (x k ω) (y k ω) - x k ω + M k ω) - xHat (y (k + 1) ω) =
        (z ω - xHat (y k ω)) + (αk • M k ω + (xHat (y k ω) - xHat (y (k + 1) ω))) := by
      dsimp [z]; rw [smul_add]; abel
    have h1 : ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2 ≤
        ‖(z ω - xHat (y k ω)) + (αk • M k ω + (xHat (y k ω) - xHat (y (k + 1) ω)))‖ ^ 2 := by
      rw [hx_rec k ω]; conv_lhs => rw [← hP_idem _ (hxHat_mem (y (k + 1) ω))]
      rw [← hsplit]; exact pow_le_pow_left₀ (norm_nonneg _) (hP_lip _ _) 2
    have h2 := norm_add_sq_real (z ω - xHat (y k ω))
      (αk • M k ω + (xHat (y k ω) - xHat (y (k + 1) ω)))
    have h3 : ‖αk • M k ω + (xHat (y k ω) - xHat (y (k + 1) ω))‖ ^ 2 ≤
        2 * αk ^ 2 * ‖M k ω‖ ^ 2 + 2 * ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2 := by
      have ha := norm_add_sq_le_two_mul (αk • M k ω) (xHat (y k ω) - xHat (y (k + 1) ω))
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev (xHat (y k ω))] at ha
      linarith
    have h4 : 2 * ⟪z ω - xHat (y k ω), αk • M k ω + (xHat (y k ω) - xHat (y (k + 1) ω))⟫_ℝ =
        (2 * αk) * ⟪z ω - xHat (y k ω), M k ω⟫_ℝ +
          2 * ⟪z ω - xHat (y k ω), xHat (y k ω) - xHat (y (k + 1) ω)⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    have h5 := two_mul_inner_le_weighted_sq hμα_pos
      (z ω - xHat (y k ω)) (xHat (y k ω) - xHat (y (k + 1) ω))
    rw [norm_sub_rev (xHat (y k ω))] at h5; dsimp [rhs]; linarith
  have hcond_mono := condExp_mono (m := ℱ k) hlhs_int hrhs_int (ae_of_all P hpt)
  have hrhs_cond : P[rhs | ℱ k] =ᵐ[P] fun ω ↦
      (1 + μ' * αk) * ‖z ω - xHat (y k ω)‖ ^ 2 + 2 * αk ^ 2 * P[fun ω' ↦ ‖M k ω'‖ ^ 2 | ℱ k] ω +
        (2 + 1 / (μ' * αk)) *
          P[fun ω' ↦ ‖xHat (y (k + 1) ω') - xHat (y k ω')‖ ^ 2 | ℱ k] ω := by
    have h0_ce : P[(0 : Ω → ℝ) | ℱ k] =ᵐ[P] 0 := by rw [condExp_zero]
    have hlin := condExp_lin_add_zero_ae
      (A := fun ω ↦ (1 + μ' * αk) * ‖z ω - xHat (y k ω)‖ ^ 2)
      (B := fun ω ↦ ‖M k ω‖ ^ 2) (C := fun ω ↦ ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2)
      (D := fun ω ↦ (2 * αk) * ⟪z ω - xHat (y k ω), M k ω⟫_ℝ) (E := 0)
      (c₁ := 2 * αk ^ 2) (c₂ := 2 + 1 / (μ' * αk))
      ((hz_diff_meas.norm.pow 2).const_mul _) (hz_diff_int.const_mul _) hM_sq_int hdrift_int
      hcross_int (integrable_zero _ _ _)
      (condExp_two_mul_inner_zero hM_md hz_diff_meas hz_diff_L2 (hM_L2 k) (2 * αk)) h0_ce
    filter_upwards [hlin] with ω hω
    simpa only [Pi.zero_apply, add_zero] using hω
  have hz_bound : ∀ ω, x k ω ∈ X →
      (1 + μ' * αk) * ‖z ω - xHat (y k ω)‖ ^ 2 ≤
        (1 - μ' * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          6 * (c₁ + 1) ^ 2 * αk ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := fun ω hxω ↦ by
    have hproj_in : ⟪x k ω - xHat (y k ω), f (xHat (y k ω)) (y k ω) - xHat (y k ω)⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      have hin := hP_inner (f (xHat (y k ω)) (y k ω)) (x k ω) hxω
      rwa [hxHat (y k ω)] at hin
    have hstrong := isStronglyMonotoneOperator_sub_of_contraction
      (fun u₁ u₂ ↦ hμ u₁ u₂ (y k ω)) (x k ω) (xHat (y k ω))
    have hinner_neg : ⟪x k ω - xHat (y k ω), f (x k ω) (y k ω) - x k ω⟫_ℝ ≤
        -μ' * ‖x k ω - xHat (y k ω)‖ ^ 2 := by
      have hdiff_eq : (f (x k ω) (y k ω) - x k ω) - (f (xHat (y k ω)) (y k ω) - xHat (y k ω)) =
          -((x k ω - f (x k ω) (y k ω)) - (xHat (y k ω) - f (xHat (y k ω)) (y k ω))) := by abel
      calc ⟪x k ω - xHat (y k ω), f (x k ω) (y k ω) - x k ω⟫_ℝ
          ≤ ⟪x k ω - xHat (y k ω), f (x k ω) (y k ω) - x k ω⟫_ℝ -
              ⟪x k ω - xHat (y k ω), f (xHat (y k ω)) (y k ω) - xHat (y k ω)⟫_ℝ := by linarith
        _ = ⟪x k ω - xHat (y k ω),
              (f (x k ω) (y k ω) - x k ω) - (f (xHat (y k ω)) (y k ω) - xHat (y k ω))⟫_ℝ := by
            rw [← inner_sub_right]
        _ = -⟪(x k ω - f (x k ω) (y k ω)) - (xHat (y k ω) - f (xHat (y k ω)) (y k ω)),
              x k ω - xHat (y k ω)⟫_ℝ := by
            rw [hdiff_eq, inner_neg_right, real_inner_comm]
        _ ≤ -μ' * ‖x k ω - xHat (y k ω)‖ ^ 2 := by linarith
    have hz_sq : ‖z ω - xHat (y k ω)‖ ^ 2 ≤
        (1 - 2 * μ' * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          3 * (c₁ + 1) ^ 2 * αk ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
      have hz_sub : z ω - xHat (y k ω) =
          (x k ω - xHat (y k ω)) + αk • (f (x k ω) (y k ω) - x k ω) := by dsimp [z]; abel
      rw [hz_sub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner_neg hαk_pos.le)
        zero_le_two
      have h2 := mul_le_mul_of_nonneg_left (drift_norm_sq_le hc₁ (x k ω) (y k ω)).1 (sq_nonneg αk)
      linarith
    have hmul1 : (1 + μ' * αk) * (1 - 2 * μ' * αk) ≤ 1 - μ' * αk := by
      have : 0 ≤ 2 * (μ' * αk) ^ 2 := by positivity
      linarith
    have hmul2 : (1 + μ' * αk) * (3 * (c₁ + 1) ^ 2 * αk ^ 2) ≤ 6 * (c₁ + 1) ^ 2 * αk ^ 2 := by
      calc (1 + μ' * αk) * (3 * (c₁ + 1) ^ 2 * αk ^ 2)
          ≤ 2 * (3 * (c₁ + 1) ^ 2 * αk ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 6 * (c₁ + 1) ^ 2 * αk ^ 2 := by ring
    calc (1 + μ' * αk) * ‖z ω - xHat (y k ω)‖ ^ 2
        ≤ (1 + μ' * αk) * ((1 - 2 * μ' * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
            3 * (c₁ + 1) ^ 2 * αk ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hz_sq (by linarith)
      _ = ((1 + μ' * αk) * (1 - 2 * μ' * αk)) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
            ((1 + μ' * αk) * (3 * (c₁ + 1) ^ 2 * αk ^ 2)) * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
          ring
      _ ≤ (1 - μ' * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
            6 * (c₁ + 1) ^ 2 * αk ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by gcongr
  filter_upwards [hcond_mono, hrhs_cond, (condExp_norm_sq_split hM_L2 hM'_L2 hvar k).1,
    htech_a k, twoTimeScale_mem_X hP_mem hx_rec hx0_mem k] with ω hm hc hm_var hd_var hxω
  have h2 := mul_le_mul_of_nonneg_left hm_var (by positivity : 0 ≤ 2 * αk ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hd_var (by positivity : 0 ≤ 2 + 1 / (μ' * αk))
  have hL₀_nn : 0 ≤ L₀ := div_nonneg (le_max_right _ _) hμ'_pos.le
  have hβ_div : βk ^ 2 / αk ≤ αk ^ 2 := by
    rw [div_le_iff₀ hαk_pos]; simpa only [pow_succ] using hstep.beta_sq_le_alpha_cube k
  have hcoef : 6 * (c₁ + 1) ^ 2 * αk ^ 2 + 2 * c₂ * αk ^ 2 +
      (2 + 1 / (μ' * αk)) * (L₀ ^ 2 * ζ₁ * βk ^ 2) ≤
      (6 * (c₁ + 1) ^ 2 + 2 * c₂ + 2 * L₀ ^ 2 * ζ₁ + L₀ ^ 2 * ζ₁ / μ') * αk ^ 2 := by
    have hLζ : 0 ≤ L₀ ^ 2 * ζ₁ := by positivity
    have ha := mul_le_mul_of_nonneg_left (hstep.beta_sq_le_alpha_sq k) hLζ
    have hb : (1 / (μ' * αk)) * (L₀ ^ 2 * ζ₁ * βk ^ 2) = (L₀ ^ 2 * ζ₁ / μ') * (βk ^ 2 / αk) := by
      field_simp [hμ'_pos.ne', hαk_pos.ne']
    have hc' := mul_le_mul_of_nonneg_left hβ_div (div_nonneg hLζ hμ'_pos.le)
    linarith
  have htech := (mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ 1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)).trans
    (mul_le_mul_of_nonneg_left (htech_b (x k ω) (y k ω)) (by positivity))
  dsimp [Γ₁] at htech ⊢
  linarith [hz_bound ω hxω]

private lemma condExp_slow_inter_bound [CompleteSpace E₂]
    (hh : ∀ y₁ y₂, ‖g (xHat y₁) y₁ - g (xHat y₂) y₂‖ ≤ ‖y₁ - y₂‖)
    {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α) (hM'_md : IsMartingaleDifference M' ℱ P) :
    ∃ Γ₂ > 0, ∀ k : ℕ,
      P[fun ω ↦ ‖y (k + 1) ω - yStar‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦
        ‖y k ω - yStar‖ ^ 2 +
          (1 - μ) * polyStepSize α K₁ a k * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          Γ₂ * polyStepSize α K₁ a k ^ 2 *
            (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) -
          polyStepSize β K₁ b k * (1 - polyStepSize β K₁ b k) *
            ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 := by
  have hc₂0 := nonneg_of_condExp_var_le hvar
  obtain ⟨_, hL'sq, hL'⟩ := joint_lipschitz_nonneg hL
  set L' : ℝ := max L 0
  set μ' : ℝ := 1 - μ
  have hμ'_pos : 0 < μ' := sub_pos.mpr hμ1
  obtain ⟨ζ₂, _, htech_b⟩ :=
    one_add_norm_sq_add_norm_sq_le hP_mem hP_inner hμ1 hμ hL hxHat yStar
  set Γ₂ : ℝ := 2 * L' ^ 2 / μ' + c₂ * ζ₂ + 1
  refine ⟨Γ₂, by positivity, fun k ↦ ?_⟩
  set αk := polyStepSize α K₁ a k
  set βk := polyStepSize β K₁ b k
  have hαk_pos := hstep.alpha_seq_pos k
  have hβk_pos := hstep.beta_seq_pos k
  have hL2β_le : L' ^ 2 * βk ≤ (μ' * αk) / 2 := by
    have hK1 := Real.one_le_rpow hstep.one_le_K₁ (sub_pos.mpr hstep.a_lt_b).le
    have hratio0 : polyStepSize β K₁ b 0 / polyStepSize α K₁ a 0 ≤ β / α := by
      rw [polyStepSize_apply, polyStepSize_apply, Nat.cast_zero, zero_add]
      have hdiv : (β / K₁ ^ b) / (α / K₁ ^ a) = (β / α) / K₁ ^ (b - a) := by
        rw [Real.rpow_sub hstep.K₁_pos]
        field_simp [hstep.alpha_pos.ne', (Real.rpow_pos_of_pos hstep.K₁_pos a).ne',
          (Real.rpow_pos_of_pos hstep.K₁_pos b).ne']
      rw [hdiv]
      exact div_le_self (div_nonneg hstep.beta_pos.le hstep.alpha_pos.le) hK1
    have h2Lβ_le : 2 * L ^ 2 * (β / α) ≤ μ' := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hstep.alpha_pos).mpr hβα
    have h2 : 2 * L' ^ 2 * (βk / αk) ≤ μ' :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL'sq zero_le_two)
        (div_nonneg hβk_pos.le hαk_pos.le)).trans
        ((mul_le_mul_of_nonneg_left ((hstep.antitone_ratio (Nat.zero_le k)).trans hratio0)
          (by positivity)).trans h2Lβ_le)
    have h3 := mul_le_mul_of_nonneg_right h2 hαk_pos.le
    rw [show 2 * L' ^ 2 * (βk / αk) * αk = 2 * (L' ^ 2 * βk) by
      dsimp [αk, βk]; field_simp [hαk_pos.ne']] at h3
    linarith
  obtain ⟨_, hgm, _, hg_L2⟩ := fg_mem_adapted_memLp hL hc₁ hx_adp hy_adp hx_L2 hy_L2 k
  obtain ⟨hxHat_k_meas, hxHat_k_L2⟩ :=
    xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k
  have hlhs_int : Integrable (fun ω ↦ ‖y (k + 1) ω - yStar‖ ^ 2) P :=
    ((hy_L2 (k + 1)).sub (memLp_const yStar)).integrable_norm_pow (by norm_num)
  have hyStar_meas : StronglyMeasurable[ℱ k] (fun ω ↦ y k ω - yStar) :=
    (hy_adp k).sub stronglyMeasurable_const
  have hyStar_int : Integrable (fun ω ↦ ‖y k ω - yStar‖ ^ 2) P :=
    ((hy_L2 k).sub (memLp_const yStar)).integrable_norm_pow (by norm_num)
  have hxHat_diff_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xHat (y k ω)) :=
    (hx_adp k).sub hxHat_k_meas
  have hxHat_diff_int : Integrable (fun ω ↦ ‖x k ω - xHat (y k ω)‖ ^ 2) P :=
    ((hx_L2 k).sub hxHat_k_L2).integrable_norm_pow (by norm_num)
  have hgy_meas : StronglyMeasurable[ℱ k] (fun ω ↦ y k ω - g (x k ω) (y k ω)) := (hy_adp k).sub hgm
  have hgy_L2 : MemLp (fun ω ↦ y k ω - g (x k ω) (y k ω)) 2 P := (hy_L2 k).sub hg_L2
  have hgy_int : Integrable (fun ω ↦ ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) P :=
    hgy_L2.integrable_norm_pow (by norm_num)
  have hgStar_meas : StronglyMeasurable[ℱ k] (fun ω ↦ g (x k ω) (y k ω) - yStar) :=
    hgm.sub stronglyMeasurable_const
  have hgStar_L2 : MemLp (fun ω ↦ g (x k ω) (y k ω) - yStar) 2 P := hg_L2.sub (memLp_const yStar)
  have hM'_sq_int : Integrable (fun ω ↦ ‖M' k ω‖ ^ 2) P :=
    (hM'_L2 k).integrable_norm_pow (by norm_num)
  have hc1_int : Integrable (fun ω ↦ (2 * βk) * ⟪g (x k ω) (y k ω) - yStar, M' k ω⟫_ℝ) P :=
    (hM'_md.integrable_inner_left hgStar_L2 (hM'_L2 k)).const_mul (2 * βk)
  have hc2_int :
      Integrable (fun ω ↦ (2 * βk * (1 - βk)) * ⟪y k ω - g (x k ω) (y k ω), M' k ω⟫_ℝ) P :=
    (hM'_md.integrable_inner_left hgy_L2 (hM'_L2 k)).const_mul (2 * βk * (1 - βk))
  set Ay : ℝ := 1 + (2 * L' ^ 2 / μ') * αk ^ 2
  set Ax : ℝ := μ' * αk
  let rhs : Ω → ℝ := fun ω ↦
    Ay * ‖y k ω - yStar‖ ^ 2 + Ax * ‖x k ω - xHat (y k ω)‖ ^ 2 -
      βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 + βk ^ 2 * ‖M' k ω‖ ^ 2 +
      (2 * βk) * ⟪g (x k ω) (y k ω) - yStar, M' k ω⟫_ℝ +
      (2 * βk * (1 - βk)) * ⟪y k ω - g (x k ω) (y k ω), M' k ω⟫_ℝ
  have hrhs_int : Integrable rhs P :=
    (((((hyStar_int.const_mul Ay).add (hxHat_diff_int.const_mul Ax)).sub
      (hgy_int.const_mul (βk * (1 - βk)))).add
      (hM'_sq_int.const_mul (βk ^ 2))).add hc1_int).add hc2_int
  have hpt : ∀ ω, ‖y (k + 1) ω - yStar‖ ^ 2 ≤ rhs ω := fun ω ↦ by
    have hsplit : y (k + 1) ω - yStar =
        (1 - βk) • (y k ω - yStar) + βk • (g (x k ω) (y k ω) - yStar + M' k ω) := by
      rw [hy_rec k ω]; simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
    have haff := norm_one_sub_smul_add_smul_sq βk (y k ω - yStar)
      (g (x k ω) (y k ω) - yStar + M' k ω)
    rw [← hsplit, show (y k ω - yStar) - (g (x k ω) (y k ω) - yStar + M' k ω) =
        (y k ω - g (x k ω) (y k ω)) - M' k ω by abel] at haff
    have hexp1 := norm_add_sq_real (g (x k ω) (y k ω) - yStar) (M' k ω)
    have hexp2 := norm_sub_sq_real (y k ω - g (x k ω) (y k ω)) (M' k ω)
    have hglip : ‖g (x k ω) (y k ω) - g (xHat (y k ω)) (y k ω)‖ ≤ L' * ‖x k ω - xHat (y k ω)‖ := by
      have h1 := hL' (x k ω) (xHat (y k ω)) (y k ω) (y k ω)
      rw [sub_self, norm_zero, add_zero] at h1
      linarith [norm_nonneg (f (x k ω) (y k ω) - f (xHat (y k ω)) (y k ω))]
    have hg_bound : ‖g (x k ω) (y k ω) - yStar‖ ^ 2 ≤
        ‖y k ω - yStar‖ ^ 2 + L' ^ 2 * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          2 * L' * ‖y k ω - yStar‖ * ‖x k ω - xHat (y k ω)‖ := by
      have hg_split : g (x k ω) (y k ω) - yStar =
          (g (xHat (y k ω)) (y k ω) - g (xHat yStar) yStar) +
            (g (x k ω) (y k ω) - g (xHat (y k ω)) (y k ω)) := by rw [hyStar]; abel
      have hnonexp := hh (y k ω) yStar
      rw [hg_split, norm_add_sq_real]
      have hcs : ⟪g (xHat (y k ω)) (y k ω) - g (xHat yStar) yStar,
            g (x k ω) (y k ω) - g (xHat (y k ω)) (y k ω)⟫_ℝ ≤
          ‖y k ω - yStar‖ * (L' * ‖x k ω - xHat (y k ω)‖) :=
        (real_inner_le_norm _ _).trans (mul_le_mul hnonexp hglip (norm_nonneg _) (norm_nonneg _))
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      have hsq2 : ‖g (x k ω) (y k ω) - g (xHat (y k ω)) (y k ω)‖ ^ 2 ≤
          L' ^ 2 * ‖x k ω - xHat (y k ω)‖ ^ 2 := by
        calc ‖g (x k ω) (y k ω) - g (xHat (y k ω)) (y k ω)‖ ^ 2
            ≤ (L' * ‖x k ω - xHat (y k ω)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hglip 2
          _ = L' ^ 2 * ‖x k ω - xHat (y k ω)‖ ^ 2 := mul_pow _ _ 2
      linarith
    have hyoung : 2 * L' * βk * ‖y k ω - yStar‖ * ‖x k ω - xHat (y k ω)‖ ≤
        (μ' * αk / 2) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          (2 * L' ^ 2 * βk ^ 2 / (μ' * αk)) * ‖y k ω - yStar‖ ^ 2 := by
      have h1 := two_mul_le_weighted_sq (by positivity : 0 < μ' * αk / 2)
        ‖x k ω - xHat (y k ω)‖ (L' * βk * ‖y k ω - yStar‖)
      have heq1 : 2 * ‖x k ω - xHat (y k ω)‖ * (L' * βk * ‖y k ω - yStar‖) =
          2 * L' * βk * ‖y k ω - yStar‖ * ‖x k ω - xHat (y k ω)‖ := by ring
      have heq2 : 1 / (μ' * αk / 2) * (L' * βk * ‖y k ω - yStar‖) ^ 2 =
          (2 * L' ^ 2 * βk ^ 2 / (μ' * αk)) * ‖y k ω - yStar‖ ^ 2 := by
        field_simp [hμ'_pos.ne', hαk_pos.ne']
      linarith
    have hβ_cube : βk ^ 2 / αk ≤ αk ^ 2 := by
      rw [div_le_iff₀ hαk_pos]; simpa only [pow_succ] using hstep.beta_sq_le_alpha_cube k
    have hy_coef : 2 * L' ^ 2 * βk ^ 2 / (μ' * αk) ≤ (2 * L' ^ 2 / μ') * αk ^ 2 := by
      rw [show 2 * L' ^ 2 * βk ^ 2 / (μ' * αk) = (2 * L' ^ 2 / μ') * (βk ^ 2 / αk) by
        field_simp [hμ'_pos.ne', hαk_pos.ne']]
      exact mul_le_mul_of_nonneg_left hβ_cube (div_nonneg (by positivity) hμ'_pos.le)
    have hquad_y := mul_le_mul_of_nonneg_right hy_coef (sq_nonneg ‖y k ω - yStar‖)
    have hquad_x := mul_le_mul_of_nonneg_right hL2β_le (sq_nonneg ‖x k ω - xHat (y k ω)‖)
    have hstep_g : βk * ‖g (x k ω) (y k ω) - yStar‖ ^ 2 ≤
        βk * ‖y k ω - yStar‖ ^ 2 + (μ' * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          ((2 * L' ^ 2 / μ') * αk ^ 2) * ‖y k ω - yStar‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hg_bound hβk_pos.le
      linarith
    have haff_eq : ‖y (k + 1) ω - yStar‖ ^ 2 =
        (1 - βk) * ‖y k ω - yStar‖ ^ 2 + βk * ‖g (x k ω) (y k ω) - yStar‖ ^ 2 -
          βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 + βk ^ 2 * ‖M' k ω‖ ^ 2 +
          (2 * βk) * ⟪g (x k ω) (y k ω) - yStar, M' k ω⟫_ℝ +
          (2 * βk * (1 - βk)) * ⟪y k ω - g (x k ω) (y k ω), M' k ω⟫_ℝ := by
      rw [haff, hexp1, hexp2]; ring
    dsimp [rhs, Ay, Ax]; linarith
  have hcond_mono := condExp_mono (m := ℱ k) hlhs_int hrhs_int (ae_of_all P hpt)
  have hrhs_cond : P[rhs | ℱ k] =ᵐ[P] fun ω ↦
      Ay * ‖y k ω - yStar‖ ^ 2 + Ax * ‖x k ω - xHat (y k ω)‖ ^ 2 -
        βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 +
        βk ^ 2 * P[fun ω' ↦ ‖M' k ω'‖ ^ 2 | ℱ k] ω := by
    have h123_int : Integrable (fun ω ↦ Ay * ‖y k ω - yStar‖ ^ 2 +
        Ax * ‖x k ω - xHat (y k ω)‖ ^ 2 - βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) P :=
      ((hyStar_int.const_mul Ay).add (hxHat_diff_int.const_mul Ax)).sub
        (hgy_int.const_mul (βk * (1 - βk)))
    have h123_meas : StronglyMeasurable[ℱ k] (fun ω ↦ Ay * ‖y k ω - yStar‖ ^ 2 +
        Ax * ‖x k ω - xHat (y k ω)‖ ^ 2 - βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) :=
      (((hyStar_meas.norm.pow 2).const_mul Ay).add ((hxHat_diff_meas.norm.pow 2).const_mul Ax)).sub
        ((hgy_meas.norm.pow 2).const_mul (βk * (1 - βk)))
    have hlin := condExp_lin_add_zero_ae
      (A := fun ω ↦ Ay * ‖y k ω - yStar‖ ^ 2 + Ax * ‖x k ω - xHat (y k ω)‖ ^ 2 -
        βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2)
      (B := fun ω ↦ ‖M' k ω‖ ^ 2) (C := 0)
      (D := fun ω ↦ (2 * βk) * ⟪g (x k ω) (y k ω) - yStar, M' k ω⟫_ℝ)
      (E := fun ω ↦ (2 * βk * (1 - βk)) * ⟪y k ω - g (x k ω) (y k ω), M' k ω⟫_ℝ)
      (c₁ := βk ^ 2) (c₂ := 0)
      h123_meas h123_int hM'_sq_int (integrable_zero _ _ _) hc1_int hc2_int
      (condExp_two_mul_inner_zero hM'_md hgStar_meas hgStar_L2 (hM'_L2 k) (2 * βk))
      (condExp_two_mul_inner_zero hM'_md hgy_meas hgy_L2 (hM'_L2 k) (2 * βk * (1 - βk)))
    filter_upwards [hlin] with ω hω
    simpa only [Pi.zero_apply, condExp_zero, mul_zero, add_zero] using hω
  filter_upwards [hcond_mono, hrhs_cond, (condExp_norm_sq_split hM_L2 hM'_L2 hvar k).2] with
    ω hm hc hm_var
  have hvar_tech : βk ^ 2 * P[fun ω' ↦ ‖M' k ω'‖ ^ 2 | ℱ k] ω ≤
      c₂ * ζ₂ * αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hm_var (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (hstep.beta_sq_le_alpha_sq k) (mul_nonneg hc₂0
        (by positivity))).trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (htech_b (x k ω) (y k ω)) hc₂0) (sq_nonneg αk)).trans_eq
          (by ring)))
  have hAy_le : Ay * ‖y k ω - yStar‖ ^ 2 ≤ ‖y k ω - yStar‖ ^ 2 +
      (2 * L' ^ 2 / μ') * αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) := by
    have h1 : ‖y k ω - yStar‖ ^ 2 ≤ 1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2 := by
      linarith [sq_nonneg ‖x k ω - xHat (y k ω)‖]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * L' ^ 2 / μ') * αk ^ 2)
    dsimp [Ay]; linarith
  have h01 : 0 ≤ αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) := by positivity
  dsimp [Ax, Γ₂] at hm hc hAy_le ⊢
  linarith

end InterShared

end IntermediateBoundsHelpers

section CoreEngine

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

/-- Conditional-expectation intermediate recursive bounds (conditional form of `\label{lemma:inter}`
and `\label{app:projected-proof}` lines 951–963) for the unified two-time-scale iteration. -/
theorem condExp_twoTimeScale_inter_bounds {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    ∃ Γ₁ Γ₂ : ℝ, 0 < Γ₁ ∧ 0 < Γ₂ ∧ ∀ k : ℕ,
      (P[fun ω ↦ ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦
        (1 - (1 - μ) * polyStepSize α K₁ a k) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          Γ₁ * polyStepSize α K₁ a k ^ 2 *
            (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2)) ∧
      (P[fun ω ↦ ‖y (k + 1) ω - yStar‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦
        ‖y k ω - yStar‖ ^ 2 +
          (1 - μ) * polyStepSize α K₁ a k * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          Γ₂ * polyStepSize α K₁ a k ^ 2 *
            (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) -
          polyStepSize β K₁ b k * (1 - polyStepSize β K₁ b k) *
            ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨Γ₁, hΓ₁, hfast⟩ := condExp_fast_inter_bound hP_mem hP_inner hμ1 hμ hL hc₁ hxHat hstep
    hx_adp hy_adp hx_L2 hy_L2 hy_rec hM_L2 hM'_L2 hvar hP_idem hμ0 hx_rec hM_md hx0_mem yStar
  obtain ⟨Γ₂, hΓ₂, hslow⟩ := condExp_slow_inter_bound hP_mem hP_inner hμ1 hμ hL hc₁ hxHat hstep
    hx_adp hy_adp hx_L2 hy_L2 hy_rec hM_L2 hM'_L2 hvar hh hyStar hβα hM'_md
  exact ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, fun k ↦ ⟨hfast k, hslow k⟩⟩

/-- Unconditional expectation intermediate recursive bounds (`\label{lemma:inter}` and
`\label{app:projected-proof}` lines 951–963) deduced from `condExp_twoTimeScale_inter_bounds`. -/
theorem integral_twoTimeScale_inter_bounds {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    ∃ Γ₁ Γ₂ : ℝ, 0 < Γ₁ ∧ 0 < Γ₂ ∧ ∀ k : ℕ,
      (∫ ω, ‖x (k + 1) ω - xHat (y (k + 1) ω)‖ ^ 2 ∂P ≤
        (1 - (1 - μ) * polyStepSize α K₁ a k) * ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P +
          Γ₁ * polyStepSize α K₁ a k ^ 2 *
            (1 + ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P)) ∧
      (∫ ω, ‖y (k + 1) ω - yStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P +
          (1 - μ) * polyStepSize α K₁ a k * ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P +
          Γ₂ * polyStepSize α K₁ a k ^ 2 *
            (1 + ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P) -
          polyStepSize β K₁ b k * (1 - polyStepSize β K₁ b k) *
            ∫ ω, ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 ∂P) := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, hcond⟩ := condExp_twoTimeScale_inter_bounds hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  refine ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, fun k ↦ ?_⟩
  obtain ⟨_, hxHat_k_L2⟩ := xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k
  obtain ⟨_, _, _, hg_L2⟩ := fg_mem_adapted_memLp hL hc₁ hx_adp hy_adp hx_L2 hy_L2 k
  have hxHat_int : Integrable (fun ω ↦ ‖x k ω - xHat (y k ω)‖ ^ 2) P :=
    ((hx_L2 k).sub hxHat_k_L2).integrable_norm_pow (by norm_num)
  have hyStar_int : Integrable (fun ω ↦ ‖y k ω - yStar‖ ^ 2) P :=
    ((hy_L2 k).sub (memLp_const yStar)).integrable_norm_pow (by norm_num)
  have hgy_int : Integrable (fun ω ↦ ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) P :=
    ((hy_L2 k).sub hg_L2).integrable_norm_pow (by norm_num)
  set αk := polyStepSize α K₁ a k; set βk := polyStepSize β K₁ b k
  have hbase_int : Integrable (fun ω ↦ 1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hxHat_int).add hyStar_int
  have hbase_val : ∫ ω, (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) ∂P =
      1 + ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P := by
    rw [integral_add (f := fun ω ↦ 1 + ‖x k ω - xHat (y k ω)‖ ^ 2)
        ((integrable_const (1 : ℝ)).add hxHat_int) hyStar_int,
      integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) hxHat_int,
      integral_const, probReal_univ, one_smul]
  refine ⟨?_, ?_⟩
  · have hi : Integrable (fun ω ↦ (1 - (1 - μ) * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2 +
        Γ₁ * αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2)) P :=
      (hxHat_int.const_mul _).add (hbase_int.const_mul _)
    rw [← integral_condExp (ℱ.le k)]
    refine (integral_mono_ae integrable_condExp hi (hcond k).1).trans_eq ?_
    rw [integral_add (f := fun ω ↦ (1 - (1 - μ) * αk) * ‖x k ω - xHat (y k ω)‖ ^ 2)
        (hxHat_int.const_mul _) (hbase_int.const_mul _),
      integral_const_mul, integral_const_mul, hbase_val]
  · have hs1 : Integrable (fun ω ↦ ‖y k ω - yStar‖ ^ 2 +
        (1 - μ) * αk * ‖x k ω - xHat (y k ω)‖ ^ 2 +
        Γ₂ * αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2)) P :=
      (hyStar_int.add (hxHat_int.const_mul _)).add (hbase_int.const_mul _)
    have hs2 : Integrable (fun ω ↦ ‖y k ω - yStar‖ ^ 2 +
        (1 - μ) * αk * ‖x k ω - xHat (y k ω)‖ ^ 2 +
        Γ₂ * αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) -
        βk * (1 - βk) * ‖y k ω - g (x k ω) (y k ω)‖ ^ 2) P := hs1.sub (hgy_int.const_mul _)
    rw [← integral_condExp (ℱ.le k)]
    refine (integral_mono_ae integrable_condExp hs2 (hcond k).2).trans_eq ?_
    rw [integral_sub (f := fun ω ↦ ‖y k ω - yStar‖ ^ 2 +
          (1 - μ) * αk * ‖x k ω - xHat (y k ω)‖ ^ 2 +
          Γ₂ * αk ^ 2 * (1 + ‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2))
        hs1 (hgy_int.const_mul _),
      integral_add (f := fun ω ↦ ‖y k ω - yStar‖ ^ 2 +
          (1 - μ) * αk * ‖x k ω - xHat (y k ω)‖ ^ 2)
        (hyStar_int.add (hxHat_int.const_mul _)) (hbase_int.const_mul _),
      integral_add (f := fun ω ↦ ‖y k ω - yStar‖ ^ 2) hyStar_int (hxHat_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hbase_val]


end CoreEngine

end Papers.arxiv_2501_10806
