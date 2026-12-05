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

public import Papers.arxiv_2501_10806.CoreInter
public import Papers.arxiv_2501_10806.Recurrences

/-!
# Lyapunov Expectation Boundedness, Fast Rate, and Shifting Helpers

Expectation boundedness (`Γ₃`), fast mean-square rate `O(α_k)`, weighted slow fixed-point
residual sum bound (`Γ₄`), and one-step index shifting helpers used by the projected two-time-scale
variant for arbitrary initial states `x 0`.

## Main declarations

* `Papers.arxiv_2501_10806.integral_twoTimeScale_lyapunov_le`
* `Papers.arxiv_2501_10806.integral_twoTimeScale_fast_and_weighted_sum_le`
* `Papers.arxiv_2501_10806.isMainStepSize_add_one`
* `Papers.arxiv_2501_10806.isMartingaleDifference_shift_one`

## Source correspondence

* `\label{lemma:bounded-expectation}` and `\label{app:projected-proof}` (lines 965–968) in
  `article_arXiv.tex`: `integral_twoTimeScale_lyapunov_le`.
* `\label{lemma:wp1_and_bound}` (part b): `integral_twoTimeScale_fast_and_weighted_sum_le`.

## Formalization Notes

* In `\label{thm:main}` (`\label{app:main-proof}`, line 739), the source writes `μ` instead of
  `1 - μ` in the threshold `γ₂`; we use the valid hypothesis
  `(2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v), sq_nonneg (‖u‖ - ‖v‖)]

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

/-! ### 6. Boundedness in Expectation, Fast Rate, and Weighted Residual Sum -/

/-- Boundedness in expectation (`\label{lemma:bounded-expectation}` and
`\label{app:projected-proof}` lines 965–968) along the unified two-time-scale iteration. -/
theorem integral_twoTimeScale_lyapunov_le {yStar : E₂} (hyStar : g (xHat yStar) yStar = yStar)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    ∃ κ₁ > 0, ∀ k : ℕ,
      ∫ ω, (‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) ∂P ≤
        κ₁ * (κ₁ + ∫ ω, (‖x 0 ω - xHat (y 0 ω)‖ ^ 2 + ‖y 0 ω - yStar‖ ^ 2) ∂P) := by
  obtain ⟨_, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, hinter⟩ := integral_twoTimeScale_inter_bounds hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  have hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat (y k ω)) 2 P := fun k ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k).2
  let u : ℕ → ℝ := fun k ↦ ∫ ω, (‖x k ω - xHat (y k ω)‖ ^ 2 + ‖y k ω - yStar‖ ^ 2) ∂P
  have hu_eq : ∀ k, u k =
      ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P := fun k ↦
    integral_add (((hx_L2 k).sub (hxHat_L2 k)).integrable_norm_pow (by norm_num))
      (((hy_L2 k).sub (memLp_const yStar)).integrable_norm_pow (by norm_num))
  let c : ℕ → ℝ := fun k ↦ (Γ₁ + Γ₂) * polyStepSize α K₁ a k ^ 2
  have hrec : ∀ k, u (k + 1) ≤ (1 + c k) * u k + c k := fun k ↦ by
    obtain ⟨hf, hs⟩ := hinter k
    have hβ_drop : 0 ≤ polyStepSize β K₁ b k * (1 - polyStepSize β K₁ b k) *
        ∫ ω, ‖y k ω - g (x k ω) (y k ω)‖ ^ 2 ∂P :=
      mul_nonneg (mul_nonneg (hstep.beta_seq_pos k).le (by linarith [hstep.beta_seq_le_half k]))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [hu_eq (k + 1), hu_eq k]; dsimp [c]; linarith
  exact ⟨Real.exp (∑' i, c i), Real.exp_pos _, le_exp_tsum_mul_exp_tsum_add_of_rec
    (integral_nonneg fun _ ↦ by positivity) (fun k ↦ mul_nonneg (by linarith) (sq_nonneg _))
    (hstep.summable_alpha_sq.mul_left _) hrec⟩

/-- Fast-iterate mean-square rate `O(α_k)` and weighted slow fixed-point residual sum bound
(`\label{lemma:wp1_and_bound}` part b) for the unified two-time-scale iteration. -/
theorem integral_twoTimeScale_fast_and_weighted_sum_le {yStar : E₂}
    (hyStar : g (xHat yStar) yStar = yStar)
    (hK₁_fast : (2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)) ≤ K₁)
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) :
    ∃ D₃ Γ₄ : ℝ, 0 < D₃ ∧ 0 < Γ₄ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P ≤ D₃ * polyStepSize α K₁ a k ∧
      ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i *
        ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P ≤ Γ₄ := by
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  obtain ⟨Γ₁, Γ₂, hΓ₁, hΓ₂, hinter⟩ := integral_twoTimeScale_inter_bounds hP_mem hP_idem hP_inner
    hμ0 hμ1 hμ hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0
    hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hyStar hx0_mem
  obtain ⟨κ₁, hκ₁, hlyap⟩ := integral_twoTimeScale_lyapunov_le hP_mem hP_idem hP_inner hμ0 hμ1 hμ
    hL hc₁ hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md
    hM_L2 hM'_L2 hvar hyStar hx0_mem
  have hxHat_L2 : ∀ k, MemLp (fun ω ↦ xHat (y k ω)) 2 P := fun k ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 k).2
  set Γ₃ : ℝ := κ₁ * (κ₁ + ∫ ω, (‖x 0 ω - xHat (y 0 ω)‖ ^ 2 + ‖y 0 ω - yStar‖ ^ 2) ∂P)
  have hΓ₃_nn : 0 ≤ Γ₃ :=
    mul_nonneg hκ₁.le (add_nonneg hκ₁.le (integral_nonneg fun _ ↦ by positivity))
  have hlyap_split : ∀ k, ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P + ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂P ≤ Γ₃ :=
    fun k ↦ (integral_add (f := fun ω ↦ ‖x k ω - xHat (y k ω)‖ ^ 2)
      (((hx_L2 k).sub (hxHat_L2 k)).integrable_norm_pow (by norm_num))
      (((hy_L2 k).sub (memLp_const yStar)).integrable_norm_pow (by norm_num))).symm.trans_le
      (hlyap k)
  set μ' : ℝ := 1 - μ; have hμ'_pos : 0 < μ' := sub_pos.mpr hμ1
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P
  set D₃ : ℝ := max (u 0 / polyStepSize α K₁ a 0) (2 * (Γ₁ * (1 + Γ₃)) / μ')
  have hD₃_pos : 0 < D₃ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hu_le : ∀ k, u k ≤ D₃ * polyStepSize α K₁ a k := fun k ↦
    contraction_rec_bound hμ'_pos hstep.alpha_pos (by linarith [hstep.half_lt_a])
      (by linarith [hstep.a_lt_b, hstep.b_lt_one]) hstep.one_le_K₁ hK₁_fast
      ((mul_le_mul (by dsimp [μ']; linarith) (hstep.alpha_seq_le_half 0)
        (hstep.alpha_seq_pos 0).le zero_le_one).trans (by norm_num))
      (by positivity) (fun n ↦ by
        have h1 := (hinter n).1; have hly := hlyap_split n
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + u n + ∫ ω, ‖y n ω - yStar‖ ^ 2 ∂P ≤
          1 + Γ₃) (by positivity : 0 ≤ Γ₁ * polyStepSize α K₁ a n ^ 2)
        linarith) k
  obtain ⟨_, _, hL'⟩ := joint_lipschitz_nonneg hL
  set L' : ℝ := max L 0
  let B : ℝ := D₃ * L' ^ 2 / 2 + μ' * D₃ + Γ₂ * (1 + Γ₃)
  have hB_nn : 0 ≤ B := by positivity
  set Γ₄ : ℝ := 4 * ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P + 4 * B * ∑' i, polyStepSize α K₁ a i ^ 2 + 1
  have hΓ₄_pos : 0 < Γ₄ := by
    have : 0 ≤ 4 * ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    have : 0 ≤ 4 * B * ∑' i, polyStepSize α K₁ a i ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hB_nn) (tsum_nonneg fun _ ↦ sq_nonneg _)
    linarith
  refine ⟨D₃, Γ₄, hD₃_pos, hΓ₄_pos, fun k ↦ ⟨hu_le k, ?_⟩⟩
  let v : ℕ → ℝ := fun i ↦ ∫ ω, ‖y i ω - yStar‖ ^ 2 ∂P
  have hstep_sum : ∀ i : ℕ,
      polyStepSize β K₁ b i / 4 * ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P ≤
        v i - v (i + 1) + B * polyStepSize α K₁ a i ^ 2 := fun i ↦ by
    obtain ⟨_, _, _, hg_L2⟩ := fg_mem_adapted_memLp hL hc₁ hx_adp hy_adp hx_L2 hy_L2 i
    have hpt : ∀ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ≤
        2 * L' ^ 2 * ‖x i ω - xHat (y i ω)‖ ^ 2 + 2 * ‖y i ω - g (x i ω) (y i ω)‖ ^ 2 :=
      fun ω ↦ by
        have hgl : ‖g (xHat (y i ω)) (y i ω) - g (x i ω) (y i ω)‖ ≤
            L' * ‖x i ω - xHat (y i ω)‖ := by
          have h1 := hL' (xHat (y i ω)) (x i ω) (y i ω) (y i ω)
          rw [sub_self, norm_zero, add_zero, norm_sub_rev (xHat (y i ω))] at h1
          linarith [norm_nonneg (f (xHat (y i ω)) (y i ω) - f (x i ω) (y i ω))]
        have ha := norm_sub_sq_le_two_mul (g (xHat (y i ω)) (y i ω) - g (x i ω) (y i ω))
          (y i ω - g (x i ω) (y i ω))
        have hb := (pow_le_pow_left₀ (norm_nonneg _) hgl 2).trans_eq (mul_pow _ _ 2)
        rw [show g (xHat (y i ω)) (y i ω) - y i ω =
          (g (xHat (y i ω)) (y i ω) - g (x i ω) (y i ω)) - (y i ω - g (x i ω) (y i ω)) by abel]
        linarith
    have hh_L2 := (lipschitz_adapted_memLp zero_le_one (fun y₁ y₂ ↦
      by simpa only [one_mul] using hh y₁ y₂) hy_adp hy_L2 i).2
    have hx_int : Integrable (fun ω ↦ ‖x i ω - xHat (y i ω)‖ ^ 2) P :=
      ((hx_L2 i).sub (hxHat_L2 i)).integrable_norm_pow (by norm_num)
    have hgy_int : Integrable (fun ω ↦ ‖y i ω - g (x i ω) (y i ω)‖ ^ 2) P :=
      ((hy_L2 i).sub hg_L2).integrable_norm_pow (by norm_num)
    have hint : ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P ≤
        2 * L' ^ 2 * u i + 2 * ∫ ω, ‖y i ω - g (x i ω) (y i ω)‖ ^ 2 ∂P := by
      have hadd : ∫ ω, (2 * L' ^ 2 * ‖x i ω - xHat (y i ω)‖ ^ 2 +
            2 * ‖y i ω - g (x i ω) (y i ω)‖ ^ 2) ∂P =
          2 * L' ^ 2 * u i + 2 * ∫ ω, ‖y i ω - g (x i ω) (y i ω)‖ ^ 2 ∂P := by
        rw [integral_add (f := fun ω ↦ 2 * L' ^ 2 * ‖x i ω - xHat (y i ω)‖ ^ 2)
            (hx_int.const_mul _) (hgy_int.const_mul _),
          integral_const_mul, integral_const_mul]
      exact (integral_mono ((hh_L2.sub (hy_L2 i)).integrable_norm_pow (by norm_num))
        ((hx_int.const_mul _).add (hgy_int.const_mul _)) hpt).trans_eq hadd
    set αi := polyStepSize α K₁ a i; set βi := polyStepSize β K₁ b i
    have hαi_pos := hstep.alpha_seq_pos i; have hβi_pos := hstep.beta_seq_pos i
    have hs := (hinter i).2; have hly := hlyap_split i
    have hgy_nn : 0 ≤ ∫ ω, ‖y i ω - g (x i ω) (y i ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_half := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [hstep.beta_seq_le_half i] : 1 / 2 ≤ 1 - βi) hβi_pos.le) hgy_nn
    have h_u1 : βi / 2 * L' ^ 2 * u i ≤ (D₃ * L' ^ 2 / 2) * αi ^ 2 := by
      have h0 : polyStepSize β K₁ b i / 2 * L' ^ 2 * u i ≤
          polyStepSize α K₁ a i / 2 * L' ^ 2 * u i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hstep.beta_le_alpha i]) (sq_nonneg L'))
          (integral_nonneg fun _ ↦ sq_nonneg _)
      have h1 : polyStepSize α K₁ a i / 2 * L' ^ 2 * u i ≤
          polyStepSize α K₁ a i / 2 * L' ^ 2 * (D₃ * polyStepSize α K₁ a i) :=
        mul_le_mul_of_nonneg_left (hu_le i)
          (mul_nonneg (div_nonneg hαi_pos.le zero_le_two) (sq_nonneg L'))
      dsimp only [αi, βi] at h0 h1 ⊢
      linarith [h0, h1, show polyStepSize α K₁ a i / 2 * L' ^ 2 * (D₃ * polyStepSize α K₁ a i) =
        (D₃ * L' ^ 2 / 2) * polyStepSize α K₁ a i ^ 2 by ring]
    have h_u2 : μ' * αi * u i ≤ (μ' * D₃) * αi ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hu_le i) (mul_nonneg hμ'_pos.le hαi_pos.le)
      dsimp only [αi] at h1 ⊢
      linarith [show μ' * polyStepSize α K₁ a i * (D₃ * polyStepSize α K₁ a i) =
        (μ' * D₃) * polyStepSize α K₁ a i ^ 2 by ring]
    have h_g2 : Γ₂ * αi ^ 2 * (1 + u i + v i) ≤ Γ₂ * (1 + Γ₃) * αi ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 + u i + v i ≤ 1 + Γ₃)
        (mul_nonneg hΓ₂.le (sq_nonneg αi))
      linarith [show Γ₂ * αi ^ 2 * (1 + Γ₃) = Γ₂ * (1 + Γ₃) * αi ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hint (div_nonneg hβi_pos.le (by norm_num) : 0 ≤ βi / 4)
    dsimp [v, B] at hly hs h_u1 h_u2 h_g2 h_half ⊢; linarith
  have hsum_le : ∑ i ∈ Finset.range (k + 1),
      polyStepSize β K₁ b i / 4 * ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P ≤
      v 0 + B * ∑' i, polyStepSize α K₁ a i ^ 2 := by
    calc ∑ i ∈ Finset.range (k + 1),
          polyStepSize β K₁ b i / 4 * ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range (k + 1), (v i - v (i + 1) + B * polyStepSize α K₁ a i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hstep_sum i
      _ = (v 0 - v (k + 1)) + B * ∑ i ∈ Finset.range (k + 1), polyStepSize α K₁ a i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' v (k + 1), ← Finset.mul_sum]
      _ ≤ v 0 + B * ∑' i, polyStepSize α K₁ a i ^ 2 := by
          have hv_nn : 0 ≤ v (k + 1) := integral_nonneg fun _ ↦ sq_nonneg _
          have := (hstep.summable_alpha_sq).sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ sq_nonneg _
          nlinarith
  have hmul4 : ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i *
      ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P =
      4 * ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i / 4 *
        ∫ ω, ‖g (xHat (y i ω)) (y i ω) - y i ω‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul4]; dsimp [Γ₄, v] at hsum_le ⊢; linarith

end CoreEngine

/-! ### 5. One-Step Shifting Helpers -/

section ShiftHelpers

/-- Shifting `K₁ ↦ K₁ + 1` preserves `IsMainStepSize α β a b`. -/
lemma isMainStepSize_add_one {α β a b K₁ : ℝ} (hstep : IsMainStepSize α β a b K₁) :
    IsMainStepSize α β a b (K₁ + 1) := by
  rw [isMainStepSize_iff]
  refine ⟨hstep.alpha_pos, hstep.alpha_le_half, hstep.beta_pos, hstep.beta_le_half,
    hstep.half_lt_a, hstep.a_lt_b, hstep.b_lt_one, by linarith [hstep.one_le_K₁], fun k ↦ ?_⟩
  have hshift : ∀ c p, polyStepSize c (K₁ + 1) p k = polyStepSize c K₁ p (k + 1) := fun c p ↦ by
    rw [polyStepSize_apply, polyStepSize_apply]; push_cast; ring_nf
  rw [hshift, hshift]
  exact hstep.ratio_sq_cube_le_one (k + 1)

/-- Shifting a martingale-difference sequence by one index preserves `IsMartingaleDifference`
with respect to the one-step shifted filtration `k ↦ ℱ (k + 1)`. -/
lemma isMartingaleDifference_shift_one {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {N : ℕ → Ω → E}
    (hN : IsMartingaleDifference N ℱ P) :
    IsMartingaleDifference (fun k ↦ N (k + 1))
      ⟨fun k ↦ ℱ (k + 1), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h 1), fun k ↦ ℱ.le (k + 1)⟩
      P :=
  isMartingaleDifference_iff.mpr
    ⟨fun k ↦ hN.stronglyMeasurable_succ (k + 1), fun k ↦ hN.integrable (k + 1),
      fun k ↦ hN.condExp_ae_eq_zero (k + 1)⟩

end ShiftHelpers

end Papers.arxiv_2501_10806
