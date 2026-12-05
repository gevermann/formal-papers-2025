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

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2501_10806.Operators
public import Papers.arxiv_2501_10806.StepSizes

/-!
# Adaptedness, L² Propagation, and Technical Drift Bounds for Two-Time-Scale SA

Reusable Lipschitz, projection, adaptedness, `L²` propagation, and technical conditional-drift
foundations for the unified unprojected (`P_X = id`, `X = Set.univ`) and projected
(`P_X = GameTheory.hilbertProjection X`) two-time-scale iterations.

## Main declarations

* `Papers.arxiv_2501_10806.lipschitz_of_inner_proj`,
  `Papers.arxiv_2501_10806.joint_lipschitz_nonneg`,
  `Papers.arxiv_2501_10806.drift_norm_sq_le`,
  `Papers.arxiv_2501_10806.nonneg_of_condExp_var_le`,
  `Papers.arxiv_2501_10806.condExp_norm_sq_split`,
  `Papers.arxiv_2501_10806.norm_xHat_sub_le_and_mem`,
  `Papers.arxiv_2501_10806.condExp_two_mul_inner_zero`,
  `Papers.arxiv_2501_10806.condExp_lin_add_zero_ae`,
  `Papers.arxiv_2501_10806.lipschitz_adapted_memLp`,
  `Papers.arxiv_2501_10806.xHat_adapted_memLp`,
  `Papers.arxiv_2501_10806.fg_mem_adapted_memLp`
* `Papers.arxiv_2501_10806.twoTimeScale_stronglyAdapted_and_memLp`,
  `Papers.arxiv_2501_10806.twoTimeScale_mem_X`
* `Papers.arxiv_2501_10806.condExp_norm_fixedPoint_succ_sub_sq_le`,
  `Papers.arxiv_2501_10806.one_add_norm_sq_add_norm_sq_le`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{lemma:xstar-lip}` and `\label{app:projected-proof}` (line 899):
  `norm_xHat_sub_le_and_mem`.
* `\label{lemma:tech}`: `condExp_norm_fixedPoint_succ_sub_sq_le`,
  `one_add_norm_sq_add_norm_sq_le`.

## Formalization Notes

* In `\label{lemma:tech}` (line 885), the source writes `2 * (1 + c₁)` for `‖g(x, y) - y‖^2`,
  omitting the square on `c₁` and the Cauchy–Schwarz factor `3`; we use the valid bound
  `3 * (c₁ + 1) ^ 2` (yielding `ζ₁ = 6 * (c₁ + 1) ^ 2 + 2 * c₂`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

/-! ### 1. Algebraic, Lipschitz, Projection, and Conditional-Expectation Helpers -/

section SharedHelpers

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma add_three_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Any projection map satisfying `P_X z ∈ X` and the Hilbert variational inequality is
`1`-Lipschitz. -/
lemma lipschitz_of_inner_proj {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] {P_X : E₁ → E₁} {X : Set E₁} (hP_mem : ∀ z, P_X z ∈ X)
    (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0) (x₁ x₂ : E₁) :
    ‖P_X x₁ - P_X x₂‖ ≤ ‖x₁ - x₂‖ := by
  set p₁ := P_X x₁; set p₂ := P_X x₂
  have h₁ := hP_inner x₁ p₂ (hP_mem x₂)
  have h₂ := hP_inner x₂ p₁ (hP_mem x₁)
  rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right] at h₁
  have hdiff : 0 ≤ ⟪(x₁ - p₁) - (x₂ - p₂), p₁ - p₂⟫_ℝ := by rw [inner_sub_left]; linarith
  rw [show (x₁ - p₁) - (x₂ - p₂) = (x₁ - x₂) - (p₁ - p₂) by abel, inner_sub_left,
    real_inner_self_eq_norm_sq] at hdiff
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖p₁ - p₂‖ :=
    (le_trans (by linarith) (real_inner_le_norm (x₁ - x₂) (p₁ - p₂)))
  rcases eq_or_ne p₁ p₂ with heq | hne
  · rw [heq, sub_self, norm_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) (norm_sub_pos_iff.mpr hne)

/-- Nonnegative cap `max L 0` of a joint Lipschitz constant `L` for `(f, g)`. -/
lemma joint_lipschitz_nonneg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ}
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    0 ≤ max L 0 ∧ (max L 0) ^ 2 ≤ L ^ 2 ∧
      ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
        max L 0 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  refine ⟨le_max_right _ _, ?_, fun x₁ x₂ y₁ y₂ ↦ (hL x₁ x₂ y₁ y₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (add_nonneg (norm_nonneg _) (norm_nonneg _)))⟩
  rcases le_total 0 L with h0 | h0
  · rw [max_eq_left h0]
  · rw [max_eq_right h0, zero_pow two_ne_zero]; exact sq_nonneg L

private lemma continuous_of_prod_lipschitz {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F]
    {φ : E₁ × E₂ → F} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ p₁ p₂ : E₁ × E₂, ‖φ p₁ - φ p₂‖ ≤ C * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖)) :
    Continuous φ := by
  let K : ℝ≥0 := ⟨2 * C, by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun p₁ p₂ ↦ ?_).continuous
  rw [dist_eq_norm, Prod.dist_eq]
  change ‖φ p₁ - φ p₂‖ ≤ (2 * C) * max (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
  have h1 : ‖p₁.1 - p₂.1‖ ≤ max (dist p₁.1 p₂.1) (dist p₁.2 p₂.2) := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 : ‖p₁.2 - p₂.2‖ ≤ max (dist p₁.1 p₂.1) (dist p₁.2 p₂.2) := by
    rw [← dist_eq_norm]; exact le_max_right _ _
  exact (hφ p₁ p₂).trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans_eq (by ring))

/-- Joint `L`-Lipschitzness of `(f, g)` yields joint continuity of `f` and `g`. -/
lemma continuous_prod_of_joint_lipschitz {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ}
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    Continuous (fun p : E₁ × E₂ ↦ f p.1 p.2) ∧
      Continuous (fun p : E₁ × E₂ ↦ g p.1 p.2) := by
  obtain ⟨hL'0, _, hL'⟩ := joint_lipschitz_nonneg hL
  exact ⟨continuous_of_prod_lipschitz hL'0 fun p₁ p₂ ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hL' p₁.1 p₂.1 p₁.2 p₂.2),
    continuous_of_prod_lipschitz hL'0 fun p₁ p₂ ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hL' p₁.1 p₂.1 p₁.2 p₂.2)⟩

private lemma nonneg_of_linear_growth {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {c₁ : ℝ}
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖)) : 0 ≤ c₁ := by
  have h0 := hc₁ 0 0
  simp only [norm_zero, add_zero, mul_one] at h0
  linarith [norm_nonneg (f 0 0), norm_nonneg (g 0 0)]

/-- Quadratic drift norm bounds `‖f x y - x‖^2` and `‖g x y - y‖^2` from linear growth. -/
lemma drift_norm_sq_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {c₁ : ℝ}
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖)) (x : E₁) (y : E₂) :
    ‖f x y - x‖ ^ 2 ≤ 3 * (c₁ + 1) ^ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
      ‖g x y - y‖ ^ 2 ≤ 3 * (c₁ + 1) ^ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hc₁0 := nonneg_of_linear_growth hc₁
  have hsq : (1 + ‖x‖ + ‖y‖) ^ 2 ≤ 3 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simpa only [one_pow] using add_three_sq_le 1 ‖x‖ ‖y‖
  have h1 : ‖f x y - x‖ ^ 2 ≤ 3 * (c₁ + 1) ^ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hb : ‖f x y - x‖ ≤ (c₁ + 1) * (1 + ‖x‖ + ‖y‖) := by
      calc ‖f x y - x‖ ≤ ‖f x y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ c₁ * (1 + ‖x‖ + ‖y‖) + (1 + ‖x‖ + ‖y‖) := by
            linarith [hc₁ x y, norm_nonneg (g x y), norm_nonneg y]
        _ = (c₁ + 1) * (1 + ‖x‖ + ‖y‖) := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      ((mul_pow _ _ 2).le.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)))
  have h2 : ‖g x y - y‖ ^ 2 ≤ 3 * (c₁ + 1) ^ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hb : ‖g x y - y‖ ≤ (c₁ + 1) * (1 + ‖x‖ + ‖y‖) := by
      calc ‖g x y - y‖ ≤ ‖g x y‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ c₁ * (1 + ‖x‖ + ‖y‖) + (1 + ‖x‖ + ‖y‖) := by
            linarith [hc₁ x y, norm_nonneg (f x y), norm_nonneg x]
        _ = (c₁ + 1) * (1 + ‖x‖ + ‖y‖) := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      ((mul_pow _ _ 2).le.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)))
  exact ⟨h1, h2⟩

/-- Nonnegativity of the conditional quadratic variance constant `c₂` from the variance bound. -/
lemma nonneg_of_condExp_var_le {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {c₂ : ℝ}
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) : 0 ≤ c₂ := by
  have hnn : 0 ≤ᵐ[P] P[fun ω ↦ ‖M 0 ω‖ ^ 2 + ‖M' 0 ω‖ ^ 2 | ℱ 0] :=
    condExp_nonneg (ae_of_all P fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨ω, hω⟩ := ((hnn.and (hvar 0)).mono fun _ h ↦ h.1.trans h.2).exists
  exact nonneg_of_mul_nonneg_left hω (by positivity)

/-- Componentwise conditional quadratic variance bounds for `M k` and `M' k`. -/
lemma condExp_norm_sq_split {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {c₂ : ℝ}
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) (k : ℕ) :
    P[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] (fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) ∧
      P[fun ω ↦ ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
  have hM_int := (hM_L2 k).integrable_norm_pow (by norm_num)
  have hM'_int := (hM'_L2 k).integrable_norm_pow (by norm_num)
  refine ⟨(condExp_mono hM_int (hM_int.add hM'_int) (ae_of_all P fun ω ↦
      le_add_of_nonneg_right (sq_nonneg _))).trans (hvar k),
    (condExp_mono hM'_int (hM_int.add hM'_int) (ae_of_all P fun ω ↦
      le_add_of_nonneg_left (sq_nonneg _))).trans (hvar k)⟩

/-- `L²(P)` membership transferred via a pointwise linear norm bound. -/
lemma memLp_two_of_norm_le_linear {Ω E₁ E₂ F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → E₁} {y : Ω → E₂} {z : Ω → F} {C₁ C₂ : ℝ}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz_meas : AEStronglyMeasurable z P)
    (hz_le : ∀ ω, ‖z ω‖ ≤ C₁ * (1 + ‖x ω‖ + ‖y ω‖) + C₂) : MemLp z 2 P := by
  have hB : MemLp (fun ω ↦ |C₁| * (1 + ‖x ω‖ + ‖y ω‖) + |C₂|) 2 P :=
    (((memLp_const (1 : ℝ)).add hx.norm |>.add hy.norm).const_mul |C₁|).add (memLp_const |C₂|)
  refine hB.mono' hz_meas (ae_of_all P fun ω ↦ (hz_le ω).trans ?_)
  gcongr
  · exact le_abs_self C₁
  · exact le_abs_self C₂

/-- Feasibility and `(max L 0 / (1 - μ))`-Lipschitz stability of any projected fixed-point selector
`xHat` satisfying `P_X (f (xHat y) y) = xHat y`. -/
theorem norm_xHat_sub_le_and_mem {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    {P_X : E₁ → E₁} {X : Set E₁} (hP_mem : ∀ z, P_X z ∈ X)
    (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L : ℝ} (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {xHat : E₂ → E₁} (hxHat : ∀ y, P_X (f (xHat y) y) = xHat y) :
    (∀ y, xHat y ∈ X) ∧
      ∀ y₁ y₂, ‖xHat y₁ - xHat y₂‖ ≤ (max L 0 / (1 - μ)) * ‖y₁ - y₂‖ := by
  have hP_lip := lipschitz_of_inner_proj hP_mem hP_inner
  obtain ⟨_, _, hL'⟩ := joint_lipschitz_nonneg hL
  refine ⟨fun y ↦ by rw [← hxHat y]; exact hP_mem _, fun y₁ y₂ ↦ ?_⟩
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have htri : ‖xHat y₁ - xHat y₂‖ ≤ μ * ‖xHat y₁ - xHat y₂‖ + max L 0 * ‖y₁ - y₂‖ := by
    have hg := hL' (xHat y₂) (xHat y₂) y₁ y₂
    rw [sub_self, norm_zero, zero_add] at hg
    calc ‖xHat y₁ - xHat y₂‖ = ‖P_X (f (xHat y₁) y₁) - P_X (f (xHat y₂) y₂)‖ := by
          rw [hxHat y₁, hxHat y₂]
      _ ≤ ‖f (xHat y₁) y₁ - f (xHat y₂) y₂‖ := hP_lip _ _
      _ ≤ ‖f (xHat y₁) y₁ - f (xHat y₂) y₁‖ + ‖f (xHat y₂) y₁ - f (xHat y₂) y₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ μ * ‖xHat y₁ - xHat y₂‖ + max L 0 * ‖y₁ - y₂‖ :=
          add_le_add (hμ _ _ _) (by linarith [norm_nonneg (g (xHat y₂) y₁ - g (xHat y₂) y₂)])
  rw [div_mul_eq_mul_div, le_div_iff₀ h1μ]
  linarith

/-- Conditional orthogonality `P[c * ⟪U, M k⟫ | ℱ k] =ᵐ[P] 0` for `ℱ k`-measurable `U ∈ L²`. -/
lemma condExp_two_mul_inner_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → E} (hM_md : IsMartingaleDifference M ℱ P)
    {U : Ω → E} {k : ℕ} (hU_meas : StronglyMeasurable[ℱ k] U)
    (hU_L2 : MemLp U 2 P) (hM_L2 : MemLp (M k) 2 P) (c : ℝ) :
    P[fun ω ↦ c * ⟪U ω, M k ω⟫_ℝ | ℱ k] =ᵐ[P] 0 := by
  rw [show (fun ω ↦ c * ⟪U ω, M k ω⟫_ℝ) = c • fun ω ↦ ⟪U ω, M k ω⟫_ℝ by ext; simp]
  filter_upwards [condExp_smul c (fun ω ↦ ⟪U ω, M k ω⟫_ℝ) (ℱ k),
    hM_md.condExp_inner_left_ae_eq_zero hU_meas hU_L2 hM_L2] with ω h1 h2
  simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, smul_zero]

/-- Linearity of conditional expectation for `A + c₁ B + c₂ C + D + E` with `ℱ k`-measurable
`A` and zero-conditional-expectation `D, E`. -/
lemma condExp_lin_add_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k : ℕ}
    {A B C D E : Ω → ℝ} {c₁ c₂ : ℝ}
    (hA_meas : StronglyMeasurable[ℱ k] A) (hA_int : Integrable A P)
    (hB_int : Integrable B P) (hC_int : Integrable C P)
    (hD_int : Integrable D P) (hE_int : Integrable E P)
    (hD0 : P[D | ℱ k] =ᵐ[P] 0) (hE0 : P[E | ℱ k] =ᵐ[P] 0) :
    P[fun ω ↦ A ω + c₁ * B ω + c₂ * C ω + D ω + E ω | ℱ k] =ᵐ[P]
      fun ω ↦ A ω + c₁ * P[B | ℱ k] ω + c₂ * P[C | ℱ k] ω := by
  have hA_cond := condExp_of_stronglyMeasurable (ℱ.le k) hA_meas hA_int
  have ha1 := condExp_add
    (((hA_int.add (hB_int.const_mul c₁)).add (hC_int.const_mul c₂)).add hD_int) hE_int (ℱ k)
  have ha2 := condExp_add
    ((hA_int.add (hB_int.const_mul c₁)).add (hC_int.const_mul c₂)) hD_int (ℱ k)
  have ha3 := condExp_add (hA_int.add (hB_int.const_mul c₁)) (hC_int.const_mul c₂) (ℱ k)
  have ha4 := condExp_add hA_int (hB_int.const_mul c₁) (ℱ k)
  filter_upwards [ha1, ha2, ha3, ha4, condExp_smul (μ := P) c₁ B (ℱ k),
    condExp_smul (μ := P) c₂ C (ℱ k), hD0, hE0] with ω h1 h2 h3 h4 hb hc hd he
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h3 h4 hb hc hd he
  change P[fun x ↦ c₁ * B x | ℱ k] ω = c₁ * P[B | ℱ k] ω at hb
  change P[fun x ↦ c₂ * C x | ℱ k] ω = c₂ * P[C | ℱ k] ω at hc
  rw [show (fun ω ↦ A ω + c₁ * B ω + c₂ * C ω + D ω + E ω) =
      (((A + fun x ↦ c₁ * B x) + fun x ↦ c₂ * C x) + D) + E from rfl,
    h1, h2, h3, h4, hA_cond, hb, hc, hd, he, add_zero, add_zero]

/-- Composition of an adapted `L²` process with a Lipschitz map stays `ℱ k`-strongly measurable
and in `L²(P)`. -/
lemma lipschitz_adapted_memLp {Ω E₁ F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {φ : E₁ → F} {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ y₁ y₂, ‖φ y₁ - φ y₂‖ ≤ C * ‖y₁ - y₂‖)
    {z : ℕ → Ω → E₁} (hz_adp : StronglyAdapted ℱ z) (hz_L2 : ∀ k, MemLp (z k) 2 P) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ φ (z k ω)) ∧ MemLp (fun ω ↦ φ (z k ω)) 2 P := by
  let K : ℝ≥0 := ⟨C, hC⟩
  have hcont : Continuous φ := (LipschitzWith.of_dist_le_mul (K := K) fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hφ y₁ y₂).continuous
  have hm : StronglyMeasurable[ℱ k] (fun ω ↦ φ (z k ω)) := hcont.comp_stronglyMeasurable (hz_adp k)
  refine ⟨hm, memLp_two_of_norm_le_linear (C₁ := C) (C₂ := ‖φ 0‖) (memLp_const (0 : ℝ))
    (hz_L2 k) (hm.mono (ℱ.le k)).aestronglyMeasurable fun ω ↦ ?_⟩
  calc ‖φ (z k ω)‖ ≤ ‖φ (z k ω) - φ 0‖ + ‖φ 0‖ := norm_le_norm_sub_add _ _
    _ ≤ C * ‖z k ω - 0‖ + ‖φ 0‖ := by gcongr; exact hφ (z k ω) 0
    _ ≤ C * (1 + ‖(0 : ℝ)‖ + ‖z k ω‖) + ‖φ 0‖ := by
        rw [sub_zero, norm_zero, add_zero]; gcongr; linarith

/-- Adaptedness and `L²(P)` membership of `ω ↦ xHat (y k ω)`. -/
lemma xHat_adapted_memLp {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {P_X : E₁ → E₁} {X : Set E₁} (hP_mem : ∀ z, P_X z ∈ X)
    (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L : ℝ} (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {xHat : E₂ → E₁} (hxHat : ∀ y, P_X (f (xHat y) y) = xHat y)
    {y : ℕ → Ω → E₂} (hy_adp : StronglyAdapted ℱ y) (hy_L2 : ∀ k, MemLp (y k) 2 P) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ xHat (y k ω)) ∧
      MemLp (fun ω ↦ xHat (y k ω)) 2 P :=
  lipschitz_adapted_memLp (div_nonneg (le_max_right _ _) (sub_pos.mpr hμ1).le)
    (norm_xHat_sub_le_and_mem hP_mem hP_inner hμ1 hμ hL hxHat).2 hy_adp hy_L2 k

end SharedHelpers

/-! ### 3. Adaptedness, `L²`, and `X`-Membership Propagation -/

section Propagation

/-- Inductive propagation of `StronglyAdapted ℱ` and `MemLp · 2 P` along the unified
two-time-scale iteration. -/
theorem twoTimeScale_stronglyAdapted_and_memLp {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {P_X : E₁ → E₁} {X : Set E₁}
    (hP_mem : ∀ z, P_X z ∈ X)
    (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L c₁ : ℝ}
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {α β : ℕ → ℝ}
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = P_X (x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω + β k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P) :
    StronglyAdapted ℱ x ∧ StronglyAdapted ℱ y ∧
      (∀ k, MemLp (x k) 2 P) ∧ ∀ k, MemLp (y k) 2 P := by
  have hP_lip := lipschitz_of_inner_proj hP_mem hP_inner
  have hP_cont : Continuous P_X := (LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hP_lip x₁ x₂).continuous
  obtain ⟨hf_cont, hg_cont⟩ := continuous_prod_of_joint_lipschitz hL
  have hprop : ∀ k, StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (y k) ∧
      MemLp (x k) 2 P ∧ MemLp (y k) 2 P := by
    intro k
    induction k with
    | zero => exact ⟨hx_meas0, hy_meas0, hx_L2_0, hy_L2_0⟩
    | succ k ih =>
      obtain ⟨hxm, hym, hxl, hyl⟩ := ih
      have hxm' : StronglyMeasurable[ℱ (k + 1)] (x k) := hxm.mono (ℱ.mono (Nat.le_succ k))
      have hym' : StronglyMeasurable[ℱ (k + 1)] (y k) := hym.mono (ℱ.mono (Nat.le_succ k))
      have hfm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ f (x k ω) (y k ω)) :=
        hf_cont.comp_stronglyMeasurable (hxm'.prodMk hym')
      have hgm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ g (x k ω) (y k ω)) :=
        hg_cont.comp_stronglyMeasurable (hxm'.prodMk hym')
      have hzx_meas : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)) :=
        hxm'.add (((hfm.sub hxm').add (hM_md.stronglyMeasurable_succ k)).const_smul (α k))
      have hy_succ_meas : StronglyMeasurable[ℱ (k + 1)] (y (k + 1)) := by
        rw [show y (k + 1) = fun ω ↦ y k ω + β k • (g (x k ω) (y k ω) - y k ω + M' k ω) from
          funext (hy_rec k)]
        exact hym'.add (((hgm.sub hym').add (hM'_md.stronglyMeasurable_succ k)).const_smul (β k))
      have hx_succ_meas : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        rw [show x (k + 1) = fun ω ↦ P_X (x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)) from
          funext (hx_rec k)]
        exact hP_cont.comp_stronglyMeasurable hzx_meas
      have hf_L2 : MemLp (fun ω ↦ f (x k ω) (y k ω)) 2 P :=
        memLp_two_of_norm_le_linear (C₁ := c₁) (C₂ := 0) hxl hyl
          (hfm.mono (ℱ.le (k + 1))).aestronglyMeasurable fun ω ↦ by
            rw [add_zero]
            linarith [hc₁ (x k ω) (y k ω), norm_nonneg (g (x k ω) (y k ω))]
      have hg_L2 : MemLp (fun ω ↦ g (x k ω) (y k ω)) 2 P :=
        memLp_two_of_norm_le_linear (C₁ := c₁) (C₂ := 0) hxl hyl
          (hgm.mono (ℱ.le (k + 1))).aestronglyMeasurable fun ω ↦ by
            rw [add_zero]
            linarith [hc₁ (x k ω) (y k ω), norm_nonneg (f (x k ω) (y k ω))]
      have hzx_L2 :
          MemLp (fun ω ↦ x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)) 2 P :=
        hxl.add (((hf_L2.sub hxl).add (hM_L2 k)).const_smul (α k))
      have hx_succ_L2 : MemLp (x (k + 1)) 2 P := by
        rw [show x (k + 1) = fun ω ↦ P_X (x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)) from
          funext (hx_rec k)]
        refine memLp_two_of_norm_le_linear (C₁ := 1) (C₂ := ‖P_X 0‖) hzx_L2
          (memLp_const (0 : ℝ))
          ((hP_cont.comp_stronglyMeasurable hzx_meas).mono (ℱ.le (k + 1))).aestronglyMeasurable
          fun ω ↦ ?_
        set z := x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)
        calc ‖P_X z‖ = ‖(P_X z - P_X 0) + P_X 0‖ := by abel_nf
          _ ≤ ‖P_X z - P_X 0‖ + ‖P_X 0‖ := norm_add_le _ _
          _ ≤ ‖z - 0‖ + ‖P_X 0‖ := by gcongr; exact hP_lip z 0
          _ ≤ 1 * (1 + ‖z‖ + ‖(0 : ℝ)‖) + ‖P_X 0‖ := by
              rw [sub_zero, norm_zero, add_zero, one_mul]; linarith
      have hy_succ_L2 : MemLp (y (k + 1)) 2 P := by
        rw [show y (k + 1) = fun ω ↦ y k ω + β k • (g (x k ω) (y k ω) - y k ω + M' k ω) from
          funext (hy_rec k)]
        exact hyl.add (((hg_L2.sub hyl).add (hM'_L2 k)).const_smul (β k))
      exact ⟨hx_succ_meas, hy_succ_meas, hx_succ_L2, hy_succ_L2⟩
  exact ⟨fun k ↦ (hprop k).1, fun k ↦ (hprop k).2.1,
    fun k ↦ (hprop k).2.2.1, fun k ↦ (hprop k).2.2.2⟩

/-- Propagation of almost-everywhere `X`-membership from `k = 0` to all `k : ℕ`. -/
theorem twoTimeScale_mem_X {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [AddCommGroup E₁] [Module ℝ E₁]
    {P : Measure Ω} {P_X : E₁ → E₁} {X : Set E₁} (hP_mem : ∀ z, P_X z ∈ X)
    {f : E₁ → E₂ → E₁} {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {α : ℕ → ℝ}
    (hx_rec : ∀ k ω, x (k + 1) ω = P_X (x k ω + α k • (f (x k ω) (y k ω) - x k ω + M k ω)))
    (hx0_mem : ∀ᵐ ω ∂P, x 0 ω ∈ X) (k : ℕ) :
    ∀ᵐ ω ∂P, x k ω ∈ X := by
  cases k with
  | zero => exact hx0_mem
  | succ m => exact ae_of_all P fun ω ↦ by rw [hx_rec m ω]; exact hP_mem _

end Propagation

/-! ### 4. Technical Lemma -/

section TechnicalLemma

/-- Part (a) of the technical lemma: one-step conditional squared-norm drift bound for
`xHat (y (k + 1) ω) - xHat (y k ω)`. -/
theorem condExp_norm_fixedPoint_succ_sub_sq_le {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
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
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {β : ℕ → ℝ}
    (hx_adp : StronglyAdapted ℱ x) (hy_adp : StronglyAdapted ℱ y)
    (hx_L2 : ∀ k, MemLp (x k) 2 P) (hy_L2 : ∀ k, MemLp (y k) 2 P)
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω + β k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :
    ∃ ζ₁ > 0, ∀ k : ℕ,
      P[fun ω ↦ ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ (max L 0 / (1 - μ)) ^ 2 * ζ₁ * β k ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
  have hc₁0 := nonneg_of_linear_growth hc₁
  have hc₂0 := nonneg_of_condExp_var_le hvar
  obtain ⟨_, hxHat_lip⟩ := norm_xHat_sub_le_and_mem hP_mem hP_inner hμ1 hμ hL hxHat
  set L₀ : ℝ := max L 0 / (1 - μ)
  refine ⟨6 * (c₁ + 1) ^ 2 + 2 * c₂, by positivity, fun k ↦ ?_⟩
  have hxHat_L2 : ∀ m, MemLp (fun ω ↦ xHat (y m ω)) 2 P := fun m ↦
    (xHat_adapted_memLp hP_mem hP_inner hμ1 hμ hL hxHat hy_adp hy_L2 m).2
  have hdiff_int : Integrable (fun ω ↦ ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2) P :=
    ((hxHat_L2 (k + 1)).sub (hxHat_L2 k)).integrable_norm_pow (by norm_num)
  have hM'_int : Integrable (fun ω ↦ ‖M' k ω‖ ^ 2) P := (hM'_L2 k).integrable_norm_pow (by norm_num)
  have hbase_int : Integrable (fun ω ↦ 1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) P :=
    ((integrable_const (1 : ℝ)).add ((hx_L2 k).integrable_norm_pow (by norm_num))).add
      ((hy_L2 k).integrable_norm_pow (by norm_num))
  have hbase_meas : StronglyMeasurable[ℱ k] (fun ω ↦ 1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) :=
    (stronglyMeasurable_const.add ((hx_adp k).norm.pow 2)).add ((hy_adp k).norm.pow 2)
  let rhs : Ω → ℝ := fun ω ↦
    L₀ ^ 2 * β k ^ 2 * (6 * (c₁ + 1) ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) + 2 * ‖M' k ω‖ ^ 2)
  have hrhs_int : Integrable rhs P :=
    ((hbase_int.const_mul (6 * (c₁ + 1) ^ 2)).add (hM'_int.const_mul 2)).const_mul
      (L₀ ^ 2 * β k ^ 2)
  have hpt : ∀ ω, ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2 ≤ rhs ω := fun ω ↦ by
    have h1 : ‖xHat (y (k + 1) ω) - xHat (y k ω)‖ ^ 2 ≤ L₀ ^ 2 * ‖y (k + 1) ω - y k ω‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hxHat_lip _ _) 2).trans_eq (mul_pow _ _ 2)
    have h2 : ‖y (k + 1) ω - y k ω‖ ^ 2 ≤
        β k ^ 2 * (6 * (c₁ + 1) ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) + 2 * ‖M' k ω‖ ^ 2) := by
      rw [show y (k + 1) ω - y k ω = β k • (g (x k ω) (y k ω) - y k ω + M' k ω) by
          rw [hy_rec k ω]; abel,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := norm_add_sq_le_two_mul (g (x k ω) (y k ω) - y k ω) (M' k ω)
      have := (drift_norm_sq_le hc₁ (x k ω) (y k ω)).2
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by dsimp [rhs]; ring))
  have h0_ce : P[(0 : Ω → ℝ) | ℱ k] =ᵐ[P] 0 := by rw [condExp_zero]
  have hlin := condExp_lin_add_zero_ae
    (A := fun ω ↦ 6 * (c₁ + 1) ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))
    (B := fun ω ↦ ‖M' k ω‖ ^ 2) (C := 0) (D := 0) (E := 0) (c₁ := 2) (c₂ := 0)
    (hbase_meas.const_mul _) (hbase_int.const_mul _) hM'_int (integrable_zero _ _ _)
    (integrable_zero _ _ _) (integrable_zero _ _ _) h0_ce h0_ce
  filter_upwards [condExp_mono hdiff_int hrhs_int (ae_of_all P hpt),
    condExp_smul (L₀ ^ 2 * β k ^ 2)
      (fun ω ↦ 6 * (c₁ + 1) ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) + 2 * ‖M' k ω‖ ^ 2) (ℱ k),
    hlin, (condExp_norm_sq_split hM_L2 hM'_L2 hvar k).2] with ω hm hp hl hv
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul, add_zero] at hp hl
  have hle : P[rhs | ℱ k] ω ≤
      L₀ ^ 2 * (6 * (c₁ + 1) ^ 2 + 2 * c₂) * β k ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
    change P[rhs | ℱ k] ω = _ at hp
    rw [hp, hl]
    calc L₀ ^ 2 * β k ^ 2 * (6 * (c₁ + 1) ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) +
          2 * P[fun ω' ↦ ‖M' k ω'‖ ^ 2 | ℱ k] ω)
        ≤ L₀ ^ 2 * β k ^ 2 * (6 * (c₁ + 1) ^ 2 * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) +
            2 * (c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))) := by gcongr
      _ = _ := by ring
  exact hm.trans hle

/-- Part (b) of the technical lemma: deterministic quadratic comparison
`1 + ‖x‖^2 + ‖y‖^2 ≤ ζ₂ * (1 + ‖x - xHat y‖^2 + ‖y - yStar‖^2)`. -/
theorem one_add_norm_sq_add_norm_sq_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    {P_X : E₁ → E₁} {X : Set E₁} (hP_mem : ∀ z, P_X z ∈ X)
    (hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L : ℝ} (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {xHat : E₂ → E₁} (hxHat : ∀ y, P_X (f (xHat y) y) = xHat y) (yStar : E₂) :
    ∃ ζ₂ > 0, ∀ (x₀ : E₁) (y₀ : E₂),
      1 + ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 ≤ ζ₂ * (1 + ‖x₀ - xHat y₀‖ ^ 2 + ‖y₀ - yStar‖ ^ 2) := by
  obtain ⟨_, hxHat_lip⟩ := norm_xHat_sub_le_and_mem hP_mem hP_inner hμ1 hμ hL hxHat
  set L₀ : ℝ := max L 0 / (1 - μ)
  set ζ₂ : ℝ := max (1 + 3 * ‖xHat yStar‖ ^ 2 + 2 * ‖yStar‖ ^ 2) (max 3 (3 * L₀ ^ 2 + 2))
  have hc₀ : 1 + 3 * ‖xHat yStar‖ ^ 2 + 2 * ‖yStar‖ ^ 2 ≤ ζ₂ := le_max_left _ _
  have hc₁ : 3 ≤ ζ₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc₂ : 3 * L₀ ^ 2 + 2 ≤ ζ₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨ζ₂, by linarith, fun x₀ y₀ ↦ ?_⟩
  have hx_tri : ‖x₀‖ ≤ ‖x₀ - xHat y₀‖ + ‖xHat y₀ - xHat yStar‖ + ‖xHat yStar‖ := by
    calc ‖x₀‖ = ‖(x₀ - xHat y₀) + (xHat y₀ - xHat yStar) + xHat yStar‖ := by abel_nf
      _ ≤ ‖(x₀ - xHat y₀) + (xHat y₀ - xHat yStar)‖ + ‖xHat yStar‖ := norm_add_le _ _
      _ ≤ (‖x₀ - xHat y₀‖ + ‖xHat y₀ - xHat yStar‖) + ‖xHat yStar‖ := by
          gcongr; exact norm_add_le _ _
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hx_tri 2
  have h2 := add_three_sq_le ‖x₀ - xHat y₀‖ ‖xHat y₀ - xHat yStar‖ ‖xHat yStar‖
  have h3 : ‖xHat y₀ - xHat yStar‖ ^ 2 ≤ L₀ ^ 2 * ‖y₀ - yStar‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hxHat_lip y₀ yStar) 2).trans_eq (mul_pow _ _ 2)
  have hy_sq : ‖y₀‖ ^ 2 ≤ 2 * ‖y₀ - yStar‖ ^ 2 + 2 * ‖yStar‖ ^ 2 := by
    conv_lhs => rw [show y₀ = (y₀ - yStar) + yStar by abel]
    exact norm_add_sq_le_two_mul (y₀ - yStar) yStar
  nlinarith [sq_nonneg ‖x₀ - xHat y₀‖, sq_nonneg ‖y₀ - yStar‖]

end TechnicalLemma

end Papers.arxiv_2501_10806
