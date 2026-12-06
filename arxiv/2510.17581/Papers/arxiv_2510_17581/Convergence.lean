module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Inexact General Descent Method and Bounded Step-Size Convergence

Formalization of Sections 4.1–4.3.1 (`sections/conv_theory.tex`) of Macedo and Bueno (*An Inexact
General Descent Method with Applications in Differential Equation-Constrained Optimization*,
`arXiv:2510.17581v1`): coordinate-free inexact quadratic upper bound (Lemma 4.1), general
inexact descent directions (Eqs. (14a)-(14b)), one-step descent inequalities (Lemmas 4.2-4.3),
admissible interval nonemptiness, and global convergence under bounded step sizes (Theorem 4.3).

## Main declarations

* **Inexact quadratic upper bound (`InexactUpperBound`)**:
  `inexact_apply_le_add_inner_add_div_norm_sq`.
* **General descent directions and one-step descent (`OneStepDescent`)**:
  `IsGeneralDescentDir`, `isGeneralDescentDir_def`, `isGeneralDescentDir_iff`,
  `inexact_descent_lemma`, `igdmDiscr`, `igdmStepLower`, `igdmStepUpper`, `igdmDiscr_def`,
  `igdmStepLower_def`, `igdmStepUpper_def`, `igdmDiscr_pos`, `igdmStepLower_nonneg`,
  `igdmStepLower_lt_igdmStepUpper`, `igdmStepUpper_le`, `igdmStepLower_zero_beta`,
  `igdmStepUpper_zero_beta`, `inexact_descent_monotone_step`,
  `inexact_descent_monotone_of_mem_Ioo`.
* **Bounded step-size convergence (`BoundedSteps`)**:
  `igdm_bounded_step_interval_nonempty`, `igdm_bounded_step_monotone`,
  `igdm_bounded_step_sum_sq_le`, `igdm_bounded_step_summable_sq`,
  `igdm_bounded_step_tendsto_zero`, `igdm_bounded_step_tendsto_grad_zero`,
  `igdm_bounded_step_clusterPt_stationary`, `igdm_bounded_step_convergence`.

## Source correspondence

Corresponds to `sections/conv_theory.tex` (`arXiv:2510.17581v1`):

* Lemma 4.1 (`sections/conv_theory.tex:7-20`): `inexact_apply_le_add_inner_add_div_norm_sq`.
* General descent direction conditions (`Section 4.2, sections/conv_theory.tex:60-67`):
  `IsGeneralDescentDir`.
* Lemma 4.2 (`sections/conv_theory.tex:143-152`): `inexact_descent_lemma`.
* Lemma 4.3 (`sections/conv_theory.tex:175-198`, and open-interval remark `lines 208-210`):
  `igdmDiscr`, `igdmStepLower`, `igdmStepUpper`, `inexact_descent_monotone_step`,
  `inexact_descent_monotone_of_mem_Ioo`, `igdmStepLower_nonneg`,
  `igdmStepLower_lt_igdmStepUpper`, `igdmStepUpper_le`, `igdmStepLower_zero_beta`,
  `igdmStepUpper_zero_beta`.
* Theorem 4.3 (`sections/conv_theory.tex:231-246`): `igdm_bounded_step_interval_nonempty`,
  `igdm_bounded_step_monotone`, `igdm_bounded_step_summable_sq`,
  `igdm_bounded_step_tendsto_zero`, `igdm_bounded_step_tendsto_grad_zero`,
  `igdm_bounded_step_clusterPt_stationary`, `igdm_bounded_step_convergence`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Set TauCeti Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_17581

/-! ### 1. Inexact Quadratic Upper Bound -/

section InexactUpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Inexact quadratic upper bound**: for an `L`-smooth function `f : E → ℝ` with gradient
`grad : E → E` and an inexact gradient `g : E` satisfying `‖g - grad z‖ ≤ δ`, every `x : E`
satisfies `f x ≤ f z + ⟪g, x - z⟫_ℝ + (L + 1) / 2 * ‖x - z‖ ^ 2 + δ ^ 2 / 2`. -/
theorem inexact_apply_le_add_inner_add_div_norm_sq {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) {z g : E} {δ : ℝ}
    (herr : ‖g - grad z‖ ≤ δ) (x : E) :
    f x ≤ f z + ⟪g, x - z⟫_ℝ + (L + 1) / 2 * ‖x - z‖ ^ 2 + δ ^ 2 / 2 := by
  have hsmooth := hf.apply_le_add_inner_add_div_norm_sq z x
  have hdiff_nonneg : 0 ≤ ‖(grad z - g) - (x - z)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hdiff_nonneg
  have hinner_split : ⟪grad z, x - z⟫_ℝ = ⟪g, x - z⟫_ℝ + ⟪grad z - g, x - z⟫_ℝ := by
    rw [inner_sub_left]; ring
  have herr_sq : ‖grad z - g‖ ^ 2 ≤ δ ^ 2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) herr 2
  linarith

end InexactUpperBound

/-! ### 2. General Descent Directions and One-Step Descent Lemmas -/

section OneStepDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General descent direction condition for sequences of inexact gradients `g` and search
directions `s` with positive parameters `c₁, c₂ : ℝ`:
`c₁ * ‖g k‖ ^ 2 ≤ -⟪g k, s k⟫_ℝ` and `‖s k‖ ≤ c₂ * ‖g k‖` for all `k : ℕ`. -/
@[expose, nolint defsWithUnderscore] def IsGeneralDescentDir (g s : ℕ → E) (c₁ c₂ : ℝ) : Prop :=
  ∀ k : ℕ, c₁ * ‖g k‖ ^ 2 ≤ -⟪g k, s k⟫_ℝ ∧ ‖s k‖ ≤ c₂ * ‖g k‖

/-- Definitional unfolding of `IsGeneralDescentDir`. -/
theorem isGeneralDescentDir_def (g s : ℕ → E) (c₁ c₂ : ℝ) :
    IsGeneralDescentDir g s c₁ c₂ =
      ∀ k : ℕ, c₁ * ‖g k‖ ^ 2 ≤ -⟪g k, s k⟫_ℝ ∧ ‖s k‖ ≤ c₂ * ‖g k‖ :=
  rfl

/-- Characterization of `IsGeneralDescentDir`. -/
@[simp, grind =]
theorem isGeneralDescentDir_iff {g s : ℕ → E} {c₁ c₂ : ℝ} :
    IsGeneralDescentDir g s c₁ c₂ ↔
      ∀ k : ℕ, c₁ * ‖g k‖ ^ 2 ≤ -⟪g k, s k⟫_ℝ ∧ ‖s k‖ ≤ c₂ * ‖g k‖ :=
  Iff.rfl

/-- **Inexact one-step descent lemma**: along a trajectory `z (k + 1) = z k + t k • s k` with
positive step sizes `t k > 0`, descent directions `(c₁, c₂)`, and error bounds
`‖g k - grad (z k)‖ ≤ δ k`, one has
`f (z (k + 1)) ≤ f (z k) - t k * (c₁ - c₂ ^ 2 * ((L + 1) * t k / 2)) * ‖g k‖ ^ 2 + δ k ^ 2 / 2`.
-/
theorem inexact_descent_lemma {L c₁ c₂ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) {z g s : ℕ → E} {t δ : ℕ → ℝ}
    (hstep : ∀ k, z (k + 1) = z k + t k • s k) (ht_pos : ∀ k, 0 < t k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k) (k : ℕ) :
    f (z (k + 1)) ≤
      f (z k) - t k * (c₁ - c₂ ^ 2 * ((L + 1) * t k / 2)) * ‖g k‖ ^ 2 + δ k ^ 2 / 2 := by
  have hub := inexact_apply_le_add_inner_add_div_norm_sq hf (herr k) (z (k + 1))
  have hdiff : z (k + 1) - z k = t k • s k := by rw [hstep k, add_sub_cancel_left]
  rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (ht_pos k).le] at hub
  have hdir_k := hdir k
  have hc1 : t k * ⟪g k, s k⟫_ℝ ≤ t k * (-c₁ * ‖g k‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [hdir_k.1]) (ht_pos k).le
  have hsnorm : ‖s k‖ ^ 2 ≤ (c₂ * ‖g k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdir_k.2 2
  have hL'_nonneg : 0 ≤ (L + 1) / 2 := by linarith [hf.nonneg]
  have hsq_bound :
      (L + 1) / 2 * (t k * ‖s k‖) ^ 2 ≤ (L + 1) / 2 * (t k * (c₂ * ‖g k‖)) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hL'_nonneg
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hsnorm (sq_nonneg _)
  linarith

/-- Discriminant `Δ = c₁ ^ 2 - (L + 1) * c₂ ^ 2 * β ^ 2` for the admissible step-size interval
under relative gradient error `δ k ≤ β * ‖g k‖`. -/
@[expose, nolint defsWithUnderscore] def igdmDiscr (L c₁ c₂ β : ℝ) : ℝ :=
  c₁ ^ 2 - (L + 1) * c₂ ^ 2 * β ^ 2

/-- Definitional unfolding of `igdmDiscr`. -/
theorem igdmDiscr_def (L c₁ c₂ β : ℝ) :
    igdmDiscr L c₁ c₂ β = c₁ ^ 2 - (L + 1) * c₂ ^ 2 * β ^ 2 :=
  rfl

/-- Lower endpoint `t₁ = (c₁ - √Δ) / (c₂ ^ 2 * (L + 1))` of the admissible step-size interval. -/
@[expose, nolint defsWithUnderscore] noncomputable def igdmStepLower (L c₁ c₂ β : ℝ) : ℝ :=
  (c₁ - Real.sqrt (igdmDiscr L c₁ c₂ β)) / (c₂ ^ 2 * (L + 1))

/-- Definitional unfolding of `igdmStepLower`. -/
theorem igdmStepLower_def (L c₁ c₂ β : ℝ) :
    igdmStepLower L c₁ c₂ β = (c₁ - Real.sqrt (igdmDiscr L c₁ c₂ β)) / (c₂ ^ 2 * (L + 1)) :=
  rfl

/-- Upper endpoint `t₂ = (c₁ + √Δ) / (c₂ ^ 2 * (L + 1))` of the admissible step-size interval. -/
@[expose, nolint defsWithUnderscore] noncomputable def igdmStepUpper (L c₁ c₂ β : ℝ) : ℝ :=
  (c₁ + Real.sqrt (igdmDiscr L c₁ c₂ β)) / (c₂ ^ 2 * (L + 1))

/-- Definitional unfolding of `igdmStepUpper`. -/
theorem igdmStepUpper_def (L c₁ c₂ β : ℝ) :
    igdmStepUpper L c₁ c₂ β = (c₁ + Real.sqrt (igdmDiscr L c₁ c₂ β)) / (c₂ ^ 2 * (L + 1)) :=
  rfl

/-- Positivity of the discriminant `igdmDiscr L c₁ c₂ β` for `0 ≤ L`, `0 < c₁`, `0 < c₂`, and
`0 ≤ β < c₁ / (c₂ * √(L + 1))`. -/
theorem igdmDiscr_pos {L c₁ c₂ β : ℝ} (hL : 0 ≤ L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1))) :
    0 < igdmDiscr L c₁ c₂ β := by
  have hL' : 0 < L + 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (L + 1) := Real.sqrt_pos.2 hL'
  have hden_pos : 0 < c₂ * Real.sqrt (L + 1) := mul_pos hc₂ hsqrt_pos
  have hmul_lt : β * (c₂ * Real.sqrt (L + 1)) < c₁ := (lt_div_iff₀ hden_pos).1 hβ_lt
  have hsq_lt : (β * (c₂ * Real.sqrt (L + 1))) ^ 2 < c₁ ^ 2 :=
    sq_lt_sq' (by nlinarith) hmul_lt
  have hsq_eq : (β * (c₂ * Real.sqrt (L + 1))) ^ 2 = (L + 1) * c₂ ^ 2 * β ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hL'.le]
    ring
  rw [igdmDiscr_def]
  linarith

/-- Nonnegativity of `igdmStepLower L c₁ c₂ β`. -/
theorem igdmStepLower_nonneg {L c₁ c₂ β : ℝ} (hL : 0 ≤ L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 ≤ igdmStepLower L c₁ c₂ β := by
  have hL' : 0 < L + 1 := by linarith
  have hsqrt_le : Real.sqrt (igdmDiscr L c₁ c₂ β) ≤ c₁ := by
    refine Real.sqrt_le_iff.2 ⟨hc₁.le, ?_⟩
    rw [igdmDiscr_def]
    have hnn : 0 ≤ (L + 1) * c₂ ^ 2 * β ^ 2 := by positivity
    linarith
  rw [igdmStepLower_def, le_div_iff₀ (mul_pos (sq_pos_of_pos hc₂) hL')]
  linarith

/-- Strict ordering `igdmStepLower L c₁ c₂ β < igdmStepUpper L c₁ c₂ β`. -/
theorem igdmStepLower_lt_igdmStepUpper {L c₁ c₂ β : ℝ} (hL : 0 ≤ L) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1))) :
    igdmStepLower L c₁ c₂ β < igdmStepUpper L c₁ c₂ β := by
  have hL' : 0 < L + 1 := by linarith
  have hΔ : 0 < igdmDiscr L c₁ c₂ β := igdmDiscr_pos hL hc₁ hc₂ hβ_nonneg hβ_lt
  have hsqrt_pos : 0 < Real.sqrt (igdmDiscr L c₁ c₂ β) := Real.sqrt_pos.2 hΔ
  rw [igdmStepLower_def, igdmStepUpper_def]
  exact div_lt_div_of_pos_right (by linarith) (mul_pos (sq_pos_of_pos hc₂) hL')

/-- Upper bound `igdmStepUpper L c₁ c₂ β ≤ 2 * c₁ / (c₂ ^ 2 * (L + 1))`. -/
theorem igdmStepUpper_le {L c₁ c₂ β : ℝ} (hL : 0 ≤ L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    igdmStepUpper L c₁ c₂ β ≤ 2 * c₁ / (c₂ ^ 2 * (L + 1)) := by
  have hL' : 0 < L + 1 := by linarith
  have hsqrt_le : Real.sqrt (igdmDiscr L c₁ c₂ β) ≤ c₁ := by
    refine Real.sqrt_le_iff.2 ⟨hc₁.le, ?_⟩
    rw [igdmDiscr_def]
    have hnn : 0 ≤ (L + 1) * c₂ ^ 2 * β ^ 2 := by positivity
    linarith
  rw [igdmStepUpper_def, div_le_div_iff_of_pos_right (mul_pos (sq_pos_of_pos hc₂) hL')]
  linarith

/-- Exact-gradient boundary evaluation `igdmStepLower L c₁ c₂ 0 = 0` when `0 < c₁`. -/
@[simp]
theorem igdmStepLower_zero_beta (L : ℝ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (c₂ : ℝ) :
    igdmStepLower L c₁ c₂ 0 = 0 := by
  rw [igdmStepLower_def, igdmDiscr_def]
  simp [Real.sqrt_sq hc₁]

/-- Exact-gradient boundary evaluation `igdmStepUpper L c₁ c₂ 0 = 2 * c₁ / (c₂ ^ 2 * (L + 1))`. -/
@[simp]
theorem igdmStepUpper_zero_beta (L : ℝ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (c₂ : ℝ) :
    igdmStepUpper L c₁ c₂ 0 = 2 * c₁ / (c₂ ^ 2 * (L + 1)) := by
  rw [igdmStepUpper_def, igdmDiscr_def]
  simp [Real.sqrt_sq hc₁, two_mul]

/-- **Interval-constrained monotonic descent lemma**: when `δ k ≤ β * ‖g k‖` with
`0 ≤ β < c₁ / (c₂ * √(L + 1))`, each iterate satisfies
`f (z (k + 1)) ≤ f (z k) - c₂ ^ 2 * ((L + 1) / 2) * (t k - t₁) * (t₂ - t k) * ‖g k‖ ^ 2`. -/
theorem inexact_descent_monotone_step {L c₁ c₂ β : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1)))
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (ht_pos : ∀ k, 0 < t k) (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖) (k : ℕ) :
    f (z (k + 1)) ≤
      f (z k) -
        c₂ ^ 2 * ((L + 1) / 2) *
          (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) * ‖g k‖ ^ 2 := by
  have hidl := inexact_descent_lemma hf hstep ht_pos hdir herr k
  have hδ_sq : δ k ^ 2 ≤ (β * ‖g k‖) ^ 2 :=
    pow_le_pow_left₀ (hδ_nonneg k) (hrel k) 2
  have hL' : 0 < L + 1 := by linarith [hf.nonneg]
  have hΔ : 0 < igdmDiscr L c₁ c₂ β := igdmDiscr_pos hf.nonneg hc₁ hc₂ hβ_nonneg hβ_lt
  have hsqrt_sq : Real.sqrt (igdmDiscr L c₁ c₂ β) ^ 2 = igdmDiscr L c₁ c₂ β :=
    Real.sq_sqrt hΔ.le
  have hden : c₂ ^ 2 * (L + 1) ≠ 0 := (mul_pos (sq_pos_of_pos hc₂) hL').ne'
  have hpoly :
      c₂ ^ 2 * ((L + 1) / 2) *
          (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) =
        t k * (c₁ - c₂ ^ 2 * ((L + 1) * t k / 2)) - β ^ 2 / 2 := by
    rw [igdmStepLower_def, igdmStepUpper_def]
    field_simp [hden]
    have hdiscr : c₁ ^ 2 - Real.sqrt (igdmDiscr L c₁ c₂ β) ^ 2 = (L + 1) * c₂ ^ 2 * β ^ 2 := by
      rw [hsqrt_sq, igdmDiscr_def]; ring
    nlinarith [hdiscr]
  rw [hpoly]
  have h1 : δ k ^ 2 / 2 ≤ β ^ 2 / 2 * ‖g k‖ ^ 2 := by
    nlinarith [hδ_sq]
  nlinarith

/-- Whenever `t k` lies in the open admissible interval `(t₁, t₂)`, the objective decreases
monotonically: `f (z (k + 1)) ≤ f (z k)`. -/
theorem inexact_descent_monotone_of_mem_Ioo {L c₁ c₂ β : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1)))
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_pos : ∀ k, 0 < t k)
    (hk_mem : ∀ k, t k ∈ Set.Ioo (igdmStepLower L c₁ c₂ β) (igdmStepUpper L c₁ c₂ β)) (k : ℕ) :
    f (z (k + 1)) ≤ f (z k) := by
  have hmono := inexact_descent_monotone_step hf hc₁ hc₂ hβ_nonneg hβ_lt hstep ht_pos hdir
    hδ_nonneg herr hrel k
  have h1 : 0 < t k - igdmStepLower L c₁ c₂ β := sub_pos.mpr (hk_mem k).1
  have h2 : 0 < igdmStepUpper L c₁ c₂ β - t k := sub_pos.mpr (hk_mem k).2
  have hL' : 0 ≤ (L + 1) / 2 := by linarith [hf.nonneg]
  have hcoeff : 0 ≤ c₂ ^ 2 * ((L + 1) / 2) *
      (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) := by
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hL') (mul_pos h1 h2).le
  nlinarith [sq_nonneg ‖g k‖]

end OneStepDescent

/-! ### 3. Global Convergence Under Bounded Step Sizes -/

section BoundedSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonemptiness and strict positivity of the shrunk admissible interval `[t₁ + γ, t₂ - γ]` for
every `γ ∈ Set.Ioc 0 ((t₂ - t₁) / 2)`. -/
theorem igdm_bounded_step_interval_nonempty {L c₁ c₂ β γ : ℝ}
    (hL : 0 ≤ L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1)))
    (hγ : γ ∈ Set.Ioc 0 ((igdmStepUpper L c₁ c₂ β - igdmStepLower L c₁ c₂ β) / 2)) :
    (Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ) ∩
      Set.Ioi 0).Nonempty := by
  refine ⟨(igdmStepLower L c₁ c₂ β + igdmStepUpper L c₁ c₂ β) / 2,
    ⟨by linarith [hγ.2], by linarith [hγ.2]⟩, ?_⟩
  have hnn := igdmStepLower_nonneg (β := β) hL hc₁ hc₂
  have hlt := igdmStepLower_lt_igdmStepUpper hL hc₁ hc₂ hβ_nonneg hβ_lt
  rw [Set.mem_Ioi]
  linarith

/-- Under bounded step sizes `t k ∈ [t₁ + γ, t₂ - γ]` with relative gradient error control
`δ k ≤ β * ‖g k‖`, the objective values are nonincreasing: `f (z (k + 1)) ≤ f (z k)`. -/
theorem igdm_bounded_step_monotone {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1)))
    (hγ_pos : 0 < γ)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ))
    (k : ℕ) :
    f (z (k + 1)) ≤ f (z k) := by
  have ht_pos : ∀ j, 0 < t j := fun j ↦
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos (igdmStepLower_nonneg hf.nonneg hc₁ hc₂) hγ_pos)
      (ht_mem j).1
  have hmono := inexact_descent_monotone_step hf hc₁ hc₂ hβ_nonneg hβ_lt hstep ht_pos hdir
    hδ_nonneg herr hrel k
  have h1 : γ ≤ t k - igdmStepLower L c₁ c₂ β := by linarith [(ht_mem k).1]
  have h2 : γ ≤ igdmStepUpper L c₁ c₂ β - t k := by linarith [(ht_mem k).2]
  have hprod : γ ^ 2 ≤ (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) := by
    nlinarith
  have hL' : 0 ≤ (L + 1) / 2 := by linarith [hf.nonneg]
  have hprod_nonneg : 0 ≤ (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) :=
    le_trans (sq_nonneg γ) hprod
  have hcoeff : 0 ≤ c₂ ^ 2 * ((L + 1) / 2) *
      (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) := by
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hL') hprod_nonneg
  nlinarith [sq_nonneg ‖g k‖]

/-- Finite telescoping upper bound for `∑ k ∈ Finset.range K, ‖g k‖ ^ 2` under bounded step
sizes. -/
theorem igdm_bounded_step_sum_sq_le {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_nonneg : 0 ≤ β) (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1)))
    (hγ_pos : 0 < γ)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ))
    (K : ℕ) :
    (L + 1) * c₂ ^ 2 * γ ^ 2 / 2 * (∑ k ∈ Finset.range K, ‖g k‖ ^ 2) ≤ f (z 0) - f (z K) := by
  have ht_pos : ∀ j, 0 < t j := fun j ↦
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos (igdmStepLower_nonneg hf.nonneg hc₁ hc₂) hγ_pos)
      (ht_mem j).1
  have hstep_le : ∀ k, (L + 1) * c₂ ^ 2 * γ ^ 2 / 2 * ‖g k‖ ^ 2 ≤ f (z k) - f (z (k + 1)) := by
    intro k
    have hmono := inexact_descent_monotone_step hf hc₁ hc₂ hβ_nonneg hβ_lt hstep ht_pos hdir
      hδ_nonneg herr hrel k
    have h1 : γ ≤ t k - igdmStepLower L c₁ c₂ β := by linarith [(ht_mem k).1]
    have h2 : γ ≤ igdmStepUpper L c₁ c₂ β - t k := by linarith [(ht_mem k).2]
    have hprod : γ ^ 2 ≤ (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) := by
      nlinarith
    have hL' : 0 ≤ (L + 1) / 2 := by linarith [hf.nonneg]
    have hmul :
        c₂ ^ 2 * ((L + 1) / 2) * γ ^ 2 ≤
          c₂ ^ 2 * ((L + 1) / 2) *
            (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) := by
      have : c₂ ^ 2 * ((L + 1) / 2) * γ ^ 2 ≤
          c₂ ^ 2 * ((L + 1) / 2) *
            ((t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg _) hL')
      linarith
    have hmul2 :
        (L + 1) * c₂ ^ 2 * γ ^ 2 / 2 * ‖g k‖ ^ 2 ≤
          c₂ ^ 2 * ((L + 1) / 2) *
            (t k - igdmStepLower L c₁ c₂ β) * (igdmStepUpper L c₁ c₂ β - t k) * ‖g k‖ ^ 2 := by
      have : c₂ ^ 2 * ((L + 1) / 2) * γ ^ 2 = (L + 1) * c₂ ^ 2 * γ ^ 2 / 2 := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    linarith
  calc
    (L + 1) * c₂ ^ 2 * γ ^ 2 / 2 * (∑ k ∈ Finset.range K, ‖g k‖ ^ 2)
        = ∑ k ∈ Finset.range K, ((L + 1) * c₂ ^ 2 * γ ^ 2 / 2 * ‖g k‖ ^ 2) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range K, (f (z k) - f (z (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep_le k
    _ = f (z 0) - f (z K) := by
          simpa using Finset.sum_range_sub' (fun k ↦ f (z k)) K

/-- Square-summability of the inexact gradients `∑' k, ‖g k‖ ^ 2` when `f` is bounded below
under bounded step sizes. -/
theorem igdm_bounded_step_summable_sq {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_nonneg : 0 ≤ β)
    (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1))) (hγ_pos : 0 < γ)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ)) :
    Summable (fun k ↦ ‖g k‖ ^ 2) := by
  obtain ⟨m, hm⟩ := hf_bdd
  have hL' : 0 < L + 1 := by linarith [hf.nonneg]
  have hconst_pos : 0 < (L + 1) * c₂ ^ 2 * γ ^ 2 / 2 := by positivity
  refine summable_of_sum_range_le (fun k ↦ sq_nonneg _) (c := (f (z 0) - m) /
    ((L + 1) * c₂ ^ 2 * γ ^ 2 / 2)) fun K ↦ ?_
  rw [le_div_iff₀' hconst_pos]
  have htel := igdm_bounded_step_sum_sq_le hf hc₁ hc₂ hβ_nonneg hβ_lt hγ_pos hstep hdir
    hδ_nonneg herr hrel ht_mem K
  have hmK : m ≤ f (z K) := hm ⟨z K, rfl⟩
  linarith

/-- Global convergence of the inexact gradients `g k → 0` under bounded step sizes. -/
theorem igdm_bounded_step_tendsto_zero {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_nonneg : 0 ≤ β)
    (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1))) (hγ_pos : 0 < γ)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ)) :
    Tendsto g atTop (𝓝 0) := by
  have hsum := igdm_bounded_step_summable_sq hf hf_bdd hc₁ hc₂ hβ_nonneg hβ_lt hγ_pos
    hstep hdir hδ_nonneg herr hrel ht_mem
  have hsq0 : Tendsto (fun k ↦ ‖g k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq0 (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_sq : ‖g k‖ ^ 2 < ε ^ 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖g k‖)] using hN k hk
  rw [dist_zero_right]
  nlinarith [norm_nonneg (g k)]

/-- Global convergence of the exact gradients `grad (z k) → 0` under bounded step sizes. -/
theorem igdm_bounded_step_tendsto_grad_zero {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_nonneg : 0 ≤ β)
    (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1))) (hγ_pos : 0 < γ)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ)) :
    Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) := by
  have hg0 := igdm_bounded_step_tendsto_zero hf hf_bdd hc₁ hc₂ hβ_nonneg hβ_lt hγ_pos
    hstep hdir hδ_nonneg herr hrel ht_mem
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg0 ⊢
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hg0.const_mul (1 + β))
  calc
    ‖grad (z k)‖ = ‖(grad (z k) - g k) + g k‖ := by abel_nf
    _ ≤ ‖grad (z k) - g k‖ + ‖g k‖ := norm_add_le _ _
    _ = ‖g k - grad (z k)‖ + ‖g k‖ := by rw [norm_sub_rev]
    _ ≤ δ k + ‖g k‖ := add_le_add (herr k) le_rfl
    _ ≤ β * ‖g k‖ + ‖g k‖ := add_le_add (hrel k) le_rfl
    _ = (1 + β) * ‖g k‖ := by ring

/-- Every cluster point `zStar` of the bounded-step-size IGDM sequence is stationary:
`grad zStar = 0`. -/
theorem igdm_bounded_step_clusterPt_stationary {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_nonneg : 0 ≤ β)
    (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1))) (hγ_pos : 0 < γ)
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ))
    {zStar : E} (hz : MapClusterPt zStar atTop z) :
    grad zStar = 0 := by
  have hgrad0 := igdm_bounded_step_tendsto_grad_zero hf hf_bdd hc₁ hc₂ hβ_nonneg hβ_lt hγ_pos
    hstep hdir hδ_nonneg herr hrel ht_mem
  have hclust : MapClusterPt (grad zStar) atTop (fun k ↦ grad (z k)) :=
    hz.map hf.continuous_grad.continuousAt tendsto_map
  have hne : NeBot (𝓝 (grad zStar) ⊓ 𝓝 (0 : E)) :=
    hclust.neBot.mono (inf_le_inf_left _ hgrad0)
  exact eq_of_nhds_neBot hne

/-- **Bounded Step-Size IGDM Convergence**: under `γ ∈ (0, (t₂ - t₁) / 2]` and bounded step
sizes `t k ∈ [t₁ + γ, t₂ - γ]`, the iterates yield monotone objective descent, both `g k → 0`
and `grad (z k) → 0`, and every cluster point of `z` is stationary. -/
theorem igdm_bounded_step_convergence {L c₁ c₂ β γ : ℝ} {f : E → ℝ} {grad : E → E}
    (hf : HasLipschitzGrad L f grad) (hf_bdd : BddBelow (Set.range f))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_nonneg : 0 ≤ β)
    (hβ_lt : β < c₁ / (c₂ * Real.sqrt (L + 1)))
    (hγ : γ ∈ Set.Ioc 0 ((igdmStepUpper L c₁ c₂ β - igdmStepLower L c₁ c₂ β) / 2))
    {z g s : ℕ → E} {t δ : ℕ → ℝ} (hstep : ∀ k, z (k + 1) = z k + t k • s k)
    (hdir : IsGeneralDescentDir g s c₁ c₂)
    (hδ_nonneg : ∀ k, 0 ≤ δ k) (herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k)
    (hrel : ∀ k, δ k ≤ β * ‖g k‖)
    (ht_mem : ∀ k, t k ∈ Set.Icc (igdmStepLower L c₁ c₂ β + γ) (igdmStepUpper L c₁ c₂ β - γ)) :
    (∀ k, f (z (k + 1)) ≤ f (z k)) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 :=
  ⟨igdm_bounded_step_monotone hf hc₁ hc₂ hβ_nonneg hβ_lt hγ.1 hstep hdir hδ_nonneg herr hrel
      ht_mem,
    igdm_bounded_step_tendsto_zero hf hf_bdd hc₁ hc₂ hβ_nonneg hβ_lt hγ.1 hstep hdir hδ_nonneg
      herr hrel ht_mem,
    igdm_bounded_step_tendsto_grad_zero hf hf_bdd hc₁ hc₂ hβ_nonneg hβ_lt hγ.1 hstep hdir
      hδ_nonneg herr hrel ht_mem,
    fun _ hz ↦ igdm_bounded_step_clusterPt_stationary hf hf_bdd hc₁ hc₂ hβ_nonneg hβ_lt hγ.1
      hstep hdir hδ_nonneg herr hrel ht_mem hz⟩

end BoundedSteps

end Papers.arxiv_2510_17581

end
