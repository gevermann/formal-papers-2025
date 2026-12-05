module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Papers.arxiv_2512_18330.EstimatorUnbiased

import TauCeti.Probability.Distributions.Gaussian.OddMoments
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Second-Moment Bounds and Conditional Expectation Bridges for the Gradient Estimator

This module formalizes the second-moment half of Lemma 1 and the
conditional-expectation bounds `\eqref{eq:lem}` of Tatiana Tatarenko and Lucas Wey Hacker,
*"Learning Generalized Nash Equilibria in Non-Monotone Games with Quadratic Costs"*
(`arXiv:2512.18330v1`):

1. **Orthogonal second-moment decomposition**: By odd symmetry of `quadBiasPart` in `(ξ_x, ξ_λ)`,
   `E[‖gradEst Γ σ δ z w‖^2] = E[‖mainPart Γ z w‖^2] + δ^2 E[‖quadBiasPart Γ w‖^2]`.
2. **Quadratic second-moment representation**: `z ↦ E[‖mainPart Γ z w‖^2]` is a continuous
   quadratic function `B z z + ℓ z + c₀` bounded above by `C₁ ‖z‖^2 + C₂`.
3. **Coercive gap bound (`\eqref{eq:lem}`)**: When `Γ` admits a GNE and `ker(G) = ⊥`
   (equivalently `F(z) → ∞` as `‖z‖ → ∞`), `E[‖gradEst Γ σ δ z w‖^2] ≤ M (F(z) + δ^2)` for a
   uniform constant `M > 0`.
4. **Conditional expectation bridges**: Conditional unbiasedness, gradient inner-product identity,
   and conditional second-moment identity along independent Gaussian innovations.

## Main declarations

- `Papers.arxiv_2512_18330.integral_norm_sq_gradEstXBlock`,
  `Papers.arxiv_2512_18330.integral_norm_sq_gradEstLamBlock`,
  `Papers.arxiv_2512_18330.integral_norm_sq_gradEst`: exact `O(δ^2)` orthogonal second-moment
  decompositions.
- `Papers.arxiv_2512_18330.exists_quad_eq_and_le_integral_norm_sq_gradEst`: quadratic
  representation and `C₁ ‖z‖^2 + C₂ + δ^2 C_bias` upper bound.
- `Papers.arxiv_2512_18330.exists_integral_norm_sq_gradEst_le_gap_add_sq`: uniform
  `M (F(z) + δ^2)` bound when `ker(G) = ⊥`.
- `Papers.arxiv_2512_18330.condExp_gradEst_ae_eq`,
  `Papers.arxiv_2512_18330.condExp_inner_gapGrad_gradEst_ae_eq`,
  `Papers.arxiv_2512_18330.condExp_norm_sq_gradEst_ae_eq`: conditional expectation identities
  along independent Gaussian innovations.

## Source correspondence

Anchored to `main.tex`:

- `\label{lem:grEst}`: `Papers.arxiv_2512_18330.integral_norm_sq_gradEstXBlock`,
  `Papers.arxiv_2512_18330.integral_norm_sq_gradEstLamBlock`,
  `Papers.arxiv_2512_18330.exists_quad_eq_and_le_integral_norm_sq_gradEst`.
- `\eqref{eq:lem}`: `Papers.arxiv_2512_18330.condExp_gradEst_ae_eq`,
  `Papers.arxiv_2512_18330.exists_integral_norm_sq_gradEst_le_gap_add_sq`,
  `Papers.arxiv_2512_18330.condExp_norm_sq_gradEst_ae_eq`.

## Formalization Notes

In `\eqref{eq:lem}` (`main.tex:546`), the bound `E_t[‖ζ(t)‖^2] ≤ M (F(z(t)) + δ^2)` requires
coercivity `ker(G) = ⊥` (`F(z) → ∞` as `‖z‖ → ∞`, invoked at `main.tex:556`); when `ker(G) ≠ ⊥`,
`F(z)` vanishes identically along `z^* + ker(G)` while the second moment grows quadratically.
See `Papers.arxiv_2512_18330.exists_counterexample_second_moment_gap_bound` in
`MainConvergence.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace WithLp Filter Topology
open scoped ENNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2512_18330

/-! ### Orthogonal Second-Moment Expansion and Quadratic Bound -/

section SecondMoments

variable {n d : ℕ} {m : Fin n → ℕ}

private lemma integral_prod_eq_zero_of_odd_stdGaussian
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} (hf : ∀ p, f (-p) = -f p) :
    ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) = 0 := by
  have hneg₁ : MeasurePreserving (MeasurableEquiv.neg E₁) (stdGaussian E₁) (stdGaussian E₁) :=
    ⟨(MeasurableEquiv.neg E₁).measurable,
      IsGaussian.map_neg_eq_self (stdGaussian E₁) integral_id_stdGaussian⟩
  have hneg₂ : MeasurePreserving (MeasurableEquiv.neg E₂) (stdGaussian E₂) (stdGaussian E₂) :=
    ⟨(MeasurableEquiv.neg E₂).measurable,
      IsGaussian.map_neg_eq_self (stdGaussian E₂) integral_id_stdGaussian⟩
  let e : E₁ × E₂ ≃ᵐ E₁ × E₂ := (MeasurableEquiv.neg E₁).prodCongr (MeasurableEquiv.neg E₂)
  have hmp : MeasurePreserving e
      ((stdGaussian E₁).prod (stdGaussian E₂)) ((stdGaussian E₁).prod (stdGaussian E₂)) :=
    hneg₁.prod hneg₂
  have heq : ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
      ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by
    calc
      ∫ p, f (e p) ∂((stdGaussian E₁).prod (stdGaussian E₂)) =
          ∫ p, f p ∂(((stdGaussian E₁).prod (stdGaussian E₂)).map e) :=
        (integral_map_equiv e f).symm
      _ = ∫ p, f p ∂((stdGaussian E₁).prod (stdGaussian E₂)) := by rw [hmp.map_eq]
  have hfun : (fun p : E₁ × E₂ ↦ f (e p)) = fun p ↦ -f p := funext fun p ↦ hf p
  rw [hfun, integral_neg] at heq
  rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq
  exact (smul_eq_zero.1 heq).resolve_left two_ne_zero

private lemma exists_quad_eq_and_le_integral_norm_sq_affine_noise
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E × NoiseSpace n d m → F} {L : NoiseSpace n d m → E →L[ℝ] F}
    {c : NoiseSpace n d m → F} {CL Cc : ℝ} {kL₁ kL₂ kc₁ kc₂ : ℕ}
    (hf : ∀ x w, f (x, w) = L w x + c w)
    (hLm : ∀ x, AEStronglyMeasurable (fun w ↦ L w x) (noiseMeasure n d m))
    (hcm : AEStronglyMeasurable c (noiseMeasure n d m))
    (hLb : ∀ w, ‖L w‖ ≤ CL * ((1 + ‖w.1‖) ^ kL₁ * (1 + ‖w.2‖) ^ kL₂))
    (hcb : ∀ w, ‖c w‖ ≤ Cc * ((1 + ‖w.1‖) ^ kc₁ * (1 + ‖w.2‖) ^ kc₂)) :
    (∀ x, Integrable (fun w ↦ ‖f (x, w)‖ ^ 2) (noiseMeasure n d m)) ∧
      ∃ (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) (c₀ C₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂(noiseMeasure n d m) = B x x + ℓ x + c₀) ∧
        (∀ x, ∫ w, ‖f (x, w)‖ ^ 2 ∂(noiseMeasure n d m) ≤ C₁ * ‖x‖ ^ 2 + C₂) := by
  let μ := noiseMeasure n d m
  let mL : NoiseSpace n d m → ℝ :=
    fun w ↦ |CL| * ((1 + ‖w.1‖) ^ kL₁ * (1 + ‖w.2‖) ^ kL₂)
  have hmL_meas : Measurable mL :=
    measurable_const.mul
      (((measurable_const.add continuous_fst.norm.measurable).pow_const kL₁).mul
        ((measurable_const.add continuous_snd.norm.measurable).pow_const kL₂))
  have hmL_lp : MemLp mL 2 μ := by
    refine memLp_of_norm_le_poly_noise (f := mL) (C := |CL|) (k₁ := kL₁) (k₂ := kL₂)
      hmL_meas.aestronglyMeasurable (fun w ↦ ?_) ENNReal.ofNat_ne_top
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hLb' : ∀ w, ‖L w‖ ≤ mL w := fun w ↦
    (hLb w).trans (mul_le_mul_of_nonneg_right (le_abs_self CL) (by positivity))
  have hL_lp (x : E) : MemLp (fun w ↦ L w x) 2 μ := by
    refine memLp_of_norm_le_poly_noise (f := fun w ↦ L w x) (C := |CL| * ‖x‖)
      (k₁ := kL₁) (k₂ := kL₂) (hLm x) (fun w ↦ ?_) ENNReal.ofNat_ne_top
    calc
      ‖L w x‖ ≤ ‖L w‖ * ‖x‖ := (L w).le_opNorm x
      _ ≤ mL w * ‖x‖ := mul_le_mul_of_nonneg_right (hLb' w) (norm_nonneg x)
      _ = (|CL| * ‖x‖) * ((1 + ‖w.1‖) ^ kL₁ * (1 + ‖w.2‖) ^ kL₂) := by
        dsimp only [mL]; ring
  have hc_lp : MemLp c 2 μ :=
    memLp_of_norm_le_poly_noise (f := c) (C := Cc) (k₁ := kc₁) (k₂ := kc₂)
      hcm hcb ENNReal.ofNat_ne_top
  have hinner_int (x y : E) : Integrable (fun w ↦ ⟪L w x, L w y⟫_ℝ) μ :=
    integrable_inner_of_memLp_two_noise (hL_lp x) (hL_lp y)
  have hcross_int (x : E) : Integrable (fun w ↦ 2 * ⟪L w x, c w⟫_ℝ) μ :=
    (integrable_inner_of_memLp_two_noise (hL_lp x) hc_lp).const_mul 2
  have hc_sq_int : Integrable (fun w ↦ ‖c w‖ ^ 2) μ := hc_lp.norm.integrable_sq
  have hmL_sq_int : Integrable (fun w ↦ (mL w) ^ 2) μ := hmL_lp.integrable_sq
  have hmLc_int : Integrable (fun w ↦ 2 * (mL w * ‖c w‖)) μ :=
    (memLp_one_iff_integrable.mp (MemLp.fun_mul hmL_lp hc_lp.norm)).const_mul 2
  let M_L : ℝ := ∫ w, (mL w) ^ 2 ∂μ
  let M_Lc : ℝ := ∫ w, 2 * (mL w * ‖c w‖) ∂μ
  let c₀ : ℝ := ∫ w, ‖c w‖ ^ 2 ∂μ
  have hM_L_nonneg : 0 ≤ M_L := integral_nonneg fun _ ↦ sq_nonneg _
  have hc₀_nonneg : 0 ≤ c₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∫ w, ⟪L w x, L w y⟫_ℝ ∂μ
          map_add' := fun y₁ y₂ ↦ by
            simp_rw [map_add, inner_add_right]
            exact integral_add (hinner_int x y₁) (hinner_int x y₂)
          map_smul' := fun r y ↦ by
            simp_rw [map_smul, real_inner_smul_right, RingHom.id_apply, ← smul_eq_mul]
            exact integral_smul r _ }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [map_add, inner_add_left]
        exact integral_add (hinner_int x₁ y) (hinner_int x₂ y)
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        simp_rw [map_smul, real_inner_smul_left, ← smul_eq_mul]
        exact integral_smul r _ }
  have hB₀_bound : ∀ x y, ‖B₀ x y‖ ≤ M_L * ‖x‖ * ‖y‖ := by
    intro x y
    calc
      ‖B₀ x y‖ = ‖∫ w, ⟪L w x, L w y⟫_ℝ ∂μ‖ := rfl
      _ ≤ ∫ w, ‖⟪L w x, L w y⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, (mL w) ^ 2 * (‖x‖ * ‖y‖) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hmL_sq_int.mul_const (‖x‖ * ‖y‖)) (ae_of_all _ fun w ↦ ?_)
        dsimp only
        have hLw := hLb' w
        have hmLw : 0 ≤ mL w := by dsimp only [mL]; positivity
        calc
          ‖⟪L w x, L w y⟫_ℝ‖ ≤ ‖L w x‖ * ‖L w y‖ := by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          _ ≤ (‖L w‖ * ‖x‖) * (‖L w‖ * ‖y‖) :=
            mul_le_mul ((L w).le_opNorm x) ((L w).le_opNorm y) (norm_nonneg _) (by positivity)
          _ = ‖L w‖ ^ 2 * (‖x‖ * ‖y‖) := by ring
          _ ≤ (mL w) ^ 2 * (‖x‖ * ‖y‖) := by gcongr
      _ = M_L * ‖x‖ * ‖y‖ := by rw [integral_mul_const]; ring
  let B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.mkContinuous₂ B₀ M_L hB₀_bound
  let ℓ₀ : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∫ w, 2 * ⟪L w x, c w⟫_ℝ ∂μ
      map_add' := fun x₁ x₂ ↦ by
        simp_rw [map_add, inner_add_left, mul_add]
        exact integral_add (hcross_int x₁) (hcross_int x₂)
      map_smul' := fun r x ↦ by
        simp_rw [map_smul, real_inner_smul_left, RingHom.id_apply]
        have hpull : (fun w ↦ 2 * (r * ⟪L w x, c w⟫_ℝ)) = fun w ↦ r • (2 * ⟪L w x, c w⟫_ℝ) := by
          ext w; simp [smul_eq_mul]; ring
        rw [hpull, integral_smul] }
  have hℓ₀_bound : ∀ x, ‖ℓ₀ x‖ ≤ M_Lc * ‖x‖ := by
    intro x
    calc
      ‖ℓ₀ x‖ = ‖∫ w, 2 * ⟪L w x, c w⟫_ℝ ∂μ‖ := rfl
      _ ≤ ∫ w, ‖2 * ⟪L w x, c w⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, 2 * (mL w * ‖c w‖) * ‖x‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hmLc_int.mul_const ‖x‖) (ae_of_all _ fun w ↦ ?_)
        dsimp only
        have hLw := hLb' w
        have hmLw : 0 ≤ mL w := by dsimp only [mL]; positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        calc
          2 * |⟪L w x, c w⟫_ℝ| ≤ 2 * (‖L w x‖ * ‖c w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
          _ ≤ 2 * ((‖L w‖ * ‖x‖) * ‖c w‖) := by gcongr; exact (L w).le_opNorm x
          _ ≤ 2 * ((mL w * ‖x‖) * ‖c w‖) := by gcongr
          _ = 2 * (mL w * ‖c w‖) * ‖x‖ := by ring
      _ = M_Lc * ‖x‖ := integral_mul_const _ _
  let ℓ : E →L[ℝ] ℝ := ℓ₀.mkContinuous M_Lc hℓ₀_bound
  have hpt (x : E) : (fun w ↦ ‖f (x, w)‖ ^ 2) =
      fun w ↦ (⟪L w x, L w x⟫_ℝ + 2 * ⟪L w x, c w⟫_ℝ) + ‖c w‖ ^ 2 := by
    ext w
    rw [hf x w, norm_add_sq_real, real_inner_self_eq_norm_sq]
  have hf_int (x : E) : Integrable (fun w ↦ ‖f (x, w)‖ ^ 2) μ := by
    rw [hpt x]
    exact ((hinner_int x x).add (hcross_int x)).add hc_sq_int
  have hexpand (x : E) : ∫ w, ‖f (x, w)‖ ^ 2 ∂μ = B x x + ℓ x + c₀ := by
    rw [hpt x, integral_add (f := fun w ↦ ⟪L w x, L w x⟫_ℝ + 2 * ⟪L w x, c w⟫_ℝ)
      (g := fun w ↦ ‖c w‖ ^ 2) ((hinner_int x x).add (hcross_int x)) hc_sq_int,
      integral_add (f := fun w ↦ ⟪L w x, L w x⟫_ℝ) (g := fun w ↦ 2 * ⟪L w x, c w⟫_ℝ)
      (hinner_int x x) (hcross_int x)]
    rfl
  refine ⟨hf_int, B, ℓ, c₀, 2 * (M_L + 1), 2 * (c₀ + M_Lc ^ 2),
    by positivity, by positivity, hexpand, fun x ↦ ?_⟩
  have hBx : B x x ≤ M_L * ‖x‖ ^ 2 := by
    calc
      B x x = B₀ x x := B₀.mkContinuous₂_apply hB₀_bound x x
      _ ≤ ‖B₀ x x‖ := Real.le_norm_self _
      _ ≤ M_L * ‖x‖ * ‖x‖ := hB₀_bound x x
      _ = M_L * ‖x‖ ^ 2 := by ring
  have hℓx : ℓ x ≤ ‖x‖ ^ 2 + M_Lc ^ 2 := by
    have hb : ℓ x ≤ M_Lc * ‖x‖ := by
      calc
        ℓ x = ℓ₀ x := ℓ₀.mkContinuous_apply M_Lc hℓ₀_bound x
        _ ≤ ‖ℓ₀ x‖ := Real.le_norm_self _
        _ ≤ M_Lc * ‖x‖ := hℓ₀_bound x
    nlinarith [sq_nonneg (‖x‖ - M_Lc)]
  rw [hexpand x]
  nlinarith [sq_nonneg ‖x‖, hM_L_nonneg, hc₀_nonneg]

/-- Exact `O(δ^2)` orthogonal second-moment expansion for player `i`'s primal gradient
estimator: the cross term vanishes by odd symmetry in `(ξ_x, ξ_λ)`. -/
theorem integral_norm_sq_gradEstXBlock (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) (i : Fin n) :
    ∫ w, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2 ∂(noiseMeasure n d m) =
      ∫ w, ‖mainXBlock Γ z w i‖ ^ 2 ∂(noiseMeasure n d m) +
        δ ^ 2 * ∫ w, ‖quadBiasXBlock Γ w i‖ ^ 2 ∂(noiseMeasure n d m) := by
  have hm2 : MemLp (fun w ↦ mainXBlock Γ z w i) 2 (noiseMeasure n d m) :=
    memLp_mainXBlock Γ z i ENNReal.ofNat_ne_top
  have hb2 : MemLp (fun w ↦ quadBiasXBlock Γ w i) 2 (noiseMeasure n d m) :=
    memLp_quadBiasXBlock Γ i ENNReal.ofNat_ne_top
  have hcross_int : Integrable
      (fun w ↦ 2 * δ * ⟪mainXBlock Γ z w i, quadBiasXBlock Γ w i⟫_ℝ) (noiseMeasure n d m) :=
    (integrable_inner_of_memLp_two_noise hm2 hb2).const_mul (2 * δ)
  have hfun : (fun w ↦ ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) =
      fun w ↦ (‖mainXBlock Γ z w i‖ ^ 2 +
        2 * δ * ⟪mainXBlock Γ z w i, quadBiasXBlock Γ w i⟫_ℝ) +
        δ ^ 2 * ‖quadBiasXBlock Γ w i‖ ^ 2 := by
    ext w
    rw [gradEstXBlock_eq_main_add_bias Γ hSymm hσ hδ z w i, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  rw [hfun,
    integral_add
      (f := fun w ↦ ‖mainXBlock Γ z w i‖ ^ 2 +
        2 * δ * ⟪mainXBlock Γ z w i, quadBiasXBlock Γ w i⟫_ℝ)
      (g := fun w ↦ δ ^ 2 * ‖quadBiasXBlock Γ w i‖ ^ 2)
      (hm2.norm.integrable_sq.add hcross_int) (hb2.norm.integrable_sq.const_mul (δ ^ 2)),
    integral_add (f := fun w ↦ ‖mainXBlock Γ z w i‖ ^ 2)
      (g := fun w ↦ 2 * δ * ⟪mainXBlock Γ z w i, quadBiasXBlock Γ w i⟫_ℝ)
      hm2.norm.integrable_sq hcross_int, integral_const_mul, integral_const_mul]
  have hcross0 : ∫ w, ⟪mainXBlock Γ z w i, quadBiasXBlock Γ w i⟫_ℝ ∂(noiseMeasure n d m) = 0 := by
    rw [noiseMeasure_def,
      integral_prod _ (noiseMeasure_def n d m ▸ integrable_inner_of_memLp_two_noise hm2 hb2)]
    exact integral_prod_eq_zero_of_odd_stdGaussian fun ξ ↦ by
      simp_rw [mainXBlock_neg_fst, quadBiasXBlock_neg_fst, inner_neg_right, integral_neg]
  rw [hcross0, mul_zero, add_zero]

/-- Exact `O(δ^2)` orthogonal second-moment expansion for player `i`'s dual gradient estimator. -/
theorem integral_norm_sq_gradEstLamBlock (Γ : QuadraticGNEGame n d m)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) :
    ∫ w, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 ∂(noiseMeasure n d m) =
      ∫ w, ‖mainLamBlock Γ z w i‖ ^ 2 ∂(noiseMeasure n d m) +
        δ ^ 2 * ∫ w, ‖quadBiasLamBlock Γ w i‖ ^ 2 ∂(noiseMeasure n d m) := by
  have hm2 : MemLp (fun w ↦ mainLamBlock Γ z w i) 2 (noiseMeasure n d m) :=
    memLp_mainLamBlock Γ z i ENNReal.ofNat_ne_top
  have hb2 : MemLp (fun w ↦ quadBiasLamBlock Γ w i) 2 (noiseMeasure n d m) :=
    memLp_quadBiasLamBlock Γ i ENNReal.ofNat_ne_top
  have hcross_int : Integrable
      (fun w ↦ 2 * δ * ⟪mainLamBlock Γ z w i, quadBiasLamBlock Γ w i⟫_ℝ) (noiseMeasure n d m) :=
    (integrable_inner_of_memLp_two_noise hm2 hb2).const_mul (2 * δ)
  have hfun : (fun w ↦ ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2) =
      fun w ↦ (‖mainLamBlock Γ z w i‖ ^ 2 +
        2 * δ * ⟪mainLamBlock Γ z w i, quadBiasLamBlock Γ w i⟫_ℝ) +
        δ ^ 2 * ‖quadBiasLamBlock Γ w i‖ ^ 2 := by
    ext w
    rw [gradEstLamBlock_eq_main_add_bias Γ hQ hσ hδ z w, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  rw [hfun,
    integral_add
      (f := fun w ↦ ‖mainLamBlock Γ z w i‖ ^ 2 +
        2 * δ * ⟪mainLamBlock Γ z w i, quadBiasLamBlock Γ w i⟫_ℝ)
      (g := fun w ↦ δ ^ 2 * ‖quadBiasLamBlock Γ w i‖ ^ 2)
      (hm2.norm.integrable_sq.add hcross_int) (hb2.norm.integrable_sq.const_mul (δ ^ 2)),
    integral_add (f := fun w ↦ ‖mainLamBlock Γ z w i‖ ^ 2)
      (g := fun w ↦ 2 * δ * ⟪mainLamBlock Γ z w i, quadBiasLamBlock Γ w i⟫_ℝ)
      hm2.norm.integrable_sq hcross_int, integral_const_mul, integral_const_mul]
  have hcross0 :
      ∫ w, ⟪mainLamBlock Γ z w i, quadBiasLamBlock Γ w i⟫_ℝ ∂(noiseMeasure n d m) = 0 := by
    rw [noiseMeasure_def,
      integral_prod _ (noiseMeasure_def n d m ▸ integrable_inner_of_memLp_two_noise hm2 hb2)]
    exact integral_prod_eq_zero_of_odd_stdGaussian fun ξ ↦ by
      simp_rw [mainLamBlock_neg_fst, quadBiasLamBlock_neg_fst, inner_neg_right, integral_neg]
  rw [hcross0, mul_zero, add_zero]

/-- Exact `O(δ^2)` orthogonal second-moment expansion for the full stacked estimator `gradEst`. -/
theorem integral_norm_sq_gradEst (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) :
    ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m) =
      ∫ w, ‖mainPart Γ z w‖ ^ 2 ∂(noiseMeasure n d m) +
        δ ^ 2 * ∫ w, ‖quadBiasPart Γ w‖ ^ 2 ∂(noiseMeasure n d m) := by
  have hde_g : (fun w ↦ ‖gradEst Γ σ δ z w‖ ^ 2) =
      fun w ↦ (∑ i : Fin n, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) +
        ∑ i : Fin n, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 := by
    ext w
    conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (gradEst Γ σ δ z w),
      norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
      norm_sq_dualSpace_eq_sum_dualBlock]
    simp only [playerBlock_primalPart_gradEst, dualBlock_dualPart_gradEst]
  have hde_m : (fun w ↦ ‖mainPart Γ z w‖ ^ 2) =
      fun w ↦ (∑ i : Fin n, ‖mainXBlock Γ z w i‖ ^ 2) +
        ∑ i : Fin n, ‖mainLamBlock Γ z w i‖ ^ 2 := by
    ext w
    conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (mainPart Γ z w),
      norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
      norm_sq_dualSpace_eq_sum_dualBlock]
    simp only [playerBlock_primalPart_mainPart, dualBlock_dualPart_mainPart]
  have hde_b : (fun w ↦ ‖quadBiasPart Γ w‖ ^ 2) =
      fun w ↦ (∑ i : Fin n, ‖quadBiasXBlock Γ w i‖ ^ 2) +
        ∑ i : Fin n, ‖quadBiasLamBlock Γ w i‖ ^ 2 := by
    ext w
    conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (quadBiasPart Γ w),
      norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
      norm_sq_dualSpace_eq_sum_dualBlock]
    simp only [playerBlock_primalPart_quadBiasPart, dualBlock_dualPart_quadBiasPart]
  have hgx_asm (i : Fin n) :
      AEStronglyMeasurable (fun w ↦ ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) (noiseMeasure n d m) := by
    have hfun : (fun w ↦ gradEstXBlock Γ σ δ z w i) =
        fun w ↦ mainXBlock Γ z w i + δ • quadBiasXBlock Γ w i :=
      funext fun w ↦ gradEstXBlock_eq_main_add_bias Γ hSymm hσ hδ z w i
    have hlp : MemLp (fun w ↦ gradEstXBlock Γ σ δ z w i) 2 (noiseMeasure n d m) := by
      rw [hfun]
      exact (memLp_mainXBlock Γ z i ENNReal.ofNat_ne_top).add
        ((memLp_quadBiasXBlock Γ i ENNReal.ofNat_ne_top).const_smul δ)
    exact hlp.norm.integrable_sq.aestronglyMeasurable
  have hgl_asm (i : Fin n) :
      AEStronglyMeasurable (fun w ↦ ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2) (noiseMeasure n d m) := by
    have hfun : (fun w ↦ gradEstLamBlock Γ σ δ z w i) =
        fun w ↦ mainLamBlock Γ z w i + δ • quadBiasLamBlock Γ w i :=
      funext fun w ↦ gradEstLamBlock_eq_main_add_bias Γ (hSymm i) hσ hδ z w
    have hlp : MemLp (fun w ↦ gradEstLamBlock Γ σ δ z w i) 2 (noiseMeasure n d m) := by
      rw [hfun]
      exact (memLp_mainLamBlock Γ z i ENNReal.ofNat_ne_top).add
        ((memLp_quadBiasLamBlock Γ i ENNReal.ofNat_ne_top).const_smul δ)
    exact hlp.norm.integrable_sq.aestronglyMeasurable
  have hde_g_w (w : NoiseSpace n d m) :
      ‖gradEst Γ σ δ z w‖ ^ 2 =
        (∑ i : Fin n, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) +
          ∑ i : Fin n, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 :=
    congr_fun hde_g w
  have h_int_g :
      ∫ w, ((∑ i : Fin n, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) +
        ∑ i : Fin n, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2) ∂(noiseMeasure n d m) =
      (∑ i : Fin n, ∫ w, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2 ∂(noiseMeasure n d m)) +
        ∑ i : Fin n, ∫ w, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 ∂(noiseMeasure n d m) := by
    have hx_int (i : Fin n) :
        Integrable (fun w ↦ ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) (noiseMeasure n d m) :=
      (memLp_gradEst_noise Γ hSymm hσ hδ z ENNReal.ofNat_ne_top).norm.integrable_sq.mono
        (hgx_asm i) (ae_of_all _ fun w ↦ by
          have hsq : ‖gradEstXBlock Γ σ δ z w i‖ ^ 2 ≤ ‖gradEst Γ σ δ z w‖ ^ 2 := by
            rw [hde_g_w w]
            exact le_add_of_le_of_nonneg
              (Finset.single_le_sum (f := fun j : Fin n ↦ ‖gradEstXBlock Γ σ δ z w j‖ ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
              (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          simp [hsq])
    have hl_int (i : Fin n) :
        Integrable (fun w ↦ ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2) (noiseMeasure n d m) :=
      (memLp_gradEst_noise Γ hSymm hσ hδ z ENNReal.ofNat_ne_top).norm.integrable_sq.mono
        (hgl_asm i) (ae_of_all _ fun w ↦ by
          have hsq : ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 ≤ ‖gradEst Γ σ δ z w‖ ^ 2 := by
            rw [hde_g_w w]
            exact le_add_of_nonneg_of_le
              (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
              (Finset.single_le_sum (f := fun j : Fin n ↦ ‖gradEstLamBlock Γ σ δ z w j‖ ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
          simp [hsq])
    rw [integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦ hx_int i)
      (integrable_finsetSum Finset.univ fun i _ ↦ hl_int i),
      integral_finsetSum Finset.univ (fun i _ ↦ hx_int i),
      integral_finsetSum Finset.univ (fun i _ ↦ hl_int i)]
  have h_int_m :
      ∫ w, ((∑ i : Fin n, ‖mainXBlock Γ z w i‖ ^ 2) +
        ∑ i : Fin n, ‖mainLamBlock Γ z w i‖ ^ 2) ∂(noiseMeasure n d m) =
      (∑ i : Fin n, ∫ w, ‖mainXBlock Γ z w i‖ ^ 2 ∂(noiseMeasure n d m)) +
        ∑ i : Fin n, ∫ w, ‖mainLamBlock Γ z w i‖ ^ 2 ∂(noiseMeasure n d m) := by
    rw [integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦
        (memLp_mainXBlock Γ z i ENNReal.ofNat_ne_top).norm.integrable_sq)
      (integrable_finsetSum Finset.univ fun i _ ↦
        (memLp_mainLamBlock Γ z i ENNReal.ofNat_ne_top).norm.integrable_sq),
      integral_finsetSum Finset.univ (fun i _ ↦
        (memLp_mainXBlock Γ z i ENNReal.ofNat_ne_top).norm.integrable_sq),
      integral_finsetSum Finset.univ (fun i _ ↦
        (memLp_mainLamBlock Γ z i ENNReal.ofNat_ne_top).norm.integrable_sq)]
  have h_int_b :
      ∫ w, ((∑ i : Fin n, ‖quadBiasXBlock Γ w i‖ ^ 2) +
        ∑ i : Fin n, ‖quadBiasLamBlock Γ w i‖ ^ 2) ∂(noiseMeasure n d m) =
      (∑ i : Fin n, ∫ w, ‖quadBiasXBlock Γ w i‖ ^ 2 ∂(noiseMeasure n d m)) +
        ∑ i : Fin n, ∫ w, ‖quadBiasLamBlock Γ w i‖ ^ 2 ∂(noiseMeasure n d m) := by
    rw [integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦
        (memLp_quadBiasXBlock Γ i ENNReal.ofNat_ne_top).norm.integrable_sq)
      (integrable_finsetSum Finset.univ fun i _ ↦
        (memLp_quadBiasLamBlock Γ i ENNReal.ofNat_ne_top).norm.integrable_sq),
      integral_finsetSum Finset.univ (fun i _ ↦
        (memLp_quadBiasXBlock Γ i ENNReal.ofNat_ne_top).norm.integrable_sq),
      integral_finsetSum Finset.univ (fun i _ ↦
        (memLp_quadBiasLamBlock Γ i ENNReal.ofNat_ne_top).norm.integrable_sq)]
  rw [hde_g, hde_m, hde_b, h_int_g, h_int_m, h_int_b, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← add_assoc]
  have h1 : (∑ i : Fin n, ∫ w, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2 ∂(noiseMeasure n d m)) =
      (∑ i : Fin n, ∫ w, ‖mainXBlock Γ z w i‖ ^ 2 ∂(noiseMeasure n d m)) +
        ∑ i : Fin n, δ ^ 2 * ∫ w, ‖quadBiasXBlock Γ w i‖ ^ 2 ∂(noiseMeasure n d m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ integral_norm_sq_gradEstXBlock Γ hSymm hσ hδ z i
  have h2 : (∑ i : Fin n, ∫ w, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 ∂(noiseMeasure n d m)) =
      (∑ i : Fin n, ∫ w, ‖mainLamBlock Γ z w i‖ ^ 2 ∂(noiseMeasure n d m)) +
        ∑ i : Fin n, δ ^ 2 * ∫ w, ‖quadBiasLamBlock Γ w i‖ ^ 2 ∂(noiseMeasure n d m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ integral_norm_sq_gradEstLamBlock Γ (hSymm i) hσ hδ z
  rw [h1, h2]
  abel

/-- Quadratic representation and `C₁ ‖z‖^2 + C₂ + δ^2 C_bias` upper bound for the expected squared
norm of `gradEst`. -/
theorem exists_quad_eq_and_le_integral_norm_sq_gradEst (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    ∃ (B : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m →L[ℝ] ℝ)
      (ℓ : PrimalDualSpace n d m →L[ℝ] ℝ) (c₀ C_bias C₁ C₂ : ℝ),
      0 ≤ C_bias ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ z, ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m) =
        B z z + ℓ z + c₀ + δ ^ 2 * C_bias) ∧
      (∀ z, ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m) ≤
        C₁ * ‖z‖ ^ 2 + C₂ + δ ^ 2 * C_bias) := by
  let L_x (w : NoiseSpace n d m) (i : Fin n) :
      PrimalDualSpace n d m →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦
        (∑ j : Fin n,
            ⟪(Γ.Q j).toEuclideanLin (primalPart z) +
                (Γ.A j)ᵀ.toEuclideanLin (dualBlock (dualPart z) j), w.2⟫_ℝ *
              ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) •
            playerBlock w.1.1 i +
          (∑ j : Fin n,
            ⟪(2 : ℝ) • (Γ.A j)ᵀ.toEuclideanLin ((Γ.A j).toEuclideanLin (primalPart z)), w.2⟫_ℝ) •
            playerBlock w.2 i
      map_add' := fun z₁ z₂ ↦ by
        simp only [primalPart_add, dualPart_add, dualBlock_add, map_add, smul_add, inner_add_left,
          add_mul, add_smul, Finset.sum_add_distrib]
        module
      map_smul' := fun r z ↦ by
        simp only [primalPart_smul, dualPart_smul, dualBlock_smul, map_smul, smul_add,
          inner_add_left, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_smul,
          Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring }
  let c_x (w : NoiseSpace n d m) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
    (∑ j : Fin n,
        ⟪Γ.r j, w.2⟫_ℝ * ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) •
        playerBlock w.1.1 i +
      (∑ j : Fin n, ⟪(2 : ℝ) • (Γ.A j)ᵀ.toEuclideanLin (-Γ.b j), w.2⟫_ℝ) • playerBlock w.2 i
  let L_l (w : NoiseSpace n d m) (i : Fin n) :
      PrimalDualSpace n d m →ₗ[ℝ] EuclideanSpace ℝ (Fin (m i)) :=
    { toFun := fun z ↦
        (⟪(Γ.Q i).toEuclideanLin (primalPart z) +
              (Γ.A i)ᵀ.toEuclideanLin (dualBlock (dualPart z) i), w.2⟫_ℝ *
            ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ * (blockNormSq i w.2 - (d : ℝ))) • dualBlock w.1.2 i
      map_add' := fun z₁ z₂ ↦ by
        simp only [primalPart_add, dualPart_add, dualBlock_add, map_add, inner_add_left, add_mul,
          add_smul]
        module
      map_smul' := fun r z ↦ by
        simp only [primalPart_smul, dualPart_smul, dualBlock_smul, map_smul, inner_add_left,
          inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_smul]
        congr 1
        ring }
  let c_l (w : NoiseSpace n d m) (i : Fin n) : EuclideanSpace ℝ (Fin (m i)) :=
    (⟪Γ.r i, w.2⟫_ℝ * ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ * (blockNormSq i w.2 - (d : ℝ))) •
      dualBlock w.1.2 i
  let L (w : NoiseSpace n d m) : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ mkPrimalDual
          (toLp 2 fun p : Fin n × Fin d ↦ L_x w p.1 z p.2)
          (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ L_l w q.1 z q.2)
        map_add' := fun z₁ z₂ ↦ by
          ext k
          cases k with
          | inl p =>
            change L_x w p.1 (z₁ + z₂) p.2 = L_x w p.1 z₁ p.2 + L_x w p.1 z₂ p.2
            rw [map_add, PiLp.add_apply]
          | inr q =>
            change L_l w q.1 (z₁ + z₂) q.2 = L_l w q.1 z₁ q.2 + L_l w q.1 z₂ q.2
            rw [map_add, PiLp.add_apply]
        map_smul' := fun r z ↦ by
          ext k
          cases k with
          | inl p =>
            change L_x w p.1 (r • z) p.2 = r * L_x w p.1 z p.2
            rw [map_smul, PiLp.smul_apply, smul_eq_mul]
          | inr q =>
            change L_l w q.1 (r • z) q.2 = r * L_l w q.1 z q.2
            rw [map_smul, PiLp.smul_apply, smul_eq_mul] }
  let c (w : NoiseSpace n d m) : PrimalDualSpace n d m :=
    mkPrimalDual
      (toLp 2 fun p : Fin n × Fin d ↦ c_x w p.1 p.2)
      (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ c_l w q.1 q.2)
  have haff : ∀ z w, mainPart Γ z w = L w z + c w := fun z w ↦ by
    ext k
    cases k with
    | inl p =>
      change mainXBlock Γ z w p.1 p.2 = L_x w p.1 z p.2 + c_x w p.1 p.2
      have hx_eq : mainXBlock Γ z w p.1 = L_x w p.1 z + c_x w p.1 := by
        simp only [mainXBlock_def, L_x, c_x, QuadraticGNEGame.gradLagrangian_def,
          constraintGradVec_def, QuadraticGNEGame.constraintResidual_def, LinearMap.coe_mk,
          AddHom.coe_mk, sub_eq_add_neg, map_add, smul_add, inner_add_left, add_mul,
          add_smul, Finset.sum_add_distrib]
        module
      rw [hx_eq, PiLp.add_apply]
    | inr q =>
      change mainLamBlock Γ z w q.1 q.2 = L_l w q.1 z q.2 + c_l w q.1 q.2
      have hl_eq : mainLamBlock Γ z w q.1 = L_l w q.1 z + c_l w q.1 := by
        simp only [mainLamBlock_def, L_l, c_l, QuadraticGNEGame.gradLagrangian_def,
          LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, add_mul, add_smul]
        module
      rw [hl_eq, PiLp.add_apply]
  have hL0 : ∀ w, L w 0 = 0 := fun w ↦ map_zero (L w)
  have hc_eq : ∀ w, c w = mainPart Γ 0 w := fun w ↦ by
    have h0 := haff 0 w
    rw [hL0 w, zero_add] at h0
    exact h0.symm
  have hL_eq : ∀ z w, L w z = mainPart Γ z w - mainPart Γ 0 w := fun z w ↦ by
    rw [haff z w, ← hc_eq w, add_sub_cancel_right]
  let Γ₀ : QuadraticGNEGame n d m := { Q := Γ.Q, r := 0, k := 0, A := Γ.A, b := 0 }
  have hL_is_main0 : ∀ z w, L w z = mainPart Γ₀ z w := fun z w ↦ by
    ext k
    cases k with
    | inl p =>
      change L_x w p.1 z p.2 = mainXBlock Γ₀ z w p.1 p.2
      have hx : L_x w p.1 z = mainXBlock Γ₀ z w p.1 := by
        simp only [L_x, mainXBlock_def, Γ₀, shiftGradVec_def,
          QuadraticGNEGame.gradLagrangian_def, constraintGradVec_def,
          QuadraticGNEGame.constraintResidual_def, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, sub_zero]
      rw [hx]
    | inr q =>
      change L_l w q.1 z q.2 = mainLamBlock Γ₀ z w q.1 q.2
      have hl : L_l w q.1 z = mainLamBlock Γ₀ z w q.1 := by
        simp only [L_l, mainLamBlock_def, Γ₀, shiftGradVec_def,
          QuadraticGNEGame.gradLagrangian_def, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero]
      rw [hl]
  have hL_bound : ∃ CL ≥ 0, ∀ w : NoiseSpace n d m,
      ‖L w‖ ≤ CL * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
    have hx0 : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
        ‖mainXBlock Γ₀ z w i‖ ≤ Ci * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) :=
      fun i ↦ exists_norm_mainXBlock_le Γ₀ i
    have hl0 : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
        ‖mainLamBlock Γ₀ z w i‖ ≤ Ci * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) :=
      fun i ↦ exists_norm_mainLamBlock_le Γ₀ i
    choose Cx hCx hx0' using hx0
    choose Cl hCl hl0' using hl0
    have hSx : 0 ≤ ∑ i, Cx i := Finset.sum_nonneg fun i _ ↦ hCx i
    have hSl : 0 ≤ ∑ i, Cl i := Finset.sum_nonneg fun i _ ↦ hCl i
    refine ⟨2 * ((∑ i, Cx i) + (∑ i, Cl i)), by positivity, fun w ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    by_cases hz : z = 0
    · subst hz; simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hscale : L w z = ‖z‖ • L w ((‖z‖⁻¹) • z) := by
        rw [map_smul, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      set u := (‖z‖⁻¹) • z
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hz_pos.le),
          inv_mul_cancel₀ hz_pos.ne']
      have hu_bound : ‖L w u‖ ≤ ((∑ i, Cx i) + (∑ i, Cl i)) * 2 *
          ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
        set P := (1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4
        have hP : 0 ≤ P := by positivity
        set M := (2 : ℝ) * P
        have hM : 0 ≤ M := by positivity
        have hsq : ‖L w u‖ ^ 2 ≤ (((∑ i, Cx i) + (∑ i, Cl i)) * M) ^ 2 := by
          rw [hL_is_main0 u w]
          have hdecomp : ‖mainPart Γ₀ u w‖ ^ 2 =
              (∑ i : Fin n, ‖mainXBlock Γ₀ u w i‖ ^ 2) +
                (∑ i : Fin n, ‖mainLamBlock Γ₀ u w i‖ ^ 2) := by
            conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (mainPart Γ₀ u w),
              norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
              norm_sq_dualSpace_eq_sum_dualBlock]
            simp only [playerBlock_primalPart_mainPart, dualBlock_dualPart_mainPart]
          rw [hdecomp]
          have hsum_x : (∑ i : Fin n, ‖mainXBlock Γ₀ u w i‖ ^ 2) ≤ ((∑ i, Cx i) * M) ^ 2 := by
            calc
              ∑ i : Fin n, ‖mainXBlock Γ₀ u w i‖ ^ 2 ≤ ∑ i : Fin n, (Cx i * M) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (by
                    have h := hx0' i u w
                    rw [hu_norm] at h
                    linarith [show Cx i * (1 + 1) * P = Cx i * M by ring]) 2
              _ = (∑ i, (Cx i) ^ 2) * M ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
              _ ≤ (∑ i, Cx i) ^ 2 * M ^ 2 :=
                mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hCx i)
                  (sq_nonneg M)
              _ = ((∑ i, Cx i) * M) ^ 2 := (mul_pow _ _ 2).symm
          have hsum_l : (∑ i : Fin n, ‖mainLamBlock Γ₀ u w i‖ ^ 2) ≤ ((∑ i, Cl i) * M) ^ 2 := by
            calc
              ∑ i : Fin n, ‖mainLamBlock Γ₀ u w i‖ ^ 2 ≤ ∑ i : Fin n, (Cl i * M) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (by
                    have h := hl0' i u w
                    rw [hu_norm] at h
                    linarith [show Cl i * (1 + 1) * P = Cl i * M by ring]) 2
              _ = (∑ i, (Cl i) ^ 2) * M ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
              _ ≤ (∑ i, Cl i) ^ 2 * M ^ 2 :=
                mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hCl i)
                  (sq_nonneg M)
              _ = ((∑ i, Cl i) * M) ^ 2 := (mul_pow _ _ 2).symm
          have hcross : 0 ≤ 2 * (((∑ i, Cx i) * M) * ((∑ i, Cl i) * M)) :=
            mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hSx hM) (mul_nonneg hSl hM))
          linarith [show (((∑ i, Cx i) + (∑ i, Cl i)) * M) ^ 2 =
            ((∑ i, Cx i) * M) ^ 2 + ((∑ i, Cl i) * M) ^ 2 +
              2 * (((∑ i, Cx i) * M) * ((∑ i, Cl i) * M)) by ring]
        have hrhs : 0 ≤ ((∑ i, Cx i) + (∑ i, Cl i)) * M := mul_nonneg (add_nonneg hSx hSl) hM
        have hnorm := (sq_le_sq₀ (norm_nonneg _) hrhs).mp hsq
        linarith [show ((∑ i, Cx i) + (∑ i, Cl i)) * M =
          ((∑ i, Cx i) + (∑ i, Cl i)) * 2 * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) by ring]
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hu_bound hz_pos.le
      linarith [show ‖z‖ * (((∑ i, Cx i) + (∑ i, Cl i)) * 2 *
          ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4)) =
          2 * ((∑ i, Cx i) + (∑ i, Cl i)) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) * ‖z‖ by ring]
  have hc_bound : ∃ Cc ≥ 0, ∀ w : NoiseSpace n d m,
      ‖c w‖ ≤ Cc * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
    have hx : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
        ‖mainXBlock Γ z w i‖ ≤ Ci * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) :=
      fun i ↦ exists_norm_mainXBlock_le Γ i
    have hl : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
        ‖mainLamBlock Γ z w i‖ ≤ Ci * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) :=
      fun i ↦ exists_norm_mainLamBlock_le Γ i
    choose Cx hCx hx' using hx
    choose Cl hCl hl' using hl
    have hSx : 0 ≤ ∑ i, Cx i := Finset.sum_nonneg fun i _ ↦ hCx i
    have hSl : 0 ≤ ∑ i, Cl i := Finset.sum_nonneg fun i _ ↦ hCl i
    refine ⟨(∑ i, Cx i) + (∑ i, Cl i), add_nonneg hSx hSl, fun w ↦ ?_⟩
    rw [hc_eq w]
    set P := (1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4
    have hP : 0 ≤ P := by positivity
    have hsq : ‖mainPart Γ 0 w‖ ^ 2 ≤ (((∑ i, Cx i) + (∑ i, Cl i)) * P) ^ 2 := by
      have hdecomp : ‖mainPart Γ 0 w‖ ^ 2 =
          (∑ i : Fin n, ‖mainXBlock Γ 0 w i‖ ^ 2) +
            (∑ i : Fin n, ‖mainLamBlock Γ 0 w i‖ ^ 2) := by
        conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (mainPart Γ 0 w),
          norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
          norm_sq_dualSpace_eq_sum_dualBlock]
        simp only [playerBlock_primalPart_mainPart, dualBlock_dualPart_mainPart]
      rw [hdecomp]
      have hsum_x : (∑ i : Fin n, ‖mainXBlock Γ 0 w i‖ ^ 2) ≤ ((∑ i, Cx i) * P) ^ 2 := by
        calc
          ∑ i : Fin n, ‖mainXBlock Γ 0 w i‖ ^ 2 ≤ ∑ i : Fin n, (Cx i * P) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (by simpa [P] using hx' i 0 w) 2
          _ = (∑ i, (Cx i) ^ 2) * P ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
          _ ≤ (∑ i, Cx i) ^ 2 * P ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hCx i)
              (sq_nonneg P)
          _ = ((∑ i, Cx i) * P) ^ 2 := (mul_pow _ _ 2).symm
      have hsum_l : (∑ i : Fin n, ‖mainLamBlock Γ 0 w i‖ ^ 2) ≤ ((∑ i, Cl i) * P) ^ 2 := by
        calc
          ∑ i : Fin n, ‖mainLamBlock Γ 0 w i‖ ^ 2 ≤ ∑ i : Fin n, (Cl i * P) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (by simpa [P] using hl' i 0 w) 2
          _ = (∑ i, (Cl i) ^ 2) * P ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
          _ ≤ (∑ i, Cl i) ^ 2 * P ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hCl i)
              (sq_nonneg P)
          _ = ((∑ i, Cl i) * P) ^ 2 := (mul_pow _ _ 2).symm
      have hcross : 0 ≤ 2 * (((∑ i, Cx i) * P) * ((∑ i, Cl i) * P)) :=
        mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hSx hP) (mul_nonneg hSl hP))
      linarith [show (((∑ i, Cx i) + (∑ i, Cl i)) * P) ^ 2 =
        ((∑ i, Cx i) * P) ^ 2 + ((∑ i, Cl i) * P) ^ 2 +
          2 * (((∑ i, Cx i) * P) * ((∑ i, Cl i) * P)) by ring]
    have hrhs : 0 ≤ ((∑ i, Cx i) + (∑ i, Cl i)) * P := mul_nonneg (add_nonneg hSx hSl) hP
    exact (sq_le_sq₀ (norm_nonneg _) hrhs).mp hsq
  obtain ⟨CL, _, hCL⟩ := hL_bound
  obtain ⟨Cc, _, hCc⟩ := hc_bound
  have hmain_cont (z : PrimalDualSpace n d m) : Continuous (fun w ↦ mainPart Γ z w) := by
    have hx : Continuous (fun w ↦
        (toLp 2 fun q : Fin n × Fin d ↦ mainXBlock Γ z w q.1 q.2 : ActionSpace n d)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
      have hm_cont : Continuous (fun w ↦ mainXBlock Γ z w q.1) := by
        simp only [mainXBlock_def]
        have hS : Continuous (fun w : NoiseSpace n d m ↦
            ∑ j : Fin n,
              ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
                ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) := by
          refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
          have h1 : Continuous (fun w : NoiseSpace n d m ↦
              ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ) :=
            continuous_const.inner continuous_snd
          have h2 : Continuous (fun w : NoiseSpace n d m ↦ ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ) := by
            have hsg : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ j) := by
              simp only [shiftGradVec_def]
              exact ((Γ.Q j).toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst).add
                ((Γ.A j)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
                  ((dualBlockLM m j).continuous_of_finiteDimensional.comp continuous_snd))
            exact (hsg.comp continuous_fst).inner continuous_snd
          have h3 : Continuous (fun w : NoiseSpace n d m ↦ blockNormSq j w.2 - (d : ℝ)) := by
            have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq j η) := by
              simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
            exact (hbn.comp continuous_snd).sub continuous_const
          exact (h1.mul h2).mul h3
        have hD : Continuous (fun w : NoiseSpace n d m ↦
            ∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ) :=
          continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.inner continuous_snd
        have hξ : Continuous (fun w : NoiseSpace n d m ↦ playerBlock w.1.1 q.1) :=
          (playerBlockLM n d q.1).continuous_of_finiteDimensional.comp
            (continuous_fst.comp continuous_fst)
        have hη : Continuous (fun w : NoiseSpace n d m ↦ playerBlock w.2 q.1) :=
          (playerBlockLM n d q.1).continuous_of_finiteDimensional.comp continuous_snd
        exact (hS.smul hξ).add (hD.smul hη)
      exact (EuclideanSpace.proj q.2).continuous.comp hm_cont
    have hl : Continuous (fun w ↦
        (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ mainLamBlock Γ z w q.1 q.2 : DualSpace m)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
      have hl_cont : Continuous (fun w ↦ mainLamBlock Γ z w q.1) := by
        simp only [mainLamBlock_def]
        have h1 : Continuous (fun w : NoiseSpace n d m ↦
            ⟪Γ.gradLagrangian q.1 (primalPart z) (dualBlock (dualPart z) q.1), w.2⟫_ℝ) :=
          continuous_const.inner continuous_snd
        have h2 : Continuous (fun w : NoiseSpace n d m ↦ ⟪shiftGradVec Γ w.1 q.1, w.2⟫_ℝ) := by
          have hsg : Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ q.1) := by
            simp only [shiftGradVec_def]
            exact ((Γ.Q q.1).toEuclideanLin.continuous_of_finiteDimensional.comp
              continuous_fst).add
              ((Γ.A q.1)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp
                ((dualBlockLM m q.1).continuous_of_finiteDimensional.comp continuous_snd))
          exact (hsg.comp continuous_fst).inner continuous_snd
        have h3 : Continuous (fun w : NoiseSpace n d m ↦ blockNormSq q.1 w.2 - (d : ℝ)) := by
          have hbn : Continuous (fun η : ActionSpace n d ↦ blockNormSq q.1 η) := by
            simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop
          exact (hbn.comp continuous_snd).sub continuous_const
        have hd : Continuous (fun w : NoiseSpace n d m ↦ dualBlock w.1.2 q.1) :=
          (dualBlockLM m q.1).continuous_of_finiteDimensional.comp
            (continuous_snd.comp continuous_fst)
        exact ((h1.mul h2).mul h3).smul hd
      exact (EuclideanSpace.proj q.2).continuous.comp hl_cont
    exact continuous_mkPrimalDual.comp (hx.prodMk hl)
  have hLm (z : PrimalDualSpace n d m) :
      AEStronglyMeasurable (fun w ↦ L w z) (noiseMeasure n d m) := by
    have hfun : (fun w ↦ L w z) = fun w ↦ mainPart Γ z w - mainPart Γ 0 w :=
      funext (hL_eq z)
    rw [hfun]
    exact ((hmain_cont z).sub (hmain_cont 0)).aestronglyMeasurable
  have hcm : AEStronglyMeasurable c (noiseMeasure n d m) := by
    have hfun : c = fun w ↦ mainPart Γ 0 w := funext hc_eq
    rw [hfun]
    exact (hmain_cont 0).aestronglyMeasurable
  obtain ⟨_, B, ℓ, c₀, C₁, C₂, hC₁, hC₂, hquad, hle⟩ :=
    exists_quad_eq_and_le_integral_norm_sq_affine_noise
      (f := fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ mainPart Γ p.1 p.2)
      haff hLm hcm hCL hCc
  let C_bias := ∫ w, ‖quadBiasPart Γ w‖ ^ 2 ∂(noiseMeasure n d m)
  refine ⟨B, ℓ, c₀, C_bias, C₁, C₂, integral_nonneg fun _ ↦ sq_nonneg _, hC₁, hC₂,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [integral_norm_sq_gradEst Γ hSymm hσ hδ z, hquad z]
  · rw [integral_norm_sq_gradEst Γ hSymm hσ hδ z]
    exact add_le_add_left (hle z) _

/-- Coercivity-based second-moment bound (`\eqref{eq:lem}`): if `Γ` is a standing game with a GNE
and `ker(G) = ⊥` (equivalently `F(z) → ∞` as `‖z‖ → ∞`), then for any `σ ≠ 0, δ ≠ 0` there exists
`M > 0` such that `E[‖gradEst Γ σ δ z w‖^2] ≤ M (F(z) + δ^2)` for all `z`. -/
theorem exists_integral_norm_sq_gradEst_le_gap_add_sq (Γ : QuadraticGNEGame n d m)
    (hStand : Γ.IsStandingGame) (hExist : Γ.HasGNE)
    (hKer : LinearMap.ker Γ.stackedMatrix.toEuclideanLin = ⊥)
    {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    ∃ M > 0, ∀ z : PrimalDualSpace n d m,
      ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m) ≤ M * (Γ.gap z + δ ^ 2) := by
  let G : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m :=
    Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap
  obtain ⟨K, hK_pos, hK⟩ := Γ.stackedMatrix.toEuclideanLin.exists_antilipschitzWith hKer
  let cG : ℝ := 1 / (K : ℝ)
  have hcG_pos : 0 < cG := one_div_pos.mpr (NNReal.coe_pos.mpr hK_pos)
  have hcG : ∀ u : PrimalDualSpace n d m, cG * ‖u‖ ≤ ‖G u‖ := by
    intro u
    have hdist : ‖u‖ ≤ (K : ℝ) * ‖(toEuclideanLin Γ.stackedMatrix) u‖ := by
      simpa using hK.le_mul_norm_sub u 0
    change ‖u‖ ≤ (K : ℝ) * ‖G u‖ at hdist
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK_pos
    dsimp only [cG]
    rw [one_div_mul_eq_div, div_le_iff₀ hK_real_pos, mul_comm]
    exact hdist
  obtain ⟨x_star, hx_star⟩ := hExist
  obtain ⟨lam_star, hgap_star⟩ := (Γ.isGNE_iff_exists_gap_eq_zero hStand x_star).mp hx_star
  let z_star := mkPrimalDual x_star lam_star
  have hGz_star : G z_star + Γ.stackedOffset = 0 := by
    rw [Γ.gap_eq_norm_sq_stacked] at hgap_star
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgap_star)
  have he_eq : Γ.stackedOffset = -G z_star := eq_neg_of_add_eq_zero_right hGz_star
  have hgap_coercive : ∀ z : PrimalDualSpace n d m, cG ^ 2 * ‖z - z_star‖ ^ 2 ≤ Γ.gap z := by
    intro z
    have hGz_eq : G (z - z_star) = Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset := by
      simp [G, he_eq, sub_eq_add_neg]
    rw [Γ.gap_eq_norm_sq_stacked, ← hGz_eq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hcG (z - z_star)) 2
  obtain ⟨_, _, _, C_bias, C₁, C₂, hCbias, hC₁, hC₂, _, hquad_le⟩ :=
    exists_quad_eq_and_le_integral_norm_sq_gradEst Γ hStand.1 hσ hδ
  have hcG_sq_pos : 0 < cG ^ 2 := sq_pos_of_pos hcG_pos
  have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  let M₁ : ℝ := 2 * C₁ / cG ^ 2
  let M₂ : ℝ := (2 * C₁ * ‖z_star‖ ^ 2 + C₂ + δ ^ 2 * C_bias) / δ ^ 2
  let M : ℝ := max (max M₁ M₂) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z ↦ ?_⟩
  have hM₁ : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM₂ : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hnorm_split : ‖z‖ ^ 2 ≤ 2 * ‖z - z_star‖ ^ 2 + 2 * ‖z_star‖ ^ 2 := by
    have htri : ‖z‖ ≤ ‖z - z_star‖ + ‖z_star‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - z_star) z_star
    have hsq : ‖z‖ ^ 2 ≤ (‖z - z_star‖ + ‖z_star‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) htri 2
    nlinarith [sq_nonneg (‖z - z_star‖ - ‖z_star‖)]
  have hterm1 : 2 * C₁ * ‖z - z_star‖ ^ 2 ≤ M * Γ.gap z := by
    have h1 : 2 * C₁ * ‖z - z_star‖ ^ 2 = M₁ * (cG ^ 2 * ‖z - z_star‖ ^ 2) := by
      dsimp only [M₁]
      field_simp [hcG_sq_pos.ne']
    rw [h1]
    have hM₁_nn : 0 ≤ M₁ := div_nonneg (by positivity) hcG_sq_pos.le
    exact (mul_le_mul_of_nonneg_left (hgap_coercive z) hM₁_nn).trans
      (mul_le_mul_of_nonneg_right hM₁ (Γ.gap_nonneg z))
  have hterm2 : 2 * C₁ * ‖z_star‖ ^ 2 + C₂ + δ ^ 2 * C_bias ≤ M * δ ^ 2 := by
    have h2 : 2 * C₁ * ‖z_star‖ ^ 2 + C₂ + δ ^ 2 * C_bias = M₂ * δ ^ 2 := by
      dsimp only [M₂]
      field_simp [hδ_sq_pos.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_right hM₂ hδ_sq_pos.le
  calc
    ∫ w, ‖gradEst Γ σ δ z w‖ ^ 2 ∂(noiseMeasure n d m)
        ≤ C₁ * ‖z‖ ^ 2 + C₂ + δ ^ 2 * C_bias := hquad_le z
    _ ≤ C₁ * (2 * ‖z - z_star‖ ^ 2 + 2 * ‖z_star‖ ^ 2) + C₂ + δ ^ 2 * C_bias := by
      gcongr
    _ = (2 * C₁ * ‖z - z_star‖ ^ 2) + (2 * C₁ * ‖z_star‖ ^ 2 + C₂ + δ ^ 2 * C_bias) := by ring
    _ ≤ M * Γ.gap z + M * δ ^ 2 := add_le_add hterm1 hterm2
    _ = M * (Γ.gap z + δ ^ 2) := by ring

end SecondMoments

/-! ### Conditional Expectation Bridges Along Independent Gaussian Innovations -/

section ConditionalExpectations

variable {n d : ℕ} {m : Fin n → ℕ}
variable {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional unbiasedness of `gradEst` given `m₀` when `Z` is `m₀`-measurable with finite second
moment and `W` is independent of `m₀` with law `noiseMeasure n d m`. -/
theorem condExp_gradEst_ae_eq (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (hm₀ : m₀ ≤ mΩ) {Z : Ω → PrimalDualSpace n d m} {W : Ω → NoiseSpace n d m}
    (hZ_meas : Measurable[m₀] Z) (hZ_lp : MemLp Z 2 P)
    (hW_meas : Measurable W) (hW_ind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    (hW_law : HasLaw W (noiseMeasure n d m) P) :
    P[fun ω ↦ gradEst Γ σ δ (Z ω) (W ω) | m₀] =ᵐ[P] fun ω ↦ Γ.gapGrad (Z ω) := by
  have hint : Integrable (fun ω ↦ gradEst Γ σ δ (Z ω) (W ω)) P :=
    memLp_one_iff_integrable.mp
      ((memLp_two_gradEst_comp Γ hSymm hσ hδ hm₀ hZ_meas hZ_lp hW_meas hW_ind hW_law).mono_exponent
        one_le_two)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (f := fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ gradEst Γ σ δ p.1 p.2)
    hm₀ hZ_meas hW_meas hW_ind (gradEst_continuous Γ σ δ).stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, hW_law.map_eq, integral_gradEst Γ hSymm hσ hδ (Z ω)]

/-- Conditional expectation of the gradient inner product `⟪∇ F(Z), gradEst Γ σ δ Z W⟫` equals
`‖∇ F(Z)‖^2` almost everywhere. -/
theorem condExp_inner_gapGrad_gradEst_ae_eq (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (hm₀ : m₀ ≤ mΩ) {Z : Ω → PrimalDualSpace n d m} {W : Ω → NoiseSpace n d m}
    (hZ_meas : Measurable[m₀] Z) (hZ_lp : MemLp Z 2 P)
    (hW_meas : Measurable W) (hW_ind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    (hW_law : HasLaw W (noiseMeasure n d m) P) :
    P[fun ω ↦ ⟪Γ.gapGrad (Z ω), gradEst Γ σ δ (Z ω) (W ω)⟫_ℝ | m₀] =ᵐ[P]
      fun ω ↦ ‖Γ.gapGrad (Z ω)‖ ^ 2 := by
  have hZ_mΩ : Measurable Z := hZ_meas.mono hm₀ le_rfl
  let A : PrimalDualSpace n d m →L[ℝ] PrimalDualSpace n d m :=
    Γ.gapHessian.toEuclideanLin.toContinuousLinearMap
  let b₀ : PrimalDualSpace n d m :=
    (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset
  have hgrad_eq : ∀ z, Γ.gapGrad z = A z + b₀ := fun z ↦ Γ.gapGrad_eq_gapHessian_add z
  have hgrad_cont : Continuous Γ.gapGrad := by
    have hfun : Γ.gapGrad = fun z ↦ A z + b₀ := funext hgrad_eq
    rw [hfun]
    exact A.continuous.add continuous_const
  have hgrad_lp : MemLp (fun ω ↦ Γ.gapGrad (Z ω)) 2 P := by
    have hfun : (fun ω ↦ Γ.gapGrad (Z ω)) = fun ω ↦ A (Z ω) + b₀ :=
      funext fun ω ↦ hgrad_eq (Z ω)
    rw [hfun]
    have hAZ : MemLp (fun ω ↦ A (Z ω)) 2 P := by
      rw [← memLp_norm_iff (f := fun ω ↦ A (Z ω))
        (A.continuous.measurable.comp hZ_mΩ).aestronglyMeasurable]
      refine (hZ_lp.norm.const_mul ‖A‖).mono
        (A.continuous.norm.measurable.comp hZ_mΩ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg (Z ω)))]
      exact A.le_opNorm (Z ω)
    exact hAZ.add (memLp_const b₀)
  have hζ_lp : MemLp (fun ω ↦ gradEst Γ σ δ (Z ω) (W ω)) 2 P :=
    memLp_two_gradEst_comp Γ hSymm hσ hδ hm₀ hZ_meas hZ_lp hW_meas hW_ind hW_law
  have hint : Integrable (fun ω ↦ ⟪Γ.gapGrad (Z ω), gradEst Γ σ δ (Z ω) (W ω)⟫_ℝ) P := by
    have hprod : Integrable (fun ω ↦ ‖Γ.gapGrad (Z ω)‖ * ‖gradEst Γ σ δ (Z ω) (W ω)‖) P :=
      memLp_one_iff_integrable.mp (MemLp.fun_mul hgrad_lp.norm hζ_lp.norm)
    refine hprod.mono
      ((hgrad_cont.measurable.comp hZ_mΩ).aestronglyMeasurable.inner hζ_lp.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hpos : 0 ≤ ‖Γ.gapGrad (Z ω)‖ * ‖gradEst Γ σ δ (Z ω) (W ω)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ‖⟪Γ.gapGrad (Z ω), gradEst Γ σ δ (Z ω) (W ω)⟫_ℝ‖ =
          |⟪Γ.gapGrad (Z ω), gradEst Γ σ δ (Z ω) (W ω)⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖Γ.gapGrad (Z ω)‖ * ‖gradEst Γ σ δ (Z ω) (W ω)‖ := abs_real_inner_le_norm _ _
      _ = ‖‖Γ.gapGrad (Z ω)‖ * ‖gradEst Γ σ δ (Z ω) (W ω)‖‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have hf_cont : Continuous
      (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
        ⟪Γ.gapGrad p.1, gradEst Γ σ δ p.1 p.2⟫_ℝ) :=
    (hgrad_cont.comp continuous_fst).inner (gradEst_continuous Γ σ δ)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (f := fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      ⟪Γ.gapGrad p.1, gradEst Γ σ δ p.1 p.2⟫_ℝ)
    hm₀ hZ_meas hW_meas hW_ind hf_cont.stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, hW_law.map_eq]
  have hcomm := (innerSL ℝ (Γ.gapGrad (Z ω))).integral_comp_comm
    (integrable_gradEst_noise Γ hSymm hσ hδ (Z ω))
  simp only [innerSL_apply_apply] at hcomm
  rw [hcomm, integral_gradEst Γ hSymm hσ hδ (Z ω), real_inner_self_eq_norm_sq]

/-- Conditional expectation of the squared norm `‖gradEst Γ σ δ Z W‖^2` equals the single-step
Gaussian integral `∫ w, ‖gradEst Γ σ δ (Z ω) w‖^2 ∂(noiseMeasure n d m)` almost everywhere. -/
theorem condExp_norm_sq_gradEst_ae_eq (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (hm₀ : m₀ ≤ mΩ) {Z : Ω → PrimalDualSpace n d m} {W : Ω → NoiseSpace n d m}
    (hZ_meas : Measurable[m₀] Z) (hZ_lp : MemLp Z 2 P)
    (hW_meas : Measurable W) (hW_ind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    (hW_law : HasLaw W (noiseMeasure n d m) P) :
    P[fun ω ↦ ‖gradEst Γ σ δ (Z ω) (W ω)‖ ^ 2 | m₀] =ᵐ[P]
      fun ω ↦ ∫ w, ‖gradEst Γ σ δ (Z ω) w‖ ^ 2 ∂(noiseMeasure n d m) := by
  have hint : Integrable (fun ω ↦ ‖gradEst Γ σ δ (Z ω) (W ω)‖ ^ 2) P :=
    (memLp_two_gradEst_comp Γ hSymm hσ hδ hm₀ hZ_meas hZ_lp
      hW_meas hW_ind hW_law).norm.integrable_sq
  have hf_cont : Continuous
      (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ ‖gradEst Γ σ δ p.1 p.2‖ ^ 2) :=
    ((gradEst_continuous Γ σ δ).norm).pow 2
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (f := fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ ‖gradEst Γ σ δ p.1 p.2‖ ^ 2)
    hm₀ hZ_meas hW_meas hW_ind hf_cont.stronglyMeasurable hint
  filter_upwards [hce] with ω hω
  rw [hω, hW_law.map_eq]

end ConditionalExpectations

end Papers.arxiv_2512_18330
