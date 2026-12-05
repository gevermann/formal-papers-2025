module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.Defs
public import PaperLib.Probability.Concentration.SubGamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Outer-Weight Concentration, Gaussian Sup-Norm Tails, and Anchored Jacobian Bounds

This module formalizes the concentration estimates at standard Gaussian initialization and the
pointwise-anchored Jacobian Lipschitz bounds for `arXiv:2509.24544v1`:

1. **Outer-weight Gaussian & chi-squared laws and normalized even moments**: pushforward law
   `stdGaussian (EuclideanSpace ℝ (Fin n₁))` of `outerWeights` under `gaussianInitMeasure n₀ n₁`,
   coordinate mutual independence with `gaussianReal 0 1` marginals, `chiSquaredMeasure` laws of
   squared coordinates and `‖outerWeights θ‖ ^ 2`, and width-uniform even-moment bounds for
   `‖outerWeights θ‖ / √n₁`.
2. **Laurent–Massart chi-squared tail bounds**: sub-gamma cumulant characterization of
   `‖outerWeights θ‖ ^ 2 - n₁` and upper-tail inequalities for `‖outerWeights θ‖ ^ 2` and
   `‖outerWeights θ‖ ^ 2 / n₁`.
3. **Sharp two-sided standard Gaussian tail and sup-norm concentration**: complementary error
   function bound `(gaussianReal 0 1).real {z | a < |z|} ≤ exp(-a^2 / 2)` without a factor-of-2
   loss, exact product formula and Bernoulli tail bounds for `outerInfNorm (outerWeights θ)`, and
   high-probability logarithmic sup-norm concentration.
4. **Anchored Jacobian Lipschitz moduli and initialization Jacobian bounds**: definitions,
   measurability, nonnegativity, exact difference bounds, and `√2`-free deterministic and
   probabilistic upper bounds for `anchoredJacLip`, `anchoredDatasetJacLip`, and
   `‖shallowNetGrad Φ Φ' x θ₀‖`.

## Main declarations

- **Outer-weight laws & moments**: `map_outerWeights_gaussianInitMeasure`,
  `hasLaw_outerWeights_gaussianInitMeasure`, `iIndepFun_ofLp_stdGaussian`,
  `hasLaw_ofLp_stdGaussian`, `hasLaw_sq_ofLp_stdGaussian`, `hasLaw_norm_sq_stdGaussian`,
  `hasLaw_norm_outerWeights_sq_gaussianInitMeasure`,
  `exists_integral_div_sqrt_outerWeights_pow_two_mul_le`.
- **Laurent–Massart concentration**: `hasTwoSidedSubGammaMGF_norm_outerWeights_sq_sub`,
  `measureReal_norm_outerWeights_sq_ge_le`, `measureReal_norm_outerWeights_sq_gt_le`,
  `measureReal_norm_outerWeights_sq_div_ge_le`, `measureReal_norm_outerWeights_sq_div_gt_le`.
- **Gaussian tail & sup-norm concentration**: `measureReal_abs_gt_gaussianReal_le`,
  `measureReal_abs_ge_gaussianReal_le`, `measureReal_outerInfNorm_le_eq`,
  `measureReal_outerInfNorm_le_ge`, `measureReal_outerInfNorm_gt_le`,
  `measureReal_paramInfNorm_gt_le`.
- **Anchored Jacobian moduli**: `anchoredJacLip`, `anchoredDatasetJacLip`,
  `anchoredJacLip_nonneg`, `anchoredDatasetJacLip_nonneg`,
  `norm_shallowNetGrad_sub_le_anchoredJacLip`,
  `sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip`,
  `norm_shallowNetGrad_le`, `anchoredJacLip_le`, `anchoredDatasetJacLip_le`,
  `measurable_anchoredJacLip`, `measurable_anchoredDatasetJacLip`,
  `measureReal_jacobian_bounds_ge`, `measureReal_anchoredDatasetJacLip_le_ge`.

## Source correspondence

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Display `\eqref{eqmassart_laurent}` (line 1624): `measureReal_norm_outerWeights_sq_ge_le`,
    `measureReal_norm_outerWeights_sq_gt_le`, `measureReal_norm_outerWeights_sq_div_gt_le`.
  - Lemma B.14 (`\label{lem:supnorm}`, lines 1629–1639, proof lines 2371–2391):
    `measureReal_abs_gt_gaussianReal_le`, `measureReal_outerInfNorm_le_eq`,
    `measureReal_outerInfNorm_le_ge`, `measureReal_outerInfNorm_gt_le`.
  - Lemma B.15 (`\label{lem:jacobian}`, lines 1643–1652, proof lines 2393–2446):
    `anchoredJacLip`, `anchoredDatasetJacLip`, `norm_shallowNetGrad_le`, `anchoredJacLip_le`,
    `anchoredDatasetJacLip_le`, `measureReal_jacobian_bounds_ge`.

## Formalization Notes

- In Lemma B.14 (`\label{lem:supnorm}`, line 1631), the parameter `r` in `\sqrt{r\gamma\log n_1}`
  requires `0 ≤ r` (the proof at line 2383 sets `r ≥ 1`); `measureReal_outerInfNorm_le_ge` holds
  for all `1 ≤ n₁`, `0 ≤ r`, and `0 < γ`.
- In Lemma B.15 (`\label{lem:jacobian}`, line 1648 and proof line 2398), summing
  `∑_{v=1}^{n_1} n_1⁻¹ |Φ(h_v)|^2` over the `n_1` outer coordinates gives upper bound
  `‖Φ‖_∞^2` (hence additive term `funcSupNorm Φ` rather than `funcSupNorm Φ / √n₁`), and
  applying `\eqref{eqmassart_laurent}` with parameter `γ n_1` to obtain tail `exp(-γ n_1)` yields
  factor `√(2γ + 2√γ + 1)` on the first term (equal to `√5` at `γ = 1`, matching Assumption 4)
  rather than `√γ`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.Frobenius RealInnerProductSpace NNReal Nat

namespace Papers.arxiv_2509_24544

/-! ### 1. Outer-Weight Gaussian & Chi-Squared Laws and Normalized Even Moments -/

section OuterWeightLaw

private lemma map_ofLp_stdGaussian {ι : Type*} [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map WithLp.ofLp =
      Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  exact Measure.map_id

/-- Under `stdGaussian (EuclideanSpace ℝ ι)`, each coordinate `a ↦ a.ofLp i` has law
`gaussianReal 0 1`. -/
theorem hasLaw_ofLp_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    HasLaw (fun a : EuclideanSpace ℝ ι ↦ a.ofLp i) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hpi : HasLaw (WithLp.ofLp (p := 2) (V := ι → ℝ))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨(PiLp.continuous_ofLp 2 _).measurable.aemeasurable, map_ofLp_stdGaussian⟩
  exact (MeasureTheory.measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).fun_comp_hasLaw
    hpi

/-- Under `stdGaussian (EuclideanSpace ℝ ι)`, the coordinate projections `fun i a ↦ a.ofLp i` are
mutually independent. -/
theorem iIndepFun_ofLp_stdGaussian {ι : Type*} [Fintype ι] :
    iIndepFun (fun i (a : EuclideanSpace ℝ ι) ↦ a.ofLp i)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [iIndepFun_iff_hasLaw_pi_pi hasLaw_ofLp_stdGaussian]
  exact ⟨(PiLp.continuous_ofLp 2 _).measurable.aemeasurable, map_ofLp_stdGaussian⟩

/-- Pushing `gaussianInitMeasure n₀ n₁` forward along `outerWeights` yields
`stdGaussian (EuclideanSpace ℝ (Fin n₁))`. -/
theorem map_outerWeights_gaussianInitMeasure (n₀ n₁ : ℕ) :
    (gaussianInitMeasure n₀ n₁).map outerWeights = stdGaussian (EuclideanSpace ℝ (Fin n₁)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [gaussianInitMeasure_def, MeasureTheory.charFun_apply,
    MeasureTheory.integral_map measurable_outerWeights.aemeasurable (by fun_prop),
    charFun_stdGaussian]
  have hinner : ∀ θ : ParamSpace n₀ n₁,
      ⟪outerWeights θ, t⟫ =
        ⟪θ, mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) t⟫ := fun θ ↦ by
    rw [inner_paramSpace_eq, innerWeights_mkParams, outerWeights_mkParams]
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  have hnorm : ‖mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) t‖ = ‖t‖ := by
    have hsq : ‖mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) t‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [norm_paramSpace_sq, innerWeights_mkParams, outerWeights_mkParams, norm_zero, sq,
        zero_mul, zero_add]
    nlinarith [norm_nonneg (mkParams (0 : Matrix (Fin n₀) (Fin n₁) ℝ) t), norm_nonneg t]
  simp_rw [hinner, ← MeasureTheory.charFun_apply, charFun_stdGaussian, hnorm]

/-- Under `gaussianInitMeasure n₀ n₁`, `outerWeights` has law
`stdGaussian (EuclideanSpace ℝ (Fin n₁))`. -/
theorem hasLaw_outerWeights_gaussianInitMeasure (n₀ n₁ : ℕ) :
    HasLaw (outerWeights (n₀ := n₀) (n₁ := n₁)) (stdGaussian (EuclideanSpace ℝ (Fin n₁)))
      (gaussianInitMeasure n₀ n₁) :=
  ⟨measurable_outerWeights.aemeasurable, map_outerWeights_gaussianInitMeasure n₀ n₁⟩

/-- Under `gaussianInitMeasure n₀ n₁`, each outer weight `θ ↦ (outerWeights θ).ofLp v` has law
`gaussianReal 0 1`. -/
theorem hasLaw_outerWeights_apply_gaussianInitMeasure (n₀ : ℕ) {n₁ : ℕ} (v : Fin n₁) :
    HasLaw (fun θ : ParamSpace n₀ n₁ ↦ (outerWeights θ).ofLp v) (gaussianReal 0 1)
      (gaussianInitMeasure n₀ n₁) :=
  (hasLaw_ofLp_stdGaussian v).fun_comp (hasLaw_outerWeights_gaussianInitMeasure n₀ n₁)

/-- Under `gaussianInitMeasure n₀ n₁`, the outer-weight coordinates
`fun v θ ↦ (outerWeights θ).ofLp v` are mutually independent. -/
theorem iIndepFun_outerWeights_apply_gaussianInitMeasure (n₀ n₁ : ℕ) :
    iIndepFun (fun v (θ : ParamSpace n₀ n₁) ↦ (outerWeights θ).ofLp v)
      (gaussianInitMeasure n₀ n₁) := by
  rw [iIndepFun_iff_hasLaw_pi_pi (hasLaw_outerWeights_apply_gaussianInitMeasure n₀)]
  have hpi : HasLaw (WithLp.ofLp (p := 2) (V := Fin n₁ → ℝ))
      (Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin n₁))) :=
    ⟨(PiLp.continuous_ofLp 2 _).measurable.aemeasurable, map_ofLp_stdGaussian⟩
  exact hpi.fun_comp (hasLaw_outerWeights_gaussianInitMeasure n₀ n₁)

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin n₁))`, each squared coordinate `a ↦ (a.ofLp v) ^ 2`
has law `TauCeti.Probability.chiSquaredMeasure 1`. -/
theorem hasLaw_sq_ofLp_stdGaussian {n₁ : ℕ} (v : Fin n₁) :
    HasLaw (fun a : EuclideanSpace ℝ (Fin n₁) ↦ (a.ofLp v) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 1) (stdGaussian (EuclideanSpace ℝ (Fin n₁))) := by
  have hsq : HasLaw (fun z : ℝ ↦ z ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
      (gaussianReal 0 1) :=
    ⟨(continuous_pow 2).measurable.aemeasurable, TauCeti.Probability.gaussianReal_map_sq⟩
  exact hsq.fun_comp (hasLaw_ofLp_stdGaussian v)

/-- Under `stdGaussian (EuclideanSpace ℝ (Fin n₁))`, the squared Euclidean norm `a ↦ ‖a‖ ^ 2` has
law `TauCeti.Probability.chiSquaredMeasure n₁`. -/
theorem hasLaw_norm_sq_stdGaussian (n₁ : ℕ) :
    HasLaw (fun a : EuclideanSpace ℝ (Fin n₁) ↦ ‖a‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure n₁) (stdGaussian (EuclideanSpace ℝ (Fin n₁))) := by
  refine ⟨(continuous_norm.pow 2).measurable.aemeasurable, ?_⟩
  have hmap := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin n₁))
  rwa [finrank_euclideanSpace_fin] at hmap

/-- Under `gaussianInitMeasure n₀ n₁`, `θ ↦ ‖outerWeights θ‖ ^ 2` has law
`TauCeti.Probability.chiSquaredMeasure n₁`. -/
theorem hasLaw_norm_outerWeights_sq_gaussianInitMeasure (n₀ n₁ : ℕ) :
    HasLaw (fun θ : ParamSpace n₀ n₁ ↦ ‖outerWeights θ‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure n₁) (gaussianInitMeasure n₀ n₁) :=
  (hasLaw_norm_sq_stdGaussian n₁).fun_comp (hasLaw_outerWeights_gaussianInitMeasure n₀ n₁)

/-- Even moments `θ ↦ ‖outerWeights θ‖ ^ (2 * m)` are integrable under
`gaussianInitMeasure n₀ n₁`. -/
theorem integrable_norm_outerWeights_pow_two_mul (n₀ n₁ m : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖outerWeights θ‖ ^ (2 * m))
      (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · have hzero : (fun θ : ParamSpace n₀ 0 ↦ ‖outerWeights θ‖ ^ (2 * m)) =
        fun _ ↦ (0 : ℝ) ^ (2 * m) := by
      ext θ; simp [Subsingleton.elim (outerWeights θ) 0]
    rw [hzero]
    exact integrable_const _
  · have hpos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
    have hrpow : Integrable (fun x : ℝ ↦ x ^ (m : ℝ))
        (TauCeti.Probability.chiSquaredMeasure n₁) := by
      rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hpos]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcomp := (hasLaw_norm_outerWeights_sq_gaussianInitMeasure n₀ n₁).integrable_comp hrpow
    refine hcomp.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast, ← pow_mul]

/-- Sharp uniform bound on normalized even moments of `outerWeights` under
`gaussianInitMeasure n₀ n₁`: for `1 ≤ n₁`, the `(2 * m)`-th moment of `‖outerWeights θ‖ / √n₁` is
bounded by `(2 * m - 1)‼`. -/
theorem integral_div_sqrt_outerWeights_pow_two_mul_le {n₀ n₁ : ℕ} (hn₁ : 1 ≤ n₁) (m : ℕ) :
    ∫ θ, (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) ≤
      ((2 * m - 1)‼ : ℝ) := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega : 0 < n₁)
  have hconv : ∀ θ : ParamSpace n₀ n₁,
      (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * m) ≤
        (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, ((outerWeights θ).ofLp v) ^ (2 * m) := fun θ ↦ by
    have hrew : (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * m) =
        (∑ v : Fin n₁, (n₁ : ℝ)⁻¹ * ((outerWeights θ).ofLp v) ^ 2) ^ m := by
      rw [pow_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg n₁), EuclideanSpace.real_norm_sq_eq,
        div_eq_inv_mul, Finset.mul_sum]
    rw [hrew, Finset.mul_sum]
    have hpow := (convexOn_pow m).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin n₁ ↦ (n₁ : ℝ)⁻¹)
      (p := fun v : Fin n₁ ↦ ((outerWeights θ).ofLp v) ^ 2)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn₁_pos.ne'])
      (fun v _ ↦ sq_nonneg _)
    simpa only [smul_eq_mul, ← pow_mul] using hpow
  have hint_lhs : Integrable (fun θ : ParamSpace n₀ n₁ ↦
      (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * m)) (gaussianInitMeasure n₀ n₁) := by
    simp_rw [div_pow]
    exact (integrable_norm_outerWeights_pow_two_mul n₀ n₁ m).div_const _
  have hint_coord : ∀ v : Fin n₁, Integrable (fun θ : ParamSpace n₀ n₁ ↦
      ((outerWeights θ).ofLp v) ^ (2 * m)) (gaussianInitMeasure n₀ n₁) := fun v ↦ by
    have hrpow : Integrable (fun x : ℝ ↦ x ^ (m : ℝ))
        (TauCeti.Probability.chiSquaredMeasure 1) := by
      rw [TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff zero_lt_one]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsq : HasLaw (fun θ : ParamSpace n₀ n₁ ↦ ((outerWeights θ).ofLp v) ^ 2)
        (TauCeti.Probability.chiSquaredMeasure 1) (gaussianInitMeasure n₀ n₁) :=
      (hasLaw_sq_ofLp_stdGaussian v).fun_comp (hasLaw_outerWeights_gaussianInitMeasure n₀ n₁)
    refine (hsq.integrable_comp hrpow).congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast, ← pow_mul]
  have hmom : ∀ v : Fin n₁,
      ∫ θ, ((outerWeights θ).ofLp v) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) =
        ((2 * m - 1)‼ : ℝ) := fun v ↦ by
    have hcomp : ∫ θ, ((outerWeights θ).ofLp v) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) =
        ∫ z : ℝ, z ^ (2 * m) ∂(gaussianReal 0 1) :=
      (hasLaw_outerWeights_apply_gaussianInitMeasure n₀ v).integral_comp
        (f := fun z : ℝ ↦ z ^ (2 * m)) (continuous_pow (2 * m)).measurable.aestronglyMeasurable
    have hgauss := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at hgauss
    exact hcomp.trans hgauss
  calc ∫ θ, (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁)
      ≤ ∫ θ, (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, ((outerWeights θ).ofLp v) ^ (2 * m)
          ∂(gaussianInitMeasure n₀ n₁) :=
        integral_mono hint_lhs
          ((integrable_finsetSum _ fun v _ ↦ hint_coord v).const_mul _) hconv
    _ = (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
          ∫ θ, ((outerWeights θ).ofLp v) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) := by
        rw [integral_const_mul, integral_finsetSum _ fun v _ ↦ hint_coord v]
    _ = ((2 * m - 1)‼ : ℝ) := by
        simp_rw [hmom]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn₁_pos.ne']

/-- Uniform positive constant upper-bounding the `(2 * m)`-th moment of `‖outerWeights θ‖ / √n₁`
under `gaussianInitMeasure n₀ n₁` across all `n₀` and `1 ≤ n₁`. -/
theorem exists_integral_div_sqrt_outerWeights_pow_two_mul_le (m : ℕ) :
    ∃ C > 0, ∀ n₀ n₁ : ℕ, 1 ≤ n₁ →
      ∫ θ, (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) ≤ C :=
  ⟨((2 * m - 1)‼ : ℝ) + 1, by positivity, fun n₀ n₁ hn₁ ↦
    (integral_div_sqrt_outerWeights_pow_two_mul_le hn₁ m).trans (by linarith)⟩

end OuterWeightLaw

/-! ### 2. Laurent–Massart Chi-Squared Concentration -/

section LaurentMassart

/-- Under `gaussianInitMeasure n₀ n₁`, the centered squared outer-weight norm
`‖outerWeights θ‖ ^ 2 - n₁` is two-sided `(2 * n₁, 2)`-sub-gamma. -/
theorem hasTwoSidedSubGammaMGF_norm_outerWeights_sq_sub (n₀ n₁ : ℕ) :
    HasTwoSidedSubGammaMGF (fun θ : ParamSpace n₀ n₁ ↦ ‖outerWeights θ‖ ^ 2 - (n₁ : ℝ))
      (2 * n₁) 2 (gaussianInitMeasure n₀ n₁) := by
  have hchi := ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (n₁ : ℝ≥0)
  have hlaw := hasLaw_norm_outerWeights_sq_gaussianInitMeasure n₀ n₁
  rw [← NNReal.coe_natCast n₁] at hlaw
  exact HasTwoSidedSubGammaMGF.of_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hchi)

/-- Laurent–Massart upper-tail bound (`≤` event) for `‖outerWeights θ‖ ^ 2` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_norm_outerWeights_sq_ge_le {n₀ n₁ : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    (gaussianInitMeasure n₀ n₁).real
        {θ | 2 * γ + 2 * Real.sqrt (γ * (n₁ : ℝ)) + (n₁ : ℝ) ≤ ‖outerWeights θ‖ ^ 2} ≤
      Real.exp (-γ) := by
  have htail := (hasTwoSidedSubGammaMGF_norm_outerWeights_sq_sub n₀ n₁).right
    |>.measureReal_ge_quantile_le (Or.inr zero_lt_two) hγ.le
  have hset : {θ : ParamSpace n₀ n₁ |
        2 * γ + 2 * Real.sqrt (γ * (n₁ : ℝ)) + (n₁ : ℝ) ≤ ‖outerWeights θ‖ ^ 2} =
      {θ : ParamSpace n₀ n₁ |
        Real.sqrt (2 * ((2 * n₁ : ℝ≥0) : ℝ) * γ) + ((2 : ℝ≥0) : ℝ) * γ ≤
          ‖outerWeights θ‖ ^ 2 - (n₁ : ℝ)} := by
    ext θ
    have hsqrt : Real.sqrt (2 * ((2 * n₁ : ℝ≥0) : ℝ) * γ) = 2 * Real.sqrt (γ * (n₁ : ℝ)) := by
      have hrew : 2 * ((2 * n₁ : ℝ≥0) : ℝ) * γ = 2 ^ 2 * (γ * (n₁ : ℝ)) := by push_cast; ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    simp only [Set.mem_ofPred_eq, hsqrt, NNReal.coe_ofNat]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact htail

/-- Strict Laurent–Massart upper-tail bound (`<` event) for `‖outerWeights θ‖ ^ 2` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_norm_outerWeights_sq_gt_le {n₀ n₁ : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    (gaussianInitMeasure n₀ n₁).real
        {θ | 2 * γ + 2 * Real.sqrt (γ * (n₁ : ℝ)) + (n₁ : ℝ) < ‖outerWeights θ‖ ^ 2} ≤
      Real.exp (-γ) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun ⦃_⦄ hθ ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hθ)))).trans
    (measureReal_norm_outerWeights_sq_ge_le hγ)

/-- Rescaled Laurent–Massart upper-tail bound (`≤` event) for `‖outerWeights θ‖ ^ 2 / n₁` under
`gaussianInitMeasure n₀ n₁` when `1 ≤ n₁`. -/
theorem measureReal_norm_outerWeights_sq_div_ge_le {n₀ n₁ : ℕ} (hn₁ : 1 ≤ n₁) {γ : ℝ}
    (hγ : 0 < γ) :
    (gaussianInitMeasure n₀ n₁).real
        {θ | 2 * γ + 2 * Real.sqrt γ + 1 ≤ ‖outerWeights θ‖ ^ 2 / (n₁ : ℝ)} ≤
      Real.exp (-γ * (n₁ : ℝ)) := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega : 0 < n₁)
  have hγn : 0 < γ * (n₁ : ℝ) := mul_pos hγ hn₁_pos
  have hbase := measureReal_norm_outerWeights_sq_ge_le (n₀ := n₀) (n₁ := n₁) hγn
  have hset : {θ : ParamSpace n₀ n₁ |
        2 * γ + 2 * Real.sqrt γ + 1 ≤ ‖outerWeights θ‖ ^ 2 / (n₁ : ℝ)} =
      {θ : ParamSpace n₀ n₁ |
        2 * (γ * (n₁ : ℝ)) + 2 * Real.sqrt (γ * (n₁ : ℝ) * (n₁ : ℝ)) + (n₁ : ℝ) ≤
          ‖outerWeights θ‖ ^ 2} := by
    ext θ
    have hsqrt : Real.sqrt (γ * (n₁ : ℝ) * (n₁ : ℝ)) = Real.sqrt γ * (n₁ : ℝ) := by
      rw [mul_assoc, ← sq, Real.sqrt_mul hγ.le, Real.sqrt_sq hn₁_pos.le]
    simp only [Set.mem_ofPred_eq, hsqrt, le_div_iff₀ hn₁_pos]
    constructor <;> intro h <;> linarith
  rw [hset, show -γ * (n₁ : ℝ) = -(γ * (n₁ : ℝ)) by ring]
  exact hbase

/-- Strict rescaled Laurent–Massart upper-tail bound (`<` event) for `‖outerWeights θ‖ ^ 2 / n₁`
under `gaussianInitMeasure n₀ n₁` when `1 ≤ n₁`. -/
theorem measureReal_norm_outerWeights_sq_div_gt_le {n₀ n₁ : ℕ} (hn₁ : 1 ≤ n₁) {γ : ℝ}
    (hγ : 0 < γ) :
    (gaussianInitMeasure n₀ n₁).real
        {θ | 2 * γ + 2 * Real.sqrt γ + 1 < ‖outerWeights θ‖ ^ 2 / (n₁ : ℝ)} ≤
      Real.exp (-γ * (n₁ : ℝ)) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun ⦃_⦄ hθ ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hθ)))).trans
    (measureReal_norm_outerWeights_sq_div_ge_le hn₁ hγ)

end LaurentMassart

/-! ### 3. Sharp Standard Gaussian Tail and Sup-Norm Concentration -/

section SupNormConcentration

private lemma erfc_le_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.Real.erfc u ≤ Real.exp (-u ^ 2) := by
  let G : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2) - TauCeti.Real.erfc x
  suffices hG : 0 ≤ G u by dsimp [G] at hG; linarith
  have hderiv : ∀ x : ℝ, HasDerivAt G ((2 / Real.sqrt Real.pi - 2 * x) * Real.exp (-x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) (Real.exp (-x ^ 2) * -(2 * x)) x := by
      simpa using (((hasDerivAt_pow 2 x).neg).exp)
    convert h1.sub (TauCeti.Real.hasDerivAt_erfc x) using 1
    ring
  have hcont : Continuous G := Differentiable.continuous fun x ↦ (hderiv x).differentiableAt
  have hG0 : G 0 = 0 := by simp [G]
  let c : ℝ := 1 / Real.sqrt Real.pi
  rcases le_total u c with huc | hcu
  · have hmono : MonotoneOn G (Set.Icc 0 c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hcont.continuousOn
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [(hderiv x).deriv]
      have hxc : x ≤ c := (interior_subset hx).2
      have hsub : 0 ≤ 2 / Real.sqrt Real.pi - 2 * x := by
        have : 2 * x ≤ 2 * (1 / Real.sqrt Real.pi) := mul_le_mul_of_nonneg_left hxc zero_le_two
        linarith [show 2 * (1 / Real.sqrt Real.pi) = 2 / Real.sqrt Real.pi by ring]
      exact mul_nonneg hsub (Real.exp_pos _).le
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, by positivity⟩
    exact hG0 ▸ hmono h0mem ⟨hu, huc⟩ hu
  · have hanti : AntitoneOn G (Set.Ici c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici c) hcont.continuousOn
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [(hderiv x).deriv]
      have hcx : c ≤ x := interior_subset hx
      have hsub : 2 / Real.sqrt Real.pi - 2 * x ≤ 0 := by
        have : 2 * (1 / Real.sqrt Real.pi) ≤ 2 * x := mul_le_mul_of_nonneg_left hcx zero_le_two
        linarith [show 2 * (1 / Real.sqrt Real.pi) = 2 / Real.sqrt Real.pi by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hsub (Real.exp_pos _).le
    have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop := by
        simpa only [sq, id_eq] using Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id
      have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsq)
      simpa using hexp.sub TauCeti.Real.tendsto_erfc_atTop
    exact le_of_tendsto htend ((Filter.eventually_ge_atTop u).mono fun x hux ↦
      hanti hcu (hcu.trans hux) hux)

/-- Sharp two-sided standard Gaussian tail bound (`<` event): for every `0 ≤ a`,
`(gaussianReal 0 1).real {z | a < |z|} ≤ exp(-a^2 / 2)` without a factor of `2`. -/
theorem measureReal_abs_gt_gaussianReal_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {z : ℝ | a < |z|} ≤ Real.exp (-a ^ 2 / 2) := by
  have hset : {z : ℝ | a < |z|} = Set.Iio (-a) ∪ Set.Ioi a := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg,
      or_comm]
  have hdisj : Disjoint (Set.Iio (-a)) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hz₁ hz₂; linarith
  have hsymm : (gaussianReal 0 1).real (Set.Iio (-a)) = (gaussianReal 0 1).real (Set.Ioi a) := by
    have hmap : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-a) = Set.Ioi a := by ext z; simp
    calc (gaussianReal 0 1).real (Set.Iio (-a))
        = ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x)).real (Set.Iio (-a)) := by rw [hmap]
      _ = (gaussianReal 0 1).real (Set.Ioi a) := by
          rw [Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iio, hpre,
            ← Measure.real_def]
  have htail := TauCeti.Probability.measureReal_Ioi_gaussianReal 0 (v := 1) one_ne_zero a
  rw [hset, measureReal_union hdisj measurableSet_Ioi, hsymm, htail]
  have herfc : TauCeti.Real.erfc ((a - 0) / Real.sqrt (2 * ((1 : ℝ≥0) : ℝ))) / 2 +
      TauCeti.Real.erfc ((a - 0) / Real.sqrt (2 * ((1 : ℝ≥0) : ℝ))) / 2 =
      TauCeti.Real.erfc (a / Real.sqrt 2) := by
    simp only [sub_zero, NNReal.coe_one, mul_one]; ring
  rw [herfc]
  refine (erfc_le_exp_neg_sq (div_nonneg ha (Real.sqrt_nonneg 2))).trans_eq ?_
  rw [div_pow, Real.sq_sqrt zero_le_two, neg_div]

/-- Sharp two-sided standard Gaussian tail bound (`≤` event): for every `0 ≤ a`,
`(gaussianReal 0 1).real {z | a ≤ |z|} ≤ exp(-a^2 / 2)`. -/
theorem measureReal_abs_ge_gaussianReal_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {z : ℝ | a ≤ |z|} ≤ Real.exp (-a ^ 2 / 2) := by
  rcases eq_or_lt_of_le ha with rfl | _
  · have huniv : {z : ℝ | 0 ≤ |z|} = Set.univ := Set.eq_univ_of_forall fun z ↦ abs_nonneg z
    rw [huniv]; simp
  · have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hnull : (gaussianReal 0 1) ({a} ∪ {-a}) = 0 :=
      measure_union_null (measure_singleton a) (measure_singleton (-a))
    have hsub : {z : ℝ | a ≤ |z|} ⊆ {z : ℝ | a < |z|} ∪ ({a} ∪ {-a}) :=
      fun z hz ↦ by
        rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hz) with hlt | heq
        · exact Or.inl (Set.mem_ofPred_eq.mpr hlt)
        · rcases abs_cases z with ⟨hz_pos, _⟩ | ⟨hz_neg, _⟩
          · exact Or.inr (Or.inl (Set.mem_singleton_iff.mpr (by linarith)))
          · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))
    have hle : (gaussianReal 0 1) {z : ℝ | a ≤ |z|} ≤ (gaussianReal 0 1) {z : ℝ | a < |z|} :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans
      (measureReal_abs_gt_gaussianReal_le ha)

private lemma continuous_sup_nnnorm {ι : Type*} [Fintype ι] :
    Continuous fun x : EuclideanSpace ℝ ι ↦
      ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) := by
  refine NNReal.continuous_coe.comp ?_
  suffices ∀ s : Finset ι,
      Continuous fun x : EuclideanSpace ℝ ι ↦ s.sup fun i ↦ ‖x.ofLp i‖₊ from this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s _ ih =>
      simp_rw [Finset.sup_insert]
      exact (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).nnNorm).sup ih

private lemma measurable_sup_nnnorm {ι : Type*} [Fintype ι] :
    Measurable fun x : EuclideanSpace ℝ ι ↦
      ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) :=
  continuous_sup_nnnorm.measurable

/-- Continuity of `outerInfNorm`. -/
@[fun_prop] theorem continuous_outerInfNorm {n₁ : ℕ} :
    Continuous (outerInfNorm (n₁ := n₁)) := by
  rw [funext outerInfNorm_def]; exact continuous_sup_nnnorm

/-- Measurability of `outerInfNorm`. -/
@[fun_prop] theorem measurable_outerInfNorm {n₁ : ℕ} :
    Measurable (outerInfNorm (n₁ := n₁)) :=
  continuous_outerInfNorm.measurable

/-- Continuity of `paramInfNorm`. -/
@[fun_prop] theorem continuous_paramInfNorm {n₀ n₁ : ℕ} :
    Continuous (paramInfNorm (n₀ := n₀) (n₁ := n₁)) := by
  rw [funext paramInfNorm_def]; exact continuous_sup_nnnorm

/-- Measurability of `paramInfNorm`. -/
@[fun_prop] theorem measurable_paramInfNorm {n₀ n₁ : ℕ} :
    Measurable (paramInfNorm (n₀ := n₀) (n₁ := n₁)) :=
  continuous_paramInfNorm.measurable

private lemma measureReal_sup_nnnorm_le_eq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι | ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) ≤ a} =
      (1 - (gaussianReal 0 1).real {z : ℝ | a < |z|}) ^ Fintype.card ι := by
  have hset : {x : EuclideanSpace ℝ ι |
        ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) ≤ a} =
      ⋂ i : ι, {x : EuclideanSpace ℝ ι | |x.ofLp i| ≤ a} := by
    ext x
    lift a to ℝ≥0 using ha
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, NNReal.coe_le_coe, Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left]
    exact ⟨fun h i ↦ by exact_mod_cast h i, fun h i ↦ by exact_mod_cast h i⟩
  have hmeas_inter : (stdGaussian (EuclideanSpace ℝ ι))
      (⋂ i : ι, {x : EuclideanSpace ℝ ι | |x.ofLp i| ≤ a}) =
      ((gaussianReal 0 1) {z : ℝ | |z| ≤ a}) ^ Fintype.card ι := by
    rw [iIndepFun_ofLp_stdGaussian.meas_iInter
      (s := fun i ↦ {x : EuclideanSpace ℝ ι | |x.ofLp i| ≤ a}) fun i ↦
      ⟨{z : ℝ | |z| ≤ a}, measurableSet_Iic.preimage continuous_abs.measurable, rfl⟩]
    have hmarg : ∀ i : ι, (stdGaussian (EuclideanSpace ℝ ι))
        {x : EuclideanSpace ℝ ι | |x.ofLp i| ≤ a} = (gaussianReal 0 1) {z : ℝ | |z| ≤ a} :=
      fun i ↦ (hasLaw_ofLp_stdGaussian i).measure_eq (p := fun z ↦ |z| ≤ a)
        (measurableSet_Iic.preimage continuous_abs.measurable)
    simp_rw [hmarg, Finset.prod_const, Finset.card_univ]
  rw [hset, Measure.real_def, hmeas_inter, ENNReal.toReal_pow, ← Measure.real_def]
  have hcompl : {z : ℝ | |z| ≤ a} = {z : ℝ | a < |z|}ᶜ := by ext z; simp
  have hs : MeasurableSet {z : ℝ | a < |z|} :=
    measurableSet_Ioi.preimage continuous_abs.measurable
  rw [hcompl, probReal_compl_eq_one_sub hs]

private lemma measureReal_sup_nnnorm_le_ge_exp {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 ≤ a) :
    1 - (Fintype.card ι : ℝ) * Real.exp (-a ^ 2 / 2) ≤
      (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι | ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) ≤ a} := by
  rw [measureReal_sup_nnnorm_le_eq ha]
  set p : ℝ := (gaussianReal 0 1).real {z : ℝ | a < |z|}
  have hp_le_one : p ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans_eq
      (by simp)
  have hbern : 1 + (Fintype.card ι : ℝ) * (-p) ≤ (1 + (-p)) ^ Fintype.card ι :=
    one_add_mul_le_pow (by linarith) (Fintype.card ι)
  rw [← sub_eq_add_neg] at hbern
  have hmul : (Fintype.card ι : ℝ) * p ≤ (Fintype.card ι : ℝ) * Real.exp (-a ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (measureReal_abs_gt_gaussianReal_le ha) (Nat.cast_nonneg _)
  linarith

private lemma measureReal_sup_nnnorm_gt_le_exp {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x : EuclideanSpace ℝ ι | a < ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ)} ≤
      (Fintype.card ι : ℝ) * Real.exp (-a ^ 2 / 2) := by
  have hcompl : {x : EuclideanSpace ℝ ι |
        a < ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ)} =
      {x : EuclideanSpace ℝ ι |
        ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) ≤ a}ᶜ := by
    ext x; simp
  have hs : MeasurableSet {x : EuclideanSpace ℝ ι |
      ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) ≤ a} :=
    measurableSet_Iic.preimage measurable_sup_nnnorm
  rw [hcompl, probReal_compl_eq_one_sub hs]
  linarith [measureReal_sup_nnnorm_le_ge_exp (ι := ι) ha]

/-- Exact distribution function of `outerInfNorm (outerWeights θ)` under
`gaussianInitMeasure n₀ n₁` for `0 ≤ a`. -/
theorem measureReal_outerInfNorm_le_eq (n₀ n₁ : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianInitMeasure n₀ n₁).real {θ | outerInfNorm (outerWeights θ) ≤ a} =
      (1 - (gaussianReal 0 1).real {z : ℝ | a < |z|}) ^ n₁ := by
  rw [(hasLaw_outerWeights_gaussianInitMeasure n₀ n₁).measureReal_eq
    (p := fun x ↦ outerInfNorm x ≤ a) (measurableSet_Iic.preimage measurable_outerInfNorm)]
  simpa only [outerInfNorm_def, Fintype.card_fin] using
    measureReal_sup_nnnorm_le_eq (ι := Fin n₁) ha

/-- Lower-tail bound `1 - n₁ * exp(-a^2 / 2)` for `outerInfNorm (outerWeights θ) ≤ a` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_outerInfNorm_le_ge_exp (n₀ n₁ : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    1 - (n₁ : ℝ) * Real.exp (-a ^ 2 / 2) ≤
      (gaussianInitMeasure n₀ n₁).real {θ | outerInfNorm (outerWeights θ) ≤ a} := by
  rw [(hasLaw_outerWeights_gaussianInitMeasure n₀ n₁).measureReal_eq
    (p := fun x ↦ outerInfNorm x ≤ a) (measurableSet_Iic.preimage measurable_outerInfNorm)]
  simpa only [outerInfNorm_def, Fintype.card_fin] using
    measureReal_sup_nnnorm_le_ge_exp (ι := Fin n₁) ha

/-- Upper-tail bound `n₁ * exp(-a^2 / 2)` for `a < outerInfNorm (outerWeights θ)` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_outerInfNorm_gt_le_exp (n₀ n₁ : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianInitMeasure n₀ n₁).real {θ | a < outerInfNorm (outerWeights θ)} ≤
      (n₁ : ℝ) * Real.exp (-a ^ 2 / 2) := by
  rw [(hasLaw_outerWeights_gaussianInitMeasure n₀ n₁).measureReal_eq
    (p := fun x ↦ a < outerInfNorm x) (measurableSet_Ioi.preimage measurable_outerInfNorm)]
  simpa only [outerInfNorm_def, Fintype.card_fin] using
    measureReal_sup_nnnorm_gt_le_exp (ι := Fin n₁) ha

private lemma mul_exp_neg_sqrt_log_sq_div_two {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {r γ : ℝ} (hr : 0 ≤ r)
    (hγ : 0 ≤ γ) :
    (n₁ : ℝ) * Real.exp (-Real.sqrt (r * γ * Real.log (n₁ : ℝ)) ^ 2 / 2) =
      1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) := by
  have hn₁_one : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₁_pos : (0 : ℝ) < n₁ := by positivity
  have hlog : 0 ≤ Real.log (n₁ : ℝ) := Real.log_nonneg hn₁_one
  have harg : 0 ≤ r * γ * Real.log (n₁ : ℝ) := by positivity
  calc (n₁ : ℝ) * Real.exp (-Real.sqrt (r * γ * Real.log (n₁ : ℝ)) ^ 2 / 2)
      = (n₁ : ℝ) ^ (1 : ℝ) * (n₁ : ℝ) ^ (-(r * γ / 2)) := by
          rw [Real.rpow_one, Real.sq_sqrt harg,
            show -(r * γ * Real.log (n₁ : ℝ)) / 2 = Real.log (n₁ : ℝ) * -(r * γ / 2) by ring,
            ← Real.rpow_def_of_pos hn₁_pos]
    _ = 1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) := by
          rw [← Real.rpow_add hn₁_pos, show (1 : ℝ) + -(r * γ / 2) = -(r * γ / 2 - 1) by ring,
            Real.rpow_neg hn₁_pos.le, one_div]

/-- High-probability logarithmic sup-norm bound for `outerInfNorm (outerWeights θ)` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_outerInfNorm_le_ge {n₀ n₁ : ℕ} (hn₁ : 1 ≤ n₁) {r : ℝ} (hr : 0 ≤ r)
    {γ : ℝ} (hγ : 0 < γ) :
    1 - 1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) ≤
      (gaussianInitMeasure n₀ n₁).real
        {θ | outerInfNorm (outerWeights θ) ≤ Real.sqrt (r * γ * Real.log (n₁ : ℝ))} := by
  rw [← mul_exp_neg_sqrt_log_sq_div_two hn₁ hr hγ.le]
  exact measureReal_outerInfNorm_le_ge_exp n₀ n₁ (Real.sqrt_nonneg _)

/-- Upper-tail probability bound for `√(r * γ * log n₁) < outerInfNorm (outerWeights θ)` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_outerInfNorm_gt_le {n₀ n₁ : ℕ} (hn₁ : 1 ≤ n₁) {r : ℝ} (hr : 0 ≤ r)
    {γ : ℝ} (hγ : 0 < γ) :
    (gaussianInitMeasure n₀ n₁).real
        {θ | Real.sqrt (r * γ * Real.log (n₁ : ℝ)) < outerInfNorm (outerWeights θ)} ≤
      1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) := by
  rw [← mul_exp_neg_sqrt_log_sq_div_two hn₁ hr hγ.le]
  exact measureReal_outerInfNorm_gt_le_exp n₀ n₁ (Real.sqrt_nonneg _)

/-- Full-parameter sup-norm upper-tail bound for `paramInfNorm θ` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_paramInfNorm_gt_le (n₀ n₁ : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianInitMeasure n₀ n₁).real {θ | a < paramInfNorm θ} ≤
      ((n₀ * n₁ + n₁ : ℕ) : ℝ) * Real.exp (-a ^ 2 / 2) := by
  rw [gaussianInitMeasure_def]
  have hcard : Fintype.card (ParamIdx n₀ n₁) = n₀ * n₁ + n₁ := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simpa only [paramInfNorm_def, hcard] using
    measureReal_sup_nnnorm_gt_le_exp (ι := ParamIdx n₀ n₁) ha

end SupNormConcentration

/-! ### 4. Anchored Jacobian Lipschitz Moduli and Initialization Jacobian Concentration -/

section AnchoredJacobian

variable {n₀ n₁ n : ℕ}

/-- Pointwise-anchored Lipschitz modulus of `θ ↦ shallowNetGrad Φ Φ' x θ` around `θ₀`. -/
noncomputable def anchoredJacLip (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) : ℝ :=
  sSup {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧
    K = ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖ / ‖θ - θ₀‖}

/-- Pointwise-anchored dataset Jacobian Lipschitz modulus of `(shallowNetGrad Φ Φ' (𝒳 i) ·)_{i}`
around `θ₀`. -/
noncomputable def anchoredDatasetJacLip (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) : ℝ :=
  sSup {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧
    K = Real.sqrt
      (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) /
      ‖θ - θ₀‖}

theorem anchoredJacLip_def (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) :
    anchoredJacLip Φ Φ' x θ₀ = sSup {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧
      K = ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖ / ‖θ - θ₀‖} := by rfl

theorem anchoredDatasetJacLip_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) :
    anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ = sSup {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧
      K = Real.sqrt
        (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) /
        ‖θ - θ₀‖} := by rfl

/-- Continuity of `θ ↦ shallowNetGrad Φ Φ' x θ` when `Φ` and `Φ'` are continuous. -/
theorem continuous_shallowNetGrad {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) :
    Continuous (shallowNetGrad Φ Φ' x : ParamSpace n₀ n₁ → ParamSpace n₀ n₁) := by
  rw [funext (shallowNetGrad_def Φ Φ' x)]
  refine continuous_mkParams.comp (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun u ↦ continuous_pi fun v ↦ ?_
    exact (((continuous_const.mul (hΦ'.comp (continuous_preactivation x v))).mul
      ((continuous_apply v).comp ((PiLp.continuous_ofLp 2 _).comp continuous_outerWeights))))
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v ↦
      continuous_const.mul (hΦ.comp (continuous_preactivation x v)))

/-- Measurability of `θ ↦ shallowNetGrad Φ Φ' x θ` when `Φ` and `Φ'` are continuous. -/
theorem measurable_shallowNetGrad {Φ Φ' : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) :
    Measurable (shallowNetGrad Φ Φ' x : ParamSpace n₀ n₁ → ParamSpace n₀ n₁) :=
  (continuous_shallowNetGrad hΦ hΦ' x).measurable

/-- Nonnegativity of `anchoredJacLip Φ Φ' x θ₀`. -/
theorem anchoredJacLip_nonneg (Φ Φ' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) : 0 ≤ anchoredJacLip Φ Φ' x θ₀ := by
  rw [anchoredJacLip_def]
  refine Real.sSup_nonneg ?_
  rintro K ⟨θ, _, rfl⟩
  positivity

/-- Nonnegativity of `anchoredDatasetJacLip Φ Φ' 𝒳 θ₀`. -/
theorem anchoredDatasetJacLip_nonneg (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) : 0 ≤ anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ := by
  rw [anchoredDatasetJacLip_def]
  refine Real.sSup_nonneg ?_
  rintro K ⟨θ, _, rfl⟩
  positivity

private lemma frobenius_sq {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : k, (M i j) ^ 2 := by
  have hnn : ‖M‖₊ ^ 2 = ∑ i : m, ∑ j : k, ‖M i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn

/-- Deterministic Euclidean norm bound on `shallowNetGrad Φ Φ' x θ₀` under bounded-Lipschitz
activation regularity. -/
theorem norm_shallowNetGrad_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (θ₀ : ParamSpace n₀ n₁) :
    ‖shallowNetGrad Φ Φ' x θ₀‖ ≤
      ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        funcSupNorm Φ := by
  set A : ℝ := ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  set B : ℝ := funcSupNorm Φ
  have hA : 0 ≤ A := by positivity [hΦ.funcSupNorm_deriv_nonneg]
  have hB : 0 ≤ B := hΦ.funcSupNorm_nonneg
  have dinner : ‖innerWeights (shallowNetGrad Φ Φ' x θ₀)‖ ^ 2 ≤ A ^ 2 := by
    rw [frobenius_sq]
    have hle : ∀ u : Fin n₀, ∀ v : Fin n₁,
        (innerWeights (shallowNetGrad Φ Φ' x θ₀) u v) ^ 2 ≤
          ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (x.ofLp u) ^ 2 *
            (funcSupNorm Φ') ^ 2 * ((outerWeights θ₀).ofLp v) ^ 2 := fun u v ↦ by
      rw [innerWeights_shallowNetGrad_apply]
      have hderiv_sq : (Φ' (preactivation x θ₀ v)) ^ 2 ≤ (funcSupNorm Φ') ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΦ.abs_deriv_le_funcSupNorm _) 2
      have hfac : 0 ≤ ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (x.ofLp u) ^ 2 *
          ((outerWeights θ₀).ofLp v) ^ 2 := by positivity
      calc ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
              Φ' (preactivation x θ₀ v) * (outerWeights θ₀).ofLp v) ^ 2
          = (((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (x.ofLp u) ^ 2 *
              ((outerWeights θ₀).ofLp v) ^ 2) * (Φ' (preactivation x θ₀ v)) ^ 2 := by ring
        _ ≤ (((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (x.ofLp u) ^ 2 *
              ((outerWeights θ₀).ofLp v) ^ 2) * (funcSupNorm Φ') ^ 2 :=
            mul_le_mul_of_nonneg_left hderiv_sq hfac
        _ = ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (x.ofLp u) ^ 2 *
              (funcSupNorm Φ') ^ 2 * ((outerWeights θ₀).ofLp v) ^ 2 := by ring
    calc ∑ u : Fin n₀, ∑ v : Fin n₁, (innerWeights (shallowNetGrad Φ Φ' x θ₀) u v) ^ 2
        ≤ ∑ u : Fin n₀, ∑ v : Fin n₁,
            ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (x.ofLp u) ^ 2 *
              (funcSupNorm Φ') ^ 2 * ((outerWeights θ₀).ofLp v) ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hle u v
      _ = ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * (∑ u : Fin n₀, (x.ofLp u) ^ 2) *
            (funcSupNorm Φ') ^ 2 * (∑ v : Fin n₁, ((outerWeights θ₀).ofLp v) ^ 2) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ = A ^ 2 := by
          simp only [A, ← EuclideanSpace.real_norm_sq_eq, div_eq_mul_inv]
          ring
  have douter : ‖outerWeights (shallowNetGrad Φ Φ' x θ₀)‖ ^ 2 ≤ B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle : ∀ v : Fin n₁,
        ((outerWeights (shallowNetGrad Φ Φ' x θ₀)).ofLp v) ^ 2 ≤
          ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 * B ^ 2 := fun v ↦ by
      rw [outerWeights_shallowNetGrad_apply, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΦ.abs_le_funcSupNorm _) 2
    calc ∑ v : Fin n₁, ((outerWeights (shallowNetGrad Φ Φ' x θ₀)).ofLp v) ^ 2
        ≤ ∑ _v : Fin n₁, ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 * B ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ hle v
      _ = ((n₁ : ℝ) * ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
          rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
          · simp
          · have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
            rw [inv_pow, Real.sq_sqrt hn₁_pos.le, mul_inv_cancel₀ hn₁_pos.ne']
      _ = B ^ 2 := one_mul _
  have htot : ‖shallowNetGrad Φ Φ' x θ₀‖ ^ 2 ≤ (A + B) ^ 2 := by
    rw [norm_paramSpace_sq]
    nlinarith
  nlinarith [norm_nonneg (shallowNetGrad Φ Φ' x θ₀)]

private lemma abs_preactivation_sub_le (x : EuclideanSpace ℝ (Fin n₀)) (θ θ₀ : ParamSpace n₀ n₁)
    (v : Fin n₁) :
    |preactivation x θ v - preactivation x θ₀ v| ≤
      (Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖ *
        Real.sqrt (∑ u : Fin n₀, (innerWeights (θ - θ₀) u v) ^ 2) := by
  rw [preactivation_def, preactivation_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hrew : (∑ u : Fin n₀, (x.ofLp u * innerWeights θ u v - x.ofLp u * innerWeights θ₀ u v)) =
      ∑ u : Fin n₀, x.ofLp u * innerWeights (θ - θ₀) u v :=
    Finset.sum_congr rfl fun u _ ↦ by simp [mul_sub]
  rw [hrew]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun u : Fin n₀ ↦ |x.ofLp u|)
    (fun u : Fin n₀ ↦ |innerWeights (θ - θ₀) u v|)
  have habs : |∑ u : Fin n₀, x.ofLp u * innerWeights (θ - θ₀) u v| ≤
      ∑ u : Fin n₀, |x.ofLp u| * |innerWeights (θ - θ₀) u v| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ abs_mul _ _)
  refine habs.trans (hcs.trans_eq ?_)
  simp_rw [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x)]

private lemma norm_shallowNetGrad_sub_sq_le_sample {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (θ θ₀ : ParamSpace n₀ n₁) :
    ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖ ^ 2 ≤
      ((‖x‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) ^ 2 +
        (‖x‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
          (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) ^ 2 +
        (‖x‖ * funcLipConst Φ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) ^ 2) *
        ‖θ - θ₀‖ ^ 2 := by
  let δ₁ : Fin n₁ → ℝ := fun v ↦ |(outerWeights (θ - θ₀)).ofLp v|
  let δ₀ : Fin n₁ → ℝ := fun v ↦ Real.sqrt (∑ u : Fin n₀, (innerWeights (θ - θ₀) u v) ^ 2)
  have hδ_sum : ∑ v : Fin n₁, ((δ₁ v) ^ 2 + (δ₀ v) ^ 2) = ‖θ - θ₀‖ ^ 2 := by
    rw [Finset.sum_add_distrib, norm_paramSpace_sq, add_comm]
    congr 1
    · rw [frobenius_sq, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦ sq_nonneg _)
    · simp_rw [δ₁, sq_abs, ← EuclideanSpace.real_norm_sq_eq]
  have hsqrt₁₀ : (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * (Real.sqrt (n₀ : ℝ))⁻¹ =
      (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))⁻¹ := by
    rw [← mul_inv, Real.sqrt_mul (Nat.cast_nonneg n₁), mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg n₀)]
  have hsqrt_prod : (Real.sqrt (n₁ : ℝ))⁻¹ * (Real.sqrt (n₀ : ℝ))⁻¹ =
      (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (Nat.cast_nonneg n₁)]
  set α : ℝ := ‖x‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  set β : ℝ := ‖x‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
    (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))
  set γ' : ℝ := ‖x‖ * funcLipConst Φ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  have hv_bound : ∀ v : Fin n₁,
      (∑ u : Fin n₀, (innerWeights
          (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀) u v) ^ 2) +
        ((outerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀)).ofLp v) ^ 2 ≤
        (α ^ 2 + β ^ 2 + γ' ^ 2) * ((δ₁ v) ^ 2 + (δ₀ v) ^ 2) := fun v ↦ by
    have hin_entry : ∀ u : Fin n₀,
        |innerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀) u v| ≤
          |x.ofLp u| * ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * funcSupNorm Φ' * δ₁ v +
            (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))⁻¹ * ‖x‖ * funcLipConst Φ' *
              outerInfNorm (outerWeights θ₀) * δ₀ v) := fun u ↦ by
      rw [innerWeights_sub, Matrix.sub_apply, innerWeights_shallowNetGrad_apply,
        innerWeights_shallowNetGrad_apply]
      have hsplit : (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
            Φ' (preactivation x θ v) * (outerWeights θ).ofLp v -
          (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
            Φ' (preactivation x θ₀ v) * (outerWeights θ₀).ofLp v =
          x.ofLp u * ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ *
            (Φ' (preactivation x θ v) * (outerWeights (θ - θ₀)).ofLp v +
              (outerWeights θ₀).ofLp v *
                (Φ' (preactivation x θ v) - Φ' (preactivation x θ₀ v)))) := by
        simp only [outerWeights_sub, PiLp.sub_apply]; ring
      rw [hsplit, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hp1 : |Φ' (preactivation x θ v) * (outerWeights (θ - θ₀)).ofLp v| ≤
          funcSupNorm Φ' * δ₁ v := by
        rw [abs_mul]
        exact mul_le_mul (hΦ.abs_deriv_le_funcSupNorm _) le_rfl (abs_nonneg _)
          hΦ.funcSupNorm_deriv_nonneg
      have hp2 : |(outerWeights θ₀).ofLp v *
            (Φ' (preactivation x θ v) - Φ' (preactivation x θ₀ v))| ≤
          outerInfNorm (outerWeights θ₀) *
            (funcLipConst Φ' * ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖ * δ₀ v)) := by
        rw [abs_mul]
        exact mul_le_mul (abs_ofLp_le_outerInfNorm _ v)
          ((hΦ.abs_deriv_sub_le_funcLipConst _ _).trans
            (mul_le_mul_of_nonneg_left (abs_preactivation_sub_le x θ θ₀ v)
              hΦ.funcLipConst_deriv_nonneg))
          (abs_nonneg _) (outerInfNorm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hp1 hp2))
        (inv_nonneg.mpr (Real.sqrt_nonneg ((n₁ : ℝ) * (n₀ : ℝ))))
      refine hmul.trans_eq ?_
      rw [mul_add, ← mul_assoc]
      congr 1
      calc (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * (outerInfNorm (outerWeights θ₀) *
              (funcLipConst Φ' * ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖ * δ₀ v)))
          = ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * (Real.sqrt (n₀ : ℝ))⁻¹) *
              (‖x‖ * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) * δ₀ v) := by ring
        _ = (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))⁻¹ * ‖x‖ * funcLipConst Φ' *
              outerInfNorm (outerWeights θ₀) * δ₀ v := by rw [hsqrt₁₀]; ring
    have hin_sum : ∑ u : Fin n₀,
          (innerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀) u v) ^ 2 ≤
        (α * δ₁ v + β * δ₀ v) ^ 2 := by
      set C_v : ℝ := (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * funcSupNorm Φ' * δ₁ v +
        (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))⁻¹ * ‖x‖ * funcLipConst Φ' *
          outerInfNorm (outerWeights θ₀) * δ₀ v
      calc ∑ u : Fin n₀, (innerWeights
              (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀) u v) ^ 2
          ≤ ∑ u : Fin n₀, (x.ofLp u) ^ 2 * C_v ^ 2 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [← sq_abs, ← sq_abs (x.ofLp u), ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hin_entry u) 2
        _ = ‖x‖ ^ 2 * C_v ^ 2 := by rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
        _ = (α * δ₁ v + β * δ₀ v) ^ 2 := by
            rw [← mul_pow]; congr 1; simp only [C_v, α, β, div_eq_mul_inv]; ring
    have hout_entry : |(outerWeights
          (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀)).ofLp v| ≤
        γ' * δ₀ v := by
      rw [outerWeights_sub, PiLp.sub_apply, outerWeights_shallowNetGrad_apply,
        outerWeights_shallowNetGrad_apply, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hlip := (hΦ.abs_sub_le_funcLipConst _ _).trans
        (mul_le_mul_of_nonneg_left (abs_preactivation_sub_le x θ θ₀ v) hΦ.funcLipConst_nonneg)
      refine (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
      calc (Real.sqrt (n₁ : ℝ))⁻¹ * (funcLipConst Φ * ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖ * δ₀ v))
          = ((Real.sqrt (n₁ : ℝ))⁻¹ * (Real.sqrt (n₀ : ℝ))⁻¹) *
              (‖x‖ * funcLipConst Φ * δ₀ v) := by ring
        _ = γ' * δ₀ v := by rw [hsqrt_prod]; simp only [γ', div_eq_mul_inv]; ring
    have hout_sq : ((outerWeights
          (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀)).ofLp v) ^ 2 ≤
        (γ' * δ₀ v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hout_entry 2
    nlinarith [sq_nonneg (α * δ₀ v - β * δ₁ v), sq_nonneg (γ' * δ₁ v)]
  rw [norm_paramSpace_sq, frobenius_sq, Finset.sum_comm, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib, ← hδ_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦ hv_bound v

private lemma norm_shallowNetGrad_sub_le_pointwise {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (θ θ₀ : ParamSpace n₀ n₁) :
    ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖ ≤
      (‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        ‖x‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
          (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) * ‖θ - θ₀‖ := by
  have hsq := norm_shallowNetGrad_sub_sq_le_sample hΦ x θ θ₀
  set α : ℝ := ‖x‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  set β : ℝ := ‖x‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
    (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))
  set γ' : ℝ := ‖x‖ * funcLipConst Φ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  have hα : 0 ≤ α := by positivity [hΦ.funcSupNorm_deriv_nonneg]
  have hβ : 0 ≤ β := by
    positivity [hΦ.funcLipConst_deriv_nonneg, outerInfNorm_nonneg (outerWeights θ₀)]
  have hγ' : 0 ≤ γ' := by positivity [hΦ.funcLipConst_nonneg]
  have hcomb : (α ^ 2 + β ^ 2 + γ' ^ 2) * ‖θ - θ₀‖ ^ 2 ≤
      (((α + γ') + β) * ‖θ - θ₀‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have htot := hsq.trans hcomb
  have hAG : α + γ' =
      ‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) := by
    simp only [α, γ']; ring
  rw [hAG] at htot
  have hrhs : 0 ≤ (‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
      β) * ‖θ - θ₀‖ := mul_nonneg (by rw [← hAG]; positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀)]

private lemma sqrt_sum_norm_shallowNetGrad_sub_sq_le_pointwise {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ θ₀ : ParamSpace n₀ n₁) :
    Real.sqrt (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) ≤
      (‖datasetMatrix 𝒳‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
          (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) * ‖θ - θ₀‖ := by
  have hsum_sq4 : ∑ i : Fin n, ‖𝒳 i‖ ^ 4 ≤ ‖datasetMatrix 𝒳‖ ^ 4 := by
    calc ∑ i : Fin n, ‖𝒳 i‖ ^ 4
        = ∑ i : Fin n, (‖𝒳 i‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (∑ i : Fin n, ‖𝒳 i‖ ^ 2) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg _
      _ = ‖datasetMatrix 𝒳‖ ^ 4 := by rw [← norm_datasetMatrix_sq 𝒳]; ring
  set A_X : ℝ := ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  set B_X : ℝ := ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
    (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))
  set G_X : ℝ := ‖datasetMatrix 𝒳‖ * funcLipConst Φ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  have hA_X : 0 ≤ A_X := by positivity [hΦ.funcSupNorm_deriv_nonneg]
  have hB_X : 0 ≤ B_X := by
    positivity [hΦ.funcLipConst_deriv_nonneg, outerInfNorm_nonneg (outerWeights θ₀)]
  have hG_X : 0 ≤ G_X := by positivity [hΦ.funcLipConst_nonneg]
  have hsum_sq : ∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2 ≤
      (((A_X + G_X) + B_X) * ‖θ - θ₀‖) ^ 2 := by
    calc ∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2
        ≤ (∑ i : Fin n,
            ((‖𝒳 i‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) ^ 2 +
              (‖𝒳 i‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
                (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) ^ 2 +
              (‖𝒳 i‖ * funcLipConst Φ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) ^ 2)) *
            ‖θ - θ₀‖ ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ norm_shallowNetGrad_sub_sq_le_sample hΦ (𝒳 i) θ θ₀
      _ ≤ (A_X ^ 2 + B_X ^ 2 + G_X ^ 2) * ‖θ - θ₀‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have h1 : (∑ i : Fin n,
                (‖𝒳 i‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) ^ 2) = A_X ^ 2 := by
            simp_rw [div_eq_mul_inv, mul_pow, ← Finset.sum_mul, ← norm_datasetMatrix_sq 𝒳]
            simp only [A_X, div_eq_mul_inv]; ring
          have h3 : (∑ i : Fin n,
                (‖𝒳 i‖ * funcLipConst Φ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) ^ 2) = G_X ^ 2 := by
            simp_rw [div_eq_mul_inv, mul_pow, ← Finset.sum_mul, ← norm_datasetMatrix_sq 𝒳]
            simp only [G_X, div_eq_mul_inv]; ring
          have h2 : (∑ i : Fin n,
                (‖𝒳 i‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
                  (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) ^ 2) ≤ B_X ^ 2 := by
            have hrew : (∑ i : Fin n,
                  (‖𝒳 i‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
                    (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) ^ 2) =
                (∑ i : Fin n, ‖𝒳 i‖ ^ 4) *
                  (funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
                    (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))) ^ 2 := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring
            rw [hrew]
            refine (mul_le_mul_of_nonneg_right hsum_sq4 (sq_nonneg _)).trans_eq ?_
            simp only [B_X, div_eq_mul_inv]; ring
          linarith
      _ ≤ (((A_X + G_X) + B_X) * ‖θ - θ₀‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hAG : A_X + G_X =
      ‖datasetMatrix 𝒳‖ * (funcSupNorm Φ' + funcLipConst Φ) /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) := by
    simp only [A_X, G_X]; ring
  have hrhs_nonneg : 0 ≤ ((A_X + G_X) + B_X) * ‖θ - θ₀‖ := by positivity
  rw [← hAG]
  exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq hrhs_nonneg)

/-- Sharp deterministic upper bound on the anchored Jacobian Lipschitz modulus
`anchoredJacLip Φ Φ' x θ₀`. -/
theorem anchoredJacLip_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (θ₀ : ParamSpace n₀ n₁) :
    anchoredJacLip Φ Φ' x θ₀ ≤
      ‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        ‖x‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
          (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ)) := by
  set M : ℝ := ‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
    ‖x‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
      (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))
  have hM : 0 ≤ M := by
    positivity [hΦ.funcSupNorm_deriv_nonneg, hΦ.funcLipConst_nonneg,
      hΦ.funcLipConst_deriv_nonneg, outerInfNorm_nonneg (outerWeights θ₀)]
  rw [anchoredJacLip_def]
  rcases Set.eq_empty_or_nonempty {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧
      K = ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖ / ‖θ - θ₀‖} with hS | hS
  · rw [hS, Real.sSup_empty]; exact hM
  · refine csSup_le hS ?_
    rintro K ⟨θ, hθ, rfl⟩
    rw [div_le_iff₀ (norm_sub_pos_iff.mpr hθ)]
    exact norm_shallowNetGrad_sub_le_pointwise hΦ x θ θ₀

/-- Sharp deterministic upper bound on the anchored dataset Jacobian Lipschitz modulus
`anchoredDatasetJacLip Φ Φ' 𝒳 θ₀`. -/
theorem anchoredDatasetJacLip_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ₀ : ParamSpace n₀ n₁) :
    anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ ≤
      ‖datasetMatrix 𝒳‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
          (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ)) := by
  have hM : 0 ≤ ‖datasetMatrix 𝒳‖ * (funcSupNorm Φ' + funcLipConst Φ) /
      Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
    ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
      (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ)) := by
    positivity [hΦ.funcSupNorm_deriv_nonneg, hΦ.funcLipConst_nonneg,
      hΦ.funcLipConst_deriv_nonneg, outerInfNorm_nonneg (outerWeights θ₀)]
  rw [anchoredDatasetJacLip_def]
  rcases Set.eq_empty_or_nonempty {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧
      K = Real.sqrt
        (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) /
        ‖θ - θ₀‖} with hS | hS
  · rw [hS, Real.sSup_empty]; exact hM
  · refine csSup_le hS ?_
    rintro K ⟨θ, hθ, rfl⟩
    rw [div_le_iff₀ (norm_sub_pos_iff.mpr hθ)]
    exact sqrt_sum_norm_shallowNetGrad_sub_sq_le_pointwise hΦ 𝒳 θ θ₀

/-- Exact pointwise Jacobian difference bound controlled by `anchoredJacLip Φ Φ' x θ₀`. -/
theorem norm_shallowNetGrad_sub_le_anchoredJacLip {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (θ θ₀ : ParamSpace n₀ n₁) :
    ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖ ≤
      anchoredJacLip Φ Φ' x θ₀ * ‖θ - θ₀‖ := by
  by_cases hθ : θ = θ₀
  · subst hθ; simp
  · rw [← div_le_iff₀ (norm_sub_pos_iff.mpr hθ), anchoredJacLip_def]
    exact le_csSup ⟨_, fun K ⟨η, hη, hK⟩ ↦ hK ▸
      (div_le_iff₀ (norm_sub_pos_iff.mpr hη)).mpr
        (norm_shallowNetGrad_sub_le_pointwise hΦ x η θ₀)⟩ ⟨θ, hθ, rfl⟩

/-- Exact dataset Jacobian Frobenius-difference bound controlled by
`anchoredDatasetJacLip Φ Φ' 𝒳 θ₀`. -/
theorem sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ θ₀ : ParamSpace n₀ n₁) :
    Real.sqrt (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) ≤
      anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ := by
  by_cases hθ : θ = θ₀
  · subst hθ; simp
  · rw [← div_le_iff₀ (norm_sub_pos_iff.mpr hθ), anchoredDatasetJacLip_def]
    exact le_csSup ⟨_, fun K ⟨η, hη, hK⟩ ↦ hK ▸
      (div_le_iff₀ (norm_sub_pos_iff.mpr hη)).mpr
        (sqrt_sum_norm_shallowNetGrad_sub_sq_le_pointwise hΦ 𝒳 η θ₀)⟩ ⟨θ, hθ, rfl⟩

private lemma measurable_sSup_div_norm_sub
    (g : ParamSpace n₀ n₁ → ParamSpace n₀ n₁ → ℝ)
    (hg_cont : Continuous fun p : ParamSpace n₀ n₁ × ParamSpace n₀ n₁ ↦ g p.1 p.2)
    (hg_nonneg : ∀ θ θ₀, 0 ≤ g θ θ₀)
    (hg_bdd : ∀ θ₀, ∃ M ≥ 0, ∀ θ, g θ θ₀ ≤ M * ‖θ - θ₀‖) :
    Measurable fun θ₀ : ParamSpace n₀ n₁ ↦
      sSup {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧ K = g θ θ₀ / ‖θ - θ₀‖} := by
  classical
  let D : ℕ → ParamSpace n₀ n₁ := TopologicalSpace.denseSeq (ParamSpace n₀ n₁)
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq (ParamSpace n₀ n₁)
  let F : ℕ → ParamSpace n₀ n₁ → ℝ := fun k θ₀ ↦
    if D k = θ₀ then 0 else g (D k) θ₀ / ‖D k - θ₀‖
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    refine Measurable.ite (measurableSet_eq_fun measurable_const measurable_id)
      measurable_const ?_
    exact (hg_cont.comp (continuous_const.prodMk continuous_id)).measurable.div
      ((continuous_const.sub continuous_id).norm.measurable)
  suffices heq : (fun θ₀ : ParamSpace n₀ n₁ ↦
      sSup {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧ K = g θ θ₀ / ‖θ - θ₀‖}) =
      fun θ₀ ↦ ⨆ k : ℕ, F k θ₀ by
    rw [heq]
    exact Measurable.iSup hF_meas
  ext θ₀
  rcases hg_bdd θ₀ with ⟨M, hM_nonneg, hM⟩
  have hF_nonneg : ∀ k : ℕ, 0 ≤ F k θ₀ := fun k ↦ by
    dsimp [F]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hg_nonneg _ _) (norm_nonneg _)
  have hbdd_F : BddAbove (Set.range fun k : ℕ ↦ F k θ₀) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [F]
    split_ifs with hk
    · exact hM_nonneg
    · rw [div_le_iff₀ (norm_sub_pos_iff.mpr hk)]
      exact hM (D k)
  set S : Set ℝ := {K : ℝ | ∃ θ : ParamSpace n₀ n₁, θ ≠ θ₀ ∧ K = g θ θ₀ / ‖θ - θ₀‖}
  have hbdd_S : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro K ⟨θ, hθ, rfl⟩
    rw [div_le_iff₀ (norm_sub_pos_iff.mpr hθ)]
    exact hM θ
  have h0_le_supF : 0 ≤ ⨆ k : ℕ, F k θ₀ := (hF_nonneg 0).trans (le_ciSup hbdd_F 0)
  apply le_antisymm
  · rcases Set.eq_empty_or_nonempty S with hS | hS
    · rw [hS, Real.sSup_empty]; exact h0_le_supF
    · refine csSup_le hS ?_
      rintro K ⟨θ, hθ, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hq_cont : ContinuousAt (fun η : ParamSpace n₀ n₁ ↦ g η θ₀ / ‖η - θ₀‖) θ := by
        refine ContinuousAt.div ?_ ?_ (norm_sub_pos_iff.mpr hθ).ne'
        · exact (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
        · exact ((continuous_id.sub continuous_const).norm).continuousAt
      have hmem_nhds : {η : ParamSpace n₀ n₁ |
          |g η θ₀ / ‖η - θ₀‖ - g θ θ₀ / ‖θ - θ₀‖| < ε ∧ η ≠ θ₀} ∈ nhds θ :=
        Filter.inter_mem (Metric.tendsto_nhds.mp hq_cont ε hε) (isOpen_ne.mem_nhds hθ)
      rcases hD.exists_mem_open (mem_nhds_iff.mp hmem_nhds).choose_spec.2.1
          ⟨θ, (mem_nhds_iff.mp hmem_nhds).choose_spec.2.2⟩ with ⟨k, hk_open⟩
      have hk := (mem_nhds_iff.mp hmem_nhds).choose_spec.1 hk_open
      have hFk : F k θ₀ = g (D k) θ₀ / ‖D k - θ₀‖ := by simp only [F, hk.2, ↓reduceIte]
      have hle_k : F k θ₀ ≤ ⨆ j : ℕ, F j θ₀ := le_ciSup hbdd_F k
      linarith [(abs_lt.mp hk.1).1, hFk, hle_k]
  · refine ciSup_le fun k ↦ ?_
    dsimp [F]
    split_ifs with hk
    · exact Real.sSup_nonneg fun K ⟨η, _, hK⟩ ↦ hK ▸ div_nonneg (hg_nonneg _ _) (norm_nonneg _)
    · exact le_csSup hbdd_S ⟨D k, hk, rfl⟩

/-- Measurability of `θ₀ ↦ anchoredJacLip Φ Φ' x θ₀` under bounded-Lipschitz activation
regularity. -/
theorem measurable_anchoredJacLip {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) :
    Measurable (anchoredJacLip Φ Φ' x : ParamSpace n₀ n₁ → ℝ) := by
  rw [funext (anchoredJacLip_def Φ Φ' x)]
  refine measurable_sSup_div_norm_sub
    (fun θ θ₀ ↦ ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x θ₀‖) ?_
    (fun _ _ ↦ norm_nonneg _) (fun θ₀ ↦ ?_)
  · exact (((continuous_shallowNetGrad hΦ.continuous hΦ.continuous_deriv x).comp
      continuous_fst).sub
      ((continuous_shallowNetGrad hΦ.continuous hΦ.continuous_deriv x).comp
      continuous_snd)).norm
  · refine ⟨_, ?_, fun θ ↦ norm_shallowNetGrad_sub_le_pointwise hΦ x θ θ₀⟩
    positivity [hΦ.funcSupNorm_deriv_nonneg, hΦ.funcLipConst_nonneg,
      hΦ.funcLipConst_deriv_nonneg, outerInfNorm_nonneg (outerWeights θ₀)]

/-- Measurability of `θ₀ ↦ anchoredDatasetJacLip Φ Φ' 𝒳 θ₀` under bounded-Lipschitz activation
regularity. -/
theorem measurable_anchoredDatasetJacLip {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Measurable (anchoredDatasetJacLip Φ Φ' 𝒳 : ParamSpace n₀ n₁ → ℝ) := by
  rw [funext (anchoredDatasetJacLip_def Φ Φ' 𝒳)]
  refine measurable_sSup_div_norm_sub
    (fun θ θ₀ ↦ Real.sqrt
      (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2)) ?_
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun θ₀ ↦ ?_)
  · have hg : ∀ i : Fin n,
        Continuous (shallowNetGrad Φ Φ' (𝒳 i) : ParamSpace n₀ n₁ → ParamSpace n₀ n₁) :=
      fun i ↦ continuous_shallowNetGrad hΦ.continuous hΦ.continuous_deriv (𝒳 i)
    fun_prop
  · refine ⟨_, ?_, fun θ ↦ sqrt_sum_norm_shallowNetGrad_sub_sq_le_pointwise hΦ 𝒳 θ θ₀⟩
    positivity [hΦ.funcSupNorm_deriv_nonneg, hΦ.funcLipConst_nonneg,
      hΦ.funcLipConst_deriv_nonneg, outerInfNorm_nonneg (outerWeights θ₀)]

/-- High-probability simultaneous bound on `‖shallowNetGrad Φ Φ' x θ₀‖` and
`anchoredJacLip Φ Φ' x θ₀` under `gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_jacobian_bounds_ge {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {r : ℝ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    1 - 1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) - Real.exp (-γ * (n₁ : ℝ)) ≤
      (gaussianInitMeasure n₀ n₁).real {θ₀ |
        ‖shallowNetGrad Φ Φ' x θ₀‖ ≤
          ‖x‖ * funcSupNorm Φ' * Real.sqrt (2 * γ + 2 * Real.sqrt γ + 1) / Real.sqrt (n₀ : ℝ) +
            funcSupNorm Φ ∧
        anchoredJacLip Φ Φ' x θ₀ ≤
          ‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
            ‖x‖ ^ 2 * funcLipConst Φ' * Real.sqrt (r * γ * Real.log (n₁ : ℝ)) /
              (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))} := by
  let E₁ : Set (ParamSpace n₀ n₁) :=
    {θ₀ | ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 2 * γ + 2 * Real.sqrt γ + 1}
  let E₂ : Set (ParamSpace n₀ n₁) :=
    {θ₀ | outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * γ * Real.log (n₁ : ℝ))}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_Iic.preimage (((measurable_outerWeights.norm.pow_const 2).div_const _))
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_Iic.preimage (measurable_outerInfNorm.comp measurable_outerWeights)
  have hsub : E₁ ∩ E₂ ⊆ {θ₀ |
      ‖shallowNetGrad Φ Φ' x θ₀‖ ≤
        ‖x‖ * funcSupNorm Φ' * Real.sqrt (2 * γ + 2 * Real.sqrt γ + 1) / Real.sqrt (n₀ : ℝ) +
          funcSupNorm Φ ∧
      anchoredJacLip Φ Φ' x θ₀ ≤
        ‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
          ‖x‖ ^ 2 * funcLipConst Φ' * Real.sqrt (r * γ * Real.log (n₁ : ℝ)) /
            (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))} := by
    rintro θ₀ ⟨h₁ : _ ≤ _, h₂ : _ ≤ _⟩
    refine ⟨?_, ?_⟩
    · refine (norm_shallowNetGrad_le hΦ x θ₀).trans ?_
      have hratio : ‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ) ≤
          Real.sqrt (2 * γ + 2 * Real.sqrt γ + 1) := by
        have hrew : ‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ) =
            Real.sqrt (‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ)) := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        rw [hrew]
        exact Real.sqrt_le_sqrt h₁
      have hsplit : ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) =
          ‖x‖ * funcSupNorm Φ' * (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) /
            Real.sqrt (n₀ : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n₁), ← div_div, mul_div_assoc]
      rw [hsplit]
      gcongr
      exact mul_nonneg (norm_nonneg x) hΦ.funcSupNorm_deriv_nonneg
    · refine (anchoredJacLip_le hΦ x θ₀).trans ?_
      gcongr
      exact mul_nonneg (sq_nonneg ‖x‖) hΦ.funcLipConst_deriv_nonneg
  have hprob_inter : 1 - 1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) - Real.exp (-γ * (n₁ : ℝ)) ≤
      (gaussianInitMeasure n₀ n₁).real (E₁ ∩ E₂) := by
    rw [← compl_compl (E₁ ∩ E₂), probReal_compl_eq_one_sub (hE₁_meas.inter hE₂_meas).compl,
      Set.compl_inter]
    have hunion := measureReal_union_le (μ := gaussianInitMeasure n₀ n₁) E₁ᶜ E₂ᶜ
    have hE₁c : (gaussianInitMeasure n₀ n₁).real E₁ᶜ ≤ Real.exp (-γ * (n₁ : ℝ)) := by
      have hset : E₁ᶜ =
          {θ₀ | 2 * γ + 2 * Real.sqrt γ + 1 < ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ)} := by
        ext θ₀; simp [E₁]
      rw [hset]
      exact measureReal_norm_outerWeights_sq_div_gt_le hn₁ hγ
    have hE₂c : (gaussianInitMeasure n₀ n₁).real E₂ᶜ ≤ 1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) := by
      have hset : E₂ᶜ =
          {θ₀ | Real.sqrt (r * γ * Real.log (n₁ : ℝ)) < outerInfNorm (outerWeights θ₀)} := by
        ext θ₀; simp [E₂]
      rw [hset]
      exact measureReal_outerInfNorm_gt_le hn₁ (by linarith) hγ
    linarith
  exact hprob_inter.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))

/-- High-probability bound on `anchoredDatasetJacLip Φ Φ' 𝒳 θ₀` under
`gaussianInitMeasure n₀ n₁`. -/
theorem measureReal_anchoredDatasetJacLip_le_ge {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {r : ℝ} (hr : 0 ≤ r) {γ : ℝ} (hγ : 0 < γ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    1 - 1 / (n₁ : ℝ) ^ (r * γ / 2 - 1) ≤
      (gaussianInitMeasure n₀ n₁).real {θ₀ |
        anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ ≤
          ‖datasetMatrix 𝒳‖ * (funcSupNorm Φ' + funcLipConst Φ) /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
            ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * Real.sqrt (r * γ * Real.log (n₁ : ℝ)) /
              (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ))} := by
  refine (measureReal_outerInfNorm_le_ge (n₀ := n₀) hn₁ hr hγ).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ⦃θ₀⦄ hθ₀ ↦ ?_))
  have hθ₀' : outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * γ * Real.log (n₁ : ℝ)) :=
    Set.mem_ofPred_eq.mp hθ₀
  refine Set.mem_ofPred_eq.mpr ((anchoredDatasetJacLip_le hΦ 𝒳 θ₀).trans ?_)
  gcongr
  exact mul_nonneg (sq_nonneg _) hΦ.funcLipConst_deriv_nonneg

end AnchoredJacobian

end Papers.arxiv_2509_24544
