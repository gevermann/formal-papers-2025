module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_11976.DeepRitz
public import Papers.arxiv_2504_11976.TriangleRules

import Papers.arxiv_2504_11976.LiteratureRules
import Papers.arxiv_2504_11976.TaylorZero
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Triangular Order-2 Rule $P_2^{\mathrm{tri}}$, Polar Rejection Sampler, and 2D Mesh Convergence

Formalizes Parts 3–4 of the two-dimensional triangular stochastic quadrature construction from
Sections 6.2.2, 6.3 (2D), and Appendix A.1 (Proposition A.1 in 2D) of Jamie M. Taylor and David
Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural Networks* (`arXiv:2504.11976`),
proved under standard Lean axioms:

1. **Four-point order-2 quadrature rule $P_2^{\mathrm{tri}}$**: `p2TriWeight`, `p2TriRule`,
`p2TriDensity`, `p2TriSampleMeasure`,
   `p2TriMeasure`, quadratic orbit identities for `triRot`, deterministic order-2 exactness for
   $x \ne 0$, stochastic order 2, unbiasedness on `refTriangle`, and negative / unbounded weight
   witnesses.
2. **Polar rejection sampler and acceptance-rate discrepancy (`UnbiasedLossV9.tex:628-631`)**:
   `triDiskSample`, `setIntegral_norm_sq_unitDisk`, exact acceptance probability
   $3\sqrt{3} / (8\pi)$ (`triRejectionAcceptanceProb_eq`), discrepancy witness
   `triRejectionAcceptanceProb_ne_printed` against the printed $3\sqrt{3} / (4\pi)$, pushforward
   `map_triDiskSample_prod`, and conditioning equivalence `cond_map_triDiskSample_refTriangle`.
3. **Uniform $C^3$ master-element error bound**:
   `p2Tri_master_error_bound` on `refTriangle` via `taylorMvPolyZero`.
4. **Uniform $2 m^2$ triangular partition of $(0, 1)^2$**:
   `triMeshElem`, `p1Tri_mesh_error_and_variance` ($O(N^{-1})$ uniform error and $O(N^{-3})$
   variance for $N = 6 m^2$), and `p2Tri_mesh_error_and_variance` ($O(N^{-3/2})$ uniform error and
   $O(N^{-4})$ variance for $N = 8 m^2$).

## Source correspondence

`UnbiasedLossV9.tex`:
* `P_2^{\mathrm{tri}}`: `p2TriWeight`, `p2TriRule`,
  `p2TriDensity`, `p2TriSampleMeasure`, `p2TriMeasure`, `isExactOrder_p2TriRule_two`,
  `isStochasticOrder_p2TriMeasure`, `isUnbiasedRule_p2TriMeasure`.
* Polar rejection sampler (`UnbiasedLossV9.tex:628-631`): `triDiskSample`,
  `setIntegral_norm_sq_unitDisk`, `triRejectionAcceptanceProb_eq`, `triDiskProposalMeasure`,
  `map_triDiskSample_prod`, `cond_map_triDiskSample_refTriangle`.
* Proposition A.1 in 2D: `p2Tri_master_error_bound`.
* 2D triangular mesh convergence: `triMeshElem`,
  `p1Tri_mesh_error_and_variance`, `p2Tri_mesh_error_and_variance`.

## Formalization Notes

* Line 631 (`UnbiasedLossV9.tex:631`) prints the polar rejection acceptance rate as
  $3\sqrt{3} / (4\pi) \approx 41\%$; the true weighted ratio
  $\int_T \|x\|^2 / \int_{B_1(0)} \|x\|^2$ equals $3\sqrt{3} / (8\pi)$
  (`triRejectionAcceptanceProb_eq`, `triRejectionAcceptanceProb_ne_printed`).
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff ENNReal

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Four-Point Order-2 Rule $P_2^{\mathrm{tri}}$ on `refTriangle` -/

private lemma ext_e2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)

private lemma sqrt3_pow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ', sqrt3_sq]; ring

private lemma sqrt3_pow4 : Real.sqrt 3 ^ 4 = 9 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt3_sq]; norm_num

/-- Outer node weight $w_1(x) = \sqrt{3} / (16 \|x\|^2)$ for $P_2^{\mathrm{tri}}$
(`UnbiasedLossV9.tex:626`). -/
def p2TriWeight (x : E2) : ℝ := Real.sqrt 3 / (16 * ‖x‖ ^ 2)

theorem p2TriWeight_def (x : E2) : p2TriWeight x = Real.sqrt 3 / (16 * ‖x‖ ^ 2) := by rfl

theorem p2TriWeight_nonneg (x : E2) : 0 ≤ p2TriWeight x := by
  rw [p2TriWeight_def]; positivity

/-- Four-point order-2 quadrature rule $P_2^{\mathrm{tri}}$ on `refTriangle`
(`UnbiasedLossV9.tex:622`). -/
def p2TriRule (x : E2) : Quadrature.QuadratureRule 2 4 :=
  ⟨![x, triRot x, triRot (triRot x), 0],
    ![p2TriWeight x, p2TriWeight x, p2TriWeight x, 3 * Real.sqrt 3 / 4 - 3 * p2TriWeight x]⟩

theorem p2TriRule_def (x : E2) :
    p2TriRule x =
      ⟨![x, triRot x, triRot (triRot x), 0],
        ![p2TriWeight x, p2TriWeight x, p2TriWeight x, 3 * Real.sqrt 3 / 4 - 3 * p2TriWeight x]⟩ :=
  by rfl

@[simp, grind =] theorem p2TriRule_nodes (x : E2) :
    (p2TriRule x).nodes = ![x, triRot x, triRot (triRot x), 0] := by rfl

@[simp, grind =] theorem p2TriRule_weights (x : E2) :
    (p2TriRule x).weights =
      ![p2TriWeight x, p2TriWeight x, p2TriWeight x, 3 * Real.sqrt 3 / 4 - 3 * p2TriWeight x] :=
  by rfl

@[simp] theorem p2TriRule_nodes_zero (x : E2) : (p2TriRule x).nodes 0 = x := by rfl

/-- Evaluation formula for `p2TriRule` matching Equation (22) (`UnbiasedLossV9.tex:622`). -/
@[simp, grind =] theorem p2TriRule_eval (x : E2) (f : E2 → ℝ) :
    (p2TriRule x).eval f =
      p2TriWeight x * (f x + f (triRot x) + f (triRot (triRot x)) - 3 * f 0) +
        (3 * Real.sqrt 3 / 4) * f 0 := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_four]
  simp only [p2TriRule_nodes, p2TriRule_weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

@[fun_prop] theorem measurable_p2TriRule : Measurable p2TriRule := by
  refine Quadrature.QuadratureRule.measurable_mk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · fin_cases j
    · exact measurable_id
    · exact triRot.continuous.measurable
    · exact (triRot.continuous.comp triRot.continuous).measurable
    · exact measurable_const
  · have hw : Measurable p2TriWeight := by
      rw [show p2TriWeight = fun x : E2 ↦ Real.sqrt 3 / (16 * ‖x‖ ^ 2) from funext p2TriWeight_def]
      exact measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 2))
    fin_cases j
    · exact hw
    · exact hw
    · exact hw
    · exact measurable_const.sub (measurable_const.mul hw)

private lemma measurableEmbedding_p2TriRule : MeasurableEmbedding p2TriRule := by
  let pr0 : Quadrature.QuadratureRule 2 4 → E2 := fun ξ ↦ ξ.nodes 0
  have hpr0 : Measurable pr0 :=
    (measurable_pi_apply 0).comp Quadrature.QuadratureRule.measurable_nodes
  have hleft : Function.LeftInverse pr0 p2TriRule := p2TriRule_nodes_zero
  have hrange : MeasurableSet (Set.range p2TriRule) := by
    have heq : Set.range p2TriRule =
        (fun ξ ↦ (p2TriRule (pr0 ξ), ξ)) ⁻¹' Set.diagonal (Quadrature.QuadratureRule 2 4) := by
      ext ξ; simp only [Set.mem_range, Set.mem_preimage, Set.mem_diagonal_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, hleft x], fun h ↦ ⟨pr0 ξ, h⟩⟩
    exact heq ▸ ((measurable_p2TriRule.comp hpr0).prodMk measurable_id)
      isClosed_diagonal.measurableSet
  refine ⟨hleft.injective, measurable_p2TriRule, fun s hs ↦ ?_⟩
  have himg : p2TriRule '' s = Set.range p2TriRule ∩ pr0 ⁻¹' s := by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨⟨x, hgx⟩, by simpa [← hgx, hleft x] using hx⟩,
      fun ⟨⟨x, hgx⟩, hrx⟩ ↦ ⟨x, by simpa [← hgx, hleft x] using hrx, hgx⟩⟩
  exact himg ▸ hrange.inter (hpr0 hs)

/-- For $x \in T$, every node of `p2TriRule x` belongs to `refTriangle`. -/
theorem supportedIn_p2TriRule {x : E2} (hx : x ∈ refTriangle) :
    (p2TriRule x).SupportedIn refTriangle := by
  have h1 : triRot x ∈ refTriangle := triRot_mem_refTriangle_iff.mpr hx
  have h2 : triRot (triRot x) ∈ refTriangle := triRot_mem_refTriangle_iff.mpr h1
  have h0 : (0 : E2) ∈ refTriangle := interior_subset zero_mem_interior_refTriangle
  intro j; fin_cases j <;> simpa [p2TriRule_nodes]

/-- Probability density $\mathcal{P}(x) = 16 \|x\|^2 / (3\sqrt{3})$ on `refTriangle`
(`UnbiasedLossV9.tex:629`). -/
def p2TriDensity (x : E2) : ℝ := 16 * ‖x‖ ^ 2 / (3 * Real.sqrt 3)

theorem p2TriDensity_def (x : E2) : p2TriDensity x = 16 * ‖x‖ ^ 2 / (3 * Real.sqrt 3) := by rfl

theorem p2TriDensity_nonneg (x : E2) : 0 ≤ p2TriDensity x := by
  rw [p2TriDensity_def]; positivity

/-- Exact normalization $\int_T \mathcal{P}(x)\,\mathrm{d}x = 1$. -/
@[simp] theorem setIntegral_p2TriDensity_refTriangle :
    ∫ x in refTriangle, p2TriDensity x = 1 := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hfun : p2TriDensity = fun x : E2 ↦ (16 / (3 * Real.sqrt 3)) * ‖x‖ ^ 2 := by
    ext x; rw [p2TriDensity_def]; ring
  rw [hfun, integral_const_mul, setIntegral_norm_sq_refTriangle]
  field_simp [hs3]

/-- Importance-sampling probability measure `p2TriSampleMeasure` on `refTriangle` with density
$16 \|x\|^2 / (3\sqrt{3})$. -/
def p2TriSampleMeasure : Measure E2 :=
  (volume.restrict refTriangle).withDensity (fun x ↦ ENNReal.ofReal (p2TriDensity x))

theorem p2TriSampleMeasure_def :
    p2TriSampleMeasure =
      (volume.restrict refTriangle).withDensity (fun x ↦ ENNReal.ofReal (p2TriDensity x)) :=
  by rfl

theorem p2TriSampleMeasure_eq_importanceSamplingMeasure :
    p2TriSampleMeasure = Quadrature.importanceSamplingMeasure refTriangle p2TriDensity := by
  rw [p2TriSampleMeasure_def, Quadrature.importanceSamplingMeasure_def]

private lemma integrableOn_p2TriDensity : IntegrableOn p2TriDensity refTriangle volume := by
  rw [show p2TriDensity = fun x : E2 ↦ 16 * ‖x‖ ^ 2 / (3 * Real.sqrt 3) from
    funext p2TriDensity_def]
  exact (((continuous_norm.pow 2).const_mul 16).div_const _).continuousOn.integrableOn_compact
    isCompact_refTriangle

instance instIsProbabilityMeasureP2TriSampleMeasure :
    IsProbabilityMeasure p2TriSampleMeasure := by
  rw [p2TriSampleMeasure_eq_importanceSamplingMeasure]
  exact Quadrature.isProbabilityMeasure_importanceSamplingMeasure measurableSet_refTriangle
    (fun x _ ↦ p2TriDensity_nonneg x) integrableOn_p2TriDensity
    setIntegral_p2TriDensity_refTriangle

/-- Probability distribution `p2TriMeasure` on 4-point 2D quadrature rules induced by pushing
forward `p2TriSampleMeasure` along `p2TriRule`. -/
def p2TriMeasure : Measure (Quadrature.QuadratureRule 2 4) :=
  p2TriSampleMeasure.map p2TriRule

theorem p2TriMeasure_def : p2TriMeasure = p2TriSampleMeasure.map p2TriRule := by rfl

instance instIsProbabilityMeasureP2TriMeasure : IsProbabilityMeasure p2TriMeasure :=
  ⟨by rw [p2TriMeasure_def, Measure.map_apply measurable_p2TriRule MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Quadratic coordinate orbit identity $x_i^2 + (Rx)_i^2 + (R^2 x)_i^2 = \frac{3}{2}\|x\|^2$
(Appendix A.1, `UnbiasedLossV9.tex:1177`). -/
theorem triRot_sum_sq_coord (x : E2) (i : Fin 2) :
    x i ^ 2 + triRot x i ^ 2 + triRot (triRot x) i ^ 2 = (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [norm_sq_e2]
  fin_cases i
  · change x 0 ^ 2 + triRot x 0 ^ 2 + triRot (triRot x) 0 ^ 2 = _
    simp only [triRot_zero, triRot_one]; ring_nf; simp only [sqrt3_pow4, sqrt3_pow3, sqrt3_sq]; ring
  · change x 1 ^ 2 + triRot x 1 ^ 2 + triRot (triRot x) 1 ^ 2 = _
    simp only [triRot_zero, triRot_one]; ring_nf; simp only [sqrt3_pow4, sqrt3_pow3, sqrt3_sq]; ring

/-- Mixed quadratic orbit identity $x_0 x_1 + (Rx)_0 (Rx)_1 + (R^2 x)_0 (R^2 x)_1 = 0$
(Appendix A.1). -/
theorem triRot_sum_mul_coords (x : E2) :
    x 0 * x 1 + triRot x 0 * triRot x 1 + triRot (triRot x) 0 * triRot (triRot x) 1 = 0 := by
  simp only [triRot_zero, triRot_one]; ring_nf; simp only [sqrt3_pow4, sqrt3_pow3, sqrt3_sq]; ring

private lemma isExactOrder_of_monomials_tri {p J : ℕ} {ξ : Quadrature.QuadratureRule 2 J}
    (hm : ∀ e₀ e₁ : ℕ, e₀ + e₁ ≤ p →
      ξ.eval (fun y ↦ y 0 ^ e₀ * y 1 ^ e₁) = ∫ y in refTriangle, y 0 ^ e₀ * y 1 ^ e₁) :
    ξ.IsExactOrder refTriangle p := by
  intro P hP
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]
    exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ P.support
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)))
        refTriangle volume :=
    fun _ _ ↦ (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
      isCompact_refTriangle
  have heval_sum : ξ.eval (Quadrature.evalMvPoly P) =
      ∑ s ∈ P.support, ξ.eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) := by
    rw [hfun, Quadrature.QuadratureRule.eval_def]
    simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm
  rw [heval_sum, hfun, integral_finsetSum P.support hmono_int]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s 0 + s 1 ≤ p := by
    have h1 : (s.sum fun _ e ↦ e) ≤ p := (Finset.le_sup hs).trans hP
    have h2 : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  have hmono_fn : Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) =
      fun y ↦ P.coeff s * (y 0 ^ s 0 * y 1 ^ s 1) := by
    ext y
    rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [hmono_fn, ξ.eval_const_mul, integral_const_mul, hm (s 0) (s 1) hs_le]

/-- **Deterministic order-2 exactness of $P_2^{\mathrm{tri}}$** (Appendix A.1): for every
$x \ne 0$, `p2TriRule x` integrates all polynomials of total degree $\le 2$ exactly on
`refTriangle`. -/
theorem isExactOrder_p2TriRule_two {x : E2} (hx : x ≠ 0) :
    (p2TriRule x).IsExactOrder refTriangle 2 := by
  refine isExactOrder_of_monomials_tri fun e₀ e₁ hdeg ↦ ?_
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hcases : (e₀ = 0 ∧ e₁ = 0) ∨ (e₀ = 1 ∧ e₁ = 0) ∨ (e₀ = 0 ∧ e₁ = 1) ∨
      (e₀ = 2 ∧ e₁ = 0) ∨ (e₀ = 0 ∧ e₁ = 2) ∨ (e₀ = 1 ∧ e₁ = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  · simp only [pow_zero, mul_one, p2TriRule_eval, setIntegral_const, Measure.real,
      volume_refTriangle_toReal, smul_eq_mul]; ring
  · have horb := congrArg (fun z : E2 ↦ z 0) (sum_triRot_orbit x)
    simp only [PiLp.add_apply, PiLp.zero_apply] at horb
    simp only [pow_one, pow_zero, mul_one, p2TriRule_eval, PiLp.zero_apply, horb,
      setIntegral_coord_refTriangle 0]; ring
  · have horb := congrArg (fun z : E2 ↦ z 1) (sum_triRot_orbit x)
    simp only [PiLp.add_apply, PiLp.zero_apply] at horb
    simp only [pow_zero, one_mul, pow_one, p2TriRule_eval, PiLp.zero_apply, horb,
      setIntegral_coord_refTriangle 1]; ring
  · simp only [pow_zero, mul_one, p2TriRule_eval, PiLp.zero_apply, zero_pow two_ne_zero,
      setIntegral_sq_coord_refTriangle 0, triRot_sum_sq_coord x 0, p2TriWeight_def]
    field_simp [hn2]; ring
  · simp only [pow_zero, one_mul, p2TriRule_eval, PiLp.zero_apply, zero_pow two_ne_zero,
      setIntegral_sq_coord_refTriangle 1, triRot_sum_sq_coord x 1, p2TriWeight_def]
    field_simp [hn2]; ring
  · simp only [pow_one, p2TriRule_eval, PiLp.zero_apply, mul_zero,
      setIntegral_mul_coord_refTriangle, triRot_sum_mul_coords x]; ring

private lemma ae_mem_image_of_emb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {g : α → β} (hg : MeasurableEmbedding g) {S : Set α}
    (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) : ∀ᵐ ξ ∂(μ.map g), ξ ∈ g '' S := by
  rw [ae_iff]
  change (μ.map g) (g '' S)ᶜ = 0
  rw [Measure.map_apply hg.measurable (hg.measurableSet_image.mpr hS).compl,
    Set.preimage_compl, Set.preimage_image_eq S hg.injective, hSc]

/-- **Stochastic order-2 exactness of `p2TriMeasure`** on `refTriangle`. -/
theorem isStochasticOrder_p2TriMeasure :
    Quadrature.IsStochasticOrder p2TriMeasure refTriangle 2 := by
  rw [Quadrature.isStochasticOrder_iff]
  have hae_x : p2TriSampleMeasure ({0} : Set E2) = 0 :=
    withDensity_absolutelyContinuous _ _
      (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le)
  have hae_img : ∀ᵐ ξ ∂p2TriMeasure, ξ ∈ p2TriRule '' ({0}ᶜ : Set E2) := by
    rw [p2TriMeasure_def]
    exact ae_mem_image_of_emb measurableEmbedding_p2TriRule (measurableSet_singleton 0).compl
      (by simpa only [compl_compl] using hae_x)
  filter_upwards [hae_img] with ξ ⟨x, hx, hξ⟩
  exact hξ ▸ isExactOrder_p2TriRule_two hx

/-- **Unbiasedness of $P_2^{\mathrm{tri}}$** (Appendix A.1, `UnbiasedLossV9.tex:1188-1196`): for
every $f \in L^1(T)$, $\xi \mapsto \xi.\mathrm{eval}\,f$ is `p2TriMeasure`-integrable with
expectation $\int_T f$. -/
theorem isUnbiasedRule_p2TriMeasure :
    Quadrature.IsUnbiasedRule p2TriMeasure refTriangle := by
  intro f hf
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hemb := measurableEmbedding_p2TriRule
  have hembR := triRot.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmp1 := measurePreserving_triRot_refTriangle
  have hmp2 := hmp1.comp hmp1
  have hemb2 := hembR.comp hembR
  have hf1 : IntegrableOn (fun x ↦ f (triRot x)) refTriangle volume :=
    (hmp1.integrable_comp_emb hembR).mpr hf
  have hf01 : IntegrableOn (fun x ↦ f x + f (triRot x)) refTriangle volume := hf.add hf1
  have hf2 : IntegrableOn (fun x ↦ f (triRot (triRot x))) refTriangle volume :=
    (hmp2.integrable_comp_emb hemb2).mpr hf
  have hsum_int : IntegrableOn
      (fun x ↦ (1 / 3 : ℝ) * (f x + f (triRot x) + f (triRot (triRot x)))) refTriangle volume :=
    (hf01.add hf2).const_mul _
  have hc_int : IntegrableOn
      (fun x ↦ (-1 + (3 * Real.sqrt 3 / 4 : ℝ) * p2TriDensity x) * f 0) refTriangle volume :=
    ((integrableOn_const isBounded_refTriangle.measure_lt_top.ne).add
      (integrableOn_p2TriDensity.const_mul _)).mul_const _
  have hae_ne : ∀ᵐ x ∂(volume.restrict refTriangle), x ≠ 0 := by
    rw [ae_iff, show {a : E2 | ¬a ≠ 0} = {0} from by ext; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  have hae_eq : (fun x : E2 ↦ (ENNReal.ofReal (p2TriDensity x)).toReal • (p2TriRule x).eval f)
      =ᵐ[volume.restrict refTriangle]
      fun x ↦ (1 / 3 : ℝ) * (f x + f (triRot x) + f (triRot (triRot x))) +
        (-1 + (3 * Real.sqrt 3 / 4 : ℝ) * p2TriDensity x) * f 0 := by
    filter_upwards [hae_ne] with x hx
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [ENNReal.toReal_ofReal (p2TriDensity_nonneg x), smul_eq_mul, p2TriRule_eval,
      p2TriWeight_def, p2TriDensity_def]
    field_simp [hn2, hs3]; ring
  have hdens_meas : AEMeasurable (fun x : E2 ↦ ENNReal.ofReal (p2TriDensity x))
      (volume.restrict refTriangle) :=
    integrableOn_p2TriDensity.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine ⟨?_, ?_⟩
  · rw [p2TriMeasure_def, hemb.integrable_map_iff, p2TriSampleMeasure_def,
      integrable_withDensity_iff_integrable_smul₀' hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (hsum_int.add hc_int).congr hae_eq.symm
  · rw [p2TriMeasure_def, hemb.integral_map, p2TriSampleMeasure_def,
      integral_withDensity_eq_integral_toReal_smul₀ hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae hae_eq, integral_add hsum_int hc_int, integral_const_mul,
      integral_add hf01 hf2, integral_add hf hf1, hmp1.integral_comp hembR f,
      show (fun x ↦ f (triRot (triRot x))) = fun x ↦ f ((triRot ∘ triRot) x) from rfl,
      hmp2.integral_comp hemb2 f]
    have hconst_term :
        (∫ x in refTriangle, (-1 + (3 * Real.sqrt 3 / 4 : ℝ) * p2TriDensity x) * f 0) = 0 := by
      rw [integral_mul_const,
        integral_add (integrableOn_const isBounded_refTriangle.measure_lt_top.ne)
          (integrableOn_p2TriDensity.const_mul _),
        setIntegral_const, Measure.real, volume_refTriangle_toReal, smul_eq_mul,
        integral_const_mul, setIntegral_p2TriDensity_refTriangle]
      ring
    rw [hconst_term]; ring

/-- **Negative center-weight witness**: for $0 < \|x\|^2 < 1 / 4$, the origin weight of
`p2TriRule x` is strictly negative (`UnbiasedLossV9.tex:634`). -/
theorem p2TriRule_center_weight_neg {x : E2} (hx0 : x ≠ 0) (hx : ‖x‖ ^ 2 < 1 / 4) :
    (p2TriRule x).weights 3 < 0 := by
  rw [p2TriRule_weights]; simp only [Matrix.cons_val]; rw [p2TriWeight_def]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by positivity)
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  linarith [div_lt_div_of_pos_left hs3 (by positivity) (by linarith : 16 * ‖x‖ ^ 2 < 4)]

/-- **Unbounded weight witness**: for every $M \in \mathbb{R}$, there exists
$x \in T \setminus \{0\}$ whose outer node weight exceeds $M$ and whose center weight is below
$-M$ (`UnbiasedLossV9.tex:634`). -/
theorem p2TriRule_weights_unbounded (M : ℝ) :
    ∃ x ∈ refTriangle, x ≠ 0 ∧ M < (p2TriRule x).weights 0 ∧ (p2TriRule x).weights 3 < -M := by
  let K : ℝ := max M 1
  have hK1 : 1 ≤ K := le_max_right M 1
  let t : ℝ := 1 / (4 * K)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  let x : E2 := WithLp.toLp 2 ![0, t]
  have hx_mem : x ∈ refTriangle := by
    rw [mem_refTriangle_iff]; dsimp [x]; exact ⟨by linarith, by linarith, by linarith⟩
  have hx_ne : x ≠ 0 := fun h0 ↦
    ht_pos.ne' (by simpa [x] using congrArg (fun z : E2 ↦ z 1) h0)
  have hnorm_sq : ‖x‖ ^ 2 = t ^ 2 := by rw [norm_sq_e2]; dsimp [x]; ring
  have hs3_gt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK1 (by decide)
  have hw0 : M < (p2TriRule x).weights 0 := by
    rw [p2TriRule_weights, Matrix.cons_val_zero, p2TriWeight_def, hnorm_sq,
      show Real.sqrt 3 / (16 * t ^ 2) = Real.sqrt 3 * K ^ 2 from by dsimp [t]; field_simp; ring]
    have : K ^ 2 < Real.sqrt 3 * K ^ 2 := lt_mul_of_one_lt_left (pow_pos (by linarith) 2) hs3_gt
    linarith [le_max_left M 1]
  have hw3 : (p2TriRule x).weights 3 < -M := by
    rw [p2TriRule_weights]; simp only [Matrix.cons_val]; rw [p2TriWeight_def, hnorm_sq,
      show 3 * (Real.sqrt 3 / (16 * t ^ 2)) = 3 * Real.sqrt 3 * K ^ 2 from by
        dsimp [t]; field_simp; ring]
    have hK2_lt : 2 * K ^ 2 < 2 * Real.sqrt 3 * K ^ 2 := by nlinarith [show 0 < K ^ 2 by positivity]
    have h1 : 3 * Real.sqrt 3 / 4 < Real.sqrt 3 * K ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ K ^ 2 by nlinarith]
    linarith [le_max_left M 1]
  exact ⟨x, hx_mem, hx_ne, hw0, hw3⟩

/-! ### 2. Polar Rejection Sampler and Acceptance-Rate Discrepancy -/

/-- Polar rejection proposal map $(u, \theta) \mapsto u^{1/4} (\cos\theta, \sin\theta)$ on
$\mathbb{R} \times \mathbb{R} \to \mathbb{R}^2$ (`UnbiasedLossV9.tex:630`). -/
def triDiskSample : ℝ × ℝ → E2 :=
  fun p ↦ (p.1 ^ (1 / 4 : ℝ)) • WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2]

theorem triDiskSample_def (p : ℝ × ℝ) :
    triDiskSample p = (p.1 ^ (1 / 4 : ℝ)) • WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2] :=
  by rfl

@[fun_prop] theorem continuous_triDiskSample : Continuous triDiskSample := by
  have hc : Continuous fun p : ℝ × ℝ ↦
      (p.1 ^ (1 / 4 : ℝ)) • WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2] := by
    refine (continuous_fst.rpow_const fun _ ↦ Or.inr (by norm_num)).smul ?_
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact Real.continuous_cos.comp continuous_snd;
        exact Real.continuous_sin.comp continuous_snd])
  simpa only [show triDiskSample = _ from funext triDiskSample_def] using hc

@[fun_prop] theorem measurable_triDiskSample : Measurable triDiskSample :=
  continuous_triDiskSample.measurable

private lemma norm_cos_sin (θ : ℝ) : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
  exact Real.cos_sq_add_sin_sq θ

/-- Every sample `triDiskSample (u, θ)` with $u \in (0, 1)$ lies in the open unit disk
$B_1(0)$. -/
theorem triDiskSample_mem_unitDisk {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (θ : ℝ) :
    triDiskSample (u, θ) ∈ Metric.ball (0 : E2) 1 := by
  rw [Metric.mem_ball, dist_zero_right, triDiskSample_def, norm_smul, norm_cos_sin, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
  exact Real.rpow_lt_one hu0.le hu1 (by norm_num)

private lemma toSphere_real_univ_fin_two :
    (volume : Measure E2).toSphere.real Set.univ = 2 * Real.pi := by
  have h1 : (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ E2 - 1)) *
      (volume : Measure E2).toSphere.real Set.univ =
      (volume : Measure E2).real (Metric.ball (0 : E2) 1) :=
    TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
  have hvol : (volume : Measure E2).real (Metric.ball (0 : E2) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hint : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ E2 - 1) = 1 / 2 := by
    rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [pow_one, integral_id]; norm_num
  rw [hint, hvol] at h1; linarith

/-- Exact weighted unit-disk integral $\int_{B_1(0)} \|x\|^2\,\mathrm{d}x = \pi / 2$. -/
theorem setIntegral_norm_sq_unitDisk :
    ∫ x in Metric.ball (0 : E2) 1, ‖x‖ ^ 2 = Real.pi / 2 := by
  have hint : IntegrableOn (fun x : E2 ↦ ‖x‖ ^ 2) (Metric.ball (0 : E2) 1) volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      s ^ (2 - 1) • ∫ θ : Metric.sphere (0 : E2) 1, ‖s • (θ : E2)‖ ^ 2
        ∂(volume : Measure E2).toSphere = (2 * Real.pi) * s ^ 3 := fun s hs ↦ by
    have hnorm : ∀ θ : Metric.sphere (0 : E2) 1, ‖s • (θ : E2)‖ ^ 2 = s ^ 2 := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, toSphere_real_univ_fin_two]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num; ring

/-- **Exact polar rejection acceptance probability** (`UnbiasedLossV9.tex:631`, corrected):
$\frac{\int_T \|x\|^2\,\mathrm{d}x}{\int_{B_1(0)} \|x\|^2\,\mathrm{d}x} =
\frac{3\sqrt{3}}{8\pi}$. -/
theorem triRejectionAcceptanceProb_eq :
    (∫ x in refTriangle, ‖x‖ ^ 2) / (∫ x in Metric.ball (0 : E2) 1, ‖x‖ ^ 2) =
      3 * Real.sqrt 3 / (8 * Real.pi) := by
  rw [setIntegral_norm_sq_refTriangle, setIntegral_norm_sq_unitDisk]
  field_simp [Real.pi_ne_zero]; ring

/-- The true acceptance probability $3\sqrt{3} / (8\pi)$ lies in $(0, 1)$. -/
theorem triRejectionAcceptanceProb_mem_Ioo :
    3 * Real.sqrt 3 / (8 * Real.pi) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  nlinarith [Real.pi_gt_three]

/-- **Compiled-source discrepancy witness (`UnbiasedLossV9.tex:631`)**: the true polar
rejection acceptance probability $3\sqrt{3} / (8\pi)$ differs from the value $3\sqrt{3} / (4\pi)$
printed on line 631 (which omits a factor of $1 / 2$ from $\int_{B_1(0)} \|x\|^2 = \pi / 2$). -/
theorem triRejectionAcceptanceProb_ne_printed :
    (∫ x in refTriangle, ‖x‖ ^ 2) / (∫ x in Metric.ball (0 : E2) 1, ‖x‖ ^ 2) ≠
      3 * Real.sqrt 3 / (4 * Real.pi) := by
  rw [triRejectionAcceptanceProb_eq]
  intro h
  have h1 : 3 * Real.sqrt 3 * (4 * Real.pi) = 3 * Real.sqrt 3 * (8 * Real.pi) :=
    (div_eq_div_iff (by positivity) (by positivity)).mp h
  have hpos : 0 < Real.sqrt 3 * Real.pi := mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos
  linarith

/-- Normalized radial quadratic proposal measure on $B_1(0)$ with density
$\frac{2}{\pi} \|x\|^2$ (`UnbiasedLossV9.tex:630`). -/
def triDiskProposalMeasure : Measure E2 :=
  (volume.restrict (Metric.ball (0 : E2) 1)).withDensity
    (fun x ↦ ENNReal.ofReal ((2 / Real.pi) * ‖x‖ ^ 2))

theorem triDiskProposalMeasure_def :
    triDiskProposalMeasure =
      (volume.restrict (Metric.ball (0 : E2) 1)).withDensity
        (fun x ↦ ENNReal.ofReal ((2 / Real.pi) * ‖x‖ ^ 2)) := by rfl

instance instIsProbabilityMeasureTriDiskProposalMeasure :
    IsProbabilityMeasure triDiskProposalMeasure := by
  refine ⟨?_⟩
  have hint : IntegrableOn (fun x : E2 ↦ (2 / Real.pi) * ‖x‖ ^ 2) (Metric.ball (0 : E2) 1)
      volume :=
    ((continuous_norm.pow 2).const_mul _).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
  rw [triDiskProposalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_ball fun _ _ ↦ by positivity),
    integral_const_mul, setIntegral_norm_sq_unitDisk,
    show (2 / Real.pi) * (Real.pi / 2) = 1 from by field_simp [Real.pi_ne_zero],
    ENNReal.ofReal_one]

private def prodEquivE2 : E2 ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_prodEquivE2 : MeasurePreserving prodEquivE2 volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma prodEquivE2_symm_eq (q : ℝ × ℝ) :
    prodEquivE2.symm q = WithLp.toLp 2 ![q.1, q.2] := by
  ext i; fin_cases i <;> simp [prodEquivE2]

private lemma Ioo_split_ae {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
  refine ae_eq_set.mpr ⟨measure_mono_null (t := {b}) (fun x ⟨hx, hnot⟩ ↦ ?_) (by simp), ?_⟩
  · simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and, not_lt] at hnot
    exact Set.mem_singleton_iff.mpr (le_antisymm
      (not_lt.mp fun hlt ↦ not_le.mpr hx.2 (hnot.2 hlt)) (hnot.1 hx.1))
  · rw [Set.sdiff_eq_empty.mpr (Set.union_subset
      (Set.Ioo_subset_Ioo_right hbc) (Set.Ioo_subset_Ioo_left hab)), measure_empty]

private lemma lintegral_Ioo_two_pi_eq_Ioo_neg_pi_pi (g : ℝ → ℝ≥0∞)
    (hg_per : ∀ θ, g (θ - 2 * Real.pi) = g θ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ := by
  have h1 := Ioo_split_ae (a := 0) (b := Real.pi) (c := 2 * Real.pi)
    Real.pi_pos.le (by linarith [Real.pi_pos])
  have h2 := Ioo_split_ae (a := -Real.pi) (b := 0) (c := Real.pi)
    (by linarith [Real.pi_pos]) Real.pi_pos.le
  have hshift : ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), g θ =
      ∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ := by
    have hpre : (fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' Set.Ioo (-Real.pi) 0 =
        Set.Ioo Real.pi (2 * Real.pi) := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;>
        exact fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) (2 * Real.pi)
    calc ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), g θ
        = ∫⁻ θ in (fun θ : ℝ ↦ θ - 2 * Real.pi) ⁻¹' Set.Ioo (-Real.pi) 0,
            g (θ - 2 * Real.pi) := by
          rw [hpre]; exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ (hg_per θ).symm
      _ = ∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ :=
          hmp.setLIntegral_comp_preimage_emb
            (Homeomorph.subRight (2 * Real.pi)).toMeasurableEquiv.measurableEmbedding
            g (Set.Ioo (-Real.pi) 0)
  rw [setLIntegral_congr h1, setLIntegral_congr h2,
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ hA hB ↦ by linarith [hA.2, hB.1]),
    lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ hA hB ↦ by linarith [hA.2, hB.1]),
    hshift, add_comm]

/-- **Polar rejection proposal pushforward theorem**: pushing forward uniform $(u, \theta) \in
(0, 1) \times (0, 2\pi)$ along `triDiskSample` yields `triDiskProposalMeasure`. -/
theorem map_triDiskSample_prod :
    ((ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) 1)).prod
      (ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) (2 * Real.pi)))).map triDiskSample =
      triDiskProposalMeasure := by
  let μU : Measure ℝ := ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) 1)
  let μΘ : Measure ℝ := ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) (2 * Real.pi))
  have hμU_eq : μU = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    simp [μU, ProbabilityTheory.cond, Real.volume_Ioo]
  have hμΘ_eq : μΘ = (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    simp [μΘ, ProbabilityTheory.cond, Real.volume_Ioo]
  let ψ : ℝ → ℝ := fun r ↦ r ^ 4
  let ψ' : ℝ → ℝ := fun r ↦ 4 * r ^ 3
  have hψ_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' r) (Set.Ioo 0 1) r :=
    fun r _ ↦ ((hasDerivAt_pow 4 r).congr_deriv (by ring)).hasDerivWithinAt
  have hψ_mono : MonotoneOn ψ (Set.Ioo (0 : ℝ) 1) := fun a ha b _ hab ↦
    pow_le_pow_left₀ ha.1.le hab 4
  have hψ_img : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo, ψ]
    refine ⟨fun ⟨r, ⟨hr0, hr1⟩, hru⟩ ↦ hru ▸ ⟨pow_pos hr0 4, pow_lt_one₀ hr0.le hr1 (by decide)⟩,
      fun ⟨hu0, hu1⟩ ↦ ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu0 _,
        Real.rpow_lt_one hu0.le hu1 (by norm_num)⟩, by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num⟩⟩
  have hinv_top : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_triDiskSample hA]
  change (μU.prod μΘ) (triDiskSample ⁻¹' A) = triDiskProposalMeasure A
  rw [← lintegral_indicator_one (measurable_triDiskSample hA),
    show (triDiskSample ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) = (A.indicator 1) ∘ triDiskSample from
      funext fun p ↦ by by_cases h : triDiskSample p ∈ A <;> simp [h],
    lintegral_prod_symm _
      (measurable_one.indicator hA |>.comp measurable_triDiskSample).aemeasurable]
  have hS_step : ∀ θ : ℝ, (∫⁻ u, ((A.indicator 1) ∘ triDiskSample) (u, θ) ∂μU) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * r ^ 3) *
        A.indicator 1 (r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := fun θ ↦ by
    rw [hμU_eq]
    let φ : ℝ → ℝ≥0∞ :=
      fun u ↦ A.indicator 1 ((u ^ (1 / 4 : ℝ)) • WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
    change (∫⁻ u in Set.Ioo (0 : ℝ) 1, φ u) = _
    conv_lhs =>
      rw [← hψ_img, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
        (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo hψ_deriv hψ_mono φ]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_eq : (ψ r) ^ (1 / 4 : ℝ) = r := by
      dsimp [ψ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]; norm_num
    dsimp [φ, ψ']; rw [hr_eq]
  simp_rw [hS_step]
  rw [hμΘ_eq, lintegral_smul_measure, smul_eq_mul]
  have hper : ∀ θ : ℝ,
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * r ^ 3) *
        A.indicator 1 (r • WithLp.toLp 2 ![Real.cos (θ - 2 * Real.pi),
          Real.sin (θ - 2 * Real.pi)])) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * r ^ 3) *
        A.indicator 1 (r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) := fun θ ↦ by
    simp only [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  rw [lintegral_Ioo_two_pi_eq_Ioo_neg_pi_pi _ hper, ← lintegral_const_mul' _ _ hinv_top]
  let A' : Set (ℝ × ℝ) := prodEquivE2.symm ⁻¹' A
  have hA'_meas : MeasurableSet A' := prodEquivE2.symm.measurable hA
  let h : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((2 / Real.pi) * (q.1 ^ 2 + q.2 ^ 2)) *
    if q.1 ^ 2 + q.2 ^ 2 < 1 then A'.indicator 1 q else 0
  have h_meas : Measurable h := by
    have hp : Measurable fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 :=
      (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
    exact (hp.const_mul (2 / Real.pi)).ennreal_ofReal.mul
      (Measurable.ite (measurableSet_lt hp measurable_const) (measurable_one.indicator hA'_meas)
        measurable_const)
  have h_prod : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * r ^ 3) *
          A.indicator 1 (r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • h (polarCoord.symm p) := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • h (polarCoord.symm p))
      (measurable_fst.ennreal_ofReal.smul
        (h_meas.comp continuous_polarCoord_symm.measurable)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [← lintegral_const_mul' (hr := hinv_top), ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_; simp only [smul_eq_mul]
    by_cases hr0 : 0 < r
    · rw [Set.indicator_of_mem (s := Set.Ioi 0) hr0]
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hpt : r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] =
          prodEquivE2.symm (r * Real.cos θ, r * Real.sin θ) := by
        rw [prodEquivE2_symm_eq]; exact ext_e2 (by simp) (by simp)
      by_cases hr1 : r < 1
      · have hr_sq : r ^ 2 < 1 := by nlinarith
        rw [Set.indicator_of_mem (s := Set.Ioo 0 1) ⟨hr0, hr1⟩]
        change _ = ENNReal.ofReal r * h (r * Real.cos θ, r * Real.sin θ)
        dsimp [h]; rw [hsq]; simp only [hr_sq, ↓reduceIte, hpt]
        by_cases hAm : prodEquivE2.symm (r * Real.cos θ, r * Real.sin θ) ∈ A
        · have hA'm : (r * Real.cos θ, r * Real.sin θ) ∈ A' := hAm
          simp only [Set.indicator_of_mem hAm, Set.indicator_of_mem hA'm, Pi.one_apply, mul_one]
          rw [← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr0.le]
          congr 1; field_simp [Real.pi_ne_zero]; ring
        · have hA'm : (r * Real.cos θ, r * Real.sin θ) ∉ A' := hAm
          simp [hAm, hA'm]
      · have hr_sq : ¬ (r ^ 2 < 1) := fun hlt ↦ hr1 (by nlinarith)
        rw [Set.indicator_of_notMem (s := Set.Ioo 0 1) (fun hmem ↦ hr1 hmem.2)]
        change 0 = ENNReal.ofReal r * h (r * Real.cos θ, r * Real.sin θ)
        dsimp [h]; rw [hsq]; simp [hr_sq]
    · rw [Set.indicator_of_notMem (s := Set.Ioo 0 1) (fun hmem ↦ hr0 hmem.1),
        Set.indicator_of_notMem (s := Set.Ioi 0) hr0]
  rw [h_prod, lintegral_comp_polarCoord_symm]
  have hcomp : ∫⁻ q : ℝ × ℝ, h q = ∫⁻ x : E2, h (prodEquivE2 x) :=
    (measurePreserving_prodEquivE2.lintegral_comp_emb prodEquivE2.measurableEmbedding h).symm
  rw [hcomp, triDiskProposalMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA,
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x ↦ ?_
  have h1 : (prodEquivE2 x).1 ^ 2 + (prodEquivE2 x).2 ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_e2]; rfl
  have h2 : ‖x‖ ^ 2 < 1 ↔ x ∈ Metric.ball (0 : E2) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ⟨fun hlt ↦ by nlinarith [norm_nonneg x], fun hlt ↦ by nlinarith [norm_nonneg x]⟩
  have h3 : prodEquivE2 x ∈ A' ↔ x ∈ A := by simp [A']
  dsimp [h]
  by_cases hxB : x ∈ Metric.ball (0 : E2) 1 <;> by_cases hxA : x ∈ A <;>
    simp [h1, h2, h3, hxB, hxA]

/-- **Conditional distribution theorem**: conditioning the `triDiskSample` pushforward on
`refTriangle` recovers `p2TriSampleMeasure`. -/
theorem cond_map_triDiskSample_refTriangle :
    ProbabilityTheory.cond
      (((ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) 1)).prod
        (ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) (2 * Real.pi)))).map triDiskSample)
      refTriangle = p2TriSampleMeasure := by
  rw [map_triDiskSample_prod, ProbabilityTheory.cond]
  let B : Set E2 := Metric.ball (0 : E2) 1
  let cB : ℝ := 2 / Real.pi
  have hdiff_null : volume (refTriangle \ B) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left refTriangle_subset_closedBall) (by
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self])
  have hrest_eq : volume.restrict (B ∩ refTriangle) = volume.restrict refTriangle :=
    Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (by
      rw [symmDiff_comm, symmDiff_of_ge Set.inter_subset_right,
        show refTriangle \ (B ∩ refTriangle) = refTriangle \ B from by
          ext; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto]
      exact hdiff_null))
  have hprop_rest : triDiskProposalMeasure.restrict refTriangle =
      (volume.restrict refTriangle).withDensity (fun x ↦ ENNReal.ofReal (cB * ‖x‖ ^ 2)) := by
    rw [triDiskProposalMeasure_def, restrict_withDensity measurableSet_refTriangle,
      Measure.restrict_restrict measurableSet_refTriangle, Set.inter_comm]
    change (volume.restrict (B ∩ refTriangle)).withDensity
        (fun x ↦ ENNReal.ofReal (cB * ‖x‖ ^ 2)) = _
    rw [hrest_eq]
  have hprop_tri : triDiskProposalMeasure refTriangle =
      ENNReal.ofReal (cB * (3 * Real.sqrt 3 / 16)) := by
    have h1 := withDensity_apply (fun x : E2 ↦ ENNReal.ofReal (cB * ‖x‖ ^ 2)) MeasurableSet.univ
      (μ := volume.restrict refTriangle)
    rw [Measure.restrict_univ] at h1; rw [← Measure.restrict_apply_univ, hprop_rest, h1]
    have hint : IntegrableOn (fun x : E2 ↦ cB * ‖x‖ ^ 2) refTriangle volume :=
      ((continuous_norm.pow 2).const_mul cB).continuousOn.integrableOn_compact
        isCompact_refTriangle
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_refTriangle fun _ _ ↦ by positivity),
      integral_const_mul, setIntegral_norm_sq_refTriangle]
  rw [hprop_tri, hprop_rest, p2TriSampleMeasure_def]
  refine Measure.ext fun E hE ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hE, withDensity_apply _ hE,
    ← lintegral_const_mul _ (((measurable_norm.pow_const 2).const_mul cB).ennreal_ofReal)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    p2TriDensity_def]
  congr 1
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hne : cB * (3 * Real.sqrt 3 / 16) ≠ 0 := by positivity
  dsimp [cB] at hne ⊢; field_simp [Real.pi_ne_zero, hs3, hne]

/-! ### 3. Proposition A.1 in 2D: Uniform $C^3(\overline{T})$ Error Bound -/

/-- **Proposition A.1 in 2D** (`\label{subsecUnifEstimatesP2}`, `UnbiasedLossV9.tex:1242-1276`):
for every $x \in T \setminus \{0\}$ and every $f \in C^3(T)$, the $P_2^{\mathrm{tri}}$ quadrature
error satisfies $|Q(f) - \int_T f| \le \frac{\sqrt{3}}{16} |f|_{C^3(T)}$. -/
theorem p2Tri_master_error_bound {x : E2} (hx0 : x ≠ 0) (hx : x ∈ refTriangle) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 3 f refTriangle) :
    |(p2TriRule x).eval f - ∫ y in refTriangle, f y| ≤
      (Real.sqrt 3 / 16 : ℝ) * Quadrature.derivSupNormOn refTriangle 3 f := by
  let P := taylorMvPolyZero 2 refTriangle f
  let R : E2 → ℝ := fun y ↦ f y - Quadrature.evalMvPoly P y
  let M := Quadrature.derivSupNormOn refTriangle 3 f
  have hU : UniqueDiffOn ℝ refTriangle :=
    uniqueDiffOn_convex convex_refTriangle interior_refTriangle_nonempty
  have hf_int : IntegrableOn f refTriangle volume :=
    hf.continuousOn.integrableOn_compact isCompact_refTriangle
  have hP_int : IntegrableOn (Quadrature.evalMvPoly P) refTriangle volume :=
    (Quadrature.continuous_evalMvPoly P).continuousOn.integrableOn_compact isCompact_refTriangle
  have hR_le : ∀ y ∈ refTriangle, |R y| ≤ M / 6 * ‖y‖ ^ 3 := fun y hy ↦ by
    simpa [M, Nat.factorial] using abs_sub_evalMvPoly_taylorMvPolyZero_le isCompact_refTriangle
      convex_refTriangle hU hf (interior_subset zero_mem_interior_refTriangle) hy
  have herr : (p2TriRule x).eval f - ∫ y in refTriangle, f y =
      (p2TriRule x).eval R - ∫ y in refTriangle, R y := by
    linarith [isExactOrder_p2TriRule_two hx0 P (totalDegree_taylorMvPolyZero_le 2 refTriangle f),
      (p2TriRule x).eval_sub f (Quadrature.evalMvPoly P), integral_sub hf_int hP_int]
  have hR0 : R 0 = 0 := by dsimp [R, P]; rw [evalMvPoly_taylorMvPolyZero_zero, sub_self]
  have hx1 : triRot x ∈ refTriangle := triRot_mem_refTriangle_iff.mpr hx
  have hx2 : triRot (triRot x) ∈ refTriangle := triRot_mem_refTriangle_iff.mpr hx1
  have hM6 : 0 ≤ M / 6 :=
    div_nonneg (Quadrature.derivSupNormOn_nonneg refTriangle 3 f) (by norm_num)
  have hQ_bound : |(p2TriRule x).eval R| ≤ (Real.sqrt 3 / 32 : ℝ) * M := by
    rw [p2TriRule_eval]
    simp only [hR0, mul_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (p2TriWeight_nonneg x)]
    have hsum : |R x + R (triRot x) + R (triRot (triRot x))| ≤ 3 * (M / 6 * ‖x‖ ^ 3) := by
      have h0 := hR_le x hx
      have h1 := hR_le (triRot x) hx1
      have h2 := hR_le (triRot (triRot x)) hx2
      rw [triRot.norm_map] at h1
      rw [triRot.norm_map, triRot.norm_map] at h2
      linarith [abs_add_le (R x + R (triRot x)) (R (triRot (triRot x))),
        abs_add_le (R x) (R (triRot x))]
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
    have hcalc : p2TriWeight x * (3 * (M / 6 * ‖x‖ ^ 3)) = (Real.sqrt 3 / 32) * ‖x‖ * M := by
      rw [p2TriWeight_def]; field_simp [hn2]; ring
    refine (mul_le_mul_of_nonneg_left hsum (p2TriWeight_nonneg x)).trans ?_
    rw [hcalc]
    have h32 : 0 ≤ (Real.sqrt 3 / 32 : ℝ) * M := mul_nonneg (by positivity) (by linarith)
    nlinarith [norm_le_one_of_mem_refTriangle hx,
      mul_le_mul_of_nonneg_left (norm_le_one_of_mem_refTriangle hx) h32]
  have hInt_bound : |∫ y in refTriangle, R y| ≤ (Real.sqrt 3 / 32 : ℝ) * M := by
    have hsq_int : IntegrableOn (fun y : E2 ↦ ‖y‖ ^ 2) refTriangle volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact isCompact_refTriangle
    have hmon := setIntegral_mono_on (hf_int.sub hP_int).norm (hsq_int.const_mul (M / 6))
      measurableSet_refTriangle fun y hy ↦ by
        rw [Real.norm_eq_abs]
        have hpow : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := by
          nlinarith [sq_nonneg ‖y‖, norm_le_one_of_mem_refTriangle hy]
        exact (hR_le y hy).trans (mul_le_mul_of_nonneg_left hpow hM6)
    refine (norm_integral_le_integral_norm R).trans (hmon.trans_eq ?_)
    rw [integral_const_mul, setIntegral_norm_sq_refTriangle]; ring
  rw [herr]
  exact (abs_sub _ _).trans ((add_le_add hQ_bound hInt_bound).trans_eq (by ring))

/-! ### 4. Section 6.3: Uniform $2 m^2$ Triangular Mesh on $(0, 1)^2$ -/

private def mkCLM2 (a b c d : ℝ) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![a * x 0 + b * x 1, c * x 0 + d * x 1]
      map_add' := fun _ _ ↦ ext_e2 (by simp; ring) (by simp; ring)
      map_smul' := fun _ _ ↦ ext_e2 (by simp; ring) (by simp; ring) }

@[simp] private lemma mkCLM2_zero (a b c d : ℝ) (x : E2) :
    mkCLM2 a b c d x 0 = a * x 0 + b * x 1 := by rfl

@[simp] private lemma mkCLM2_one (a b c d : ℝ) (x : E2) :
    mkCLM2 a b c d x 1 = c * x 0 + d * x 1 := by rfl

private lemma det_mkCLM2 (a b c d : ℝ) :
    LinearMap.det (mkCLM2 a b c d).toLinearMap = a * d - b * c := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hM : LinearMap.toMatrix b2 b2 (mkCLM2 a b c d).toLinearMap = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [← LinearMap.det_toMatrix b2, hM, Matrix.det_fin_two_of]

private def stdFromRefCLE : E2 ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse
    (mkCLM2 (-1 / Real.sqrt 3) (-1 / 3) (1 / Real.sqrt 3) (-1 / 3))
    (mkCLM2 (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-3 / 2) (-3 / 2))
    (fun _ ↦ by
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      refine ext_e2 ?_ ?_ <;> { simp only [mkCLM2_zero, mkCLM2_one]; field_simp [hs3]; ring })
    (fun _ ↦ by
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      refine ext_e2 ?_ ?_ <;> { simp only [mkCLM2_zero, mkCLM2_one]; field_simp [hs3]; ring })

private def triAffineInv : Quadrature.AffineElement 2 where
  linear := stdFromRefCLE
  shift := WithLp.toLp 2 ![1 / 3, 1 / 3]
  det_pos := by
    change 0 < LinearMap.det
      (mkCLM2 (-1 / Real.sqrt 3) (-1 / 3) (1 / Real.sqrt 3) (-1 / 3)).toLinearMap
    rw [det_mkCLM2]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by positivity)
    linarith [show (-1 / Real.sqrt 3) * (-1 / 3) - (-1 / 3) * (1 / Real.sqrt 3) =
      2 / (3 * Real.sqrt 3) by ring, show (0 : ℝ) < 2 / (3 * Real.sqrt 3) by positivity]

private lemma det_triAffineInv :
    LinearMap.det triAffineInv.linear.toLinearMap = 2 / (3 * Real.sqrt 3) := by
  change LinearMap.det
    (mkCLM2 (-1 / Real.sqrt 3) (-1 / 3) (1 / Real.sqrt 3) (-1 / 3)).toLinearMap = _
  rw [det_mkCLM2]; ring

private lemma triAffineInv_left_inv (u : E2) :
    triAffineInv.toMap (triAffineElem.toMap u) = u := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hy0 := triAffineElem_toMap_zero u
  have hy1 := triAffineElem_toMap_one u
  refine ext_e2 ?_ ?_ <;>
    · rw [Quadrature.AffineElement.toMap_apply]
      simp only [triAffineInv, stdFromRefCLE, PiLp.add_apply,
        ContinuousLinearEquiv.equivOfInverse_apply, mkCLM2_zero, mkCLM2_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hy0, hy1]
      field_simp [hs3]; ring

private lemma triAffineInv_region_refTriangle :
    triAffineInv.region refTriangle = stdTriangle := by
  rw [← region_stdTriangle_eq_refTriangle]
  ext u; simp only [Quadrature.AffineElement.region_def, Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [triAffineInv_left_inv],
    fun hu ↦ ⟨triAffineElem.toMap u, ⟨u, hu, rfl⟩, triAffineInv_left_inv u⟩⟩

private lemma triAffineInv_condNumber_le : triAffineInv.condNumber ≤ Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hn1 : ‖(triAffineInv.linear : E2 →L[ℝ] E2)‖ ≤ Real.sqrt 2 / Real.sqrt 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have hsq : ‖(triAffineInv.linear : E2 →L[ℝ] E2) y‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖y‖ ^ 2 := by
      rw [norm_sq_e2, norm_sq_e2]
      change ((-1 / Real.sqrt 3) * y 0 + (-1 / 3) * y 1) ^ 2 +
        ((1 / Real.sqrt 3) * y 0 + (-1 / 3) * y 1) ^ 2 ≤ _
      have hcalc : ((-1 / Real.sqrt 3) * y 0 + (-1 / 3) * y 1) ^ 2 +
          ((1 / Real.sqrt 3) * y 0 + (-1 / 3) * y 1) ^ 2 =
          (2 / 3 : ℝ) * y 0 ^ 2 + (2 / 9 : ℝ) * y 1 ^ 2 := by
        field_simp [hs3]; ring_nf; rw [sqrt3_sq]; ring
      rw [hcalc]; nlinarith [sq_nonneg (y 1)]
    have hr : (Real.sqrt 2 / Real.sqrt 3) ^ 2 = (2 / 3 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num), sqrt3_sq]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hr]; exact hsq
  have hn2 : ‖(triAffineInv.linear.symm : E2 →L[ℝ] E2)‖ ≤ 3 / Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsq : ‖(triAffineInv.linear.symm : E2 →L[ℝ] E2) x‖ ^ 2 ≤ (9 / 2 : ℝ) * ‖x‖ ^ 2 := by
      rw [norm_sq_e2, norm_sq_e2]
      change ((-Real.sqrt 3 / 2) * x 0 + (Real.sqrt 3 / 2) * x 1) ^ 2 +
        ((-3 / 2) * x 0 + (-3 / 2) * x 1) ^ 2 ≤ _
      have hd : 3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * (x 0 * x 1) ≤ (9 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) :=
        by nlinarith [sq_nonneg (x 0 - x 1)]
      calc ((-Real.sqrt 3 / 2) * x 0 + (Real.sqrt 3 / 2) * x 1) ^ 2 +
            ((-3 / 2) * x 0 + (-3 / 2) * x 1) ^ 2
          = (Real.sqrt 3 ^ 2 / 4) * (x 1 - x 0) ^ 2 + (9 / 4) * (x 0 + x 1) ^ 2 := by ring
        _ = 3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * (x 0 * x 1) := by rw [sqrt3_sq]; ring
        _ ≤ (9 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := hd
    have hr : (3 / Real.sqrt 2) ^ 2 = (9 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hr]; exact hsq
  rw [Quadrature.AffineElement.condNumber_def]
  calc ‖(triAffineInv.linear : E2 →L[ℝ] E2)‖ * ‖(triAffineInv.linear.symm : E2 →L[ℝ] E2)‖
      ≤ (Real.sqrt 2 / Real.sqrt 3) * (3 / Real.sqrt 2) :=
        mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
    _ = Real.sqrt 3 := by field_simp [hs2, hs3]; rw [sqrt3_sq]

private def cellTriElem (m : ℕ) (hm : 0 < m) (k : Fin 2) (i j : Fin m) :
    Quadrature.AffineElement 2 :=
  let s : ℝ := if k = 0 then 1 / (m : ℝ) else -1 / (m : ℝ)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_ne : s ≠ 0 := by fin_cases k <;> simp [s, hm_r.ne']
  { linear := ContinuousLinearEquiv.equivOfInverse
      (s • ContinuousLinearMap.id ℝ E2) (s⁻¹ • ContinuousLinearMap.id ℝ E2)
      (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        inv_mul_cancel₀ hs_ne, one_smul])
      (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        mul_inv_cancel₀ hs_ne, one_smul])
    shift := if k = 0 then WithLp.toLp 2 ![(i : ℝ) / m, (j : ℝ) / m]
      else WithLp.toLp 2 ![((i : ℝ) + 1) / m, ((j : ℝ) + 1) / m]
    det_pos := by
      change 0 < LinearMap.det (s • LinearMap.id : E2 →ₗ[ℝ] E2)
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      exact sq_pos_of_ne_zero hs_ne }

private lemma cellTriElem_toMap_zero (m : ℕ) (hm : 0 < m) (i j : Fin m) (u : E2) :
    (cellTriElem m hm 0 i j).toMap u =
      WithLp.toLp 2 ![(i : ℝ) / m + u 0 / m, (j : ℝ) / m + u 1 / m] := by
  refine ext_e2 ?_ ?_ <;>
    · simp only [Quadrature.AffineElement.toMap_apply, cellTriElem, PiLp.add_apply,
        ContinuousLinearEquiv.equivOfInverse_apply, smul_apply, ContinuousLinearMap.id_apply,
        PiLp.smul_apply, smul_eq_mul, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cellTriElem_toMap_one (m : ℕ) (hm : 0 < m) (i j : Fin m) (u : E2) :
    (cellTriElem m hm 1 i j).toMap u =
      WithLp.toLp 2 ![((i : ℝ) + 1) / m - u 0 / m, ((j : ℝ) + 1) / m - u 1 / m] := by
  refine ext_e2 ?_ ?_ <;>
    · simp only [Quadrature.AffineElement.toMap_apply, cellTriElem, PiLp.add_apply,
        ContinuousLinearEquiv.equivOfInverse_apply, smul_apply, ContinuousLinearMap.id_apply,
        PiLp.smul_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma cellTriElem_region_zero (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (cellTriElem m hm 0 i j).region stdTriangle =
      {y : E2 | (i : ℝ) / m ≤ y 0 ∧ (j : ℝ) / m ≤ y 1 ∧
        y 0 + y 1 ≤ ((i : ℝ) + (j : ℝ) + 1) / m} := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext y; rw [Quadrature.AffineElement.region_def, Set.mem_image]; constructor
  · rintro ⟨u, hu, rfl⟩; rw [mem_stdTriangle_iff] at hu; rw [cellTriElem_toMap_zero]
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hle : u 0 / m + u 1 / m ≤ 1 / m := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hu.2.2 hm_r.le
    refine ⟨le_add_of_nonneg_right (div_nonneg hu.1 hm_r.le),
      le_add_of_nonneg_right (div_nonneg hu.2.1 hm_r.le), ?_⟩
    linarith [show ((i : ℝ) + (j : ℝ) + 1) / m = (i : ℝ) / m + (j : ℝ) / m + 1 / m by ring]
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨WithLp.toLp 2 ![m * y 0 - i, m * y 1 - j], ?_, ?_⟩
    · rw [mem_stdTriangle_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith [(div_le_iff₀' hm_r).mp h0], by linarith [(div_le_iff₀' hm_r).mp h1],
        by linarith [(le_div_iff₀' hm_r).mp hsum]⟩
    · rw [cellTriElem_toMap_zero]; refine ext_e2 ?_ ?_ <;> { dsimp; field_simp [hm_r.ne']; ring }

private lemma cellTriElem_region_one (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (cellTriElem m hm 1 i j).region stdTriangle =
      {y : E2 | y 0 ≤ ((i : ℝ) + 1) / m ∧ y 1 ≤ ((j : ℝ) + 1) / m ∧
        ((i : ℝ) + (j : ℝ) + 1) / m ≤ y 0 + y 1} := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext y; rw [Quadrature.AffineElement.region_def, Set.mem_image]; constructor
  · rintro ⟨u, hu, rfl⟩; rw [mem_stdTriangle_iff] at hu; rw [cellTriElem_toMap_one]
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hle : u 0 / m + u 1 / m ≤ 1 / m := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hu.2.2 hm_r.le
    refine ⟨sub_le_self _ (div_nonneg hu.1 hm_r.le),
      sub_le_self _ (div_nonneg hu.2.1 hm_r.le), ?_⟩
    linarith [show ((i : ℝ) + (j : ℝ) + 1) / m =
      ((i : ℝ) + 1) / m + ((j : ℝ) + 1) / m - 1 / m by ring]
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨WithLp.toLp 2 ![(i : ℝ) + 1 - m * y 0, (j : ℝ) + 1 - m * y 1], ?_, ?_⟩
    · rw [mem_stdTriangle_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith [(le_div_iff₀' hm_r).mp h0], by linarith [(le_div_iff₀' hm_r).mp h1],
        by linarith [(div_le_iff₀' hm_r).mp hsum]⟩
    · rw [cellTriElem_toMap_one]; refine ext_e2 ?_ ?_ <;> { dsimp; field_simp [hm_r.ne']; ring }

private def affineComp2 (B A : Quadrature.AffineElement 2) : Quadrature.AffineElement 2 where
  linear := A.linear.trans B.linear
  shift := B.shift + B.linear A.shift
  det_pos := by
    change 0 < LinearMap.det (B.linear.toLinearMap.comp A.linear.toLinearMap)
    rw [LinearMap.det_comp]; exact mul_pos B.det_pos A.det_pos

private lemma affineComp2_toMap (B A : Quadrature.AffineElement 2) (z : E2) :
    (affineComp2 B A).toMap z = B.toMap (A.toMap z) := by
  simp [affineComp2, Quadrature.AffineElement.toMap_apply, add_assoc]

private lemma affineComp2_region (B A : Quadrature.AffineElement 2) (S : Set E2) :
    (affineComp2 B A).region S = B.region (A.region S) := by
  ext y; simp only [Quadrature.AffineElement.region_def, Set.mem_image, affineComp2_toMap]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨A.toMap z, ⟨z, hz, rfl⟩, h⟩, fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h⟩⟩

private def triMeshIdx (m : ℕ) (n : Fin (2 * m * m)) : Fin 2 × Fin m × Fin m :=
  let a := finProdFinEquiv.symm (Fin.cast (Nat.mul_assoc 2 m m) n)
  (a.1, finProdFinEquiv.symm a.2)

private lemma triMeshIdx_injective (m : ℕ) : Function.Injective (triMeshIdx m) := by
  intro a b hab; dsimp [triMeshIdx] at hab
  have h1 := congrArg Prod.fst hab
  have h2 := finProdFinEquiv.symm.injective (congrArg Prod.snd hab)
  exact Fin.cast_injective _ (finProdFinEquiv.symm.injective (Prod.ext h1 h2))

private lemma triMeshIdx_surjective (m : ℕ) : Function.Surjective (triMeshIdx m) := by
  rintro ⟨k, i, j⟩
  refine ⟨Fin.cast (Nat.mul_assoc 2 m m).symm (finProdFinEquiv (k, finProdFinEquiv (i, j))), ?_⟩
  simp [triMeshIdx]

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

/-- Uniform $2 m^2$-element triangular partition of $[0, 1]^2$ mapped from `refTriangle`,
splitting each $1/m \times 1/m$ grid cell along its anti-diagonal (`UnbiasedLossV9.tex:745,750`).
-/
def triMeshElem (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) : Quadrature.AffineElement 2 :=
  let idx := triMeshIdx m n
  affineComp2 (cellTriElem m hm idx.1 idx.2.1 idx.2.2) triAffineInv

private lemma triMeshElem_region (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    (triMeshElem m hm n).region refTriangle =
      (cellTriElem m hm (triMeshIdx m n).1 (triMeshIdx m n).2.1 (triMeshIdx m n).2.2).region
        stdTriangle := by
  change (affineComp2 _ triAffineInv).region refTriangle = _
  rw [affineComp2_region, triAffineInv_region_refTriangle]

/-- Exact determinant $\det(A_n) = 2 / (3\sqrt{3}\, m^2)$ of each `triMeshElem`. -/
@[simp] theorem triMeshElem_det (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    (triMeshElem m hm n).det = 2 / (3 * Real.sqrt 3 * (m : ℝ) ^ 2) := by
  rw [Quadrature.AffineElement.det_def]
  change LinearMap.det ((cellTriElem m hm (triMeshIdx m n).1 (triMeshIdx m n).2.1
    (triMeshIdx m n).2.2).linear.toLinearMap.comp triAffineInv.linear.toLinearMap) = _
  rw [LinearMap.det_comp, det_triAffineInv]
  have hcell : LinearMap.det (cellTriElem m hm (triMeshIdx m n).1 (triMeshIdx m n).2.1
      (triMeshIdx m n).2.2).linear.toLinearMap = 1 / (m : ℝ) ^ 2 := by
    change LinearMap.det (_ • LinearMap.id : E2 →ₗ[ℝ] E2) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rcases fin2_cases (triMeshIdx m n).1 with h | h
    · simp [h]
    · simp [h]; ring
  rw [hcell]; ring

/-- Uniform condition-number bound `condNumber ≤ √3` independent of mesh size `m`. -/
theorem triMeshElem_condNumber_le (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    (triMeshElem m hm n).condNumber ≤ Real.sqrt 3 := by
  let idx := triMeshIdx m n
  let s : ℝ := if idx.1 = 0 then 1 / (m : ℝ) else -1 / (m : ℝ)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_abs : |s| = 1 / (m : ℝ) := by
    rcases fin2_cases idx.1 with h | h <;> simp [s, h, abs_div, abs_of_pos hm_r]
  have h1 : ‖((triMeshElem m hm n).linear : E2 →L[ℝ] E2)‖ ≤
      (1 / (m : ℝ)) * ‖(triAffineInv.linear : E2 →L[ℝ] E2)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖s • triAffineInv.linear x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, hs_abs]
    exact (mul_le_mul_of_nonneg_left
      (triAffineInv.linear.toContinuousLinearMap.le_opNorm x) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm
  have h2 : ‖((triMeshElem m hm n).linear.symm : E2 →L[ℝ] E2)‖ ≤
      (m : ℝ) * ‖(triAffineInv.linear.symm : E2 →L[ℝ] E2)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖triAffineInv.linear.symm (s⁻¹ • y)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, hs_abs, one_div, inv_inv]
    exact (mul_le_mul_of_nonneg_left
      (triAffineInv.linear.symm.toContinuousLinearMap.le_opNorm y) hm_r.le).trans_eq
      (mul_assoc _ _ _).symm
  rw [Quadrature.AffineElement.condNumber_def]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  rw [show (1 / (m : ℝ)) * ‖(triAffineInv.linear : E2 →L[ℝ] E2)‖ *
      ((m : ℝ) * ‖(triAffineInv.linear.symm : E2 →L[ℝ] E2)‖) = triAffineInv.condNumber by
    rw [Quadrature.AffineElement.condNumber_def]; field_simp [hm_r.ne']]
  exact triAffineInv_condNumber_le

private lemma triMeshElem_region_subset_cell (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    (triMeshElem m hm n).region refTriangle ⊆
      {y : E2 | y 0 ∈ Set.Icc (((triMeshIdx m n).2.1 : ℝ) / m)
          ((((triMeshIdx m n).2.1 : ℝ) + 1) / m) ∧
        y 1 ∈ Set.Icc (((triMeshIdx m n).2.2 : ℝ) / m)
          ((((triMeshIdx m n).2.2 : ℝ) + 1) / m)} := by
  have hsp : (((triMeshIdx m n).2.1 : ℝ) + ((triMeshIdx m n).2.2 : ℝ) + 1) / m =
      ((triMeshIdx m n).2.1 : ℝ) / m + ((triMeshIdx m n).2.2 : ℝ) / m + 1 / m := by ring
  have h01 : (((triMeshIdx m n).2.1 : ℝ) + 1) / m = ((triMeshIdx m n).2.1 : ℝ) / m + 1 / m ∧
      (((triMeshIdx m n).2.2 : ℝ) + 1) / m = ((triMeshIdx m n).2.2 : ℝ) / m + 1 / m :=
    ⟨by ring, by ring⟩
  rw [triMeshElem_region]
  rcases fin2_cases (triMeshIdx m n).1 with hk | hk
  · rw [hk, cellTriElem_region_zero]; rintro y ⟨h0, h1, hsum⟩
    exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
  · rw [hk, cellTriElem_region_one]; rintro y ⟨h0, h1, hsum⟩
    exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h1⟩⟩

/-- Each `triMeshElem` region lies in `unitCubeClosed 2 = [0, 1]^2`. -/
theorem triMeshElem_region_subset_unitCubeClosed (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    (triMeshElem m hm n).region refTriangle ⊆ unitCubeClosed 2 := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  intro y hy; have hcell := triMeshElem_region_subset_cell m hm n hy
  rw [mem_unitCubeClosed_iff]; intro c; fin_cases c
  · exact ⟨(by positivity : (0 : ℝ) ≤ ((triMeshIdx m n).2.1 : ℝ) / m).trans hcell.1.1,
      hcell.1.2.trans ((div_le_one hm_r).mpr (by exact_mod_cast (triMeshIdx m n).2.1.isLt))⟩
  · exact ⟨(by positivity : (0 : ℝ) ≤ ((triMeshIdx m n).2.2 : ℝ) / m).trans hcell.2.1,
      hcell.2.2.trans ((div_le_one hm_r).mpr (by exact_mod_cast (triMeshIdx m n).2.2.isLt))⟩

/-- Exact diameter bound $\mathrm{diam}(E_n) \le \sqrt{2} / m$ for `triMeshElem`. -/
theorem triMeshElem_diam_le (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    Metric.diam ((triMeshElem m hm n).region refTriangle) ≤ Real.sqrt 2 * (1 / (m : ℝ)) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx_c := triMeshElem_region_subset_cell m hm n hx
  have hy_c := triMeshElem_region_subset_cell m hm n hy
  have hdiff : (((triMeshIdx m n).2.1 : ℝ) + 1) / m - ((triMeshIdx m n).2.1 : ℝ) / m = 1 / m ∧
      (((triMeshIdx m n).2.2 : ℝ) + 1) / m - ((triMeshIdx m n).2.2 : ℝ) / m = 1 / m :=
    ⟨by ring, by ring⟩
  have h0 : ((x - y) 0) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    simp only [PiLp.sub_apply]; rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx_c.1.1, hy_c.1.2], by linarith [hx_c.1.2, hy_c.1.1]⟩) 2
  have h1 : ((x - y) 1) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    simp only [PiLp.sub_apply]; rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx_c.2.1, hy_c.2.2], by linarith [hx_c.2.2, hy_c.2.1]⟩) 2
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_e2]
  exact (Real.sqrt_le_sqrt (by linarith : ((x - y) 0) ^ 2 + ((x - y) 1) ^ 2 ≤
    2 * (1 / (m : ℝ)) ^ 2)).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)])

/-- Exact area $|E_n| = \frac{1}{2} (1 / m)^2$ of each `triMeshElem`. -/
theorem triMeshElem_vol_toReal (m : ℕ) (hm : 0 < m) (n : Fin (2 * m * m)) :
    (volume ((triMeshElem m hm n).region refTriangle)).toReal =
      (1 / 2 : ℝ) * (1 / (m : ℝ)) ^ 2 := by
  rw [(triMeshElem m hm n).volume_region_toReal, triMeshElem_det, volume_refTriangle_toReal]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hs3, hm_r]; ring

private lemma volume_hyperplane_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {x : E2 | a * x 0 + b * x 1 = c} = 0 := by
  rcases ({x : E2 | a * x 0 + b * x 1 = c}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  let Lc : E2 →L[ℝ] ℝ := a • EuclideanSpace.proj 0 + b • EuclideanSpace.proj 1
  have hker_ne : LinearMap.ker Lc.toLinearMap ≠ ⊤ := fun htop ↦ by
    have h0 : WithLp.toLp 2 ![1, 0] ∈ LinearMap.ker Lc.toLinearMap := htop ▸ trivial
    have h1 : WithLp.toLp 2 ![0, 1] ∈ LinearMap.ker Lc.toLinearMap := htop ▸ trivial
    change a * 1 + b * 0 = 0 at h0; change a * 0 + b * 1 = 0 at h1
    exact hab.elim (fun h ↦ h (by linarith)) (fun h ↦ h (by linarith))
  have hker_meas : MeasurableSet (LinearMap.ker Lc.toLinearMap : Set E2) :=
    (isClosed_singleton.preimage Lc.continuous).measurableSet
  refine measure_mono_null
    (t := (fun x : E2 ↦ x - x₀) ⁻¹' (LinearMap.ker Lc.toLinearMap : Set E2)) (fun x hx ↦ ?_) ?_
  · have hx' : a * x 0 + b * x 1 = c := hx; have hx0' : a * x₀ 0 + b * x₀ 1 = c := hx₀
    change a * (x - x₀) 0 + b * (x - x₀) 1 = 0; simp only [PiLp.sub_apply]; linarith
  · rw [← Measure.map_apply (measurable_sub_const x₀) hker_meas, map_sub_right_eq_self volume x₀]
    exact Measure.addHaar_submodule volume (LinearMap.ker Lc.toLinearMap) hker_ne

/-- Pairwise almost-everywhere disjointness of `triMeshElem` regions. -/
theorem triMeshElem_aeDisjoint (m : ℕ) (hm : 0 < m) :
    Pairwise fun a b : Fin (2 * m * m) ↦
      AEDisjoint volume ((triMeshElem m hm a).region refTriangle)
        ((triMeshElem m hm b).region refTriangle) := by
  intro a b hab
  have hidx : triMeshIdx m a ≠ triMeshIdx m b := fun h ↦ hab (triMeshIdx_injective m h)
  let ia := (triMeshIdx m a).2.1; let ja := (triMeshIdx m a).2.2
  let ib := (triMeshIdx m b).2.1; let jb := (triMeshIdx m b).2.2
  by_cases hi : ia = ib
  · by_cases hj : ja = jb
    · have hk : (triMeshIdx m a).1 ≠ (triMeshIdx m b).1 :=
        fun hkeq ↦ hidx (Prod.ext hkeq (Prod.ext hi hj))
      refine measure_mono_null
        (t := {y : E2 | 1 * y 0 + 1 * y 1 = ((ia : ℝ) + (ja : ℝ) + 1) / m}) (fun y ⟨ha, hb⟩ ↦ ?_)
        (volume_hyperplane_eq_zero 1 1 _ (by norm_num))
      rw [triMeshElem_region] at ha hb
      have hbi : (triMeshIdx m b).2.1 = ia := hi.symm
      have hbj : (triMeshIdx m b).2.2 = ja := hj.symm
      rcases fin2_cases (triMeshIdx m a).1 with hka | hka <;>
        rcases fin2_cases (triMeshIdx m b).1 with hkb | hkb
      · exact absurd (hka.trans hkb.symm) hk
      · rw [hka, cellTriElem_region_zero] at ha; rw [hkb, cellTriElem_region_one, hbi, hbj] at hb
        change 1 * y 0 + 1 * y 1 = _; linarith [ha.2.2, hb.2.2]
      · rw [hka, cellTriElem_region_one] at ha; rw [hkb, cellTriElem_region_zero, hbi, hbj] at hb
        change 1 * y 0 + 1 * y 1 = _; linarith [ha.2.2, hb.2.2]
      · exact absurd (hka.trans hkb.symm) hk
    · refine measure_mono_null (t := {y : E2 | 0 * y 0 + 1 * y 1 = max (ja : ℝ) (jb : ℝ) / m})
        (fun y ⟨ha, hb⟩ ↦ ?_) (volume_hyperplane_eq_zero 0 1 _ (by norm_num))
      have hy1 := unitInterval_subinterval_overlap hm hj
        (triMeshElem_region_subset_cell m hm a ha).2 (triMeshElem_region_subset_cell m hm b hb).2
      change 0 * y 0 + 1 * y 1 = _; linarith
  · refine measure_mono_null (t := {y : E2 | 1 * y 0 + 0 * y 1 = max (ia : ℝ) (ib : ℝ) / m})
      (fun y ⟨ha, hb⟩ ↦ ?_) (volume_hyperplane_eq_zero 1 0 _ (by norm_num))
    have hy0 := unitInterval_subinterval_overlap hm hi
      (triMeshElem_region_subset_cell m hm a ha).1 (triMeshElem_region_subset_cell m hm b hb).1
    change 1 * y 0 + 0 * y 1 = _; linarith

private lemma closure_unitCubeOpen_two :
    closure (unitCubeOpen 2 : Set E2) = unitCubeClosed 2 := by
  let h2 : E2 ≃ₜ (Fin 2 → ℝ) := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have hpre : (unitCubeOpen 2 : Set E2) = h2 ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo 0 1) := by
    ext x; simp only [coe_unitCubeOpen, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩
  rw [hpre, ← h2.preimage_closure, closure_pi_set]
  ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, closure_Ioo zero_ne_one,
    mem_unitCubeClosed_iff]
  exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩

private lemma convex_unitCubeClosed_two : Convex ℝ (unitCubeClosed 2) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCubeClosed_iff] at hx hy ⊢
  intro i; exact convex_Icc 0 1 (hx i) (hy i) ha hb hab

/-- The $2 m^2$ triangles cover $(0, 1)^2$ up to a Lebesgue-null set. -/
theorem triMeshElem_symmDiff_null (m : ℕ) (hm : 0 < m) :
    volume (symmDiff (unitCubeOpen 2 : Set E2) (⋃ n, (triMeshElem m hm n).region refTriangle)) =
      0 := by
  have hU : (⋃ n, (triMeshElem m hm n).region refTriangle) = closure (unitCubeOpen 2 : Set E2) := by
    rw [closure_unitCubeOpen_two]
    refine Subset.antisymm (Set.iUnion_subset (triMeshElem_region_subset_unitCubeClosed m hm)) ?_
    intro y hy; rw [mem_unitCubeClosed_iff] at hy
    obtain ⟨i, hi⟩ := unitInterval_subinterval_exists hm (hy 0)
    obtain ⟨j, hj⟩ := unitInterval_subinterval_exists hm (hy 1)
    by_cases hdiag : y 0 + y 1 ≤ ((i : ℝ) + (j : ℝ) + 1) / m
    · obtain ⟨n, hn⟩ := triMeshIdx_surjective m (0, i, j)
      exact Set.mem_iUnion.mpr ⟨n, by
        rw [triMeshElem_region, hn, cellTriElem_region_zero]; exact ⟨hi.1, hj.1, hdiag⟩⟩
    · obtain ⟨n, hn⟩ := triMeshIdx_surjective m (1, i, j)
      exact Set.mem_iUnion.mpr ⟨n, by
        rw [triMeshElem_region, hn, cellTriElem_region_one]
        exact ⟨hi.2, hj.2, le_of_not_ge hdiag⟩⟩
  have hdiff : symmDiff (unitCubeOpen 2 : Set E2) (closure (unitCubeOpen 2 : Set E2)) ⊆
      {x : E2 | 1 * x 0 + 0 * x 1 = 0} ∪ {x : E2 | 1 * x 0 + 0 * x 1 = 1} ∪
        {x : E2 | 0 * x 0 + 1 * x 1 = 0} ∪ {x : E2 | 0 * x 0 + 1 * x 1 = 1} := by
    intro x hx
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr subset_closure, Set.empty_union,
      closure_unitCubeOpen_two] at hx
    rcases hx with ⟨hx1, hx2⟩; rw [mem_unitCubeClosed_iff] at hx1
    by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
    rcases hmem with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
    apply hx2; rw [SetLike.mem_coe, mem_unitCubeOpen_iff]; intro c; fin_cases c
    · exact ⟨lt_of_le_of_ne (hx1 0).1 (fun h ↦ h00 (by dsimp at h; linarith)),
        lt_of_le_of_ne (hx1 0).2 (fun h ↦ h01 (by dsimp at h; linarith))⟩
    · exact ⟨lt_of_le_of_ne (hx1 1).1 (fun h ↦ h10 (by dsimp at h; linarith)),
        lt_of_le_of_ne (hx1 1).2 (fun h ↦ h11 (by dsimp at h; linarith))⟩
  have hnull : volume ({x : E2 | 1 * x 0 + 0 * x 1 = 0} ∪ {x : E2 | 1 * x 0 + 0 * x 1 = 1} ∪
      {x : E2 | 0 * x 0 + 1 * x 1 = 0} ∪ {x : E2 | 0 * x 0 + 1 * x 1 = 1}) = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (volume_hyperplane_eq_zero 1 0 0 (by norm_num))
      (volume_hyperplane_eq_zero 1 0 1 (by norm_num)))
      (volume_hyperplane_eq_zero 0 1 0 (by norm_num)))
      (volume_hyperplane_eq_zero 0 1 1 (by norm_num))
  rw [hU]; exact measure_mono_null hdiff hnull

private lemma triMesh_hh_N (m J : ℕ) (hm : 0 < m) (hJ0 : 0 < J) (hJ : J ≤ 4) :
    (1 / (m : ℝ)) ≤ 3 * ((J * (2 * m * m) : ℕ) : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) : ℝ)) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpos : (0 : ℝ) < (J * (2 * m * m) : ℕ) := by positivity
  rw [show -(1 : ℝ) / ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  have hsq : Real.sqrt ((J * (2 * m * m) : ℕ) : ℝ) ≤ 3 * (m : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have hJ' : (J : ℝ) ≤ 4 := by exact_mod_cast hJ
      push_cast; nlinarith [sq_nonneg (m : ℝ)]⟩
  exact (div_le_div_iff₀ hm_r (Real.sqrt_pos.mpr hpos)).mpr (by linarith)

private lemma triMesh_hNe_h (m : ℕ) (hm : 0 < m) :
    ((2 * m * m : ℕ) : ℝ) * (1 / (m : ℝ)) ^ 2 ≤ 3 := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  push_cast; rw [show 2 * (m : ℝ) * m * (1 / (m : ℝ)) ^ 2 = 2 by field_simp [hm_r.ne']]; norm_num

private lemma triMesh_B3_error {m J p : ℕ} (hm : 0 < m) (hJ : 0 < J) (hJ_le : J ≤ 4)
    (C_M : ℝ) (hC_M : 0 ≤ C_M) (ξ : Fin (2 * m * m) → Quadrature.QuadratureRule 2 J)
    (hmaster : ∀ n g, ContDiffOn ℝ (p + 1) g (closure refTriangle) →
      |(ξ n).eval g - ∫ z in refTriangle, g z| ≤
        C_M * Quadrature.derivSupNormOn (closure refTriangle) (p + 1) g)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure (unitCubeOpen 2 : Set E2))) :
    |Quadrature.meshEval (triMeshElem m hm) ξ f - ∫ y in (unitCubeOpen 2 : Set E2), f y| ≤
      Quadrature.meshElementConst refTriangle p C_M (Real.sqrt 3) (1 / 2) (Real.sqrt 2) *
        3 ^ (p + 2) *
        (((J * (2 * m * m) : ℕ) : ℝ) ^ (-(((p + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)))) *
        Quadrature.derivSupNormOn (closure (unitCubeOpen 2 : Set E2)) (p + 1) f :=
  prop_appendixB3_uniform_error_bound (p := p) (C_M := C_M) (c_diam := Real.sqrt 2)
    (c_vol := 1 / 2) (κ := Real.sqrt 3) (c_num := 3) (by decide) hJ (by positivity)
    convex_refTriangle isBounded_refTriangle interior_refTriangle_nonempty measurableSet_refTriangle
    (isBounded_unitCubeOpen 2) (closure_unitCubeOpen_two ▸ convex_unitCubeClosed_two)
    (fun n ↦ closure_unitCubeOpen_two ▸ triMeshElem_region_subset_unitCubeClosed m hm n)
    (triMeshElem_aeDisjoint m hm) (triMeshElem_symmDiff_null m hm) hC_M (by positivity)
    (by positivity) (by positivity) (by norm_num) (triMeshElem_diam_le m hm)
    (fun n ↦ (triMeshElem_vol_toReal m hm n).le) (triMeshElem_condNumber_le m hm)
    (triMesh_hNe_h m hm) (triMesh_hh_N m J hm hJ hJ_le) hmaster hf

private lemma triMesh_B3_variance {m J p : ℕ} (hm : 0 < m) (hJ : 0 < J) (hJ_le : J ≤ 4)
    {μ : Measure (Quadrature.QuadratureRule 2 J)} [IsProbabilityMeasure μ]
    (hunb : Quadrature.IsUnbiasedRule μ refTriangle) (C_M : ℝ) (hC_M : 0 ≤ C_M)
    (hae_master : ∀ᵐ η ∂μ, ∀ g : E2 → ℝ, ContDiffOn ℝ (p + 1) g (closure refTriangle) →
      |η.eval g - ∫ z in refTriangle, g z| ≤
        C_M * Quadrature.derivSupNormOn (closure refTriangle) (p + 1) g)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ (p + 1) f (closure (unitCubeOpen 2 : Set E2))) :
    ProbabilityTheory.variance (fun η ↦ Quadrature.meshEval (triMeshElem m hm) η f)
        (Quadrature.meshSampleMeasure μ (2 * m * m)) ≤
      (Quadrature.meshElementConst refTriangle p C_M (Real.sqrt 3) (1 / 2) (Real.sqrt 2)) ^ 2 *
        3 ^ (2 + 2 * p + 3) *
        (((J * (2 * m * m) : ℕ) : ℝ) ^ (-1 - (((2 * p + 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)))) *
        (Quadrature.derivSupNormOn (closure (unitCubeOpen 2 : Set E2)) (p + 1) f) ^ 2 :=
  prop_appendixB3_variance_bound (p := p) (C_M := C_M) (c_diam := Real.sqrt 2) (c_vol := 1 / 2)
    (κ := Real.sqrt 3) (c_num := 3) (by decide) hJ (by positivity) hunb convex_refTriangle
    isBounded_refTriangle interior_refTriangle_nonempty (isBounded_unitCubeOpen 2)
    (closure_unitCubeOpen_two ▸ convex_unitCubeClosed_two)
    (fun n ↦ closure_unitCubeOpen_two ▸ triMeshElem_region_subset_unitCubeClosed m hm n) hC_M
    (by positivity) (by positivity) (by positivity) (by norm_num) (triMeshElem_diam_le m hm)
    (fun n ↦ (triMeshElem_vol_toReal m hm n).le) (triMeshElem_condNumber_le m hm)
    (triMesh_hNe_h m hm) (triMesh_hh_N m J hm hJ hJ_le) hae_master hf

/-- Global $O(N^{-1} |f|_{C^2})$ uniform error bound and $O(N^{-3} |f|_{C^2}^2)$ variance for
$P_1^{\mathrm{tri}}$ on the uniform $2 m^2$-element triangular mesh of $(0, 1)^2$
($N = 6 m^2$ points, `UnbiasedLossV9.tex:745`). -/
theorem p1Tri_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure (unitCubeOpen 2 : Set E2))) :
    (∀ x : Fin (2 * m * m) → E2, (∀ n, x n ∈ refTriangle) →
      |Quadrature.meshEval (triMeshElem m hm) (fun n ↦ p1TriRule (x n)) f -
          ∫ y in (unitCubeOpen 2 : Set E2), f y| ≤
        (81 : ℝ) * (((3 * (2 * m * m) : ℕ) : ℝ) ^ (-1 : ℝ)) *
          Quadrature.derivSupNormOn (closure (unitCubeOpen 2 : Set E2)) 2 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (triMeshElem m hm) ξ f)
        (Quadrature.meshSampleMeasure p1TriMeasure (2 * m * m)) ≤
      (19683 : ℝ) * (((3 * (2 * m * m) : ℕ) : ℝ) ^ (-3 : ℝ)) *
        (Quadrature.derivSupNormOn (closure (unitCubeOpen 2 : Set E2)) 2 f) ^ 2 := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hce : Quadrature.meshElementConst refTriangle 1 (9 * Real.sqrt 3 / 4) (Real.sqrt 3)
      (1 / 2) (Real.sqrt 2) = 3 := by
    rw [Quadrature.meshElementConst_def, volume_refTriangle_toReal, diam_refTriangle,
      show Real.sqrt 3 ^ (1 + 1) = 3 from sqrt3_sq,
      show Real.sqrt 2 ^ (1 + 1) = 2 from Real.sq_sqrt (by norm_num)]
    field_simp [hs3]; norm_num
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h := triMesh_B3_error hm (by decide) (by decide) (9 * Real.sqrt 3 / 4) (by positivity)
      (fun n ↦ p1TriRule (x n)) (fun n g hg ↦ by
        rw [closure_refTriangle]; exact p1Tri_master_error_bound (hx n) (closure_refTriangle ▸ hg))
      hf
    rwa [hce, show (3 : ℝ) * 3 ^ (1 + 2) = 81 by norm_num,
      show -(((1 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num] at h
  · have hclose : Topology.IsClosedEmbedding p1TriRule :=
      (show Function.LeftInverse (fun ξ : Quadrature.QuadratureRule 2 3 ↦ ξ.nodes 0) p1TriRule
        from fun _ ↦ by dsimp only; rw [p1TriRule_nodes]; rfl).isClosedEmbedding
        ((continuous_apply 0).comp Quadrature.QuadratureRule.continuous_nodes) continuous_p1TriRule
    have hae_img : ∀ᵐ ξ ∂p1TriMeasure, ξ ∈ p1TriRule '' refTriangle := by
      rw [p1TriMeasure_def]
      refine ae_mem_image_of_emb hclose.measurableEmbedding measurableSet_refTriangle ?_
      have hae_x := ae_cond_mem (μ := volume) measurableSet_refTriangle
      rwa [ae_iff] at hae_x
    have h := triMesh_B3_variance hm (by decide) (by decide) isUnbiasedRule_p1TriMeasure
      (9 * Real.sqrt 3 / 4) (by positivity) (hae_img.mono fun _ ⟨x, hx, hEq⟩ g hg ↦ by
        rw [← hEq, closure_refTriangle]
        exact p1Tri_master_error_bound hx (closure_refTriangle ▸ hg)) hf
    rwa [hce, show (3 : ℝ) ^ 2 * 3 ^ (2 + 2 * 1 + 3) = 19683 by norm_num,
      show -1 - (((2 * 1 + 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (-3 : ℝ) by norm_num] at h

/-- Global $O(N^{-3/2} |f|_{C^3})$ uniform error bound and $O(N^{-4} |f|_{C^3}^2)$ variance for
$P_2^{\mathrm{tri}}$ on the uniform $2 m^2$-element triangular mesh of $(0, 1)^2$
($N = 8 m^2$ points, `UnbiasedLossV9.tex:641,745`). -/
theorem p2Tri_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 3 f (closure (unitCubeOpen 2 : Set E2))) :
    (∀ x : Fin (2 * m * m) → E2, (∀ n, x n ∈ refTriangle) → (∀ n, x n ≠ 0) →
      |Quadrature.meshEval (triMeshElem m hm) (fun n ↦ p2TriRule (x n)) f -
          ∫ y in (unitCubeOpen 2 : Set E2), f y| ≤
        (27 * Real.sqrt 2 / 4 : ℝ) * (((4 * (2 * m * m) : ℕ) : ℝ) ^ (-3 / 2 : ℝ)) *
          Quadrature.derivSupNormOn (closure (unitCubeOpen 2 : Set E2)) 3 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (triMeshElem m hm) ξ f)
        (Quadrature.meshSampleMeasure p2TriMeasure (2 * m * m)) ≤
      (2187 / 8 : ℝ) * (((4 * (2 * m * m) : ℕ) : ℝ) ^ (-4 : ℝ)) *
        (Quadrature.derivSupNormOn (closure (unitCubeOpen 2 : Set E2)) 3 f) ^ 2 := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_3 : Real.sqrt 2 ^ (2 + 1) = 2 * Real.sqrt 2 := by
    rw [show (2 + 1 : ℕ) = 3 by rfl, pow_succ', Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hce : Quadrature.meshElementConst refTriangle 2 (Real.sqrt 3 / 16) (Real.sqrt 3)
      (1 / 2) (Real.sqrt 2) = Real.sqrt 2 / 12 := by
    rw [Quadrature.meshElementConst_def, volume_refTriangle_toReal, diam_refTriangle, sqrt3_pow3,
      hs2_3]
    field_simp [hs3]; ring
  refine ⟨fun x hx hx0 ↦ ?_, ?_⟩
  · have h := triMesh_B3_error hm (by decide) (by decide) (Real.sqrt 3 / 16) (by positivity)
      (fun n ↦ p2TriRule (x n)) (fun n g hg ↦ by
        rw [closure_refTriangle]
        exact p2Tri_master_error_bound (hx0 n) (hx n) (closure_refTriangle ▸ hg))
      hf
    rwa [hce, show (Real.sqrt 2 / 12) * 3 ^ (2 + 2) = 27 * Real.sqrt 2 / 4 by ring,
      show -(((2 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (-3 / 2 : ℝ) by norm_num] at h
  · have hS_meas : MeasurableSet (refTriangle ∩ ({0}ᶜ : Set E2)) :=
      measurableSet_refTriangle.inter (measurableSet_singleton 0).compl
    have hae_img : ∀ᵐ ξ ∂p2TriMeasure, ξ ∈ p2TriRule '' (refTriangle ∩ ({0}ᶜ : Set E2)) := by
      rw [p2TriMeasure_def]
      refine ae_mem_image_of_emb measurableEmbedding_p2TriRule hS_meas ?_
      rw [p2TriSampleMeasure_def, withDensity_apply _ hS_meas.compl]
      have hzero : volume ((refTriangle ∩ ({0}ᶜ : Set E2))ᶜ ∩ refTriangle) = 0 :=
        measure_mono_null (t := ({0} : Set E2))
          (fun x ⟨hc, htri⟩ ↦ by_contra fun hne ↦ hc ⟨htri, hne⟩) (by simp)
      rw [Measure.restrict_restrict hS_meas.compl, Measure.restrict_eq_zero.mpr hzero,
        lintegral_zero_measure]
    have h := triMesh_B3_variance hm (by decide) (by decide) isUnbiasedRule_p2TriMeasure
      (Real.sqrt 3 / 16) (by positivity) (hae_img.mono fun _ ⟨x, hx, hEq⟩ g hg ↦ by
        rw [← hEq, closure_refTriangle]
        exact p2Tri_master_error_bound hx.2 hx.1 (closure_refTriangle ▸ hg)) hf
    have hc2 : (Real.sqrt 2 / 12) ^ 2 * (3 : ℝ) ^ (2 + 2 * 2 + 3) = 2187 / 8 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rwa [hce, hc2, show -1 - (((2 * 2 + 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (-4 : ℝ) by norm_num] at h

end

end Papers.arxiv_2504_11976
