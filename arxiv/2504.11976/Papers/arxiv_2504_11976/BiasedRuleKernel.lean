module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976 (v3),
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.MonteCarlo
public import PaperLib.NumericalAnalysis.Quadrature.StochasticMesh

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 5 Biased Rule $P_1^b$, Exact Kernel $W_0$, Periodic Weight $W_h$, and $C^2$ Convergence

Formalizes the first half of Section 5 of Jamie M. Taylor and David Pardo, *Stochastic Quadrature
Rules for Solving PDEs using Neural Networks* (`arXiv:2504.11976v3`, lines 462–520):

1. **The biased two-point order-1 rule $P_1^b$**: `p1BiasedRule` on $[-1, 1]$ with independent
   nodes $x_1 \sim \mathcal{U}(0, 1)$ and $x_2 \sim \mathcal{U}(-1, 0)$, nonnegative weights,
   deterministic order-1 exactness (`isExactOrder_p1BiasedRule_one`), stochastic order 1, and
   uniform weight bound `w_j ≤ 2`.
2. **Exact expectation kernel $W_0$ (`biasKernel0`)**: $W_0(x) = 2 + 2|x|\ln(|x|/(1+|x|))$,
   continuity, evenness, strict anti-monotonicity on $[0, \infty)$, tight bounds
   $0 < 2 - 2\ln 2 \le W_0(x) \le 2$ on $[-1, 1]$, exact mean $\int_{-1}^1 W_0 = 2$, and the
   exact Fubini identity $\mathbb{E}[Q_M^b(f)] = \int_{-1}^1 f(x) W_0(x)\,\mathrm{d}x$.
3. **Uniform $N$-element mesh on $(0, 1)$ and periodic kernel $W_h$**:
   `periodicBiasKernel h x := biasKernel0 (2 * Int.fract (x / h) - 1)`, global expectation
   $\mathbb{E}[Q(f)] = \int_0^1 f(x) W_h(x)\,\mathrm{d}x$, discrepancy witness against the printed
   expression $W_0((x + 1)/(2h))$ at $h = 1/4, x = 0$, and deterministic $O(N^{-2} |f|_{C^2})$
   convergence for fixed $f \in C^2([0, 1])$.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff ENNReal

local notation3 "E^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Biased Order-1 Rule $P_1^b$ on $[-1, 1]$ -/

/-- Biased two-point order-1 rule $P_1^b$ on $[-1, 1]$ (`StochasticIntegrationFinal.tex:464-468`):
nodes $(x_1, x_2)$ and weights $(2 x_2 / (x_2 - x_1), -2 x_1 / (x_2 - x_1))$. -/
def p1BiasedRule (x1 x2 : ℝ) : Quadrature.QuadratureRule 1 2 :=
  ⟨![WithLp.toLp 2 ![x1], WithLp.toLp 2 ![x2]],
    ![2 * x2 / (x2 - x1), -(2 * x1) / (x2 - x1)]⟩

theorem p1BiasedRule_def (x1 x2 : ℝ) :
    p1BiasedRule x1 x2 =
      ⟨![WithLp.toLp 2 ![x1], WithLp.toLp 2 ![x2]],
        ![2 * x2 / (x2 - x1), -(2 * x1) / (x2 - x1)]⟩ := by rfl

@[simp, grind =] theorem p1BiasedRule_eval (x1 x2 : ℝ) (f : E^1 → ℝ) :
    (p1BiasedRule x1 x2).eval f =
      (2 * x2 / (x2 - x1)) * f (WithLp.toLp 2 ![x1]) +
        (-(2 * x1) / (x2 - x1)) * f (WithLp.toLp 2 ![x2]) := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_two]; rfl

@[fun_prop] theorem measurable_p1BiasedRule :
    Measurable (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) := by
  refine Quadrature.QuadratureRule.measurable_mk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · fin_cases j
    · exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ by fin_cases k; exact measurable_fst)
    · exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ by fin_cases k; exact measurable_snd)
  · fin_cases j
    · exact (measurable_const.mul measurable_snd).div (measurable_snd.sub measurable_fst)
    · exact (measurable_const.mul measurable_fst).neg.div (measurable_snd.sub measurable_fst)

private lemma measurableEmbedding_p1BiasedRule :
    MeasurableEmbedding (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) := by
  let invP : Quadrature.QuadratureRule 1 2 → ℝ × ℝ :=
    fun ξ ↦ ((ξ.nodes 0) 0, (ξ.nodes 1) 0)
  have hinvP : Measurable invP :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_pi_apply 0)).comp
      Quadrature.QuadratureRule.measurable_nodes).prodMk
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
        (measurable_pi_apply 1)).comp Quadrature.QuadratureRule.measurable_nodes)
  refine ⟨fun p q h ↦ by simpa [invP, p1BiasedRule] using congrArg invP h,
    measurable_p1BiasedRule, fun s hs ↦ ?_⟩
  have heq : (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) '' s =
      ((fun ξ ↦ (p1BiasedRule (invP ξ).1 (invP ξ).2, ξ)) ⁻¹' Set.diagonal _) ∩
        (invP ⁻¹' s) := by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff]
    exact ⟨fun ⟨p, hp, hξ⟩ ↦ ⟨by rw [← hξ]; rfl, by rw [← hξ]; simpa [invP, p1BiasedRule] using hp⟩,
      fun ⟨h1, h2⟩ ↦ ⟨invP ξ, h2, h1⟩⟩
  rw [heq]
  exact (isClosed_diagonal.measurableSet.preimage
    ((measurable_p1BiasedRule.comp hinvP).prodMk measurable_id)).inter (hs.preimage hinvP)

theorem hasNonnegWeights_p1BiasedRule {x1 x2 : ℝ} (hx1 : x1 ∈ Set.Ioo (0 : ℝ) 1)
    (hx2 : x2 ∈ Set.Ioo (-1 : ℝ) 0) : (p1BiasedRule x1 x2).HasNonnegWeights := by
  intro j
  have hden : x2 - x1 < 0 := by linarith [hx1.1, hx2.2]
  fin_cases j
  · exact div_nonneg_of_nonpos (by linarith [hx2.2]) hden.le
  · exact div_nonneg_of_nonpos (by linarith [hx1.1]) hden.le

theorem weights_le_two_p1BiasedRule {x1 x2 : ℝ} (hx1 : x1 ∈ Set.Ioo (0 : ℝ) 1)
    (hx2 : x2 ∈ Set.Ioo (-1 : ℝ) 0) (j : Fin 2) : (p1BiasedRule x1 x2).weights j ≤ 2 := by
  have hden : 0 < x1 - x2 := by linarith [hx1.1, hx2.2]
  have hne1 : x2 - x1 ≠ 0 := by linarith
  have hne2 : x1 - x2 ≠ 0 := hden.ne'
  fin_cases j
  · dsimp [p1BiasedRule]
    rw [show 2 * x2 / (x2 - x1) = 2 * (-x2) / (x1 - x2) by field_simp [hne1, hne2]; ring]
    exact (div_le_iff₀ hden).mpr (by linarith [hx1.1])
  · dsimp [p1BiasedRule]
    rw [show -(2 * x1) / (x2 - x1) = 2 * x1 / (x1 - x2) by field_simp [hne1, hne2]; ring]
    exact (div_le_iff₀ hden).mpr (by linarith [hx2.2])

theorem supportedIn_p1BiasedRule {x1 x2 : ℝ} (hx1 : x1 ∈ Set.Ioo (0 : ℝ) 1)
    (hx2 : x2 ∈ Set.Ioo (-1 : ℝ) 0) :
    (p1BiasedRule x1 x2).SupportedIn (Quadrature.symmCube 1) := by
  intro j i; fin_cases i
  fin_cases j <;> dsimp [p1BiasedRule]
  · exact ⟨by linarith [hx1.1], hx1.2.le⟩
  · exact ⟨hx2.1.le, by linarith [hx2.2]⟩

private noncomputable def symmCube1EquivReal : E^1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma symmCube1EquivReal_symm_apply (t : ℝ) :
    symmCube1EquivReal.symm t = WithLp.toLp 2 ![t] := by
  ext i; fin_cases i; simp [symmCube1EquivReal]

private lemma measurePreserving_symmCube1EquivReal :
    MeasurePreserving symmCube1EquivReal volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma symmCube1EquivReal_preimage_symmCube :
    symmCube1EquivReal.symm ⁻¹' Quadrature.symmCube 1 = Set.Icc (-1 : ℝ) 1 := by
  ext t
  simp only [Set.mem_preimage, Quadrature.mem_symmCube_iff, Set.mem_Icc,
    symmCube1EquivReal_symm_apply]
  exact ⟨fun h ↦ by simpa using h 0, fun h i ↦ by fin_cases i; simpa using h⟩

private lemma setIntegral_symmCube1_linear (c0 c1 : ℝ) :
    ∫ y in Quadrature.symmCube 1, (c0 + c1 * y 0) = 2 * c0 := by
  rw [← (measurePreserving_symmCube1EquivReal.symm symmCube1EquivReal).setIntegral_preimage_emb
    symmCube1EquivReal.symm.measurableEmbedding (fun y : E^1 ↦ c0 + c1 * y 0)
    (Quadrature.symmCube 1), symmCube1EquivReal_preimage_symmCube]
  simp_rw [symmCube1EquivReal_symm_apply, Matrix.cons_val_fin_one]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ c0 * x + c1 * (x ^ 2 / 2))
      (f' := fun x : ℝ ↦ c0 + c1 * x)
      (fun x _ ↦ (((hasDerivAt_id x).const_mul c0).add
        (((hasDerivAt_pow 2 x).div_const 2).const_mul c1) |>.congr_deriv
        (by dsimp; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  ring

/-- Deterministic order-1 exactness of `p1BiasedRule x1 x2` on $[-1, 1]$ for all $x_1 \ne x_2$. -/
theorem isExactOrder_p1BiasedRule_one {x1 x2 : ℝ} (hne : x1 ≠ x2) :
    (p1BiasedRule x1 x2).IsExactOrder (Quadrature.symmCube 1) 1 := by
  intro P hP
  let c0 : ℝ := P.coeff 0
  let c1 : ℝ := P.coeff (Finsupp.single 0 1)
  have hP_eq : Quadrature.evalMvPoly P = fun y : E^1 ↦ c0 + c1 * y 0 := by
    ext y; rw [Quadrature.evalMvPoly_def, P.as_sum, map_sum]
    have hsupp : P.support ⊆ {0, Finsupp.single 0 1} := by
      intro s hs
      have h0_le : s 0 ≤ 1 := by
        have hd1 : s.sum (fun _ e ↦ e) ≤ 1 := (Finset.le_sup hs).trans hP
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hd1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0_le with h0 | h1
      · exact Finset.mem_insert.mpr (Or.inl (Finsupp.ext fun i ↦ by fin_cases i; exact h0))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (Finsupp.ext fun i ↦ by fin_cases i; simp [h1])))
    rw [Finset.sum_subset hsupp (fun s _ hs ↦ by simp [MvPolynomial.notMem_support_iff.mp hs])]
    have hne01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    rw [Finset.sum_pair hne01]; simp [c0, c1, MvPolynomial.eval_monomial]
  rw [hP_eq, p1BiasedRule_eval, setIntegral_symmCube1_linear]
  simp only [Matrix.cons_val_fin_one]
  have hden : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hden]; ring

/-- Independent uniform product sampling measure on $(0, 1) \times (-1, 0)$ for $P_1^b$. -/
def p1BiasedSampleMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0))

theorem p1BiasedSampleMeasure_def :
    p1BiasedSampleMeasure =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-1 : ℝ) 0)) := by rfl

instance instIsProbabilityMeasureP1BiasedSampleMeasure :
    IsProbabilityMeasure p1BiasedSampleMeasure := by
  have h1 : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have h2 : IsProbabilityMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  rw [p1BiasedSampleMeasure_def]; infer_instance

/-- Induced probability measure on `QuadratureRule 1 2` for $P_1^b$. -/
def p1BiasedMeasure : Measure (Quadrature.QuadratureRule 1 2) :=
  p1BiasedSampleMeasure.map (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2)

theorem p1BiasedMeasure_def :
    p1BiasedMeasure = p1BiasedSampleMeasure.map (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) := by rfl

instance instIsProbabilityMeasureP1BiasedMeasure : IsProbabilityMeasure p1BiasedMeasure :=
  ⟨by rw [p1BiasedMeasure_def, Measure.map_apply measurable_p1BiasedRule MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private lemma ae_p1BiasedSampleMeasure_mem_prod :
    ∀ᵐ p : ℝ × ℝ ∂p1BiasedSampleMeasure, p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0 := by
  rw [ae_iff, p1BiasedSampleMeasure_def]
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have h1 : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have h2 : IsProbabilityMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hprod : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioo (-1 : ℝ) 0))) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0) = 1 := by
    rw [Measure.prod_prod]; simp [Real.volume_Ioo]
  rw [show {a : ℝ × ℝ | a ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0} =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0)ᶜ from rfl,
    measure_compl hmeas (measure_ne_top _ _), measure_univ, hprod, tsub_self]

/-- Stochastic order 1 of `p1BiasedMeasure` on $[-1, 1]$. -/
theorem isStochasticOrder_p1BiasedMeasure :
    Quadrature.IsStochasticOrder p1BiasedMeasure (Quadrature.symmCube 1) 1 := by
  rw [Quadrature.isStochasticOrder_iff, p1BiasedMeasure_def]
  have he : ∀ᵐ ξ ∂(p1BiasedSampleMeasure.map (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2)),
      ξ ∈ (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0) := by
    have hmeas : MeasurableSet ((fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) ''
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0)) :=
      measurableEmbedding_p1BiasedRule.measurableSet_image.mpr
        (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [ae_iff]
    change (p1BiasedSampleMeasure.map (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2))
      ((fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) ''
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0))ᶜ = 0
    rw [Measure.map_apply measurable_p1BiasedRule hmeas.compl]
    have hpre : (fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) ⁻¹'
        ((fun p : ℝ × ℝ ↦ p1BiasedRule p.1 p.2) '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0))ᶜ =
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 0)ᶜ := by
      ext p; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
      exact not_congr ⟨fun ⟨q, hq, hqp⟩ ↦ measurableEmbedding_p1BiasedRule.injective hqp ▸ hq,
        fun hp ↦ ⟨p, hp, rfl⟩⟩
    rw [hpre]
    exact ae_iff.mp ae_p1BiasedSampleMeasure_mem_prod
  filter_upwards [he] with _ ⟨p, hp, hEq⟩
  exact hEq ▸ isExactOrder_p1BiasedRule_one (by linarith [hp.1.1, hp.2.2])

/-! ### 2. Exact Bias Kernel $W_0$ and Fubini Expectation Identity -/

/-- Exact Section 5 bias kernel (`StochasticIntegrationFinal.tex:474`):
$W_0(x) = 2 + 2|x|\ln(|x|/(1+|x|))$ (with value $2$ at $x = 0$). -/
def biasKernel0 (x : ℝ) : ℝ := 2 + 2 * |x| * Real.log (|x| / (1 + |x|))

theorem biasKernel0_def (x : ℝ) :
    biasKernel0 x = 2 + 2 * |x| * Real.log (|x| / (1 + |x|)) := by rfl

@[simp] theorem biasKernel0_zero : biasKernel0 0 = 2 := by simp [biasKernel0_def]

@[simp] theorem biasKernel0_one : biasKernel0 1 = 2 - 2 * Real.log 2 := by
  rw [biasKernel0_def, abs_one, show (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

@[simp] theorem biasKernel0_neg (x : ℝ) : biasKernel0 (-x) = biasKernel0 x := by
  simp [biasKernel0_def, abs_neg]

/-- `biasKernel0` is continuous on all of $\mathbb{R}$. -/
@[fun_prop] theorem continuous_biasKernel0 : Continuous biasKernel0 := by
  have heq : biasKernel0 = fun x : ℝ ↦
      2 + 2 * (|x| * Real.log |x| - |x| * Real.log (1 + |x|)) := by
    ext x; rw [biasKernel0_def]
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div (abs_ne_zero.mpr hx) (by positivity)]; ring
  rw [heq]
  have hc1 : Continuous fun x : ℝ ↦ |x| * Real.log |x| :=
    Real.continuous_mul_log.comp continuous_abs
  have hc2 : Continuous fun x : ℝ ↦ |x| * Real.log (1 + |x|) :=
    continuous_abs.mul ((continuous_const.add continuous_abs).log fun x ↦ by
      have : (0 : ℝ) ≤ |x| := abs_nonneg x
      change 1 + |x| ≠ 0
      linarith)
  exact continuous_const.add (continuous_const.mul (hc1.sub hc2))

/-- On $[0, \infty)$, `biasKernel0` is strictly decreasing (`StrictAntiOn`). -/
theorem strictAntiOn_biasKernel0_nonneg : StrictAntiOn biasKernel0 (Set.Ici (0 : ℝ)) := by
  let g : ℝ → ℝ := fun t ↦ 2 + 2 * t * Real.log (t / (1 + t))
  have hg_eq : ∀ t : ℝ, 0 ≤ t → biasKernel0 t = g t := fun t ht ↦ by
    simp [biasKernel0_def, g, abs_of_nonneg ht]
  have hg_anti_Ioi : StrictAntiOn g (Set.Ioi (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ fun t ht ↦ ?_
    · exact (continuous_biasKernel0.continuousOn.mono Set.Ioi_subset_Ici_self).congr
        fun t ht ↦ (hg_eq t ht.le).symm
    · have ht_pos : 0 < t := by simpa [interior_Ioi] using ht
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t := by
        have hden_ne : (1 : ℝ) + t ≠ 0 := by linarith
        refine ((hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1)
          (by simpa using hden_ne)).congr_deriv ?_
        dsimp; field_simp [hden_ne]; ring
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / (1 + s))) (1 / (t * (1 + t))) t := by
        refine (hdiv.log (div_pos ht_pos (by linarith)).ne').congr_deriv ?_
        have htn : t ≠ 0 := ht_pos.ne'
        have h1tn : 1 + t ≠ 0 := by linarith
        field_simp [htn, h1tn]
      have hg_deriv : HasDerivAt g (2 * Real.log (t / (1 + t)) + 2 / (1 + t)) t := by
        refine ((hasDerivAt_const t 2).add
          (((hasDerivAt_id t).const_mul 2).mul hlog)).congr_deriv ?_
        have htn : t ≠ 0 := ht_pos.ne'
        have h1tn : 1 + t ≠ 0 := by linarith
        dsimp; field_simp [htn, h1tn]; ring
      rw [hg_deriv.deriv]
      have hlt_one : t / (1 + t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos ht_pos (by linarith)) hlt_one.ne
      have hsub_eq : t / (1 + t) - 1 = -(1 / (1 + t)) := by
        have h1tn : 1 + t ≠ 0 := by linarith
        field_simp [h1tn]; ring
      rw [hsub_eq] at hlog_lt
      rw [show (2 : ℝ) / (1 + t) = 2 * (1 / (1 + t)) by ring]
      linarith
  intro a ha b hb hab
  rw [hg_eq a ha, hg_eq b hb]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hlog_neg : Real.log (b / (1 + b)) < 0 :=
      Real.log_neg (div_pos hab (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    have hgt : g b < 2 := by
      change 2 + 2 * b * Real.log (b / (1 + b)) < 2
      nlinarith
    have h0 : g 0 = 2 := by simp [g]
    linarith
  · exact hg_anti_Ioi ha_pos (ha_pos.trans hab) hab

/-- Tight bounds $0 < 2 - 2\ln 2 \le W_0(x) \le 2$ for every $x \in [-1, 1]$. -/
theorem biasKernel0_bounds {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 2 - 2 * Real.log 2 ∧ 2 - 2 * Real.log 2 ≤ biasKernel0 x ∧ biasKernel0 x ≤ 2 := by
  have hpos : 0 < 2 - 2 * Real.log 2 := by linarith [Real.log_two_lt_d9]
  have habs_le : |x| ≤ 1 := abs_le.mpr hx
  have h1 : 2 - 2 * Real.log 2 ≤ biasKernel0 |x| := by
    rw [← biasKernel0_one]
    rcases eq_or_lt_of_le habs_le with h | h
    · rw [h]
    · exact (strictAntiOn_biasKernel0_nonneg (abs_nonneg x) zero_le_one h).le
  have h2 : biasKernel0 |x| ≤ 2 := by
    rw [← biasKernel0_zero]
    rcases eq_or_lt_of_le (abs_nonneg x) with h | h
    · rw [← h]
    · exact (strictAntiOn_biasKernel0_nonneg le_rfl (abs_nonneg x) h).le
  have heq : biasKernel0 |x| = biasKernel0 x := by simp [biasKernel0_def]
  exact ⟨hpos, heq ▸ h1, heq ▸ h2⟩

private lemma integral_weight1_biasKernel0 {x1 : ℝ} (hx1 : 0 < x1) :
    ∫ x2 in Set.Ioo (-1 : ℝ) 0, 2 * x2 / (x2 - x1) = biasKernel0 x1 := by
  let F : ℝ → ℝ := fun y ↦ 2 * y + 2 * x1 * Real.log (x1 - y)
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 0,
      HasDerivAt F (2 * y / (y - x1)) y := fun y hy ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
    have hpos : 0 < x1 - y := by linarith [hy.2]
    have hne : y - x1 ≠ 0 := by linarith
    refine (((hasDerivAt_id y).const_mul 2).add
      ((((hasDerivAt_const y x1).sub (hasDerivAt_id y)).log hpos.ne').const_mul
        (2 * x1))).congr_deriv ?_
    dsimp; field_simp [hne, hpos.ne']; ring
  have hcont : ContinuousOn (fun y : ℝ ↦ 2 * y / (y - x1)) (Set.uIcc (-1) 0) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact continuousOn_of_forall_continuousAt fun y hy ↦
      (continuous_const.mul continuous_id).continuousAt.div
        (continuous_id.sub continuous_const).continuousAt (by linarith [hy.2])
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  rw [biasKernel0_def, abs_of_pos hx1, Real.log_div hx1.ne' (by linarith)]
  ring_nf

private lemma integral_weight2_biasKernel0 {x2 : ℝ} (hx2 : x2 < 0) :
    ∫ x1 in Set.Ioo (0 : ℝ) 1, -(2 * x1) / (x2 - x1) = biasKernel0 x2 := by
  let F : ℝ → ℝ := fun x ↦ 2 * x + 2 * x2 * Real.log (x - x2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (-(2 * x) / (x2 - x)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 0 < x - x2 := by linarith [hx.1]
    have hne : x2 - x ≠ 0 := by linarith
    refine (((hasDerivAt_id x).const_mul 2).add
      ((((hasDerivAt_id x).sub (hasDerivAt_const x x2)).log hpos.ne').const_mul
        (2 * x2))).congr_deriv ?_
    dsimp; field_simp [hne, hpos.ne']; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ -(2 * x) / (x2 - x)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_forall_continuousAt fun x hx ↦
      (continuous_const.mul continuous_id).neg.continuousAt.div
        (continuous_const.sub continuous_id).continuousAt (by linarith [hx.1])
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  rw [biasKernel0_def, abs_of_neg hx2,
    Real.log_div (by linarith : -x2 ≠ 0) (by linarith : 1 + -x2 ≠ 0)]
  ring_nf

private lemma icc_negOne_one_ae_eq_union :
    Set.Icc (-1 : ℝ) 1 =ᵐ[volume] Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 := by
  have hsub : Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.union_subset (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hdiff : (Set.Icc (-1 : ℝ) 1 \ (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1)) ⊆
      {-1, 0, 1} := fun t ht ↦ by
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_Ioo, not_or, not_and, not_lt,
      Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    by_cases h1 : t = -1
    · exact Or.inl h1
    · by_cases h2 : t = 1
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (le_antisymm
          (not_lt.mp fun h0 ↦ not_le.mpr (lt_of_le_of_ne ht.1.2 h2) (ht.2.2 h0))
          (ht.2.1 (lt_of_le_of_ne ht.1.1 (Ne.symm h1)))))
  exact ae_eq_set.mpr ⟨measure_mono_null hdiff ((Set.toFinite _).measure_zero volume),
    by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩

private lemma integrableOn_symmCube1_iff (g : E^1 → ℝ) :
    IntegrableOn g (Quadrature.symmCube 1) volume ↔
      IntegrableOn (fun t : ℝ ↦ g (WithLp.toLp 2 ![t])) (Set.Ioo (0 : ℝ) 1) volume ∧
        IntegrableOn (fun t : ℝ ↦ g (WithLp.toLp 2 ![t])) (Set.Ioo (-1 : ℝ) 0) volume := by
  have hIcc : IntegrableOn g (Quadrature.symmCube 1) volume ↔
      IntegrableOn (fun t ↦ g (WithLp.toLp 2 ![t])) (Set.Icc (-1 : ℝ) 1) volume := by
    have hcomp := (measurePreserving_symmCube1EquivReal.symm
      symmCube1EquivReal).integrableOn_comp_preimage
      symmCube1EquivReal.symm.measurableEmbedding (s := Quadrature.symmCube 1) (f := g)
    rw [symmCube1EquivReal_preimage_symmCube] at hcomp
    have heq : g ∘ symmCube1EquivReal.symm = fun t ↦ g (WithLp.toLp 2 ![t]) :=
      funext fun t ↦ congrArg g (symmCube1EquivReal_symm_apply t)
    rw [heq] at hcomp; exact hcomp.symm
  rw [hIcc]
  refine ⟨fun h ↦ ⟨
    h.mono_set (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl)),
    h.mono_set (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))⟩,
    fun ⟨hpos, hneg⟩ ↦ ?_⟩
  exact (IntegrableOn.congr_set_ae (hneg.union hpos) icc_negOne_one_ae_eq_union)

private lemma setIntegral_symmCube1_split (g : E^1 → ℝ)
    (hg : IntegrableOn g (Quadrature.symmCube 1) volume) :
    ∫ y in Quadrature.symmCube 1, g y =
      (∫ t in Set.Ioo (0 : ℝ) 1, g (WithLp.toLp 2 ![t])) +
        ∫ t in Set.Ioo (-1 : ℝ) 0, g (WithLp.toLp 2 ![t]) := by
  have ⟨hg_pos, hg_neg⟩ := (integrableOn_symmCube1_iff g).mp hg
  rw [← (measurePreserving_symmCube1EquivReal.symm symmCube1EquivReal).setIntegral_preimage_emb
    symmCube1EquivReal.symm.measurableEmbedding g (Quadrature.symmCube 1),
    symmCube1EquivReal_preimage_symmCube, setIntegral_congr_set icc_negOne_one_ae_eq_union]
  simp_rw [symmCube1EquivReal_symm_apply]
  rw [setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1])
    measurableSet_Ioo hg_neg hg_pos, add_comm]

/-- **Exact expectation formula for $P_1^b$ (`StochasticIntegrationFinal.tex:470-476`)**:
for every integrable $f$ on $[-1, 1]$,
$\mathbb{E}[Q_M^b(f)] = \int_{-1}^1 f(x) W_0(x)\,\mathrm{d}x$. -/
theorem integral_p1BiasedMeasure_eval {f : E^1 → ℝ}
    (hf : IntegrableOn f (Quadrature.symmCube 1) volume) :
    Integrable (fun ξ : Quadrature.QuadratureRule 1 2 ↦ ξ.eval f) p1BiasedMeasure ∧
      ∫ ξ, ξ.eval f ∂p1BiasedMeasure = ∫ y in Quadrature.symmCube 1, f y * biasKernel0 (y 0) := by
  have ⟨hf_pos, hf_neg⟩ := (integrableOn_symmCube1_iff f).mp hf
  let μ1 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ2 : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 0)
  have h1 : IsProbabilityMeasure μ1 := ⟨by simp [μ1, Real.volume_Ioo]⟩
  have h2 : IsProbabilityMeasure μ2 := ⟨by simp [μ2, Real.volume_Ioo]⟩
  have hf_pos' : Integrable (fun t : ℝ ↦ f (WithLp.toLp 2 ![t])) μ1 := hf_pos
  have hf_neg' : Integrable (fun t : ℝ ↦ f (WithLp.toLp 2 ![t])) μ2 := hf_neg
  have hmp_fst : MeasurePreserving Prod.fst (μ1.prod μ2) μ1 :=
    ⟨measurable_fst, by simp⟩
  have hmp_snd : MeasurePreserving Prod.snd (μ1.prod μ2) μ2 :=
    ⟨measurable_snd, by simp⟩
  let g1 : ℝ × ℝ → ℝ := fun p ↦ (2 * p.2 / (p.2 - p.1)) * f (WithLp.toLp 2 ![p.1])
  let g2 : ℝ × ℝ → ℝ := fun p ↦ (-(2 * p.1) / (p.2 - p.1)) * f (WithLp.toLp 2 ![p.2])
  have hw1_meas : Measurable (fun p : ℝ × ℝ ↦ 2 * p.2 / (p.2 - p.1)) :=
    (measurable_const.mul measurable_snd).div (measurable_snd.sub measurable_fst)
  have hw2_meas : Measurable (fun p : ℝ × ℝ ↦ -(2 * p.1) / (p.2 - p.1)) :=
    (measurable_const.mul measurable_fst).neg.div (measurable_snd.sub measurable_fst)
  have hg1_aesm : AEStronglyMeasurable g1 p1BiasedSampleMeasure :=
    hw1_meas.aestronglyMeasurable.mul
      (hf_pos'.aestronglyMeasurable.comp_measurePreserving hmp_fst)
  have hg2_aesm : AEStronglyMeasurable g2 p1BiasedSampleMeasure :=
    hw2_meas.aestronglyMeasurable.mul
      (hf_neg'.aestronglyMeasurable.comp_measurePreserving hmp_snd)
  have hg1_int : Integrable g1 p1BiasedSampleMeasure := by
    have hmaj0 : Integrable (fun x : ℝ ↦ 2 * ‖f (WithLp.toLp 2 ![x])‖) μ1 :=
      hf_pos'.norm.const_mul 2
    have hmaj : Integrable (fun p : ℝ × ℝ ↦ 2 * ‖f (WithLp.toLp 2 ![p.1])‖)
        p1BiasedSampleMeasure := by
      have hmap : Measure.map Prod.fst p1BiasedSampleMeasure = μ1 := hmp_fst.map_eq
      exact (integrable_map_measure (hmap ▸ hmaj0.aestronglyMeasurable)
        measurable_fst.aemeasurable).mp (hmap ▸ hmaj0)
    refine hmaj.mono' hg1_aesm ?_
    filter_upwards [ae_p1BiasedSampleMeasure_mem_prod] with p hp
    have hw_nn := hasNonnegWeights_p1BiasedRule hp.1 hp.2 (0 : Fin 2)
    have hw_le := weights_le_two_p1BiasedRule hp.1 hp.2 (0 : Fin 2)
    dsimp [p1BiasedRule] at hw_nn hw_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
  have hg2_int : Integrable g2 p1BiasedSampleMeasure := by
    have hmaj0 : Integrable (fun x : ℝ ↦ 2 * ‖f (WithLp.toLp 2 ![x])‖) μ2 :=
      hf_neg'.norm.const_mul 2
    have hmaj : Integrable (fun p : ℝ × ℝ ↦ 2 * ‖f (WithLp.toLp 2 ![p.2])‖)
        p1BiasedSampleMeasure := by
      have hmap : Measure.map Prod.snd p1BiasedSampleMeasure = μ2 := hmp_snd.map_eq
      exact (integrable_map_measure (hmap ▸ hmaj0.aestronglyMeasurable)
        measurable_snd.aemeasurable).mp (hmap ▸ hmaj0)
    refine hmaj.mono' hg2_aesm ?_
    filter_upwards [ae_p1BiasedSampleMeasure_mem_prod] with p hp
    have hw_nn := hasNonnegWeights_p1BiasedRule hp.1 hp.2 (1 : Fin 2)
    have hw_le := weights_le_two_p1BiasedRule hp.1 hp.2 (1 : Fin 2)
    dsimp [p1BiasedRule] at hw_nn hw_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
  have hcomp_eq : (fun p : ℝ × ℝ ↦ (p1BiasedRule p.1 p.2).eval f) = fun p ↦ g1 p + g2 p :=
    funext fun p ↦ p1BiasedRule_eval p.1 p.2 f
  have hsum_int : Integrable (fun p : ℝ × ℝ ↦ (p1BiasedRule p.1 p.2).eval f)
      p1BiasedSampleMeasure := by
    rw [hcomp_eq]; exact hg1_int.add hg2_int
  refine ⟨(measurableEmbedding_p1BiasedRule.integrable_map_iff).mpr hsum_int, ?_⟩
  rw [p1BiasedMeasure_def, measurableEmbedding_p1BiasedRule.integral_map, hcomp_eq,
    integral_add hg1_int hg2_int]
  have hI1 : ∫ p, g1 p ∂p1BiasedSampleMeasure =
      ∫ x1 in Set.Ioo (0 : ℝ) 1, f (WithLp.toLp 2 ![x1]) * biasKernel0 x1 := by
    rw [p1BiasedSampleMeasure_def, MeasureTheory.integral_prod _ hg1_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun x1 hx1 ↦ ?_
    change (∫ x2 in Set.Ioo (-1 : ℝ) 0,
        (2 * x2 / (x2 - x1)) * f (WithLp.toLp 2 ![x1])) = _
    rw [integral_mul_const, integral_weight1_biasKernel0 hx1.1, mul_comm]
  have hI2 : ∫ p, g2 p ∂p1BiasedSampleMeasure =
      ∫ x2 in Set.Ioo (-1 : ℝ) 0, f (WithLp.toLp 2 ![x2]) * biasKernel0 x2 := by
    rw [p1BiasedSampleMeasure_def, MeasureTheory.integral_prod_symm _ hg2_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun x2 hx2 ↦ ?_
    change (∫ x1 in Set.Ioo (0 : ℝ) 1,
        (-(2 * x1) / (x2 - x1)) * f (WithLp.toLp 2 ![x2])) = _
    rw [integral_mul_const, integral_weight2_biasKernel0 hx2.2, mul_comm]
  have hfw_int : IntegrableOn (fun y : E^1 ↦ f y * biasKernel0 (y 0))
      (Quadrature.symmCube 1) volume := by
    refine (hf.norm.const_mul (2 : ℝ)).mono' ?_ ?_
    · exact hf.aestronglyMeasurable.mul
        ((continuous_biasKernel0.comp (EuclideanSpace.proj 0).continuous).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem (Quadrature.measurableSet_symmCube 1)] with y hy
      obtain ⟨_, _, hhi⟩ := biasKernel0_bounds (hy 0)
      have hpos : 0 ≤ biasKernel0 (y 0) := by linarith [Real.log_two_lt_d9]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, ← Real.norm_eq_abs, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hhi (norm_nonneg _)
  have hsplit := setIntegral_symmCube1_split (fun y : E^1 ↦ f y * biasKernel0 (y 0)) hfw_int
  simp only [Matrix.cons_val_fin_one] at hsplit
  rw [hI1, hI2, ← hsplit]

/-- Exact Lebesgue integral $\int_{-1}^1 W_0(x)\,\mathrm{d}x = 2$ (mean value $1$). -/
@[simp] theorem setIntegral_biasKernel0 :
    ∫ y in Quadrature.symmCube 1, biasKernel0 (y 0) = 2 := by
  have h1 := (integral_p1BiasedMeasure_eval
    (integrableOn_const (C := (1 : ℝ)) (by simp [Quadrature.volume_symmCube]))).2
  have heval1 : ∀ᵐ p : ℝ × ℝ ∂p1BiasedSampleMeasure, (p1BiasedRule p.1 p.2).eval (fun _ ↦ 1) = 2 :=
    ae_p1BiasedSampleMeasure_mem_prod.mono fun p hp ↦ by
      rw [p1BiasedRule_eval]
      have hden : p.2 - p.1 ≠ 0 := by linarith [hp.1.1, hp.2.2]
      field_simp [hden]; ring
  have heq : (∫ ξ, ξ.eval (fun _ ↦ (1 : ℝ)) ∂p1BiasedMeasure) = 2 := by
    rw [p1BiasedMeasure_def, measurableEmbedding_p1BiasedRule.integral_map,
      integral_congr_ae heval1, integral_const, probReal_univ, one_smul]
  simpa using h1.symm.trans heq

/-! ### 3. Uniform $N$-Element Mesh, Periodic Kernel $W_h$, Discrepancy, and $C^2$ Bound -/

private noncomputable def unitIntervalScaleCLE (N : ℕ) (hN : 0 < N) : E^1 ≃L[ℝ] E^1 :=
  let s : ℝ := 1 / (2 * (N : ℝ))
  have hs : 0 < s := by have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  ContinuousLinearEquiv.equivOfInverse
    (s • ContinuousLinearMap.id ℝ (E^1)) (s⁻¹ • ContinuousLinearMap.id ℝ (E^1))
    (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul])
    (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul])

private lemma unitIntervalScaleCLE_apply (N : ℕ) (hN : 0 < N) (x : E^1) :
    unitIntervalScaleCLE N hN x = (1 / (2 * (N : ℝ))) • x := rfl

private lemma unitIntervalScaleCLE_symm_apply (N : ℕ) (hN : 0 < N) (x : E^1) :
    (unitIntervalScaleCLE N hN).symm x = (1 / (2 * (N : ℝ)))⁻¹ • x := rfl

private lemma det_unitIntervalScaleCLE (N : ℕ) (hN : 0 < N) :
    LinearMap.det (unitIntervalScaleCLE N hN).toLinearMap = 1 / (2 * (N : ℝ)) := by
  rw [show (unitIntervalScaleCLE N hN).toLinearMap =
    (1 / (2 * (N : ℝ))) • (LinearMap.id : E^1 →ₗ[ℝ] E^1) by
    ext x i; simp [unitIntervalScaleCLE_apply]]
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]

/-- Uniform $N$-element partition of $(0, 1)$ sending $[-1, 1]$ onto $[n/N, (n+1)/N]$. -/
def unitIntervalElem {N : ℕ} (n : Fin N) : Quadrature.AffineElement 1 :=
  let hN : 0 < N := Nat.pos_of_ne_zero (Fin.pos n).ne'
  { linear := unitIntervalScaleCLE N hN
    shift := WithLp.toLp 2 ![(2 * (n : ℝ) + 1) / (2 * (N : ℝ))]
    det_pos := by
      have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [det_unitIntervalScaleCLE]; positivity }

theorem unitIntervalElem_toMap_zero {N : ℕ} (n : Fin N) (z : E^1) :
    (unitIntervalElem n).toMap z 0 = ((n : ℝ) + (z 0 + 1) / 2) / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos n).ne')).ne'
  rw [Quadrature.AffineElement.toMap_apply, unitIntervalElem]
  simp only [PiLp.add_apply, unitIntervalScaleCLE_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one]
  field_simp [hN]; ring

theorem unitIntervalElem_det {N : ℕ} (n : Fin N) :
    (unitIntervalElem n).det = 1 / (2 * (N : ℝ)) := by
  rw [Quadrature.AffineElement.det_def, unitIntervalElem]
  exact det_unitIntervalScaleCLE N (Nat.pos_of_ne_zero (Fin.pos n).ne')

theorem unitIntervalElem_condNumber {N : ℕ} (n : Fin N) :
    (unitIntervalElem n).condNumber = 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (Fin.pos n).ne'
  have hN_r : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2N : 0 < 2 * (N : ℝ) := by positivity
  rw [Quadrature.AffineElement.condNumber_def]
  have hlin : ((unitIntervalElem n).linear : E^1 →L[ℝ] E^1) =
      (1 / (2 * (N : ℝ))) • ContinuousLinearMap.id ℝ (E^1) := by
    ext x i; simp [unitIntervalElem, unitIntervalScaleCLE_apply]
  have hsymm : ((unitIntervalElem n).linear.symm : E^1 →L[ℝ] E^1) =
      (2 * (N : ℝ)) • ContinuousLinearMap.id ℝ (E^1) := by
    ext x i; simp [unitIntervalElem, unitIntervalScaleCLE_symm_apply]
  rw [hlin, hsymm, norm_smul, norm_smul, ContinuousLinearMap.norm_id,
    Real.norm_of_nonneg (one_div_nonneg.mpr h2N.le), Real.norm_of_nonneg h2N.le]
  field_simp [h2N.ne']

theorem unitIntervalElem_region_symmCube {N : ℕ} (n : Fin N) :
    (unitIntervalElem n).region (Quadrature.symmCube 1) =
      {y : E^1 | y 0 ∈ Set.Icc ((n : ℝ) / (N : ℝ)) (((n : ℝ) + 1) / (N : ℝ))} := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos n).ne')
  ext y
  simp only [Quadrature.AffineElement.region_def, Set.mem_image, Quadrature.mem_symmCube_iff,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [unitIntervalElem_toMap_zero]
    have hz0 := hz 0
    constructor
    · rw [le_div_iff₀ hN, div_mul_cancel₀ _ hN.ne']; linarith [hz0.1]
    · rw [div_le_div_iff_of_pos_right hN]; linarith [hz0.2]
  · intro hy
    refine ⟨WithLp.toLp 2 ![2 * ((N : ℝ) * y 0 - (n : ℝ)) - 1], fun i ↦ ?_, ?_⟩
    · fin_cases i; simp only [Matrix.cons_val_fin_one]
      have h1 : (n : ℝ) ≤ (N : ℝ) * y 0 := by rw [mul_comm]; exact (div_le_iff₀ hN).mp hy.1
      have h2 : (N : ℝ) * y 0 ≤ (n : ℝ) + 1 := by rw [mul_comm]; exact (le_div_iff₀ hN).mp hy.2
      exact ⟨by linarith, by linarith⟩
    · ext i; fin_cases i
      change (unitIntervalElem n).toMap _ 0 = y 0
      rw [unitIntervalElem_toMap_zero]
      simp only [Matrix.cons_val_fin_one]
      field_simp [hN.ne']; ring

private lemma volume_coord0_eq_zero (c : ℝ) : volume {y : E^1 | y 0 = c} = 0 := by
  have hpre : {y : E^1 | y 0 = c} = symmCube1EquivReal ⁻¹' {c} := rfl
  rw [hpre, measurePreserving_symmCube1EquivReal.measure_preimage
    (measurableSet_singleton _).nullMeasurableSet, Real.volume_singleton]

private lemma closure_euclidIoo_zero_one :
    closure (Quadrature.euclidIoo (0 : ℝ) 1) = {x : E^1 | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  let e1 : E^1 ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hpre : Quadrature.euclidIoo (0 : ℝ) 1 = e1 ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [Quadrature.euclidIoo_def, e1]
  rw [hpre, ← e1.preimage_closure, closure_Ioo zero_ne_one]; ext x; simp [e1]

private lemma unitIntervalElem_partition_props {N : ℕ} (hN : 0 < N) :
    (∀ n : Fin N, (unitIntervalElem n).region (Quadrature.symmCube 1) ⊆
        closure (Quadrature.euclidIoo 0 1)) ∧
      (Pairwise fun m n : Fin N ↦ AEDisjoint volume
        ((unitIntervalElem m).region (Quadrature.symmCube 1))
        ((unitIntervalElem n).region (Quadrature.symmCube 1))) ∧
      volume (symmDiff (Quadrature.euclidIoo 0 1)
        (⋃ n : Fin N, (unitIntervalElem n).region (Quadrature.symmCube 1))) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun n y hy ↦ ?_, fun m n hmn ↦ ?_, ?_⟩
  · rw [unitIntervalElem_region_symmCube] at hy
    rw [closure_euclidIoo_zero_one]
    exact ⟨(div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans hy.1,
      hy.2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt n.isLt))⟩
  · have hlt_disj : ∀ i j : Fin N, i.1 < j.1 →
        AEDisjoint volume ((unitIntervalElem i).region (Quadrature.symmCube 1))
          ((unitIntervalElem j).region (Quadrature.symmCube 1)) := fun i j hij ↦ by
      rw [unitIntervalElem_region_symmCube, unitIntervalElem_region_symmCube]
      have hji : ((i : ℝ) + 1) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff_of_pos_right hN_pos]
        exact_mod_cast Nat.succ_le_of_lt hij
      exact measure_mono_null (fun y ⟨hyi, hyj⟩ ↦ le_antisymm (hyi.2.trans hji) hyj.1)
        (volume_coord0_eq_zero ((j : ℝ) / (N : ℝ)))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmn) with h | h
    · exact hlt_disj m n h
    · exact (hlt_disj n m h).symm
  · have hu_eq : (⋃ n : Fin N, (unitIntervalElem n).region (Quadrature.symmCube 1)) =
        closure (Quadrature.euclidIoo (0 : ℝ) 1) := by
      ext y; simp only [Set.mem_iUnion, unitIntervalElem_region_symmCube, Set.mem_ofPred_eq,
        closure_euclidIoo_zero_one, Set.mem_Icc]
      constructor
      · rintro ⟨n, h1, h2⟩
        refine ⟨(div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans h1, ?_⟩
        exact h2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt n.isLt))
      · intro hy
        rcases eq_or_lt_of_le hy.2 with h1 | hlt1
        · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
          · rw [div_le_iff₀ hN_pos, h1, one_mul]
            exact_mod_cast Nat.sub_le N 1
          · rw [h1, Nat.cast_pred hN]; simp [div_self hN_pos.ne']
        · have hk_lt : Nat.floor ((N : ℝ) * y 0) < N := by
            rw [Nat.floor_lt (mul_nonneg hN_pos.le hy.1)]
            nlinarith
          refine ⟨⟨Nat.floor ((N : ℝ) * y 0), hk_lt⟩, ?_, ?_⟩
          · change ((Nat.floor ((N : ℝ) * y 0) : ℕ) : ℝ) / (N : ℝ) ≤ y 0
            rw [div_le_iff₀ hN_pos, mul_comm (y 0) (N : ℝ)]
            exact Nat.floor_le (mul_nonneg hN_pos.le hy.1)
          · change y 0 ≤ (((Nat.floor ((N : ℝ) * y 0) : ℕ) : ℝ) + 1) / (N : ℝ)
            rw [le_div_iff₀ hN_pos, mul_comm (y 0) (N : ℝ)]
            exact (Nat.lt_floor_add_one _).le
    rw [hu_eq, symmDiff_def]
    have hdiff1 : Quadrature.euclidIoo (0 : ℝ) 1 \
        closure (Quadrature.euclidIoo (0 : ℝ) 1) = ∅ :=
      Set.sdiff_eq_empty.mpr subset_closure
    have hdiff2 : closure (Quadrature.euclidIoo (0 : ℝ) 1) \ Quadrature.euclidIoo 0 1 ⊆
        {y : E^1 | y 0 = 0} ∪ {y : E^1 | y 0 = 1} := fun y ⟨hcc, hoo⟩ ↦ by
      rw [closure_euclidIoo_zero_one] at hcc
      rw [Quadrature.euclidIoo_def] at hoo
      by_cases h0 : y 0 = 0
      · exact Or.inl h0
      · exact Or.inr (le_antisymm hcc.2 (not_lt.mp fun hlt ↦ hoo
          ⟨lt_of_le_of_ne hcc.1 (Ne.symm h0), hlt⟩))
    rw [hdiff1, Set.empty_union]
    exact measure_mono_null hdiff2
      (measure_union_null (volume_coord0_eq_zero 0) (volume_coord0_eq_zero 1))

/-- Periodic expectation kernel $W_h(x) = W_0(2\,\mathrm{frac}(x/h) - 1)$ matching `Wplot.pdf`. -/
def periodicBiasKernel (h x : ℝ) : ℝ := biasKernel0 (2 * Int.fract (x / h) - 1)

theorem periodicBiasKernel_def (h x : ℝ) :
    periodicBiasKernel h x = biasKernel0 (2 * Int.fract (x / h) - 1) := by rfl

theorem periodicBiasKernel_periodic {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    periodicBiasKernel h (x + h) = periodicBiasKernel h x := by
  rw [periodicBiasKernel_def, periodicBiasKernel_def, add_div, div_self hh,
    Int.fract_add_one]

theorem periodicBiasKernel_bounds (h x : ℝ) :
    0 < 2 - 2 * Real.log 2 ∧
      2 - 2 * Real.log 2 ≤ periodicBiasKernel h x ∧ periodicBiasKernel h x ≤ 2 :=
  biasKernel0_bounds ⟨by linarith [Int.fract_nonneg (x / h)],
    by linarith [Int.fract_lt_one (x / h)]⟩

theorem periodicBiasKernel_pullback {N : ℕ} (n : Fin N) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    periodicBiasKernel (1 / (N : ℝ)) ((unitIntervalElem n).toMap (WithLp.toLp 2 ![z]) 0) =
      biasKernel0 z := by
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos n).ne')).ne'
  rw [periodicBiasKernel_def, unitIntervalElem_toMap_zero, one_div,
    div_inv_eq_mul, div_mul_cancel₀ _ hN, ← Int.cast_natCast (n : ℕ)]
  change biasKernel0 (2 * Int.fract (((n : ℤ) : ℝ) + (z + 1) / 2) - 1) = biasKernel0 z
  have hfr : Int.fract (((n : ℤ) : ℝ) + (z + 1) / 2) = (z + 1) / 2 := by
    rw [Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [hfr]; congr 1; ring

/-- **Global biased mesh expectation (`StochasticIntegrationFinal.tex:513-516`)**:
$\mathbb{E}[Q(f)] = \int_0^1 f(x) W_h(x)\,\mathrm{d}x$ for $h = 1 / N$. -/
theorem integral_meshEval_p1BiasedMeasure {N : ℕ} (hN : 0 < N) {f : E^1 → ℝ}
    (hf : IntegrableOn f (Quadrature.euclidIoo 0 1) volume) :
    ∫ ξ, Quadrature.meshEval unitIntervalElem ξ f
        ∂(Quadrature.meshSampleMeasure p1BiasedMeasure N) =
      ∫ y in Quadrature.euclidIoo 0 1, f y * periodicBiasKernel (1 / (N : ℝ)) (y 0) := by
  obtain ⟨hsub, hdisj, hcov⟩ := unitIntervalElem_partition_props hN
  have hI_split : (∫ y in Quadrature.euclidIoo 0 1, f y * periodicBiasKernel (1 / (N : ℝ)) (y 0)) =
      ∑ n : Fin N, ∫ y in (unitIntervalElem n).region (Quadrature.symmCube 1),
        f y * periodicBiasKernel (1 / (N : ℝ)) (y 0) := by
    have hae_u : Quadrature.euclidIoo (0 : ℝ) 1 =ᵐ[volume]
        ⋃ n : Fin N, (unitIntervalElem n).region (Quadrature.symmCube 1) :=
      measure_symmDiff_eq_zero_iff.mp hcov
    have hf_u : IntegrableOn (fun y : E^1 ↦ f y * periodicBiasKernel (1 / (N : ℝ)) (y 0))
        (⋃ n : Fin N, (unitIntervalElem n).region (Quadrature.symmCube 1)) volume := by
      have hae_fw : IntegrableOn (fun y : E^1 ↦ f y * periodicBiasKernel (1 / (N : ℝ)) (y 0))
          (Quadrature.euclidIoo 0 1) volume := by
        refine (hf.norm.const_mul (2 : ℝ)).mono' ?_ ?_
        · have hm_per : Measurable (fun y : E^1 ↦ periodicBiasKernel (1 / (N : ℝ)) (y 0)) :=
            continuous_biasKernel0.measurable.comp
              ((measurable_const.mul (measurable_fract.comp
                ((EuclideanSpace.proj 0).continuous.measurable.div_const _))).sub measurable_const)
          exact hf.aestronglyMeasurable.mul hm_per.aestronglyMeasurable
        · filter_upwards with y
          obtain ⟨_, _, hhi⟩ := periodicBiasKernel_bounds (1 / (N : ℝ)) (y 0)
          have hpos : 0 ≤ periodicBiasKernel (1 / (N : ℝ)) (y 0) := by
            linarith [Real.log_two_lt_d9]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, ← Real.norm_eq_abs, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hhi (norm_nonneg _)
      exact hae_fw.congr_set_ae hae_u.symm
    rw [setIntegral_congr_set hae_u, integral_iUnion_ae
      (fun n ↦ ((unitIntervalElem n).measurableSet_region
        (Quadrature.measurableSet_symmCube 1)).nullMeasurableSet) hdisj hf_u, tsum_fintype]
  have hf_elem : ∀ n : Fin N, IntegrableOn (fun z ↦ f ((unitIntervalElem n).toMap z))
      (Quadrature.symmCube 1) volume := fun n ↦ by
    have hae_sub : volume ((unitIntervalElem n).region (Quadrature.symmCube 1) \
        Quadrature.euclidIoo 0 1) = 0 := by
      refine measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_)
        (measure_union_null (volume_coord0_eq_zero 0) (volume_coord0_eq_zero 1))
      have hy_cl := hsub n hy1
      rw [closure_euclidIoo_zero_one] at hy_cl
      rw [Quadrature.euclidIoo_def] at hy2
      by_cases h0 : y 0 = 0
      · exact Or.inl h0
      · exact Or.inr (le_antisymm hy_cl.2 (not_lt.mp fun hlt ↦ hy2
          ⟨lt_of_le_of_ne hy_cl.1 (Ne.symm h0), hlt⟩))
    have hreg_int : IntegrableOn f ((unitIntervalElem n).region (Quadrature.symmCube 1)) volume :=
      hf.mono_set_ae (ae_subset.mpr hae_sub)
    exact ((unitIntervalElem n).integrableOn_region_iff (Quadrature.symmCube 1) f).mp hreg_int
  have hYn : ∀ n : Fin N, Integrable (fun ξ_n : Quadrature.QuadratureRule 1 2 ↦
      ((unitIntervalElem n).pushRule ξ_n).eval f) p1BiasedMeasure := fun n ↦ by
    simp_rw [Quadrature.AffineElement.pushRule_eval]
    exact (integral_p1BiasedMeasure_eval (hf_elem n)).1.const_mul _
  rw [hI_split, Quadrature.meshSampleMeasure_def]
  simp_rw [Quadrature.meshEval_def]
  rw [integral_finsetSum Finset.univ fun n _ ↦
    integrable_comp_eval (μ := fun _ : Fin N ↦ p1BiasedMeasure) (hYn n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_comp_eval (μ := fun _ : Fin N ↦ p1BiasedMeasure)
    (hYn n).aestronglyMeasurable]
  simp_rw [Quadrature.AffineElement.pushRule_eval]
  rw [integral_const_mul, (integral_p1BiasedMeasure_eval (hf_elem n)).2,
    (unitIntervalElem n).setIntegral_region (Quadrature.symmCube 1)
      (fun y ↦ f y * periodicBiasKernel (1 / (N : ℝ)) (y 0))]
  refine congrArg ((unitIntervalElem n).det * ·) ?_
  refine setIntegral_congr_ae (Quadrature.measurableSet_symmCube 1) ?_
  have hae_bnd : ∀ᵐ z : E^1 ∂volume, z ∉ ({z : E^1 | z 0 = -1} ∪ {z : E^1 | z 0 = 1}) :=
    ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using
        measure_union_null (volume_coord0_eq_zero (-1)) (volume_coord0_eq_zero 1))
  filter_upwards [hae_bnd] with z hz_not hzc
  have hz_ioo : z 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1 := (hzc 0).1
    have h2 := (hzc 0).2
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hz_not
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hz_not.1), lt_of_le_of_ne h2 hz_not.2⟩
  have hmap_pt : ((unitIntervalElem n).toMap z) 0 =
      ((unitIntervalElem n).toMap (WithLp.toLp 2 ![z 0])) 0 := by
    rw [unitIntervalElem_toMap_zero, unitIntervalElem_toMap_zero]; rfl
  rw [hmap_pt, periodicBiasKernel_pullback n hz_ioo]

/-- **Compiled-source discrepancy witness (`StochasticIntegrationFinal.tex:516`)**:
for $h = 1/4$ and $x = 0$, the printed expression $W_0((x + 1)/(2h))$ evaluates to $W_0(2)$
and strictly differs from the periodic kernel value `periodicBiasKernel (1/4) 0 = 2 - 2 ln 2`
matching `Wplot.pdf`. -/
theorem printedPeriodicBiasFormula_ne_periodicBiasKernel :
    biasKernel0 ((0 + 1) / (2 * (1 / 4 : ℝ))) < periodicBiasKernel (1 / 4) 0 ∧
      biasKernel0 ((0 + 1) / (2 * (1 / 4 : ℝ))) ≠ periodicBiasKernel (1 / 4) 0 := by
  have h1 : biasKernel0 ((0 + 1) / (2 * (1 / 4 : ℝ))) = biasKernel0 2 := by norm_num
  have h2 : periodicBiasKernel (1 / 4) 0 = biasKernel0 1 := by
    rw [periodicBiasKernel_def]; norm_num
  have hlt : biasKernel0 2 < biasKernel0 1 :=
    strictAntiOn_biasKernel0_nonneg (by norm_num) (by norm_num) (by norm_num)
  rw [h1, h2]
  exact ⟨hlt, hlt.ne⟩

/-- **Deterministic $O(N^{-2} |f|_{C^2})$ convergence of $P_1^b$ on fixed $f \in C^2([0, 1])$**
(`StochasticIntegrationFinal.tex:517-520`): despite bias, positivity and order 1 yield uniform
quadrature convergence for any fixed smooth integrand. -/
theorem p1Biased_mesh_uniform_error_bound {N : ℕ} (hN : 0 < N)
    {z : Fin N → ℝ × ℝ}
    (hz : ∀ n : Fin N, (z n).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (z n).2 ∈ Set.Ioo (-1 : ℝ) 0)
    {f : E^1 → ℝ} (hf : ContDiffOn ℝ 2 f (closure (Quadrature.euclidIoo 0 1))) :
    let Ω₀ := Quadrature.symmCube 1
    let Ω := Quadrature.euclidIoo (0 : ℝ) 1
    let C_M := 2 * (volume Ω₀).toReal * (Metric.diam Ω₀) ^ 2 / 2
    |Quadrature.meshEval unitIntervalElem (fun n ↦ p1BiasedRule (z n).1 (z n).2) f -
        ∫ y in Ω, f y| ≤
      Quadrature.meshElementConst Ω₀ 1 C_M 1 2 2 * 1 ^ 3 * ((2 * N : ℕ) : ℝ) ^ (-(2 : ℝ)) *
        Quadrature.derivSupNormOn (closure Ω) 2 f := by
  intro Ω₀ Ω C_M
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC_M : 0 ≤ C_M := by dsimp [C_M]; positivity
  obtain ⟨hsub, hdisj, hcov⟩ := unitIntervalElem_partition_props hN
  have hΩ₀_int : (interior Ω₀).Nonempty := by
    let U : Set (E^1) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}
    have hopen : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
    have hsubU : U ⊆ Ω₀ := fun x hx i ↦ by fin_cases i; exact Set.Ioo_subset_Icc_self hx
    refine ⟨0, interior_mono hsubU (hopen.interior_eq.symm ▸ ?_)⟩
    change (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1; norm_num
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
    dsimp only [Ω] at hx
    rw [Quadrature.euclidIoo_def] at hx
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hΩ_conv : Convex ℝ (closure Ω) := by
    dsimp only [Ω]; rw [closure_euclidIoo_zero_one]
    intro x hx y hy a b ha hb hab
    exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hdiam : ∀ n : Fin N,
      Metric.diam ((unitIntervalElem n).region Ω₀) ≤ 2 * (1 / (2 * (N : ℝ))) := fun n ↦ by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [unitIntervalElem_region_symmCube] at hx hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hsub_r : |x 0 - y 0| ≤ ((n : ℝ) + 1) / (N : ℝ) - (n : ℝ) / (N : ℝ) :=
      abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    refine hsub_r.trans_eq ?_; field_simp [hN_pos.ne']; ring
  have hvol : ∀ n : Fin N, (volume ((unitIntervalElem n).region Ω₀)).toReal ≤
      2 * (1 / (2 * (N : ℝ))) ^ 1 := fun n ↦ by
    rw [(unitIntervalElem n).volume_region_toReal, unitIntervalElem_det,
      Quadrature.volume_symmCube_toReal 1]
    have heq : (1 / (2 * (N : ℝ))) * 2 ^ 1 = 2 * (1 / (2 * (N : ℝ))) ^ 1 := by ring
    exact heq.le
  have hmaster : ∀ n : Fin N, ∀ g : E^1 → ℝ, ContDiffOn ℝ 2 g (closure Ω₀) →
      |(p1BiasedRule (z n).1 (z n).2).eval g - ∫ w in Ω₀, g w| ≤
        C_M * Quadrature.derivSupNormOn (closure Ω₀) 2 g := fun n g hg ↦ by
    have hsupp' : (p1BiasedRule (z n).1 (z n).2).SupportedIn (closure Ω₀) := by
      rw [(Quadrature.isClosed_symmCube 1).closure_eq]
      exact supportedIn_p1BiasedRule (hz n).1 (hz n).2
    have hex := isExactOrder_p1BiasedRule_one (x1 := (z n).1) (x2 := (z n).2)
      (by linarith [(hz n).1.1, (hz n).2.2])
    have hg' : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g (closure Ω₀) := hg
    have hres := Quadrature.abs_eval_sub_setIntegral_le_of_isExactOrder
      (Quadrature.convex_symmCube 1) (Quadrature.isCompact_symmCube 1).isBounded hΩ₀_int
      (Quadrature.measurableSet_symmCube 1) hsupp'
      (hasNonnegWeights_p1BiasedRule (hz n).1 (hz n).2) hex hg'
    simpa [C_M, Ω₀, Nat.factorial_two, Quadrature.volume_symmCube_toReal] using hres
  have hNe_h : (N : ℝ) * (1 / (2 * (N : ℝ))) ^ 1 ≤ 1 := by
    rw [pow_one, mul_one_div, div_le_one (by positivity)]; linarith
  have hh_N : (1 / (2 * (N : ℝ))) ≤ 1 * ((2 * N : ℕ) : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one, div_one, Real.rpow_neg_one, one_mul]; push_cast; rw [one_div]
  have hstep := Quadrature.abs_meshEval_sub_setIntegral_le (d := 1) (J := 2) (p := 1)
    one_pos (by decide : 0 < 2) hN
    (Quadrature.convex_symmCube 1) (Quadrature.isCompact_symmCube 1).isBounded hΩ₀_int
    (Quadrature.measurableSet_symmCube 1) hΩ_bdd hΩ_conv hsub hdisj hcov hC_M
    (by positivity : 0 < 1 / (2 * (N : ℝ))) (by norm_num) (by norm_num) (by norm_num)
    hdiam hvol (fun n ↦ (unitIntervalElem_condNumber n).le) hNe_h hh_N hmaster hf
  simpa using hstep

end

end Papers.arxiv_2504_11976


