module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2510_27451.Basic
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Bi-Martingale Measure Pairs, Weak Topology, and Coupling Sets

This module develops the weak topology on pairs `(\gamma, q)` of a finite signed measure and a
vector measure on `E × E`, together with the coupling sets `Q(\mu, \nu)`, `\Gamma Q(\mu, \nu)`,
bi-martingale plans `IsBimartingale`, and the universal feasible pair for Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.BimartingaleMeasurePair`: carrier for pairs `(\gamma, q)` of a finite
  signed measure and a vector measure on `E × E`, equipped with the weak-* topology tested against
  bounded continuous functions `(E × E →ᵇ ℝ) × (E × E →ᵇ E)`.
* `Papers.arxiv_2510_27451.tendsto_bimartingaleMeasurePair_iff`,
  `Papers.arxiv_2510_27451.bimartingaleMeasurePair_tendsto_of_finiteMeasure`: characterization of
  weak convergence and lifting from finite nonnegative and coordinate Jordan components.
* `Papers.arxiv_2510_27451.couplingSpaceQ`,
  `Papers.arxiv_2510_27451.bimartingalePairs`,
  `Papers.arxiv_2510_27451.IsBimartingale`: the vector coupling space `Q(\mu, \nu)`, admissible
  bi-martingale pairs `\Gamma Q(\mu, \nu)`, and bi-martingale plans.
* `Papers.arxiv_2510_27451.isBimartingale_iff_disintegration`,
  `Papers.arxiv_2510_27451.isBimartingale_iff_mem_bimartingalePairs`,
  `Papers.arxiv_2510_27451.bimartingalePairs_iff_moment_martingale`,
  `Papers.arxiv_2510_27451.bimartingalePairs_linear_test`: disintegration
  (`\eqref{eq:2xmartingale_condition}`) and bounded/linear-growth test characterizations
  (`\eqref{eq:moment-martingale}`).
* `Papers.arxiv_2510_27451.universalBimartingalePair`,
  `Papers.arxiv_2510_27451.universalBimartingalePair_mem`: universal feasible pair
  `(\mu \otimes \nu, (x + y - [\mu])\,(\mu \otimes \nu)) \in \Gamma Q(\mu, \nu)`.

## Source correspondence

* Section `\label{sec:notation}` and `\label{ssec:bimatringale_intro}`
  (`\eqref{eq:two_martingales}`, `\eqref{eq:2xmartingale_condition}`, `\eqref{eq:GammaQ}`,
  `\eqref{eq:moment-martingale}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Bi-martingale measure pairs and weak topology -/

/-- Carrier for pairs `(\gamma, q) \in \mathcal{M}(E \times E; \mathbb{R}) \times
\mathcal{M}(E \times E; E)` of a finite signed measure and a vector measure on `E × E`. -/
@[ext]
structure BimartingaleMeasurePair (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] where
  /-- The scalar signed measure component `γ`. -/
  gamma : SignedMeasure (E × E)
  /-- The vector measure component `q`. -/
  q : VectorMeasure (E × E) E

section BimartingaleMeasurePairAlg

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

instance : Zero (BimartingaleMeasurePair E) where
  zero := ⟨0, 0⟩

instance : Add (BimartingaleMeasurePair E) where
  add p₁ p₂ := ⟨p₁.gamma + p₂.gamma, p₁.q + p₂.q⟩

instance : Neg (BimartingaleMeasurePair E) where
  neg p := ⟨-p.gamma, -p.q⟩

instance : Sub (BimartingaleMeasurePair E) where
  sub p₁ p₂ := ⟨p₁.gamma - p₂.gamma, p₁.q - p₂.q⟩

@[simp] lemma BimartingaleMeasurePair.zero_gamma :
    (0 : BimartingaleMeasurePair E).gamma = 0 := rfl

@[simp] lemma BimartingaleMeasurePair.zero_q :
    (0 : BimartingaleMeasurePair E).q = 0 := rfl

@[simp] lemma BimartingaleMeasurePair.add_gamma (p₁ p₂ : BimartingaleMeasurePair E) :
    (p₁ + p₂).gamma = p₁.gamma + p₂.gamma := rfl

@[simp] lemma BimartingaleMeasurePair.add_q (p₁ p₂ : BimartingaleMeasurePair E) :
    (p₁ + p₂).q = p₁.q + p₂.q := rfl

@[simp] lemma BimartingaleMeasurePair.neg_gamma (p : BimartingaleMeasurePair E) :
    (-p).gamma = -p.gamma := rfl

@[simp] lemma BimartingaleMeasurePair.neg_q (p : BimartingaleMeasurePair E) :
    (-p).q = -p.q := rfl

@[simp] lemma BimartingaleMeasurePair.sub_gamma (p₁ p₂ : BimartingaleMeasurePair E) :
    (p₁ - p₂).gamma = p₁.gamma - p₂.gamma := rfl

@[simp] lemma BimartingaleMeasurePair.sub_q (p₁ p₂ : BimartingaleMeasurePair E) :
    (p₁ - p₂).q = p₁.q - p₂.q := rfl

instance : AddCommGroup (BimartingaleMeasurePair E) where
  add_assoc a b c := BimartingaleMeasurePair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := BimartingaleMeasurePair.ext (zero_add _) (zero_add _)
  add_zero a := BimartingaleMeasurePair.ext (add_zero _) (add_zero _)
  neg_add_cancel a := BimartingaleMeasurePair.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := BimartingaleMeasurePair.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := BimartingaleMeasurePair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

section NormedSpace

variable [NormedSpace ℝ E]

instance : SMul ℝ (BimartingaleMeasurePair E) where
  smul c p := ⟨c • p.gamma, c • p.q⟩

@[simp] lemma BimartingaleMeasurePair.smul_gamma (c : ℝ) (p : BimartingaleMeasurePair E) :
    (c • p).gamma = c • p.gamma := rfl

@[simp] lemma BimartingaleMeasurePair.smul_q (c : ℝ) (p : BimartingaleMeasurePair E) :
    (c • p).q = c • p.q := rfl

instance : Module ℝ (BimartingaleMeasurePair E) where
  one_smul _ := BimartingaleMeasurePair.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := BimartingaleMeasurePair.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := BimartingaleMeasurePair.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := BimartingaleMeasurePair.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := BimartingaleMeasurePair.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := BimartingaleMeasurePair.ext (zero_smul _ _) (zero_smul _ _)

end NormedSpace

end BimartingaleMeasurePairAlg

section BimartingaleMeasurePairTop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded-continuous scalar pairing `φ ↦ ∫ᵛ p, φ p ∂[mul ℝ ℝ; γ]` into
`WeakDual ℝ ((E × E) →ᵇ ℝ)`. -/
noncomputable def weakEvalScalar (γ : SignedMeasure (E × E)) :
    WeakDual ℝ ((E × E) →ᵇ ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun φ : (E × E) →ᵇ ℝ ↦ ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; γ]
      map_add' := fun φ₁ φ₂ ↦ by
        have h1 : γ.Integrable φ₁ := vectorMeasure_integrable_of_bounded γ
          φ₁.continuous.aestronglyMeasurable (fun z ↦ φ₁.norm_coe_le_norm z)
        have h2 : γ.Integrable φ₂ := vectorMeasure_integrable_of_bounded γ
          φ₂.continuous.aestronglyMeasurable (fun z ↦ φ₂.norm_coe_le_norm z)
        exact VectorMeasure.integral_fun_add h1 h2
      map_smul' := fun c φ ↦ by
        simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] using VectorMeasure.integral_const_mul γ c φ }
    (γ.variation.real Set.univ)
    fun φ ↦ by
      have := VectorMeasure.isFiniteMeasure_variation (𝕜 := ℝ) γ
      have hle : ‖∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; γ]‖ ≤
          ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∫ z, ‖φ z‖ ∂γ.variation :=
        VectorMeasure.norm_integral_le_integral_norm
      have hm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      have hint : ∫ z, ‖φ z‖ ∂γ.variation ≤ ‖φ‖ * γ.variation.real Set.univ := by
        simpa [integral_const, smul_eq_mul, mul_comm] using
          integral_mono (vectorMeasure_integrable_of_bounded γ φ.continuous.aestronglyMeasurable
            (fun z ↦ φ.norm_coe_le_norm z)).norm (integrable_const ‖φ‖)
            (fun z ↦ φ.norm_coe_le_norm z)
      calc ‖∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; γ]‖
          ≤ 1 * (‖φ‖ * γ.variation.real Set.univ) :=
            hle.trans (mul_le_mul hm hint (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one)
        _ = γ.variation.real Set.univ * ‖φ‖ := by ring

/-- Bounded-continuous vector pairing `Φ ↦ ∫ᵛ p, Φ p ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q]`
into `WeakDual ℝ ((E × E) →ᵇ E)`. -/
noncomputable def weakEvalVec (q : VectorMeasure (E × E) E) :
    WeakDual ℝ ((E × E) →ᵇ E) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun Φ : (E × E) →ᵇ E ↦ ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q]
      map_add' := fun Φ₁ Φ₂ ↦ by
        have h1 : q.Integrable Φ₁ := vectorMeasure_integrable_of_bounded q
          Φ₁.continuous.aestronglyMeasurable (fun z ↦ Φ₁.norm_coe_le_norm z)
        have h2 : q.Integrable Φ₂ := vectorMeasure_integrable_of_bounded q
          Φ₂.continuous.aestronglyMeasurable (fun z ↦ Φ₂.norm_coe_le_norm z)
        exact VectorMeasure.integral_fun_add h1 h2
      map_smul' := fun c Φ ↦ by
        simpa only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply] using
          VectorMeasure.integral_fun_smul_of_smul_left
            (fun (r : ℝ) (x y : E) ↦ show ⟪r • x, y⟫ = r • ⟪x, y⟫ from inner_smul_left x y r)
            c Φ }
    (‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * q.variation.real Set.univ)
    fun Φ ↦ by
      have := isFiniteMeasure_variation_of_finiteDimensional q
      have hle : ‖∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q]‖ ≤
          ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * ∫ z, ‖Φ z‖ ∂q.variation :=
        VectorMeasure.norm_integral_le_integral_norm
      have hint : ∫ z, ‖Φ z‖ ∂q.variation ≤ ‖Φ‖ * q.variation.real Set.univ := by
        simpa [integral_const, smul_eq_mul, mul_comm] using
          integral_mono (vectorMeasure_integrable_of_bounded q Φ.continuous.aestronglyMeasurable
            (fun z ↦ Φ.norm_coe_le_norm z)).norm (integrable_const ‖Φ‖)
            (fun z ↦ Φ.norm_coe_le_norm z)
      calc ‖∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q]‖
          ≤ ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * (‖Φ‖ * q.variation.real Set.univ) :=
            hle.trans (mul_le_mul_of_nonneg_left hint
              (norm_nonneg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)))
        _ = ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * q.variation.real Set.univ * ‖Φ‖ := by ring

@[simp] lemma weakEvalScalar_apply (γ : SignedMeasure (E × E)) (φ : (E × E) →ᵇ ℝ) :
    weakEvalScalar γ φ = ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; γ] := by
  simp [weakEvalScalar]

@[simp] lemma weakEvalVec_apply (q : VectorMeasure (E × E) E) (Φ : (E × E) →ᵇ E) :
    weakEvalVec q Φ = ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] := by
  simp [weakEvalVec]

/-- Evaluation of `weakEvalScalar` via Jordan positive and negative parts. -/
lemma weakEvalScalar_eq_posPart_sub_negPart (γ : SignedMeasure (E × E)) (φ : (E × E) →ᵇ ℝ) :
    weakEvalScalar γ φ =
      (∫ z, φ z ∂γ.toJordanDecomposition.posPart) -
        (∫ z, φ z ∂γ.toJordanDecomposition.negPart) := by
  rw [weakEvalScalar_apply]
  have hφ : γ.Integrable φ := vectorMeasure_integrable_of_bounded γ
    φ.continuous.aestronglyMeasurable (fun z ↦ φ.norm_coe_le_norm z)
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart γ hφ

/-- Injectivity of `weakEvalScalar` on `SignedMeasure (E × E)`. -/
lemma injective_weakEvalScalar : Function.Injective (weakEvalScalar (E := E)) := by
  intro γ₁ γ₂ heq
  let μ₁ : FiniteMeasure (E × E) :=
    ⟨γ₁.toJordanDecomposition.posPart + γ₂.toJordanDecomposition.negPart, inferInstance⟩
  let μ₂ : FiniteMeasure (E × E) :=
    ⟨γ₂.toJordanDecomposition.posPart + γ₁.toJordanDecomposition.negPart, inferInstance⟩
  have hμ : μ₁ = μ₂ := FiniteMeasure.ext_of_forall_integral_eq fun φ ↦ by
    have h1 : Integrable φ γ₁.toJordanDecomposition.posPart := φ.integrable _
    have h2 : Integrable φ γ₂.toJordanDecomposition.negPart := φ.integrable _
    have h3 : Integrable φ γ₂.toJordanDecomposition.posPart := φ.integrable _
    have h4 : Integrable φ γ₁.toJordanDecomposition.negPart := φ.integrable _
    have hweak := congrArg (fun f : WeakDual ℝ ((E × E) →ᵇ ℝ) ↦ f φ) heq
    simp only [weakEvalScalar_eq_posPart_sub_negPart] at hweak
    change ∫ z, φ z ∂(γ₁.toJordanDecomposition.posPart + γ₂.toJordanDecomposition.negPart) =
      ∫ z, φ z ∂(γ₂.toJordanDecomposition.posPart + γ₁.toJordanDecomposition.negPart)
    rw [integral_add_measure h1 h2, integral_add_measure h3 h4]
    linarith
  have hm := congrArg (fun m : FiniteMeasure (E × E) ↦ m.toMeasure.toSignedMeasure) hμ
  change (γ₁.toJordanDecomposition.posPart + γ₂.toJordanDecomposition.negPart).toSignedMeasure =
    (γ₂.toJordanDecomposition.posPart + γ₁.toJordanDecomposition.negPart).toSignedMeasure at hm
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hm
  rw [← γ₁.toSignedMeasure_toJordanDecomposition, ← γ₂.toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure, JordanDecomposition.toSignedMeasure]
  calc γ₁.toJordanDecomposition.posPart.toSignedMeasure -
        γ₁.toJordanDecomposition.negPart.toSignedMeasure
      = (γ₁.toJordanDecomposition.posPart.toSignedMeasure +
          γ₂.toJordanDecomposition.negPart.toSignedMeasure) -
        (γ₁.toJordanDecomposition.negPart.toSignedMeasure +
          γ₂.toJordanDecomposition.negPart.toSignedMeasure) := by abel
    _ = (γ₂.toJordanDecomposition.posPart.toSignedMeasure +
          γ₁.toJordanDecomposition.negPart.toSignedMeasure) -
        (γ₁.toJordanDecomposition.negPart.toSignedMeasure +
          γ₂.toJordanDecomposition.negPart.toSignedMeasure) := by rw [hm]
    _ = γ₂.toJordanDecomposition.posPart.toSignedMeasure -
        γ₂.toJordanDecomposition.negPart.toSignedMeasure := by abel

/-- Injectivity of `weakEvalVec` on `VectorMeasure (E × E) E`. -/
lemma injective_weakEvalVec : Function.Injective (weakEvalVec (E := E)) := by
  intro q₁ q₂ heq
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      vecCoordSignedMeasure q₁ i = vecCoordSignedMeasure q₂ i := fun i ↦ by
    refine injective_weakEvalScalar (DFunLike.ext _ _ fun φ ↦ ?_)
    let eᵢ : E := stdOrthonormalBasis ℝ E i
    let Φ : (E × E) →ᵇ E :=
      { toFun := fun z ↦ φ z • eᵢ
        continuous_toFun := φ.continuous.smul continuous_const
        map_bounded' := ⟨2 * ‖φ‖, fun z₁ z₂ ↦ by
          rw [dist_eq_norm, ← sub_smul, norm_smul,
            (stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one, Real.norm_eq_abs]
          have h1 : |φ z₁| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm z₁
          have h2 : |φ z₂| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm z₂
          exact (abs_sub _ _).trans (by linarith)⟩ }
    have hweak := congrArg (fun f : WeakDual ℝ ((E × E) →ᵇ E) ↦ f Φ) heq
    simp only [weakEvalVec_apply, weakEvalScalar_apply] at hweak ⊢
    let B₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hnat (q : VectorMeasure (E × E) E) :
        ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] =
          ∫ᵛ z, φ z ∂[B₁; vecCoordSignedMeasure q i] := by
      have hφ_int : q.Integrable φ := vectorMeasure_integrable_of_bounded q
        φ.continuous.aestronglyMeasurable (fun z ↦ φ.norm_coe_le_norm z)
      have hnat' := VectorMeasure.map_integral_comp_eq_integral_mapRangeL q hφ_int
        (ContinuousLinearMap.toSpanSingleton ℝ eᵢ)
        (innerSL ℝ eᵢ) (ContinuousLinearMap.id ℝ ℝ)
        (B := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) (B' := B₁)
        (fun x y ↦ show ⟪x • eᵢ, y⟫ = x * ⟪eᵢ, y⟫ from real_inner_smul_left eᵢ y x)
      simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
        vecCoordSignedMeasure_def, BoundedContinuousFunction.coe_mk, Φ, eᵢ] using hnat'
    rw [← hnat q₁, ← hnat q₂]
    exact hweak
  rw [vecMeasure_eq_sum_mapRangeL q₁, vecMeasure_eq_sum_mapRangeL q₂]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]

/-- Weak-* evaluation map embedding `BimartingaleMeasurePair E` into
`WeakDual ℝ ((E × E) →ᵇ ℝ) × WeakDual ℝ ((E × E) →ᵇ E)`. -/
noncomputable def weakEvalPair (p : BimartingaleMeasurePair E) :
    WeakDual ℝ ((E × E) →ᵇ ℝ) × WeakDual ℝ ((E × E) →ᵇ E) :=
  (weakEvalScalar p.gamma, weakEvalVec p.q)

lemma injective_weakEvalPair : Function.Injective (weakEvalPair (E := E)) := fun p₁ p₂ h ↦ by
  have hg := injective_weakEvalScalar (Prod.ext_iff.mp h).1
  have hq := injective_weakEvalVec (Prod.ext_iff.mp h).2
  exact BimartingaleMeasurePair.ext hg hq

noncomputable instance instTopologicalSpaceBimartingaleMeasurePair :
    TopologicalSpace (BimartingaleMeasurePair E) :=
  TopologicalSpace.induced weakEvalPair inferInstance

lemma isEmbedding_weakEvalPair : IsEmbedding (weakEvalPair (E := E)) :=
  ⟨IsInducing.induced weakEvalPair, injective_weakEvalPair⟩

instance instT2SpaceBimartingaleMeasurePair : T2Space (BimartingaleMeasurePair E) :=
  (isEmbedding_weakEvalPair (E := E)).t2Space

/-- Weak convergence characterization in `BimartingaleMeasurePair E`. -/
theorem tendsto_bimartingaleMeasurePair_iff {ι : Type*} {F : Filter ι}
    {p : ι → BimartingaleMeasurePair E} {p₀ : BimartingaleMeasurePair E} :
    Tendsto p F (𝓝 p₀) ↔
      (∀ φ : (E × E) →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; (p i).gamma]) F
          (𝓝 (∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p₀.gamma]))) ∧
      (∀ Φ : (E × E) →ᵇ E,
        Tendsto (fun i ↦ ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); (p i).q]) F
          (𝓝 (∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); p₀.q]))) := by
  rw [(isEmbedding_weakEvalPair (E := E)).tendsto_nhds_iff, Prod.tendsto_iff,
    tendsto_iff_forall_eval_tendsto_topDualPairing,
    tendsto_iff_forall_eval_tendsto_topDualPairing]
  refine and_congr (forall_congr' fun φ ↦ ?_) (forall_congr' fun Φ ↦ ?_)
  · change Tendsto (fun i ↦ weakEvalScalar (p i).gamma φ) F
        (𝓝 (weakEvalScalar p₀.gamma φ)) ↔
      Tendsto (fun i ↦ ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; (p i).gamma]) F
        (𝓝 (∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p₀.gamma]))
    simp only [weakEvalScalar_apply]
  · change Tendsto (fun i ↦ weakEvalVec (p i).q Φ) F (𝓝 (weakEvalVec p₀.q Φ)) ↔
      Tendsto (fun i ↦ ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); (p i).q]) F
        (𝓝 (∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); p₀.q]))
    simp only [weakEvalVec_apply]

/-- Weak convergence of nonnegative measures and coordinate Jordan components lifts to convergence
in `BimartingaleMeasurePair E`. -/
theorem bimartingaleMeasurePair_tendsto_of_finiteMeasure {ι : Type*} {F : Filter ι}
    {μs : ι → FiniteMeasure (E × E)} {μ₀ : FiniteMeasure (E × E)}
    {qs : ι → VectorMeasure (E × E) E} {q₀ : VectorMeasure (E × E) E}
    (hμ : Tendsto μs F (𝓝 μ₀))
    (hq : ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun k ↦ (⟨(vecCoordSignedMeasure (qs k) i).toJordanDecomposition.posPart,
        inferInstance⟩ : FiniteMeasure (E × E))) F
        (@nhds (FiniteMeasure (E × E)) _
          ⟨(vecCoordSignedMeasure q₀ i).toJordanDecomposition.posPart, inferInstance⟩) ∧
      Tendsto (fun k ↦ (⟨(vecCoordSignedMeasure (qs k) i).toJordanDecomposition.negPart,
        inferInstance⟩ : FiniteMeasure (E × E))) F
        (@nhds (FiniteMeasure (E × E)) _
          ⟨(vecCoordSignedMeasure q₀ i).toJordanDecomposition.negPart, inferInstance⟩)) :
    Tendsto (fun k ↦ (⟨(μs k : Measure (E × E)).toSignedMeasure, qs k⟩ :
      BimartingaleMeasurePair E)) F
      (𝓝 ⟨(μ₀ : Measure (E × E)).toSignedMeasure, q₀⟩) := by
  rw [tendsto_bimartingaleMeasurePair_iff]
  refine ⟨fun φ ↦ ?_, fun Φ ↦ ?_⟩
  · simp_rw [VectorMeasure.integral_mul_toSignedMeasure]
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) φ
  · have hsum (q : VectorMeasure (E × E) E) :
        ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] =
          ∑ i : Fin (Module.finrank ℝ E),
            ((∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
                ∂(vecCoordSignedMeasure q i).toJordanDecomposition.posPart) -
              (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
                ∂(vecCoordSignedMeasure q i).toJordanDecomposition.negPart)) := by
      conv_lhs => rw [vecMeasure_eq_sum_mapRangeL q]
      have hΦ_int (i : Fin (Module.finrank ℝ E)) :
          ((vecCoordSignedMeasure q i).mapRangeL
            (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i))).Integrable Φ :=
        vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
          (fun z ↦ Φ.norm_coe_le_norm z)
      rw [VectorMeasure.integral_finsetSum_vectorMeasure fun i _ ↦ hΦ_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let eᵢ : E := stdOrthonormalBasis ℝ E i
      have hnat := VectorMeasure.map_integral_comp_eq_integral_mapRangeL
        (vecCoordSignedMeasure q i)
        (vectorMeasure_integrable_of_bounded (vecCoordSignedMeasure q i)
          Φ.continuous.aestronglyMeasurable (fun z ↦ Φ.norm_coe_le_norm z))
        (innerSL ℝ eᵢ)
        (ContinuousLinearMap.toSpanSingleton ℝ eᵢ)
        (ContinuousLinearMap.id ℝ ℝ)
        (B := ContinuousLinearMap.mul ℝ ℝ)
        (B' := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
        (fun x y ↦ show ⟪eᵢ, x⟫ * y = ⟪x, y • eᵢ⟫ by
          rw [real_inner_smul_right, real_inner_comm, mul_comm])
      simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply] at hnat
      have hψ_int : (vecCoordSignedMeasure q i).Integrable (fun z ↦ ⟪eᵢ, Φ z⟫) :=
        vectorMeasure_integrable_of_bounded _
          ((continuous_const.inner Φ.continuous).aestronglyMeasurable)
          (fun z ↦ (abs_real_inner_le_norm eᵢ (Φ z)).trans (by
            rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, one_mul]
            exact Φ.norm_coe_le_norm z))
      have hsplit := VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
        (vecCoordSignedMeasure q i) hψ_int
      dsimp only [eᵢ] at hsplit
      rw [← hnat, hsplit]
      simp_rw [real_inner_comm (stdOrthonormalBasis ℝ E i)]
    simp_rw [hsum]
    let term (k : ι) (i : Fin (Module.finrank ℝ E)) : ℝ :=
      (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
          ∂(vecCoordSignedMeasure (qs k) i).toJordanDecomposition.posPart) -
        (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
          ∂(vecCoordSignedMeasure (qs k) i).toJordanDecomposition.negPart)
    let lim (i : Fin (Module.finrank ℝ E)) : ℝ :=
      (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
          ∂(vecCoordSignedMeasure q₀ i).toJordanDecomposition.posPart) -
        (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
          ∂(vecCoordSignedMeasure q₀ i).toJordanDecomposition.negPart)
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun k ↦ term k i) F (𝓝 (lim i)) := fun i ↦ by
      let ψ : (E × E) →ᵇ ℝ :=
        { toFun := fun z ↦ ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
          continuous_toFun := Φ.continuous.inner continuous_const
          map_bounded' := ⟨2 * ‖Φ‖, fun z₁ z₂ ↦ by
            rw [Real.dist_eq, ← inner_sub_left]
            exact (abs_real_inner_le_norm _ _).trans (by
              rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one]
              exact (norm_sub_le _ _).trans
                (by linarith [Φ.norm_coe_le_norm z₁, Φ.norm_coe_le_norm z₂]))⟩ }
      exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hq i).1) ψ).sub
        ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hq i).2) ψ)
    suffices ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Tendsto (fun k ↦ ∑ i ∈ s, term k i) F (𝓝 (∑ i ∈ s, lim i)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hterm a).add ih

end BimartingaleMeasurePairTop

/-! ### Vector coupling spaces `Q(μ, ν)`, `ΓQ(μ, ν)`, and bi-martingale plans -/

section BiMartingaleDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The vector-valued coupling space
$Q(\mu, \nu) = \{ q \in \mathcal{M}(E \times E; E) : \pi_1 \# q = x\mu,\ \pi_2 \# q = y\nu \}$. -/
def couplingSpaceQ (μ ν : Measure E) : Set (VectorMeasure (E × E) E) :=
  { q : VectorMeasure (E × E) E |
    q.map Prod.fst = μ.withDensityᵥ (id : E → E) ∧
      q.map Prod.snd = ν.withDensityᵥ (id : E → E) }

/-- Definitional characterization of membership in `couplingSpaceQ`. -/
@[simp, grind =] lemma mem_couplingSpaceQ_iff {μ ν : Measure E}
    {q : VectorMeasure (E × E) E} :
    q ∈ couplingSpaceQ μ ν ↔
      q.map Prod.fst = μ.withDensityᵥ (id : E → E) ∧
        q.map Prod.snd = ν.withDensityᵥ (id : E → E) := Iff.rfl

/-- The convex admissible set of bi-martingale measure pairs
$\Gamma Q(\mu, \nu) = \{ (\gamma, q) \in \Gamma(\mu, \nu) \times Q(\mu, \nu) : q \ll \gamma \}$. -/
def bimartingalePairs (μ ν : Measure E) : Set (Measure (E × E) × VectorMeasure (E × E) E) :=
  { p | TauCeti.IsCoupling p.1 μ ν ∧ p.2 ∈ couplingSpaceQ μ ν ∧
    p.2 ≪ᵥ p.1.toENNRealVectorMeasure }

/-- Characterization of membership in `bimartingalePairs`. -/
@[simp, grind =] lemma mem_bimartingalePairs_iff {μ ν : Measure E}
    {p : Measure (E × E) × VectorMeasure (E × E) E} :
    p ∈ bimartingalePairs μ ν ↔
      TauCeti.IsCoupling p.1 μ ν ∧ p.2 ∈ couplingSpaceQ μ ν ∧
        p.2 ≪ᵥ p.1.toENNRealVectorMeasure := Iff.rfl

/-- A coupling `γ ∈ Γ(μ, ν)` is a **bi-martingale plan** with respect to a Borel coupling map
`ζ : E × E → E` if `ζ ∈ L¹(γ)` and both pushforwards `(π_1, ζ)_# γ` and `(π_2, ζ)_# γ` are
classical martingale plans. -/
def IsBimartingale (γ : Measure (E × E)) (ζ : E × E → E) (μ ν : Measure E) : Prop :=
  TauCeti.IsCoupling γ μ ν ∧ Measurable ζ ∧ Integrable ζ γ ∧
    IsMartingaleCouplingMeasure (γ.map fun p : E × E ↦ (p.1, ζ p)) μ (γ.map ζ) ∧
    IsMartingaleCouplingMeasure (γ.map fun p : E × E ↦ (p.2, ζ p)) ν (γ.map ζ)

/-- Definitional unfolding of `IsBimartingale`. -/
lemma isBimartingale_def (γ : Measure (E × E)) (ζ : E × E → E) (μ ν : Measure E) :
    IsBimartingale γ ζ μ ν =
      (TauCeti.IsCoupling γ μ ν ∧ Measurable ζ ∧ Integrable ζ γ ∧
        IsMartingaleCouplingMeasure (γ.map fun p : E × E ↦ (p.1, ζ p)) μ (γ.map ζ) ∧
        IsMartingaleCouplingMeasure (γ.map fun p : E × E ↦ (p.2, ζ p)) ν (γ.map ζ)) := by
  unfold IsBimartingale; rfl

end BiMartingaleDefs

section BiMartingaleSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Characterization of the left martingale pushforward `(π_1, ζ)_# γ` via disintegration along
`γ.condKernel`. -/
private lemma isMartingaleCouplingMeasure_map_fst_iff
    {γ : Measure (E × E)} [IsFiniteMeasure γ] {ζ : E × E → E} {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hcoup : TauCeti.IsCoupling γ μ ν)
    (hζ_meas : Measurable ζ) (hζ_int : Integrable ζ γ) :
    IsMartingaleCouplingMeasure (γ.map fun p : E × E ↦ (p.1, ζ p)) μ (γ.map ζ) ↔
      (∀ᵐ x ∂μ, ∫ y : E, ζ (x, y) ∂(γ.condKernel x) = x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hT_meas : Measurable (fun p : E × E ↦ (p.1, ζ p)) := measurable_fst.prodMk hζ_meas
  let γ₁ : Measure (E × E) := γ.map fun p : E × E ↦ (p.1, ζ p)
  let ρ : Measure E := γ.map ζ
  have hcoup₁ : TauCeti.IsCoupling γ₁ μ ρ := by
    refine ⟨?_, ?_⟩
    · dsimp only [γ₁]
      rw [Measure.fst, Measure.map_map measurable_fst hT_meas]
      exact hcoup.fst_eq
    · dsimp only [γ₁, ρ]
      rw [Measure.snd, Measure.map_map measurable_snd hT_meas]
      rfl
  have hρ_int : Integrable (id : E → E) ρ :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hζ_meas.aemeasurable).mpr hζ_int
  have hγ_κ : μ ⊗ₘ γ.condKernel = γ := hcoup.compProd_condKernel
  have hζ_κ : Integrable ζ (μ ⊗ₘ γ.condKernel) := by simpa only [hγ_κ] using hζ_int
  have hg_int : Integrable (fun x ↦ ∫ y : E, ζ (x, y) ∂(γ.condKernel x)) μ := by
    rw [Measure.compProd] at hζ_κ
    simpa using hζ_κ.integral_compProd
  have hset_eq : ∀ s : Set E, MeasurableSet s →
      ∫ z in s ×ˢ Set.univ, z.2 ∂γ₁ = ∫ x in s, (∫ y : E, ζ (x, y) ∂(γ.condKernel x)) ∂μ :=
    fun s hs ↦ by
      dsimp only [γ₁]
      rw [setIntegral_map (hs.prod MeasurableSet.univ) continuous_snd.aestronglyMeasurable
        hT_meas.aemeasurable]
      rw [show (fun p : E × E ↦ (p.1, ζ p)) ⁻¹' (s ×ˢ Set.univ) = s ×ˢ Set.univ by ext; simp]
      conv_lhs => rw [← hγ_κ]
      simpa only [Measure.restrict_univ] using
        Measure.setIntegral_compProd hs MeasurableSet.univ hζ_κ.integrableOn
  rw [isMartingaleCouplingMeasure_iff_forall_setIntegral_eq]
  constructor
  · intro hset
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hg_int.integrableOn) (fun _ _ _ ↦ hμ.integrable_id.integrableOn)
      fun s hs _ ↦ ?_
    exact (hset_eq s hs).symm.trans (hset.2.2.2.2 s hs)
  · intro hae
    refine ⟨hcoup₁, inferInstance, hμ.integrable_id, hρ_int, fun s hs ↦ ?_⟩
    rw [hset_eq s hs]
    exact setIntegral_congr_ae hs (hae.mono fun _ hx _ ↦ hx)

/-- Characterization of `(π_1, ζ)_# γ ∈ Γ_M(μ, ζ_# γ)` via bounded Borel inner-product tests. -/
private lemma isMartingaleCouplingMeasure_map_fst_iff_bounded_inner
    {γ : Measure (E × E)} {ζ : E × E → E} {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hcoup : TauCeti.IsCoupling γ μ ν)
    (hζ_meas : Measurable ζ) (hζ_int : Integrable ζ γ) :
    IsMartingaleCouplingMeasure (γ.map fun p : E × E ↦ (p.1, ζ p)) μ (γ.map ζ) ↔
      ∀ Φ : E → E, Measurable Φ → (∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C) →
        ∫ p : E × E, ⟪Φ p.1, ζ p - p.1⟫ ∂γ = 0 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have hT_meas : Measurable (fun p : E × E ↦ (p.1, ζ p)) := measurable_fst.prodMk hζ_meas
  have hcoup₁ : TauCeti.IsCoupling (γ.map fun p : E × E ↦ (p.1, ζ p)) μ (γ.map ζ) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hT_meas]; exact hcoup.fst_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hT_meas]; rfl⟩
  have hρ_prob : IsProbabilityMeasure (γ.map ζ) :=
    (Measure.isProbabilityMeasure_map_iff hζ_meas.aemeasurable).mpr hcoup.isProbabilityMeasure
  have hρ_int : Integrable (id : E → E) (γ.map ζ) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hζ_meas.aemeasurable).mpr hζ_int
  have hρ : HasFiniteFirstMoment (γ.map ζ) :=
    hasFiniteFirstMoment_iff.mpr ⟨hρ_prob, hρ_int⟩
  rw [isMartingaleCouplingMeasure_iff_forall_bounded_inner hμ hρ]
  simp only [hcoup₁, true_and]
  refine forall_congr' fun Φ ↦ forall_congr' fun hΦ ↦ forall_congr' fun ⟨C, hC⟩ ↦ ?_
  have hint : AEStronglyMeasurable (fun q : E × E ↦ ⟪Φ q.1, q.2 - q.1⟫)
      (γ.map fun p : E × E ↦ (p.1, ζ p)) :=
    (hΦ.comp measurable_fst).aestronglyMeasurable.inner
      (measurable_snd.sub measurable_fst).aestronglyMeasurable
  rw [integral_map hT_meas.aemeasurable hint]

/-- Disintegration characterization of `IsBimartingale`:
$\int_E \zeta(x, y)\,\gamma_x(\mathrm{d}y) = x$ $\mu$-a.e. and
$\int_E \zeta(x, y)\,\gamma_y(\mathrm{d}x) = y$ $\nu$-a.e. -/
theorem isBimartingale_iff_disintegration {γ : Measure (E × E)} [IsFiniteMeasure γ]
    {ζ : E × E → E} {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ)
    (hν : HasFiniteFirstMoment ν) :
    IsBimartingale γ ζ μ ν ↔
      TauCeti.IsCoupling γ μ ν ∧ Measurable ζ ∧ Integrable ζ γ ∧
        (∀ᵐ x ∂μ, ∫ y : E, ζ (x, y) ∂(γ.condKernel x) = x) ∧
        (∀ᵐ y ∂ν, ∫ x : E, ζ (x, y) ∂((γ.map Prod.swap).condKernel y) = y) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [isBimartingale_def]
  refine and_congr_right fun hcoup ↦ and_congr_right fun hζ_meas ↦
    and_congr_right fun hζ_int ↦ ?_
  have hcoup_swap : TauCeti.IsCoupling (γ.map Prod.swap) ν μ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hcoup.snd_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hcoup.fst_eq⟩
  have hζ_swap_meas : Measurable (ζ ∘ Prod.swap) := hζ_meas.comp measurable_swap
  have hζ_swap_int : Integrable (ζ ∘ Prod.swap) (γ.map Prod.swap) :=
    (integrable_map_measure hζ_swap_meas.aestronglyMeasurable measurable_swap.aemeasurable).mpr
      (by simpa [Function.comp_def] using hζ_int)
  have hmap1 : (γ.map Prod.swap).map (fun p : E × E ↦ (p.1, (ζ ∘ Prod.swap) p)) =
      γ.map (fun p : E × E ↦ (p.2, ζ p)) := by
    rw [Measure.map_map (measurable_fst.prodMk hζ_swap_meas) measurable_swap]
    congr 1
  have hmap2 : (γ.map Prod.swap).map (ζ ∘ Prod.swap) = γ.map ζ := by
    rw [Measure.map_map hζ_swap_meas measurable_swap]
    congr 1
  rw [isMartingaleCouplingMeasure_map_fst_iff hμ hcoup hζ_meas hζ_int, ← hmap1, ← hmap2,
    isMartingaleCouplingMeasure_map_fst_iff hν hcoup_swap hζ_swap_meas hζ_swap_int]
  simp only [Function.comp_apply, Prod.swap_prod_mk]

/-- Equivalence between `IsBimartingale γ ζ μ ν` and `(γ, γ.withDensityᵥ ζ) ∈ ΓQ(μ, ν)`. -/
theorem isBimartingale_iff_mem_bimartingalePairs {γ : Measure (E × E)} {ζ : E × E → E}
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hζ_meas : Measurable ζ) (hζ_int : Integrable ζ γ) :
    IsBimartingale γ ζ μ ν ↔ (γ, γ.withDensityᵥ ζ) ∈ bimartingalePairs μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [isBimartingale_def, mem_bimartingalePairs_iff, mem_couplingSpaceQ_iff]
  refine and_congr_right fun hcoup ↦ ?_
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have h_ac : γ.withDensityᵥ ζ ≪ᵥ γ.toENNRealVectorMeasure :=
    withDensityᵥ_absolutelyContinuous_toENNReal γ ζ
  simp only [hζ_meas, hζ_int, h_ac, true_and, and_true]
  have hT1_meas : Measurable (fun p : E × E ↦ (p.1, ζ p)) := measurable_fst.prodMk hζ_meas
  have hT2_meas : Measurable (fun p : E × E ↦ (p.2, ζ p)) := measurable_snd.prodMk hζ_meas
  have hcoup₁ : TauCeti.IsCoupling (γ.map fun p : E × E ↦ (p.1, ζ p)) μ (γ.map ζ) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hT1_meas]; exact hcoup.fst_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hT1_meas]; rfl⟩
  have hcoup₂ : TauCeti.IsCoupling (γ.map fun p : E × E ↦ (p.2, ζ p)) ν (γ.map ζ) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hT2_meas]; exact hcoup.snd_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hT2_meas]; rfl⟩
  have hρ_int : Integrable (id : E → E) (γ.map ζ) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hζ_meas.aemeasurable).mpr hζ_int
  have hfinμ : IsFiniteMeasure μ := inferInstance
  have hfinν : IsFiniteMeasure ν := inferInstance
  rw [isMartingaleCouplingMeasure_iff_forall_setIntegral_eq,
    isMartingaleCouplingMeasure_iff_forall_setIntegral_eq]
  simp only [hcoup₁, hcoup₂, hfinμ, hfinν, hμ.integrable_id, hν.integrable_id, hρ_int, true_and]
  have h1 : (∀ s : Set E, MeasurableSet s →
        ∫ z in s ×ˢ Set.univ, z.2 ∂(γ.map fun p : E × E ↦ (p.1, ζ p)) = ∫ x in s, x ∂μ) ↔
      (γ.withDensityᵥ ζ).map Prod.fst = μ.withDensityᵥ id := by
    rw [VectorMeasure.ext_iff]
    refine forall_congr' fun s ↦ forall_congr' fun hs ↦ ?_
    rw [VectorMeasure.map_apply _ measurable_fst hs,
      withDensityᵥ_apply hζ_int (measurable_fst hs), withDensityᵥ_apply hμ.integrable_id hs,
      setIntegral_map (hs.prod MeasurableSet.univ) continuous_snd.aestronglyMeasurable
        hT1_meas.aemeasurable,
      show (fun p : E × E ↦ (p.1, ζ p)) ⁻¹' (s ×ˢ Set.univ) = Prod.fst ⁻¹' s by ext; simp]
    rfl
  have h2 : (∀ s : Set E, MeasurableSet s →
        ∫ z in s ×ˢ Set.univ, z.2 ∂(γ.map fun p : E × E ↦ (p.2, ζ p)) = ∫ y in s, y ∂ν) ↔
      (γ.withDensityᵥ ζ).map Prod.snd = ν.withDensityᵥ id := by
    rw [VectorMeasure.ext_iff]
    refine forall_congr' fun s ↦ forall_congr' fun hs ↦ ?_
    rw [VectorMeasure.map_apply _ measurable_snd hs,
      withDensityᵥ_apply hζ_int (measurable_snd hs), withDensityᵥ_apply hν.integrable_id hs,
      setIntegral_map (hs.prod MeasurableSet.univ) continuous_snd.aestronglyMeasurable
        hT2_meas.aemeasurable,
      show (fun p : E × E ↦ (p.2, ζ p)) ⁻¹' (s ×ˢ Set.univ) = Prod.snd ⁻¹' s by ext; simp]
    rfl
  exact and_congr h1 h2

/-- Test-function characterization of
`(γ, q) ∈ ΓQ(μ, ν)` for `q = γ.withDensityᵥ ζ`. -/
theorem bimartingalePairs_iff_moment_martingale {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hqγ : q ≪ᵥ γ.toENNRealVectorMeasure) :
    (γ, q) ∈ bimartingalePairs μ ν ↔
      TauCeti.IsCoupling γ μ ν ∧
        (∀ Φ : E → E, Measurable Φ → (∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C) →
          ∫ p : E × E, ⟪Φ p.1, vecRnDeriv q γ p - p.1⟫ ∂γ = 0) ∧
        (∀ Ψ : E → E, Measurable Ψ → (∃ C : ℝ, ∀ y, ‖Ψ y‖ ≤ C) →
          ∫ p : E × E, ⟪Ψ p.2, vecRnDeriv q γ p - p.2⟫ ∂γ = 0) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  constructor
  · intro hmem
    have hcoup : TauCeti.IsCoupling γ μ ν := hmem.1
    have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    have hq_eq : γ.withDensityᵥ (vecRnDeriv q γ) = q :=
      (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq q γ).mp hqγ
    have hbm : IsBimartingale γ (vecRnDeriv q γ) μ ν :=
      (isBimartingale_iff_mem_bimartingalePairs hμ hν
        (measurable_vecRnDeriv q γ) (integrable_vecRnDeriv q γ)).mpr (by rwa [hq_eq])
    rw [isBimartingale_def] at hbm
    have hcoup_swap : TauCeti.IsCoupling (γ.map Prod.swap) ν μ :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hcoup.snd_eq,
       by rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hcoup.fst_eq⟩
    have hζ_swap_meas : Measurable (vecRnDeriv q γ ∘ Prod.swap) :=
      (measurable_vecRnDeriv q γ).comp measurable_swap
    have hζ_swap_int : Integrable (vecRnDeriv q γ ∘ Prod.swap) (γ.map Prod.swap) :=
      (integrable_map_measure hζ_swap_meas.aestronglyMeasurable
        measurable_swap.aemeasurable).mpr
        (by simpa [Function.comp_def] using integrable_vecRnDeriv q γ)
    have hm1 := (isMartingaleCouplingMeasure_map_fst_iff_bounded_inner hμ hcoup
      (measurable_vecRnDeriv q γ) (integrable_vecRnDeriv q γ)).mp hbm.2.2.2.1
    have hmap1 : (γ.map Prod.swap).map (fun p : E × E ↦ (p.1, (vecRnDeriv q γ ∘ Prod.swap) p)) =
        γ.map (fun p : E × E ↦ (p.2, vecRnDeriv q γ p)) := by
      rw [Measure.map_map (measurable_fst.prodMk hζ_swap_meas) measurable_swap]; congr 1
    have hmap2 : (γ.map Prod.swap).map (vecRnDeriv q γ ∘ Prod.swap) = γ.map (vecRnDeriv q γ) := by
      rw [Measure.map_map hζ_swap_meas measurable_swap]; congr 1
    have hm2' := (isMartingaleCouplingMeasure_map_fst_iff_bounded_inner hν hcoup_swap
      hζ_swap_meas hζ_swap_int).mp (by simpa only [hmap1, hmap2] using hbm.2.2.2.2)
    refine ⟨hcoup, hm1, fun Ψ hΨ hC ↦ ?_⟩
    have := hm2' Ψ hΨ hC
    rw [integral_map measurable_swap.aemeasurable] at this
    · simpa [Function.comp_def] using this
    · exact (hΨ.comp measurable_fst).aestronglyMeasurable.inner
        (hζ_swap_meas.sub measurable_fst).aestronglyMeasurable
  · rintro ⟨hcoup, hm1, hm2⟩
    have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
    have hq_eq : γ.withDensityᵥ (vecRnDeriv q γ) = q :=
      (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq q γ).mp hqγ
    rw [← hq_eq]
    refine (isBimartingale_iff_mem_bimartingalePairs hμ hν
      (measurable_vecRnDeriv q γ) (integrable_vecRnDeriv q γ)).mp ?_
    rw [isBimartingale_def]
    have hcoup_swap : TauCeti.IsCoupling (γ.map Prod.swap) ν μ :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hcoup.snd_eq,
       by rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hcoup.fst_eq⟩
    have hζ_swap_meas : Measurable (vecRnDeriv q γ ∘ Prod.swap) :=
      (measurable_vecRnDeriv q γ).comp measurable_swap
    have hζ_swap_int : Integrable (vecRnDeriv q γ ∘ Prod.swap) (γ.map Prod.swap) :=
      (integrable_map_measure hζ_swap_meas.aestronglyMeasurable
        measurable_swap.aemeasurable).mpr
        (by simpa [Function.comp_def] using integrable_vecRnDeriv q γ)
    have hmap1 : (γ.map Prod.swap).map (fun p : E × E ↦ (p.1, (vecRnDeriv q γ ∘ Prod.swap) p)) =
        γ.map (fun p : E × E ↦ (p.2, vecRnDeriv q γ p)) := by
      rw [Measure.map_map (measurable_fst.prodMk hζ_swap_meas) measurable_swap]; congr 1
    have hmap2 : (γ.map Prod.swap).map (vecRnDeriv q γ ∘ Prod.swap) = γ.map (vecRnDeriv q γ) := by
      rw [Measure.map_map hζ_swap_meas measurable_swap]; congr 1
    refine ⟨hcoup, measurable_vecRnDeriv q γ, integrable_vecRnDeriv q γ, ?_, ?_⟩
    · exact (isMartingaleCouplingMeasure_map_fst_iff_bounded_inner hμ hcoup
        (measurable_vecRnDeriv q γ) (integrable_vecRnDeriv q γ)).mpr hm1
    · rw [← hmap1, ← hmap2]
      refine (isMartingaleCouplingMeasure_map_fst_iff_bounded_inner hν hcoup_swap
        hζ_swap_meas hζ_swap_int).mpr fun Ψ hΨ hC ↦ ?_
      rw [integral_map measurable_swap.aemeasurable
        ((hΨ.comp measurable_fst).aestronglyMeasurable.inner
          (hζ_swap_meas.sub measurable_fst).aestronglyMeasurable)]
      simpa [Function.comp_def] using hm2 Ψ hΨ hC

/-- Linear-growth test-function extension of `bimartingalePairs_iff_moment_martingale` when
`μ, ν ∈ P₂` and `vecRnDeriv q γ ∈ L²(γ)`. -/
theorem bimartingalePairs_linear_test {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    {μ ν : Measure E} (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hq : (γ, q) ∈ bimartingalePairs μ ν)
    (hζ2 : MemLp (vecRnDeriv q γ) 2 γ)
    {Φ : E → E} (hΦ : Measurable Φ) (hΦ_bd : ∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C * (1 + ‖x‖)) :
    ∫ p : E × E, ⟪Φ p.1, vecRnDeriv q γ p - p.1⟫ ∂γ = 0 ∧
      ∫ p : E × E, ⟪Φ p.2, vecRnDeriv q γ p - p.2⟫ ∂γ = 0 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hcoup : TauCeti.IsCoupling γ μ ν := hq.1
  have : IsFiniteMeasure γ := hcoup.isFiniteMeasure
  have hq_eq : γ.withDensityᵥ (vecRnDeriv q γ) = q :=
    (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq q γ).mp hq.2.2
  have hbm := (isBimartingale_iff_mem_bimartingalePairs hμ hν
    (measurable_vecRnDeriv q γ) (integrable_vecRnDeriv q γ)).mpr (by rwa [hq_eq])
  rw [isBimartingale_def] at hbm
  have hρ_prob : IsProbabilityMeasure (γ.map (vecRnDeriv q γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vecRnDeriv q γ).aemeasurable).mpr
      hcoup.isProbabilityMeasure
  have hρ_int : Integrable (id : E → E) (γ.map (vecRnDeriv q γ)) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable
      (measurable_vecRnDeriv q γ).aemeasurable).mpr (integrable_vecRnDeriv q γ)
  have hρ : HasFiniteFirstMoment (γ.map (vecRnDeriv q γ)) :=
    hasFiniteFirstMoment_iff.mpr ⟨hρ_prob, hρ_int⟩
  have hρ2 : MemLp (id : E → E) 2 (γ.map (vecRnDeriv q γ)) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      (measurable_vecRnDeriv q γ).aemeasurable).mpr hζ2
  have hT1_meas : Measurable (fun p : E × E ↦ (p.1, vecRnDeriv q γ p)) :=
    measurable_fst.prodMk (measurable_vecRnDeriv q γ)
  have hT2_meas : Measurable (fun p : E × E ↦ (p.2, vecRnDeriv q γ p)) :=
    measurable_snd.prodMk (measurable_vecRnDeriv q γ)
  have ht1 := ((isMartingaleCouplingMeasure_iff_forall_linear_inner hμ hρ hμ2 hρ2).mp
    hbm.2.2.2.1).2 Φ hΦ hΦ_bd
  have ht2 := ((isMartingaleCouplingMeasure_iff_forall_linear_inner hν hρ hν2 hρ2).mp
    hbm.2.2.2.2).2 Φ hΦ hΦ_bd
  have hint_aesm : AEStronglyMeasurable (fun q' : E × E ↦ ⟪Φ q'.1, q'.2 - q'.1⟫)
      (γ.map fun p : E × E ↦ (p.1, vecRnDeriv q γ p)) :=
    (hΦ.comp measurable_fst).aestronglyMeasurable.inner
      (measurable_snd.sub measurable_fst).aestronglyMeasurable
  have hint_aesm2 : AEStronglyMeasurable (fun q' : E × E ↦ ⟪Φ q'.1, q'.2 - q'.1⟫)
      (γ.map fun p : E × E ↦ (p.2, vecRnDeriv q γ p)) :=
    (hΦ.comp measurable_fst).aestronglyMeasurable.inner
      (measurable_snd.sub measurable_fst).aestronglyMeasurable
  rw [integral_map hT1_meas.aemeasurable hint_aesm] at ht1
  rw [integral_map hT2_meas.aemeasurable hint_aesm2] at ht2
  exact ⟨ht1, ht2⟩

/-- The universal feasible bi-martingale pair
$(\mu \otimes \nu, (x + y - [\mu])\,(\mu \otimes \nu)) \in \Gamma Q(\mu, \nu)$
for probabilities with equal barycenters `measureMean μ = measureMean ν`. -/
@[expose] noncomputable def universalBimartingalePair (μ ν : Measure E) :
    Measure (E × E) × VectorMeasure (E × E) E :=
  (μ.prod ν, (μ.prod ν).withDensityᵥ fun p : E × E ↦ p.1 + p.2 - measureMean μ)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `universalBimartingalePair`. -/
lemma universalBimartingalePair_def (μ ν : Measure E) :
    universalBimartingalePair μ ν =
      (μ.prod ν, (μ.prod ν).withDensityᵥ fun p : E × E ↦ p.1 + p.2 - measureMean μ) :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- First coordinate of `universalBimartingalePair`. -/
@[simp] lemma universalBimartingalePair_fst (μ ν : Measure E) :
    (universalBimartingalePair μ ν).1 = μ.prod ν :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Second coordinate of `universalBimartingalePair`. -/
@[simp] lemma universalBimartingalePair_snd (μ ν : Measure E) :
    (universalBimartingalePair μ ν).2 =
      (μ.prod ν).withDensityᵥ fun p : E × E ↦ p.1 + p.2 - measureMean μ :=
  rfl

lemma universalBimartingalePair_mem {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : measureMean μ = measureMean ν) :
    universalBimartingalePair μ ν ∈ bimartingalePairs μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hμ_id : Integrable (fun x : E ↦ x) μ := hμ.integrable_id
  have hν_id : Integrable (fun y : E ↦ y) ν := hν.integrable_id
  let ζ : E × E → E := fun p ↦ p.1 + p.2 - measureMean μ
  have hζ_meas : Measurable ζ := (measurable_fst.add measurable_snd).sub measurable_const
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hζ_int : Integrable ζ (μ.prod ν) :=
    ((hcoup.integrable_comp_fst hμ.integrable_id).add
      (hcoup.integrable_comp_snd hν.integrable_id)).sub (integrable_const _)
  have hζ_swap_int : Integrable (fun p : E × E ↦ ζ p.swap) (ν.prod μ) := by
    rw [← Measure.prod_swap]
    exact (integrable_map_measure (hζ_meas.comp measurable_swap).aestronglyMeasurable
      measurable_swap.aemeasurable).mpr (by simpa [Function.comp_def] using hζ_int)
  rw [universalBimartingalePair, mem_bimartingalePairs_iff, mem_couplingSpaceQ_iff]
  refine ⟨hcoup, ⟨?_, ?_⟩, withDensityᵥ_absolutelyContinuous_toENNReal (μ.prod ν) ζ⟩
  · rw [VectorMeasure.ext_iff]
    intro s hs
    rw [VectorMeasure.map_apply _ measurable_fst hs,
      withDensityᵥ_apply hζ_int (measurable_fst hs), withDensityᵥ_apply hμ.integrable_id hs,
      show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext; simp,
      setIntegral_prod ζ hζ_int.integrableOn]
    refine setIntegral_congr_fun hs fun x _ ↦ ?_
    rw [Measure.restrict_univ, show (fun y : E ↦ x + y - measureMean μ) =
        fun y ↦ (x - measureMean μ) + y by ext y; abel]
    rw [integral_add (integrable_const _) hν_id, integral_const, probReal_univ,
      one_smul, ← measureMean_def, ← hmean]
    change x - measureMean μ + measureMean μ = x
    abel
  · rw [VectorMeasure.ext_iff]
    intro s hs
    rw [VectorMeasure.map_apply _ measurable_snd hs,
      withDensityᵥ_apply hζ_int (measurable_snd hs), withDensityᵥ_apply hν.integrable_id hs,
      show Prod.snd ⁻¹' s = Set.univ ×ˢ s by ext; simp,
      ← setIntegral_prod_swap Set.univ s ζ,
      setIntegral_prod (fun p : E × E ↦ ζ p.swap) hζ_swap_int.integrableOn]
    refine setIntegral_congr_fun hs fun y _ ↦ ?_
    rw [Measure.restrict_univ, show (fun x : E ↦ ζ (y, x).swap) =
        fun x ↦ x + (y - measureMean μ) by ext x; simp [ζ]; abel]
    rw [integral_add hμ_id (integrable_const _), integral_const, probReal_univ,
      one_smul, ← measureMean_def]
    change measureMean μ + (y - measureMean μ) = y
    abel

lemma bimartingalePairs_nonempty {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : measureMean μ = measureMean ν) :
    (bimartingalePairs μ ν).Nonempty :=
  ⟨universalBimartingalePair μ ν, universalBimartingalePair_mem hμ hν hmean⟩

end BiMartingaleSets

end Papers.arxiv_2510_27451
