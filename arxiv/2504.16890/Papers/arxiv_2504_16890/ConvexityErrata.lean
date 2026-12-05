module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2504_16890.Defs
public import TauCeti.Analysis.GradientFlow.EVI.Basic
public import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic
public import TauCeti.Analysis.GradientFlow.Slope
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.MeasureTheory.Function.CurveAction.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

/-!
# Case-2 Refutations of Subsection 3.1 Convexity and Convergence Claims

Exact counterexamples refuting all three claims in Subsection 3.1 (`subsec:convexity`) of
*Computing Optimal Transport Plans via Min-Max Gradient Flows* (`arXiv:2504.16890`).

## Main declarations

* `Papers.arxiv_2504_16890.lem_entropy_displ_cvx_fst_ac_false`: refutation of `0`-displacement
  convexity for `marginalEntropyFst` over `ρ₀, ρ₁ ≪ volume`.
* `Papers.arxiv_2504_16890.lem_entropy_displ_cvx_snd_ac_false`: refutation of `0`-displacement
  convexity for `marginalEntropySnd` over `ρ₀, ρ₁ ≪ volume`.
* `Papers.arxiv_2504_16890.lem_entropy_displ_cvx_false`: refutation of
  `IsDisplacementConvexPaper 0` and `IsDisplacementConvex 0` for `marginalEntropyFst`, `Snd`.
* `Papers.arxiv_2504_16890.thm_displacement_convexity_E_concrete_false`: concrete counterexample
  (`c = 0`, `μ = ν = N(0, 1)`, `Λ = 1`, `λ̃ = 0`, `λ = 1`) for `IsDisplacementConvexPaper`/`_`.
* `Papers.arxiv_2504_16890.thm_displacement_convexity_E_false`: universal refutation of
  `thm:displacement_convexity_E` under `AssumpAdmissible`, `AssumpConvex`, `0 < Λ`, `0 < λ̃ + Λλ`.
* `Papers.arxiv_2504_16890.thm_cv_unique_minimizer_false`: refutation of unique minimizer for
  `entropicEnergy` under `AssumpAdmissible`, `AssumpConvex`, `0 < Λ`, `0 < λ̃ + Λ * λ`.
* `Papers.arxiv_2504_16890.thm_cv_literal_bound_false`: refutation of the literal printed bound
  `W₂(ρ(t), ρ̄) ≤ exp(-rate * t) W₂(ρ(t), ρ(0))` at `t = 0` for `ρ(0) ≠ ρ̄`.
* `Papers.arxiv_2504_16890.thm_cv_stationary_contraction_false`: stationary Gaussian example
  `η = N(0, 1/2)`, `ρ₀ = η ⊗ η`, `ρ̄ = diag(η)`, `c(x, y) = (‖x‖^2 + ‖y‖^2)/2`, `μ = ν = N(0, 1)`.

## Source correspondence

* Section 3.1 (`lem:entropy_displ_cvx`, `arxiv.tex:203-205`):
  `lem_entropy_displ_cvx_fst_ac_false`, `lem_entropy_displ_cvx_snd_ac_false`,
  `lem_entropy_displ_cvx_false`.
* Section 3.1 (`thm:displacement_convexity_E`, `arxiv.tex:227-229`):
  `thm_displacement_convexity_E_concrete_false`, `thm_displacement_convexity_E_false`.
* Section 3.1 (`thm:cv`, `arxiv.tex:238-243`):
  `thm_cv_unique_minimizer_false`, `thm_cv_literal_bound_false`,
  `thm_cv_stationary_contraction_false`.

## Formalization Notes

* `lem:entropy_displ_cvx` (`arxiv.tex:203-205`) fails because the `x`-projection of a joint optimal
  coupling need not be optimal between the first marginals; two-rectangle transport swaps vertical
  layers horizontally, raising `marginalEntropyFst` by `log 2` at `s = 1/2`.
* `thm:displacement_convexity_E` (`arxiv.tex:227-229`) fails because the `log 2` entropy jump
  dominates the `O(0.01)` Gaussian potential and quadratic distance terms.
* `thm:cv` (`arxiv.tex:238-243`) fails for `c(x, y) = (‖x‖^2 + ‖y‖^2) / 2`: `E` depends only on the
  marginals, so every coupling of `(η, η)` minimizes `E`, violating uniqueness and contraction.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_16890

/-! ### 1D and 2D coordinate bridges and Lebesgue-volume helpers -/

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)
private abbrev W2 : Type := WithLp 2 (E1 × E1)

private def coordEquiv : E1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖; rw [Real.norm_eq_abs, PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma coordEquiv_apply (x : E1) : coordEquiv x = x 0 := rfl
private lemma coordEquiv_symm_apply (t : ℝ) (i : Fin 1) : coordEquiv.symm t i = t := rfl
private lemma norm_sq_e1 (x : E1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [← coordEquiv.norm_map x, coordEquiv_apply, Real.norm_eq_abs, sq_abs]
private def xCoordCLM : W2 →L[ℝ] ℝ :=
  coordEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp (jointProjLeft 1 1)
private def yCoordCLM : W2 →L[ℝ] ℝ :=
  coordEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp (jointProjRight 1 1)
private lemma xCoordCLM_apply (z : W2) : xCoordCLM z = (WithLp.ofLp z).1 0 := by
  rw [xCoordCLM, ContinuousLinearMap.comp_apply, jointProjLeft_apply]; rfl
private lemma yCoordCLM_apply (z : W2) : yCoordCLM z = (WithLp.ofLp z).2 0 := by
  rw [yCoordCLM, ContinuousLinearMap.comp_apply, jointProjRight_apply]; rfl
private def coordWEquiv : W2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (E1 × E1)).symm.trans
    (coordEquiv.toMeasurableEquiv.prodCongr coordEquiv.toMeasurableEquiv)
private lemma coordWEquiv_apply (z : W2) :
    coordWEquiv z = ((WithLp.ofLp z).1 0, (WithLp.ofLp z).2 0) := rfl
private lemma measurePreserving_coordWEquiv : MeasurePreserving coordWEquiv volume volume := by
  have h2 : MeasurePreserving
      (Prod.map (coordEquiv.toMeasurableEquiv : E1 → ℝ) (coordEquiv.toMeasurableEquiv : E1 → ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact coordEquiv.measurePreserving.prod coordEquiv.measurePreserving
  exact h2.comp (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E1 E1)
private lemma dist_sq_w2 (z w : W2) :
    dist z w ^ 2 = ((WithLp.ofLp z).1 0 - (WithLp.ofLp w).1 0) ^ 2 +
      ((WithLp.ofLp z).2 0 - (WithLp.ofLp w).2 0) ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]; simp [norm_sq_e1]
private lemma nullSingletonClass_e1_volume : NullSingletonClass (volume : Measure E1) := ⟨fun x ↦ by
  have hpre : coordEquiv ⁻¹' {x 0} = {x} := Set.ext fun y ↦ ⟨fun hy ↦ by
      ext i; fin_cases i; exact hy, fun hy ↦ by rw [mem_singleton_iff] at hy; rw [hy]; rfl⟩
  rw [← hpre, coordEquiv.measurePreserving.measure_preimage
    (MeasurableSet.singleton _).nullMeasurableSet]; simp⟩
private lemma nullSingletonClass_w2_volume : NullSingletonClass (volume : Measure W2) := ⟨fun z ↦ by
  have hpre : coordWEquiv ⁻¹' ({(coordWEquiv z).1} ×ˢ {(coordWEquiv z).2}) = {z} :=
    Set.ext fun w ↦ by simp [coordWEquiv.injective.eq_iff]
  rw [← hpre, measurePreserving_coordWEquiv.measure_preimage
    ((MeasurableSet.singleton _).prod (MeasurableSet.singleton _)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]; simp⟩
private lemma nullSingletonClass_of_ac_w2 {ρ : Measure W2} (h : ρ ≪ volume) :
    NullSingletonClass ρ := ⟨fun z ↦ h (nullSingletonClass_w2_volume.measure_singleton z)⟩
private def shiftW (r : ℝ) : W2 := WithLp.toLp 2 (coordEquiv.symm r, 0)

private lemma withDensity_indicator_measure_eq {α : Type*} [MeasurableSpace α]
    {m : Measure α} {A : Set α} (hA : MeasurableSet A)
    (c : ℝ≥0∞) (s : Set α) (hs : MeasurableSet s) :
    m.withDensity (A.indicator (fun _ ↦ c)) s = c * m (A ∩ s) := by
  rw [withDensity_apply _ hs, setLIntegral_indicator hA, setLIntegral_const, inter_comm]

private lemma withDensity_const_add_measure_eq {α : Type*} [MeasurableSpace α]
    {m : Measure α} {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdis : Disjoint A B) (c : ℝ≥0∞) (s : Set α) (hs : MeasurableSet s) :
    m.withDensity ((A ∪ B).indicator (fun _ ↦ c)) s = c * m (A ∩ s) + c * m (B ∩ s) := by
  have hind : (A ∪ B).indicator (fun _ ↦ c) =
      fun x ↦ A.indicator (fun _ ↦ c) x + B.indicator (fun _ ↦ c) x := funext fun x ↦ by
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · exact False.elim (hdis.le_bot ⟨hxA, hxB⟩)
    all_goals simp [hxA, hxB]
  rw [withDensity_apply _ hs, hind, lintegral_add_left (measurable_const.indicator hA),
    ← withDensity_apply _ hs, ← withDensity_apply _ hs,
    withDensity_indicator_measure_eq hA c s hs, withDensity_indicator_measure_eq hB c s hs]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  have h2 : Real.exp (1 / 2) < 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h
    have h3 := (mul_lt_mul_of_pos_right (by linarith : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹)
      (Real.exp_pos (1 / 2))).trans_eq (inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne')
    linarith
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2)) h2

private lemma boltzmannEntropy_withDensity_coordIndicator {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : volume S ≠ ⊤) (c : ℝ≥0) :
    TauCeti.boltzmannEntropy (volume : Measure E1)
        (volume.withDensity ((coordEquiv ⁻¹' S).indicator (fun _ ↦ (c : ℝ≥0∞)))) =
      (((volume S).toReal * ((c : ℝ) * Real.log c) : ℝ) : EReal) := by
  let S' : Set E1 := coordEquiv ⁻¹' S
  have hS' : MeasurableSet S' := hS.preimage coordEquiv.continuous.measurable
  have hvol : volume S' = volume S :=
    coordEquiv.measurePreserving.measure_preimage hS.nullMeasurableSet
  let f : E1 → ℝ≥0 := S'.indicator (fun _ ↦ c)
  have hent := TauCeti.boltzmannEntropy_withDensity (m := (volume : Measure E1))
    (f := f) (measurable_const.indicator hS').aemeasurable
  rw [show (fun x ↦ (f x : ℝ≥0∞)) = S'.indicator (fun _ ↦ (c : ℝ≥0∞)) from
    funext fun x ↦ by by_cases hx : x ∈ S' <;> simp [f, hx]] at hent
  have hint : Integrable (S'.indicator (fun _ ↦ (c : ℝ) * Real.log c)) (volume : Measure E1) :=
    (integrable_indicator_iff hS').2 (integrableOn_const (by rw [hvol]; exact hSfin))
  rw [hent, show (fun x ↦ (f x : ℝ) * Real.log (f x)) =
      S'.indicator (fun _ ↦ (c : ℝ) * Real.log c) from
      funext fun x ↦ by by_cases hx : x ∈ S' <;> simp [f, hx],
    TauCeti.potentialEnergy_of_integrable hint, integral_indicator hS', setIntegral_const,
    smul_eq_mul, measureReal_def, hvol]

/-! ### Two-rectangle counterexample for `lem:entropy_displ_cvx` & `thm:displacement_convexity_E` -/

private def rI0 : Set ℝ := Set.Icc (0 : ℝ) (1 / 10)
private def rI1 : Set ℝ := Set.Icc (2 / 10 : ℝ) (3 / 10)
private def rImid : Set ℝ := Set.Icc (1 / 10 : ℝ) (2 / 10)
private def rJ0 : Set ℝ := Set.Icc (0 : ℝ) 1
private def rJ1 : Set ℝ := Set.Icc (10 : ℝ) 11
private lemma measurableSet_rI0 : MeasurableSet rI0 := measurableSet_Icc
private lemma measurableSet_rI1 : MeasurableSet rI1 := measurableSet_Icc
private lemma measurableSet_rImid : MeasurableSet rImid := measurableSet_Icc
private lemma measurableSet_rJ0 : MeasurableSet rJ0 := measurableSet_Icc
private lemma measurableSet_rJ1 : MeasurableSet rJ1 := measurableSet_Icc
private lemma disjoint_rI0_rI1 : Disjoint rI0 rI1 :=
  Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by linarith
private lemma disjoint_rJ0_rJ1 : Disjoint rJ0 rJ1 :=
  Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by linarith
private lemma volume_rI0 : volume rI0 = ENNReal.ofReal (1 / 10) := by
  rw [rI0, Real.volume_Icc, sub_zero]
private lemma volume_rI1 : volume rI1 = ENNReal.ofReal (1 / 10) := by
  rw [rI1, Real.volume_Icc, show (3 / 10 : ℝ) - 2 / 10 = 1 / 10 by norm_num]
private lemma volume_rImid : volume rImid = ENNReal.ofReal (1 / 10) := by
  rw [rImid, Real.volume_Icc, show (2 / 10 : ℝ) - 1 / 10 = 1 / 10 by norm_num]
private lemma volume_rJ0 : volume rJ0 = 1 := by simp [rJ0]
private lemma volume_rJ1 : volume rJ1 = 1 := by rw [rJ1, Real.volume_Icc]; norm_num
private def rectBox (I J : Set ℝ) : Set W2 := coordWEquiv ⁻¹' (I ×ˢ J)
private lemma mem_rectBox {I J : Set ℝ} {z : W2} :
    z ∈ rectBox I J ↔ (WithLp.ofLp z).1 0 ∈ I ∧ (WithLp.ofLp z).2 0 ∈ J := Iff.rfl
private lemma mRectBox {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    MeasurableSet (rectBox I J) := (hI.prod hJ).preimage coordWEquiv.measurable
private lemma volume_rectBox {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    volume (rectBox I J) = volume I * volume J := by
  rw [rectBox, measurePreserving_coordWEquiv.measure_preimage (hI.prod hJ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

private lemma volume_rectBox_inter_projLeft {I J : Set ℝ} (hI : MeasurableSet I)
    (hJ : MeasurableSet J) {s : Set E1} (hs : MeasurableSet s) :
    volume (rectBox I J ∩ jointProjLeft 1 1 ⁻¹' s) = volume (coordEquiv ⁻¹' I ∩ s) * volume J := by
  have hce : ∀ z : W2, coordEquiv.symm ((WithLp.ofLp z).1 0) = jointProjLeft 1 1 z := fun z ↦ by
    ext i; simp [jointProjLeft_apply, coordEquiv_symm_apply, Fin.eq_zero i]
  have hinter : rectBox I J ∩ jointProjLeft 1 1 ⁻¹' s = rectBox (I ∩ coordEquiv.symm ⁻¹' s) J :=
    Set.ext fun z ↦ by simp only [mem_inter_iff, mem_rectBox, mem_preimage, hce z]; tauto
  have hpre : coordEquiv.symm ⁻¹' (coordEquiv ⁻¹' I ∩ s) = I ∩ coordEquiv.symm ⁻¹' s :=
    Set.ext fun t ↦ by simp only [mem_preimage, mem_inter_iff, coordEquiv.apply_symm_apply]
  rw [hinter, volume_rectBox (hI.inter (hs.preimage coordEquiv.symm.continuous.measurable)) hJ,
    ← hpre, coordEquiv.symm.measurePreserving.measure_preimage
      ((hI.preimage coordEquiv.continuous.measurable).inter hs).nullMeasurableSet]

private lemma volume_rectBox_inter_projRight {I J : Set ℝ} (hI : MeasurableSet I)
    (hJ : MeasurableSet J) {s : Set E1} (hs : MeasurableSet s) :
    volume (rectBox I J ∩ jointProjRight 1 1 ⁻¹' s) = volume I * volume (coordEquiv ⁻¹' J ∩ s) := by
  have hce : ∀ z : W2, coordEquiv.symm ((WithLp.ofLp z).2 0) = jointProjRight 1 1 z := fun z ↦ by
    ext i; simp [jointProjRight_apply, coordEquiv_symm_apply, Fin.eq_zero i]
  have hinter : rectBox I J ∩ jointProjRight 1 1 ⁻¹' s = rectBox I (J ∩ coordEquiv.symm ⁻¹' s) :=
    Set.ext fun z ↦ by simp only [mem_inter_iff, mem_rectBox, mem_preimage, hce z]; tauto
  have hpre : coordEquiv.symm ⁻¹' (coordEquiv ⁻¹' J ∩ s) = J ∩ coordEquiv.symm ⁻¹' s :=
    Set.ext fun t ↦ by simp only [mem_preimage, mem_inter_iff, coordEquiv.apply_symm_apply]
  rw [hinter, volume_rectBox hI (hJ.inter (hs.preimage coordEquiv.symm.continuous.measurable)),
    ← hpre, coordEquiv.symm.measurePreserving.measure_preimage
      ((hJ.preimage coordEquiv.continuous.measurable).inter hs).nullMeasurableSet]

private def rectA0 : Set W2 := rectBox rI0 rJ0
private def rectB0 : Set W2 := rectBox rI1 rJ1
private def rectA1 : Set W2 := rectBox rI1 rJ0
private def rectB1 : Set W2 := rectBox rI0 rJ1
private lemma mA0 : MeasurableSet rectA0 := mRectBox measurableSet_rI0 measurableSet_rJ0
private lemma mB0 : MeasurableSet rectB0 := mRectBox measurableSet_rI1 measurableSet_rJ1
private lemma mA1 : MeasurableSet rectA1 := mRectBox measurableSet_rI1 measurableSet_rJ0
private lemma mB1 : MeasurableSet rectB1 := mRectBox measurableSet_rI0 measurableSet_rJ1
private lemma disjoint_rectA0_rectB0 : Disjoint rectA0 rectB0 :=
  Set.disjoint_iff.mpr fun _ ⟨hzA, hzB⟩ ↦ disjoint_rJ0_rJ1.le_bot ⟨hzA.2, hzB.2⟩
private lemma disjoint_rectA1_rectB1 : Disjoint rectA1 rectB1 :=
  Set.disjoint_iff.mpr fun _ ⟨hzA, hzB⟩ ↦ disjoint_rJ0_rJ1.le_bot ⟨hzA.2, hzB.2⟩
private def rectMeasOf (I₀ J₀ I₁ J₁ : Set ℝ) : Measure W2 :=
  volume.withDensity ((rectBox I₀ J₀ ∪ rectBox I₁ J₁).indicator (fun _ ↦ (5 : ℝ≥0∞)))
private abbrev rectMeas0 : Measure W2 := rectMeasOf rI0 rJ0 rI1 rJ1
private abbrev rectMeas1 : Measure W2 := rectMeasOf rI1 rJ0 rI0 rJ1

private lemma isProbabilityMeasure_rectMeasOf {I₀ J₀ I₁ J₁ : Set ℝ}
    (hI₀ : MeasurableSet I₀) (hJ₀ : MeasurableSet J₀)
    (hI₁ : MeasurableSet I₁) (hJ₁ : MeasurableSet J₁)
    (hdis : Disjoint J₀ J₁) (hvol : volume I₀ * volume J₀ + volume I₁ * volume J₁ =
      ENNReal.ofReal (1 / 5)) :
    IsProbabilityMeasure (rectMeasOf I₀ J₀ I₁ J₁) := ⟨by
  have hdisB : Disjoint (rectBox I₀ J₀) (rectBox I₁ J₁) :=
    Set.disjoint_iff.mpr fun _ ⟨hzA, hzB⟩ ↦ hdis.le_bot ⟨hzA.2, hzB.2⟩
  rw [rectMeasOf, withDensity_const_add_measure_eq (mRectBox hI₀ hJ₀) (mRectBox hI₁ hJ₁) hdisB
    _ _ MeasurableSet.univ, inter_univ, inter_univ, volume_rectBox hI₀ hJ₀, volume_rectBox hI₁ hJ₁,
    ← mul_add, hvol, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

private lemma isProbabilityMeasure_rectMeas0 : IsProbabilityMeasure rectMeas0 :=
  isProbabilityMeasure_rectMeasOf measurableSet_rI0 measurableSet_rJ0 measurableSet_rI1
    measurableSet_rJ1 disjoint_rJ0_rJ1 <| by
    rw [volume_rI0, volume_rI1, volume_rJ0, volume_rJ1, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
private lemma isProbabilityMeasure_rectMeas1 : IsProbabilityMeasure rectMeas1 :=
  isProbabilityMeasure_rectMeasOf measurableSet_rI1 measurableSet_rJ0 measurableSet_rI0
    measurableSet_rJ1 disjoint_rJ0_rJ1 <| by
    rw [volume_rI1, volume_rI0, volume_rJ0, volume_rJ1, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
private lemma rectMeas_compl_eq_zero {A B : Set W2} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (volume.withDensity ((A ∪ B).indicator (fun _ ↦ (5 : ℝ≥0∞)))) (A ∪ B)ᶜ = 0 := by
  rw [withDensity_apply _ (hA.union hB).compl,
    setLIntegral_congr_fun (hA.union hB).compl fun _ hz ↦ indicator_of_notMem hz _]; simp

private lemma hasFiniteMoment_rectMeas (A B : Set W2) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hsupp : ∀ z ∈ A ∪ B, ‖z‖ ^ 2 ≤ 122)
    (m : Measure W2) (hm_eq : m = volume.withDensity ((A ∪ B).indicator (fun _ ↦ (5 : ℝ≥0∞))))
    [IsProbabilityMeasure m] : TauCeti.HasFiniteMoment 2 m := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0]
  simp only [ENNReal.toReal_ofNat, edist_zero_left]
  have hae : ∀ᵐ z ∂m, z ∈ A ∪ B := by rw [ae_iff, hm_eq]; exact rectMeas_compl_eq_zero hA hB
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 122))
    ((lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal 122) ?_).trans_eq (by simp))
  filter_upwards [hae] with z hz
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hsupp z hz)

private lemma rect_norm_sq_bound (z : W2)
    (hz : z ∈ rectA0 ∪ rectB0 ∨ z ∈ rectA1 ∪ rectB1) : ‖z‖ ^ 2 ≤ 122 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_e1, norm_sq_e1]
  simp only [rectA0, rectB0, rectA1, rectB1, mem_union, mem_rectBox, rI0, rI1, rJ0, rJ1,
    mem_Icc] at hz
  rcases hz with (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩) |
      (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩) <;>
    (simp only [WithLp.fst, WithLp.snd]; nlinarith [hx0, hx1, hy0, hy1])

private def rectP0 : TauCeti.WassersteinSpace 2 W2 :=
  have : IsProbabilityMeasure rectMeas0 := isProbabilityMeasure_rectMeas0
  TauCeti.WassersteinSpace.mk ⟨rectMeas0, this⟩ <|
    hasFiniteMoment_rectMeas rectA0 rectB0 mA0 mB0
      (fun z hz ↦ rect_norm_sq_bound z (.inl hz)) rectMeas0 rfl
private def rectP1 : TauCeti.WassersteinSpace 2 W2 :=
  have : IsProbabilityMeasure rectMeas1 := isProbabilityMeasure_rectMeas1
  TauCeti.WassersteinSpace.mk ⟨rectMeas1, this⟩ <|
    hasFiniteMoment_rectMeas rectA1 rectB1 mA1 mB1
      (fun z hz ↦ rect_norm_sq_bound z (.inr hz)) rectMeas1 rfl
private lemma coe_rectP0 : (rectP0 : ProbabilityMeasure W2).toMeasure = rectMeas0 :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
private lemma coe_rectP1 : (rectP1 : ProbabilityMeasure W2).toMeasure = rectMeas1 :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
private def rectHalfH : Set W2 := {z : W2 | yCoordCLM z ≤ 5}
private lemma measurableSet_rectHalfH : MeasurableSet rectHalfH :=
  measurableSet_le yCoordCLM.continuous.measurable measurable_const
private def rectT (z : W2) : W2 :=
  if yCoordCLM z ≤ 5 then z + shiftW (2 / 10) else z - shiftW (2 / 10)
private lemma measurable_rectT : Measurable rectT :=
  Measurable.ite measurableSet_rectHalfH (measurable_id.add_const _) (measurable_id.sub_const _)

private lemma rectT_coord (z : W2) :
    (WithLp.ofLp (rectT z)).1 0 =
      (if (WithLp.ofLp z).2 0 ≤ 5 then (WithLp.ofLp z).1 0 + 2 / 10
        else (WithLp.ofLp z).1 0 - 2 / 10) ∧
    (WithLp.ofLp (rectT z)).2 0 = (WithLp.ofLp z).2 0 := by
  dsimp only [rectT, shiftW]; rw [yCoordCLM_apply]
  split_ifs <;> refine ⟨?_, ?_⟩ <;> simp [coordEquiv_symm_apply]

private lemma jointProjRight_rectT (z : W2) :
    jointProjRight 1 1 (rectT z) = jointProjRight 1 1 z := by
  dsimp only [rectT, shiftW]; split_ifs <;> simp
private lemma rectA0_subset_H : rectA0 ⊆ rectHalfH := fun z hz ↦ by
  change yCoordCLM z ≤ 5; rw [yCoordCLM_apply]; exact le_trans (mem_rectBox.1 hz).2.2 (by norm_num)
private lemma rectB0_subset_Hc : rectB0 ⊆ rectHalfHᶜ := fun z hz ↦ by
  change ¬ yCoordCLM z ≤ 5; rw [yCoordCLM_apply]; linarith [(mem_rectBox.1 hz).2.1]

private lemma add_shift_mem_rectA1 {z : W2} : z + shiftW (2 / 10) ∈ rectA1 ↔ z ∈ rectA0 := by
  simp only [rectA1, rectA0, mem_rectBox, rI0, rI1, rJ0, mem_Icc,
    show (WithLp.ofLp (z + shiftW (2 / 10))).1 0 = (WithLp.ofLp z).1 0 + 2 / 10 by
      simp [shiftW, coordEquiv_symm_apply],
    show (WithLp.ofLp (z + shiftW (2 / 10))).2 0 = (WithLp.ofLp z).2 0 by simp [shiftW]]
  exact ⟨fun ⟨⟨_, _⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
    fun ⟨⟨_, _⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩

private lemma sub_shift_mem_rectB1 {z : W2} : z - shiftW (2 / 10) ∈ rectB1 ↔ z ∈ rectB0 := by
  simp only [rectB1, rectB0, mem_rectBox, rI0, rI1, rJ1, mem_Icc,
    show (WithLp.ofLp (z - shiftW (2 / 10))).1 0 = (WithLp.ofLp z).1 0 - 2 / 10 by
      simp [shiftW, coordEquiv_symm_apply],
    show (WithLp.ofLp (z - shiftW (2 / 10))).2 0 = (WithLp.ofLp z).2 0 by simp [shiftW]]
  exact ⟨fun ⟨⟨_, _⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
    fun ⟨⟨_, _⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩

private lemma map_rectT_rectMeas0 : rectMeas0.map rectT = rectMeas1 := by
  ext s hs; dsimp only [rectMeas0, rectMeas1]
  rw [Measure.map_apply measurable_rectT hs, rectMeasOf, rectMeasOf,
    show rectBox rI0 rJ0 = rectA0 from rfl, show rectBox rI1 rJ1 = rectB0 from rfl,
    show rectBox rI1 rJ0 = rectA1 from rfl, show rectBox rI0 rJ1 = rectB1 from rfl,
    withDensity_const_add_measure_eq mA0 mB0 disjoint_rectA0_rectB0 _ _
      (hs.preimage measurable_rectT),
    withDensity_const_add_measure_eq mA1 mB1 disjoint_rectA1_rectB1 _ _ hs]
  have hTA : ∀ z ∈ rectA0, rectT z = z + shiftW (2 / 10) := fun z hz ↦ by
    have h : yCoordCLM z ≤ 5 := rectA0_subset_H hz; simp [rectT, h]
  have hTB : ∀ z ∈ rectB0, rectT z = z - shiftW (2 / 10) := fun z hz ↦ by
    have h : ¬ yCoordCLM z ≤ 5 := rectB0_subset_Hc hz; simp [rectT, h]
  have h1 : rectA0 ∩ rectT ⁻¹' s = (· + shiftW (2 / 10)) ⁻¹' (rectA1 ∩ s) := Set.ext fun z ↦
    ⟨fun ⟨hzA, hzs⟩ ↦ ⟨add_shift_mem_rectA1.2 hzA, by simpa [hTA z hzA] using hzs⟩,
      fun ⟨hzA1, hzs⟩ ↦ let hzA := add_shift_mem_rectA1.1 hzA1
        ⟨hzA, by simpa [hTA z hzA] using hzs⟩⟩
  have h2 : rectB0 ∩ rectT ⁻¹' s = (· - shiftW (2 / 10)) ⁻¹' (rectB1 ∩ s) := Set.ext fun z ↦
    ⟨fun ⟨hzB, hzs⟩ ↦ ⟨sub_shift_mem_rectB1.2 hzB, by simpa [hTB z hzB] using hzs⟩,
      fun ⟨hzB1, hzs⟩ ↦ let hzB := sub_shift_mem_rectB1.1 hzB1
        ⟨hzB, by simpa [hTB z hzB] using hzs⟩⟩
  rw [h1, h2, (measurePreserving_add_right volume (shiftW (2 / 10))).measure_preimage
      (mA1.inter hs).nullMeasurableSet,
    (by simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-shiftW (2 / 10)) :
      MeasurePreserving (· - shiftW (2 / 10)) (volume : Measure W2) volume).measure_preimage
      (mB1.inter hs).nullMeasurableSet]

private def rectGamma : Measure (W2 × W2) := rectMeas0.map (fun z ↦ (z, rectT z))
private lemma isCoupling_rectGamma : TauCeti.IsCoupling rectGamma rectMeas0 rectMeas1 :=
  TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id
    measurable_rectT.aemeasurable Measure.map_id map_rectT_rectMeas0
private def rectPhi (z : W2) : ℝ :=
  if yCoordCLM z ≤ 5 then -(4 / 10) * xCoordCLM z else (4 / 10) * xCoordCLM z
private def rectPsi (w : W2) : ℝ :=
  if yCoordCLM w ≤ 5 then (4 / 10) * xCoordCLM w - 1 / 25
  else -(4 / 10) * xCoordCLM w - 1 / 25
private lemma measurable_rectPhi : Measurable rectPhi :=
  Measurable.ite measurableSet_rectHalfH (measurable_const.mul xCoordCLM.continuous.measurable)
    (measurable_const.mul xCoordCLM.continuous.measurable)
private lemma measurable_rectPsi : Measurable rectPsi :=
  Measurable.ite measurableSet_rectHalfH
    ((measurable_const.mul xCoordCLM.continuous.measurable).sub_const _)
    ((measurable_const.mul xCoordCLM.continuous.measurable).sub_const _)

private lemma rect_dual_feasible {z w : W2}
    (hz : z ∈ rectA0 ∪ rectB0) (hw : w ∈ rectA1 ∪ rectB1) :
    rectPhi z + rectPsi w ≤ dist z w ^ 2 := by
  rw [dist_sq_w2]; dsimp only [rectPhi, rectPsi]
  rw [xCoordCLM_apply, yCoordCLM_apply, xCoordCLM_apply, yCoordCLM_apply]
  dsimp only [rectA0, rectB0, rectA1, rectB1] at hz hw
  rw [mem_union, mem_rectBox, mem_rectBox] at hz hw
  rcases hz with hzA | hzB <;> rcases hw with hwA | hwB
  · have hzH : (WithLp.ofLp z).2 0 ≤ 5 := le_trans hzA.2.2 (by norm_num)
    have hwH : (WithLp.ofLp w).2 0 ≤ 5 := le_trans hwA.2.2 (by norm_num)
    simp only [hzH, hwH, ↓reduceIte]
    nlinarith [sq_nonneg ((WithLp.ofLp z).1 0 - (WithLp.ofLp w).1 0 + 2 / 10),
      sq_nonneg ((WithLp.ofLp z).2 0 - (WithLp.ofLp w).2 0)]
  · have hzH : (WithLp.ofLp z).2 0 ≤ 5 := le_trans hzA.2.2 (by norm_num)
    have hwHc : ¬ (WithLp.ofLp w).2 0 ≤ 5 := by linarith [hwB.2.1]
    simp only [hzH, hwHc, ↓reduceIte]; nlinarith [hzA.1.1, hwB.1.1]
  · have hzHc : ¬ (WithLp.ofLp z).2 0 ≤ 5 := by linarith [hzB.2.1]
    have hwH : (WithLp.ofLp w).2 0 ≤ 5 := le_trans hwA.2.2 (by norm_num)
    simp only [hzHc, hwH, ↓reduceIte]; nlinarith [hzB.1.2, hwA.1.2, hzB.2.1, hwA.2.2]
  · have hzHc : ¬ (WithLp.ofLp z).2 0 ≤ 5 := by linarith [hzB.2.1]
    have hwHc : ¬ (WithLp.ofLp w).2 0 ≤ 5 := by linarith [hwB.2.1]
    simp only [hzHc, hwHc, ↓reduceIte]
    nlinarith [sq_nonneg ((WithLp.ofLp z).1 0 - (WithLp.ofLp w).1 0 - 2 / 10),
      sq_nonneg ((WithLp.ofLp z).2 0 - (WithLp.ofLp w).2 0)]

private lemma rect_dual_contact {z : W2} :
    rectPhi z + rectPsi (rectT z) = dist z (rectT z) ^ 2 := by
  rw [dist_sq_w2]; have hTc := rectT_coord z; dsimp only [rectPhi, rectPsi]
  rw [xCoordCLM_apply, yCoordCLM_apply, xCoordCLM_apply, yCoordCLM_apply]
  by_cases hzH : (WithLp.ofLp z).2 0 ≤ 5 <;> simp only [hzH, hTc.1, hTc.2, ↓reduceIte] <;> ring

private lemma isOptimalQuadraticCoupling_rectGamma :
    IsOptimalQuadraticCoupling rectGamma rectP0 rectP1 := by
  have hprob : IsProbabilityMeasure rectMeas0 := isProbabilityMeasure_rectMeas0
  have hmT : Measurable (fun z : W2 ↦ (z, rectT z)) := measurable_id.prodMk measurable_rectT
  rw [isOptimalQuadraticCoupling_def, coe_rectP0, coe_rectP1]
  refine isCoupling_rectGamma.isOptimalCoupling_of_ae_mem_dualContactSet
    (rectMeas_compl_eq_zero mA0 mB0) (rectMeas_compl_eq_zero mA1 mB1)
    measurable_rectPhi.aemeasurable measurable_rectPsi.aemeasurable
    (fun z hz w hw ↦ ENNReal.ofReal_le_ofReal (rect_dual_feasible hz hw)) ?_
  rw [ae_iff, rectGamma]
  change (rectMeas0.map (fun z ↦ (z, rectT z)))
      (TauCeti.dualContactSet (fun z : W2 × W2 ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2))
        rectPhi rectPsi)ᶜ = 0
  have hc : Measurable (fun z : W2 × W2 ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_dist.pow_const 2)
  rw [Measure.map_apply hmT (TauCeti.measurableSet_dualContactSet hc
      measurable_rectPhi measurable_rectPsi).compl,
    show (fun z ↦ (z, rectT z)) ⁻¹' (TauCeti.dualContactSet
      (fun z : W2 × W2 ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) rectPhi rectPsi)ᶜ = ∅ from
      Set.ext fun z ↦ by
        simp only [mem_preimage, mem_compl_iff, TauCeti.mk_mem_dualContactSet_iff,
          mem_empty_iff_false, iff_false, not_not]
        rw [rect_dual_contact, EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _)],
    measure_empty]

private lemma dist_sq_rectP0_rectP1_le : dist rectP0 rectP1 ^ 2 ≤ 1 / 25 := by
  have hprob : IsProbabilityMeasure rectMeas0 := isProbabilityMeasure_rectMeas0
  have hmT : Measurable (fun z : W2 ↦ (z, rectT z)) := measurable_id.prodMk measurable_rectT
  have hcoup : TauCeti.IsCoupling rectGamma rectP0.toProbabilityMeasure.toMeasure
      rectP1.toProbabilityMeasure.toMeasure := by
    rw [coe_rectP0, coe_rectP1]; exact isCoupling_rectGamma
  refine (TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := rectP0) (ν₁ := rectP1) hcoup).trans ?_
  have hconst : ∀ z : W2, ‖z - rectT z‖ ^ 2 = (1 / 25 : ℝ) := fun z ↦ by
    rw [← dist_eq_norm, dist_sq_w2]; have hTc := rectT_coord z
    by_cases hzH : (WithLp.ofLp z).2 0 ≤ 5 <;> simp only [hTc.1, hTc.2, hzH, ↓reduceIte] <;> ring
  have hfn : Continuous (fun z : W2 × W2 ↦ ‖z.1 - z.2‖ ^ 2) :=
    (continuous_fst.sub continuous_snd).norm.pow 2
  rw [rectGamma, integral_map hmT.aemeasurable hfn.measurable.aestronglyMeasurable]
  simp [hconst]

private lemma measurable_midpointW2 :
    Measurable (fun z : W2 × W2 ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) :=
  ((continuous_const_smul (1 - (1 / 2 : ℝ))).comp continuous_fst).add
    ((continuous_const_smul (1 / 2 : ℝ)).comp continuous_snd) |>.measurable
private def rectMidMap (z : W2) : W2 := (1 - (1 / 2 : ℝ)) • z + (1 / 2 : ℝ) • rectT z
private lemma measurable_rectMidMap : Measurable rectMidMap :=
  (continuous_const_smul (1 - (1 / 2 : ℝ))).measurable.add
    ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp measurable_rectT)
private def rectMid : TauCeti.WassersteinSpace 2 W2 :=
  wassersteinInterpolant isOptimalQuadraticCoupling_rectGamma (1 / 2)
private lemma coe_rectMid :
    (rectMid : ProbabilityMeasure W2).toMeasure = rectMeas0.map rectMidMap := by
  have hmT : Measurable (fun z : W2 ↦ (z, rectT z)) := measurable_id.prodMk measurable_rectT
  rw [rectMid, coe_wassersteinInterpolant, displacementInterpolant_def, rectGamma,
    Measure.map_map measurable_midpointW2 hmT]; rfl
private lemma marginalFst_rectMeasOf {I₀ J₀ I₁ J₁ : Set ℝ}
    (hI₀ : MeasurableSet I₀) (hJ₀ : MeasurableSet J₀)
    (hI₁ : MeasurableSet I₁) (hJ₁ : MeasurableSet J₁)
    (hdisI : Disjoint I₀ I₁) (hdisJ : Disjoint J₀ J₁)
    (hvol0 : volume J₀ = 1) (hvol1 : volume J₁ = 1) :
    (rectMeasOf I₀ J₀ I₁ J₁).map (jointProjLeft 1 1) =
      volume.withDensity ((coordEquiv ⁻¹' (I₀ ∪ I₁)).indicator (fun _ ↦ (5 : ℝ≥0∞))) := by
  have hdisB : Disjoint (rectBox I₀ J₀) (rectBox I₁ J₁) :=
    Set.disjoint_iff.mpr fun _ ⟨hzA, hzB⟩ ↦ hdisJ.le_bot ⟨hzA.2, hzB.2⟩
  ext s hs; rw [Measure.map_apply (jointProjLeft 1 1).continuous.measurable hs, rectMeasOf,
    withDensity_const_add_measure_eq (mRectBox hI₀ hJ₀) (mRectBox hI₁ hJ₁)
      hdisB _ _ (hs.preimage (jointProjLeft 1 1).continuous.measurable),
    Set.preimage_union,
    withDensity_const_add_measure_eq (hI₀.preimage coordEquiv.continuous.measurable)
      (hI₁.preimage coordEquiv.continuous.measurable) (hdisI.preimage coordEquiv) _ _ hs,
    volume_rectBox_inter_projLeft hI₀ hJ₀ hs, volume_rectBox_inter_projLeft hI₁ hJ₁ hs,
    hvol0, hvol1, mul_one, mul_one]
private lemma marginalFst_rectP0 :
    (marginalFst rectP0.toProbabilityMeasure).toMeasure =
      volume.withDensity ((coordEquiv ⁻¹' (rI0 ∪ rI1)).indicator (fun _ ↦ (5 : ℝ≥0∞))) := by
  rw [coe_marginalFst, coe_rectP0]
  exact marginalFst_rectMeasOf measurableSet_rI0 measurableSet_rJ0 measurableSet_rI1
    measurableSet_rJ1 disjoint_rI0_rI1 disjoint_rJ0_rJ1 volume_rJ0 volume_rJ1
private lemma marginalFst_rectP1 :
    (marginalFst rectP1.toProbabilityMeasure).toMeasure =
      volume.withDensity ((coordEquiv ⁻¹' (rI0 ∪ rI1)).indicator (fun _ ↦ (5 : ℝ≥0∞))) := by
  rw [coe_marginalFst, coe_rectP1, union_comm rI0 rI1]
  exact marginalFst_rectMeasOf measurableSet_rI1 measurableSet_rJ0 measurableSet_rI0
    measurableSet_rJ1 disjoint_rI0_rI1.symm disjoint_rJ0_rJ1 volume_rJ0 volume_rJ1
private lemma marginalFst_rectMid :
    (marginalFst rectMid.toProbabilityMeasure).toMeasure =
      volume.withDensity ((coordEquiv ⁻¹' rImid).indicator (fun _ ↦ (10 : ℝ≥0∞))) := by
  ext s hs; rw [coe_marginalFst, coe_rectMid,
    Measure.map_map (jointProjLeft 1 1).continuous.measurable measurable_rectMidMap,
    Measure.map_apply ((jointProjLeft 1 1).continuous.measurable.comp measurable_rectMidMap) hs]
  dsimp only [rectMeas0]; rw [rectMeasOf, show rectBox rI0 rJ0 = rectA0 from rfl,
    show rectBox rI1 rJ1 = rectB0 from rfl,
    withDensity_const_add_measure_eq mA0 mB0 disjoint_rectA0_rectB0 _ _
      (hs.preimage ((jointProjLeft 1 1).continuous.measurable.comp measurable_rectMidMap)),
    withDensity_indicator_measure_eq
      (measurableSet_rImid.preimage coordEquiv.continuous.measurable) _ _ hs]
  have hcoordA : ∀ z ∈ rectA0,
      jointProjLeft 1 1 (rectMidMap z) = coordEquiv.symm ((WithLp.ofLp z).1 0 + 1 / 10) := by
    intro z hzA; have hHz : yCoordCLM z ≤ 5 := rectA0_subset_H hzA
    have hTz : rectT z = z + shiftW (2 / 10) := by simp [rectT, hHz]
    ext i; rw [Fin.eq_zero i]; simp [rectMidMap, hTz, shiftW, coordEquiv_symm_apply]; ring
  have hcoordB : ∀ z ∈ rectB0,
      jointProjLeft 1 1 (rectMidMap z) = coordEquiv.symm ((WithLp.ofLp z).1 0 - 1 / 10) := by
    intro z hzB; have hHz : ¬ yCoordCLM z ≤ 5 := rectB0_subset_Hc hzB
    have hTz : rectT z = z - shiftW (2 / 10) := by simp [rectT, hHz]
    ext i; rw [Fin.eq_zero i]; simp [rectMidMap, hTz, shiftW, coordEquiv_symm_apply]; ring
  let M := rImid ∩ coordEquiv.symm ⁻¹' s
  have hM : MeasurableSet M :=
    measurableSet_rImid.inter (hs.preimage coordEquiv.symm.continuous.measurable)
  have hA : rectA0 ∩ (jointProjLeft 1 1 ∘ rectMidMap) ⁻¹' s =
      rectBox ((· + (1 / 10 : ℝ)) ⁻¹' M) rJ0 := Set.ext fun z ↦ by
    simp only [rectA0, mem_inter_iff, mem_rectBox, mem_preimage, Function.comp_apply, M,
      rI0, rImid, mem_Icc]
    refine ⟨fun ⟨⟨hx, hy⟩, hzs⟩ ↦ let hzA : z ∈ rectA0 := mem_rectBox.2 ⟨hx, hy⟩
        ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by rwa [hcoordA z hzA] at hzs⟩, hy⟩,
      fun ⟨⟨hx, hxs⟩, hy⟩ ↦
        let hzA : z ∈ rectA0 := mem_rectBox.2 ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
        ⟨mem_rectBox.1 hzA, by rw [hcoordA z hzA]; exact hxs⟩⟩
  have hB : rectB0 ∩ (jointProjLeft 1 1 ∘ rectMidMap) ⁻¹' s =
      rectBox ((· - (1 / 10 : ℝ)) ⁻¹' M) rJ1 := Set.ext fun z ↦ by
    simp only [rectB0, mem_inter_iff, mem_rectBox, mem_preimage, Function.comp_apply, M,
      rI1, rImid, mem_Icc]
    refine ⟨fun ⟨⟨hx, hy⟩, hzs⟩ ↦ let hzB : z ∈ rectB0 := mem_rectBox.2 ⟨hx, hy⟩
        ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by rwa [hcoordB z hzB] at hzs⟩, hy⟩,
      fun ⟨⟨hx, hxs⟩, hy⟩ ↦
        let hzB : z ∈ rectB0 := mem_rectBox.2 ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
        ⟨mem_rectBox.1 hzB, by rw [hcoordB z hzB]; exact hxs⟩⟩
  have hpreM : coordEquiv.symm ⁻¹' (coordEquiv ⁻¹' rImid ∩ s) = M := Set.ext fun t ↦ by
    simp only [mem_preimage, mem_inter_iff, coordEquiv.apply_symm_apply]; rfl
  have hmpB : MeasurePreserving (· - (1 / 10 : ℝ)) (volume : Measure ℝ) volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-(1 / 10 : ℝ))
  rw [hA, hB, volume_rectBox (hM.preimage (measurable_add_const _)) measurableSet_rJ0,
    volume_rectBox (hM.preimage (measurable_sub_const _)) measurableSet_rJ1,
    volume_rJ0, volume_rJ1, mul_one, mul_one,
    (measurePreserving_add_right (volume : Measure ℝ) (1 / 10)).measure_preimage
      hM.nullMeasurableSet,
    hmpB.measure_preimage hM.nullMeasurableSet, ← hpreM,
    coordEquiv.symm.measurePreserving.measure_preimage
      ((measurableSet_rImid.preimage coordEquiv.continuous.measurable).inter hs).nullMeasurableSet,
    show (10 : ℝ≥0∞) = 5 + 5 by norm_num, add_mul]
private lemma marginalSnd_rectMid_eq_rectP0 :
    (marginalSnd rectMid.toProbabilityMeasure).toMeasure =
      (marginalSnd rectP0.toProbabilityMeasure).toMeasure := by
  rw [coe_marginalSnd, coe_marginalSnd, coe_rectP0, coe_rectMid,
    Measure.map_map (jointProjRight 1 1).continuous.measurable measurable_rectMidMap,
    show jointProjRight 1 1 ∘ rectMidMap = jointProjRight 1 1 from funext fun z ↦ by
      simp only [Function.comp_apply, rectMidMap, map_add, map_smul, jointProjRight_rectT,
        ← add_smul]; norm_num]
private lemma marginalSnd_rectP1_eq_rectP0 :
    (marginalSnd rectP1.toProbabilityMeasure).toMeasure =
      (marginalSnd rectP0.toProbabilityMeasure).toMeasure := by
  rw [coe_marginalSnd, coe_marginalSnd, coe_rectP1, coe_rectP0, ← map_rectT_rectMeas0,
    Measure.map_map (jointProjRight 1 1).continuous.measurable measurable_rectT,
    show jointProjRight 1 1 ∘ rectT = jointProjRight 1 1 from funext jointProjRight_rectT]
private lemma marginalSnd_rectP0_eq_withDensity :
    (marginalSnd rectP0.toProbabilityMeasure).toMeasure =
      volume.withDensity ((coordEquiv ⁻¹' (rJ0 ∪ rJ1)).indicator
        (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞))) := by
  ext s hs
  rw [coe_marginalSnd, coe_rectP0, Measure.map_apply (jointProjRight 1 1).continuous.measurable hs]
  dsimp only [rectMeas0]; rw [rectMeasOf, show rectBox rI0 rJ0 = rectA0 from rfl,
    show rectBox rI1 rJ1 = rectB0 from rfl,
    withDensity_const_add_measure_eq mA0 mB0 disjoint_rectA0_rectB0 _ _
      (hs.preimage (jointProjRight 1 1).continuous.measurable),
    Set.preimage_union,
    withDensity_const_add_measure_eq (measurableSet_rJ0.preimage coordEquiv.continuous.measurable)
      (measurableSet_rJ1.preimage coordEquiv.continuous.measurable)
      (disjoint_rJ0_rJ1.preimage coordEquiv) _ _ hs]
  dsimp only [rectA0, rectB0]
  rw [volume_rectBox_inter_projRight measurableSet_rI0 measurableSet_rJ0 hs,
    volume_rectBox_inter_projRight measurableSet_rI1 measurableSet_rJ1 hs,
    volume_rI0, volume_rI1, ← mul_assoc, ← mul_assoc,
    show (5 : ℝ≥0∞) * ENNReal.ofReal (1 / 10) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
      rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
        show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [← ENNReal.ofReal_coe_nnreal]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num]
private lemma marginalEntropyFst_rectP0 : marginalEntropyFst rectP0 = (Real.log 5 : EReal) := by
  rw [marginalEntropyFst_def, marginalFst_rectP0]
  have hvol : volume (rI0 ∪ rI1) = ENNReal.ofReal (1 / 5) := by
    rw [measure_union disjoint_rI0_rI1 measurableSet_rI1, volume_rI0, volume_rI1,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h := boltzmannEntropy_withDensity_coordIndicator (measurableSet_rI0.union measurableSet_rI1)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) (5 : ℝ≥0)
  rw [hvol, ENNReal.toReal_ofReal (by norm_num)] at h
  simpa [show ((5 : ℝ≥0) : ℝ≥0∞) = 5 by norm_num,
    show (1 / 5 : ℝ) * (5 * Real.log 5) = Real.log 5 by ring] using h
private lemma marginalEntropyFst_rectP1 : marginalEntropyFst rectP1 = (Real.log 5 : EReal) := by
  rw [marginalEntropyFst_def, marginalFst_rectP1, ← marginalFst_rectP0, ← marginalEntropyFst_def,
    marginalEntropyFst_rectP0]
private lemma marginalEntropyFst_rectMid : marginalEntropyFst rectMid = (Real.log 10 : EReal) := by
  rw [marginalEntropyFst_def, marginalFst_rectMid]
  have h := boltzmannEntropy_withDensity_coordIndicator measurableSet_rImid
    (by rw [volume_rImid]; exact ENNReal.ofReal_ne_top) (10 : ℝ≥0)
  rw [volume_rImid, ENNReal.toReal_ofReal (by norm_num)] at h
  simpa [show ((10 : ℝ≥0) : ℝ≥0∞) = 10 by norm_num,
    show (1 / 10 : ℝ) * (10 * Real.log 10) = Real.log 10 by ring] using h

private lemma not_displCvx_zero_midpoint {G : TauCeti.WassersteinSpace 2 W2 → EReal}
    {ρ₀ ρ₁ : TauCeti.WassersteinSpace 2 W2}
    (hac0 : ρ₀.toProbabilityMeasure.toMeasure ≪ volume)
    (hac1 : ρ₁.toProbabilityMeasure.toMeasure ≪ volume)
    {γ : Measure (W2 × W2)} (hopt : IsOptimalQuadraticCoupling γ ρ₀ ρ₁)
    {a b : ℝ} (h0 : G ρ₀ = (a : EReal)) (h1 : G ρ₁ = (a : EReal))
    (hm : G (wassersteinInterpolant hopt (1 / 2)) = (b : EReal)) (hab : a < b) :
    (¬ ∀ (q₀ q₁ : TauCeti.WassersteinSpace 2 W2),
        q₀.toProbabilityMeasure.toMeasure ≪ volume →
        q₁.toProbabilityMeasure.toMeasure ≪ volume →
        ∀ (π : Measure _) (hπ : IsOptimalQuadraticCoupling π q₀ q₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          G (wassersteinInterpolant hπ s) ≤
            ((1 - s : ℝ) : EReal) * G q₀ + (s : EReal) * G q₁ +
              (((0 : ℝ) / 2 * dist q₀ q₁ ^ 2 : ℝ) : EReal)) ∧
    (¬ ∀ (q₀ q₁ : TauCeti.WassersteinSpace 2 W2),
        q₀.toProbabilityMeasure.toMeasure ≪ volume →
        q₁.toProbabilityMeasure.toMeasure ≪ volume →
        ∀ (π : Measure _) (hπ : IsOptimalQuadraticCoupling π q₀ q₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          G (wassersteinInterpolant hπ s) ≤
            ((1 - s : ℝ) : EReal) * G q₀ + (s : EReal) * G q₁ -
              (((0 : ℝ) / 2 * s * (1 - s) * dist q₀ q₁ ^ 2 : ℝ) : EReal)) := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrhs : ((1 - (1 / 2 : ℝ) : ℝ) : EReal) * G ρ₀ + ((1 / 2 : ℝ) : EReal) * G ρ₁ =
      (a : EReal) := by
    rw [h0, h1, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring
  have hlt : (a : EReal) < G (wassersteinInterpolant hopt (1 / 2)) := by
    rw [hm]; exact EReal.coe_lt_coe_iff.mpr hab
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hi := h ρ₀ ρ₁ hac0 hac1 γ hopt (1 / 2) hs
    simp only [zero_div, zero_mul, EReal.coe_zero, add_zero] at hi
    rw [hrhs] at hi; exact hlt.not_ge hi
  · have hi := h ρ₀ ρ₁ hac0 hac1 γ hopt (1 / 2) hs
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero] at hi
    rw [hrhs] at hi; exact hlt.not_ge hi

/-- Refutation of `lem:entropy_displ_cvx` (`arxiv.tex:203-205`) for `marginalEntropyFst` even when
restricted to absolutely continuous measures `ρ₀, ρ₁ ≪ volume` (`P^{ac}`), covering both the
literal `IsDisplacementConvexPaper` inequality and McCann's `IsDisplacementConvex` at `λ = 0`. -/
theorem lem_entropy_displ_cvx_fst_ac_false :
    ¬ (∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
        ρ₀.toProbabilityMeasure.toMeasure ≪ volume →
        ρ₁.toProbabilityMeasure.toMeasure ≪ volume →
        ∀ (γ : Measure _) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          marginalEntropyFst (wassersteinInterpolant hγ s) ≤
            ((1 - s : ℝ) : EReal) * marginalEntropyFst ρ₀ +
              (s : EReal) * marginalEntropyFst ρ₁ +
              (((0 : ℝ) / 2 * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal)) ∧
    ¬ (∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
        ρ₀.toProbabilityMeasure.toMeasure ≪ volume →
        ρ₁.toProbabilityMeasure.toMeasure ≪ volume →
        ∀ (γ : Measure _) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          marginalEntropyFst (wassersteinInterpolant hγ s) ≤
            ((1 - s : ℝ) : EReal) * marginalEntropyFst ρ₀ +
              (s : EReal) * marginalEntropyFst ρ₁ -
              (((0 : ℝ) / 2 * s * (1 - s) * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal)) :=
  not_displCvx_zero_midpoint
    (by rw [coe_rectP0]; exact withDensity_absolutelyContinuous _ _)
    (by rw [coe_rectP1]; exact withDensity_absolutelyContinuous _ _)
    isOptimalQuadraticCoupling_rectGamma
    marginalEntropyFst_rectP0 marginalEntropyFst_rectP1 marginalEntropyFst_rectMid
    (Real.log_lt_log (by norm_num) (by norm_num))

private def swapW : W2 ≃ₗᵢ[ℝ] W2 where
  toFun z := WithLp.toLp 2 ((WithLp.ofLp z).2, (WithLp.ofLp z).1)
  invFun z := WithLp.toLp 2 ((WithLp.ofLp z).2, (WithLp.ofLp z).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_comm]; rfl

private def pushSwapW (ρ : TauCeti.WassersteinSpace 2 W2) : TauCeti.WassersteinSpace 2 W2 :=
  have : IsProbabilityMeasure ((ρ : ProbabilityMeasure W2).toMeasure.map swapW) :=
    (Measure.isProbabilityMeasure_map_iff swapW.continuous.measurable.aemeasurable).2 inferInstance
  let μ : ProbabilityMeasure W2 := ⟨(ρ : ProbabilityMeasure W2).toMeasure.map swapW, this⟩
  TauCeti.WassersteinSpace.mk μ <| by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top 0]
    simp only [μ, ProbabilityMeasure.coe_mk, ENNReal.toReal_ofNat, edist_zero_left]
    rw [lintegral_map (by fun_prop) swapW.continuous.measurable]; simp only [swapW.nnNorm_map]
    have hm := ρ.hasFiniteMoment
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0] at hm; simpa [edist_zero_left] using hm

private lemma coe_pushSwapW (ρ : TauCeti.WassersteinSpace 2 W2) :
    (pushSwapW ρ : ProbabilityMeasure W2).toMeasure =
      (ρ : ProbabilityMeasure W2).toMeasure.map swapW :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

private lemma marginalEntropySnd_pushSwapW (ρ : TauCeti.WassersteinSpace 2 W2) :
    marginalEntropySnd (pushSwapW ρ) = marginalEntropyFst ρ := by
  rw [marginalEntropySnd_def, marginalEntropyFst_def]; congr 1
  rw [coe_marginalSnd, coe_pushSwapW,
    Measure.map_map (jointProjRight 1 1).continuous.measurable swapW.continuous.measurable,
    coe_marginalFst, show jointProjRight 1 1 ∘ (swapW : W2 → W2) = jointProjLeft 1 1 from
      funext fun _ ↦ by simp [swapW]]

/-- Refutation of `lem:entropy_displ_cvx` (`arxiv.tex:203-205`) for `marginalEntropySnd` even when
restricted to absolutely continuous measures `ρ₀, ρ₁ ≪ volume` (`P^{ac}`), covering both the
literal `IsDisplacementConvexPaper` inequality and McCann's `IsDisplacementConvex` at `λ = 0`. -/
theorem lem_entropy_displ_cvx_snd_ac_false :
    ¬ (∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
        ρ₀.toProbabilityMeasure.toMeasure ≪ volume →
        ρ₁.toProbabilityMeasure.toMeasure ≪ volume →
        ∀ (γ : Measure _) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          marginalEntropySnd (wassersteinInterpolant hγ s) ≤
            ((1 - s : ℝ) : EReal) * marginalEntropySnd ρ₀ +
              (s : EReal) * marginalEntropySnd ρ₁ +
              (((0 : ℝ) / 2 * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal)) ∧
    ¬ (∀ (ρ₀ ρ₁ : TauCeti.WassersteinSpace 2
          (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))),
        ρ₀.toProbabilityMeasure.toMeasure ≪ volume →
        ρ₁.toProbabilityMeasure.toMeasure ≪ volume →
        ∀ (γ : Measure _) (hγ : IsOptimalQuadraticCoupling γ ρ₀ ρ₁) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 →
          marginalEntropySnd (wassersteinInterpolant hγ s) ≤
            ((1 - s : ℝ) : EReal) * marginalEntropySnd ρ₀ +
              (s : EReal) * marginalEntropySnd ρ₁ -
              (((0 : ℝ) / 2 * s * (1 - s) * dist ρ₀ ρ₁ ^ 2 : ℝ) : EReal)) := by
  let γ := rectGamma.map (Prod.map swapW.toMeasurableEquiv swapW.toMeasurableEquiv)
  have hopt : IsOptimalQuadraticCoupling γ (pushSwapW rectP0) (pushSwapW rectP1) := by
    rw [isOptimalQuadraticCoupling_def, coe_pushSwapW, coe_pushSwapW]
    have h1 := isOptimalQuadraticCoupling_rectGamma; rw [isOptimalQuadraticCoupling_def] at h1
    rw [show (fun z : W2 × W2 ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) =
      fun z : W2 × W2 ↦ ENNReal.ofReal (dist (swapW z.1) (swapW z.2) ^ 2) from
        funext fun z ↦ by simp [swapW.isometry.dist_eq]] at h1
    exact h1.map swapW.toMeasurableEquiv swapW.toMeasurableEquiv
  have hmid : marginalSnd (wassersteinInterpolant hopt (1 / 2)).toProbabilityMeasure =
      marginalFst rectMid.toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_marginalSnd, coe_wassersteinInterpolant, displacementInterpolant_def]; dsimp only [γ]
    rw [Measure.map_map measurable_midpointW2
        (swapW.toMeasurableEquiv.measurable.prodMap swapW.toMeasurableEquiv.measurable),
      Measure.map_map (jointProjRight 1 1).continuous.measurable
        (measurable_midpointW2.comp
          (swapW.toMeasurableEquiv.measurable.prodMap swapW.toMeasurableEquiv.measurable)),
      rectMid, coe_marginalFst, coe_wassersteinInterpolant, displacementInterpolant_def,
      Measure.map_map (jointProjLeft 1 1).continuous.measurable measurable_midpointW2,
      show jointProjRight 1 1 ∘
          (fun z : W2 × W2 ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) ∘
          Prod.map ⇑swapW.toMeasurableEquiv ⇑swapW.toMeasurableEquiv =
        jointProjLeft 1 1 ∘ fun z : W2 × W2 ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2 from
        funext fun p ↦ by
          change jointProjRight 1 1 ((1 - (1 / 2 : ℝ)) • swapW p.1 + (1 / 2 : ℝ) • swapW p.2) =
            jointProjLeft 1 1 ((1 - (1 / 2 : ℝ)) • p.1 + (1 / 2 : ℝ) • p.2)
          simp [swapW]]
  exact not_displCvx_zero_midpoint
    (by rw [coe_pushSwapW, coe_rectP0, ← swapW.measurePreserving.map_eq]
        exact (withDensity_absolutelyContinuous _ _).map swapW.continuous.measurable)
    (by rw [coe_pushSwapW, coe_rectP1, ← swapW.measurePreserving.map_eq]
        exact (withDensity_absolutelyContinuous _ _).map swapW.continuous.measurable)
    hopt
    (by rw [marginalEntropySnd_pushSwapW, marginalEntropyFst_rectP0])
    (by rw [marginalEntropySnd_pushSwapW, marginalEntropyFst_rectP1])
    (by rw [marginalEntropySnd_def, hmid, ← marginalEntropyFst_def, marginalEntropyFst_rectMid])
    (Real.log_lt_log (by norm_num) (by norm_num))

/-- Combined refutation of `lem:entropy_displ_cvx` (`arxiv.tex:203-205`): neither
`IsDisplacementConvexPaper 0` nor `IsDisplacementConvex 0` holds for `marginalEntropyFst` or
`marginalEntropySnd` in `d_x = 1, d_y = 1`. -/
theorem lem_entropy_displ_cvx_false :
    ¬ IsDisplacementConvexPaper 0 (marginalEntropyFst (d_x := 1) (d_y := 1)) ∧
    ¬ IsDisplacementConvex 0 (marginalEntropyFst (d_x := 1) (d_y := 1)) ∧
    ¬ IsDisplacementConvexPaper 0 (marginalEntropySnd (d_x := 1) (d_y := 1)) ∧
    ¬ IsDisplacementConvex 0 (marginalEntropySnd (d_x := 1) (d_y := 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [isDisplacementConvexPaper_def] at h
    exact lem_entropy_displ_cvx_fst_ac_false.1 fun ρ₀ ρ₁ h0 h1 γ hγ s hs ↦
      h ρ₀ ρ₁ (nullSingletonClass_of_ac_w2 h0) (nullSingletonClass_of_ac_w2 h1) γ hγ s hs
  · intro h; rw [isDisplacementConvex_def] at h
    exact lem_entropy_displ_cvx_fst_ac_false.2 fun ρ₀ ρ₁ h0 h1 γ hγ s hs ↦
      h ρ₀ ρ₁ (nullSingletonClass_of_ac_w2 h0) (nullSingletonClass_of_ac_w2 h1) γ hγ s hs
  · intro h; rw [isDisplacementConvexPaper_def] at h
    exact lem_entropy_displ_cvx_snd_ac_false.1 fun ρ₀ ρ₁ h0 h1 γ hγ s hs ↦
      h ρ₀ ρ₁ (nullSingletonClass_of_ac_w2 h0) (nullSingletonClass_of_ac_w2 h1) γ hγ s hs
  · intro h; rw [isDisplacementConvex_def] at h
    exact lem_entropy_displ_cvx_snd_ac_false.2 fun ρ₀ ρ₁ h0 h1 γ hγ s hs ↦
      h ρ₀ ρ₁ (nullSingletonClass_of_ac_w2 h0) (nullSingletonClass_of_ac_w2 h1) γ hγ s hs

/-! ### Gaussian setup and refutation of `thm:displacement_convexity_E` -/

private abbrev stdMu : Measure E1 :=
  ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma hasFiniteMoment_stdMu : TauCeti.HasFiniteMoment 2 stdMu := by
  have hmem : MemLp id 2 stdMu := ProbabilityTheory.IsGaussian.memLp_two_id
  exact TauCeti.hasFiniteMoment_def.2 ⟨0, by simpa [eDist_eq_eNorm_sub] using hmem.eNorm⟩

private lemma stdMu_eq_withDensity :
    stdMu = volume.withDensity
      (fun x : E1 ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
  change ProbabilityTheory.multivariateGaussian 0 1 = _
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
  congr 1; ext x; rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

private lemma assumpConvex_stdMu_logDens :
    ∃ logDens : E1 → ℝ, ContDiff ℝ 2 logDens ∧
      stdMu = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (logDens x))) ∧
      ∀ x u, fderiv ℝ (fun w ↦ fderiv ℝ logDens w) x u u ≤ -(1 : ℝ) * ‖u‖ ^ 2 := by
  let logp : E1 → ℝ := fun x ↦ Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) - ‖x‖ ^ 2 / 2
  refine ⟨logp, contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const 2), ?_, fun x u ↦ ?_⟩
  · rw [stdMu_eq_withDensity]; congr 1; ext x; dsimp only [logp]
    rw [Real.exp_sub, Real.exp_log (by positivity),
      show -‖x‖ ^ 2 / 2 = -(‖x‖ ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
  · let negInner : E1 →L[ℝ] (E1 →L[ℝ] ℝ) := -(innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ)
    have h1 : ∀ w, fderiv ℝ logp w = negInner w := fun w ↦ by
      have hsq : HasFDerivAt (fun y : E1 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
        simpa only [sub_zero, two_smul] using TauCeti.hasFDerivAt_norm_sq_sub (0 : E1) w
      have hd0 := (hasFDerivAt_const (Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) w).sub
        (hsq.const_smul (2⁻¹ : ℝ))
      exact ((hd0.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [logp]; ring)).congr_fderiv
        (by ext v; simp [negInner]; rfl)).fderiv
    simp_rw [h1]; rw [negInner.hasFDerivAt.fderiv]
    change -(⟪u, u⟫) ≤ -(1 : ℝ) * ‖u‖ ^ 2; rw [real_inner_self_eq_norm_sq]; ring_nf; rfl

private lemma stdMu_tilted_data :
    Integrable (fun x : E1 ↦ Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ)))) volume ∧
    stdMu = (volume : Measure E1).tilted (fun x ↦ -((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) := by
  have huniv : stdMu Set.univ = 1 := measure_univ
  rw [stdMu_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  let c0 : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2); have hc0pos : 0 < c0 := by positivity
  rw [show (fun x : E1 ↦ ENNReal.ofReal (c0 * Real.exp (-‖x‖ ^ 2 / 2))) =
      fun x : E1 ↦ ENNReal.ofReal c0 *
        ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ)))) from funext fun x ↦ by
      rw [dist_zero_right, Real.rpow_two, ← ENNReal.ofReal_mul hc0pos.le]; congr 2; ring_nf,
    lintegral_const_mul _ (by fun_prop)] at huniv
  have hlt : ∫⁻ x : E1, ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ)))) ∂volume <
      ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0pos).ne'] at huniv
    exact ENNReal.top_ne_one huniv
  have hint : Integrable (fun x : E1 ↦ Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ)))) volume :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_norm _).2
      (by simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hlt)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul hc0pos.le] at huniv
  have hIpos : 0 < ∫ x : E1, Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) ∂volume :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun h0 ↦ by
      rw [← h0, mul_zero, ENNReal.ofReal_zero] at huniv; exact zero_ne_one huniv
  have hZ : c0 * ∫ x : E1, Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) ∂volume = 1 := by
    have h := congrArg ENNReal.toReal huniv
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc0pos.le hIpos.le), ENNReal.toReal_one] at h
  refine ⟨hint, ?_⟩; ext s hs; rw [stdMu_eq_withDensity, withDensity_apply _ hs, tilted_apply]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [show Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) /
      ∫ z : E1, Real.exp (-((1 / 2 : ℝ) * dist z 0 ^ (2 : ℝ))) ∂volume =
      c0 * Real.exp (-‖x‖ ^ 2 / 2) by
    rw [div_eq_iff hIpos.ne', mul_right_comm, hZ, one_mul, dist_zero_right, Real.rpow_two]
    congr 1; ring]
private lemma boltzmannEntropy_eq_klDiv_stdMu (θ : ProbabilityMeasure E1)
    (hm : TauCeti.HasFiniteMoment 2 θ.toMeasure) :
    TauCeti.boltzmannEntropy volume θ.toMeasure = (klDiv θ.toMeasure stdMu : EReal) +
      ((-(1 / 2 * ∫ x : E1, dist x 0 ^ (2 : ℝ) ∂θ.toMeasure) -
        Real.log (∫ x : E1, Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) ∂volume) : ℝ) :
        EReal) := by
  have hbe := TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add
    (m := (volume : Measure E1)) (a := (1 / 2 : ℝ)) (x₀ := (0 : E1)) (p := (2 : ℝ≥0∞))
    (by simpa only [ENNReal.toReal_ofNat] using stdMu_tilted_data.1)
    (TauCeti.WassersteinSpace.mk θ hm)
  rw [congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _),
    show (volume : Measure E1).tilted (fun x ↦ -((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ≥0∞).toReal)) =
      stdMu by simpa only [ENNReal.toReal_ofNat] using stdMu_tilted_data.2.symm] at hbe
  simpa only [ENNReal.toReal_ofNat] using hbe
private lemma klDiv_marginalFst_rect_eq (ρ : TauCeti.WassersteinSpace 2 W2) :
    (klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure stdMu : EReal) = marginalEntropyFst ρ +
      (((1 / 2 : ℝ) * ∫ x : E1, dist x 0 ^ (2 : ℝ) ∂
          (marginalFst ρ.toProbabilityMeasure).toMeasure +
        Real.log (∫ x : E1, Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) ∂volume) : ℝ) :
          EReal) := by
  have hbe := boltzmannEntropy_eq_klDiv_stdMu (marginalFst ρ.toProbabilityMeasure)
    ((hasFiniteMoment_two_iff_marginals ρ.toProbabilityMeasure).1 ρ.hasFiniteMoment).1
  rw [← marginalEntropyFst_def ρ] at hbe
  rw [hbe, add_assoc, ← EReal.coe_add, show (-(1 / 2 * ∫ x : E1, dist x 0 ^ (2 : ℝ) ∂
      (marginalFst ρ.toProbabilityMeasure).toMeasure) -
      Real.log (∫ x : E1, Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) ∂volume)) +
      (1 / 2 * ∫ x : E1, dist x 0 ^ (2 : ℝ) ∂(marginalFst ρ.toProbabilityMeasure).toMeasure +
      Real.log (∫ x : E1, Real.exp (-((1 / 2 : ℝ) * dist x 0 ^ (2 : ℝ))) ∂volume)) = 0 by ring,
    EReal.coe_zero, add_zero]
private lemma klDiv_marginalSnd_rectP0_ne_top :
    klDiv (marginalSnd rectP0.toProbabilityMeasure).toMeasure stdMu ≠ ⊤ := by
  have hbe := boltzmannEntropy_eq_klDiv_stdMu (marginalSnd rectP0.toProbabilityMeasure)
    ((hasFiniteMoment_two_iff_marginals rectP0.toProbabilityMeasure).1 rectP0.hasFiniteMoment).2
  have hvol : volume (rJ0 ∪ rJ1) = 2 := by
    rw [measure_union disjoint_rJ0_rJ1 measurableSet_rJ1, volume_rJ0, volume_rJ1]; norm_num
  have hent := boltzmannEntropy_withDensity_coordIndicator
    (measurableSet_rJ0.union measurableSet_rJ1) (by rw [hvol]; norm_num) (1 / 2 : ℝ≥0)
  intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe,
    marginalSnd_rectP0_eq_withDensity, hent] at hbe; exact EReal.coe_ne_top _ hbe
private lemma integral_dist_sq_marginalFst_rectP0_le :
    ∫ x : E1, dist x 0 ^ (2 : ℝ) ∂
      (marginalFst rectP0.toProbabilityMeasure).toMeasure ≤ 9 / 100 := by
  have hS : MeasurableSet (coordEquiv ⁻¹' (rI0 ∪ rI1)) :=
    (measurableSet_rI0.union measurableSet_rI1).preimage coordEquiv.continuous.measurable
  have hae : ∀ᵐ x ∂(marginalFst rectP0.toProbabilityMeasure).toMeasure,
      x ∈ coordEquiv ⁻¹' (rI0 ∪ rI1) := by
    rw [ae_iff, marginalFst_rectP0]
    change (volume.withDensity ((coordEquiv ⁻¹' (rI0 ∪ rI1)).indicator fun _ ↦ (5 : ℝ≥0∞)))
      (coordEquiv ⁻¹' (rI0 ∪ rI1))ᶜ = 0
    rw [withDensity_apply _ hS.compl,
      setLIntegral_congr_fun hS.compl fun _ hx ↦ indicator_of_notMem hx _]; simp
  have hint : Integrable (fun x : E1 ↦ dist x 0 ^ (2 : ℝ))
      (marginalFst rectP0.toProbabilityMeasure).toMeasure := by
    simpa only [TauCeti.WassersteinSpace.coe_mk, ENNReal.toReal_ofNat] using
      TauCeti.WassersteinSpace.integrable_dist_rpow (TauCeti.WassersteinSpace.mk
        (marginalFst rectP0.toProbabilityMeasure)
        ((hasFiniteMoment_two_iff_marginals rectP0.toProbabilityMeasure).1
          rectP0.hasFiniteMoment).1) 0
  refine (integral_mono_ae hint (integrable_const (9 / 100)) ?_).trans_eq (by simp)
  filter_upwards [hae] with x hx
  rw [dist_zero_right, Real.rpow_two, norm_sq_e1, mem_preimage, mem_union, coordEquiv_apply] at *
  rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;> nlinarith [hx0, hx1]
private lemma entropicEnergy_zero_rect_vals :
    ∃ a b : ℝ,
      (entropicEnergy (fun _ ↦ 0) stdMu stdMu 1 rectP0 : EReal) = (a : EReal) ∧
      (entropicEnergy (fun _ ↦ 0) stdMu stdMu 1 rectP1 : EReal) = (a : EReal) ∧
      (entropicEnergy (fun _ ↦ 0) stdMu stdMu 1 rectMid : EReal) = (b : EReal) ∧
      (1 / 5 : ℝ) < b - a := by
  let K2 := klDiv (marginalSnd rectP0.toProbabilityMeasure).toMeasure stdMu
  have hK2ne : K2 ≠ ⊤ := klDiv_marginalSnd_rectP0_ne_top
  have hk0 := klDiv_marginalFst_rect_eq rectP0; have hkm := klDiv_marginalFst_rect_eq rectMid
  rw [marginalEntropyFst_rectP0] at hk0; rw [marginalEntropyFst_rectMid] at hkm
  have hk0ne : klDiv (marginalFst rectP0.toProbabilityMeasure).toMeasure stdMu ≠ ⊤ :=
    fun htop ↦ by rw [htop, EReal.coe_ennreal_top] at hk0; exact EReal.coe_ne_top _ hk0.symm
  have hkmne : klDiv (marginalFst rectMid.toProbabilityMeasure).toMeasure stdMu ≠ ⊤ :=
    fun htop ↦ by rw [htop, EReal.coe_ennreal_top] at hkm; exact EReal.coe_ne_top _ hkm.symm
  have hE : ∀ ρ : TauCeti.WassersteinSpace 2 W2,
      (entropicEnergy (fun _ ↦ 0) stdMu stdMu 1 ρ : EReal) =
        (klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure stdMu : EReal) +
          (klDiv (marginalSnd ρ.toProbabilityMeasure).toMeasure stdMu : EReal) := fun ρ ↦ by
    rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def]; simp [EReal.coe_ennreal_add]
  let a := (klDiv (marginalFst rectP0.toProbabilityMeasure).toMeasure stdMu).toReal + K2.toReal
  let b := (klDiv (marginalFst rectMid.toProbabilityMeasure).toMeasure stdMu).toReal + K2.toReal
  refine ⟨a, b,
    by rw [hE, ← EReal.coe_ennreal_toReal hk0ne, ← EReal.coe_ennreal_toReal hK2ne, ← EReal.coe_add],
    by rw [hE, marginalFst_rectP1, ← marginalFst_rectP0, marginalSnd_rectP1_eq_rectP0,
      ← EReal.coe_ennreal_toReal hk0ne, ← EReal.coe_ennreal_toReal hK2ne, ← EReal.coe_add],
    by rw [hE, marginalSnd_rectMid_eq_rectP0, ← EReal.coe_ennreal_toReal hkmne,
      ← EReal.coe_ennreal_toReal hK2ne, ← EReal.coe_add], ?_⟩
  rw [← EReal.coe_ennreal_toReal hk0ne, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hk0
  rw [← EReal.coe_ennreal_toReal hkmne, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hkm
  have hint_mid : 0 ≤ ∫ x : E1, dist x 0 ^ (2 : ℝ) ∂
      (marginalFst rectMid.toProbabilityMeasure).toMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _
  have hint_0_le := integral_dist_sq_marginalFst_rectP0_le
  have hlog_diff : Real.log 10 - Real.log 5 = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hlog2 := half_lt_log_two; dsimp [a, b]; linarith

/-- Concrete counterexample to `thm:displacement_convexity_E` (`arxiv.tex:227-229`) with `c = 0`,
`μ = ν = N(0, 1)`, `Λ = 1`, `λ̃ = 0`, and `λ = 1`: all standing assumptions hold, yet both
`IsDisplacementConvexPaper λ'` (for all `λ' ≤ 10`) and `IsDisplacementConvex λ'` (for all `λ' ≥ 0`)
fail, in particular at `λ' = 0 + 1 * 1 = 1`. -/
theorem thm_displacement_convexity_E_concrete_false :
    let c : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    AssumpAdmissible c μ μ ∧ AssumpConvex c μ μ 0 1 ∧
      (∀ lam' : ℝ, lam' ≤ 10 →
        ¬ IsDisplacementConvexPaper lam' (fun ρ ↦ (entropicEnergy c μ μ 1 ρ : EReal))) ∧
      (∀ lam' : ℝ, 0 ≤ lam' →
        ¬ IsDisplacementConvex lam' (fun ρ ↦ (entropicEnergy c μ μ 1 ρ : EReal))) := by
  obtain ⟨a, b, hE0, hE1, hEm, hgap⟩ := entropicEnergy_zero_rect_vals
  have hns0 := nullSingletonClass_of_ac_w2 (ρ := (rectP0 : ProbabilityMeasure W2).toMeasure)
    (by rw [coe_rectP0]; exact withDensity_absolutelyContinuous _ _)
  have hns1 := nullSingletonClass_of_ac_w2 (ρ := (rectP1 : ProbabilityMeasure W2).toMeasure)
    (by rw [coe_rectP1]; exact withDensity_absolutelyContinuous _ _)
  have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨fun _ ↦ le_rfl, continuous_const.lowerSemicontinuous, inferInstance, inferInstance,
      hasFiniteMoment_stdMu, hasFiniteMoment_stdMu, integrable_zero _ _ _⟩,
    ⟨contDiff_const, fun _ _ ↦ by simp, assumpConvex_stdMu_logDens, assumpConvex_stdMu_logDens⟩,
    fun lam' hlam' hcvx ↦ ?_, fun lam' hlam' hcvx ↦ ?_⟩
  · rw [isDisplacementConvexPaper_def] at hcvx
    have h0 := hcvx rectP0 rectP1 hns0 hns1 rectGamma
      isOptimalQuadraticCoupling_rectGamma (1 / 2) hs
    rw [show wassersteinInterpolant isOptimalQuadraticCoupling_rectGamma (1 / 2) = rectMid from rfl,
      hEm, hE0, hE1, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h0
    have hterm : lam' / 2 * dist rectP0 rectP1 ^ 2 ≤ 1 / 5 := by
      rcases le_or_gt 0 lam' with _ | _
      · exact (mul_le_mul (show lam' / 2 ≤ 5 by linarith) dist_sq_rectP0_rectP1_le
          (sq_nonneg _) (by norm_num)).trans (by norm_num)
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (by norm_num)
    linarith
  · rw [isDisplacementConvex_def] at hcvx
    have h0 := hcvx rectP0 rectP1 hns0 hns1 rectGamma
      isOptimalQuadraticCoupling_rectGamma (1 / 2) hs
    rw [show wassersteinInterpolant isOptimalQuadraticCoupling_rectGamma (1 / 2) = rectMid from rfl,
      hEm, hE0, hE1, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h0
    have hterm : 0 ≤ lam' / 2 * (1 / 2) * (1 - 1 / 2) * dist rectP0 rectP1 ^ 2 := by positivity
    linarith

/-- Universal refutation of `thm:displacement_convexity_E` (`arxiv.tex:227-229`): neither
`IsDisplacementConvexPaper (λ̃ + Λ * λ)` nor `IsDisplacementConvex (λ̃ + Λ * λ)` holds for
all admissible convex instances with `0 < Λ` and `0 < λ̃ + Λ * λ`. -/
theorem thm_displacement_convexity_E_false :
    ¬ (∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
        (Λ lamTilde lam : ℝ),
        AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lam →
        0 < Λ → 0 < lamTilde + Λ * lam →
        IsDisplacementConvexPaper (lamTilde + Λ * lam)
          (fun ρ ↦ (entropicEnergy c μ ν Λ ρ : EReal))) ∧
    ¬ (∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
        (Λ lamTilde lam : ℝ),
        AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lam →
        0 < Λ → 0 < lamTilde + Λ * lam →
        IsDisplacementConvex (lamTilde + Λ * lam)
          (fun ρ ↦ (entropicEnergy c μ ν Λ ρ : EReal))) := by
  obtain ⟨hadm, hcvx, hpaper, hmcc⟩ := thm_displacement_convexity_E_concrete_false
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h 1 1 (fun _ ↦ 0) stdMu stdMu 1 0 1 hadm hcvx one_pos (by norm_num)
    rw [zero_add, one_mul] at h1; exact hpaper 1 (by norm_num) h1
  · have h1 := h 1 1 (fun _ ↦ 0) stdMu stdMu 1 0 1 hadm hcvx one_pos (by norm_num)
    rw [zero_add, one_mul] at h1; exact hmcc 1 (by norm_num) h1

/-! ### Separable quadratic Gaussian counterexample for `thm:cv` (`arxiv.tex:238-243`) -/

private def sepQuadCost (z : E1 × E1) : ℝ := (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2
private abbrev halfMat : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
private lemma halfMat_posDef : halfMat.PosDef := Matrix.PosDef.one.smul (by positivity)
private lemma halfMat_det : halfMat.det = 1 / 2 := by rw [Matrix.det_fin_one]; simp
private lemma halfMat_inv : halfMat⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_right_inv <| by simp only [Matrix.mul_smul, mul_one, smul_smul]; norm_num
private abbrev halfEta : Measure E1 := ProbabilityTheory.multivariateGaussian 0 halfMat
private lemma hasFiniteMoment_halfEta : TauCeti.HasFiniteMoment 2 halfEta := by
  have hmem : MemLp id 2 halfEta := ProbabilityTheory.IsGaussian.memLp_two_id
  exact TauCeti.hasFiniteMoment_def.2 ⟨0, by simpa [eDist_eq_eNorm_sub] using hmem.eNorm⟩
private lemma stdMu_eq_pdf :
    stdMu = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0
private lemma pdf_ratio_halfEta_stdMu (x : E1) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 halfMat x /
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 x =
      Real.sqrt 2 * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    halfMat_det, halfMat_inv]
  rw [show ⟪x, ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x⟫ = 2 * ‖x‖ ^ 2 by
    rw [Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]]
  rw [show (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) = Real.sqrt 2 by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      one_div, Real.inv_rpow (by norm_num), inv_inv, ← one_div, Real.sqrt_eq_rpow]]
  rw [show -(2 * ‖x‖ ^ 2) / 2 = -(‖x‖ ^ 2 / 2) + -(‖x‖ ^ 2 / 2) by ring, Real.exp_add]
  field_simp [(by positivity : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≠ 0), (Real.exp_pos _).ne']
private lemma integral_exp_neg_half_norm_sq_stdMu :
    ∫ x : E1, Real.exp (-(‖x‖ ^ 2 / 2)) ∂stdMu = (Real.sqrt 2)⁻¹ := by
  have huniv : halfEta Set.univ = 1 := measure_univ
  change ProbabilityTheory.multivariateGaussian 0 halfMat Set.univ = 1 at huniv
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity halfMat_posDef 0,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hfun : (fun x : E1 ↦ TauCeti.Probability.multivariateGaussianPDF 0 halfMat x) =
      fun x : E1 ↦ ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(‖x‖ ^ 2 / 2))) *
        TauCeti.Probability.multivariateGaussianPDF 0 1 x := funext fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (by positivity), ← pdf_ratio_halfEta_stdMu x,
      div_mul_cancel₀ _ (TauCeti.Probability.multivariateGaussianPDFReal_pos
        (show (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ).det by simp) 0 x).ne']
  have hlint : ∫⁻ x : E1, ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(‖x‖ ^ 2 / 2))) ∂stdMu = 1 := by
    rw [stdMu_eq_pdf, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
    rw [hfun] at huniv; simpa [mul_comm] using huniv
  have hint : Integrable (fun x : E1 ↦ Real.sqrt 2 * Real.exp (-(‖x‖ ^ 2 / 2))) stdMu :=
    Integrable.of_bound (by fun_prop) (Real.sqrt 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)] at hlint
  have hreal : ∫ x : E1, Real.sqrt 2 * Real.exp (-(‖x‖ ^ 2 / 2)) ∂stdMu = 1 := by
    have h := congrArg ENNReal.toReal hlint
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_one] at h
  rw [integral_const_mul] at hreal; exact eq_inv_of_mul_eq_one_right hreal
private lemma stdMu_tilted_eq_halfEta :
    stdMu.tilted (fun x : E1 ↦ -(‖x‖ ^ 2 / 2)) = halfEta := by
  have heq_half :
      halfEta = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 halfMat) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity halfMat_posDef 0
  ext s hs
  rw [tilted_apply, heq_half, withDensity_apply _ hs, integral_exp_neg_half_norm_sq_stdMu,
    stdMu_eq_pdf, setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_; dsimp only [Pi.mul_apply]
  rw [div_inv_eq_mul, mul_comm _ (Real.sqrt 2), TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1; have hr := pdf_ratio_halfEta_stdMu x
  rw [div_eq_iff (TauCeti.Probability.multivariateGaussianPDFReal_pos
    (show (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ).det by simp) 0 x).ne'] at hr
  rw [mul_comm, hr]
private lemma assumpAdmissible_sepQuadCost : AssumpAdmissible sepQuadCost stdMu stdMu := by
  have hmem : MemLp id 2 stdMu := ProbabilityTheory.IsGaussian.memLp_two_id
  have hsq : Integrable (fun x : E1 ↦ ‖x‖ ^ 2) stdMu :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  refine ⟨fun z ↦ by dsimp [sepQuadCost]; positivity,
    (by unfold sepQuadCost; fun_prop : Continuous sepQuadCost).lowerSemicontinuous,
    inferInstance, inferInstance, hasFiniteMoment_stdMu, hasFiniteMoment_stdMu, ?_⟩
  rw [show sepQuadCost = fun z : E1 × E1 ↦ ‖z.1‖ ^ 2 / 2 + ‖z.2‖ ^ 2 / 2 from
    funext fun _ ↦ by dsimp [sepQuadCost]; ring]
  exact ((hsq.div_const 2).comp_fst stdMu).add ((hsq.div_const 2).comp_snd stdMu)
private lemma assumpConvex_sepQuadCost : AssumpConvex sepQuadCost stdMu stdMu 1 1 := by
  have hce : (fun z : W2 ↦ sepQuadCost (WithLp.ofLp z)) = fun z : W2 ↦ ‖z‖ ^ 2 / 2 := by
    ext z; dsimp [sepQuadCost]; rw [WithLp.prod_norm_sq_eq_of_L2]
  refine ⟨by rw [hce]; exact (contDiff_id.norm_sq ℝ).div_const 2, fun z v ↦ ?_,
    assumpConvex_stdMu_logDens, assumpConvex_stdMu_logDens⟩
  rw [hce, one_mul]; let idInner : W2 →L[ℝ] (W2 →L[ℝ] ℝ) := innerSL ℝ
  have h1 : ∀ w : W2, fderiv ℝ (fun u : W2 ↦ ‖u‖ ^ 2 / 2) w = idInner w := fun w ↦ by
    have hsq : HasFDerivAt (fun y : W2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
      simpa only [sub_zero, two_smul] using TauCeti.hasFDerivAt_norm_sq_sub (0 : W2) w
    exact (((hsq.const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by dsimp; ring)).congr_fderiv
      (by rw [smul_smul]; norm_num; rfl)).fderiv
  simp_rw [h1]; rw [idInner.hasFDerivAt.fderiv]
  change ‖v‖ ^ 2 ≤ ⟪v, v⟫; rw [real_inner_self_eq_norm_sq]

private lemma klDiv_stdMu_add_half_sq (θ : ProbabilityMeasure E1)
    (hθsq : Integrable (fun x : E1 ↦ ‖x‖ ^ 2 / 2) θ.toMeasure) :
    (klDiv θ.toMeasure stdMu : EReal) +
        ((∫ x : E1, ‖x‖ ^ 2 / 2 ∂θ.toMeasure : ℝ) : EReal) =
      (klDiv θ.toMeasure halfEta : EReal) + ((Real.log 2 / 2 : ℝ) : EReal) := by
  have hint_exp : Integrable (fun x : E1 ↦ Real.exp (-(‖x‖ ^ 2 / 2))) stdMu :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖]))
  have hkt := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := stdMu) (μ := θ.toMeasure)
    (f := fun x : E1 ↦ -(‖x‖ ^ 2 / 2)) hint_exp hθsq.neg
  have hbe_eq : TauCeti.boltzmannEntropy stdMu θ.toMeasure = (klDiv θ.toMeasure stdMu : EReal) :=
    (TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)).symm
  rw [stdMu_tilted_eq_halfEta, hbe_eq, integral_neg, integral_exp_neg_half_norm_sq_stdMu,
    probReal_univ, one_mul, Real.log_inv, Real.log_sqrt (by norm_num),
    ← EReal.coe_one, EReal.add_sub_cancel_right] at hkt
  rcases eq_or_ne (klDiv θ.toMeasure stdMu) ⊤ with htop | hne
  · rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_coe] at hkt
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe, hkt, EReal.top_add_coe]
  · have hhalf_ne : klDiv θ.toMeasure halfEta ≠ ⊤ := fun htop ↦ by
      rw [htop, ← EReal.coe_ennreal_toReal hne, EReal.coe_ennreal_top, ← EReal.coe_sub,
        ← EReal.coe_add] at hkt; exact EReal.coe_ne_top _ hkt.symm
    rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_ennreal_toReal hhalf_ne] at hkt ⊢
    norm_cast at hkt ⊢; linarith

private lemma entropicEnergy_sepQuadCost_eq (ρ : TauCeti.WassersteinSpace 2 W2) :
    (entropicEnergy sepQuadCost stdMu stdMu 1 ρ : EReal) =
      (klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure halfEta : EReal) +
        (klDiv (marginalSnd ρ.toProbabilityMeasure).toMeasure halfEta : EReal) +
        ((Real.log 2 : ℝ) : EReal) := by
  have hm := (hasFiniteMoment_two_iff_marginals ρ.toProbabilityMeasure).1 ρ.hasFiniteMoment
  have hproj : ∀ (π : W2 →L[ℝ] E1) (θ : ProbabilityMeasure E1),
      ρ.toProbabilityMeasure.toMeasure.map π = θ.toMeasure →
      TauCeti.HasFiniteMoment 2 θ.toMeasure →
      Integrable (fun x : E1 ↦ ‖x‖ ^ 2 / 2) θ.toMeasure ∧
        ∫⁻ z : W2, ENNReal.ofReal (‖π z‖ ^ 2 / 2) ∂ρ.toProbabilityMeasure.toMeasure =
          ENNReal.ofReal (∫ x : E1, ‖x‖ ^ 2 / 2 ∂θ.toMeasure) := fun π θ hmap hθ ↦ by
    have hsq : Integrable (fun x : E1 ↦ ‖x‖ ^ 2 / 2) θ.toMeasure := by
      simpa only [TauCeti.WassersteinSpace.coe_mk, dist_zero_right, ENNReal.toReal_ofNat,
        Real.rpow_two] using (TauCeti.WassersteinSpace.integrable_dist_rpow
          (TauCeti.WassersteinSpace.mk θ hθ) 0).div_const 2
    have hcomp : Integrable (fun z : W2 ↦ ‖π z‖ ^ 2 / 2) ρ.toProbabilityMeasure.toMeasure :=
      (⟨π.continuous.measurable, hmap⟩ : MeasurePreserving π _ _).integrable_comp_of_integrable hsq
    refine ⟨hsq, ?_⟩
    have hsq_map : Integrable (fun x : E1 ↦ ‖x‖ ^ 2 / 2)
        (ρ.toProbabilityMeasure.toMeasure.map π) := by rw [hmap]; exact hsq
    rw [← ofReal_integral_eq_lintegral_ofReal hcomp (ae_of_all _ fun _ ↦ by positivity),
      ← integral_map π.continuous.measurable.aemeasurable hsq_map.aestronglyMeasurable, hmap]
  obtain ⟨h1sq, h1i⟩ := hproj (jointProjLeft 1 1) _ (coe_marginalFst _).symm hm.1
  obtain ⟨h2sq, h2i⟩ := hproj (jointProjRight 1 1) _ (coe_marginalSnd _).symm hm.2
  have hsplit : (fun z : W2 ↦ ENNReal.ofReal (sepQuadCost (WithLp.ofLp z))) =
      fun z : W2 ↦ ENNReal.ofReal (‖jointProjLeft 1 1 z‖ ^ 2 / 2) +
        ENNReal.ofReal (‖jointProjRight 1 1 z‖ ^ 2 / 2) := funext fun z ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
    simp only [sepQuadCost, jointProjLeft_apply, jointProjRight_apply]; ring
  have hcost : ∫⁻ z : W2, ENNReal.ofReal (sepQuadCost (WithLp.ofLp z))
        ∂ρ.toProbabilityMeasure.toMeasure =
      ENNReal.ofReal (∫ x : E1, ‖x‖ ^ 2 / 2 ∂(marginalFst ρ.toProbabilityMeasure).toMeasure) +
        ENNReal.ofReal (∫ y : E1, ‖y‖ ^ 2 / 2 ∂(marginalSnd ρ.toProbabilityMeasure).toMeasure) := by
    rw [hsplit, lintegral_add_left (by fun_prop), h1i, h2i]
  rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def, hcost]
  simp only [ENNReal.ofReal_one, one_mul, EReal.coe_ennreal_add]
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg fun _ ↦ by positivity),
    max_eq_left (integral_nonneg fun _ ↦ by positivity)]
  rw [show ((∫ x : E1, ‖x‖ ^ 2 / 2 ∂(marginalFst ρ.toProbabilityMeasure).toMeasure : ℝ) : EReal) +
        ((∫ y : E1, ‖y‖ ^ 2 / 2 ∂(marginalSnd ρ.toProbabilityMeasure).toMeasure : ℝ) : EReal) +
        ((klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure stdMu : EReal) +
          (klDiv (marginalSnd ρ.toProbabilityMeasure).toMeasure stdMu : EReal)) =
      ((klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure stdMu : EReal) +
          ((∫ x : E1, ‖x‖ ^ 2 / 2 ∂
            (marginalFst ρ.toProbabilityMeasure).toMeasure : ℝ) : EReal)) +
        ((klDiv (marginalSnd ρ.toProbabilityMeasure).toMeasure stdMu : EReal) +
          ((∫ y : E1, ‖y‖ ^ 2 / 2 ∂
            (marginalSnd ρ.toProbabilityMeasure).toMeasure : ℝ) : EReal)) by ac_rfl,
    klDiv_stdMu_add_half_sq _ h1sq, klDiv_stdMu_add_half_sq _ h2sq, add_add_add_comm,
    ← EReal.coe_add, show (Real.log 2 / 2 : ℝ) + Real.log 2 / 2 = Real.log 2 by ring]

private lemma isMinOn_sepQuadCost_of_marginals {ρ : TauCeti.WassersteinSpace 2 W2}
    (h1 : (marginalFst ρ.toProbabilityMeasure).toMeasure = halfEta)
    (h2 : (marginalSnd ρ.toProbabilityMeasure).toMeasure = halfEta) :
    IsMinOn (entropicEnergy sepQuadCost stdMu stdMu 1) Set.univ ρ := by
  intro σ _
  have hρ : (entropicEnergy sepQuadCost stdMu stdMu 1 ρ : EReal) = ((Real.log 2 : ℝ) : EReal) := by
    rw [entropicEnergy_sepQuadCost_eq, h1, h2, klDiv_self]; simp
  have hσ : ((Real.log 2 : ℝ) : EReal) ≤ (entropicEnergy sepQuadCost stdMu stdMu 1 σ : EReal) := by
    rw [entropicEnergy_sepQuadCost_eq]
    calc ((Real.log 2 : ℝ) : EReal) = 0 + 0 + ((Real.log 2 : ℝ) : EReal) := by simp
      _ ≤ _ := add_le_add (add_le_add (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _))
          le_rfl
  rw [← hρ, EReal.coe_ennreal_le_coe_ennreal_iff] at hσ; exact hσ

private def statProdRho0 : TauCeti.WassersteinSpace 2 W2 :=
  wassersteinOfCoupling (halfEta.prod halfEta)
    (by simpa [Measure.fst_prod] using hasFiniteMoment_halfEta)
    (by simpa [Measure.snd_prod] using hasFiniteMoment_halfEta)
private def statDiagRhoBar : TauCeti.WassersteinSpace 2 W2 :=
  wassersteinOfCoupling halfEta.diagonalCoupling
    (by simpa [halfEta.isCoupling_diagonalCoupling.fst_eq] using hasFiniteMoment_halfEta)
    (by simpa [halfEta.isCoupling_diagonalCoupling.snd_eq] using hasFiniteMoment_halfEta)

private lemma statProdRho0_ne_statDiagRhoBar : statProdRho0 ≠ statDiagRhoBar := by
  intro heq
  have hmeas : (statProdRho0 : ProbabilityMeasure W2).toMeasure =
      (statDiagRhoBar : ProbabilityMeasure W2).toMeasure := by rw [heq]
  rw [statProdRho0, statDiagRhoBar, coe_wassersteinOfCoupling, coe_wassersteinOfCoupling] at hmeas
  have hdiagSet : MeasurableSet {p : E1 × E1 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hleft : (halfEta.prod halfEta) {p : E1 × E1 | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiagSet]
    have hsing : ∀ x : E1, halfEta {x} = 0 := fun x ↦ by
      change ProbabilityTheory.multivariateGaussian 0 halfMat {x} = 0
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity halfMat_posDef 0]
      exact withDensity_absolutelyContinuous _ _ (nullSingletonClass_e1_volume.measure_singleton x)
    simp [hsing]
  have hright : halfEta.diagonalCoupling {p : E1 × E1 | p.1 = p.2} = 1 := by
    rw [Measure.diagonalCoupling_apply _ hdiagSet]; simp [measure_univ]
  rw [show halfEta.prod halfEta = halfEta.diagonalCoupling by
    simpa using congrArg couplingOfJoint hmeas, hright] at hleft; exact zero_ne_one hleft.symm

private lemma statProdRho0_fst :
    (marginalFst statProdRho0.toProbabilityMeasure).toMeasure = halfEta := by
  rw [statProdRho0, ← couplingOfJoint_fst, coe_wassersteinOfCoupling,
    couplingOfJoint_jointOfCoupling, Measure.fst_prod]
private lemma statProdRho0_snd :
    (marginalSnd statProdRho0.toProbabilityMeasure).toMeasure = halfEta := by
  rw [statProdRho0, ← couplingOfJoint_snd, coe_wassersteinOfCoupling,
    couplingOfJoint_jointOfCoupling, Measure.snd_prod]
private lemma statProdRho0_isMinOn :
    IsMinOn (entropicEnergy sepQuadCost stdMu stdMu 1) Set.univ statProdRho0 :=
  isMinOn_sepQuadCost_of_marginals statProdRho0_fst statProdRho0_snd
private lemma statDiagRhoBar_isMinOn :
    IsMinOn (entropicEnergy sepQuadCost stdMu stdMu 1) Set.univ statDiagRhoBar :=
  isMinOn_sepQuadCost_of_marginals
    (by rw [statDiagRhoBar, ← couplingOfJoint_fst, coe_wassersteinOfCoupling,
          couplingOfJoint_jointOfCoupling]; exact halfEta.isCoupling_diagonalCoupling.fst_eq)
    (by rw [statDiagRhoBar, ← couplingOfJoint_snd, coe_wassersteinOfCoupling,
          couplingOfJoint_jointOfCoupling]; exact halfEta.isCoupling_diagonalCoupling.snd_eq)

/-- Refutation of the uniqueness clause of `thm:cv` (`arxiv.tex:238-243`): under
`AssumpAdmissible`, `AssumpConvex`, `0 < Λ`, and `0 < λ̃ + Λ * λ`, `entropicEnergy` need not admit
a unique minimizer in `WassersteinSpace 2`. -/
theorem thm_cv_unique_minimizer_false :
    ¬ (∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
        (Λ lamTilde lam : ℝ),
        AssumpAdmissible c μ ν → AssumpConvex c μ ν lamTilde lam →
        0 < Λ → 0 < lamTilde + Λ * lam →
        ∃! rhoBar : TauCeti.WassersteinSpace 2
          (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
          IsMinOn (entropicEnergy c μ ν Λ) Set.univ rhoBar) := by
  intro h
  obtain ⟨_, _, huniq⟩ := h 1 1 sepQuadCost stdMu stdMu 1 1 1
    assumpAdmissible_sepQuadCost assumpConvex_sepQuadCost one_pos (by norm_num)
  exact statProdRho0_ne_statDiagRhoBar
    ((huniq statProdRho0 statProdRho0_isMinOn).trans
      (huniq statDiagRhoBar statDiagRhoBar_isMinOn).symm)

/-- Refutation of the literal printed contraction inequality in `thm:cv` (`arxiv.tex:241`),
`W₂(ρ(t), ρ̄) ≤ exp(-rate * t) W₂(ρ(t), ρ(0))`: whenever `ρ 0 ≠ ρ̄`, evaluating at `t = 0` gives
`0 < dist (ρ 0) ρ̄ ≤ 0`, a contradiction for every `rate : ℝ`. -/
theorem thm_cv_literal_bound_false {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {ρ : ℝ → TauCeti.WassersteinSpace 2 X} {rhoBar : TauCeti.WassersteinSpace 2 X}
    (hne : ρ 0 ≠ rhoBar) (rate : ℝ) :
    ¬ (∀ t : ℝ, 0 ≤ t → dist (ρ t) rhoBar ≤ Real.exp (-rate * t) * dist (ρ t) (ρ 0)) := by
  intro h; have h0 := h 0 le_rfl
  simp only [mul_zero, Real.exp_zero, dist_self] at h0; exact hne (dist_le_zero.mp h0)

private abbrev statPot (z : W2) : ℝ :=
  sepQuadCost (WithLp.ofLp z) +
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 halfMat (WithLp.ofLp z).1 /
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 (WithLp.ofLp z).1) +
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 halfMat (WithLp.ofLp z).2 /
      TauCeti.Probability.multivariateGaussianPDFReal 0 1 (WithLp.ofLp z).2)

private lemma gradient_statPot (z : W2) : gradient statPot z = 0 := by
  have hpot : statPot = fun _ : W2 ↦ Real.log 2 := funext fun w ↦ by
    rw [statPot, pdf_ratio_halfEta_stdMu, pdf_ratio_halfEta_stdMu,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_sqrt (by norm_num)]
    dsimp [sepQuadCost]; ring
  rw [hpot]; exact gradient_const z (Real.log 2)

/-- Concrete stationary Gaussian counterexample to `thm:cv` (`arxiv.tex:238-243`): for
`c(x, y) = (‖x‖^2 + ‖y‖^2) / 2`, `μ = ν = N(0, 1)`, `Λ = 1`, `λ̃ = 1`, `λ = 1`, and
`η = N(0, 1/2)`, both `ρ₀ = η ⊗ η` and `ρ̄ = diag(η)` are global minimizers of `entropicEnergy`,
have identically zero Wasserstein velocity gradient everywhere on `W2`, satisfy `ρ₀ ≠ ρ̄`, and the
stationary curve `t ↦ ρ₀` solves the continuity equation, curve-of-maximal-slope formulation, and
`0`-EVI while violating exponential contraction toward `ρ̄`. -/
theorem thm_cv_stationary_contraction_false :
    let W := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    let c : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun z ↦ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let η : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ProbabilityTheory.multivariateGaussian 0
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let pot : W → ℝ := fun z ↦
      c (WithLp.ofLp z) +
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
            ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (WithLp.ofLp z).1 /
          TauCeti.Probability.multivariateGaussianPDFReal 0
            (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.ofLp z).1) +
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
            ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (WithLp.ofLp z).2 /
          TauCeti.Probability.multivariateGaussianPDFReal 0
            (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.ofLp z).2)
    AssumpAdmissible c μ μ ∧ AssumpConvex c μ μ 1 1 ∧
      (∀ z : W, gradient pot z = 0) ∧
      ∃ (ρ₀ rhoBar : TauCeti.WassersteinSpace 2 W),
        (ρ₀ : ProbabilityMeasure W).toMeasure = jointOfCoupling (η.prod η) ∧
        (rhoBar : ProbabilityMeasure W).toMeasure = jointOfCoupling η.diagonalCoupling ∧
        IsMinOn (entropicEnergy c μ μ 1) Set.univ ρ₀ ∧
        IsMinOn (entropicEnergy c μ μ 1) Set.univ rhoBar ∧
        ρ₀ ≠ rhoBar ∧
        (∀ a b : ℝ, TauCeti.IsContinuityEquation
          (fun _ : ℝ ↦ (ρ₀ : ProbabilityMeasure W).toMeasure)
          (fun _ z ↦ -gradient pot z) a b) ∧
        TauCeti.IsCurveOfMaximalSlope 2 2
          (fun ρ ↦ (entropicEnergy c μ μ 1 ρ : EReal))
          (TauCeti.descendingSlope (fun ρ ↦ (entropicEnergy c μ μ 1 ρ : EReal)))
          (fun _ : ℝ ↦ ρ₀) (Set.Ici 0) ∧
        TauCeti.IsEVISolution 0
          (fun ρ ↦ (entropicEnergy c μ μ 1 ρ : EReal)) (fun _ : ℝ ↦ ρ₀) ∧
        ¬ (dist ρ₀ rhoBar ≤ Real.exp (-(1 + 1 * 1) * 1) * dist ρ₀ rhoBar) := by
  have h0val : (entropicEnergy sepQuadCost stdMu stdMu 1 statProdRho0 : EReal) =
      ((Real.log 2 : ℝ) : EReal) := by
    rw [entropicEnergy_sepQuadCost_eq, statProdRho0_fst, statProdRho0_snd, klDiv_self]; simp
  have h0ne_top : entropicEnergy sepQuadCost stdMu stdMu 1 statProdRho0 ≠ ⊤ :=
    EReal.coe_ennreal_eq_top_iff.not.mp (by rw [h0val]; exact EReal.coe_ne_top _)
  refine ⟨assumpAdmissible_sepQuadCost, assumpConvex_sepQuadCost, gradient_statPot,
    statProdRho0, statDiagRhoBar,
    by rw [statProdRho0, coe_wassersteinOfCoupling],
    by rw [statDiagRhoBar, coe_wassersteinOfCoupling],
    statProdRho0_isMinOn, statDiagRhoBar_isMinOn, statProdRho0_ne_statDiagRhoBar,
    ?_, ?_, ?_, ?_⟩
  · intro a b
    have hvel : (Function.uncurry fun (_ : ℝ) (z : W2) ↦ -gradient statPot z) =
        fun _ ↦ (0 : W2) := funext fun ⟨_, z⟩ ↦ by simp [gradient_statPot z]
    refine (TauCeti.isContinuityEquation_const
      (statProdRho0 : ProbabilityMeasure W2).toMeasure a b).congr
      (by change Measurable (Function.uncurry fun _ z ↦ -gradient statPot z)
          rw [hvel]; exact measurable_const)
      (ae_of_all _ fun _ _ ↦ ae_of_all _ fun z ↦ by
        change (0 : W2) = -gradient statPot z; rw [gradient_statPot z, neg_zero])
  · let φ : TauCeti.WassersteinSpace 2 W2 → EReal :=
      fun ρ ↦ (entropicEnergy sepQuadCost stdMu stdMu 1 ρ : EReal)
    have hmin : IsLocalMin φ statProdRho0 := Filter.Eventually.of_forall fun ρ ↦
      EReal.coe_ennreal_le_coe_ennreal_iff.2 (statProdRho0_isMinOn (mem_univ ρ))
    rw [TauCeti.isCurveOfMaximalSlope_iff]
    refine ⟨fun _ _ ↦ ⟨EReal.coe_ennreal_eq_top_iff.not.2 h0ne_top, EReal.coe_ennreal_ne_bot _⟩,
      fun s _ t _ _ ↦ ⟨TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral (m := 0)
        (by simp) fun _ _ _ _ ↦ by simp, ?_⟩⟩
    have hact : TauCeti.curveAction 2 (fun _ : ℝ ↦ statProdRho0) s t = 0 :=
      le_antisymm (((LipschitzWith.const' statProdRho0).curveAction_le (by norm_num) s t).trans_eq
        (by rw [ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul])) bot_le
    have hdis : TauCeti.dissipation 2 2 (TauCeti.descendingSlope φ) (fun _ : ℝ ↦ statProdRho0)
        s t = 0 := by rw [TauCeti.dissipation_def, hact, hmin.descendingSlope_eq_zero]; simp
    change φ statProdRho0 + (TauCeti.dissipation 2 2 (TauCeti.descendingSlope φ)
      (fun _ : ℝ ↦ statProdRho0) s t : EReal) ≤ φ statProdRho0
    rw [hdis, EReal.coe_ennreal_zero, add_zero]
  · refine ⟨continuousOn_const, fun _ ↦ EReal.coe_ennreal_eq_top_iff.not.2 h0ne_top,
      fun _ ↦ EReal.coe_ennreal_ne_bot _, fun {y} hy {t} _ ↦ ?_⟩
    rw [show (fun s : ℝ ↦ ((slope (fun _ : ℝ ↦ dist statProdRho0 y ^ 2 / 2) t s : ℝ) : EReal)) =
      fun _ ↦ 0 from funext fun _ ↦ by simp [slope],
      Filter.limsup_const, zero_mul, EReal.coe_zero, add_zero]
    have hy' : entropicEnergy sepQuadCost stdMu stdMu 1 y ≠ ⊤ := fun htop ↦ hy (by
      change (entropicEnergy sepQuadCost stdMu stdMu 1 y : EReal) = ⊤
      rw [htop, EReal.coe_ennreal_top])
    change (0 : EReal) ≤ (entropicEnergy sepQuadCost stdMu stdMu 1 y : EReal) -
      (entropicEnergy sepQuadCost stdMu stdMu 1 statProdRho0 : EReal)
    rw [← EReal.coe_ennreal_toReal hy', ← EReal.coe_ennreal_toReal h0ne_top, ← EReal.coe_sub,
      EReal.coe_nonneg]
    exact sub_nonneg.2 (ENNReal.toReal_mono hy' (statProdRho0_isMinOn (mem_univ y)))
  · have hpos : 0 < dist statProdRho0 statDiagRhoBar := dist_pos.mpr statProdRho0_ne_statDiagRhoBar
    have hexp : Real.exp (-(1 + 1 * 1) * 1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    intro hle; nlinarith

end Papers.arxiv_2504_16890

end
