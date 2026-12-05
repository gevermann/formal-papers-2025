module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.Feedback
public import Papers.arxiv_2506_21373.LowerBound
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Holonomic Measures, Torus Mollification, and Mather Variational Bounds

This module formalizes continuously differentiable functions and covector gradients on
`UnitAddTorus (Fin d)`, holonomic and Mather probability measures on phase space
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`, smooth convolution mollification of viscosity
subsolutions, and the lower and upper variational measure estimates for Mather's action
minimization problem, under standard Lean axioms:

- **`C¹` torus functions and covector gradients**: `IsC1Torus`, covector gradient `torusGrad` in
  `EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ`, integer-lattice shift invariance, continuity and uniform
  operator-norm bounds, agreement with Hadamard subdifferentials and superdifferentials, and the
  Fundamental Theorem of Calculus along admissible controlled processes `IsControlledProcess`.
- **Holonomic and Mather probability measures**: totalization-free `IsHolonomicMeasure`,
  equivalence with `L¹` integrability and vanishing expectation against all `C¹` torus gradients,
  `measureActionEReal`, and `IsMatherMeasure`.
- **Smoothing kernels and torus mollification**: `IsSmoothingKernel`, concrete bump-function
  existence `exists_isSmoothingKernel`, rescaled kernel `scaledKernel`, convolution regularization
  `mollifyTorus`, preservation of `C¹` smoothness and the torus Lipschitz constant, Rademacher
  weak-derivative integral formula for `torusGrad (mollifyTorus φ η δ)`, and the quantitative
  viscosity subsolution stability theorem `isSubsolution_mollifyTorus`.
- **Mather variational bounds and existence**: lower bound
  `neg_le_measureActionEReal_of_isHolonomicMeasure` for every holonomic probability measure in the
  presence of a continuous viscosity subsolution, Prokhorov occupation-measure upper construction
  `exists_isHolonomicMeasure_integral_le` from proximal aiming feedback trajectories of a Lipschitz
  viscosity supersolution, and Mather measure existence
  `exists_isMatherMeasure_of_isViscositySolution` for any continuous viscosity solution.

## Main declarations

- `Papers.arxiv_2506_21373.IsC1Torus`, `Papers.arxiv_2506_21373.torusGrad`,
  `Papers.arxiv_2506_21373.fderiv_comp_toUnitAddTorus_intShift`,
  `Papers.arxiv_2506_21373.IsC1Torus.sub_eq_intervalIntegral_torusGrad`
- `Papers.arxiv_2506_21373.IsHolonomicMeasure`,
  `Papers.arxiv_2506_21373.isHolonomicMeasure_iff_integrable`,
  `Papers.arxiv_2506_21373.isHolonomicMeasure_dirac_zero`,
  `Papers.arxiv_2506_21373.measureActionEReal`,
  `Papers.arxiv_2506_21373.IsMatherMeasure`
- `Papers.arxiv_2506_21373.IsSmoothingKernel`,
  `Papers.arxiv_2506_21373.exists_isSmoothingKernel`,
  `Papers.arxiv_2506_21373.scaledKernel`, `Papers.arxiv_2506_21373.mollifyTorus`,
  `Papers.arxiv_2506_21373.isC1Torus_mollifyTorus`,
  `Papers.arxiv_2506_21373.isTorusLipschitz_mollifyTorus`,
  `Papers.arxiv_2506_21373.torusGrad_mollifyTorus_apply`,
  `Papers.arxiv_2506_21373.isSubsolution_mollifyTorus`
- `Papers.arxiv_2506_21373.neg_le_measureActionEReal_of_isHolonomicMeasure`,
  `Papers.arxiv_2506_21373.exists_isHolonomicMeasure_integral_le`,
  `Papers.arxiv_2506_21373.exists_isMatherMeasure_of_isViscositySolution`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{mather:def:holonomic}`: `IsC1Torus`, `torusGrad`, `IsHolonomicMeasure`,
  `isHolonomicMeasure_iff_integrable`
- `\label{mather:def:mather}`: `measureActionEReal`, `IsMatherMeasure`,
  `isMatherMeasure_iff_forall_le`
- `\label{mather:lm:subsol}`: `IsSmoothingKernel`, `scaledKernel`, `mollifyTorus`,
  `isSubsolution_mollifyTorus`
- `\label{mather:th:mather}` (lower bound `\label{mather:ineq:int_L_lower}` and occupation-measure
  upper construction `\label{mather:ineq:L_upper}`):
  `neg_le_measureActionEReal_of_isHolonomicMeasure`, `exists_isHolonomicMeasure_integral_le`,
  `exists_isMatherMeasure_of_isViscositySolution`

## Formalization notes

- In `\label{mather:lm:subsol}` (`arXiv:2506.21373v2`, lines 485–509), the parenthetical definition
  of a smoothing kernel states that `\eta \in C^\infty(\mathbb{R}^d)` vanishes outside
  `\mathbb{B}_1` and satisfies `\int_{\mathbb{B}_1} \eta(v)\,dv = 1`, without stating `\eta \ge 0`,
  and writes `\varphi^{(\delta)}(x) = \int_{\mathbb{B}_1} \varphi(x - w)\eta_\delta(w)\,dw`. The
  proof at line 507 multiplies the almost-everywhere Hamilton–Jacobi inequality by `\eta_\delta(w)`
  and integrates over `\mathbb{B}_\delta`, which requires `\eta \ge 0`
  (`exists_signed_kernel_not_isSubsolution` exhibits a smooth compactly supported unit-integral
  signed kernel on `UnitAddTorus (Fin 1)` for which
  `(\varphi^{(\delta)}, \overline{H} + \omega_{C_3}(\delta))` fails to be a subsolution).
  Accordingly, `IsSmoothingKernel` includes `∀ v, 0 ≤ η v`, and `mollifyTorus` integrates over
  `EuclideanSpace ℝ (Fin d)` (which equals the integral over `closedBall 0 δ` for all `δ > 0` by
  `mollifyTorus_eq_setIntegral_closedBall_delta`, and over `closedBall 0 1` for `0 < δ ≤ 1` by
  `mollifyTorus_eq_setIntegral_closedBall_one`).
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### `C¹` torus functions, covector gradient, and holonomic and Mather measures -/

section HolonomicAndMather

variable {d : ℕ}

/-- Continuously differentiable function `φ ∈ C¹(𝕋^d)` on `UnitAddTorus (Fin d)`, defined via
`C¹` smoothness of its Euclidean covering lift `φ ∘ Dynamics.toUnitAddTorus`. -/
def IsC1Torus (φ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 (φ ∘ Dynamics.toUnitAddTorus)

lemma isC1Torus_def (φ : UnitAddTorus (Fin d) → ℝ) :
    IsC1Torus φ = ContDiff ℝ 1 (φ ∘ Dynamics.toUnitAddTorus) := rfl

@[simp, grind =]
lemma isC1Torus_iff {φ : UnitAddTorus (Fin d) → ℝ} :
    IsC1Torus φ ↔ ContDiff ℝ 1 (φ ∘ Dynamics.toUnitAddTorus) := Iff.rfl

/-- Every `IsC1Torus` function is continuous on `UnitAddTorus (Fin d)`. -/
theorem IsC1Torus.continuous {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) :
    Continuous φ :=
  Dynamics.isOpenQuotientMap_toUnitAddTorus.continuous_comp_iff.mp (ContDiff.continuous hφ)

/-- Every constant function on `UnitAddTorus (Fin d)` belongs to `IsC1Torus`. -/
theorem isC1Torus_const (c : ℝ) : IsC1Torus (fun _ : UnitAddTorus (Fin d) ↦ c) :=
  contDiff_const

/-- Covector gradient `∇φ(x) ∈ ℝ^{d,*}` of `φ : UnitAddTorus (Fin d) → ℝ`, defined as the
Fréchet derivative of `φ ∘ Dynamics.toUnitAddTorus` at `Dynamics.torusToFundamental x`. -/
noncomputable def torusGrad (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (Dynamics.torusToFundamental x)

lemma torusGrad_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusGrad φ x = fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (Dynamics.torusToFundamental x) := rfl

/-- Integer lattice periodicity of the Fréchet derivative of `φ ∘ Dynamics.toUnitAddTorus`. -/
theorem fderiv_comp_toUnitAddTorus_intShift (φ : UnitAddTorus (Fin d) → ℝ)
    (k : Fin d → ℤ) (x' : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (Dynamics.intShift k x') =
      fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) x' := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ Dynamics.toUnitAddTorus
  have hg_shift : (fun z ↦ g (z + Dynamics.intLatticeVec k)) = g := by
    funext z
    change φ (Dynamics.toUnitAddTorus (Dynamics.intShift k z)) = φ (Dynamics.toUnitAddTorus z)
    rw [Dynamics.toUnitAddTorus_intShift]
  by_cases hd : DifferentiableAt ℝ g (Dynamics.intShift k x')
  · have hcomp : HasFDerivAt (fun z ↦ g (z + Dynamics.intLatticeVec k))
        (fderiv ℝ g (Dynamics.intShift k x')) x' := by
      simpa [Dynamics.intShift_def, Function.comp_def] using
        hd.hasFDerivAt.comp x' ((hasFDerivAt_id x').add_const (Dynamics.intLatticeVec k))
    rw [hg_shift] at hcomp
    exact hcomp.fderiv.symm
  · have hnot : ¬ DifferentiableAt ℝ g x' := fun hx' ↦ hd <| by
      set y' := Dynamics.intShift k x'
      have heq : y' + Dynamics.intLatticeVec (-k) = x' := by
        simpa [y', Dynamics.intShift_def] using Dynamics.intShift_neg_cancel k x'
      have hx'_eq : DifferentiableAt ℝ g (y' + Dynamics.intLatticeVec (-k)) := heq.symm ▸ hx'
      have hcomp : HasFDerivAt (fun z ↦ g (z + Dynamics.intLatticeVec (-k)))
          (fderiv ℝ g (y' + Dynamics.intLatticeVec (-k))) y' := by
        simpa [Function.comp_def] using
          hx'_eq.hasFDerivAt.comp y' ((hasFDerivAt_id y').add_const (Dynamics.intLatticeVec (-k)))
      have hg_neg : (fun z ↦ g (z + Dynamics.intLatticeVec (-k))) = g := by
        funext z
        change φ (Dynamics.toUnitAddTorus (Dynamics.intShift (-k) z)) =
          φ (Dynamics.toUnitAddTorus z)
        rw [Dynamics.toUnitAddTorus_intShift]
      rw [hg_neg] at hcomp
      exact hcomp.differentiableAt
    change fderiv ℝ g (Dynamics.intShift k x') = fderiv ℝ g x'
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnot]

/-- At any projected point `Dynamics.toUnitAddTorus x'`, `torusGrad φ` coincides with the Fréchet
derivative of `φ ∘ Dynamics.toUnitAddTorus` at `x'`. -/
@[simp, grind =]
theorem torusGrad_toUnitAddTorus (φ : UnitAddTorus (Fin d) → ℝ)
    (x' : EuclideanSpace ℝ (Fin d)) :
    torusGrad φ (Dynamics.toUnitAddTorus x') =
      fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) x' := by
  have heq : Dynamics.toUnitAddTorus x' =
      Dynamics.toUnitAddTorus (Dynamics.torusToFundamental (Dynamics.toUnitAddTorus x')) := by
    rw [Dynamics.toUnitAddTorus_torusToFundamental]
  obtain ⟨k, hk⟩ := Dynamics.toUnitAddTorus_eq_iff.mp heq
  rw [torusGrad_def, hk, fderiv_comp_toUnitAddTorus_intShift]

/-- For `φ ∈ C¹(𝕋^d)`, `x ↦ torusGrad φ x` is continuous into
`EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ`. -/
theorem IsC1Torus.continuous_torusGrad {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) :
    Continuous (torusGrad φ) := by
  refine Dynamics.isOpenQuotientMap_toUnitAddTorus.continuous_comp_iff.mp ?_
  have hcomp : torusGrad φ ∘ Dynamics.toUnitAddTorus = fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) :=
    funext (torusGrad_toUnitAddTorus φ)
  rw [hcomp]
  exact hφ.continuous_fderiv one_ne_zero

/-- Joint continuity of `(x, v) ↦ torusGrad φ x v` on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)` for any `φ ∈ C¹(𝕋^d)`. -/
theorem IsC1Torus.continuous_torusGrad_apply {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) :
    Continuous (fun xv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      torusGrad φ xv.1 xv.2) :=
  (hφ.continuous_torusGrad.comp continuous_fst).clm_apply continuous_snd

/-- Uniform operator-norm bound on `torusGrad φ` over the compact torus `UnitAddTorus (Fin d)`. -/
theorem IsC1Torus.exists_norm_torusGrad_le {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : UnitAddTorus (Fin d), ‖torusGrad φ x‖ ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty (α := UnitAddTorus (Fin d))) hφ.continuous_torusGrad.norm.continuousOn
  exact ⟨‖torusGrad φ x₀‖, norm_nonneg _, fun x ↦ hx₀ (mem_univ x)⟩

private lemma torusGrad_mem_hadamardSubdiff_and_superdiff
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) (x : UnitAddTorus (Fin d)) :
    torusGrad φ x ∈ hadamardSubdiff φ x ∧ torusGrad φ x ∈ hadamardSuperdiff φ x := by
  set x₀ := Dynamics.torusToFundamental x
  have hx₀ : Dynamics.toUnitAddTorus x₀ = x := Dynamics.toUnitAddTorus_torusToFundamental x
  have hdiff : DifferentiableAt ℝ (φ ∘ Dynamics.toUnitAddTorus) x₀ :=
    hφ.differentiable one_ne_zero x₀
  have hsub := fderiv_mem_hadamardSubdiff_of_isLocalMin (φ := φ) hdiff
    (Eventually.of_forall fun _ ↦ by simp)
  have hsup := fderiv_mem_hadamardSuperdiff_of_isLocalMax (φ := φ) hdiff
    (Eventually.of_forall fun _ ↦ by simp)
  rw [← torusGrad_toUnitAddTorus, hx₀] at hsub hsup
  exact ⟨hsub, hsup⟩

/-- For `φ ∈ C¹(𝕋^d)`, `hadamardLowerDeriv φ x w` equals `(torusGrad φ x w : EReal)`. -/
theorem IsC1Torus.hadamardLowerDeriv_eq {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ)
    (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    hadamardLowerDeriv φ x w = (torusGrad φ x w : EReal) := by
  have _hne : ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w).NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨hsub, hsup⟩ := torusGrad_mem_hadamardSubdiff_and_superdiff hφ x
  have hle : hadamardLowerDeriv φ x w ≤ hadamardUpperDeriv φ x w := by
    rw [hadamardLowerDeriv_def, hadamardUpperDeriv_def]
    exact Filter.liminf_le_limsup
  exact le_antisymm (hle.trans (hsup w)) (hsub w)

/-- For `φ ∈ C¹(𝕋^d)`, `hadamardUpperDeriv φ x w` equals `(torusGrad φ x w : EReal)`. -/
theorem IsC1Torus.hadamardUpperDeriv_eq {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ)
    (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    hadamardUpperDeriv φ x w = (torusGrad φ x w : EReal) := by
  have _hne : ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w).NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨hsub, hsup⟩ := torusGrad_mem_hadamardSubdiff_and_superdiff hφ x
  have hle : hadamardLowerDeriv φ x w ≤ hadamardUpperDeriv φ x w := by
    rw [hadamardLowerDeriv_def, hadamardUpperDeriv_def]
    exact Filter.liminf_le_limsup
  exact le_antisymm (hsup w) ((hsub w).trans hle)

/-- For `φ ∈ C¹(𝕋^d)`, the Hadamard subdifferential at `x` is the singleton `{torusGrad φ x}`. -/
theorem IsC1Torus.hadamardSubdiff_eq_singleton {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ)
    (x : UnitAddTorus (Fin d)) :
    hadamardSubdiff φ x = {torusGrad φ x} := by
  ext p
  rw [mem_hadamardSubdiff_iff, Set.mem_singleton_iff]
  simp_rw [hφ.hadamardLowerDeriv_eq, EReal.coe_le_coe_iff]
  refine ⟨fun hp ↦ ContinuousLinearMap.ext fun w ↦ le_antisymm (hp w) ?_,
    fun hp w ↦ by rw [hp]⟩
  have hneg := hp (-w)
  rw [map_neg, map_neg, neg_le_neg_iff] at hneg
  exact hneg

/-- For `φ ∈ C¹(𝕋^d)`, the Hadamard superdifferential at `x` is the singleton
`{torusGrad φ x}`. -/
theorem IsC1Torus.hadamardSuperdiff_eq_singleton {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ)
    (x : UnitAddTorus (Fin d)) :
    hadamardSuperdiff φ x = {torusGrad φ x} := by
  ext p
  rw [mem_hadamardSuperdiff_iff, Set.mem_singleton_iff]
  simp_rw [hφ.hadamardUpperDeriv_eq, EReal.coe_le_coe_iff]
  refine ⟨fun hp ↦ ContinuousLinearMap.ext fun w ↦ le_antisymm ?_ (hp w),
    fun hp w ↦ by rw [hp]⟩
  have hneg := hp (-w)
  rw [map_neg, map_neg, neg_le_neg_iff] at hneg
  exact hneg

/-- Integrability of `t ↦ torusGrad φ (x t) (v t)` on `[0, r]` along any controlled process. -/
theorem IsC1Torus.integrableOn_torusGrad_of_isControlledProcess
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) {r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hproc : IsControlledProcess r x v) :
    IntegrableOn (fun t ↦ torusGrad φ (x t) (v t)) (Set.Icc 0 r) volume := by
  rw [isControlledProcess_iff] at hproc
  obtain ⟨M, _, hM⟩ := hφ.exists_norm_torusGrad_le
  have hx_meas : AEStronglyMeasurable x (volume.restrict (Set.Icc 0 r)) :=
    hproc.2.1.aestronglyMeasurable measurableSet_Icc
  have hmeas : AEStronglyMeasurable (fun t ↦ torusGrad φ (x t) (v t))
      (volume.restrict (Set.Icc 0 r)) :=
    hφ.continuous_torusGrad_apply.comp_aestronglyMeasurable (hx_meas.prodMk hproc.1.1)
  refine (hproc.1.norm.const_mul M).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  exact ((torusGrad φ (x t)).le_opNorm (v t)).trans
    (mul_le_mul_of_nonneg_right (hM (x t)) (norm_nonneg (v t)))

/-- Fundamental Theorem of Calculus on `UnitAddTorus (Fin d)` along any controlled process `(x, v)`
on `[0, r]` (`0 ≤ r`): `φ (x r) - φ (x 0) = ∫ t in 0..r, torusGrad φ (x t) (v t)`. -/
theorem IsC1Torus.sub_eq_intervalIntegral_torusGrad
    {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsC1Torus φ) {r : ℝ} (hr : 0 ≤ r)
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hproc : IsControlledProcess r x v) :
    φ (x r) - φ (x 0) = ∫ t in (0 : ℝ)..r, torusGrad φ (x t) (v t) := by
  rw [isControlledProcess_iff] at hproc
  set x₀' : EuclideanSpace ℝ (Fin d) := Dynamics.torusToFundamental (x 0)
  have hx₀' : Dynamics.toUnitAddTorus x₀' = x 0 := Dynamics.toUnitAddTorus_torusToFundamental (x 0)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x₀' + ∫ t in (0 : ℝ)..s, v t
  have hv_int : IntervalIntegrable v volume 0 r := by
    rw [intervalIntegrable_iff, uIoc_of_le hr]
    exact hproc.1.mono_set Ioc_subset_Icc_self
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 r :=
    ((LipschitzWith.const x₀').lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hv_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hγ_deriv : ∀ᵐ t, t ∈ uIoc 0 r → HasDerivAt γ (v t) t := by
    filter_upwards [hv_int.ae_hasDerivAt_integral] with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add x₀'
  have hγ_proj : ∀ s ∈ Set.Icc 0 r, Dynamics.toUnitAddTorus (γ s) = x s := fun s hs ↦ by
    dsimp only [γ]
    rw [toUnitAddTorus_add_eq_torusShift, hx₀', ← hproc.2.2 s hs]
  have hftc := (hγ_ac.integral_fderiv_apply_eq_sub hγ_deriv hφ).symm
  have hlhs : (φ ∘ Dynamics.toUnitAddTorus) (γ r) - (φ ∘ Dynamics.toUnitAddTorus) (γ 0) =
      φ (x r) - φ (x 0) := by
    simp only [Function.comp_apply, hγ_proj r ⟨hr, le_rfl⟩, hγ_proj 0 ⟨le_rfl, hr⟩]
  rw [← hlhs, hftc]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_le hr] at ht
  rw [← torusGrad_toUnitAddTorus, hγ_proj t ⟨ht.1.le, ht.2⟩]

/-- Holonomic probability measure on `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`:
for every `φ ∈ C¹(𝕋^d)`, the totalization-free `EReal` integral of `(x, v) ↦ ∇φ(x) v` vanishes. -/
def IsHolonomicMeasure
    (ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : UnitAddTorus (Fin d) → ℝ, IsC1Torus φ →
    erealIntegral (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
      (fun xv ↦ torusGrad φ xv.1 xv.2) = 0

lemma isHolonomicMeasure_def
    (ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsHolonomicMeasure ν =
      (∀ φ : UnitAddTorus (Fin d) → ℝ, IsC1Torus φ →
        erealIntegral (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
          (fun xv ↦ torusGrad φ xv.1 xv.2) = 0) := rfl

@[simp, grind =]
lemma isHolonomicMeasure_iff
    {ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsHolonomicMeasure ν ↔
      ∀ φ : UnitAddTorus (Fin d) → ℝ, IsC1Torus φ →
        erealIntegral (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
          (fun xv ↦ torusGrad φ xv.1 xv.2) = 0 := Iff.rfl

/-- Totalization-free characterization of `erealIntegral μ f = 0` for `μ`-a.e. strongly measurable
`f`: because `(x : EReal) - ⊤ = ⊥ ≠ 0`, `erealIntegral μ f = 0` holds if and only if `f` is
Bochner integrable and `∫ a, f a ∂μ = 0`. -/
theorem erealIntegral_eq_zero_iff_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    erealIntegral μ f = 0 ↔ Integrable f μ ∧ ∫ a, f a ∂μ = 0 := by
  constructor
  · intro h0
    have h0' := h0
    rw [erealIntegral_def] at h0'
    set P : ℝ≥0∞ := ∫⁻ a, ENNReal.ofReal (f a) ∂μ
    set N : ℝ≥0∞ := ∫⁻ a, ENNReal.ofReal (-f a) ∂μ
    have hN_ne_top : N ≠ ⊤ := by
      intro hN
      rw [hN, EReal.coe_ennreal_top, EReal.sub_top] at h0'
      exact EReal.bot_ne_zero h0'
    have hP_ne_top : P ≠ ⊤ := by
      intro hP
      have hN_ne : (N : EReal) ≠ ⊤ := EReal.coe_ennreal_eq_top_iff.not.mpr hN_ne_top
      rw [hP, EReal.coe_ennreal_top, EReal.top_sub hN_ne] at h0'
      exact EReal.top_ne_zero h0'
    have hint : Integrable f μ := by
      refine ⟨hf, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
      have hbound : ∀ a, ENNReal.ofReal ‖f a‖ ≤ ENNReal.ofReal (f a) + ENNReal.ofReal (-f a) :=
        fun a ↦ by
          rw [Real.norm_eq_abs]
          rcases le_total 0 (f a) with h | h
          · rw [abs_of_nonneg h]; exact le_self_add
          · rw [abs_of_nonpos h]; exact le_add_self
      have hm_pos : AEMeasurable (fun a ↦ ENNReal.ofReal (f a)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
      refine lt_of_le_of_lt (lintegral_mono hbound) ?_
      rw [lintegral_add_left' hm_pos]
      exact ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr hP_ne_top, lt_top_iff_ne_top.mpr hN_ne_top⟩
    exact ⟨hint, EReal.coe_eq_zero.mp ((erealIntegral_eq_integral hint).symm.trans h0)⟩
  · rintro ⟨hint, hint0⟩
    rw [erealIntegral_eq_integral hint, hint0, EReal.coe_zero]

/-- Characterization of `IsHolonomicMeasure` via Bochner integrability and vanishing integral:
`IsHolonomicMeasure ν` holds if and only if `(x, v) ↦ torusGrad φ x v` is `ν`-integrable with zero
integral for every `φ ∈ C¹(𝕋^d)`. -/
theorem isHolonomicMeasure_iff_integrable
    {ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsHolonomicMeasure ν ↔
      ∀ φ : UnitAddTorus (Fin d) → ℝ, IsC1Torus φ →
        Integrable
          (fun xv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ torusGrad φ xv.1 xv.2)
          (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ∧
          ∫ xv, torusGrad φ xv.1 xv.2
            ∂(ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [isHolonomicMeasure_iff]
  refine forall₂_congr fun φ hφ ↦ ?_
  exact erealIntegral_eq_zero_iff_integrable hφ.continuous_torusGrad_apply.aestronglyMeasurable

/-- Every Dirac probability measure concentrated at a zero-velocity point `(x₀, 0)` is
holonomic. -/
theorem isHolonomicMeasure_dirac_zero_vel (x₀ : UnitAddTorus (Fin d)) :
    IsHolonomicMeasure
      (Measure.dirac (x₀, (0 : EuclideanSpace ℝ (Fin d)))).toProbabilityMeasure := by
  rw [isHolonomicMeasure_iff_integrable]
  intro φ _
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [Measure.coe_toProbabilityMeasure, integral_dirac, map_zero]

/-- Non-vacuity witness: the Dirac probability measure at `(0, 0)` is holonomic. -/
theorem isHolonomicMeasure_dirac_zero :
    IsHolonomicMeasure
      (Measure.dirac ((0 : UnitAddTorus (Fin d)),
        (0 : EuclideanSpace ℝ (Fin d)))).toProbabilityMeasure :=
  isHolonomicMeasure_dirac_zero_vel 0

/-- Extended-real action functional `∫_{𝕋^d × ℝ^d} L(x, v) dν(x, v)` of a probability measure
`ν` on `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def measureActionEReal
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) : EReal :=
  erealIntegral (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) L

lemma measureActionEReal_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :
    measureActionEReal L ν =
      erealIntegral (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) L := rfl

/-- When `L` is `ν`-integrable, `measureActionEReal L ν` equals the coerced Bochner integral. -/
theorem measureActionEReal_eq_integral
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hL : Integrable L (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) :
    measureActionEReal L ν =
      ((∫ xv, L xv ∂(ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ) :
        EReal) :=
  erealIntegral_eq_integral hL

/-- For a continuous superlinear Lagrangian `L`, if `L` is not `ν`-integrable then
`measureActionEReal L ν = ⊤`. -/
theorem measureActionEReal_eq_top_of_not_integrable
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hnot : ¬ Integrable L (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) :
    measureActionEReal L ν = ⊤ := by
  obtain ⟨m, _, hm⟩ := hL_sup.exists_lower_bound hL_cont
  exact erealIntegral_eq_top_of_not_integrable hL_cont.aestronglyMeasurable
    ⟨m, fun z ↦ hm z.1 z.2⟩ hnot

/-- Mather measure for a Lagrangian `L` on `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`:
a holonomic probability measure attaining the infimum of `measureActionEReal L` over all holonomic
probability measures. -/
def IsMatherMeasure
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  IsHolonomicMeasure μ ∧
    measureActionEReal L μ =
      sInf {a : EReal | ∃ ν, IsHolonomicMeasure ν ∧ a = measureActionEReal L ν}

lemma isMatherMeasure_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsMatherMeasure L μ =
      (IsHolonomicMeasure μ ∧
        measureActionEReal L μ =
          sInf {a : EReal | ∃ ν, IsHolonomicMeasure ν ∧ a = measureActionEReal L ν}) := rfl

@[simp, grind =]
lemma isMatherMeasure_iff
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsMatherMeasure L μ ↔
      IsHolonomicMeasure μ ∧
        measureActionEReal L μ =
          sInf {a : EReal | ∃ ν, IsHolonomicMeasure ν ∧ a = measureActionEReal L ν} := Iff.rfl

/-- Minimality characterization of `IsMatherMeasure`. -/
theorem isMatherMeasure_iff_forall_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsMatherMeasure L μ ↔
      IsHolonomicMeasure μ ∧
        ∀ ν, IsHolonomicMeasure ν → measureActionEReal L μ ≤ measureActionEReal L ν := by
  rw [isMatherMeasure_iff]
  refine and_congr_right fun hμ ↦ ⟨fun heq ν hν ↦ ?_, fun hle ↦ ?_⟩
  · rw [heq]
    exact sInf_le ⟨ν, hν, rfl⟩
  · refine le_antisymm ?_ (sInf_le ⟨μ, hμ, rfl⟩)
    exact le_sInf fun _ ⟨ν, hν, h_eq⟩ ↦ h_eq ▸ hle ν hν

end HolonomicAndMather

/-! ### Smoothing kernels, torus convolution mollification, and subsolution stability -/

section Mollification

variable {d : ℕ}

/-- Smooth nonnegative unit-mass smoothing kernel `η ∈ C^∞(ℝ^d)` supported in the closed unit
Euclidean ball `closedBall 0 1`. -/
def IsSmoothingKernel (η : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → η v = 0) ∧
    (∀ v, 0 ≤ η v) ∧
    ∫ v, η v = 1

lemma isSmoothingKernel_def (η : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothingKernel η =
      (ContDiff ℝ (⊤ : ℕ∞) η ∧
        (∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → η v = 0) ∧
        (∀ v, 0 ≤ η v) ∧
        ∫ v, η v = 1) := rfl

@[simp, grind =]
lemma isSmoothingKernel_iff {η : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothingKernel η ↔
      ContDiff ℝ (⊤ : ℕ∞) η ∧
        (∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → η v = 0) ∧
        (∀ v, 0 ≤ η v) ∧
        ∫ v, η v = 1 := Iff.rfl

/-- Every `IsSmoothingKernel` has compact support inside `closedBall 0 1`. -/
theorem IsSmoothingKernel.hasCompactSupport {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSmoothingKernel η) : HasCompactSupport η := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun v hv ↦ ?_
  by_contra hnot
  exact hv (hη.2.1 v hnot)

/-- Every `IsSmoothingKernel` is integrable with respect to Lebesgue measure. -/
theorem IsSmoothingKernel.integrable {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSmoothingKernel η) : Integrable η volume :=
  hη.1.continuous.integrable_of_hasCompactSupport hη.hasCompactSupport

/-- For any `IsSmoothingKernel η`, the set integral over `closedBall 0 1` equals `1`. -/
theorem IsSmoothingKernel.setIntegral_closedBall_eq_one {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsSmoothingKernel η) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, η v = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ hη.2.1 v hv]
  exact hη.2.2.2

/-- Existence of a smooth nonnegative smoothing kernel on `EuclideanSpace ℝ (Fin d)` for every
dimension `d : ℕ`. -/
theorem exists_isSmoothingKernel : ∃ η : EuclideanSpace ℝ (Fin d) → ℝ, IsSmoothingKernel η := by
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by norm_num }
  refine ⟨ρ.normed volume, ρ.contDiff_normed, fun v hv ↦ ?_, ρ.nonneg_normed, ρ.integral_normed⟩
  refine Function.notMem_support.mp fun hsupp ↦ hv ?_
  have hball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    simpa [ρ] using ρ.support_normed_eq.subset hsupp
  exact ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hball)

/-- Rescaled smoothing kernel `η_δ(w) = δ^{-d} η(δ⁻¹ • w)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledKernel (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ⁻¹ ^ d * η (δ⁻¹ • w)

lemma scaledKernel_def (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    scaledKernel η δ w = δ⁻¹ ^ d * η (δ⁻¹ • w) := rfl

@[simp, grind =]
lemma scaledKernel_apply (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    scaledKernel η δ w = δ⁻¹ ^ d * η (δ⁻¹ • w) := rfl

/-- Nonnegativity of `scaledKernel η δ` for `IsSmoothingKernel η` and `0 < δ`. -/
theorem scaledKernel_nonneg {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledKernel η δ w :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) d) (hη.2.2.1 _)

/-- `scaledKernel η δ` vanishes outside `Metric.closedBall 0 δ` when `0 < δ`. -/
theorem scaledKernel_eq_zero_of_notMem_closedBall {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) :
    scaledKernel η δ w = 0 := by
  have hw' : δ⁻¹ • w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro hmem
    apply hw
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      inv_mul_le_iff₀ hδ, mul_one] at hmem
    simpa [mem_closedBall, dist_zero_right] using hmem
  rw [scaledKernel_apply, hη.2.1 _ hw', mul_zero]

/-- Smoothness `C^∞` of `scaledKernel η δ` for `IsSmoothingKernel η`. -/
theorem contDiff_scaledKernel {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsSmoothingKernel η)
    (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledKernel η δ) :=
  contDiff_const.mul (hη.1.comp (contDiff_id.const_smul δ⁻¹))

/-- Compact support of `scaledKernel η δ` inside `closedBall 0 δ` for `0 < δ`. -/
theorem hasCompactSupport_scaledKernel {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    HasCompactSupport (scaledKernel η δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun w hw ↦ ?_
  by_contra hnot
  exact hw (scaledKernel_eq_zero_of_notMem_closedBall hη hδ hnot)

/-- Integrability of `scaledKernel η δ` for `IsSmoothingKernel η` and `0 < δ`. -/
theorem integrable_scaledKernel {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    Integrable (scaledKernel η δ) volume :=
  (contDiff_scaledKernel hη δ).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_scaledKernel hη hδ)

/-- Normalization `∫ w, scaledKernel η δ w = 1` for `IsSmoothingKernel η` and `0 < δ`. -/
theorem integral_scaledKernel {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    ∫ w, scaledKernel η δ w = 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Fintype.card_fin]
  simp only [scaledKernel_apply, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume η hδ.le, hfin, smul_eq_mul, hη.2.2.2,
    mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero d hδ.ne')]

/-- Regularized torus function `φ^{(δ)}(x) = ∫_{ℝ^d} φ(x - w) η_δ(w) dw` on
`UnitAddTorus (Fin d)`. -/
noncomputable def mollifyTorus (φ : UnitAddTorus (Fin d) → ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d), φ (torusShift x (-w)) * scaledKernel η δ w

lemma mollifyTorus_def (φ : UnitAddTorus (Fin d) → ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    mollifyTorus φ η δ =
      fun x ↦ ∫ w : EuclideanSpace ℝ (Fin d), φ (torusShift x (-w)) * scaledKernel η δ w := rfl

@[simp, grind =]
lemma mollifyTorus_apply (φ : UnitAddTorus (Fin d) → ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (x : UnitAddTorus (Fin d)) :
    mollifyTorus φ η δ x =
      ∫ w : EuclideanSpace ℝ (Fin d), φ (torusShift x (-w)) * scaledKernel η δ w := rfl

/-- For `0 < δ`, `mollifyTorus φ η δ x` coincides with the integral over `closedBall 0 δ`. -/
theorem mollifyTorus_eq_setIntegral_closedBall_delta
    (φ : UnitAddTorus (Fin d) → ℝ) {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) (x : UnitAddTorus (Fin d)) :
    mollifyTorus φ η δ x =
      ∫ w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
        φ (torusShift x (-w)) * scaledKernel η δ w := by
  rw [mollifyTorus_apply]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    rw [scaledKernel_eq_zero_of_notMem_closedBall hη hδ hw, mul_zero]).symm

/-- For `0 < δ ≤ 1`, `mollifyTorus φ η δ x` coincides with the integral over `closedBall 0 1`. -/
theorem mollifyTorus_eq_setIntegral_closedBall_one
    (φ : UnitAddTorus (Fin d) → ℝ) {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : UnitAddTorus (Fin d)) :
    mollifyTorus φ η δ x =
      ∫ w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        φ (torusShift x (-w)) * scaledKernel η δ w := by
  rw [mollifyTorus_apply]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    have hwδ : w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ := fun h ↦
      hw (closedBall_subset_closedBall hδ1 h)
    rw [scaledKernel_eq_zero_of_notMem_closedBall hη hδ hwδ, mul_zero]).symm

private lemma mollifyTorus_comp_toUnitAddTorus_eq_convolution
    (φ : UnitAddTorus (Fin d) → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    mollifyTorus φ η δ ∘ Dynamics.toUnitAddTorus =
      scaledKernel η δ ⋆[lsmul ℝ ℝ, volume] (φ ∘ Dynamics.toUnitAddTorus) := by
  funext x'
  simp only [Function.comp_apply, mollifyTorus_apply, convolution_def, lsmul_apply, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [← toUnitAddTorus_add_eq_torusShift, ← sub_eq_add_neg, mul_comm]

/-- For any continuous `φ` on `UnitAddTorus (Fin d)` and `0 < δ`, the covering lift of
`mollifyTorus φ η δ` is `C^∞` smooth on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_mollifyTorus_comp_toUnitAddTorus
    {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hφ : Continuous φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyTorus φ η δ ∘ Dynamics.toUnitAddTorus) := by
  rw [mollifyTorus_comp_toUnitAddTorus_eq_convolution]
  exact (hasCompactSupport_scaledKernel hη hδ).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_scaledKernel hη δ) (hφ.comp Dynamics.continuous_toUnitAddTorus).locallyIntegrable

/-- Mollifying any `K`-Lipschitz torus function with `IsSmoothingKernel η` (`0 < δ`) produces a
`C¹` torus function. -/
theorem isC1Torus_mollifyTorus
    {K δ : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    IsC1Torus (mollifyTorus φ η δ) :=
  (contDiff_mollifyTorus_comp_toUnitAddTorus hφ.continuous hη hδ).of_le (by simp)

private lemma integrable_torusShift_mul_scaledKernel
    {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    (hφ : Continuous φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ) (x : UnitAddTorus (Fin d)) :
    Integrable (fun w ↦ φ (torusShift x (-w)) * scaledKernel η δ w) volume := by
  have hshift_cont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ φ (torusShift x (-w))) := by
    simp_rw [torusShift_def]
    exact hφ.comp (continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp continuous_neg))
  refine ((integrable_scaledKernel hη hδ).const_mul (supNorm φ)).mono'
    (hshift_cont.aestronglyMeasurable.mul (integrable_scaledKernel hη hδ).1)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledKernel_nonneg hη hδ w)]
  exact mul_le_mul_of_nonneg_right
    (abs_le_supNorm_of_continuous hφ (torusShift x (-w))) (scaledKernel_nonneg hη hδ w)

/-- Convolution mollification preserves the `torusDist` Lipschitz constant `K`. -/
theorem isTorusLipschitz_mollifyTorus
    {K δ : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    IsTorusLipschitz K (mollifyTorus φ η δ) := by
  rw [isTorusLipschitz_iff]
  refine ⟨hφ.1, fun x y ↦ ?_⟩
  have hx_int := integrable_torusShift_mul_scaledKernel hφ.continuous hη hδ x
  have hy_int := integrable_torusShift_mul_scaledKernel hφ.continuous hη hδ y
  rw [mollifyTorus_apply, mollifyTorus_apply, ← integral_sub hx_int hy_int]
  calc
    |∫ w, φ (torusShift x (-w)) * scaledKernel η δ w -
        φ (torusShift y (-w)) * scaledKernel η δ w|
      ≤ ∫ w, |φ (torusShift x (-w)) * scaledKernel η δ w -
          φ (torusShift y (-w)) * scaledKernel η δ w| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun w ↦ φ (torusShift x (-w)) * scaledKernel η δ w -
              φ (torusShift y (-w)) * scaledKernel η δ w)
    _ ≤ ∫ w, (K * torusDist x y) * scaledKernel η δ w := by
        refine integral_mono (hx_int.sub hy_int).norm
          ((integrable_scaledKernel hη hδ).const_mul (K * torusDist x y)) fun w ↦ ?_
        dsimp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (scaledKernel_nonneg hη hδ w)]
        have hlip := hφ.2 (torusShift x (-w)) (torusShift y (-w))
        rw [torusDist_torusShift_right] at hlip
        exact mul_le_mul_of_nonneg_right hlip (scaledKernel_nonneg hη hδ w)
    _ = K * torusDist x y := by
        rw [integral_const_mul, integral_scaledKernel hη hδ, mul_one]

/-- Uniform operator-norm bound `‖torusGrad (mollifyTorus φ η δ) x‖ ≤ K` for `K`-Lipschitz `φ`. -/
theorem norm_torusGrad_mollifyTorus_le
    {K δ : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ)
    (x : UnitAddTorus (Fin d)) :
    ‖torusGrad (mollifyTorus φ η δ) x‖ ≤ K := by
  have hc1 := isC1Torus_mollifyTorus hφ hη hδ
  have hmem : torusGrad (mollifyTorus φ η δ) x ∈ hadamardSubdiff (mollifyTorus φ η δ) x := by
    rw [hc1.hadamardSubdiff_eq_singleton]; exact Set.mem_singleton _
  exact norm_le_of_mem_hadamardSubdiff (isTorusLipschitz_mollifyTorus hφ hη hδ) hmem

private lemma lipschitzWith_comp_toUnitAddTorus
    {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsTorusLipschitz K φ) :
    LipschitzWith (Real.toNNReal K) (φ ∘ Dynamics.toUnitAddTorus) := by
  obtain ⟨hK, _⟩ := isTorusLipschitz_iff.mp hφ
  have hlift := (isTorusLipschitz_iff_lift hK).mp hφ
  refine LipschitzWith.of_dist_le_mul fun x' y' ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal K hK]
  exact hlift x' y'

private lemma ae_differentiableAt_sub_comp_toUnitAddTorus
    {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} (hφ : IsTorusLipschitz K φ)
    (x' : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ w : EuclideanSpace ℝ (Fin d) ∂volume,
      DifferentiableAt ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) :=
  (Measure.measurePreserving_sub_left volume x').quasiMeasurePreserving.ae
    (lipschitzWith_comp_toUnitAddTorus hφ).ae_differentiableAt

private lemma integrable_fderiv_mul_scaledKernel
    {K δ : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ)
    (x' v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun w ↦ fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) v₀ * scaledKernel η δ w)
      volume := by
  obtain ⟨hK, _⟩ := isTorusLipschitz_iff.mp hφ
  have hψ_lip := lipschitzWith_comp_toUnitAddTorus hφ
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x'
  have hline_meas :
      AEStronglyMeasurable (fun w ↦ lineDeriv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) v₀)
        volume :=
    (measurable_lineDeriv hψ_lip.continuous).aestronglyMeasurable.comp_measurePreserving hmp
  have hline_int :
      Integrable
        (fun w ↦ lineDeriv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) v₀ * scaledKernel η δ w)
        volume := by
    refine ((integrable_scaledKernel hη hδ).const_mul (K * ‖v₀‖)).mono'
      (hline_meas.mul (integrable_scaledKernel hη hδ).1) (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledKernel_nonneg hη hδ w)]
    have hbound : |lineDeriv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) v₀| ≤ K * ‖v₀‖ := by
      have h1 := norm_lineDeriv_le_of_lipschitz ℝ hψ_lip (x₀ := x' - w) (v := v₀)
      rwa [Real.norm_eq_abs, Real.coe_toNNReal K hK] at h1
    exact mul_le_mul_of_nonneg_right hbound (scaledKernel_nonneg hη hδ w)
  refine hline_int.congr ?_
  filter_upwards [ae_differentiableAt_sub_comp_toUnitAddTorus hφ x'] with w hw
  rw [hw.lineDeriv_eq_fderiv]

/-- Rademacher integral representation of the covector gradient of `mollifyTorus φ η δ` for any
`K`-Lipschitz torus function `φ`. -/
theorem torusGrad_mollifyTorus_apply
    {K δ : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) (hη : IsSmoothingKernel η) (hδ : 0 < δ)
    (x' v₀ : EuclideanSpace ℝ (Fin d)) :
    torusGrad (mollifyTorus φ η δ) (Dynamics.toUnitAddTorus x') v₀ =
      ∫ w, fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) v₀ * scaledKernel η δ w := by
  have hψ_lip := lipschitzWith_comp_toUnitAddTorus hφ
  have hweak : TauCeti.HasWeakLineDerivOn volume ⊤ (φ ∘ Dynamics.toUnitAddTorus)
      (fun y ↦ lineDeriv ℝ (φ ∘ Dynamics.toUnitAddTorus) y v₀) v₀ :=
    hψ_lip.locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn
      ((hψ_lip.ae_lineDifferentiableAt v₀).mono fun z hz _ ↦ hz.hasLineDerivAt)
  have hl := hweak.lineDeriv_convolution_right hψ_lip.continuous.locallyIntegrable
    (scaledKernel η δ) (contDiff_scaledKernel hη δ) (hasCompactSupport_scaledKernel hη hδ)
    x' (by simp)
  rw [convolution_flip, convolution_flip,
    ← mollifyTorus_comp_toUnitAddTorus_eq_convolution φ η δ] at hl
  have hsmooth := contDiff_mollifyTorus_comp_toUnitAddTorus hφ.continuous hη hδ
  rw [torusGrad_toUnitAddTorus, ← (hsmooth.differentiable (by simp) x').lineDeriv_eq_fderiv, hl,
    convolution_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_differentiableAt_sub_comp_toUnitAddTorus hφ x'] with w hw
  dsimp only [lsmul_apply, smul_eq_mul]
  rw [hw.lineDeriv_eq_fderiv, mul_comm]

/-- Quantitative subsolution stability under torus mollification: if `(φ, H_bar)` is a
`K`-Lipschitz viscosity subsolution and `η` is a smoothing kernel (`0 < δ`), then
`(mollifyTorus φ η δ, H_bar + lagrangianModulus L (feedbackBound L K) δ)` is a viscosity
subsolution. -/
theorem isSubsolution_mollifyTorus
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {H_bar K δ : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsub : IsSubsolution L φ H_bar) (hφ_lip : IsTorusLipschitz K φ)
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) :
    IsSubsolution L (mollifyTorus φ η δ)
      (H_bar + lagrangianModulus L (feedbackBound L K) δ) := by
  have hc1 := isC1Torus_mollifyTorus hφ_lip hη hδ
  rw [isSubsolution_iff]
  refine ⟨hc1.continuous.upperSemicontinuous, fun x p hp ↦ ?_⟩
  have hp_eq : p = torusGrad (mollifyTorus φ η δ) x := by
    rwa [hc1.hadamardSuperdiff_eq_singleton, Set.mem_singleton_iff] at hp
  have hp_norm : ‖p‖ ≤ K :=
    hp_eq ▸ norm_torusGrad_mollifyTorus_le hφ_lip hη hδ x
  set C₃ := feedbackBound L K
  obtain ⟨v₀, hv₀_norm, hv₀_H, -⟩ :=
    exists_legendreMaximizer_le_feedbackBound hL_cont hL_sup x hp_norm
  rw [← hv₀_H, neg_apply]
  suffices hge : -(H_bar + lagrangianModulus L C₃ δ) ≤ p v₀ + L (x, v₀) by linarith
  set x' := Dynamics.torusToFundamental x
  have hx' : Dynamics.toUnitAddTorus x' = x := Dynamics.toUnitAddTorus_torusToFundamental x
  have hpv₀ : p v₀ =
      ∫ w, fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) v₀ * scaledKernel η δ w := by
    rw [hp_eq, ← hx', torusGrad_mollifyTorus_apply hφ_lip hη hδ x' v₀]
  have hL_eq : L (x, v₀) = ∫ w, L (x, v₀) * scaledKernel η δ w := by
    rw [integral_const_mul, integral_scaledKernel hη hδ, mul_one]
  have hlhs_eq :
      -(H_bar + lagrangianModulus L C₃ δ) =
        ∫ w, -(H_bar + lagrangianModulus L C₃ δ) * scaledKernel η δ w := by
    rw [integral_const_mul, integral_scaledKernel hη hδ, mul_one]
  have hfd_int := integrable_fderiv_mul_scaledKernel hφ_lip hη hδ x' v₀
  have hL_int := (integrable_scaledKernel hη hδ).const_mul (L (x, v₀))
  have hlhs_int := (integrable_scaledKernel hη hδ).const_mul (-(H_bar + lagrangianModulus L C₃ δ))
  rw [hpv₀, hL_eq, ← integral_add hfd_int hL_int, hlhs_eq]
  refine integral_mono_ae hlhs_int (hfd_int.add hL_int) ?_
  filter_upwards [ae_differentiableAt_sub_comp_toUnitAddTorus hφ_lip x'] with w hw_diff
  rw [← add_mul]
  by_cases hw_ball : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
  · have hmax_self : IsLocalMax
        (fun z ↦ φ (Dynamics.toUnitAddTorus z) - (φ ∘ Dynamics.toUnitAddTorus) z) (x' - w) :=
      Eventually.of_forall fun _ ↦ by simp
    have hq_mem : fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w) ∈
        hadamardSuperdiff φ (Dynamics.toUnitAddTorus (x' - w)) :=
      fderiv_mem_hadamardSuperdiff_of_isLocalMax hw_diff hmax_self
    have hHJ := (le_legendreHamiltonian hL_cont hL_sup (Dynamics.toUnitAddTorus (x' - w))
      (-fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (x' - w)) v₀).trans
      ((isSubsolution_iff.mp hsub).2 _ _ hq_mem)
    rw [neg_apply] at hHJ
    have hshift : Dynamics.toUnitAddTorus (x' - w) = torusShift x (-w) := by
      rw [sub_eq_add_neg, toUnitAddTorus_add_eq_torusShift, hx']
    have hdist : torusDist x (Dynamics.toUnitAddTorus (x' - w)) ≤ δ := by
      rw [hshift]
      refine (torusDist_torusShift_le x (-w)).trans ?_
      rw [norm_neg]
      simpa only [mem_closedBall, dist_zero_right] using hw_ball
    have hmod := (abs_le.mp (abs_sub_le_lagrangianModulus hL_cont hdist hv₀_norm)).1
    exact mul_le_mul_of_nonneg_right (by linarith) (scaledKernel_nonneg hη hδ w)
  · rw [scaledKernel_eq_zero_of_notMem_closedBall hη hδ hw_ball, mul_zero, mul_zero]

private lemma isSmoothingKernel_shifted_bump
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) (hrOut : ρ.rOut = 1 / 4)
    {c : EuclideanSpace ℝ (Fin 1)} (hc : ‖c‖ ≤ 1 / 2) :
    IsSmoothingKernel (fun v ↦ ρ.normed volume (v - c)) ∧
      ∀ w, scaledKernel (fun v ↦ ρ.normed volume (v - c)) (1 / 2) w ≠ 0 →
        |w 0 - (1 / 2) * c 0| < 1 / 8 := by
  refine ⟨⟨ρ.contDiff_normed.comp (contDiff_id.sub contDiff_const), fun v hv ↦ ?_,
    fun v ↦ ρ.nonneg_normed (v - c), ?_⟩, fun w hw ↦ ?_⟩
  · refine Function.notMem_support.mp fun hsupp ↦ ?_
    have hball : v - c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4) := by
      simpa [hrOut] using ρ.support_normed_eq.subset hsupp
    rw [mem_ball, dist_zero_right] at hball
    have hv_gt : 1 < ‖v‖ := by simpa [mem_closedBall, dist_zero_right] using hv
    linarith [norm_sub_norm_le v c]
  · rw [integral_sub_right_eq_self _ c]
    exact ρ.integral_normed
  · have hsupp : (1 / 2 : ℝ)⁻¹ • w - c ∈ Function.support (ρ.normed volume) := by
      intro hz
      apply hw
      rw [scaledKernel_apply, hz, mul_zero]
    have hball : (1 / 2 : ℝ)⁻¹ • w - c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4) := by
      simpa [hrOut] using ρ.support_normed_eq.subset hsupp
    rw [mem_ball, dist_zero_right] at hball
    have hnorm_eq : ‖(1 / 2 : ℝ)⁻¹ • w - c‖ = |((1 / 2 : ℝ)⁻¹ • w - c) 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _)]
    have hc0 : |((1 / 2 : ℝ)⁻¹ • w - c) 0| < 1 / 4 := hnorm_eq ▸ hball
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc0
    norm_num at hc0
    rw [abs_lt] at hc0 ⊢
    exact ⟨by linarith [hc0.1], by linarith [hc0.2]⟩

/-- Counterexample showing that nonnegativity `∀ v, 0 ≤ η v` in `IsSmoothingKernel` is essential
for `isSubsolution_mollifyTorus`: on `UnitAddTorus (Fin 1)` with quadratic Lagrangian
`L(x, v) = (1 / 2) ‖v‖²`, `1`-Lipschitz viscosity subsolution `φ(x) = torusDist x 0` at level
`H_bar = 1 / 2`, and `δ = 1 / 2 ∈ (0, 1]`, there exists a `C^∞` signed kernel `η` supported in
`closedBall 0 1` with `∫ η = 1` for which `(mollifyTorus φ η δ, H_bar + ω_{C₃}(δ))` fails to be a
viscosity subsolution. -/
theorem exists_signed_kernel_not_isSubsolution :
    ∃ (L : UnitAddTorus (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (φ : UnitAddTorus (Fin 1) → ℝ)
      (η : EuclideanSpace ℝ (Fin 1) → ℝ)
      (H_bar K δ : ℝ),
      Continuous L ∧ IsSuperlinearLagrangian L ∧
      IsSubsolution L φ H_bar ∧ IsTorusLipschitz K φ ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → η v = 0) ∧
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, η v) = 1 ∧
      (∫ v, η v) = 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      ¬ IsSubsolution L (mollifyTorus φ η δ)
          (H_bar + lagrangianModulus L (feedbackBound L K) δ) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  let L : UnitAddTorus (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun xv ↦ (1 / 2 : ℝ) * ‖xv.2‖ ^ 2
  let φ : UnitAddTorus (Fin 1) → ℝ := fun x ↦ torusDist x 0
  have hL_cont : Continuous L := by fun_prop
  have hL_sup : IsSuperlinearLagrangian L := by
    rw [isSuperlinearLagrangian_iff]; intro M
    refine ⟨max (2 * M) 1, by positivity, fun _ v hv ↦ ?_⟩
    dsimp only [L]; nlinarith [norm_nonneg v, (le_max_left (2 * M) 1).trans hv]
  have hφ_lip : IsTorusLipschitz 1 φ := by
    rw [isTorusLipschitz_iff]; refine ⟨zero_le_one, fun x y ↦ ?_⟩
    rw [one_mul, abs_sub_le_iff]
    exact ⟨by linarith [torusDist_triangle x y 0],
      by linarith [torusDist_triangle y x 0, torusDist_comm x y]⟩
  have hsub : IsSubsolution L φ (1 / 2) := by
    rw [isSubsolution_iff]
    refine ⟨hφ_lip.continuous.upperSemicontinuous, fun x p hp ↦ ?_⟩
    have hp1 : ‖p‖ ≤ 1 := norm_le_of_mem_hadamardSuperdiff hφ_lip hp
    rw [legendreHamiltonian_apply]
    refine csSup_le ⟨(-p) 0 - L (x, 0), 0, rfl⟩ ?_
    rintro _ ⟨v, rfl⟩
    have hpv : (-p) v ≤ ‖v‖ := by
      have h1 : |(-p) v| ≤ ‖-p‖ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using (-p).le_opNorm v
      rw [norm_neg] at h1
      exact (le_abs_self _).trans (h1.trans (by nlinarith [norm_nonneg v]))
    dsimp only [L]; nlinarith [sq_nonneg (‖v‖ - 1)]
  have hω_zero : ∀ A δ : ℝ, lagrangianModulus L A δ = 0 := fun A δ ↦ by
    refine le_antisymm ?_ (lagrangianModulus_nonneg L A δ)
    rw [lagrangianModulus_def]
    refine Real.sSup_nonpos ?_
    rintro _ ⟨x, y, v, -, -, rfl⟩; simp [L]
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by positivity, rIn_lt_rOut := by norm_num }
  let c₁ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  let c₂ : EuclideanSpace ℝ (Fin 1) := (-1 / 2 : ℝ) • e₀
  have hc₁ : ‖c₁‖ ≤ 1 / 2 := by rw [norm_smul, he₀_norm]; norm_num
  have hc₂ : ‖c₂‖ ≤ 1 / 2 := by rw [norm_smul, he₀_norm]; norm_num
  have hc₁_zero : c₁ 0 = 1 / 2 := by simp [c₁, he₀_zero]
  have hc₂_zero : c₂ 0 = -1 / 2 := by simp [c₂, he₀_zero]
  let η₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ρ.normed volume (v - c₁)
  let η₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ρ.normed volume (v - c₂)
  obtain ⟨hη₁, hsupp₁⟩ := isSmoothingKernel_shifted_bump ρ rfl hc₁
  obtain ⟨hη₂, hsupp₂⟩ := isSmoothingKernel_shifted_bump ρ rfl hc₂
  let η : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ 2 * η₁ v - η₂ v
  have hη_supp : ∀ v, v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → η v = 0 :=
    fun v hv ↦ by
      have hv₁ : η₁ v = 0 := hη₁.2.1 v hv
      have hv₂ : η₂ v = 0 := hη₂.2.1 v hv
      dsimp only [η]
      rw [hv₁, hv₂, mul_zero, sub_self]
  have hη_int : ∫ v, η v = 1 := by
    dsimp only [η]
    rw [integral_sub (hη₁.integrable.const_mul 2) hη₂.integrable, integral_const_mul,
      hη₁.2.2.2, hη₂.2.2.2]; ring
  set δ : ℝ := 1 / 2
  have hδ : 0 < δ := by positivity
  refine ⟨L, φ, η, 1 / 2, 1, δ, hL_cont, hL_sup, hsub, hφ_lip,
    (contDiff_const.mul hη₁.1).sub hη₂.1, hη_supp,
    by rw [setIntegral_eq_integral_of_forall_compl_eq_zero hη_supp, hη_int],
    hη_int, hδ, by norm_num [δ], ?_⟩
  intro hsub_mol
  rw [hω_zero, add_zero] at hsub_mol
  have hmol_eq : mollifyTorus φ η δ =
      fun x ↦ 2 * mollifyTorus φ η₁ δ x - mollifyTorus φ η₂ δ x := by
    funext x
    have hi₁ := integrable_torusShift_mul_scaledKernel hφ_lip.continuous hη₁ hδ x
    have hi₂ := integrable_torusShift_mul_scaledKernel hφ_lip.continuous hη₂ hδ x
    have hcongr : (fun w ↦ φ (torusShift x (-w)) * scaledKernel η δ w) =
        fun w ↦ 2 * (φ (torusShift x (-w)) * scaledKernel η₁ δ w) -
          φ (torusShift x (-w)) * scaledKernel η₂ δ w := by
      funext w; dsimp only [scaledKernel, η]; ring
    rw [mollifyTorus_apply, hcongr, integral_sub (hi₁.const_mul 2) hi₂, integral_const_mul,
      ← mollifyTorus_apply, ← mollifyTorus_apply]
  have hφ_lift_abs : ∀ z : EuclideanSpace ℝ (Fin 1), |z 0| ≤ 1 / 2 →
      (φ ∘ Dynamics.toUnitAddTorus) z = |z 0| := fun z hz ↦ by
    dsimp only [Function.comp_apply, φ]
    rw [torusDist_eq_sqrt_sum_dist_sq, Fin.sum_univ_one, Pi.zero_apply]
    have hdist : dist (Dynamics.toUnitAddTorus z 0) (0 : UnitAddCircle) = |z 0| := by
      rw [Dynamics.toUnitAddTorus_apply, dist_zero_right]
      exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hz)
    rw [hdist, Real.sqrt_sq (abs_nonneg _)]
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfderiv_neg : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 ∈ Set.Ioo (-1 / 2) 0 →
      fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) z e₀ = -1 := fun z hz ↦ by
    have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Ioo (-1 / 2) 0} :=
      isOpen_Ioo.preimage proj₀.continuous
    have hev : (φ ∘ Dynamics.toUnitAddTorus) =ᶠ[𝓝 z] ⇑(-proj₀) := by
      filter_upwards [hopen.mem_nhds hz] with u hu
      have habs : |u 0| ≤ 1 / 2 := by rw [abs_of_neg hu.2]; linarith [hu.1]
      rw [hφ_lift_abs u habs, abs_of_neg hu.2]; rfl
    rw [((-proj₀).hasFDerivAt.congr_of_eventuallyEq hev).fderiv, neg_apply]
    simp [proj₀, he₀_zero]
  have hfderiv_pos : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 ∈ Set.Ioo 0 (1 / 2) →
      fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) z e₀ = 1 := fun z hz ↦ by
    have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Ioo 0 (1 / 2)} :=
      isOpen_Ioo.preimage proj₀.continuous
    have hev : (φ ∘ Dynamics.toUnitAddTorus) =ᶠ[𝓝 z] ⇑proj₀ := by
      filter_upwards [hopen.mem_nhds hz] with u hu
      have habs : |u 0| ≤ 1 / 2 := by rw [abs_of_pos hu.1]; linarith [hu.2]
      rw [hφ_lift_abs u habs, abs_of_pos hu.1]; rfl
    rw [(proj₀.hasFDerivAt.congr_of_eventuallyEq hev).fderiv]
    simp [proj₀, he₀_zero]
  have hg₁ : torusGrad (mollifyTorus φ η₁ δ) (Dynamics.toUnitAddTorus 0) e₀ = -1 := by
    rw [torusGrad_mollifyTorus_apply hφ_lip hη₁ hδ 0 e₀]
    have hcongr : (fun w ↦ fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (0 - w) e₀ *
        scaledKernel η₁ δ w) = fun w ↦ (-1) * scaledKernel η₁ δ w := by
      funext w
      by_cases hw0 : scaledKernel η₁ δ w = 0
      · rw [hw0, mul_zero, mul_zero]
      · have hw_int := abs_lt.mp (hsupp₁ w hw0)
        rw [hc₁_zero] at hw_int
        have hmem : (0 - w) 0 ∈ Set.Ioo (-1 / 2) 0 := by
          simp only [zero_sub, PiLp.neg_apply, Set.mem_Ioo]
          exact ⟨by linarith [hw_int.2], by linarith [hw_int.1]⟩
        rw [hfderiv_neg (0 - w) hmem]
    rw [hcongr, integral_const_mul, integral_scaledKernel hη₁ hδ, mul_one]
  have hg₂ : torusGrad (mollifyTorus φ η₂ δ) (Dynamics.toUnitAddTorus 0) e₀ = 1 := by
    rw [torusGrad_mollifyTorus_apply hφ_lip hη₂ hδ 0 e₀]
    have hcongr : (fun w ↦ fderiv ℝ (φ ∘ Dynamics.toUnitAddTorus) (0 - w) e₀ *
        scaledKernel η₂ δ w) = fun w ↦ 1 * scaledKernel η₂ δ w := by
      funext w
      by_cases hw0 : scaledKernel η₂ δ w = 0
      · rw [hw0, mul_zero, mul_zero]
      · have hw_int := abs_lt.mp (hsupp₂ w hw0)
        rw [hc₂_zero] at hw_int
        have hmem : (0 - w) 0 ∈ Set.Ioo 0 (1 / 2) := by
          simp only [zero_sub, PiLp.neg_apply, Set.mem_Ioo]
          exact ⟨by linarith [hw_int.2], by linarith [hw_int.1]⟩
        rw [hfderiv_pos (0 - w) hmem]
    rw [hcongr, integral_const_mul, integral_scaledKernel hη₂ hδ, mul_one]
  have hc1_mol : IsC1Torus (mollifyTorus φ η δ) := by
    rw [isC1Torus_iff, hmol_eq]
    exact (contDiff_const.mul (isC1Torus_mollifyTorus hφ_lip hη₁ hδ)).sub
      (isC1Torus_mollifyTorus hφ_lip hη₂ hδ)
  let p₀ := torusGrad (mollifyTorus φ η δ) 0
  have hp₀_mem : p₀ ∈ hadamardSuperdiff (mollifyTorus φ η δ) 0 := by
    rw [hc1_mol.hadamardSuperdiff_eq_singleton]; exact Set.mem_singleton _
  have hp₀_e₀ : p₀ e₀ = -3 := by
    have hd₁ := ((isC1Torus_mollifyTorus hφ_lip hη₁ hδ).differentiable one_ne_zero 0).hasFDerivAt
    have hd₂ := ((isC1Torus_mollifyTorus hφ_lip hη₂ hδ).differentiable one_ne_zero 0).hasFDerivAt
    have hdtot : HasFDerivAt (mollifyTorus φ η δ ∘ Dynamics.toUnitAddTorus)
        ((2 : ℝ) • fderiv ℝ (mollifyTorus φ η₁ δ ∘ Dynamics.toUnitAddTorus) 0 -
          fderiv ℝ (mollifyTorus φ η₂ δ ∘ Dynamics.toUnitAddTorus) 0) 0 := by
      rw [hmol_eq]
      exact (hd₁.const_smul (2 : ℝ)).sub hd₂
    have hp₀_eq : p₀ = (2 : ℝ) • torusGrad (mollifyTorus φ η₁ δ) (Dynamics.toUnitAddTorus 0) -
        torusGrad (mollifyTorus φ η₂ δ) (Dynamics.toUnitAddTorus 0) := by
      dsimp only [p₀]
      rw [← Dynamics.toUnitAddTorus_zero, torusGrad_toUnitAddTorus, hdtot.fderiv,
        torusGrad_toUnitAddTorus, torusGrad_toUnitAddTorus]
    rw [hp₀_eq, sub_apply, smul_apply, smul_eq_mul, hg₁, hg₂]
    ring
  have hHJ := (le_legendreHamiltonian hL_cont hL_sup 0 (-p₀) ((3 : ℝ) • e₀)).trans
    ((isSubsolution_iff.mp hsub_mol).2 0 p₀ hp₀_mem)
  simp only [neg_apply, map_smul, smul_eq_mul, hp₀_e₀, L, norm_smul, he₀_norm,
    Real.norm_eq_abs] at hHJ
  norm_num at hHJ

end Mollification

/-! ### Variational lower bound, occupation-measure upper bound, and Mather measure existence -/

section VariationalBounds

variable {d : ℕ}

/-- Every `C¹` viscosity subsolution `(ψ, c)` satisfies the classical Hamilton–Jacobi inequality
`-c ≤ torusGrad ψ x v + L (x, v)` everywhere on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem neg_le_torusGrad_add_lagrangian_of_isSubsolution
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : UnitAddTorus (Fin d) → ℝ} {c : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hψ_c1 : IsC1Torus ψ) (hsub : IsSubsolution L ψ c)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    -c ≤ torusGrad ψ x v + L (x, v) := by
  have hp_mem : torusGrad ψ x ∈ hadamardSuperdiff ψ x := by
    rw [hψ_c1.hadamardSuperdiff_eq_singleton]; exact Set.mem_singleton _
  have hHJ := (le_legendreHamiltonian hL_cont hL_sup x (-torusGrad ψ x) v).trans
    ((isSubsolution_iff.mp hsub).2 x (torusGrad ψ x) hp_mem)
  rw [neg_apply] at hHJ
  linarith

/-- Linear-trajectory action inequality for the mollified subsolution `mollifyTorus φ η δ` over
any horizon `0 ≤ τ`. -/
theorem mollifyTorus_linear_trajectory_lower
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {H_bar K δ τ : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsub : IsSubsolution L φ H_bar) (hφ_lip : IsTorusLipschitz K φ)
    (hη : IsSmoothingKernel η) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    -(H_bar + lagrangianModulus L (feedbackBound L K) δ) * τ ≤
      mollifyTorus φ η δ (torusShift x (τ • v)) - mollifyTorus φ η δ x +
        ∫ t in (0 : ℝ)..τ, L (torusShift x (t • v), v) := by
  have hproc : IsControlledProcess τ (fun t ↦ torusShift x (t • v)) (fun _ ↦ v) := by
    rw [isControlledProcess_iff]
    refine ⟨integrableOn_const (hs := measure_Icc_lt_top.ne), ?_, fun s _ ↦ ?_⟩
    · simp_rw [torusShift_def]
      exact (continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
        (continuous_id.smul continuous_const))).continuousOn
    · simp [intervalIntegral.integral_const]
  have hint : IntegrableOn (fun t ↦ L (torusShift x (t • v), v)) (Set.Icc 0 τ) volume := by
    have hcont : Continuous (fun t : ℝ ↦ L (torusShift x (t • v), v)) := by
      simp_rw [torusShift_def]
      exact hL_cont.comp ((continuous_const.add (Dynamics.continuous_toUnitAddTorus.comp
        (continuous_id.smul continuous_const))).prodMk continuous_const)
    exact hcont.continuousOn.integrableOn_Icc
  have hlow := subsolution_lower_estimate hL_cont hL_sup
    (isSubsolution_mollifyTorus hL_cont hL_sup hsub hφ_lip hη hδ)
    (isTorusLipschitz_mollifyTorus hφ_lip hη hδ) hτ hproc hint
  simp only [zero_smul, torusShift_zero] at hlow
  linarith

/-- Superlinearity velocity integrability: for any finite measure `μ` on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`, if `L` is continuous, superlinear, and
`μ`-integrable, then `(x, v) ↦ ‖v‖` is `μ`-integrable. -/
theorem integrable_norm_snd_of_integrable_lagrangian
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) (hL_int : Integrable L μ) :
    Integrable (fun xv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖xv.2‖) μ := by
  obtain ⟨R, _, hR⟩ := hL_sup 1
  obtain ⟨m, _, hm⟩ := hL_sup.exists_lower_bound hL_cont
  have hdom : Integrable (fun xv ↦ (L xv - m) + R) μ :=
    (hL_int.sub (integrable_const m)).add (integrable_const R)
  refine hdom.mono' (continuous_norm.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun xv ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg xv.2)]
  by_cases hv : R ≤ ‖xv.2‖
  · have h1 := hR xv.1 xv.2 hv
    linarith [hm xv.1 xv.2]
  · linarith [hm xv.1 xv.2]

/-- Variational lower bound for holonomic probability measures: if `(φ, H_bar)` is a continuous
viscosity subsolution for a continuous superlinear Lagrangian `L`, then
`-H_bar ≤ measureActionEReal L ν` for every holonomic probability measure `ν`. -/
theorem neg_le_measureActionEReal_of_isHolonomicMeasure
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar : ℝ}
    {ν : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_cont : Continuous φ) (hsub : IsSubsolution L φ H_bar)
    (hν : IsHolonomicMeasure ν) :
    ((-H_bar : ℝ) : EReal) ≤ measureActionEReal L ν := by
  by_cases hL_int :
      Integrable L (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
  · rw [measureActionEReal_eq_integral hL_int, EReal.coe_le_coe_iff]
    obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
    obtain ⟨η, hη⟩ := exists_isSmoothingKernel (d := d)
    set C₃ := feedbackBound L K
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hω_le⟩ :=
      exists_pos_lagrangianModulus_le hL_cont (feedbackBound_nonneg L K) hε
    have hω : lagrangianModulus L C₃ δ ≤ ε := hω_le δ hδ.le le_rfl
    have hc1 := isC1Torus_mollifyTorus hφ_lip hη hδ
    have hsub_mol := isSubsolution_mollifyTorus hL_cont hL_sup hsub hφ_lip hη hδ
    obtain ⟨hgrad_int, hgrad_zero⟩ :=
      isHolonomicMeasure_iff_integrable.mp hν (mollifyTorus φ η δ) hc1
    have hptwise : ∀ xv : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        -(H_bar + lagrangianModulus L C₃ δ) ≤
          torusGrad (mollifyTorus φ η δ) xv.1 xv.2 + L xv :=
      fun xv ↦ neg_le_torusGrad_add_lagrangian_of_isSubsolution hL_cont hL_sup hc1 hsub_mol
        xv.1 xv.2
    have hmono := integral_mono
      (μ := (ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))))
      (integrable_const (-(H_bar + lagrangianModulus L C₃ δ))) (hgrad_int.add hL_int) hptwise
    rw [integral_const, ProbabilityMeasure.measureReal_eq_coe_coeFn,
      ProbabilityMeasure.coeFn_univ, NNReal.coe_one, one_smul] at hmono
    change -(H_bar + lagrangianModulus L C₃ δ) ≤
      ∫ xv, torusGrad (mollifyTorus φ η δ) xv.1 xv.2 + L xv
        ∂(ν : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) at hmono
    rw [integral_add hgrad_int hL_int, hgrad_zero, zero_add] at hmono
    linarith
  · rw [measureActionEReal_eq_top_of_not_integrable hL_cont hL_sup hL_int]
    exact le_top

/-- Occupation-measure upper construction: for any `K`-Lipschitz viscosity supersolution
`(φ, H_bar)` of a continuous superlinear Lagrangian `L`, there exists a holonomic probability
measure `μ` on `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)` such that `L` is `μ`-integrable
and `∫ L dμ ≤ -H_bar`. -/
theorem exists_isHolonomicMeasure_integral_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {K H_bar : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_lip : IsTorusLipschitz K φ) (hsuper : IsSupersolution L φ H_bar) :
    ∃ μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsHolonomicMeasure μ ∧
        Integrable L (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ∧
        (∫ xv, L xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) ≤
          -H_bar := by
  set y : UnitAddTorus (Fin d) := 0
  set C₃ : ℝ := feedbackBound L K
  let r_seq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos : ∀ n, 0 < r_seq n := fun n ↦ by dsimp only [r_seq]; positivity
  have hex_step : ∀ n : ℕ, ∃ (κ : ℝ) (Δ : TimePartition (r_seq n)),
      0 < κ ∧
        φ (feedbackTrajectory L φ y κ (r_seq n) Δ (r_seq n)) +
            (∫ t in (0 : ℝ)..(r_seq n),
              L (feedbackTrajectory L φ y κ (r_seq n) Δ t,
                feedbackControl L φ y κ (r_seq n) Δ t)) ≤
          φ y - H_bar * r_seq n + 1 := fun n ↦ by
    set ε : ℝ := 1 / (r_seq n + 1)
    have hε : 0 < ε := by dsimp only [ε]; have := hr_pos n; positivity
    obtain ⟨κ₀, hκ₀, δ_fn, hδ_pos, hmain⟩ :=
      feedback_upper_estimate hL_cont hL_sup hφ_lip hsuper hε
    obtain ⟨Δ, hΔ⟩ :=
      exists_timePartition_fineness_le (hr_pos n) (hδ_pos κ₀ ⟨hκ₀, le_rfl⟩)
    refine ⟨κ₀, Δ, hκ₀, ?_⟩
    have h1 := hmain (r_seq n) (hr_pos n) κ₀ ⟨hκ₀, le_rfl⟩ Δ hΔ y
    have hmul : (r_seq n + 1) * ε = 1 := by
      dsimp only [ε]
      exact mul_one_div_cancel (by linarith [hr_pos n])
    rwa [hmul] at h1
  choose κ_seq Δ_seq hκ_pos haction_le using hex_step
  let x_seq : ℕ → ℝ → UnitAddTorus (Fin d) :=
    fun n ↦ feedbackTrajectory L φ y (κ_seq n) (r_seq n) (Δ_seq n)
  let v_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ feedbackControl L φ y (κ_seq n) (r_seq n) (Δ_seq n)
  have hproc_seq : ∀ n, IsControlledProcess (r_seq n) (x_seq n) (v_seq n) :=
    fun n ↦ isControlledProcess_feedback L φ y (κ_seq n) (hr_pos n) (Δ_seq n)
  have hv_norm_seq : ∀ n t, ‖v_seq n t‖ ≤ C₃ :=
    fun n t ↦ norm_feedbackControl_le_feedbackBound hL_cont hL_sup hφ_lip (hκ_pos n)
      y (r_seq n) (Δ_seq n) t
  set K_supp : Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) C₃
  have hK_compact : IsCompact K_supp := isCompact_univ.prod (isCompact_closedBall 0 C₃)
  have : CompactSpace K_supp := isCompact_iff_compactSpace.mp hK_compact
  let γ_K : ℕ → ℝ → K_supp := fun n t ↦
    ⟨(x_seq n t, v_seq n t),
      ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hv_norm_seq n t⟩⟩
  let lam_seq : ℕ → Measure ℝ :=
    fun n ↦ (ENNReal.ofReal (r_seq n))⁻¹ • volume.restrict (Set.Ioc 0 (r_seq n))
  have hlam_prob : ∀ n, IsProbabilityMeasure (lam_seq n) := fun n ↦ ⟨by
    dsimp only [lam_seq]
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioc, sub_zero, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hr_pos n)).ne' ENNReal.ofReal_ne_top]⟩
  have hγ_ae : ∀ n, AEMeasurable (γ_K n) (lam_seq n) := fun n ↦ by
    have hx_cont : Continuous (x_seq n) := by
      dsimp only [x_seq]; rw [feedbackTrajectory_def]
      exact continuous_eulerTrajectory _ _ _ _
    have hv_ioc : IntegrableOn (v_seq n) (Set.Ioc 0 (r_seq n)) volume :=
      ((isControlledProcess_iff.mp (hproc_seq n)).1).mono_set Ioc_subset_Icc_self
    have hv_ae : AEMeasurable (v_seq n) (lam_seq n) :=
      hv_ioc.aemeasurable.smul_measure _
    exact (hx_cont.measurable.aemeasurable.prodMk hv_ae).subtype_mk
  let σ_K : ℕ → Measure K_supp := fun n ↦ (lam_seq n).map (γ_K n)
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ_K n) := fun n ↦ ⟨by
    have := hlam_prob n
    rw [Measure.map_apply_of_aemeasurable (hγ_ae n) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hσ_mass : ∀ n, (σ_K n) Set.univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    have := hσ_prob n; simp [measure_univ]
  have hσ_tight : IsTightMeasureSet (Set.range σ_K) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    exact ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩
  obtain ⟨ν₀, sub, hν₀_fin, hsub_mono, _, hlim⟩ :=
    TauCeti.finite_measure_subseq_limit σ_K 1 hσ_mass hσ_tight
  have : IsFiniteMeasure ν₀ := hν₀_fin
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
    let one_bcf : BoundedContinuousFunction K_supp ℝ := BoundedContinuousFunction.const K_supp 1
    have ht1 : Tendsto (fun k ↦ ∫ z, one_bcf z ∂σ_K (sub k)) atTop (𝓝 1) := by
      have heq : (fun k ↦ ∫ z, one_bcf z ∂σ_K (sub k)) = fun _ ↦ (1 : ℝ) := by
        funext k
        have := hσ_prob (sub k)
        simp [one_bcf]
      rw [heq]; exact tendsto_const_nhds
    have ht2 := hlim one_bcf
    have hν₀_int : ∫ z, one_bcf z ∂ν₀ = (ν₀ Set.univ).toReal := by
      simp [one_bcf, Measure.real]
    rw [hν₀_int] at ht2
    have htoReal : (ν₀ Set.univ).toReal = 1 := tendsto_nhds_unique ht2 ht1
    exact (ENNReal.toReal_eq_one_iff (ν₀ Set.univ)).mp htoReal⟩
  let μ_raw : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ν₀.map Subtype.val
  have hμ_prob : IsProbabilityMeasure μ_raw := ⟨by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ⟨μ_raw, hμ_prob⟩
  have havg_tendsto : ∀ F : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous F →
      Integrable F (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ∧
        Tendsto (fun k ↦ (r_seq (sub k))⁻¹ *
            ∫ t in (0 : ℝ)..(r_seq (sub k)), F (x_seq (sub k) t, v_seq (sub k) t))
          atTop
          (𝓝 (∫ xv, F xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))))) :=
    fun F hF_cont ↦ by
      let g : BoundedContinuousFunction K_supp ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun z : K_supp ↦ F z.1,
          hF_cont.comp continuous_subtype_val⟩
      have hF_int :
          Integrable F (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) := by
        rw [ProbabilityMeasure.coe_mk]
        exact (integrable_map_measure hF_cont.aestronglyMeasurable
          measurable_subtype_coe.aemeasurable).mpr (g.integrable (μ := ν₀))
      have hμ_int_eq :
          ∫ xv, F xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) =
            ∫ z, g z ∂ν₀ := by
        rw [ProbabilityMeasure.coe_mk,
          integral_map measurable_subtype_coe.aemeasurable hF_cont.aestronglyMeasurable]
        rfl
      have hσ_int_eq : ∀ n : ℕ, ∫ z, g z ∂σ_K n =
          (r_seq n)⁻¹ * ∫ t in (0 : ℝ)..(r_seq n), F (x_seq n t, v_seq n t) := fun n ↦ by
        dsimp only [σ_K]
        rw [integral_map (hγ_ae n) g.continuous.aestronglyMeasurable]
        dsimp only [lam_seq]
        rw [integral_smul_measure, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (hr_pos n).le, smul_eq_mul,
          ← intervalIntegral.integral_of_le (hr_pos n).le]
        rfl
      refine ⟨hF_int, ?_⟩
      rw [hμ_int_eq]
      simpa only [hσ_int_eq] using hlim g
  have hr_sub_atTop : Tendsto (fun k ↦ r_seq (sub k)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hsub_mono.tendsto_atTop
  have hinv_zero : Tendsto (fun k ↦ (r_seq (sub k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hr_sub_atTop
  refine ⟨μ, isHolonomicMeasure_iff_integrable.mpr fun φ_test hφ_c1 ↦ ?_,
    (havg_tendsto L hL_cont).1, ?_⟩
  · obtain ⟨hF_int, hF_lim⟩ :=
      havg_tendsto (fun xv ↦ torusGrad φ_test xv.1 xv.2) hφ_c1.continuous_torusGrad_apply
    refine ⟨hF_int, ?_⟩
    have hzero : Tendsto (fun k ↦ (r_seq (sub k))⁻¹ *
        ∫ t in (0 : ℝ)..(r_seq (sub k)),
          torusGrad φ_test (x_seq (sub k) t) (v_seq (sub k) t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm ?_ (by simpa using hinv_zero.const_mul (2 * supNorm φ_test))
      intro k
      rw [← hφ_c1.sub_eq_intervalIntegral_torusGrad (hr_pos (sub k)).le (hproc_seq (sub k)),
        Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hr_pos (sub k))), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (hr_pos (sub k)).le)
      have h1 := abs_le_supNorm_of_continuous hφ_c1.continuous
        (x_seq (sub k) (r_seq (sub k)))
      have h2 := abs_le_supNorm_of_continuous hφ_c1.continuous (x_seq (sub k) 0)
      linarith [abs_sub (φ_test (x_seq (sub k) (r_seq (sub k))))
        (φ_test (x_seq (sub k) 0))]
    exact tendsto_nhds_unique hF_lim hzero
  · have hL_lim := (havg_tendsto L hL_cont).2
    set B : ℝ := 2 * supNorm φ + 1
    have herr_lim : Tendsto (fun k ↦ -H_bar + B * (r_seq (sub k))⁻¹) atTop (𝓝 (-H_bar)) := by
      simpa using tendsto_const_nhds.add (hinv_zero.const_mul B)
    refine le_of_tendsto_of_tendsto hL_lim herr_lim (Eventually.of_forall fun k ↦ ?_)
    set n := sub k
    have hact := haction_le n
    have hy_sup := abs_le_supNorm_of_continuous hφ_lip.continuous y
    have hend_sup := abs_le_supNorm_of_continuous hφ_lip.continuous (x_seq n (r_seq n))
    have hint_le : (∫ t in (0 : ℝ)..(r_seq n), L (x_seq n t, v_seq n t)) ≤
        -H_bar * r_seq n + B := by
      dsimp only [x_seq, v_seq, B] at hend_sup ⊢
      linarith [(abs_le.mp hy_sup).2, (abs_le.mp hend_sup).1]
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (hr_pos n).le)
    calc
      (r_seq n)⁻¹ * ∫ t in (0 : ℝ)..(r_seq n), L (x_seq n t, v_seq n t)
        ≤ (r_seq n)⁻¹ * (-H_bar * r_seq n + B) := hmul
      _ = -H_bar + B * (r_seq n)⁻¹ := by field_simp [(hr_pos n).ne']

/-- Existence of a Mather measure attaining `-H_bar` whenever `(φ, H_bar)` is a continuous
viscosity solution for a continuous superlinear Lagrangian `L`. -/
theorem exists_isMatherMeasure_of_isViscositySolution
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar : ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hvisc : IsViscositySolution L φ H_bar) :
    ∃ μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsMatherMeasure L μ ∧
      measureActionEReal L μ = ((-H_bar : ℝ) : EReal) ∧
      Integrable L (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ∧
      (∫ xv, L xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) = -H_bar := by
  rw [isViscositySolution_iff] at hvisc
  obtain ⟨K, _, hφ_lip⟩ :=
    exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hvisc.1 hvisc.2.1
  obtain ⟨μ, hμ_hol, hμ_int, hμ_le⟩ :=
    exists_isHolonomicMeasure_integral_le hL_cont hL_sup hφ_lip hvisc.2.2
  have hlower : ∀ ν, IsHolonomicMeasure ν → ((-H_bar : ℝ) : EReal) ≤ measureActionEReal L ν :=
    fun ν hν ↦ neg_le_measureActionEReal_of_isHolonomicMeasure hL_cont hL_sup hvisc.1 hvisc.2.1 hν
  have hμ_ge_real :
      -H_bar ≤ ∫ xv, L xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) := by
    have h1 := hlower μ hμ_hol
    rwa [measureActionEReal_eq_integral hμ_int, EReal.coe_le_coe_iff] at h1
  have hμ_eq_real :
      ∫ xv, L xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) = -H_bar :=
    le_antisymm hμ_le hμ_ge_real
  have hμ_eq_ereal : measureActionEReal L μ = ((-H_bar : ℝ) : EReal) := by
    rw [measureActionEReal_eq_integral hμ_int, hμ_eq_real]
  refine ⟨μ, isMatherMeasure_iff_forall_le.mpr ⟨hμ_hol, fun ν hν ↦ ?_⟩,
    hμ_eq_ereal, hμ_int, hμ_eq_real⟩
  rw [hμ_eq_ereal]
  exact hlower ν hν

end VariationalBounds

end Papers.arxiv_2506_21373
