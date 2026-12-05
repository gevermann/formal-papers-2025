module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_08774.CharacteristicsFlow

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Characteristic Representation Formula, Liouville Identity, and Change of Variables

Formalization in Lean with standard axioms of the representation formula along characteristics,
the Liouville Jacobian determinant identity, and the change-of-variables formula on characteristic
domains and tubes for stationary first-order transport equations on
$\mathbb{R}^d_+ = (0, +\infty) \times \mathbb{R}^{d-1}$ ($d \ge 2$).

## Main declarations

* **Representation along characteristics**:
  `Papers.arxiv_2511_08774.charIntFactor`, `Papers.arxiv_2511_08774.charSolRep`,
  `Papers.arxiv_2511_08774.hasDerivAt_charSolRep`,
  `Papers.arxiv_2511_08774.sol_along_char_eq`.
* **Liouville formula & change of variables**:
  `Papers.arxiv_2511_08774.charFlowCoord`, `Papers.arxiv_2511_08774.charFlowJac`,
  `Papers.arxiv_2511_08774.charFlowJac_zero`,
  `Papers.arxiv_2511_08774.det_fderiv_charFlow_eq_exp`,
  `Papers.arxiv_2511_08774.integral_charDomain_eq`,
  `Papers.arxiv_2511_08774.integral_image_omegaTube_eq`.

## Source correspondence

Formalizes Lemma `def-u-char` of Section 2 and the Liouville Jacobian determinant identity and
change-of-variables formula `(eq_change_var)` of Section 3.1 of R. Bailo, J. Binard, P. Degond,
P. Noble, *A Particle method for stationary transport equations*.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Interval Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 4. Representation Formula along Characteristics -/

section RepresentationFormula

variable {d : ℕ}

/-- Integrating factor along the characteristic starting at `(0, ξ)`:
$I(s, \xi) = \int_0^s (\mathrm{div}\,a(\Phi(\tau, \xi)) + a_0(\Phi(\tau, \xi)))\, d\tau$. -/
def charIntFactor (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (a₀ : CoordinateSpace d → ℝ)
    (s : ℝ) (ξ : CoordinateSpace (d - 1)) : ℝ :=
  ∫ τ in (0 : ℝ)..s, (MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) +
    a₀ (charFlow hd U a (τ, ξ)))

/-- Explicit representation formula for the stationary transport solution along characteristics:
$\left[g(\xi) + \int_0^s S(\Phi(t, \xi)) e^{I(t, \xi)}\, dt\right] e^{-I(s, \xi)}$. -/
def charSolRep (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (g : CoordinateSpace (d - 1) → ℝ)
    (S : CoordinateSpace d → ℝ) (a₀ : CoordinateSpace d → ℝ)
    (s : ℝ) (ξ : CoordinateSpace (d - 1)) : ℝ :=
  (g ξ + ∫ t in (0 : ℝ)..s, S (charFlow hd U a (t, ξ)) *
    Real.exp (charIntFactor hd U a a₀ t ξ)) * Real.exp (-charIntFactor hd U a a₀ s ξ)

lemma charIntFactor_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (a₀ : CoordinateSpace d → ℝ)
    (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    charIntFactor hd U a a₀ s ξ =
      ∫ τ in (0 : ℝ)..s, (MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) +
        a₀ (charFlow hd U a (τ, ξ))) := rfl

@[simp]
lemma charIntFactor_zero (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (a₀ : CoordinateSpace d → ℝ)
    (ξ : CoordinateSpace (d - 1)) : charIntFactor hd U a a₀ 0 ξ = 0 := by
  simp [charIntFactor]

lemma charSolRep_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (g : CoordinateSpace (d - 1) → ℝ)
    (S : CoordinateSpace d → ℝ) (a₀ : CoordinateSpace d → ℝ)
    (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    charSolRep hd U a g S a₀ s ξ =
      (g ξ + ∫ t in (0 : ℝ)..s, S (charFlow hd U a (t, ξ)) *
        Real.exp (charIntFactor hd U a a₀ t ξ)) * Real.exp (-charIntFactor hd U a a₀ s ξ) := rfl

@[simp]
lemma charSolRep_zero (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (g : CoordinateSpace (d - 1) → ℝ)
    (S : CoordinateSpace d → ℝ) (a₀ : CoordinateSpace d → ℝ)
    (ξ : CoordinateSpace (d - 1)) : charSolRep hd U a g S a₀ 0 ξ = g ξ := by
  simp [charSolRep]

private lemma continuousOn_fderivDivergence {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U) :
    ContinuousOn (MeasureTheory.fderivDivergence a) U := by
  rw [MeasureTheory.fderivDivergence_def]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hcomp : ContDiffOn ℝ 1 (fun y : CoordinateSpace d ↦ a y j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn ha
  exact (hcomp.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

lemma fderivDivergence_smul_at {u : CoordinateSpace d → ℝ}
    {a : CoordinateSpace d → CoordinateSpace d} {x : CoordinateSpace d}
    (hu : DifferentiableAt ℝ u x) (ha : DifferentiableAt ℝ a x) :
    MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x =
      fderiv ℝ u x (a x) + u x * MeasureTheory.fderivDivergence a x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ (u y • a y) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ u x (EuclideanSpace.single j 1) * a x j +
          u x * fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j 1) := by
    intro j
    have haj : DifferentiableAt ℝ (fun y ↦ a y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x ha
    change fderiv ℝ (fun y ↦ u y * a y j) x (EuclideanSpace.single j 1) = _
    rw [fderiv_fun_mul hu haj]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgrad : fderiv ℝ u x (a x) =
      ∑ j : Fin d, fderiv ℝ u x (EuclideanSpace.single j 1) * a x j := by
    have ha_sum : a x = ∑ j : Fin d, a x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hgrad]

lemma hasDerivAt_charIntFactor {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {a₀ : CoordinateSpace d → ℝ} (ha₀ : ContinuousOn a₀ U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    HasDerivAt (fun τ ↦ charIntFactor hd U a a₀ τ ξ)
      (MeasureTheory.fderivDivergence a (charFlow hd U a (s, ξ)) +
        a₀ (charFlow hd U a (s, ξ))) s := by
  have hI_open := isOpen_charInterval hd hU ha ξ
  have hI_ord := ordConnected_charInterval hd hU ha ξ
  have h0I := zero_mem_charInterval hd hU ha (toCoord_zero_mem_of_mem_charDomain hs)
  let g : ℝ → ℝ := fun τ ↦
    MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) + a₀ (charFlow hd U a (τ, ξ))
  have hg_cont : ContinuousOn g (charInterval hd U a ξ) := fun τ hτ ↦
    (((continuousOn_fderivDivergence hU ha).continuousAt
      (hU.mem_nhds (charFlow_mem hU ha hτ))).comp_of_eq
        (hasDerivAt_charFlow hU ha hτ).continuousAt rfl |>.add
      ((ha₀.continuousAt (hU.mem_nhds (charFlow_mem hU ha hτ))).comp_of_eq
        (hasDerivAt_charFlow hU ha hτ).continuousAt rfl)).continuousWithinAt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open s hs
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg_cont.mono (hI_ord.uIcc_subset h0I hs)).intervalIntegrable)
    ⟨Metric.ball s ε, Metric.ball_mem_nhds s hε,
      (hg_cont.mono hball).aestronglyMeasurable measurableSet_ball⟩
    (hg_cont.continuousAt (hI_open.mem_nhds hs))

lemma hasDerivAt_charSolRep {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {g : CoordinateSpace (d - 1) → ℝ} {S a₀ : CoordinateSpace d → ℝ}
    (hS : ContinuousOn S U) (ha₀ : ContinuousOn a₀ U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    HasDerivAt (fun τ ↦ charSolRep hd U a g S a₀ τ ξ)
      (S (charFlow hd U a (s, ξ)) -
        (MeasureTheory.fderivDivergence a (charFlow hd U a (s, ξ)) +
          a₀ (charFlow hd U a (s, ξ))) * charSolRep hd U a g S a₀ s ξ) s := by
  have hI_open := isOpen_charInterval hd hU ha ξ
  have hI_ord := ordConnected_charInterval hd hU ha ξ
  have h0I := zero_mem_charInterval hd hU ha (toCoord_zero_mem_of_mem_charDomain hs)
  let φ : ℝ → ℝ := fun τ ↦ S (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ)
  have hφ_cont : ContinuousOn φ (charInterval hd U a ξ) := fun τ hτ ↦
    (((hS.continuousAt (hU.mem_nhds (charFlow_mem hU ha hτ))).comp_of_eq
      (hasDerivAt_charFlow hU ha hτ).continuousAt rfl).continuousWithinAt).mul
      ((Real.continuous_exp.continuousAt.comp
        (hasDerivAt_charIntFactor hU ha ha₀ hτ).continuousAt).continuousWithinAt)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open s hs
  have hJ : HasDerivAt (fun τ ↦ g ξ + ∫ t in (0 : ℝ)..τ, φ t) (φ s) s := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      ((hφ_cont.mono (hI_ord.uIcc_subset h0I hs)).intervalIntegrable)
      ⟨Metric.ball s ε, Metric.ball_mem_nhds s hε,
        (hφ_cont.mono hball).aestronglyMeasurable measurableSet_ball⟩
      (hφ_cont.continuousAt (hI_open.mem_nhds hs))).const_add (g ξ)
  have hE := (hasDerivAt_charIntFactor hU ha ha₀ hs).neg.exp
  refine (hJ.mul hE).congr_deriv ?_
  have hexp_cancel :
      Real.exp (charIntFactor hd U a a₀ s ξ) * Real.exp (-charIntFactor hd U a a₀ s ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [φ, charSolRep]
  linear_combination (S (charFlow hd U a (s, ξ))) * hexp_cancel

/-- **Representation formula along characteristics**: any $C^1(\Phi(\Omega))$ solution `u` of
$\mathrm{div}(a u) + a_0 u = S$ on $\Phi(\Omega)$ satisfying the boundary condition
$u(0, \xi) = g(\xi)$ equals `charSolRep` on $\Omega$. -/
theorem sol_along_char_eq {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {g : CoordinateSpace (d - 1) → ℝ} {S a₀ : CoordinateSpace d → ℝ}
    (hS : ContinuousOn S U) (ha₀ : ContinuousOn a₀ U)
    {u : CoordinateSpace d → ℝ}
    (hu_diff : ∀ x ∈ charFlow hd U a '' charDomain hd U a, DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' charDomain hd U a,
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1),
      ((0 : ℝ), ξ) ∈ charDomain hd U a → u (toCoord hd 0 ξ) = g ξ)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    u (charFlow hd U a (s, ξ)) = charSolRep hd U a g S a₀ s ξ := by
  have hI_ord := ordConnected_charInterval hd hU ha ξ
  have h0I := zero_mem_charInterval hd hU ha (toCoord_zero_mem_of_mem_charDomain hs)
  let F : ℝ → ℝ := fun τ ↦ u (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ)
  have hF_deriv : ∀ τ ∈ charInterval hd U a ξ,
      HasDerivAt F (S (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ)) τ := by
    intro τ hτ
    have hmem : charFlow hd U a (τ, ξ) ∈ charFlow hd U a '' charDomain hd U a := ⟨(τ, ξ), hτ, rfl⟩
    have hu_at := hu_diff _ hmem
    have ha_at : DifferentiableAt ℝ a (charFlow hd U a (τ, ξ)) :=
      (ha.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (charFlow_mem hU ha hτ))
    have hmul := (hu_at.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_charFlow hU ha hτ)).mul
      (hasDerivAt_charIntFactor hU ha ha₀ hτ).exp
    refine hmul.congr_deriv ?_
    have hpde_τ := hpde _ hmem
    rw [fderivDivergence_smul_at hu_at ha_at] at hpde_τ
    calc fderiv ℝ u (charFlow hd U a (τ, ξ)) (a (charFlow hd U a (τ, ξ))) *
            Real.exp (charIntFactor hd U a a₀ τ ξ) +
          u (charFlow hd U a (τ, ξ)) * (Real.exp (charIntFactor hd U a a₀ τ ξ) *
            (MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) +
              a₀ (charFlow hd U a (τ, ξ))))
        = (fderiv ℝ u (charFlow hd U a (τ, ξ)) (a (charFlow hd U a (τ, ξ))) +
            u (charFlow hd U a (τ, ξ)) * MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) +
            a₀ (charFlow hd U a (τ, ξ)) * u (charFlow hd U a (τ, ξ))) *
          Real.exp (charIntFactor hd U a a₀ τ ξ) := by ring
      _ = S (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ) := by rw [hpde_τ]
  have hF_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hF_deriv τ (hI_ord.uIcc_subset h0I hs hτ))
    (ContinuousOn.intervalIntegrable (ContinuousOn.mul
      (fun τ hτ ↦ ((hS.continuousAt (hU.mem_nhds
        (charFlow_mem hU ha (hI_ord.uIcc_subset h0I hs hτ)))).comp_of_eq
        (hasDerivAt_charFlow hU ha (hI_ord.uIcc_subset h0I hs hτ)).continuousAt
          rfl).continuousWithinAt)
      (fun τ hτ ↦ (Real.continuous_exp.continuousAt.comp
        (hasDerivAt_charIntFactor hU ha ha₀
          (hI_ord.uIcc_subset h0I hs hτ)).continuousAt).continuousWithinAt)))
  have hF0 : F 0 = g ξ := by simp [F, charFlow_zero, hbc ξ h0I]
  have hFs : F s = g ξ + ∫ t in (0 : ℝ)..s,
      S (charFlow hd U a (t, ξ)) * Real.exp (charIntFactor hd U a a₀ t ξ) := by
    linarith [hF_int, hF0]
  rw [charSolRep_def, ← hFs]
  dsimp only [F]
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end RepresentationFormula

/-! ### 5. Liouville Determinant Formula and Change of Variables -/

section LiouvilleAndChangeOfVars

variable {d : ℕ}

/-- Characteristic flow composed with coordinate splitting, acting on `CoordinateSpace d`. -/
def charFlowCoord (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (y : CoordinateSpace d) : CoordinateSpace d :=
  charFlow hd U a (splitCoord hd y)

/-- Jacobian determinant $(\det J_\Phi)(s, \xi)$ of the characteristic flow in Euclidean
coordinates on `CoordinateSpace d`. -/
def charFlowJac (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (p : ℝ × CoordinateSpace (d - 1)) : ℝ :=
  (fderiv ℝ (charFlowCoord hd U a) (toCoord hd p.1 p.2)).det

lemma charFlowCoord_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (y : CoordinateSpace d) :
    charFlowCoord hd U a y = charFlow hd U a (splitCoord hd y) := rfl

lemma charFlowCoord_toCoord (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (s : ℝ) (ξ : CoordinateSpace (d - 1)) :
    charFlowCoord hd U a (toCoord hd s ξ) = charFlow hd U a (s, ξ) := by
  rw [charFlowCoord, splitCoord_toCoord hd s ξ]

lemma charFlowJac_def (hd : 2 ≤ d) (U : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d) (p : ℝ × CoordinateSpace (d - 1)) :
    charFlowJac hd U a p = (fderiv ℝ (charFlowCoord hd U a) (toCoord hd p.1 p.2)).det := rfl

private noncomputable def clmToMat (d : ℕ) :
    (CoordinateSpace d →L[ℝ] CoordinateSpace d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
      map_add' := map_add _
      map_smul' := map_smul _ }

private lemma clmToMat_apply {L : CoordinateSpace d →L[ℝ] CoordinateSpace d} (i j : Fin d) :
    clmToMat d L i j = (L (EuclideanSpace.single j (1 : ℝ))) i := by
  set M := clmToMat d L
  have hM : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M = L :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply L
  rw [← hM, Matrix.toEuclideanCLM_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]

private lemma clmToMat_comp {L₁ L₂ : CoordinateSpace d →L[ℝ] CoordinateSpace d} :
    clmToMat d (L₁.comp L₂) = clmToMat d L₁ * clmToMat d L₂ := by
  change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (L₁ * L₂) = _
  exact map_mul _ L₁ L₂

private lemma det_clmToMat {L : CoordinateSpace d →L[ℝ] CoordinateSpace d} :
    (clmToMat d L).det = L.det := by
  have hL : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (clmToMat d L) = L :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply L
  calc (clmToMat d L).det = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (clmToMat d L)).det :=
        (Matrix.det_toEuclideanCLM (𝕜 := ℝ) _).symm
    _ = L.det := by rw [hL]

private lemma trace_clmToMat_fderiv {a : CoordinateSpace d → CoordinateSpace d}
    {x : CoordinateSpace d} (ha : DifferentiableAt ℝ a x) :
    (clmToMat d (fderiv ℝ a x)).trace = MeasureTheory.fderivDivergence a x := by
  rw [Matrix.trace, MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, clmToMat_apply]
  have heq : (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) = fun y ↦ a y j := rfl
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x ha.hasFDerivAt
  rw [heq] at hp
  rw [hp.fderiv]
  rfl

lemma charFlowCoord_contDiffAt {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞} (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    ContDiffAt ℝ (m + 1 : ℕ∞) (charFlowCoord hd U a) (toCoord hd s ξ) := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
  have hcd := (contDiffOn_charFlow hd hU ha).contDiffAt
    ((isOpen_charDomain hd hU ha1).mem_nhds hs)
  rw [← splitCoord_toCoord hd s ξ] at hcd
  exact hcd.comp (toCoord hd s ξ) (coordEquiv hd).symm.contDiff.contDiffAt

private lemma toCoord_one_zero_eq (hd : 2 ≤ d) :
    toCoord hd 1 (0 : CoordinateSpace (d - 1)) =
      EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) := by
  ext ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : toCoord hd 1 (0 : CoordinateSpace (d - 1)) ⟨0, hk⟩ = 1 := by
      simpa [firstCoord_apply hd] using firstCoord_toCoord hd 1 (0 : CoordinateSpace (d - 1))
    simp [h0]
  · let i : Fin (d - 1) := ⟨k - 1, by omega⟩
    have hi : (⟨k, hk⟩ : Fin d) = ⟨i.1 + 1, by omega⟩ := by ext; simp [i]; omega
    have hne : (⟨k, hk⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff, hk0]
    have h1 : toCoord hd 1 (0 : CoordinateSpace (d - 1)) ⟨i.1 + 1, by omega⟩ = 0 := by
      rw [← tailCoord_apply hd _ i, tailCoord_toCoord hd]
      simp
    rw [hi, h1, ← hi, PiLp.single_apply, ite_eq_right (fun h ↦ hne h)]

lemma toCoord_add_smul_one_zero (hd : 2 ≤ d) (s r : ℝ) (ξ : CoordinateSpace (d - 1)) :
    toCoord hd s ξ + r • toCoord hd 1 (0 : CoordinateSpace (d - 1)) = toCoord hd (s + r) ξ := by
  simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    mul_one, smul_zero, add_zero]

lemma charFlowJac_zero {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {ξ : CoordinateSpace (d - 1)} (h0 : ((0 : ℝ), ξ) ∈ charDomain hd U a) :
    charFlowJac hd U a (0, ξ) = firstCoord (a (toCoord hd 0 ξ)) := by
  let x₀ := toCoord hd 0 ξ
  have ha' : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha
  have hdiff : DifferentiableAt ℝ (charFlowCoord hd U a) x₀ :=
    (charFlowCoord_contDiffAt hU ha' h0).differentiableAt one_ne_zero
  have he0 : fderiv ℝ (charFlowCoord hd U a) x₀
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = a x₀ := by
    have hline : (fun τ : ℝ ↦
        charFlowCoord hd U a (x₀ + τ • toCoord hd 1 (0 : CoordinateSpace (d - 1)))) =
        fun τ ↦ charFlow hd U a (τ, ξ) := by
      funext τ
      rw [toCoord_add_smul_one_zero hd 0 τ ξ, zero_add, charFlowCoord_toCoord]
    have hlin : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • toCoord hd 1 (0 : CoordinateSpace (d - 1)))
        (toCoord hd 1 (0 : CoordinateSpace (d - 1))) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (toCoord hd 1 (0 : CoordinateSpace (d - 1)))).const_add x₀
    have hdiff0 : HasFDerivAt (charFlowCoord hd U a) (fderiv ℝ (charFlowCoord hd U a) x₀)
        (x₀ + (0 : ℝ) • toCoord hd 1 (0 : CoordinateSpace (d - 1))) := by
      simpa using hdiff.hasFDerivAt
    have hd1 := hdiff0.comp_hasDerivAt (0 : ℝ) hlin
    have hd2 : HasDerivAt (fun τ ↦ charFlow hd U a (τ, ξ)) (a x₀) (0 : ℝ) := by
      simpa [charFlow_zero] using hasDerivAt_charFlow hU ha h0
    have hcomp : (charFlowCoord hd U a ∘
        fun τ : ℝ ↦ x₀ + τ • toCoord hd 1 (0 : CoordinateSpace (d - 1))) =
        fun τ ↦ charFlow hd U a (τ, ξ) := hline
    rw [hcomp] at hd1
    rw [← toCoord_one_zero_eq hd]
    exact hd1.unique hd2
  have hej : ∀ j : Fin d, j.1 ≠ 0 →
      fderiv ℝ (charFlowCoord hd U a) x₀ (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.single j (1 : ℝ) := by
    intro j hj
    let vj : CoordinateSpace d := EuclideanSpace.single j (1 : ℝ)
    have hfj : firstCoord vj = 0 := by
      rw [firstCoord_apply hd, PiLp.single_apply,
        ite_eq_right (fun h ↦ hj (congrArg Fin.val h).symm)]
    have hvj : vj = toCoord hd 0 (tailCoord vj) := by
      have htmp := toCoord_firstCoord_tailCoord hd vj
      rw [hfj] at htmp
      exact htmp.symm
    have hline : (fun r : ℝ ↦ charFlowCoord hd U a (x₀ + r • vj)) = fun r ↦ x₀ + r • vj := by
      funext r
      have hsum : x₀ + r • vj = toCoord hd 0 (ξ + r • tailCoord vj) := by
        nth_rw 1 [hvj]
        simp only [x₀, toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul, mul_zero, add_zero]
      rw [hsum, charFlowCoord_toCoord, charFlow_zero]
    have hlin : HasDerivAt (fun r : ℝ ↦ x₀ + r • vj) vj (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vj).const_add x₀
    have hdiff0 : HasFDerivAt (charFlowCoord hd U a) (fderiv ℝ (charFlowCoord hd U a) x₀)
        (x₀ + (0 : ℝ) • vj) := by
      simpa using hdiff.hasFDerivAt
    have hd1 := hdiff0.comp_hasDerivAt (0 : ℝ) hlin
    have hcomp : (charFlowCoord hd U a ∘ fun r : ℝ ↦ x₀ + r • vj) = fun r ↦ x₀ + r • vj := hline
    rw [hcomp] at hd1
    exact hd1.unique hlin
  set M₀ := clmToMat d (fderiv ℝ (charFlowCoord hd U a) x₀)
  rw [charFlowJac_def, ← det_clmToMat]
  change M₀.det = firstCoord (a x₀)
  let e : Fin d ≃ Fin (d - 1).succ := finCongr (by omega : d = (d - 1).succ)
  let N : Matrix (Fin (d - 1).succ) (Fin (d - 1).succ) ℝ := M₀.reindex e e
  rw [← Matrix.det_reindex_self e M₀]
  change N.det = firstCoord (a x₀)
  rw [Matrix.det_succ_row_zero N]
  have hzero : ∀ k : Fin (d - 1), N 0 k.succ = 0 := fun k ↦ by
    have hk : (e.symm k.succ).1 ≠ 0 := by simp [e]
    change clmToMat d (fderiv ℝ (charFlowCoord hd U a) x₀) (e.symm 0) (e.symm k.succ) = 0
    rw [clmToMat_apply, hej _ hk, PiLp.single_apply, ite_eq_right]
    intro h
    exact hk (by have := congrArg Fin.val h; simpa [e] using this.symm)
  have hsub : N.submatrix Fin.succ Fin.succ = 1 := by
    ext i k
    have hk : (e.symm k.succ).1 ≠ 0 := by simp [e]
    change clmToMat d (fderiv ℝ (charFlowCoord hd U a) x₀) (e.symm i.succ) (e.symm k.succ) =
      (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) i k
    rw [clmToMat_apply, hej _ hk, PiLp.single_apply, Matrix.one_apply]
    simp [e, Fin.ext_iff]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub,
    Matrix.det_one, mul_one]
  have hsum0 : (∑ k : Fin (d - 1),
      (-1 : ℝ) ^ (k.succ : ℕ) * N 0 k.succ *
        (N.submatrix Fin.succ k.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
  rw [hsum0, add_zero]
  have he0_idx : e.symm 0 = ⟨0, by omega⟩ := by ext; simp [e]
  change clmToMat d (fderiv ℝ (charFlowCoord hd U a) x₀) (e.symm 0) (e.symm 0) = firstCoord (a x₀)
  rw [he0_idx, clmToMat_apply, he0, firstCoord_apply hd]

/-- **Liouville determinant formula** along characteristic curves:
$(\det J_\Phi)(s, \xi) = \mathbf{a}_1(0, \xi)
\exp\left(\int_0^s \mathrm{div}\,\mathbf{a}(\Phi(\tau, \xi))\, d\tau\right)$. -/
theorem det_fderiv_charFlow_eq_exp {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    charFlowJac hd U a (s, ξ) = firstCoord (a (toCoord hd 0 ξ)) *
      Real.exp (∫ τ in (0 : ℝ)..s,
        MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ))) := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have ha2 : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) a U := by
    exact_mod_cast (ha : ContDiffOn ℝ (2 : ℕ∞) a U)
  let e₀ : CoordinateSpace d := toCoord hd 1 (0 : CoordinateSpace (d - 1))
  let Ω₀ : Set (CoordinateSpace d) := (coordEquiv hd) '' charDomain hd U a
  have hΩ₀_open : IsOpen Ω₀ :=
    (coordEquiv hd).toHomeomorph.isOpenMap _ (isOpen_charDomain hd hU ha1)
  have hψ_e₀ : ∀ y ∈ Ω₀, fderiv ℝ (charFlowCoord hd U a) y e₀ = a (charFlowCoord hd U a y) := by
    rintro y ⟨⟨τ, η⟩, hτη, rfl⟩
    have hdiff : DifferentiableAt ℝ (charFlowCoord hd U a) (toCoord hd τ η) :=
      (charFlowCoord_contDiffAt hU ha2 hτη).differentiableAt (by norm_num)
    have hline : (fun r : ℝ ↦ charFlowCoord hd U a (toCoord hd τ η + r • e₀)) =
        fun r ↦ charFlow hd U a (τ + r, η) := by
      funext r
      rw [toCoord_add_smul_one_zero hd τ r η, charFlowCoord_toCoord]
    have hlin : HasDerivAt (fun r : ℝ ↦ toCoord hd τ η + r • e₀) e₀ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add (toCoord hd τ η)
    have hdiff0 : HasFDerivAt (charFlowCoord hd U a)
        (fderiv ℝ (charFlowCoord hd U a) (toCoord hd τ η))
        (toCoord hd τ η + (0 : ℝ) • e₀) := by
      simpa using hdiff.hasFDerivAt
    have hd1 := hdiff0.comp_hasDerivAt (0 : ℝ) hlin
    have hcomp : (charFlowCoord hd U a ∘ fun r : ℝ ↦ toCoord hd τ η + r • e₀) =
        fun r ↦ charFlow hd U a (τ + r, η) := hline
    rw [hcomp] at hd1
    have hd2 := (hasDerivAt_charFlow hU ha1 hτη).scomp_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add τ) (add_zero τ).symm
    rw [one_smul] at hd2
    change _ = a (charFlowCoord hd U a (toCoord hd τ η))
    rw [charFlowCoord_toCoord]
    exact hd1.unique hd2
  let X : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦
    clmToMat d (fderiv ℝ (charFlowCoord hd U a) (toCoord hd τ ξ))
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦
    clmToMat d (fderiv ℝ a (charFlow hd U a (τ, ξ)))
  have hA_cont : ContinuousOn A (charInterval hd U a ξ) := fun τ hτ ↦ by
    have hfa : ContinuousOn (fderiv ℝ a) U := ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
    have hγ := (hasDerivAt_charFlow hU ha1 hτ).continuousAt
    exact ((clmToMat d).continuous.continuousAt.comp
      ((hfa.continuousAt (hU.mem_nhds (charFlow_mem hU ha1 hτ))).comp_of_eq hγ
        rfl)).continuousWithinAt
  have hX_deriv : ∀ τ ∈ charInterval hd U a ξ,
      HasDerivWithinAt X (A τ * X τ) (charInterval hd U a ξ) τ := by
    intro τ hτ
    have hψ_at : ContDiffAt ℝ 2 (charFlowCoord hd U a) (toCoord hd τ ξ) := by
      exact_mod_cast charFlowCoord_contDiffAt hU ha2 hτ
    have hsymm : IsSymmSndFDerivAt ℝ (charFlowCoord hd U a) (toCoord hd τ ξ) :=
      hψ_at.isSymmSndFDerivAt (by norm_num)
    have hf'_at : DifferentiableAt ℝ (fderiv ℝ (charFlowCoord hd U a)) (toCoord hd τ ξ) :=
      (hψ_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hpath : HasDerivAt (fun r : ℝ ↦ toCoord hd r ξ) e₀ τ := by
      have heq : (fun r : ℝ ↦ toCoord hd r ξ) = fun r ↦ toCoord hd 0 ξ + r • e₀ := by
        funext r
        rw [toCoord_add_smul_one_zero hd 0 r ξ, zero_add]
      rw [heq]
      simpa using ((hasDerivAt_id τ).smul_const e₀).const_add (toCoord hd 0 ξ)
    have hderiv_L : HasDerivAt (fun r ↦ fderiv ℝ (charFlowCoord hd U a) (toCoord hd r ξ))
        ((fderiv ℝ a (charFlow hd U a (τ, ξ))).comp
          (fderiv ℝ (charFlowCoord hd U a) (toCoord hd τ ξ))) τ := by
      have hc := hf'_at.hasFDerivAt.comp_hasDerivAt τ hpath
      refine hc.congr_deriv ?_
      apply ContinuousLinearMap.ext
      intro w
      simp only [ContinuousLinearMap.comp_apply]
      have hsymm_w := hsymm e₀ w
      have hev : (fun y ↦ fderiv ℝ (charFlowCoord hd U a) y e₀) =ᶠ[𝓝 (toCoord hd τ ξ)]
          fun y ↦ a (charFlowCoord hd U a y) :=
        eventually_of_mem (hΩ₀_open.mem_nhds ⟨(τ, ξ), hτ, rfl⟩) hψ_e₀
      have hL_eval : HasFDerivAt (fun y ↦ fderiv ℝ (charFlowCoord hd U a) y e₀)
          ((ContinuousLinearMap.apply ℝ (CoordinateSpace d) e₀).comp
            (fderiv ℝ (fderiv ℝ (charFlowCoord hd U a)) (toCoord hd τ ξ))) (toCoord hd τ ξ) :=
        (ContinuousLinearMap.apply ℝ (CoordinateSpace d) e₀).hasFDerivAt.comp _ hf'_at.hasFDerivAt
      have ha_diff : DifferentiableAt ℝ a (charFlowCoord hd U a (toCoord hd τ ξ)) := by
        rw [charFlowCoord_toCoord]
        exact (ha1.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (charFlow_mem hU ha1 hτ))
      have hR_eval : HasFDerivAt (fun y ↦ a (charFlowCoord hd U a y))
          ((fderiv ℝ a (charFlowCoord hd U a (toCoord hd τ ξ))).comp
            (fderiv ℝ (charFlowCoord hd U a) (toCoord hd τ ξ))) (toCoord hd τ ξ) :=
        ha_diff.hasFDerivAt.comp _ (hψ_at.differentiableAt (by norm_num)).hasFDerivAt
      have huniq := DFunLike.congr_fun ((hL_eval.congr_of_eventuallyEq hev.symm).unique hR_eval) w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        charFlowCoord_toCoord] at huniq
      exact hsymm_w.trans huniq
    have hX_at := ((clmToMat d).hasFDerivAt.comp_hasDerivAt τ hderiv_L).congr_deriv
      (clmToMat_comp (L₁ := fderiv ℝ a (charFlow hd U a (τ, ξ)))
        (L₂ := fderiv ℝ (charFlowCoord hd U a) (toCoord hd τ ξ)))
    exact hX_at.hasDerivWithinAt
  have h0I := zero_mem_charInterval hd hU ha1 (toCoord_zero_mem_of_mem_charDomain hs)
  have hliou := Matrix.det_eq_exp_integral_trace_mul (ordConnected_charInterval hd hU ha1 ξ)
    hA_cont hX_deriv h0I hs
  have htr : ∫ τ in (0 : ℝ)..s, (A τ).trace =
      ∫ τ in (0 : ℝ)..s, MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) :=
    intervalIntegral.integral_congr fun τ hτ ↦
      trace_clmToMat_fderiv ((ha1.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (charFlow_mem hU ha1
          ((ordConnected_charInterval hd hU ha1 ξ).uIcc_subset h0I hs hτ))))
  rw [charFlowJac_def, ← det_clmToMat]
  change (X s).det = _
  rw [hliou, htr]
  dsimp only [X]
  rw [det_clmToMat, ← charFlowJac_def hd U a (0, ξ), charFlowJac_zero hU ha1 h0I, mul_comm]

lemma charFlowJac_pos {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    0 < charFlowJac hd U a (s, ξ) := by
  rw [det_fderiv_charFlow_eq_exp hU ha hs]
  exact mul_pos (hinc.firstCoord_pos ξ) (Real.exp_pos _)

/-- **Change of variables along characteristics** on any measurable subset `D ⊆ charDomain`:
$\int_{\Phi(D)} f(x)\, dx = \int_D f(\Phi(s, \xi)) (\det J_\Phi)(s, \xi)\, d(s, \xi)$. -/
theorem integral_charDomain_eq {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_meas : MeasurableSet D)
    (hD_sub : D ⊆ charDomain hd U a)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : CoordinateSpace d → F) :
    ∫ x in charFlow hd U a '' D, f x =
      ∫ p in D, charFlowJac hd U a p • f (charFlow hd U a p) := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have ha2 : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) a U := by
    exact_mod_cast (ha : ContDiffOn ℝ (2 : ℕ∞) a U)
  let e := coordEquiv hd
  let E_D : Set (CoordinateSpace d) := e '' D
  have he_meas : MeasurableSet E_D :=
    e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hD_meas
  have himg : charFlow hd U a '' D = charFlowCoord hd U a '' E_D := by
    ext x
    simp only [E_D, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, ⟨p, hp, rfl⟩, charFlowCoord_toCoord hd U a p.1 p.2⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (charFlowCoord_toCoord hd U a p.1 p.2).symm⟩
  have hdiff : ∀ y ∈ E_D,
      HasFDerivWithinAt (charFlowCoord hd U a) (fderiv ℝ (charFlowCoord hd U a) y) E_D y := by
    rintro y ⟨p, hp, rfl⟩
    exact ((charFlowCoord_contDiffAt hU ha2 (hD_sub hp)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (charFlowCoord hd U a) E_D := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ h
    change charFlowCoord hd U a (toCoord hd p₁.1 p₁.2) =
      charFlowCoord hd U a (toCoord hd p₂.1 p₂.2) at h
    rw [charFlowCoord_toCoord, charFlowCoord_toCoord] at h
    exact congrArg e (injOn_charFlow hU ha1 hinc (hD_sub hp₁) (hD_sub hp₂) h)
  rw [himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume he_meas hdiff hinj]
  have hpre : e ⁻¹' E_D = D := e.injective.preimage_image D
  have h1 := (measurePreserving_coordEquiv hd).setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y ↦ |(fderiv ℝ (charFlowCoord hd U a) y).det| • f (charFlowCoord hd U a y)) E_D
  rw [hpre] at h1
  have hset : ∫ y in E_D, |(fderiv ℝ (charFlowCoord hd U a) y).det| • f (charFlowCoord hd U a y) =
      ∫ p in D, |charFlowJac hd U a p| • f (charFlow hd U a p) := by
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun hD_meas fun p _ ↦ ?_
    change |(fderiv ℝ (charFlowCoord hd U a) (toCoord hd p.1 p.2)).det| •
        f (charFlowCoord hd U a (toCoord hd p.1 p.2)) = _
    rw [← charFlowJac_def, charFlowCoord_toCoord]
  rw [hset]
  refine MeasureTheory.setIntegral_congr_fun hD_meas fun p hp ↦ ?_
  rw [abs_of_pos (charFlowJac_pos hU ha hinc (hD_sub hp))]

/-- Tube change-of-variables formula in iterated Fubini form over `(-ℓ, +∞) × ℝ^{d-1}`
(equation `(eq_change_var)` in Section 3.1). -/
theorem integral_image_omegaTube_eq {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ : ℝ}
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CoordinateSpace d → F}
    (hf_int : IntegrableOn f (charFlow hd U a '' omegaTube d ℓ)) :
    ∫ x in charFlow hd U a '' omegaTube d ℓ, f x =
      ∫ s in Ioi (-ℓ), ∫ ξ : CoordinateSpace (d - 1),
        charFlowJac hd U a (s, ξ) • f (charFlow hd U a (s, ξ)) := by
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have ha2 : ContDiffOn ℝ ((1 : ℕ∞) + 1 : ℕ∞) a U := by
    exact_mod_cast (ha : ContDiffOn ℝ (2 : ℕ∞) a U)
  have htube_meas : MeasurableSet (omegaTube d ℓ) := measurableSet_Ioi.prod MeasurableSet.univ
  have heq := integral_charDomain_eq hU ha hinc htube_meas hΩ f
  have hmp_inv : IntegrableOn (fun p ↦ charFlowJac hd U a p • f (charFlow hd U a p))
      (omegaTube d ℓ) := by
    let e := coordEquiv hd
    have hE_meas : MeasurableSet (e '' omegaTube d ℓ) :=
      e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr htube_meas
    have hdiff : ∀ y ∈ e '' omegaTube d ℓ,
        HasFDerivWithinAt (charFlowCoord hd U a) (fderiv ℝ (charFlowCoord hd U a) y)
          (e '' omegaTube d ℓ) y := by
      rintro y ⟨p, hp, rfl⟩
      exact ((charFlowCoord_contDiffAt hU ha2 (hΩ hp)).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn (charFlowCoord hd U a) (e '' omegaTube d ℓ) := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ h
      change charFlowCoord hd U a (toCoord hd p₁.1 p₁.2) =
        charFlowCoord hd U a (toCoord hd p₂.1 p₂.2) at h
      rw [charFlowCoord_toCoord, charFlowCoord_toCoord] at h
      exact congrArg e (injOn_charFlow hU ha1 hinc (hΩ hp₁) (hΩ hp₂) h)
    have himg : charFlowCoord hd U a '' (e '' omegaTube d ℓ) =
        charFlow hd U a '' omegaTube d ℓ := by
      ext x
      simp only [mem_image]
      constructor
      · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, (charFlowCoord_toCoord hd U a p.1 p.2).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨e p, ⟨p, hp, rfl⟩, charFlowCoord_toCoord hd U a p.1 p.2⟩
    rw [← himg] at hf_int
    have h_int_E := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hE_meas hdiff hinj f).mp hf_int
    have h_int_D := ((measurePreserving_coordEquiv hd).integrableOn_comp_preimage
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (s := e '' omegaTube d ℓ)).mpr h_int_E
    rw [e.injective.preimage_image] at h_int_D
    refine h_int_D.congr_fun (fun p hp ↦ ?_) htube_meas
    change |(fderiv ℝ (charFlowCoord hd U a) (toCoord hd p.1 p.2)).det| •
        f (charFlowCoord hd U a (toCoord hd p.1 p.2)) = _
    rw [← charFlowJac_def, charFlowCoord_toCoord, abs_of_pos (charFlowJac_pos hU ha hinc (hΩ hp))]
  rw [heq, omegaTube_def]
  exact (MeasureTheory.setIntegral_prod (fun p ↦ charFlowJac hd U a p • f (charFlow hd U a p))
    hmp_inv).trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      MeasureTheory.setIntegral_univ)

end LiouvilleAndChangeOfVars

end Papers.arxiv_2511_08774
