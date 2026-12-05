/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16678.CompleteElectrodeModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Frequency-Difference Inverse Problem and Block Jacobian Chain Rule

Formalization of Section 2.3 and the unit-disk Complete Electrode Model witnesses (Sections 2.2–2.3
and 5.2) of Alberti, Lazzaro, Morigi, Ratti, and Santacesaria, *Deep Unfolding Network for Nonlinear
Multi-Frequency Electrical Impedance Tomography* (`arXiv:2507.16678`,
`arxiv_submission.tex`) under standard Lean axioms.

## Main declarations

* `colLinComb`, `posConductivityCone`, `mem_posConductivityCone_of_mem_fracSet`: linear map from
  tissue-fraction column blocks to subdomain conductivities and open positive-conductivity cone.
* `cemDiffForwardMap`, `cemDiffForwardMapFlat`, `cemResidual`, `cemMeasModel`,
  `cemLeastSquaresObj`, `exists_isMinOn_cemLeastSquaresObj`: frequency-difference forward map
  $\Phi(F)$ (`\eqref{eq:Ftov}`, Section 2.3), perturbed measurement equation $y = \Phi(F^\dagger) +
  \eta$ (`\eqref{eq:IP}`), nonlinear least-squares objective (`\eqref{eq:LS}`), and existence of a
  constrained minimizer on $\Gamma$.
* `cemDiffForwardMapFDeriv`, `cemDiffForwardMapFlatFDeriv`, `cemDiffBlockJacobian`,
  `contDiffAt_cemDiffForwardMap`, `hasFDerivAt_cemDiffForwardMap`,
  `hasFDerivAt_cemDiffForwardMapFlat`, `hasFDerivAt_cemDiffForwardMap_block`,
  `cemDiffForwardMapFDeriv_pi_single`, `cemDiffForwardMapFDeriv_eq_sum_blocks`: $C^\infty$
  smoothness and Fréchet derivative of $\Phi(F)$, including partial block derivatives with respect
  to $f_j$.
* `forwardJacobianMatrix`, `cemDiffBlockJacobianMatrix`, `cemDiffBlockJacobianMatrix_eq`,
  `cemFullJacobianMatrix`: explicit matrix representations of $J_v(\sigma)$, block Jacobian
  $[J_\Phi(F)]_{ij} = \epsilon_{ji} J_v(\sigma_i) - \epsilon_{j0} J_v(\sigma_0)$, and full stacked
  Jacobian $J_\Phi(F) \in \mathbb{R}^{(M K) \times (T N)}$.
* `unitDisk2DOpen`, `diskElectrodes2`, `diskFEM2`, `diskConductivity0`, `diskCurrent0`,
  `diskVoltage0_ne_zero`, `diskSolution0_electrode_current_eq`, `diskForwardMap_contDiffAt`,
  `diskDiffForwardMap_contDiffAt`: concrete 2D unit-disk Complete Electrode Model witnesses.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`),
Section 2.2 (`\eqref{eq:Ftov}`) and Section 2.3 (`\eqref{eq:IP}`, `\eqref{eq:LS}`,
`\eqref{eq:gamma}`, lines 291–339).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2507_16678

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix

/-! ### 1. Frequency-Difference Forward Map `Φ(F)`, Least Squares, and Block Jacobian -/
section FrequencyDifference
/-- Continuous linear map `(Fin T → Fin N → ℝ) →L[ℝ] (Fin N → ℝ)` computing `F *ᵥ ε`. -/
def colLinComb {N T : ℕ} (ε : Fin T → ℝ) : (Fin T → Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ∑ j : Fin T, (ε j) • ContinuousLinearMap.proj j
@[simp, grind =] lemma colLinComb_apply_eq_mulVec {N T : ℕ} (ε : Fin T → ℝ)
    (F : Fin T → Fin N → ℝ) : colLinComb ε F = (matrixEquivCols N T).symm F *ᵥ ε := by
  ext n; simp [colLinComb, Matrix.mulVec, dotProduct, mul_comm]
lemma colLinComb_pi_single {N T : ℕ} (ε : Fin T → ℝ) (j : Fin T) (δf : Fin N → ℝ) :
    colLinComb ε (Pi.single j δf) = ε j • δf := by
  ext n; simp only [colLinComb, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_apply, Finset.sum_eq_single j] <;> simp_all

/-- Open cone of fraction vectors `F` inducing strictly positive conductivities at all frequencies.
-/
def posConductivityCone (N T M : ℕ) (E_mat : Matrix (Fin T) (Fin M) ℝ) (ε₀ : Fin T → ℝ) :
    Set (Fin T → Fin N → ℝ) :=
  {F | (∀ i n, 0 < ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i)) n) ∧
    ∀ n, 0 < ((matrixEquivCols N T).symm F *ᵥ ε₀) n}

lemma mem_posConductivityCone_of_mem_fracSet {N T M : ℕ} (hT : 0 < T)
    {E_mat : Matrix (Fin T) (Fin M) ℝ} {ε₀ : Fin T → ℝ}
    (hE : ∀ j i, 0 < E_mat j i) (hε₀ : ∀ j, 0 < ε₀ j)
    {F : Fin T → Fin N → ℝ} (hF : (matrixEquivCols N T).symm F ∈ fracSet N T) :
    F ∈ posConductivityCone N T M E_mat ε₀ := by
  have hT_ne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  refine ⟨fun i n ↦ ?_, fun n ↦ ?_⟩
  · exact ((Finset.lt_inf'_iff hT_ne).2 fun j _ ↦ hE j i).trans_le
      (mulVec_bounds_of_mem_fracSet hF (c₀ := Finset.univ.inf' hT_ne fun j ↦ E_mat j i)
        (c₁ := Finset.univ.sup' hT_ne fun j ↦ E_mat j i) (fun j ↦
          ⟨Finset.inf'_le (fun k ↦ E_mat k i) (Finset.mem_univ j),
           Finset.le_sup' (fun k ↦ E_mat k i) (Finset.mem_univ j)⟩) n).1
  · exact ((Finset.lt_inf'_iff hT_ne).2 fun j _ ↦ hε₀ j).trans_le
      (mulVec_bounds_of_mem_fracSet hF (c₀ := Finset.univ.inf' hT_ne ε₀)
        (c₁ := Finset.univ.sup' hT_ne ε₀) (fun j ↦
          ⟨Finset.inf'_le ε₀ (Finset.mem_univ j), Finset.le_sup' ε₀ (Finset.mem_univ j)⟩) n).1

section DiffMap
variable {d P N T M H : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (E : ElectrodeFamily (Ω : Set (EuclideanSpace ℝ (Fin d))) P)
  {part : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  (hpart : IsMeasurablePartition (Ω : Set (EuclideanSpace ℝ (Fin d))) part)
  (W : Submodule ℝ (W1p volume Ω 2)) (hW : IsClosed (W : Set (W1p volume Ω 2)))
  (z : Fin P → ℝ) (I : Fin H → Fin P → ℝ) (E_mat : Matrix (Fin T) (Fin M) ℝ) (ε₀ : Fin T → ℝ)

/-- **Frequency-difference forward map** `Φ(F)_i = v(F *ᵥ E_col i) - v(F *ᵥ ε₀)`
(`\eqref{eq:Ftov}`). -/
def cemDiffForwardMap (F : Fin T → Fin N → ℝ) (i : Fin M) : Fin H → zeroMeanSpace P :=
  cemForwardMap hd hΩ E hpart W hW z I ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i)) -
    cemForwardMap hd hΩ E hpart W hW z I ((matrixEquivCols N T).symm F *ᵥ ε₀)
@[simp, grind =] lemma cemDiffForwardMap_apply (F : Fin T → Fin N → ℝ) (i : Fin M) :
    cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F i =
      cemForwardMap hd hΩ E hpart W hW z I ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i)) -
        cemForwardMap hd hΩ E hpart W hW z I ((matrixEquivCols N T).symm F *ᵥ ε₀) := rfl
/-- Flattened frequency-difference forward map `Φ_flat(F) : ℝ^{T × N} → ℝ^{M × H × (P - 1)}`. -/
def cemDiffForwardMapFlat (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ) (i : Fin M) :
    Fin H → Fin (P - 1) → ℝ :=
  flattenElectrodeL P H hP (cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F i)
@[simp, grind =] lemma cemDiffForwardMapFlat_apply (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ)
    (i : Fin M) : cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP F i =
      flattenElectrodeL P H hP (cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F i) := rfl
/-- Perturbed frequency-difference measurement equation `y = Φ_flat(F†) + η` (`\eqref{eq:IP}`). -/
def cemMeasModel (hP : 1 ≤ P) (F_true : Fin T → Fin N → ℝ)
    (η : Fin M → Fin H → Fin (P - 1) → ℝ) : Fin M → Fin H → Fin (P - 1) → ℝ :=
  cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP F_true + η
@[simp, grind =] lemma cemMeasModel_apply (hP : 1 ≤ P) (F_true : Fin T → Fin N → ℝ)
    (η : Fin M → Fin H → Fin (P - 1) → ℝ) (i : Fin M) (h : Fin H) (p : Fin (P - 1)) :
    cemMeasModel hd hΩ E hpart W hW z I E_mat ε₀ hP F_true η i h p =
      cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP F_true i h p + η i h p := rfl
/-- Nonlinear least-squares residual `r(F) = Φ(F) - y` (`\eqref{eq:LS}`). -/
def cemResidual (F : Fin T → Fin N → ℝ) (y : Fin M → Fin H → zeroMeanSpace P) :
    Fin M → Fin H → zeroMeanSpace P := cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F - y
@[simp, grind =] lemma cemResidual_apply (F : Fin T → Fin N → ℝ)
    (y : Fin M → Fin H → zeroMeanSpace P) (i : Fin M) (h : Fin H) :
    cemResidual hd hΩ E hpart W hW z I E_mat ε₀ F y i h =
      cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F i h - y i h := rfl
/-- Flattened nonlinear least-squares objective `(1 / 2) * ‖Φ_flat(F) - y‖₂²` (`\eqref{eq:LS}`). -/
def cemLeastSquaresObj (hP : 1 ≤ P) (y : Fin M → Fin H → Fin (P - 1) → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin M, ∑ h : Fin H, ∑ p : Fin (P - 1),
    (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T F) i h p -
      y i h p) ^ 2
@[simp, grind =] lemma cemLeastSquaresObj_apply (hP : 1 ≤ P) (y : Fin M → Fin H → Fin (P - 1) → ℝ)
    (F : Matrix (Fin N) (Fin T) ℝ) :
    cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y F =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ h : Fin H, ∑ p : Fin (P - 1),
        (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T F) i h p -
          y i h p) ^ 2 := rfl
/-- Full Fréchet derivative `D Φ(F)` of `cemDiffForwardMap`. -/
def cemDiffForwardMapFDeriv (F : Fin T → Fin N → ℝ) :
    (Fin T → Fin N → ℝ) →L[ℝ] (Fin M → Fin H → zeroMeanSpace P) := ContinuousLinearMap.pi fun i ↦
  (cemForwardMapFDeriv hd hΩ E hpart W hW z I
      ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i))).comp (colLinComb (fun j ↦ E_mat j i)) -
    (cemForwardMapFDeriv hd hΩ E hpart W hW z I
      ((matrixEquivCols N T).symm F *ᵥ ε₀)).comp (colLinComb ε₀)
/-- Flattened Fréchet derivative `D Φ_flat(F)` of `cemDiffForwardMapFlat`. -/
def cemDiffForwardMapFlatFDeriv (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ) :
    (Fin T → Fin N → ℝ) →L[ℝ] (Fin M → Fin H → Fin (P - 1) → ℝ) := (ContinuousLinearMap.pi fun i ↦
  (flattenElectrodeL P H hP).comp (ContinuousLinearMap.proj i)).comp
    (cemDiffForwardMapFDeriv hd hΩ E hpart W hW z I E_mat ε₀ F)
/-- `(i, j)`-th block Jacobian operator `[J_Φ(F)]_{ij} = E_{ji} D v(σ_i) - ε_{j0} D v(σ_0)`. -/
def cemDiffBlockJacobian (F : Fin T → Fin N → ℝ) (i : Fin M) (j : Fin T) :
    (Fin N → ℝ) →L[ℝ] (Fin H → zeroMeanSpace P) :=
  E_mat j i • cemForwardMapFDeriv hd hΩ E hpart W hW z I
      ((matrixEquivCols N T).symm F *ᵥ (fun k ↦ E_mat k i)) -
    ε₀ j • cemForwardMapFDeriv hd hΩ E hpart W hW z I ((matrixEquivCols N T).symm F *ᵥ ε₀)
/-- **$C^\infty$ smoothness of `cemDiffForwardMap`** on `posConductivityCone`. -/
theorem contDiffAt_cemDiffForwardMap (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {F : Fin T → Fin N → ℝ} (hF : F ∈ posConductivityCone N T M E_mat ε₀) :
    ContDiffAt ℝ ∞ (cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀) F := by
  rw [contDiffAt_pi]; intro i; have h1 : ContDiffAt ℝ ∞ (cemForwardMap hd hΩ E hpart W hW z I)
      (colLinComb (fun j ↦ E_mat j i) F) := by
    rw [colLinComb_apply_eq_mulVec]
    exact contDiffAt_cemForwardMap hd hΩ E hpart W hW z I hP hconn hz (hF.1 i)
  have h2 : ContDiffAt ℝ ∞ (cemForwardMap hd hΩ E hpart W hW z I) (colLinComb ε₀ F) := by
    rw [colLinComb_apply_eq_mulVec]
    exact contDiffAt_cemForwardMap hd hΩ E hpart W hW z I hP hconn hz hF.2
  simpa only [cemDiffForwardMap, Function.comp_def, colLinComb_apply_eq_mulVec] using
    (h1.comp F (colLinComb (fun j ↦ E_mat j i)).contDiff.contDiffAt).sub
      (h2.comp F (colLinComb ε₀).contDiff.contDiffAt)
/-- **Existence of a constrained nonlinear least-squares minimizer (`\eqref{eq:LS}`)** on the
compact fraction simplex product `fracSet N T` whenever the tissue spectra are strictly positive. -/
theorem exists_isMinOn_cemLeastSquaresObj (hP : 1 ≤ P) (hT : 0 < T)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) (hE : ∀ j i, 0 < E_mat j i) (hε₀ : ∀ j, 0 < ε₀ j)
    (y : Fin M → Fin H → Fin (P - 1) → ℝ) :
    ∃ FStar ∈ fracSet N T,
      IsMinOn (cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y) (fracSet N T) FStar := by
  refine (isCompact_fracSet N T).exists_isMinOn (fracSet_nonempty N hT) ?_
  intro F hF
  have hcone : matrixEquivCols N T F ∈ posConductivityCone N T M E_mat ε₀ :=
    mem_posConductivityCone_of_mem_fracSet hT hE hε₀ (by simpa using hF)
  have hlin : Continuous (matrixEquivCols N T : Matrix (Fin N) (Fin T) ℝ → Fin T → Fin N → ℝ) :=
    continuous_pi fun j ↦ continuous_pi fun n ↦ continuous_id.matrix_elem n j
  have hdiff_cont : ContinuousAt
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦
        cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (matrixEquivCols N T G)) F :=
    (contDiffAt_cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz
      hcone).continuousAt.comp hlin.continuousAt
  have hflat_cont : ∀ (i : Fin M) (h : Fin H) (p : Fin (P - 1)), ContinuousAt
      (fun G : Matrix (Fin N) (Fin T) ℝ ↦
        cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP (matrixEquivCols N T G) i h p)
      F := fun i h p ↦ by
    have hi : ContinuousAt
        (fun G : Matrix (Fin N) (Fin T) ℝ ↦
          cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (matrixEquivCols N T G) i) F :=
      (continuous_apply i).continuousAt.comp hdiff_cont
    have hfl : ContinuousAt
        (fun G : Matrix (Fin N) (Fin T) ℝ ↦
          flattenElectrodeL P H hP
            (cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (matrixEquivCols N T G) i)) F :=
      (flattenElectrodeL P H hP).continuous.continuousAt.comp hi
    exact (continuous_apply p).continuousAt.comp ((continuous_apply h).continuousAt.comp hfl)
  have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) {g : ι → Matrix (Fin N) (Fin T) ℝ → ℝ},
      (∀ i ∈ s, ContinuousAt (g i) F) → ContinuousAt (fun G ↦ ∑ i ∈ s, g i G) F := by
    intro ι _ s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hobj_cont : ContinuousAt
      (cemLeastSquaresObj hd hΩ E hpart W hW z I E_mat ε₀ hP y) F := by
    unfold cemLeastSquaresObj
    refine continuousAt_const.mul (hsum _ fun i _ ↦
      hsum _ fun h _ ↦ hsum _ fun p _ ↦ ?_)
    exact ((hflat_cont i h p).sub continuousAt_const).pow 2
  exact hobj_cont.continuousWithinAt
/-- **Fréchet differentiability of `cemDiffForwardMap`** on `posConductivityCone`. -/
theorem hasFDerivAt_cemDiffForwardMap (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {F : Fin T → Fin N → ℝ} (hF : F ∈ posConductivityCone N T M E_mat ε₀) :
    HasFDerivAt (cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀)
      (cemDiffForwardMapFDeriv hd hΩ E hpart W hW z I E_mat ε₀ F) F := by
  change HasFDerivAt (fun F' i ↦ cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F' i)
    (ContinuousLinearMap.pi fun i ↦
      (cemForwardMapFDeriv hd hΩ E hpart W hW z I
        ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i))).comp (colLinComb fun j ↦ E_mat j i) -
        (cemForwardMapFDeriv hd hΩ E hpart W hW z I
          ((matrixEquivCols N T).symm F *ᵥ ε₀)).comp (colLinComb ε₀)) F
  rw [hasFDerivAt_pi]; intro i; have h1 : HasFDerivAt (cemForwardMap hd hΩ E hpart W hW z I)
      (cemForwardMapFDeriv hd hΩ E hpart W hW z I
        ((matrixEquivCols N T).symm F *ᵥ (fun j ↦ E_mat j i)))
      (colLinComb (fun j ↦ E_mat j i) F) := by
    rw [colLinComb_apply_eq_mulVec]
    exact hasFDerivAt_cemForwardMap hd hΩ E hpart W hW z I hP hconn hz (hF.1 i)
  have h2 : HasFDerivAt (cemForwardMap hd hΩ E hpart W hW z I)
      (cemForwardMapFDeriv hd hΩ E hpart W hW z I ((matrixEquivCols N T).symm F *ᵥ ε₀))
      (colLinComb ε₀ F) := by
    rw [colLinComb_apply_eq_mulVec]
    exact hasFDerivAt_cemForwardMap hd hΩ E hpart W hW z I hP hconn hz hF.2
  have heq : (fun F' ↦ cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ F' i) =
      (cemForwardMap hd hΩ E hpart W hW z I ∘ (colLinComb fun j ↦ E_mat j i)) -
        (cemForwardMap hd hΩ E hpart W hW z I ∘ colLinComb ε₀) :=
    funext fun F' ↦ by simp [cemDiffForwardMap]
  rw [heq]; exact (h1.comp F (colLinComb (fun j ↦ E_mat j i)).hasFDerivAt).sub
    (h2.comp F (colLinComb ε₀).hasFDerivAt)
/-- **Fréchet differentiability of `cemDiffForwardMapFlat`** on `posConductivityCone`. -/
theorem hasFDerivAt_cemDiffForwardMapFlat (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {F : Fin T → Fin N → ℝ} (hF : F ∈ posConductivityCone N T M E_mat ε₀) :
    HasFDerivAt (cemDiffForwardMapFlat hd hΩ E hpart W hW z I E_mat ε₀ hP)
      (cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP F) F := by
  change HasFDerivAt ((ContinuousLinearMap.pi fun i ↦
      (flattenElectrodeL P H hP).comp (ContinuousLinearMap.proj i)) ∘
      cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀) _ F
  exact (ContinuousLinearMap.pi fun i ↦
    (flattenElectrodeL P H hP).comp (ContinuousLinearMap.proj i)).hasFDerivAt.comp F
    (hasFDerivAt_cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hF)
/-- **Partial Fréchet derivative wrt column block `f_j`** (`\eqref{eq:Ftov}` chain rule). -/
theorem hasFDerivAt_cemDiffForwardMap_block (hP : 1 ≤ P)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hz : ∀ p, 0 < z p) {F : Fin T → Fin N → ℝ} (hF : F ∈ posConductivityCone N T M E_mat ε₀)
    (i : Fin M) (j : Fin T) :
    HasFDerivAt (fun f_j : Fin N → ℝ ↦
        cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ (Function.update F j f_j) i)
      (cemDiffBlockJacobian hd hΩ E hpart W hW z I E_mat ε₀ F i j) (F j) := by
  have hPhi := (ContinuousLinearMap.proj i).hasFDerivAt.comp F
    (hasFDerivAt_cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ hP hconn hz hF)
  have hPhi' : HasFDerivAt (fun τ ↦ cemDiffForwardMap hd hΩ E hpart W hW z I E_mat ε₀ τ i)
      ((ContinuousLinearMap.proj i).comp
        (cemDiffForwardMapFDeriv hd hΩ E hpart W hW z I E_mat ε₀ F))
      (Function.update F j (F j)) := by rwa [Function.update_eq_self j F]
  refine (hPhi'.comp (F j) (hasFDerivAt_update F (F j))).congr_fderiv (ContinuousLinearMap.ext
    fun δf ↦ ?_)
  have hpi : (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ (Fin N → ℝ)))) δf =
      Pi.single (M := fun _ : Fin T ↦ Fin N → ℝ) j δf := by
    ext k n; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    by_cases hk : k = j <;> simp [hk]
  change ((ContinuousLinearMap.proj i).comp
      (cemDiffForwardMapFDeriv hd hΩ E hpart W hW z I E_mat ε₀ F))
    ((ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ (Fin N → ℝ)))) δf) = _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hpi]
  simp only [cemDiffForwardMapFDeriv, cemDiffBlockJacobian, ContinuousLinearMap.pi_apply,
    sub_apply, ContinuousLinearMap.comp_apply, colLinComb_pi_single, map_smul, smul_apply]
/-- **Block Jacobian evaluation**: restricting `D Φ(F)` to block `j` yields
`E_{ji} D v(F *ᵥ E_col i) - ε_{j0} D v(F *ᵥ ε₀)`. -/
theorem cemDiffForwardMapFDeriv_pi_single (F : Fin T → Fin N → ℝ) (i : Fin M) (j : Fin T)
    (δf : Fin N → ℝ) :
    cemDiffForwardMapFDeriv hd hΩ E hpart W hW z I E_mat ε₀ F (Pi.single j δf) i =
      cemDiffBlockJacobian hd hΩ E hpart W hW z I E_mat ε₀ F i j δf := by
  simp only [cemDiffForwardMapFDeriv, cemDiffBlockJacobian, ContinuousLinearMap.pi_apply,
    sub_apply, ContinuousLinearMap.comp_apply, colLinComb_pi_single, map_smul, smul_apply]
/-- **Block sum decomposition** of `D Φ(F)` over tissue column blocks `j : Fin T`. -/
theorem cemDiffForwardMapFDeriv_eq_sum_blocks (F δF : Fin T → Fin N → ℝ) (i : Fin M) :
    cemDiffForwardMapFDeriv hd hΩ E hpart W hW z I E_mat ε₀ F δF i =
      ∑ j : Fin T, cemDiffBlockJacobian hd hΩ E hpart W hW z I E_mat ε₀ F i j (δF j) := by
  have hdecomp : δF = ∑ j : Fin T, Pi.single j (δF j) := by
    ext k n; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k] <;> simp_all
  conv_lhs => rw [hdecomp]; simp only [map_sum, Finset.sum_apply, cemDiffForwardMapFDeriv_pi_single]
/-- Standard matrix representation `ℝ^{H(P-1) × N}` of `L : ℝ^N →L[ℝ] (Fin H → Fin (P - 1) → ℝ)`.
-/
def forwardJacobianMatrix {N H P : ℕ} (L : (Fin N → ℝ) →L[ℝ] (Fin H → Fin (P - 1) → ℝ)) :
    Matrix (Fin (H * (P - 1))) (Fin N) ℝ :=
  Matrix.of fun r n ↦ L (Pi.single n 1) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
lemma forwardJacobianMatrix_mulVec {N H P : ℕ}
    (L : (Fin N → ℝ) →L[ℝ] (Fin H → Fin (P - 1) → ℝ)) (δσ : Fin N → ℝ) (r : Fin (H * (P - 1))) :
    (forwardJacobianMatrix L *ᵥ δσ) r =
      L δσ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := by
  have hdecomp : δσ = ∑ n : Fin N, δσ n • Pi.single n (1 : ℝ) := by
    ext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  conv_rhs => rw [hdecomp]
  simp only [forwardJacobianMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
/-- `(i, j)`-th block matrix `[J_Φ(F)]_{ij} ∈ ℝ^{H(P-1) × N}` of `J_Φ(F)`. -/
def cemDiffBlockJacobianMatrix (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ) (i : Fin M) (j : Fin T) :
    Matrix (Fin (H * (P - 1))) (Fin N) ℝ :=
  Matrix.of fun r n ↦ cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP F
    (Pi.single j (Pi.single n 1)) i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
@[simp, grind =] lemma cemDiffBlockJacobianMatrix_apply (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ)
    (i : Fin M) (j : Fin T) (r : Fin (H * (P - 1))) (n : Fin N) :
    cemDiffBlockJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP F i j r n =
      cemDiffForwardMapFlatFDeriv hd hΩ E hpart W hW z I E_mat ε₀ hP F
        (Pi.single j (Pi.single n 1)) i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := rfl
/-- **Block Jacobian matrix identity** (Section 2.3):
`[J_Φ(F)]_{ij} = E_{ji} J_v(F *ᵥ E_col i) - ε_{j0} J_v(F *ᵥ ε₀)`. -/
theorem cemDiffBlockJacobianMatrix_eq (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ) (i : Fin M)
    (j : Fin T) : cemDiffBlockJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP F i j =
      E_mat j i • forwardJacobianMatrix (cemForwardMapFlatFDeriv hd hΩ E hpart W hW z I hP
          ((matrixEquivCols N T).symm F *ᵥ (fun k ↦ E_mat k i))) -
        ε₀ j • forwardJacobianMatrix (cemForwardMapFlatFDeriv hd hΩ E hpart W hW z I hP
          ((matrixEquivCols N T).symm F *ᵥ ε₀)) := by
  ext r n; simp only [cemDiffBlockJacobianMatrix, forwardJacobianMatrix,
    cemDiffForwardMapFlatFDeriv, cemForwardMapFlatFDeriv_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, flattenElectrodeL_apply, cemDiffForwardMapFDeriv_pi_single,
    cemDiffBlockJacobian, sub_apply, smul_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
/-- Full stacked Jacobian matrix `J_Φ(F) ∈ ℝ^{(M * (H * (P - 1))) × (T * N)}` assembling the
`(i, j)` blocks `cemDiffBlockJacobianMatrix`. -/
def cemFullJacobianMatrix (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ) :
    Matrix (Fin (M * (H * (P - 1)))) (Fin (T * N)) ℝ :=
  Matrix.of fun row col ↦
    let ir := finProdFinEquiv.symm row
    let jc := finProdFinEquiv.symm col
    cemDiffBlockJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP F ir.1 jc.1 ir.2 jc.2
@[simp, grind =] lemma cemFullJacobianMatrix_apply (hP : 1 ≤ P) (F : Fin T → Fin N → ℝ)
    (i : Fin M) (r : Fin (H * (P - 1))) (j : Fin T) (n : Fin N) :
    cemFullJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP F
        (finProdFinEquiv (i, r)) (finProdFinEquiv (j, n)) =
      cemDiffBlockJacobianMatrix hd hΩ E hpart W hW z I E_mat ε₀ hP F i j r n := by
  simp only [cemFullJacobianMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
end DiffMap
end FrequencyDifference

/-! ### 2. Concrete 2D Unit-Disk Witness -/
section UnitDiskWitness
/-- Open 2D unit disk `B(0, 1) ⊆ ℝ²` packaged as an `Opens`. -/
def unitDisk2DOpen : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨unitDisk2D, Metric.isOpen_ball⟩
lemma unitDisk2DOpen_eq :
    unitDisk2DOpen = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ :=
  Opens.ext unitDisk2D_def
lemma isBoundedLipschitzDomain_unitDisk2D :
    IsBoundedLipschitzDomain (unitDisk2DOpen : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain
lemma isPreconnected_unitDisk2D :
    IsPreconnected (unitDisk2DOpen : Set (EuclideanSpace ℝ (Fin 2))) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
lemma volume_unitDisk2D_lt_top : volume unitDisk2D < ⊤ := measure_ball_lt_top
/-- Two antipodal open-ball boundary electrodes on `∂unitDisk2D`. -/
def diskElectrodes2 : ElectrodeFamily (unitDisk2DOpen : Set (EuclideanSpace ℝ (Fin 2))) 2 where
  ambOpen
    | 0 => Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) (1 / 2)
    | 1 => Metric.ball (-(EuclideanSpace.single 0 (1 : ℝ))) (1 / 2)
  isOpen_amb p := by fin_cases p <;> exact Metric.isOpen_ball
  nonempty_inter p := by
    have hfr : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → e ∈ frontier unitDisk2D := fun e he ↦ by
      rw [unitDisk2D_def, frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact he
    fin_cases p
    · exact ⟨_, Metric.mem_ball_self (by norm_num), hfr _ (by simp)⟩
    · exact ⟨_, Metric.mem_ball_self (by norm_num), hfr _ (by simp)⟩
  pairwise_disjoint p q hpq := by
    have hdisj : Disjoint (Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 2))
        (Metric.ball (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) (1 / 2)) := by
      rw [Set.disjoint_left]; intro x hx0 hx1
      have hdist : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) < 1 :=
        (dist_triangle _ x _).trans_lt
          (by linarith [Metric.mem_ball'.mp hx0, Metric.mem_ball.mp hx1])
      have heq : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (-(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg zero_le_two]
        simp
      linarith
    fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim |
      exact hdisj.mono Set.inter_subset_left Set.inter_subset_left |
      exact hdisj.symm.mono Set.inter_subset_left Set.inter_subset_left
/-- Coordinate function `x₀` in `W^{1,2}(unitDisk2DOpen)`. -/
def diskCoord0 : W1p volume unitDisk2DOpen 2 := unitDisk2DOpen_eq ▸ coordW1pBall 1 0
/-- Two-dimensional finite element subspace `span {1, x₀} ⊆ W^{1,2}(unitDisk2D)`. -/
def diskFEM2 : Submodule ℝ (W1p volume unitDisk2DOpen 2) :=
  Submodule.span ℝ {constW1p volume_unitDisk2D_lt_top 1, diskCoord0}
instance finiteDimensional_diskFEM2 : FiniteDimensional ℝ diskFEM2 :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
lemma isClosed_diskFEM2 : IsClosed (diskFEM2 : Set (W1p volume unitDisk2DOpen 2)) :=
  diskFEM2.isClosed_of_finiteDimensional
lemma const_one_mem_diskFEM2 :
    constW1p (Ω := unitDisk2DOpen) volume_unitDisk2D_lt_top 1 ∈ diskFEM2 :=
  Submodule.subset_span (Set.mem_insert _ _)
/-- Concrete piecewise conductivity `σ₀` on `halfDiskPart` from `Overlap` at `ω₁ = 5 kHz`. -/
def diskConductivity0 : Fin 2 → ℝ :=
  volumeFractionMat halfDiskPart halfDiskSubpart *ᵥ fun j ↦ overlapSpectraMatrix j 0
lemma diskConductivity0_pos (n : Fin 2) : 0 < diskConductivity0 n := by
  have hbound : ∀ j : Fin 3, (0.043 : ℝ) ≤ overlapSpectraMatrix j 0 ∧
      overlapSpectraMatrix j 0 ≤ 0.13 := fun j ↦ by
    fin_cases j <;> norm_num [overlapSpectraMatrix_def]
  exact lt_of_lt_of_le (by norm_num)
    (mulVec_bounds_of_mem_fracSet volumeFractionMat_halfDisk_mem_fracSet hbound n).1
/-- Nonzero zero-mean boundary current pattern `I₀ = ![1, -1]` across 2 electrodes. -/
def diskCurrent0 : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, -1]
lemma diskCurrent0_sum_zero (h : Fin 1) : ∑ p : Fin 2, diskCurrent0 h p = 0 := by
  fin_cases h; simp [diskCurrent0, Fin.sum_univ_two]
lemma diskCurrent0_ne_zero : diskCurrent0 0 ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [diskCurrent0] at h0
/-- **Unit-disk non-vacuity witness 1**: `cemForwardMap` produces a nonzero voltage `U_h ≠ 0`. -/
theorem diskVoltage0_ne_zero {z : Fin 2 → ℝ} (hz : ∀ p, 0 < z p) :
    cemForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
      isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
      diskConductivity0 0 ≠ 0 := by
  obtain ⟨c₀, hc₀, hlb, heq⟩ := cemForwardMap_eq_cemGalerkinVoltage zero_lt_two
    isBoundedLipschitzDomain_unitDisk2D diskElectrodes2 isMeasurablePartition_halfDiskPart
    diskFEM2 isClosed_diskFEM2 z diskCurrent0 (by omega) isPreconnected_unitDisk2D hz
    diskConductivity0_pos 0
  rw [heq]; exact cemGalerkinVoltage_ne_zero zero_lt_two isBoundedLipschitzDomain_unitDisk2D
    diskElectrodes2 (by omega) isPreconnected_unitDisk2D isClosed_diskFEM2 _ hz hc₀ hlb
    (diskCurrent0_sum_zero 0) diskCurrent0_ne_zero const_one_mem_diskFEM2
/-- **Unit-disk non-vacuity witness 2**: exact electrode current conservation. -/
theorem diskSolution0_electrode_current_eq {z : Fin 2 → ℝ} (hz : ∀ p, 0 < z p) :
    ∃ (c₀ : ℝ) (hc₀ : 0 < c₀)
      (hlb : ∀ᵐ x ∂volume.restrict (unitDisk2DOpen : Set (EuclideanSpace ℝ (Fin 2))),
        c₀ ≤ piecewiseConductivity halfDiskPart diskConductivity0 x),
      let sol := (cemGalerkinSolution zero_lt_two isBoundedLipschitzDomain_unitDisk2D
        diskElectrodes2 (by omega) isPreconnected_unitDisk2D isClosed_diskFEM2
        (memLp_top_piecewiseConductivity isMeasurablePartition_halfDiskPart diskConductivity0)
        hz hc₀ hlb (diskCurrent0 0)).1
      ∀ p : Fin 2, (z p)⁻¹ * ∫ x in diskElectrodes2.set p, (sol.snd.1 p -
        (partialBoundaryTraceL zero_lt_two isBoundedLipschitzDomain_unitDisk2D
          (diskElectrodes2.set p) sol.fst : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ∂euclideanSurfaceMeasure (unitDisk2DOpen : Set (EuclideanSpace ℝ (Fin 2))) =
        diskCurrent0 0 p := by
  obtain ⟨c₀, hc₀, hlb⟩ :=
    piecewiseConductivity_ae_lower_bound isMeasurablePartition_halfDiskPart diskConductivity0_pos
  exact ⟨c₀, hc₀, hlb, cemGalerkinSolution_electrode_current_eq zero_lt_two
    isBoundedLipschitzDomain_unitDisk2D diskElectrodes2 (by omega) isPreconnected_unitDisk2D
    isClosed_diskFEM2 _ hz hc₀ hlb (diskCurrent0_sum_zero 0) const_one_mem_diskFEM2⟩
/-- **Unit-disk non-vacuity witness 3**: $C^\infty$ smoothness of `cemForwardMap`. -/
theorem diskForwardMap_contDiffAt {z : Fin 2 → ℝ} (hz : ∀ p, 0 < z p) :
    ContDiffAt ℝ ∞ (cemForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
      isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0)
      diskConductivity0 :=
  contDiffAt_cemForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
    isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0 (by omega)
    isPreconnected_unitDisk2D hz diskConductivity0_pos
/-- **Unit-disk non-vacuity witness 4**: $C^\infty$ smoothness of `cemDiffForwardMap` at
`volumeFractionMat halfDiskPart halfDiskSubpart` with `overlapSpectraMatrix`. -/
theorem diskDiffForwardMap_contDiffAt {z : Fin 2 → ℝ} (hz : ∀ p, 0 < z p) :
    ContDiffAt ℝ ∞
      (cemDiffForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
        isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
        overlapSpectraMatrix overlapRefSpectrum)
      (matrixEquivCols 2 3 (volumeFractionMat halfDiskPart halfDiskSubpart)) :=
  contDiffAt_cemDiffForwardMap zero_lt_two isBoundedLipschitzDomain_unitDisk2D diskElectrodes2
    isMeasurablePartition_halfDiskPart diskFEM2 isClosed_diskFEM2 z diskCurrent0
    overlapSpectraMatrix overlapRefSpectrum (by omega) isPreconnected_unitDisk2D hz
    (mem_posConductivityCone_of_mem_fracSet (by omega) overlapSpectraMatrix_pos
      overlapRefSpectrum_pos volumeFractionMat_halfDisk_mem_fracSet)
end UnitDiskWitness
end Papers.arxiv_2507_16678
