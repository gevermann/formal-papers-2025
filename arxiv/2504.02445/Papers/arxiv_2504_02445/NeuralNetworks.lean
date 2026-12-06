module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Probst, Cornelia Schneider,
   "Improved universal approximation with neural networks studied via affine-invariant subspaces
   of $L_2(\mathbb{R}^n)$", arXiv:2504.02445 (v1), https://arxiv.org/abs/2504.02445v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2504_02445.MeasureTheory
public import Papers.arxiv_2504_02445.WienerTauberianL2
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Affine-Invariant Subspaces of $L_2(\mathbb{R}^n)$ and Neural Network Universal Approximation

This module formalizes under standard Lean axioms the classification of closed affine-invariant
subspaces of $L_2(\mathbb{R}^n)$ across all dimensions $n \in \mathbb{N}$ and its universal
approximation consequences for one-hidden-layer neural networks in $L_2(\mathbb{R})$ from Samuel
Probst and Cornelia Schneider, *"Improved universal approximation with neural networks studied via
affine-invariant subspaces of $L_2(\mathbb{R}^n)$"* (`arXiv:2504.02445v1`).

## Main declarations

* `Papers.arxiv_2504_02445.compAffineL2` and `Papers.arxiv_2504_02445.compAffineL2Complex`:
  continuous linear equivalences on real and complex $L_2(\mathbb{R}^n)$ acting almost everywhere by
  precomposition $f \mapsto f \circ A$ with an invertible affine map $A$ on $\mathbb{R}^n$.
* `Papers.arxiv_2504_02445.affineEquivOfMatrixTrans` and
  `Papers.arxiv_2504_02445.exists_matrix_trans_eq_affineEquiv`: explicit parameterization
  $x \mapsto M x + v$ ($M \in \mathrm{GL}(n, \mathbb{R})$, $v \in \mathbb{R}^n$) of all invertible
  affine maps on $\mathbb{R}^n$.
* `Papers.arxiv_2504_02445.IsAffineInvariant` and
  `Papers.arxiv_2504_02445.IsAffineInvariantComplex`: invariance of real and complex subspaces of
  $L_2(\mathbb{R}^n)$ under invertible affine precompositions, with matrix-translation equivalence,
  translation invariance, and preservation under `Submodule.topologicalClosure`.
* `Papers.arxiv_2504_02445.affineInvariant_eq_top_or_bot` and
  `Papers.arxiv_2504_02445.affineInvariantComplex_eq_top_or_bot`: every closed affine-invariant
  subspace of $L_2(\mathbb{R}^n)$ is either $L_2(\mathbb{R}^n)$ or $\{0\}$.
* `Papers.arxiv_2504_02445.l2EuclidOneEquivReal`: canonical measure-preserving linear isometric
  equivalence between $L_2(\mathbb{R}^1)$ (`EuclideanSpace ℝ (Fin 1)`) and $L_2(\mathbb{R})$.
* `Papers.arxiv_2504_02445.affineAtom1D`, `Papers.arxiv_2504_02445.neuralNetSet`, and
  `Papers.arxiv_2504_02445.neuralNetSubmodule`: one-dimensional affine neurons
  $x \mapsto f(\alpha x - \theta)$ ($\alpha \neq 0$) and the set/submodule $N_f$ of one-hidden-layer
  neural networks in $L_2(\mathbb{R})$.
* `Papers.arxiv_2504_02445.dense_neuralNetSet`,
  `Papers.arxiv_2504_02445.topologicalClosure_neuralNetSubmodule_eq_top`, and
  `Papers.arxiv_2504_02445.exists_neuralNet_approx`: universal approximation in $L_2(\mathbb{R})$
  for any nonzero activation function $f \in L_2(\mathbb{R}) \setminus \{0\}$.
* `Papers.arxiv_2504_02445.generalNeuralNetSubmodule`,
  `Papers.arxiv_2504_02445.dense_generalNeuralNetSubmodule_of_exists_ne_zero`,
  `Papers.arxiv_2504_02445.relu`, `Papers.arxiv_2504_02445.reluHat`, and
  `Papers.arxiv_2504_02445.dense_generalNeuralNetSubmodule_relu`: extension to
  non-$L_2(\mathbb{R})$ activations and density in $L_2(\mathbb{R})$ of square-integrable
  $\mathrm{ReLU}$ neural networks via the hat function.
* `Papers.arxiv_2504_02445.exists_activation_dense_neuralNetSet_not_dense_translations`,
  `Papers.arxiv_2504_02445.not_dense_neuralNetSet_zero`, and
  `Papers.arxiv_2504_02445.not_isAffineInvariant_zeroFourierSubspace_ball`: concrete non-vacuity
  and hypothesis-sharpness witnesses.

## Source correspondence

* Section 1, Theorem 1 (`main.tex:142-149`) and Section 3 proof (`main.tex:368-374`):
  `neuralNetSet`, `neuralNetSet_eq_pos_width`, `mem_neuralNetSet_toLp_iff`,
  `neuralNetSubmodule`, `dense_neuralNetSet`, `topologicalClosure_neuralNetSubmodule_eq_top`, and
  `exists_neuralNet_approx`.
* Section 1, affine-invariant subspace definition (line 150) and Section 2 note (line 189):
  `compAffineL2`, `affineEquivOfMatrixTrans`, `exists_matrix_trans_eq_affineEquiv`,
  `IsAffineInvariant`, `isAffineInvariant_iff_matrix_trans`,
  `IsAffineInvariant.isTranslationInvariant`, and `IsAffineInvariant.topologicalClosure`.
* Section 1, Theorem 2 (`main.tex:152-154`) and Section 2 proof (`main.tex:340-358`):
  `affineInvariant_eq_top_or_bot` and `affineInvariantComplex_eq_top_or_bot`.
* Section 3, Remark 1 (lines 377–390): `generalNeuralNetSubmodule`,
  `coe_generalNeuralNetSubmodule_eq_neuralNetSet`,
  `dense_generalNeuralNetSubmodule_of_exists_ne_zero`,
  `dense_generalNeuralNetSubmodule_of_exists_closure_ne_zero`, `relu`, `not_memLp_relu_two`,
  `reluHat`, `reluHat_eq_piecewise`, `memLp_reluHat_two`, `toLp_reluHat_ne_zero`,
  `toLp_reluHat_mem_generalNeuralNetSubmodule_relu`, `dense_generalNeuralNetSubmodule_relu`, and
  `topologicalClosure_generalNeuralNetSubmodule_relu_eq_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace Papers.arxiv_2504_02445

/-! ### 1. Invertible Affine Precomposition and Affine-Invariant Subspaces on $L_2(\mathbb{R}^n)$ -/

private lemma affineEquiv_eq_linear_add_apply_zero {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    A x = A.linear x + A 0 := by
  have h := A.map_vadd 0 x
  simpa only [vadd_eq_add, add_zero] using h

private lemma quasiMeasurePreserving_cle {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    QuasiMeasurePreserving L
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  QuasiMeasurePreserving.of_map_le_smul L.continuous.measurable
    (Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin n))) L.toLinearEquiv.isUnit_det'.ne_zero).le

private lemma quasiMeasurePreserving_affineEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    QuasiMeasurePreserving A
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have heq : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      (fun y ↦ y + A 0) ∘ A.linear.toContinuousLinearEquiv :=
    funext (affineEquiv_eq_linear_add_apply_zero A)
  rw [heq]
  exact (measurePreserving_add_right volume (A 0)).quasiMeasurePreserving.comp
    (quasiMeasurePreserving_cle A.linear.toContinuousLinearEquiv)

/-- Continuous $\mathbb{R}$-linear equivalence on real $L_2(\mathbb{R}^n)$ given almost everywhere
by precomposition $f \mapsto f \circ A$ with an invertible affine map $A$ on $\mathbb{R}^n$. -/
def compAffineL2 {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (translateL2 (-A 0)).toContinuousLinearEquiv.trans
    (compCLEReal A.linear.toContinuousLinearEquiv)

/-- Unfolding identity for `compAffineL2`. -/
theorem compAffineL2_def {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    compAffineL2 A =
      (translateL2 (-A 0)).toContinuousLinearEquiv.trans
        (compCLEReal A.linear.toContinuousLinearEquiv) := by rfl

/-- Continuous $\mathbb{C}$-linear equivalence on complex $L_2(\mathbb{R}^n)$ given almost
everywhere by precomposition $f \mapsto f \circ A$ with an invertible affine map $A$ on
$\mathbb{R}^n$. -/
def compAffineL2Complex {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (translateL2Complex (-A 0)).toContinuousLinearEquiv.trans
    (compCLEComplex A.linear.toContinuousLinearEquiv)

/-- Unfolding identity for `compAffineL2Complex`. -/
theorem compAffineL2Complex_def {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    compAffineL2Complex A =
      (translateL2Complex (-A 0)).toContinuousLinearEquiv.trans
        (compCLEComplex A.linear.toContinuousLinearEquiv) := by rfl

/-- Pointwise almost-everywhere coercion formula for `compAffineL2`: it acts as precomposition
$x \mapsto f(A(x))$. -/
theorem coeFn_compAffineL2 {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(compAffineL2 A f) =ᵐ[volume] ⇑f ∘ A := by
  rw [compAffineL2_def, ContinuousLinearEquiv.trans_apply]
  have hqmp := quasiMeasurePreserving_cle A.linear.toContinuousLinearEquiv
  filter_upwards [coeFn_compCLEReal A.linear.toContinuousLinearEquiv
      ((translateL2 (-A 0)).toContinuousLinearEquiv f),
    hqmp.ae_eq_comp (coeFn_translateL2 (-A 0) f)] with x h₁ h₂
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h₁ h₂ ⊢
  rw [h₁, h₂, sub_neg_eq_add]
  change f (A.linear x + A 0) = f (A x)
  rw [← affineEquiv_eq_linear_add_apply_zero A x]

/-- Pointwise almost-everywhere coercion formula for `compAffineL2Complex`: it acts as
precomposition $x \mapsto f(A(x))$. -/
theorem coeFn_compAffineL2Complex {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(compAffineL2Complex A f) =ᵐ[volume] ⇑f ∘ A := by
  rw [compAffineL2Complex_def, ContinuousLinearEquiv.trans_apply]
  have hqmp := quasiMeasurePreserving_cle A.linear.toContinuousLinearEquiv
  filter_upwards [coeFn_compCLEComplex A.linear.toContinuousLinearEquiv
      ((translateL2Complex (-A 0)).toContinuousLinearEquiv f),
    hqmp.ae_eq_comp (coeFn_translateL2Complex (-A 0) f)] with x h₁ h₂
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h₁ h₂ ⊢
  rw [h₁, h₂, sub_neg_eq_add]
  change f (A.linear x + A 0) = f (A x)
  rw [← affineEquiv_eq_linear_add_apply_zero A x]

/-- Precomposition with the identity affine equivalence on real $L_2(\mathbb{R}^n)$ is the
identity. -/
@[simp, grind =]
theorem compAffineL2_refl {n : ℕ}
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compAffineL2 (AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_compAffineL2 (AffineEquiv.refl ℝ _) f] with x hx
  exact hx

/-- Contravariance of `compAffineL2` under composition of affine equivalences. -/
theorem compAffineL2_trans {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compAffineL2 (A.trans B) f = compAffineL2 A (compAffineL2 B f) := by
  have hqmp := quasiMeasurePreserving_affineEquiv A
  apply Lp.ext
  filter_upwards [coeFn_compAffineL2 (A.trans B) f,
    coeFn_compAffineL2 A (compAffineL2 B f),
    hqmp.ae_eq_comp (coeFn_compAffineL2 B f)] with x hab ha hb
  simp only [Function.comp_apply, AffineEquiv.trans_apply] at hab ha hb
  rw [hab, ha, hb]

/-- Inverse of `compAffineL2 A` is `compAffineL2 A.symm`. -/
@[simp, grind =]
theorem compAffineL2_symm {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (compAffineL2 A).symm = compAffineL2 A.symm := by
  ext1; ext1 f
  rw [ContinuousLinearEquiv.symm_apply_eq, ← compAffineL2_trans,
    AffineEquiv.self_trans_symm, compAffineL2_refl]

/-- When `L` is a continuous linear equivalence on $\mathbb{R}^n$, `compAffineL2` of
`L.toLinearEquiv.toAffineEquiv` agrees with `compCLEReal L`. -/
@[simp, grind =]
theorem compAffineL2_toAffineEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compAffineL2 L.toLinearEquiv.toAffineEquiv f = compCLEReal L f := by
  apply Lp.ext
  filter_upwards [coeFn_compAffineL2 L.toLinearEquiv.toAffineEquiv f,
    coeFn_compCLEReal L f] with x h₁ h₂
  exact h₁.trans h₂.symm

/-- Complex version: `compAffineL2Complex` on a linear equivalence agrees with `compCLEComplex`. -/
@[simp, grind =]
theorem compAffineL2Complex_toAffineEquiv {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compAffineL2Complex L.toLinearEquiv.toAffineEquiv f = compCLEComplex L f := by
  apply Lp.ext
  filter_upwards [coeFn_compAffineL2Complex L.toLinearEquiv.toAffineEquiv f,
    coeFn_compCLEComplex L f] with x h₁ h₂
  exact h₁.trans h₂.symm

/-- Complexification commutes with affine precomposition on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem toComplexL2_compAffineL2 {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    toComplexL2 (compAffineL2 A f) = compAffineL2Complex A (toComplexL2 f) := by
  rw [compAffineL2_def, compAffineL2Complex_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, toComplexL2_compCLEReal]
  congr 1
  exact toComplexL2_translateL2 (-A 0) f

/-- Taking real parts commutes with affine precomposition on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem reL2_compAffineL2Complex {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    reL2 (compAffineL2Complex A g) = compAffineL2 A (reL2 g) := by
  have hqmp := quasiMeasurePreserving_affineEquiv A
  apply Lp.ext
  filter_upwards [coeFn_reL2 (compAffineL2Complex A g), coeFn_compAffineL2Complex A g,
    coeFn_compAffineL2 A (reL2 g), hqmp.ae_eq_comp (coeFn_reL2 g)] with x hre hcR hc hcomp
  simp only [Function.comp_apply] at hcR hc hcomp
  rw [hre, hcR, hc, hcomp]

/-- Taking imaginary parts commutes with affine precomposition on $L_2(\mathbb{R}^n)$. -/
@[simp, grind =]
theorem imL2_compAffineL2Complex {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    imL2 (compAffineL2Complex A g) = compAffineL2 A (imL2 g) := by
  have hqmp := quasiMeasurePreserving_affineEquiv A
  apply Lp.ext
  filter_upwards [coeFn_imL2 (compAffineL2Complex A g), coeFn_compAffineL2Complex A g,
    coeFn_compAffineL2 A (imL2 g), hqmp.ae_eq_comp (coeFn_imL2 g)] with x him hcR hc hcomp
  simp only [Function.comp_apply] at hcR hc hcomp
  rw [him, hcR, hc, hcomp]

/-- The invertible affine map $x \mapsto M x + v$ on `EuclideanSpace ℝ (Fin n)` associated with an
invertible $n \times n$ real matrix $M \in \mathrm{GL}(n, \mathbb{R})$ and translation vector
$v \in \mathbb{R}^n$. -/
def affineEquivOfMatrixTrans {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (glRealEquiv M).toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v)

/-- Unfolding identity for `affineEquivOfMatrixTrans`. -/
theorem affineEquivOfMatrixTrans_def {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    affineEquivOfMatrixTrans M v =
      (glRealEquiv M).toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v) := by rfl

/-- Pointwise evaluation formula for `affineEquivOfMatrixTrans`: it maps $x$ to $M x + v$. -/
@[simp, grind =]
theorem affineEquivOfMatrixTrans_apply {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    affineEquivOfMatrixTrans M v x = glRealEquiv M x + v := by
  simp [affineEquivOfMatrixTrans_def]

/-- Every invertible affine equivalence $A$ on `EuclideanSpace ℝ (Fin n)` has the form
$x \mapsto M x + v$ for an invertible matrix $M \in \mathrm{GL}(n, \mathbb{R})$ and vector
$v \in \mathbb{R}^n$. -/
theorem exists_matrix_trans_eq_affineEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      A = affineEquivOfMatrixTrans M v := by
  let M_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm A.linear.toLinearMap
  have hM_lin : Matrix.toEuclideanLin M_mat = A.linear.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hM_det : M_mat.det ≠ 0 := by
    have hdet : M_mat.det = LinearMap.det A.linear.toLinearMap := by
      rw [← hM_lin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [hdet]
    exact (LinearEquiv.isUnit_det' A.linear).ne_zero
  let M : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M_mat hM_det
  refine ⟨M, A 0, AffineEquiv.ext fun x ↦ ?_⟩
  rw [affineEquiv_eq_linear_add_apply_zero, affineEquivOfMatrixTrans_apply, glRealEquiv_apply]
  have hMx : Matrix.toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) x = A.linear x := by
    change Matrix.toEuclideanLin M_mat x = A.linear.toLinearMap x
    rw [hM_lin]
  rw [hMx]

/-- Pure translation $x \mapsto x - \theta$ realized via `affineEquivOfMatrixTrans 1 (-θ)` induces
`translateL2 θ` under `compAffineL2`. -/
theorem compAffineL2_affineEquivOfMatrixTrans_one_neg {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    compAffineL2 (affineEquivOfMatrixTrans 1 (-θ)) f = translateL2 θ f := by
  apply Lp.ext
  filter_upwards [coeFn_compAffineL2 (affineEquivOfMatrixTrans 1 (-θ)) f,
    coeFn_translateL2 θ f] with x h₁ h₂
  simp only [Function.comp_apply, affineEquivOfMatrixTrans_apply, glRealEquiv_one,
    ContinuousLinearEquiv.refl_apply, ← sub_eq_add_neg] at h₁
  exact h₁.trans h₂.symm

/-- A subspace $U \subseteq L_2(\mathbb{R}^n)$ is affine-invariant if $f \in U$ implies
$f \circ A \in U$ for every invertible affine equivalence $A : \mathbb{R}^n \to \mathbb{R}^n$. -/
def IsAffineInvariant {n : ℕ}
    (U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) : Prop :=
  ∀ f ∈ U, ∀ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n), compAffineL2 A f ∈ U

/-- Unfolding identity for `IsAffineInvariant`. -/
theorem isAffineInvariant_def {n : ℕ}
    (U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    IsAffineInvariant U =
      (∀ f ∈ U, ∀ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        compAffineL2 A f ∈ U) := by rfl

/-- Membership characterization of `IsAffineInvariant`. -/
@[simp, grind =]
theorem isAffineInvariant_iff {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} :
    IsAffineInvariant U ↔
      ∀ f ∈ U, ∀ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        compAffineL2 A f ∈ U := by rfl

/-- Matrix-and-translation characterization of `IsAffineInvariant`: a subspace $U \subseteq
L_2(\mathbb{R}^n)$ is affine-invariant if and only if $f \in U$ implies $x \mapsto f(M x + v) \in U$
for every $n \times n$ real matrix $M$ with $\det M \neq 0$ and vector $v \in \mathbb{R}^n$. -/
theorem isAffineInvariant_iff_matrix_trans {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} :
    IsAffineInvariant U ↔
      ∀ f ∈ U, ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
        (v : EuclideanSpace ℝ (Fin n)),
        compAffineL2
          (affineEquivOfMatrixTrans (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM) v) f ∈ U := by
  refine ⟨fun h f hf M hM v ↦ h f hf _, fun h f hf A ↦ ?_⟩
  obtain ⟨M, v, rfl⟩ := exists_matrix_trans_eq_affineEquiv A
  have hM_eq : Matrix.GeneralLinearGroup.mkOfDetNeZero
      (M : Matrix (Fin n) (Fin n) ℝ) (Matrix.GeneralLinearGroup.det_ne_zero M) = M := by
    ext i j; rfl
  rw [← hM_eq]
  exact h f hf (M : Matrix (Fin n) (Fin n) ℝ) (Matrix.GeneralLinearGroup.det_ne_zero M) v

/-- Every affine-invariant subspace of $L_2(\mathbb{R}^n)$ is translation-invariant. -/
theorem IsAffineInvariant.isTranslationInvariant {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU : IsAffineInvariant U) : IsTranslationInvariant U := by
  rw [isTranslationInvariant_iff]
  intro f hf θ
  rw [← compAffineL2_affineEquivOfMatrixTrans_one_neg]
  exact hU f hf (affineEquivOfMatrixTrans 1 (-θ))

/-- The topological closure of an affine-invariant subspace of $L_2(\mathbb{R}^n)$ is
affine-invariant. -/
theorem IsAffineInvariant.topologicalClosure {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU : IsAffineInvariant U) : IsAffineInvariant U.topologicalClosure := by
  intro f hf A
  have hsub : (U : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) ⊆
      (compAffineL2 A) ⁻¹' (U.topologicalClosure : Set _) :=
    fun g hg ↦ U.le_topologicalClosure (hU g hg A)
  exact closure_minimal hsub
    (U.isClosed_topologicalClosure.preimage (compAffineL2 A).continuous) hf

/-- A complex subspace $U \subseteq L_2(\mathbb{R}^n; \mathbb{C})$ is affine-invariant if
$f \in U$ implies $f \circ A \in U$ for every invertible affine equivalence
$A : \mathbb{R}^n \to \mathbb{R}^n$. -/
def IsAffineInvariantComplex {n : ℕ}
    (U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) : Prop :=
  ∀ f ∈ U, ∀ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    compAffineL2Complex A f ∈ U

/-- Unfolding identity for `IsAffineInvariantComplex`. -/
theorem isAffineInvariantComplex_def {n : ℕ}
    (U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    IsAffineInvariantComplex U =
      (∀ f ∈ U, ∀ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        compAffineL2Complex A f ∈ U) := by rfl

/-- Membership characterization of `IsAffineInvariantComplex`. -/
@[simp, grind =]
theorem isAffineInvariantComplex_iff {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))} :
    IsAffineInvariantComplex U ↔
      ∀ f ∈ U, ∀ A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        compAffineL2Complex A f ∈ U := by rfl

/-- Every complex affine-invariant subspace of $L_2(\mathbb{R}^n; \mathbb{C})$ is
translation-invariant. -/
theorem IsAffineInvariantComplex.isTranslationInvariantComplex {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU : IsAffineInvariantComplex U) : IsTranslationInvariantComplex U := by
  rw [isTranslationInvariantComplex_iff]
  intro f hf θ
  have heq : compAffineL2Complex (affineEquivOfMatrixTrans 1 (-θ)) f = translateL2Complex θ f := by
    apply Lp.ext
    filter_upwards [coeFn_compAffineL2Complex (affineEquivOfMatrixTrans 1 (-θ)) f,
      coeFn_translateL2Complex θ f] with x h₁ h₂
    simp only [Function.comp_apply, affineEquivOfMatrixTrans_apply, glRealEquiv_one,
      ContinuousLinearEquiv.refl_apply, ← sub_eq_add_neg] at h₁
    exact h₁.trans h₂.symm
  rw [← heq]
  exact hU f hf (affineEquivOfMatrixTrans 1 (-θ))

/-- The topological closure of a complex affine-invariant subspace is affine-invariant. -/
theorem IsAffineInvariantComplex.topologicalClosure {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU : IsAffineInvariantComplex U) : IsAffineInvariantComplex U.topologicalClosure := by
  intro f hf A
  have hsub : (U : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) ⊆
      (compAffineL2Complex A) ⁻¹' (U.topologicalClosure : Set _) :=
    fun g hg ↦ U.le_topologicalClosure (hU g hg A)
  exact closure_minimal hsub
    (U.isClosed_topologicalClosure.preimage (compAffineL2Complex A).continuous) hf

/-! ### 2. Classification of Closed Affine-Invariant Subspaces of $L_2(\mathbb{R}^n)$ -/

private lemma countable_gl_rat (n : ℕ) : Countable (Matrix.GeneralLinearGroup (Fin n) ℚ) := by
  refine Function.Injective.countable
    (f := fun (M : Matrix.GeneralLinearGroup (Fin n) ℚ) (i j : Fin n) ↦
      (M : Matrix (Fin n) (Fin n) ℚ) i j) fun A B h ↦ ?_
  ext i j
  exact congr_fun (congr_fun h i) j

/-- Classification of closed affine-invariant subspaces of $L_2(\mathbb{R}^n)$: if
$U \subseteq L_2(\mathbb{R}^n)$ is a closed affine-invariant subspace, then either
$U = L_2(\mathbb{R}^n)$ or $U = \{0\}$. -/
theorem affineInvariant_eq_top_or_bot {n : ℕ}
    {U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU_closed : IsClosed (U : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))))
    (hU_aff : IsAffineInvariant U) :
    U = ⊤ ∨ U = ⊥ := by
  rw [or_iff_not_imp_right]
  intro hU_ne_bot
  obtain ⟨f, hfU, hf_ne⟩ := (Submodule.ne_bot_iff U).mp hU_ne_bot
  obtain ⟨A, hA_meas, hA_pos, hA_nz⟩ := exists_measurableSet_pos_hasNoZerosIn_fourierL2Real hf_ne
  obtain ⟨E, hE_meas, hU_eq⟩ :=
    exists_measurableSet_eq_zeroFourierSubspace hU_closed hU_aff.isTranslationInvariant
  have hME_null : ∀ M : Matrix.GeneralLinearGroup (Fin n) ℚ,
      volume ((glRatEquiv (glTranspose M) '' A) ∩ E) = 0 := fun M ↦ by
    have hfM_mem : compCLEReal (glRatEquiv M) f ∈ zeroFourierSubspace E := by
      rw [← hU_eq, ← compAffineL2_toAffineEquiv]
      exact hU_aff f hfU (glRatEquiv M).toLinearEquiv.toAffineEquiv
    have hnz_M : HasNoZerosIn (fourierL2Real (compCLEReal (glRatEquiv M) f))
        (glRatEquiv (glTranspose M) '' A) := by
      have h := hasNoZerosIn_fourierL2Real_compCLEReal (glRatEquiv M) hA_nz
      rwa [adjoint_glRatEquiv] at h
    exact volume_inter_eq_zero_of_mem_zeroFourierSubspace hE_meas.nullMeasurableSet hfM_mem
      (measurableSet_image_glRatEquiv (glTranspose M) hA_meas).nullMeasurableSet hnz_M
  have _ : Countable (Matrix.GeneralLinearGroup (Fin n) ℚ) := countable_gl_rat n
  have horbit_inter_null : volume (glRatOrbit A ∩ E) = 0 := by
    rw [glRatOrbit_eq_iUnion_transpose, Set.iUnion_inter]
    exact measure_iUnion_null hME_null
  have hcompl_inter_null : volume ((glRatOrbit A)ᶜ ∩ E) = 0 :=
    measure_mono_null Set.inter_subset_left
      (volume_compl_glRatOrbit_eq_zero hA_meas.nullMeasurableSet hA_pos)
  have hE_null : volume E = 0 := by
    have hunion : (glRatOrbit A ∩ E) ∪ ((glRatOrbit A)ᶜ ∩ E) = E := by
      rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
    rw [← hunion]
    exact measure_union_null horbit_inter_null hcompl_inter_null
  rw [hU_eq, zeroFourierSubspace_eq_top_of_volume_eq_zero hE_null]

private lemma hasNoZerosIn_fourier_compCLEComplex {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : HasNoZerosIn (𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) S) :
    HasNoZerosIn
      (𝓕 (compCLEComplex A g) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ContinuousLinearMap.adjoint
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) '' S) := by
  rw [hasNoZerosIn_iff_ae] at hS ⊢
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.adjoint
        (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (ContinuousLinearMap.adjoint
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (fun x ↦ ext_inner_left ℝ fun w ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; simp)
      (fun x ↦ ext_inner_left ℝ fun w ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]; simp)
  have hqmpB := quasiMeasurePreserving_cle B
  have hBS : ∀ᵐ x ∂volume, B x ∈ S →
      (𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (B x) ≠ 0 :=
    hqmpB.tendsto_ae.eventually hS
  have hdet : |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ ≠ 0 :=
    inv_ne_zero (abs_ne_zero.2 A.toLinearEquiv.isUnit_det'.ne_zero)
  filter_upwards [coeFn_fourier_compCLEComplex A g, hBS] with x hcov hBx hxIm
  rcases hxIm with ⟨y, hyS, rfl⟩
  have hByS : B (ContinuousLinearMap.adjoint
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y) ∈ S := by
    change B (B.symm y) ∈ S
    rwa [B.apply_symm_apply]
  rw [hcov]
  exact smul_ne_zero hdet (hBx hByS)

/-- Classification of closed affine-invariant complex subspaces of
$L_2(\mathbb{R}^n; \mathbb{C})$: every closed affine-invariant $\mathbb{C}$-subspace is either
$L_2(\mathbb{R}^n; \mathbb{C})$ or $\{0\}$. -/
theorem affineInvariantComplex_eq_top_or_bot {n : ℕ}
    {U : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hU_closed : IsClosed (U : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))))
    (hU_aff : IsAffineInvariantComplex U) :
    U = ⊤ ∨ U = ⊥ := by
  rw [or_iff_not_imp_right]
  intro hU_ne_bot
  obtain ⟨g, hgU, hg_ne⟩ := (Submodule.ne_bot_iff U).mp hU_ne_bot
  have h𝓕g_ne : (𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ≠ 0 :=
    fun h0 ↦ hg_ne ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).injective
      (h0.trans (map_zero _).symm))
  obtain ⟨A, hA_meas, hA_pos, hA_nz⟩ := exists_measurableSet_pos_hasNoZerosIn h𝓕g_ne
  obtain ⟨E, hE_meas, hU_eq⟩ :=
    exists_measurableSet_eq_zeroFourierSubspaceComplex hU_closed
      hU_aff.isTranslationInvariantComplex
  have hME_null : ∀ M : Matrix.GeneralLinearGroup (Fin n) ℚ,
      volume ((glRatEquiv (glTranspose M) '' A) ∩ E) = 0 := fun M ↦ by
    have hgM_mem : compCLEComplex (glRatEquiv M) g ∈ zeroFourierSubspaceComplex E := by
      rw [← hU_eq, ← compAffineL2Complex_toAffineEquiv]
      exact hU_aff g hgU (glRatEquiv M).toLinearEquiv.toAffineEquiv
    have hnz_M : HasNoZerosIn
        (𝓕 (compCLEComplex (glRatEquiv M) g) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (glRatEquiv (glTranspose M) '' A) := by
      have h := hasNoZerosIn_fourier_compCLEComplex (glRatEquiv M) hA_nz
      rwa [adjoint_glRatEquiv] at h
    exact volume_inter_eq_zero_of_mem_zeroFourierSubspaceComplex hE_meas.nullMeasurableSet hgM_mem
      (measurableSet_image_glRatEquiv (glTranspose M) hA_meas).nullMeasurableSet hnz_M
  have _ : Countable (Matrix.GeneralLinearGroup (Fin n) ℚ) := countable_gl_rat n
  have horbit_inter_null : volume (glRatOrbit A ∩ E) = 0 := by
    rw [glRatOrbit_eq_iUnion_transpose, Set.iUnion_inter]
    exact measure_iUnion_null hME_null
  have hcompl_inter_null : volume ((glRatOrbit A)ᶜ ∩ E) = 0 :=
    measure_mono_null Set.inter_subset_left
      (volume_compl_glRatOrbit_eq_zero hA_meas.nullMeasurableSet hA_pos)
  have hE_null : volume E = 0 := by
    have hunion : (glRatOrbit A ∩ E) ∪ ((glRatOrbit A)ᶜ ∩ E) = E := by
      rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
    rw [← hunion]
    exact measure_union_null horbit_inter_null hcompl_inter_null
  rw [hU_eq, zeroFourierSubspaceComplex_eq_top_of_volume_eq_zero hE_null]

/-! ### 3. One-Dimensional $L_2(\mathbb{R})$ Bridge and Universal Neural Network Approximation -/

private def euclidOneToRealEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclidOneToRealEquiv :
    MeasurePreserving euclidOneToRealEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclidOneToRealEquiv_symm :
    MeasurePreserving euclidOneToRealEquiv.symm
      (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  measurePreserving_euclidOneToRealEquiv.symm

/-- Linear isometric equivalence between $L_2(\mathbb{R}^1)$ (`EuclideanSpace ℝ (Fin 1)`) and
$L_2(\mathbb{R})$ induced by the volume-preserving coordinate identification
$x \in \mathbb{R}^1 \mapsto x_0 \in \mathbb{R}$. -/
def l2EuclidOneEquivReal :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    measurePreserving_euclidOneToRealEquiv_symm
    measurePreserving_euclidOneToRealEquiv
    (EventuallyEq.of_eq (funext fun x ↦ euclidOneToRealEquiv.symm_apply_apply x))

/-- Pointwise almost-everywhere coercion formula for `l2EuclidOneEquivReal`. -/
theorem coeFn_l2EuclidOneEquivReal
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    ⇑(l2EuclidOneEquivReal f) =ᵐ[volume] fun x : ℝ ↦ f (WithLp.toLp 2 fun _ : Fin 1 ↦ x) := by
  rw [l2EuclidOneEquivReal]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
    measurePreserving_euclidOneToRealEquiv_symm
    measurePreserving_euclidOneToRealEquiv
    (EventuallyEq.of_eq (funext fun x ↦ euclidOneToRealEquiv.symm_apply_apply x)) f

/-- Pointwise almost-everywhere coercion formula for `l2EuclidOneEquivReal.symm`. -/
theorem coeFn_l2EuclidOneEquivReal_symm
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(l2EuclidOneEquivReal.symm g) =ᵐ[volume]
      fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0) := by
  rw [l2EuclidOneEquivReal]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ
    measurePreserving_euclidOneToRealEquiv_symm
    measurePreserving_euclidOneToRealEquiv
    (EventuallyEq.of_eq (funext fun x ↦ euclidOneToRealEquiv.symm_apply_apply x)) g

private lemma map_volume_affine1D_le {α : ℝ} (θ : ℝ) (hα : α ≠ 0) :
    (volume : Measure ℝ).map (fun x : ℝ ↦ α * x - θ) ≤
      ENNReal.ofReal |α⁻¹| • (volume : Measure ℝ) := by
  have heq : (fun x : ℝ ↦ α * x - θ) =
      (fun y : ℝ ↦ α * y) ∘ (fun x : ℝ ↦ x + -(α⁻¹ * θ)) := by
    ext x
    change α * x - θ = α * (x + -(α⁻¹ * θ))
    rw [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hα, one_mul, sub_eq_add_neg]
  rw [heq, ← Measure.map_map (measurable_const_mul α) (measurable_add_const _),
    (measurePreserving_add_right (volume : Measure ℝ) (-(α⁻¹ * θ))).map_eq,
    Real.map_volume_mul_left hα]

private lemma qmp_affine1D {α : ℝ} (θ : ℝ) (hα : α ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ α * x - θ) (volume : Measure ℝ) (volume : Measure ℝ) :=
  QuasiMeasurePreserving.of_map_le_smul
    ((measurable_const_mul α).sub measurable_const) (map_volume_affine1D_le θ hα)

/-- Single one-dimensional affine neuron $x \mapsto f(\alpha x - \theta)$ in $L_2(\mathbb{R})$ for
an activation class $f \in L_2(\mathbb{R})$, nonzero weight $\alpha \neq 0$, and shift
$\theta \in \mathbb{R}$. -/
def affineAtom1D (f : Lp ℝ 2 (volume : Measure ℝ)) (α θ : ℝ) (hα : α ≠ 0) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compOfMapLeSmul ℝ ((measurable_const_mul α).sub measurable_const)
    ENNReal.ofReal_ne_top (map_volume_affine1D_le θ hα) f

/-- Pointwise almost-everywhere coercion formula for `affineAtom1D`: it evaluates almost everywhere
to $x \mapsto f(\alpha x - \theta)$. -/
theorem coeFn_affineAtom1D (f : Lp ℝ 2 (volume : Measure ℝ)) (α θ : ℝ) (hα : α ≠ 0) :
    ⇑(affineAtom1D f α θ hα) =ᵐ[volume] fun x : ℝ ↦ f (α * x - θ) :=
  Lp.coeFn_compOfMapLeSmul _ _ _ f

/-- Precomposing any square-integrable function $\varphi : \mathbb{R} \to \mathbb{R}$ with an
invertible 1D affine map $x \mapsto \alpha x - \theta$ ($\alpha \neq 0$) preserves membership in
$L_2(\mathbb{R})$. -/
theorem memLp_comp_affine1D {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    {α : ℝ} (θ : ℝ) (hα : α ≠ 0) :
    MemLp (fun x : ℝ ↦ φ (α * x - θ)) 2 (volume : Measure ℝ) :=
  (Lp.memLp (affineAtom1D (hφ.toLp φ) α θ hα)).ae_eq
    ((coeFn_affineAtom1D (hφ.toLp φ) α θ hα).trans ((qmp_affine1D θ hα).ae_eq_comp hφ.coeFn_toLp))

/-- Compatibility of `affineAtom1D` with `MemLp.toLp` for any representative
$\varphi \in \mathcal{L}^2(\mathbb{R})$. -/
@[simp, grind =]
theorem affineAtom1D_toLp {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    (α θ : ℝ) (hα : α ≠ 0) :
    affineAtom1D (hφ.toLp φ) α θ hα =
      (memLp_comp_affine1D hφ θ hα).toLp (fun x : ℝ ↦ φ (α * x - θ)) := by
  apply Lp.ext
  filter_upwards [coeFn_affineAtom1D (hφ.toLp φ) α θ hα,
    (qmp_affine1D θ hα).ae_eq_comp hφ.coeFn_toLp,
    (memLp_comp_affine1D hφ θ hα).coeFn_toLp] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

@[simp, grind =]
theorem affineAtom1D_zero (α θ : ℝ) (hα : α ≠ 0) :
    affineAtom1D 0 α θ hα = 0 := by
  simp [affineAtom1D]

@[simp, grind =]
theorem affineAtom1D_one_zero (f : Lp ℝ 2 (volume : Measure ℝ)) :
    affineAtom1D f 1 0 one_ne_zero = f := by
  apply Lp.ext
  filter_upwards [coeFn_affineAtom1D f 1 0 one_ne_zero] with x hx
  simpa using hx

/-- Composition rule for `affineAtom1D`: applying an invertible 1D affine change of variables to an
affine neuron yields another affine neuron. -/
theorem affineAtom1D_comp (f : Lp ℝ 2 (volume : Measure ℝ))
    {α₁ α₂ : ℝ} (θ₁ θ₂ : ℝ) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    affineAtom1D (affineAtom1D f α₁ θ₁ hα₁) α₂ θ₂ hα₂ =
      affineAtom1D f (α₁ * α₂) (α₁ * θ₂ + θ₁) (mul_ne_zero hα₁ hα₂) := by
  apply Lp.ext
  filter_upwards [coeFn_affineAtom1D (affineAtom1D f α₁ θ₁ hα₁) α₂ θ₂ hα₂,
    (qmp_affine1D θ₂ hα₂).ae_eq_comp (coeFn_affineAtom1D f α₁ θ₁ hα₁),
    coeFn_affineAtom1D f (α₁ * α₂) (α₁ * θ₂ + θ₁) (mul_ne_zero hα₁ hα₂)] with x h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃]
  congr 1; ring

/-- The set $N_f \subseteq L_2(\mathbb{R})$ of all one-hidden-layer neural networks with activation
function $f \in L_2(\mathbb{R})$, consisting of finite linear combinations
$\sum_{i=1}^N \lambda_i f(\alpha_i x - \theta_i)$ with $N \in \mathbb{N}$,
$\lambda_i, \theta_i \in \mathbb{R}$, and $\alpha_i \in \mathbb{R} \setminus \{0\}$. -/
def neuralNetSet (f : Lp ℝ 2 (volume : Measure ℝ)) : Set (Lp ℝ 2 (volume : Measure ℝ)) :=
  {g | ∃ (N : ℕ) (lam θ α : Fin N → ℝ) (hα : ∀ i, α i ≠ 0),
    g = ∑ i, lam i • affineAtom1D f (α i) (θ i) (hα i)}

/-- Unfolding identity for `neuralNetSet`. -/
theorem neuralNetSet_def (f : Lp ℝ 2 (volume : Measure ℝ)) :
    neuralNetSet f =
      {g | ∃ (N : ℕ) (lam θ α : Fin N → ℝ) (hα : ∀ i, α i ≠ 0),
        g = ∑ i, lam i • affineAtom1D f (α i) (θ i) (hα i)} := by rfl

/-- Membership characterization for `neuralNetSet`. -/
@[simp, grind =]
theorem mem_neuralNetSet_iff {f g : Lp ℝ 2 (volume : Measure ℝ)} :
    g ∈ neuralNetSet f ↔
      ∃ (N : ℕ) (lam θ α : Fin N → ℝ) (hα : ∀ i, α i ≠ 0),
        g = ∑ i, lam i • affineAtom1D f (α i) (θ i) (hα i) := by rfl

/-- Restricting the hidden-layer width to $N \ge 1$ defines the exact same set `neuralNetSet f` as
allowing all $N \in \mathbb{N}$ (since $0 = 0 \cdot f(1 \cdot x - 0)$ has width $N = 1$). -/
theorem neuralNetSet_eq_pos_width (f : Lp ℝ 2 (volume : Measure ℝ)) :
    {g | ∃ (N : ℕ) (_ : 1 ≤ N) (lam θ α : Fin N → ℝ) (hα : ∀ i, α i ≠ 0),
      g = ∑ i, lam i • affineAtom1D f (α i) (θ i) (hα i)} = neuralNetSet f := by
  ext g
  rw [Set.mem_ofPred_eq, mem_neuralNetSet_iff]
  refine ⟨fun ⟨N, _, lam, θ, α, hα, hg⟩ ↦ ⟨N, lam, θ, α, hα, hg⟩, ?_⟩
  rintro ⟨N, lam, θ, α, hα, rfl⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_⟩
    simp
  · exact ⟨N, hN, lam, θ, α, hα, rfl⟩

private lemma coeFn_sum_Lp {ι : Type*} {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure ℝ} (s : Finset ι) (c : ι → 𝕜) (u : ι → Lp E 2 μ) :
    ⇑(∑ i ∈ s, c i • u i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i • u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • u a) (∑ i ∈ s, c i • u i),
      Lp.coeFn_smul (c a) (u a), ih] with x hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsum, Finset.sum_insert ha]

/-- Representative-level characterization of `neuralNetSet`: for
$\varphi \in \mathcal{L}^2(\mathbb{R})$, an element $g \in L_2(\mathbb{R})$ belongs to
`neuralNetSet (hφ.toLp φ)` if and only if $g(x)$ agrees almost everywhere with
$\sum_{i=1}^N \lambda_i \varphi(\alpha_i x - \theta_i)$ for some $N \in \mathbb{N}$,
$\lambda_i, \theta_i \in \mathbb{R}$, and $\alpha_i \neq 0$. -/
theorem mem_neuralNetSet_toLp_iff {φ : ℝ → ℝ} (hφ : MemLp φ 2 (volume : Measure ℝ))
    {g : Lp ℝ 2 (volume : Measure ℝ)} :
    g ∈ neuralNetSet (hφ.toLp φ) ↔
      ∃ (N : ℕ) (lam θ α : Fin N → ℝ), (∀ i, α i ≠ 0) ∧
        ⇑g =ᵐ[volume] fun x : ℝ ↦ ∑ i, lam i * φ (α i * x - θ i) := by
  constructor
  · rintro ⟨N, lam, θ, α, hα, rfl⟩
    refine ⟨N, lam, θ, α, hα, ?_⟩
    have hae_atoms : ∀ i : Fin N,
        ⇑(affineAtom1D (hφ.toLp φ) (α i) (θ i) (hα i)) =ᵐ[volume]
          fun x : ℝ ↦ φ (α i * x - θ i) := fun i ↦ by
      rw [affineAtom1D_toLp]
      exact (memLp_comp_affine1D hφ (θ i) (hα i)).coeFn_toLp
    filter_upwards [coeFn_sum_Lp Finset.univ lam
        (fun i ↦ affineAtom1D (hφ.toLp φ) (α i) (θ i) (hα i)),
      eventually_all.mpr hae_atoms] with x hsum hatoms
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hatoms i, smul_eq_mul]
  · rintro ⟨N, lam, θ, α, hα, hgae⟩
    refine ⟨N, lam, θ, α, hα, Lp.ext ?_⟩
    have hae_atoms : ∀ i : Fin N,
        ⇑(affineAtom1D (hφ.toLp φ) (α i) (θ i) (hα i)) =ᵐ[volume]
          fun x : ℝ ↦ φ (α i * x - θ i) := fun i ↦ by
      rw [affineAtom1D_toLp]
      exact (memLp_comp_affine1D hφ (θ i) (hα i)).coeFn_toLp
    filter_upwards [hgae, coeFn_sum_Lp Finset.univ lam
        (fun i ↦ affineAtom1D (hφ.toLp φ) (α i) (θ i) (hα i)),
      eventually_all.mpr hae_atoms] with x hx hsum hatoms
    rw [hx, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hatoms i, smul_eq_mul]

/-- The $\mathbb{R}$-submodule of $L_2(\mathbb{R})$ whose underlying set is `neuralNetSet f`. -/
def neuralNetSubmodule (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := neuralNetSet f
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  add_mem' := by
    rintro _ _ ⟨N₁, lam₁, θ₁, α₁, hα₁, rfl⟩ ⟨N₂, lam₂, θ₂, α₂, hα₂, rfl⟩
    let α₁₂ : Fin (N₁ + N₂) → ℝ := Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂
    have hα₁₂ : ∀ i : Fin (N₁ + N₂), α₁₂ i ≠ 0 := fun i ↦
      Fin.addCases (motive := fun j ↦ α₁₂ j ≠ 0)
        (fun j ↦ by simpa [α₁₂] using hα₁ j)
        (fun j ↦ by simpa [α₁₂] using hα₂ j) i
    refine ⟨N₁ + N₂, Fin.addCases (motive := fun _ ↦ ℝ) lam₁ lam₂,
      Fin.addCases (motive := fun _ ↦ ℝ) θ₁ θ₂, α₁₂, hα₁₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [α₁₂]
  smul_mem' := by
    rintro c _ ⟨N, lam, θ, α, hα, rfl⟩
    refine ⟨N, fun i ↦ c * lam i, θ, α, hα, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul]

@[simp, grind =]
theorem coe_neuralNetSubmodule (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (neuralNetSubmodule f : Set (Lp ℝ 2 (volume : Measure ℝ))) = neuralNetSet f := by rfl

@[simp, grind =]
theorem mem_neuralNetSubmodule_iff {f g : Lp ℝ 2 (volume : Measure ℝ)} :
    g ∈ neuralNetSubmodule f ↔ g ∈ neuralNetSet f := by rfl

theorem self_mem_neuralNetSubmodule (f : Lp ℝ 2 (volume : Measure ℝ)) :
    f ∈ neuralNetSubmodule f := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_⟩
  simp

private lemma affineEquiv_fin_one_formula
    (A : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    ∃ (α θ : ℝ), α ≠ 0 ∧ ∀ x : ℝ,
      (A (WithLp.toLp 2 fun _ : Fin 1 ↦ x)) 0 = α * x - θ := by
  obtain ⟨M, v, hA⟩ := exists_matrix_trans_eq_affineEquiv A
  let α : ℝ := (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  have hα : α ≠ 0 := by
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero M
    rwa [Matrix.det_fin_one] at hdet
  refine ⟨α, -(v 0), hα, fun x ↦ ?_⟩
  rw [hA, affineEquivOfMatrixTrans_apply, PiLp.add_apply, glRealEquiv_apply, sub_neg_eq_add]
  congr 1
  change (M : Matrix (Fin 1) (Fin 1) ℝ).mulVec (fun _ : Fin 1 ↦ x) 0 = α * x
  simp [Matrix.mulVec, dotProduct, α]

private lemma isAffineInvariant_comap_l2EuclidOneEquivReal
    {V : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))}
    (hV : ∀ g ∈ V, ∀ (α θ : ℝ) (hα : α ≠ 0), affineAtom1D g α θ hα ∈ V) :
    IsAffineInvariant (V.comap l2EuclidOneEquivReal.toLinearEquiv.toLinearMap) := by
  intro u hu A
  change l2EuclidOneEquivReal (compAffineL2 A u) ∈ V
  obtain ⟨α, θ, hα, hA_coord⟩ := affineEquiv_fin_one_formula A
  have hu_ae : ⇑u =ᵐ[volume] fun y : EuclideanSpace ℝ (Fin 1) ↦ (l2EuclidOneEquivReal u) (y 0) := by
    have hsymm := coeFn_l2EuclidOneEquivReal_symm (l2EuclidOneEquivReal u)
    rwa [l2EuclidOneEquivReal.symm_apply_apply] at hsymm
  have hae : l2EuclidOneEquivReal (compAffineL2 A u) =
      affineAtom1D (l2EuclidOneEquivReal u) α θ hα := by
    apply Lp.ext
    have hqmpA := quasiMeasurePreserving_affineEquiv A
    have hcomp1 : ⇑(compAffineL2 A u) =ᵐ[volume]
        fun y : EuclideanSpace ℝ (Fin 1) ↦ (l2EuclidOneEquivReal u) ((A y) 0) := by
      filter_upwards [coeFn_compAffineL2 A u, hqmpA.ae_eq_comp hu_ae] with y h₁ h₂
      exact h₁.trans h₂
    filter_upwards [coeFn_l2EuclidOneEquivReal (compAffineL2 A u),
      measurePreserving_euclidOneToRealEquiv_symm.quasiMeasurePreserving.ae_eq_comp hcomp1,
      coeFn_affineAtom1D (l2EuclidOneEquivReal u) α θ hα] with x h₁ h₂ h₃
    simp only [Function.comp_apply] at h₂
    have h₂' : (compAffineL2 A u) (WithLp.toLp 2 fun _ : Fin 1 ↦ x) =
        (l2EuclidOneEquivReal u) ((A (WithLp.toLp 2 fun _ : Fin 1 ↦ x)) 0) := h₂
    rw [h₁, h₂', hA_coord x, h₃]
  rw [hae]
  exact hV (l2EuclidOneEquivReal u) hu α θ hα

private lemma neuralNetSubmodule_closed_under_affineAtom1D
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ g ∈ neuralNetSubmodule f, ∀ (α θ : ℝ) (hα : α ≠ 0),
      affineAtom1D g α θ hα ∈ neuralNetSubmodule f := by
  rintro g ⟨N, lam, θ₀, α₀, hα₀, rfl⟩ α θ hα
  let T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    Lp.compOfMapLeSmul ℝ ((measurable_const_mul α).sub measurable_const)
      ENNReal.ofReal_ne_top (map_volume_affine1D_le θ hα)
  have hlin : affineAtom1D (∑ i, lam i • affineAtom1D f (α₀ i) (θ₀ i) (hα₀ i)) α θ hα =
      ∑ i, lam i • affineAtom1D (affineAtom1D f (α₀ i) (θ₀ i) (hα₀ i)) α θ hα := by
    change T (∑ i, lam i • affineAtom1D f (α₀ i) (θ₀ i) (hα₀ i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact T.map_smul (lam i) _
  rw [hlin]
  refine ⟨N, lam, fun i ↦ α₀ i * θ + θ₀ i, fun i ↦ α₀ i * α,
    fun i ↦ mul_ne_zero (hα₀ i) hα, ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [affineAtom1D_comp]

/-- For every nonzero activation function $f \in L_2(\mathbb{R}) \setminus \{0\}$, the topological
closure of `neuralNetSubmodule f` is the entire space $L_2(\mathbb{R})$. -/
theorem topologicalClosure_neuralNetSubmodule_eq_top
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    (neuralNetSubmodule f).topologicalClosure = ⊤ := by
  let W : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) := (neuralNetSubmodule f).topologicalClosure
  let U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    (neuralNetSubmodule f).comap l2EuclidOneEquivReal.toLinearEquiv.toLinearMap
  have hU_aff : IsAffineInvariant U :=
    isAffineInvariant_comap_l2EuclidOneEquivReal (neuralNetSubmodule_closed_under_affineAtom1D f)
  let U_cl : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    W.comap l2EuclidOneEquivReal.toLinearEquiv.toLinearMap
  have hU_cl_eq : U_cl = U.topologicalClosure := by
    ext u
    change l2EuclidOneEquivReal u ∈ closure (neuralNetSet f) ↔ u ∈ closure (U : Set _)
    have himg : (U : Set _) = l2EuclidOneEquivReal.toHomeomorph ⁻¹' (neuralNetSet f) := rfl
    rw [himg, ← Homeomorph.preimage_closure]
    rfl
  have hU_cl_closed :
      IsClosed (U_cl : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))) :=
    (neuralNetSubmodule f).isClosed_topologicalClosure.preimage l2EuclidOneEquivReal.continuous
  have hU_cl_aff : IsAffineInvariant U_cl := hU_cl_eq ▸ hU_aff.topologicalClosure
  have hU_cl_ne_bot : U_cl ≠ ⊥ := by
    intro hbot
    have hfW : f ∈ W :=
      (neuralNetSubmodule f).le_topologicalClosure (self_mem_neuralNetSubmodule f)
    have hsymm_mem : l2EuclidOneEquivReal.symm f ∈ U_cl := by
      change l2EuclidOneEquivReal (l2EuclidOneEquivReal.symm f) ∈ W
      simpa using hfW
    rw [hbot, Submodule.mem_bot] at hsymm_mem
    exact hf (l2EuclidOneEquivReal.symm.injective (hsymm_mem.trans (map_zero _).symm))
  have hU_cl_top : U_cl = ⊤ := (affineInvariant_eq_top_or_bot hU_cl_closed hU_cl_aff).resolve_right
    hU_cl_ne_bot
  rw [Submodule.eq_top_iff']
  intro g
  have hmem : l2EuclidOneEquivReal.symm g ∈ U_cl := hU_cl_top ▸ Submodule.mem_top
  change l2EuclidOneEquivReal (l2EuclidOneEquivReal.symm g) ∈ W at hmem
  simpa using hmem

/-- Universal approximation in $L_2(\mathbb{R})$: for any nonzero activation function
$f \in L_2(\mathbb{R})$ ($f \neq 0$), the set `neuralNetSet f` of one-hidden-layer neural networks
$\sum_{i=1}^N \lambda_i f(\alpha_i x - \theta_i)$ ($\alpha_i \neq 0$) is dense in
$L_2(\mathbb{R})$. -/
theorem dense_neuralNetSet {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    Dense (neuralNetSet f) := by
  rw [← coe_neuralNetSubmodule, Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_neuralNetSubmodule_eq_top hf

/-- Quantitative $\varepsilon$-approximation form of universal approximation in $L_2(\mathbb{R})$:
for every nonzero $f \in L_2(\mathbb{R})$, target $g \in L_2(\mathbb{R})$, and $\varepsilon > 0$,
there exist $N \in \mathbb{N}$, weights $\lambda, \theta, \alpha : \mathrm{Fin}\,N \to \mathbb{R}$,
and proofs $\alpha_i \neq 0$ such that
$\|g - \sum_{i=1}^N \lambda_i f(\alpha_i \cdot - \theta_i)\|_{L_2(\mathbb{R})} < \varepsilon$. -/
theorem exists_neuralNet_approx {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0)
    (g : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (lam θ α : Fin N → ℝ) (hα : ∀ i, α i ≠ 0),
      ‖g - ∑ i, lam i • affineAtom1D f (α i) (θ i) (hα i)‖ < ε := by
  obtain ⟨h, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp ((dense_neuralNetSet hf) g) ε hε
  rcases hh_mem with ⟨N, lam, θ, α, hα, rfl⟩
  rw [dist_eq_norm] at hh_dist
  exact ⟨N, lam, θ, α, hα, hh_dist⟩

/-! ### 4. Non-$L_2(\mathbb{R})$ Activations and Universal Approximation by $\mathrm{ReLU}$ -/

/-- The subspace $N_\sigma \cap L_2(\mathbb{R}) \subseteq L_2(\mathbb{R})$ of square-integrable
one-hidden-layer neural networks generated by an arbitrary (not necessarily square-integrable)
activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def generalNeuralNetSubmodule (σ : ℝ → ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {g : Lp ℝ 2 (volume : Measure ℝ) |
    ∃ (N : ℕ) (lam θ α : Fin N → ℝ), (∀ i, α i ≠ 0) ∧
      ⇑g =ᵐ[volume] fun x : ℝ ↦ ∑ i, lam i * σ (α i * x - θ i)}
  zero_mem' := by
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hx
  add_mem' := by
    rintro g₁ g₂ ⟨N₁, lam₁, θ₁, α₁, hα₁, hg₁⟩ ⟨N₂, lam₂, θ₂, α₂, hα₂, hg₂⟩
    let α₁₂ : Fin (N₁ + N₂) → ℝ := Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂
    have hα₁₂ : ∀ i : Fin (N₁ + N₂), α₁₂ i ≠ 0 := fun i ↦
      Fin.addCases (motive := fun j ↦ α₁₂ j ≠ 0)
        (fun j ↦ by simpa [α₁₂] using hα₁ j)
        (fun j ↦ by simpa [α₁₂] using hα₂ j) i
    refine ⟨N₁ + N₂, Fin.addCases (motive := fun _ ↦ ℝ) lam₁ lam₂,
      Fin.addCases (motive := fun _ ↦ ℝ) θ₁ θ₂, α₁₂, hα₁₂, ?_⟩
    filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with x hadd h₁ h₂
    rw [hadd, Pi.add_apply, h₁, h₂, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [α₁₂]
  smul_mem' := by
    rintro c g ⟨N, lam, θ, α, hα, hg⟩
    refine ⟨N, fun i ↦ c * lam i, θ, α, hα, ?_⟩
    filter_upwards [Lp.coeFn_smul c g, hg] with x hsmul hx
    rw [hsmul, Pi.smul_apply, hx, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Membership characterization for `generalNeuralNetSubmodule`. -/
@[simp, grind =]
theorem mem_generalNeuralNetSubmodule_iff {σ : ℝ → ℝ}
    {g : Lp ℝ 2 (volume : Measure ℝ)} :
    g ∈ generalNeuralNetSubmodule σ ↔
      ∃ (N : ℕ) (lam θ α : Fin N → ℝ), (∀ i, α i ≠ 0) ∧
        ⇑g =ᵐ[volume] fun x : ℝ ↦ ∑ i, lam i * σ (α i * x - θ i) := by rfl

/-- When $\sigma \in \mathcal{L}^2(\mathbb{R})$, the carrier of `generalNeuralNetSubmodule σ`
coincides with `neuralNetSet (hσ.toLp σ)`. -/
theorem coe_generalNeuralNetSubmodule_eq_neuralNetSet {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume : Measure ℝ)) :
    (generalNeuralNetSubmodule σ : Set (Lp ℝ 2 (volume : Measure ℝ))) =
      neuralNetSet (hσ.toLp σ) := by
  ext g
  rw [SetLike.mem_coe, mem_generalNeuralNetSubmodule_iff, mem_neuralNetSet_toLp_iff]

private lemma generalNeuralNetSubmodule_closed_under_affineAtom1D (σ : ℝ → ℝ) :
    ∀ g ∈ generalNeuralNetSubmodule σ, ∀ (α θ : ℝ) (hα : α ≠ 0),
      affineAtom1D g α θ hα ∈ generalNeuralNetSubmodule σ := by
  rintro g ⟨N, lam, θ₀, α₀, hα₀, hg⟩ α θ hα
  refine ⟨N, lam, fun i ↦ α₀ i * θ + θ₀ i, fun i ↦ α₀ i * α,
    fun i ↦ mul_ne_zero (hα₀ i) hα, ?_⟩
  filter_upwards [coeFn_affineAtom1D g α θ hα, (qmp_affine1D θ hα).ae_eq_comp hg] with x h₁ h₂
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; ring

/-- General approximation criterion for arbitrary activation functions $\sigma : \mathbb{R} \to
\mathbb{R}$: if some nonzero function in $L_2(\mathbb{R})$ lies in the closure of
`generalNeuralNetSubmodule σ`, then `generalNeuralNetSubmodule σ` is dense in $L_2(\mathbb{R})$. -/
theorem topologicalClosure_generalNeuralNetSubmodule_eq_top_of_exists_closure_ne_zero
    {σ : ℝ → ℝ}
    (h : ∃ g ∈ (generalNeuralNetSubmodule σ).topologicalClosure, g ≠ 0) :
    (generalNeuralNetSubmodule σ).topologicalClosure = ⊤ := by
  let W := (generalNeuralNetSubmodule σ).topologicalClosure
  let U : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    (generalNeuralNetSubmodule σ).comap l2EuclidOneEquivReal.toLinearEquiv.toLinearMap
  have hU_aff : IsAffineInvariant U :=
    isAffineInvariant_comap_l2EuclidOneEquivReal
      (generalNeuralNetSubmodule_closed_under_affineAtom1D σ)
  let U_cl : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    W.comap l2EuclidOneEquivReal.toLinearEquiv.toLinearMap
  have hU_cl_eq : U_cl = U.topologicalClosure := by
    ext u
    change l2EuclidOneEquivReal u ∈ closure (generalNeuralNetSubmodule σ : Set _) ↔
      u ∈ closure (U : Set _)
    have himg : (U : Set _) =
        l2EuclidOneEquivReal.toHomeomorph ⁻¹' (generalNeuralNetSubmodule σ : Set _) := rfl
    rw [himg, ← Homeomorph.preimage_closure]
    rfl
  have hU_cl_closed :
      IsClosed (U_cl : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))) :=
    (generalNeuralNetSubmodule σ).isClosed_topologicalClosure.preimage
      l2EuclidOneEquivReal.continuous
  have hU_cl_aff : IsAffineInvariant U_cl := hU_cl_eq ▸ hU_aff.topologicalClosure
  obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := h
  have hU_cl_ne_bot : U_cl ≠ ⊥ := by
    intro hbot
    have hsymm_mem : l2EuclidOneEquivReal.symm g₀ ∈ U_cl := by
      change l2EuclidOneEquivReal (l2EuclidOneEquivReal.symm g₀) ∈ W
      simpa using hg₀_mem
    rw [hbot, Submodule.mem_bot] at hsymm_mem
    exact hg₀_ne (l2EuclidOneEquivReal.symm.injective (hsymm_mem.trans (map_zero _).symm))
  have hU_cl_top : U_cl = ⊤ :=
    (affineInvariant_eq_top_or_bot hU_cl_closed hU_cl_aff).resolve_right hU_cl_ne_bot
  rw [Submodule.eq_top_iff']
  intro g
  have hmem : l2EuclidOneEquivReal.symm g ∈ U_cl := hU_cl_top ▸ Submodule.mem_top
  change l2EuclidOneEquivReal (l2EuclidOneEquivReal.symm g) ∈ W at hmem
  simpa using hmem

/-- Density form of the general approximation criterion: if some nonzero function in
$L_2(\mathbb{R})$ can be approximated in $L_2(\mathbb{R})$ by elements of
`generalNeuralNetSubmodule σ`, then `generalNeuralNetSubmodule σ` is dense in $L_2(\mathbb{R})$. -/
theorem dense_generalNeuralNetSubmodule_of_exists_closure_ne_zero
    {σ : ℝ → ℝ}
    (h : ∃ g ∈ (generalNeuralNetSubmodule σ).topologicalClosure, g ≠ 0) :
    Dense (generalNeuralNetSubmodule σ : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_generalNeuralNetSubmodule_eq_top_of_exists_closure_ne_zero h

/-- Direct membership form of the general approximation criterion: if
`generalNeuralNetSubmodule σ` contains at least one nonzero function in $L_2(\mathbb{R})$, then it
is dense in $L_2(\mathbb{R})$. -/
theorem dense_generalNeuralNetSubmodule_of_exists_ne_zero
    {σ : ℝ → ℝ}
    (h : ∃ g ∈ generalNeuralNetSubmodule σ, g ≠ 0) :
    Dense (generalNeuralNetSubmodule σ : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rcases h with ⟨g, hg_mem, hg_ne⟩
  exact dense_generalNeuralNetSubmodule_of_exists_closure_ne_zero
    ⟨g, (generalNeuralNetSubmodule σ).le_topologicalClosure hg_mem, hg_ne⟩

/-- The rectified linear unit activation function $\mathrm{ReLU}(x) = \max\{0, x\}$. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Unfolding identity for `relu`. -/
theorem relu_def (x : ℝ) : relu x = max 0 x := by rfl

/-- $\mathrm{ReLU}$ does not belong to $L_2(\mathbb{R})$. -/
theorem not_memLp_relu_two : ¬ MemLp relu 2 (volume : Measure ℝ) := by
  intro hmem
  have hsub : eLpNorm (Set.indicator (Set.Ici (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))) 2 volume ≤
      eLpNorm relu 2 volume := by
    refine eLpNorm_mono (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
      fun x ↦ ?_
    by_cases hx : x ∈ Set.Ici (1 : ℝ)
    · have hx1 : 1 ≤ x := hx
      rw [Set.indicator_of_mem hx, Real.norm_of_nonneg zero_le_one, relu_def,
        max_eq_right (by linarith), Real.norm_of_nonneg (by linarith)]
      exact hx1
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have hind : eLpNorm (Set.indicator (Set.Ici (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))) 2 volume = ⊤ := by
    rw [eLpNorm_indicator_const measurableSet_Ici.nullMeasurableSet (by norm_num)
      ENNReal.ofNat_ne_top]
    simp [Real.volume_Ici]
  have hlt := hmem.eLpNorm_lt_top
  rw [hind] at hsub
  exact not_top_lt (lt_of_le_of_lt hsub hlt)

/-- The four-neuron $\mathrm{ReLU}$ hat function
$(\mathrm{ReLU}(x) - \mathrm{ReLU}(x + 1)) - (\mathrm{ReLU}(x + 1) - \mathrm{ReLU}(x + 2))$. -/
def reluHat (x : ℝ) : ℝ :=
  (relu x - relu (x + 1)) - (relu (x + 1) - relu (x + 2))

/-- Unfolding identity for `reluHat`. -/
theorem reluHat_def (x : ℝ) :
    reluHat x = (relu x - relu (x + 1)) - (relu (x + 1) - relu (x + 2)) := by rfl

/-- On $(-\infty, -2]$, `reluHat` vanishes identically. -/
theorem reluHat_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : reluHat x = 0 := by
  simp only [reluHat_def, relu_def, max_eq_left (by linarith : x ≤ 0),
    max_eq_left (by linarith : x + 1 ≤ 0), max_eq_left (by linarith : x + 2 ≤ 0)]
  ring

/-- On $[-2, -1]$, `reluHat x = x + 2`. -/
theorem reluHat_of_neg_two_le_of_le_neg_one {x : ℝ} (hx₁ : -2 ≤ x) (hx₂ : x ≤ -1) :
    reluHat x = x + 2 := by
  simp only [reluHat_def, relu_def, max_eq_left (by linarith : x ≤ 0),
    max_eq_left (by linarith : x + 1 ≤ 0), max_eq_right (by linarith : 0 ≤ x + 2)]
  ring

/-- On $[-1, 0]$, `reluHat x = -x`. -/
theorem reluHat_of_neg_one_le_of_le_zero {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 0) :
    reluHat x = -x := by
  simp only [reluHat_def, relu_def, max_eq_left hx₂,
    max_eq_right (by linarith : 0 ≤ x + 1), max_eq_right (by linarith : 0 ≤ x + 2)]
  ring

/-- On $[0, \infty)$, `reluHat` vanishes identically. -/
theorem reluHat_of_zero_le {x : ℝ} (hx : 0 ≤ x) : reluHat x = 0 := by
  simp only [reluHat_def, relu_def, max_eq_right hx,
    max_eq_right (by linarith : 0 ≤ x + 1), max_eq_right (by linarith : 0 ≤ x + 2)]
  ring

/-- Exact piecewise linear formula for `reluHat` across $\mathbb{R}$. -/
theorem reluHat_eq_piecewise (x : ℝ) :
    reluHat x =
      if x ≤ -2 then 0
      else if x ≤ -1 then x + 2
      else if x ≤ 0 then -x
      else 0 := by
  split_ifs with h₁ h₂ h₃
  · exact reluHat_of_le_neg_two h₁
  · exact reluHat_of_neg_two_le_of_le_neg_one (by linarith) h₂
  · exact reluHat_of_neg_one_le_of_le_zero (by linarith) h₃
  · exact reluHat_of_zero_le (by linarith)

private lemma continuous_reluHat : Continuous reluHat := by
  unfold reluHat relu
  fun_prop

private lemma hasCompactSupport_reluHat : HasCompactSupport reluHat := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 0))
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [Set.mem_Icc, not_and_or] at hnot
  rcases hnot with hlt | hgt
  · exact hx (reluHat_of_le_neg_two (by linarith))
  · exact hx (reluHat_of_zero_le (by linarith))

/-- The $\mathrm{ReLU}$ hat function `reluHat` belongs to $L_2(\mathbb{R})$. -/
theorem memLp_reluHat_two : MemLp reluHat 2 (volume : Measure ℝ) :=
  continuous_reluHat.memLp_of_hasCompactSupport hasCompactSupport_reluHat

/-- The $L_2(\mathbb{R})$ equivalence class of `reluHat` is nonzero. -/
theorem toLp_reluHat_ne_zero : memLp_reluHat_two.toLp reluHat ≠ 0 := by
  intro hzero
  have hae : reluHat =ᵐ[volume] (0 : ℝ → ℝ) :=
    memLp_reluHat_two.coeFn_toLp.symm.trans ((congr_arg (⇑) hzero).eventuallyEq.trans
      (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)))
  have hsub : ∀ᵐ x ∂volume, x ∈ Set.Icc (-3 / 2 : ℝ) (-1 / 2 : ℝ) → False := by
    filter_upwards [hae] with x hx hxI
    rcases hxI with ⟨hx₁, hx₂⟩
    have hpos : 0 < reluHat x := by
      by_cases hmid : x ≤ -1
      · rw [reluHat_of_neg_two_le_of_le_neg_one (by linarith) hmid]; linarith
      · rw [reluHat_of_neg_one_le_of_le_zero (by linarith) (by linarith)]; linarith
    exact hpos.ne' hx
  have hvol0 : volume (Set.Icc (-3 / 2 : ℝ) (-1 / 2 : ℝ)) = 0 := by
    have hset : {x : ℝ | ¬(x ∈ Set.Icc (-3 / 2 : ℝ) (-1 / 2 : ℝ) → False)} =
        Set.Icc (-3 / 2 : ℝ) (-1 / 2 : ℝ) := by ext x; simp
    rw [← hset, ← ae_iff]
    exact hsub
  rw [Real.volume_Icc] at hvol0
  norm_num at hvol0

/-- The $L_2(\mathbb{R})$ class of `reluHat` lies in `generalNeuralNetSubmodule relu`. -/
theorem toLp_reluHat_mem_generalNeuralNetSubmodule_relu :
    memLp_reluHat_two.toLp reluHat ∈ generalNeuralNetSubmodule relu := by
  refine ⟨3, ![1, -2, 1], ![0, -1, -2], ![1, 1, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  filter_upwards [memLp_reluHat_two.coeFn_toLp] with x hx
  rw [hx, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_mul, sub_zero, sub_neg_eq_add, reluHat_def]
  ring

/-- The topological closure in $L_2(\mathbb{R})$ of the submodule of square-integrable
one-hidden-layer $\mathrm{ReLU}$ neural networks equals $L_2(\mathbb{R})$. -/
theorem topologicalClosure_generalNeuralNetSubmodule_relu_eq_top :
    (generalNeuralNetSubmodule relu).topologicalClosure = ⊤ :=
  topologicalClosure_generalNeuralNetSubmodule_eq_top_of_exists_closure_ne_zero
    ⟨memLp_reluHat_two.toLp reluHat,
      (generalNeuralNetSubmodule relu).le_topologicalClosure
        toLp_reluHat_mem_generalNeuralNetSubmodule_relu,
      toLp_reluHat_ne_zero⟩

/-- One-hidden-layer $\mathrm{ReLU}$ neural networks belonging to $L_2(\mathbb{R})$ are dense in
$L_2(\mathbb{R})$. -/
theorem dense_generalNeuralNetSubmodule_relu :
    Dense (generalNeuralNetSubmodule relu : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_generalNeuralNetSubmodule_relu_eq_top

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Pure translation operator $x \mapsto f(x - \theta)$ on $L_2(\mathbb{R})$, matching classical
Wiener translation networks $\sum_{i=1}^N \lambda_i f(x - \theta_i)$. -/
def translate1D (θ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  affineAtom1D f 1 θ one_ne_zero

/-- Unfolding identity for `translate1D`. -/
theorem translate1D_def (θ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    translate1D θ f = affineAtom1D f 1 θ one_ne_zero := by rfl

/-- Sharpness of the nonzero-activation hypothesis $f \neq 0$ in universal approximation: for
$f = 0$, `neuralNetSet 0 = {0}`. -/
@[simp, grind =]
theorem neuralNetSet_zero : neuralNetSet 0 = ({0} : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  ext g
  simp only [mem_neuralNetSet_iff, Set.mem_singleton_iff, affineAtom1D_zero, smul_zero,
    Finset.sum_const_zero]
  exact ⟨fun ⟨_, _, _, _, _, hg⟩ ↦ hg, fun hg ↦ ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun i ↦ Fin.elim0 i, hg⟩⟩

/-- Sharpness of $f \neq 0$: `neuralNetSet 0` is not dense in $L_2(\mathbb{R})$. -/
theorem not_dense_neuralNetSet_zero : ¬ Dense (neuralNetSet 0) := by
  rw [neuralNetSet_zero]
  intro hdense
  have hcl : closure ({0} : Set (Lp ℝ 2 (volume : Measure ℝ))) = {0} :=
    isClosed_singleton.closure_eq
  have hmem := hdense.closure_eq ▸ Set.mem_univ (memLp_reluHat_two.toLp reluHat)
  rw [hcl, Set.mem_singleton_iff] at hmem
  exact toLp_reluHat_ne_zero hmem

private lemma fourierInv_even_im_eq_zero {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ_even : ∀ ξ, φ (-ξ) = φ ξ)
    (hφ_real : ∀ ξ, (φ ξ).im = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (𝓕⁻ φ x).im = 0 := by
  have heq : 𝓕⁻ φ x = 𝓕⁻ (fun ξ ↦ φ (-ξ)) (-x) := by
    simp only [Real.fourierInv_eq]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • φ ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    rw [← hneg]
    congr 1 with ξ
    rw [inner_neg_left, inner_neg_right]
  have hconj : star (𝓕⁻ φ x) = 𝓕⁻ φ x := by
    conv_rhs => rw [heq]
    rw [RCLike.star_def, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
    congr 1 with ξ
    rw [hφ_even, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    · simp only [Real.fourierChar_apply, ← Complex.exp_conj, inner_neg_right, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf
    · exact Complex.ext rfl (by simp [hφ_real ξ])
  have him := congr_arg Complex.im hconj
  rw [RCLike.star_def, Complex.conj_im] at him
  linarith

private lemma coeFn_fourierInv_toLp {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ₁ : Integrable φ volume) (hφ₂ : MemLp φ 2 volume) :
    ⇑(𝓕⁻ (hφ₂.toLp φ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      𝓕⁻ φ := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hφ₁.continuous_fourierInv.locallyIntegrable
    fun ψ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hφ₁ hφ₂.coeFn_toLp ψ

private lemma exists_real_L2_with_fourierL2Real_eq_indicator {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_symm : ∀ ξ, -ξ ∈ S ↔ ξ ∈ S) (hS_fin : volume S ≠ ⊤) :
    ∃ u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      fourierL2Real u = indicatorConstLp 2 hS_meas hS_fin (1 : ℂ) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  have hφ_int : Integrable φ volume :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin)
  have hφ_mem2 : MemLp φ 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℂ) (Or.inr hS_fin)
  have hφ_even : ∀ ξ, φ (-ξ) = φ ξ := fun ξ ↦ by
    dsimp only [φ]
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem ((hS_symm ξ).mpr hξ)]
    · rw [Set.indicator_of_notMem hξ,
        Set.indicator_of_notMem (fun hneg ↦ hξ ((hS_symm ξ).mp hneg))]
  have hφ_real : ∀ ξ, (φ ξ).im = 0 := fun ξ ↦ by
    by_cases hξ : ξ ∈ S <;> simp [φ, hξ]
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    indicatorConstLp 2 hS_meas hS_fin (1 : ℂ)
  have hg_toLp : g = hφ_mem2.toLp φ := rfl
  let h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕⁻ g
  have hh_coe : ⇑h =ᵐ[volume] 𝓕⁻ φ := by
    change ⇑(𝓕⁻ g : Lp ℂ 2 _) =ᵐ[volume] 𝓕⁻ φ
    rw [hg_toLp]
    exact coeFn_fourierInv_toLp hφ_int hφ_mem2
  have him_zero : imL2 h = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_imL2 h, hh_coe, Lp.coeFn_zero ℝ 2 volume] with x him hx hz
    rw [him, hx, fourierInv_even_im_eq_zero hφ_even hφ_real x, hz]
    rfl
  have hh_real : toComplexL2 (reL2 h) = h := by
    have hdecomp := toComplexL2_reL2_add_I_smul_toComplexL2_imL2 h
    rwa [him_zero, map_zero, smul_zero, add_zero] at hdecomp
  refine ⟨reL2 h, ?_⟩
  rw [fourierL2Real_def, hh_real]
  exact FourierTransform.fourier_fourierInv_eq g

/-- Sharpness of `IsAffineInvariant` versus `IsTranslationInvariant`: in every positive dimension
$n \ge 1$, the spectral subspace `zeroFourierSubspace (Metric.ball 0 1)` is closed and
translation-invariant, yet strictly between $\bot$ and $\top$, and hence is not
affine-invariant. -/
theorem zeroFourierSubspace_ball_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (zeroFourierSubspace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
      Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) ∧
    IsTranslationInvariant (zeroFourierSubspace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
    zeroFourierSubspace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ ∧
    zeroFourierSubspace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊥ := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hfinrank : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp; omega
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hfinrank
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
  refine ⟨isClosed_zeroFourierSubspace B, isTranslationInvariant_zeroFourierSubspace B, ?_, ?_⟩
  · intro htop
    obtain ⟨u₁, hu₁⟩ := exists_real_L2_with_fourierL2Real_eq_indicator
      (S := B) measurableSet_ball (fun ξ ↦ by simp [B]) measure_ball_lt_top.ne
    have hu₁_mem : u₁ ∈ zeroFourierSubspace B := htop ▸ Submodule.mem_top
    have hcoe₁ : ⇑(fourierL2Real u₁) =ᵐ[volume] B.indicator fun _ ↦ (1 : ℂ) := by
      rw [hu₁]; exact indicatorConstLp_coeFn
    have hae_notMem : ∀ᵐ ξ ∂volume, ξ ∉ B := by
      filter_upwards [mem_zeroFourierSubspace.mp hu₁_mem, hcoe₁] with ξ hzero hind hξB
      have hz := hzero hξB
      rw [hind, Set.indicator_of_mem hξB] at hz
      exact one_ne_zero hz
    have hB_zero : volume B = 0 := by
      have hset : {ξ : EuclideanSpace ℝ (Fin n) | ¬ξ ∉ B} = B := by ext ξ; simp
      rwa [ae_iff, hset] at hae_notMem
    exact hB_pos.ne' hB_zero
  · intro hbot
    let A : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 2 \ B
    have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hA_symm : ∀ ξ : EuclideanSpace ℝ (Fin n), -ξ ∈ A ↔ ξ ∈ A := fun ξ ↦ by simp [A, B]
    have hA_fin : volume A ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
    have hA_pos : 0 < volume A := by
      rw [pos_iff_ne_zero]
      intro hA_zero
      have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 ⊆ B ∪ A := fun x hx ↦
        by_cases (fun hxB : x ∈ B ↦ Or.inl hxB) (fun hxB ↦ Or.inr ⟨hx, hxB⟩)
      have hle : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) ≤ volume B :=
        (measure_mono hcov).trans ((measure_union_le B A).trans_eq (by rw [hA_zero, add_zero]))
      have hvol2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) =
          ENNReal.ofReal (2 ^ n) * volume B := by
        rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) (by norm_num),
          finrank_euclideanSpace_fin]
      have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (2 ^ n) := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
        linarith
      have hgt : volume B < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) := by
        rw [hvol2, mul_comm]
        conv_lhs => rw [← mul_one (volume B)]
        exact ENNReal.mul_lt_mul_right hB_pos.ne' measure_ball_lt_top.ne hgt1
      exact (not_le_of_gt hgt) hle
    obtain ⟨u₂, hu₂⟩ := exists_real_L2_with_fourierL2Real_eq_indicator hA_meas hA_symm hA_fin
    have hcoe₂ : ⇑(fourierL2Real u₂) =ᵐ[volume] A.indicator fun _ ↦ (1 : ℂ) := by
      rw [hu₂]; exact indicatorConstLp_coeFn
    have hu₂_mem : u₂ ∈ zeroFourierSubspace B := by
      rw [mem_zeroFourierSubspace]
      filter_upwards [hcoe₂] with ξ hind hξB
      rw [hind, Set.indicator_of_notMem (fun hξA : ξ ∈ A ↦ hξA.2 hξB)]
    rw [hbot, Submodule.mem_bot] at hu₂_mem
    have hz_ae : ⇑(fourierL2Real u₂) =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [hu₂_mem, fourierL2Real_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    have hae_notMem : ∀ᵐ ξ ∂volume, ξ ∉ A := by
      filter_upwards [hcoe₂, hz_ae] with ξ hind hz hξA
      rw [Set.indicator_of_mem hξA] at hind
      exact one_ne_zero (hind.symm.trans hz)
    have hA_zero : volume A = 0 := by
      have hset : {ξ : EuclideanSpace ℝ (Fin n) | ¬ξ ∉ A} = A := by ext ξ; simp
      rwa [ae_iff, hset] at hae_notMem
    exact hA_pos.ne' hA_zero

/-- Consequently, in every dimension $n \ge 1$, `zeroFourierSubspace (Metric.ball 0 1)` is not
affine-invariant. -/
theorem not_isAffineInvariant_zeroFourierSubspace_ball {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsAffineInvariant (zeroFourierSubspace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  intro haff
  obtain ⟨hcl, _, hne_top, hne_bot⟩ := zeroFourierSubspace_ball_nontrivial hn
  rcases affineInvariant_eq_top_or_bot hcl haff with htop | hbot
  · exact hne_top htop
  · exact hne_bot hbot

/-- Concrete non-vacuity witness showing that affine neural networks strictly generalize pure
translation networks in $L_2(\mathbb{R})$: there exists a nonzero activation function
$f \in L_2(\mathbb{R})$ whose affine neural networks `neuralNetSet f` are dense in
$L_2(\mathbb{R})$, whereas the linear span of its pure translates
$\{x \mapsto f(x - \theta) : \theta \in \mathbb{R}\}$ is not dense in $L_2(\mathbb{R})$. -/
theorem exists_activation_dense_neuralNetSet_not_dense_translations :
    ∃ f : Lp ℝ 2 (volume : Measure ℝ),
      f ≠ 0 ∧ Dense (neuralNetSet f) ∧
        ¬ Dense (Submodule.span ℝ {g | ∃ θ : ℝ, g = translate1D θ f} :
          Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  let U₀ : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
    zeroFourierSubspace (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
  obtain ⟨hcl, htrans, hne_top, hne_bot⟩ := zeroFourierSubspace_ball_nontrivial (n := 1) le_rfl
  obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff U₀).mp hne_bot
  let f : Lp ℝ 2 (volume : Measure ℝ) := l2EuclidOneEquivReal u
  have hf_ne : f ≠ 0 := fun h0 ↦
    hu_ne (l2EuclidOneEquivReal.injective (h0.trans (map_zero _).symm))
  refine ⟨f, hf_ne, dense_neuralNetSet hf_ne, ?_⟩
  let W : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
    U₀.map l2EuclidOneEquivReal.toLinearEquiv.toLinearMap
  have hspan_le : Submodule.span ℝ {g | ∃ θ : ℝ, g = translate1D θ f} ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨θ, rfl⟩
    let vθ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ θ
    refine ⟨translateL2 vθ u, isTranslationInvariant_iff.mp htrans u hu_mem vθ, ?_⟩
    change l2EuclidOneEquivReal (translateL2 vθ u) = translate1D θ f
    apply Lp.ext
    filter_upwards [coeFn_l2EuclidOneEquivReal (translateL2 vθ u),
      measurePreserving_euclidOneToRealEquiv_symm.quasiMeasurePreserving.ae_eq_comp
        (coeFn_translateL2 vθ u),
      coeFn_affineAtom1D f 1 θ one_ne_zero,
      (qmp_affine1D θ one_ne_zero).ae_eq_comp (coeFn_l2EuclidOneEquivReal u)] with x h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₂ h₄
    have h₂' : (translateL2 vθ u) (WithLp.toLp 2 fun _ : Fin 1 ↦ x) =
        u ((WithLp.toLp 2 fun _ : Fin 1 ↦ x) - vθ) := h₂
    have hsub_eq : (WithLp.toLp 2 fun _ : Fin 1 ↦ x) - vθ =
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 * x - θ) := by
      ext i; simp [vθ]
    rw [h₁, h₂', hsub_eq, translate1D_def, h₃, h₄]
  have hW_closed : IsClosed (W : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
    have himg : (W : Set (Lp ℝ 2 (volume : Measure ℝ))) =
        l2EuclidOneEquivReal.toHomeomorph '' (U₀ : Set _) := by
      ext y; rfl
    rw [himg]
    exact l2EuclidOneEquivReal.toHomeomorph.isClosed_image.mpr hcl
  intro hdense
  apply hne_top
  rw [Submodule.eq_top_iff']
  intro w
  have hw_univ : l2EuclidOneEquivReal w ∈
      closure (Submodule.span ℝ {g | ∃ θ : ℝ, g = translate1D θ f} : Set _) :=
    hdense.closure_eq ▸ Set.mem_univ _
  have hw_W : l2EuclidOneEquivReal w ∈ W :=
    closure_minimal hspan_le hW_closed hw_univ
  rcases hw_W with ⟨w', hw'_mem, hw'_eq⟩
  exact l2EuclidOneEquivReal.injective hw'_eq ▸ hw'_mem

end Papers.arxiv_2504_02445
