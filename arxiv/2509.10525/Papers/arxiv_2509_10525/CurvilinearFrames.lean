module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Pere, "On the compatibility
   conditions of finite deformations", arXiv:2509.10525 (v1), https://arxiv.org/abs/2509.10525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dual Curvilinear Coordinate Frames and Christoffel Symbols of the Second Kind

Curvilinear covariant and contravariant (reciprocal) basis frames in three-dimensional Euclidean
space, metric and reciprocal metric matrices, coordinate partial-derivative operators on vector and
matrix fields, Christoffel symbols of the second kind `Γ^N_{KJ} = (∂G_K/∂X^J) · G^N`, reciprocal
basis derivatives, and the bridge to `TauCeti.Manifold.christoffelOfJet`.

## Main declarations

- `Vec3`, `kron3`, `matrixCrossRight`, `partialVec3`, `partialMatrix3`: three-dimensional
  coordinate vectors, Kronecker delta, right tensor–vector cross product, and coordinate partial
  derivatives on vector and matrix fields.
- `DualFrame3`, `DualFrame3.basis_expand`, `DualFrame3.contra_expand`,
  `DualFrame3.metricMatrix`, `DualFrame3.contraMetricMatrix`,
  `DualFrame3.metricMatrix_inv`, `DualFrame3.cross_contra_dot_cross_cov`: dual covariant and
  contravariant curvilinear frames, completeness, metric inversion, and Lagrange cross-product
  contraction.
- `christoffelSecond`, `dCov_eq_sum_christoffel`, `dContra_eq_neg_sum_christoffel`,
  `partialVec3_contra_eq_neg_sum_christoffel`, `christoffelSecond_symm`,
  `christoffelSecond_coordinate_symm`, `metricDerivOfFrame`,
  `christoffelSecond_eq_christoffelOfJet`: Christoffel symbols of the second kind from basis
  derivatives, reciprocal-basis derivative formula, symmetry on torsion-free coordinate frames,
  and equivalence with `TauCeti.Manifold.christoffelOfJet`.
- `cylindricalDualFrame`, `cylindricalCovDeriv`, `cylindricalChristoffel`,
  `cylindricalChristoffelDeriv`, `christoffelSecond_cylindrical_eq`,
  `cylindricalChristoffel_nonzero`: non-degenerate cylindrical coordinate dual frame and
  Christoffel symbols on `ℝ³`.

## Source correspondence

- `PB_Cikk_en.tex` (`arXiv:2509.10525v1`):
  - Section 2, line 62 (`R = X^I G_I`): `DualFrame3`, `DualFrame3.basis_expand`,
    `DualFrame3.contra_expand`.
  - Section 3, lines 105–115 (`Γ^m_{li}` and `Γ^N_{KJ}`): `christoffelSecond`,
    `dCov_eq_sum_christoffel`, `dContra_eq_neg_sum_christoffel`,
    `partialVec3_contra_eq_neg_sum_christoffel`, `christoffelSecond_eq_christoffelOfJet`,
    `christoffelSecond_cylindrical_eq`.
-/

public section

namespace Papers.arxiv_2509_10525

open scoped Matrix

/-! ### Three-Dimensional Coordinate Vectors, Kronecker Delta, and Partial Derivatives -/

/-- Three-dimensional real coordinate vector space `ℝ³`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Kronecker delta on `Fin 3`, equal to `1` on the diagonal and `0` off the diagonal. -/
def kron3 (i j : Fin 3) : ℝ :=
  if i = j then 1 else 0

/-- Defining formula for `kron3`. -/
theorem kron3_def (i j : Fin 3) : kron3 i j = if i = j then 1 else 0 := by rfl

@[simp, grind =]
theorem kron3_self (i : Fin 3) : kron3 i i = 1 := by
  simp [kron3_def]

theorem kron3_of_ne {i j : Fin 3} (h : i ≠ j) : kron3 i j = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

theorem kron3_symm (i j : Fin 3) : kron3 i j = kron3 j i := by
  simp only [kron3_def, eq_comm]

theorem kron3_eq_one_apply (i j : Fin 3) :
    kron3 i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp [kron3_def, Matrix.one_apply]

theorem sum_kron3_mul (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ n : Fin 3, kron3 n i * f n = f i := by
  simp only [Fin.sum_univ_three, kron3_def]
  fin_cases i <;> dsimp <;> ring

theorem vecMulVec_mulVec_real (a b c : Vec3) :
    Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  ring

/-- Right cross product `T × v` of a `3 × 3` matrix `T` with a vector `v`, acting row-wise via
the three-dimensional cross product so that `(a ⊗ b) × c = a ⊗ (b × c)`. -/
def matrixCrossRight (T : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m q ↦ (T m ⨯₃ v) q

/-- Defining formula for `matrixCrossRight`. -/
theorem matrixCrossRight_def (T : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matrixCrossRight T v = Matrix.of fun m q ↦ (T m ⨯₃ v) q := by rfl

@[simp, grind =]
theorem matrixCrossRight_apply (T : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) (m q : Fin 3) :
    matrixCrossRight T v m q = (T m ⨯₃ v) q := by rfl

theorem matrixCrossRight_add_left (S T : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matrixCrossRight (S + T) v = matrixCrossRight S v + matrixCrossRight T v := by
  ext m q
  have hrow : (S + T) m = S m + T m := rfl
  rw [matrixCrossRight_apply, hrow, LinearMap.map_add₂]
  rfl

theorem matrixCrossRight_smul_left (c : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matrixCrossRight (c • T) v = c • matrixCrossRight T v := by
  ext m q
  have hrow : (c • T) m = c • T m := rfl
  rw [matrixCrossRight_apply, hrow, LinearMap.map_smul₂]
  rfl

theorem matrixCrossRight_sum_left {ι : Type*} (s : Finset ι)
    (T : ι → Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matrixCrossRight (∑ k ∈ s, T k) v = ∑ k ∈ s, matrixCrossRight (T k) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext m q
    change (crossProduct (0 : Vec3) v) q = 0
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, matrixCrossRight_add_left, ih, Finset.sum_insert ha]

@[simp]
theorem matrixCrossRight_vecMulVec (a b c : Vec3) :
    matrixCrossRight (Matrix.vecMulVec a b) c = Matrix.vecMulVec a (b ⨯₃ c) := by
  ext m q
  have hrow : Matrix.vecMulVec a b m = a m • b := by
    ext k
    simp [Matrix.vecMulVec_apply]
  rw [matrixCrossRight_apply, hrow, LinearMap.map_smul₂]
  simp [Matrix.vecMulVec_apply]

/-- Partial derivative `∂f/∂X^J` of a map `f : Vec3 → E` at `X` along coordinate axis `J`. -/
@[expose] noncomputable def partialVec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec3 → E) (J : Fin 3) (X : Vec3) : E :=
  fderiv ℝ f X (Pi.single J 1)

/-- Defining formula for `partialVec3`. -/
theorem partialVec3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec3 → E) (J : Fin 3) (X : Vec3) :
    partialVec3 f J X = fderiv ℝ f X (Pi.single J 1) := by rfl

/-- Entrywise partial derivative `∂T/∂X^K` of a `3 × 3` matrix field `T` along axis `K`. -/
noncomputable def partialMatrix3 (T : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3)
    (X : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ partialVec3 (fun Y ↦ T Y a b) K X

/-- Defining formula for `partialMatrix3`. -/
theorem partialMatrix3_def (T : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3) (X : Vec3) :
    partialMatrix3 T K X = Matrix.of fun a b ↦ partialVec3 (fun Y ↦ T Y a b) K X := by rfl

private lemma vec3_eq_sum_single (w : Vec3) :
    w = ∑ p : Fin 3, w p • Pi.single p (1 : ℝ) := by
  ext q
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases q <;> simp

/-- Coordinate-component evaluation of `partialVec3` for a differentiable `Vec3`-valued map. -/
theorem partialVec3_coord_apply {f : Vec3 → Vec3} {X : Vec3}
    (hf : DifferentiableAt ℝ f X) (p J : Fin 3) :
    partialVec3 (fun Y ↦ f Y p) J X = partialVec3 f J X p := by
  rw [partialVec3_def, partialVec3_def]
  have hproj : HasFDerivAt (fun Y ↦ f Y p)
      ((ContinuousLinearMap.proj p).comp (fderiv ℝ f X)) X :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) p).hasFDerivAt.comp X
      hf.hasFDerivAt
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Chain rule for `partialVec3` of a composite `Y ↦ h (x Y)`. -/
theorem partialVec3_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Vec3 → E} {x : Vec3 → Vec3} {X : Vec3}
    (hh : DifferentiableAt ℝ h (x X)) (hx : DifferentiableAt ℝ x X) (J : Fin 3) :
    partialVec3 (fun Y ↦ h (x Y)) J X =
      ∑ p : Fin 3, partialVec3 (fun Y ↦ x Y p) J X • partialVec3 h p (x X) := by
  rw [partialVec3_def]
  change fderiv ℝ (h ∘ x) X (Pi.single J 1) = _
  rw [fderiv_comp X hh hx, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [vec3_eq_sum_single (fderiv ℝ x X (Pi.single J 1))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, ← partialVec3_def, ← partialVec3_coord_apply hx p J, ← partialVec3_def]

private lemma hasFDerivAt_finset_sum_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → Vec3 → E} {f' : ι → Vec3 →L[ℝ] E} {X : Vec3}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) X) :
    HasFDerivAt (fun Y ↦ ∑ i ∈ s, f i Y) (∑ i ∈ s, f' i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : E) X
  | @insert a s ha ih =>
    have hadd : HasFDerivAt (fun Y ↦ f a Y + ∑ i ∈ s, f i Y)
        (f' a + ∑ i ∈ s, f' i) X :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfn : (fun Y ↦ ∑ i ∈ insert a s, f i Y) = fun Y ↦ f a Y + ∑ i ∈ s, f i Y := by
      ext Y
      exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact hadd

/-- Differentiability of a finite sum of maps on `Vec3`. -/
theorem diffAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → Vec3 → E} {X : Vec3}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) X) :
    DifferentiableAt ℝ (fun Y ↦ ∑ i ∈ s, f i Y) X :=
  (hasFDerivAt_finset_sum_aux s fun i hi ↦ (hf i hi).hasFDerivAt).differentiableAt

/-- Additivity of `partialVec3`. -/
theorem partialVec3_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Vec3 → E} {X : Vec3}
    (ha : DifferentiableAt ℝ a X) (hb : DifferentiableAt ℝ b X) (J : Fin 3) :
    partialVec3 (fun Y ↦ a Y + b Y) J X = partialVec3 a J X + partialVec3 b J X := by
  have hd : HasFDerivAt (fun Y ↦ a Y + b Y) (fderiv ℝ a X + fderiv ℝ b X) X :=
    ha.hasFDerivAt.add hb.hasFDerivAt
  rw [partialVec3_def, hd.fderiv, add_apply, ← partialVec3_def, ← partialVec3_def]

/-- Finite-sum linearity of `partialVec3`. -/
theorem partialVec3_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → Vec3 → E} {X : Vec3}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) X) (J : Fin 3) :
    partialVec3 (fun Y ↦ ∑ i ∈ s, f i Y) J X = ∑ i ∈ s, partialVec3 (f i) J X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [partialVec3_def, fderiv_const_apply]
  | @insert a s ha ih =>
    have hfn : (fun Y ↦ ∑ i ∈ insert a s, f i Y) = fun Y ↦ f a Y + ∑ i ∈ s, f i Y := by
      ext Y
      exact Finset.sum_insert ha
    have hs_diff : DifferentiableAt ℝ (fun Y ↦ ∑ i ∈ s, f i Y) X :=
      diffAt_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfn, partialVec3_add (hf a (Finset.mem_insert_self a s)) hs_diff J,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Product rule for `partialVec3` of scalar multiplication `Y ↦ c Y • v Y`. -/
theorem partialVec3_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Vec3 → ℝ} {v : Vec3 → E} {X : Vec3}
    (hc : DifferentiableAt ℝ c X) (hv : DifferentiableAt ℝ v X) (J : Fin 3) :
    partialVec3 (fun Y ↦ c Y • v Y) J X =
      partialVec3 c J X • v X + c X • partialVec3 v J X := by
  have hd : HasFDerivAt (fun Y ↦ c Y • v Y)
      (c X • fderiv ℝ v X + (fderiv ℝ c X).smulRight (v X)) X :=
    hc.hasFDerivAt.smul hv.hasFDerivAt
  rw [partialVec3_def, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    partialVec3_def, add_comm]

/-- Product rule for `partialVec3` of real multiplication `Y ↦ a Y * b Y`. -/
theorem partialVec3_mul {a b : Vec3 → ℝ} {X : Vec3}
    (ha : DifferentiableAt ℝ a X) (hb : DifferentiableAt ℝ b X) (J : Fin 3) :
    partialVec3 (fun Y ↦ a Y * b Y) J X =
      partialVec3 a J X * b X + a X * partialVec3 b J X := by
  have hd : HasFDerivAt (fun Y ↦ a Y * b Y)
      (a X • fderiv ℝ b X + b X • fderiv ℝ a X) X :=
    ha.hasFDerivAt.mul hb.hasFDerivAt
  rw [partialVec3_def, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialVec3_def]
  ring

/-- Product rule for `partialVec3` of the dot product `Y ↦ u Y ⬝ᵥ v Y`. -/
theorem partialVec3_dotProduct {u v : Vec3 → Vec3} {X : Vec3}
    (hu : DifferentiableAt ℝ u X) (hv : DifferentiableAt ℝ v X) (J : Fin 3) :
    partialVec3 (fun Y ↦ u Y ⬝ᵥ v Y) J X =
      partialVec3 u J X ⬝ᵥ v X + u X ⬝ᵥ partialVec3 v J X := by
  simp only [dotProduct]
  have hdu (k : Fin 3) : DifferentiableAt ℝ (fun Y ↦ u Y k) X :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).differentiableAt.comp X hu)
  have hdv (k : Fin 3) : DifferentiableAt ℝ (fun Y ↦ v Y k) X :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).differentiableAt.comp X hv)
  have hduv (k : Fin 3) : DifferentiableAt ℝ (fun Y ↦ u Y k * v Y k) X :=
    (hdu k).mul (hdv k)
  rw [partialVec3_finset_sum Finset.univ (fun k _ ↦ hduv k) J,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialVec3_mul (hdu k) (hdv k) J, partialVec3_coord_apply hu k J,
    partialVec3_coord_apply hv k J]

/-- Finite-sum linearity of `partialMatrix3`. -/
theorem partialMatrix3_finset_sum {ι : Type*} (s : Finset ι)
    {T : ι → Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {X : Vec3}
    (hT : ∀ i ∈ s, ∀ a b : Fin 3, DifferentiableAt ℝ (fun Y ↦ T i Y a b) X) (K : Fin 3) :
    partialMatrix3 (fun Y ↦ ∑ i ∈ s, T i Y) K X = ∑ i ∈ s, partialMatrix3 (T i) K X := by
  ext a b
  rw [partialMatrix3_def, Matrix.of_apply, Matrix.sum_apply]
  simp only [partialMatrix3_def, Matrix.of_apply]
  have hfn : (fun Y ↦ (∑ i ∈ s, T i Y) a b) = fun Y ↦ ∑ i ∈ s, T i Y a b := by
    ext Y
    exact Matrix.sum_apply a b s fun i ↦ T i Y
  rw [hfn]
  exact partialVec3_finset_sum s (fun i hi ↦ hT i hi a b) K

/-- Product rule for `partialMatrix3` of a dyadic product `Y ↦ u Y ⊗ v Y`. -/
theorem partialMatrix3_vecMulVec {u v : Vec3 → Vec3} {X : Vec3}
    (hu : DifferentiableAt ℝ u X) (hv : DifferentiableAt ℝ v X) (K : Fin 3) :
    partialMatrix3 (fun Y ↦ Matrix.vecMulVec (u Y) (v Y)) K X =
      Matrix.vecMulVec (partialVec3 u K X) (v X) +
        Matrix.vecMulVec (u X) (partialVec3 v K X) := by
  have hdu (a : Fin 3) : DifferentiableAt ℝ (fun Y ↦ u Y a) X :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).differentiableAt.comp X hu)
  have hdv (b : Fin 3) : DifferentiableAt ℝ (fun Y ↦ v Y b) X :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b).differentiableAt.comp X hv)
  ext a b
  simp only [partialMatrix3_def, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  rw [partialVec3_mul (hdu a) (hdv b) K, partialVec3_coord_apply hu a K,
    partialVec3_coord_apply hv b K]

/-- Symmetry of mixed second partial derivatives `∂_K ∂_J f = ∂_J ∂_K f` for `C²` maps. -/
theorem partialVec3_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec3 → E} {X : Vec3} (hf : ContDiffAt ℝ 2 f X) (J K : Fin 3) :
    partialVec3 (fun Y ↦ partialVec3 f J Y) K X =
      partialVec3 (fun Y ↦ partialVec3 f K Y) J X := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcalc (L M : Fin 3) :
      partialVec3 (fun Y ↦ partialVec3 f L Y) M X =
        fderiv ℝ (fderiv ℝ f) X (Pi.single M 1) (Pi.single L 1) := by
    rw [partialVec3_def]
    have hcomp :=
      (ContinuousLinearMap.apply ℝ E (Pi.single L 1)).hasFDerivAt.comp X hdf.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ E (Pi.single L 1)) ∘ fderiv ℝ f) X
      (Pi.single M 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hcalc J K, hcalc K J]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single K 1) (Pi.single J 1)

/-! ### Dual Curvilinear Frames and Reciprocal Cross-Product Contractions -/

/-- Dual pair of covariant basis vectors `cov I` (`G_I`) and contravariant (reciprocal) basis
vectors `contra J` (`G^J`) in `ℝ³` satisfying `G^J · G_I = δ^J_I`. -/
@[ext]
structure DualFrame3 where
  /-- Covariant basis vectors `G_I`. -/
  cov : Fin 3 → Vec3
  /-- Contravariant (reciprocal) basis vectors `G^J`. -/
  contra : Fin 3 → Vec3
  /-- Biorthogonality relation `G^J · G_I = δ^J_I`. -/
  dual_pair : ∀ J I : Fin 3, contra J ⬝ᵥ cov I = kron3 J I

namespace DualFrame3

theorem cov_dot_contra (F : DualFrame3) (I J : Fin 3) :
    F.cov I ⬝ᵥ F.contra J = kron3 I J := by
  rw [dotProduct_comm, F.dual_pair, kron3_symm]

private theorem covCols_mul_contraRows (F : DualFrame3) :
    Matrix.of (fun p N ↦ F.cov N p) * Matrix.of (fun N q ↦ F.contra N q) = 1 := by
  rw [← mul_eq_one_comm]
  ext J I
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  exact (F.dual_pair J I).trans (kron3_eq_one_apply J I)

/-- Sum of dyadic products `∑ N, G_N ⊗ G^N` equals the `3 × 3` identity matrix. -/
theorem sum_vecMulVec_cov_contra (F : DualFrame3) :
    ∑ N : Fin 3, Matrix.vecMulVec (F.cov N) (F.contra N) = 1 := by
  have h := F.covCols_mul_contraRows
  ext p q
  have hpq := congr_fun (congr_fun h p) q
  simpa [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] using hpq

/-- Completeness of the covariant basis: every vector `v` expands as `∑ N, (v · G^N) G_N`. -/
theorem basis_expand (F : DualFrame3) (v : Vec3) :
    v = ∑ N : Fin 3, (v ⬝ᵥ F.contra N) • F.cov N := by
  have h := congr_arg (fun M ↦ M *ᵥ v) F.sum_vecMulVec_cov_contra
  simp only [Matrix.sum_mulVec, vecMulVec_mulVec_real, Matrix.one_mulVec] at h
  conv_lhs => rw [← h]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [dotProduct_comm]

/-- Completeness of the contravariant basis: every vector `v` expands as `∑ N, (v · G_N) G^N`. -/
theorem contra_expand (F : DualFrame3) (v : Vec3) :
    v = ∑ N : Fin 3, (v ⬝ᵥ F.cov N) • F.contra N := by
  have h := congr_arg (fun M ↦ v ᵥ* M) F.sum_vecMulVec_cov_contra
  ext q
  have hq := congr_fun h q
  simp only [Matrix.vecMul_one] at hq
  rw [← hq]
  simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_three]
  ring

/-- Covariant metric matrix `g_{IJ} = G_I · G_J` of a dual frame. -/
def metricMatrix (F : DualFrame3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun I J ↦ F.cov I ⬝ᵥ F.cov J

/-- Defining formula for `DualFrame3.metricMatrix`. -/
theorem metricMatrix_def (F : DualFrame3) :
    F.metricMatrix = Matrix.of fun I J ↦ F.cov I ⬝ᵥ F.cov J := by rfl

@[simp, grind =]
theorem metricMatrix_apply (F : DualFrame3) (I J : Fin 3) :
    F.metricMatrix I J = F.cov I ⬝ᵥ F.cov J := by rfl

/-- Contravariant metric matrix `g^{IJ} = G^I · G^J` of a dual frame. -/
def contraMetricMatrix (F : DualFrame3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun I J ↦ F.contra I ⬝ᵥ F.contra J

/-- Defining formula for `DualFrame3.contraMetricMatrix`. -/
theorem contraMetricMatrix_def (F : DualFrame3) :
    F.contraMetricMatrix = Matrix.of fun I J ↦ F.contra I ⬝ᵥ F.contra J := by rfl

@[simp, grind =]
theorem contraMetricMatrix_apply (F : DualFrame3) (I J : Fin 3) :
    F.contraMetricMatrix I J = F.contra I ⬝ᵥ F.contra J := by rfl

theorem metricMatrix_mul_contraMetricMatrix (F : DualFrame3) :
    F.metricMatrix * F.contraMetricMatrix = 1 := by
  ext I K
  rw [Matrix.mul_apply, ← kron3_eq_one_apply, ← F.cov_dot_contra I K]
  conv_rhs => rw [F.contra_expand (F.cov I)]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, metricMatrix_apply, contraMetricMatrix_apply]

theorem isUnit_det_metricMatrix (F : DualFrame3) : IsUnit F.metricMatrix.det := by
  have hdet : F.metricMatrix.det * F.contraMetricMatrix.det = 1 := by
    rw [← Matrix.det_mul, F.metricMatrix_mul_contraMetricMatrix, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

theorem metricMatrix_inv (F : DualFrame3) : F.metricMatrix⁻¹ = F.contraMetricMatrix := by
  have h := F.metricMatrix_mul_contraMetricMatrix
  calc F.metricMatrix⁻¹ = F.metricMatrix⁻¹ * (F.metricMatrix * F.contraMetricMatrix) := by
          rw [h, mul_one]
    _ = F.contraMetricMatrix :=
          Matrix.nonsing_inv_mul_cancel_left F.metricMatrix F.contraMetricMatrix
            F.isUnit_det_metricMatrix

/-- Lagrange identity for reciprocal and covariant cross products:
`(G^J × G^K) · (G_P × G_Q) = δ^J_P δ^K_Q - δ^J_Q δ^K_P`. -/
theorem cross_contra_dot_cross_cov (F : DualFrame3) (J K P Q : Fin 3) :
    (F.contra J ⨯₃ F.contra K) ⬝ᵥ (F.cov P ⨯₃ F.cov Q) =
      kron3 J P * kron3 K Q - kron3 J Q * kron3 K P := by
  rw [cross_dot_cross, F.dual_pair, F.dual_pair, F.dual_pair, F.dual_pair]

end DualFrame3

/-! ### Christoffel Symbols of the Second Kind and Basis Derivatives -/

/-- Christoffel symbols of the second kind `Γ^N_{KJ} = (∂G_K/∂X^J) · G^N` associated with a dual
frame `F` and covariant-basis partial derivatives `dCov K J = ∂G_K/∂X^J`. -/
@[expose] def christoffelSecond (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3)
    (N K J : Fin 3) : ℝ :=
  dCov K J ⬝ᵥ F.contra N

/-- Defining formula for `christoffelSecond`. -/
theorem christoffelSecond_def (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3)
    (N K J : Fin 3) :
    christoffelSecond F dCov N K J = dCov K J ⬝ᵥ F.contra N := by rfl

/-- Expansion of covariant-basis partial derivatives in terms of Christoffel symbols:
`∂G_K/∂X^J = ∑ N, Γ^N_{KJ} G_N`. -/
theorem dCov_eq_sum_christoffel (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3) (K J : Fin 3) :
    dCov K J = ∑ N : Fin 3, christoffelSecond F dCov N K J • F.cov N :=
  F.basis_expand (dCov K J)

/-- Expansion of contravariant-basis partial derivatives from differentiated biorthogonality
`(∂G^J/∂X^K) · G_N + G^J · (∂G_N/∂X^K) = 0`, yielding `∂G^J/∂X^K = -∑ N, Γ^J_{NK} G^N`. -/
theorem dContra_eq_neg_sum_christoffel (F : DualFrame3) (dCov dContra : Fin 3 → Fin 3 → Vec3)
    (hdual_deriv : ∀ J N K : Fin 3, dContra J K ⬝ᵥ F.cov N + F.contra J ⬝ᵥ dCov N K = 0)
    (J K : Fin 3) :
    dContra J K = -∑ N : Fin 3, christoffelSecond F dCov J N K • F.contra N := by
  conv_lhs => rw [F.contra_expand (dContra J K)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  have h := eq_neg_of_add_eq_zero_left (hdual_deriv J N K)
  rw [dotProduct_comm (F.contra J), ← christoffelSecond_def] at h
  rw [h, neg_smul]

/-- Genuine calculus derivative of the reciprocal basis `X ↦ (F X).contra J` along `X^K`:
differentiating `(F Y).contra J · (F Y).cov N = δ^J_N` yields
`∂_K G^J = -∑ N, Γ^J_{NK} G^N`. -/
theorem partialVec3_contra_eq_neg_sum_christoffel {F : Vec3 → DualFrame3} {X : Vec3}
    (hcov : ∀ N : Fin 3, DifferentiableAt ℝ (fun Y ↦ (F Y).cov N) X)
    (hcontra : ∀ J : Fin 3, DifferentiableAt ℝ (fun Y ↦ (F Y).contra J) X)
    (J K : Fin 3) :
    partialVec3 (fun Y ↦ (F Y).contra J) K X =
      -∑ N : Fin 3,
        christoffelSecond (F X) (fun A B ↦ partialVec3 (fun Y ↦ (F Y).cov A) B X) J N K •
          (F X).contra N := by
  refine dContra_eq_neg_sum_christoffel (F X)
    (fun A B ↦ partialVec3 (fun Y ↦ (F Y).cov A) B X)
    (fun A B ↦ partialVec3 (fun Y ↦ (F Y).contra A) B X) (fun A N B ↦ ?_) J K
  have hconst : (fun Y ↦ (F Y).contra A ⬝ᵥ (F Y).cov N) = fun _ ↦ kron3 A N := by
    ext Y
    exact (F Y).dual_pair A N
  have hzero : partialVec3 (fun Y ↦ (F Y).contra A ⬝ᵥ (F Y).cov N) B X = 0 := by
    simp [hconst, partialVec3_def, fderiv_const_apply]
  rw [← partialVec3_dotProduct (hcontra A) (hcov N) B, hzero]

/-- Symmetry of Christoffel symbols `Γ^N_{KJ} = Γ^N_{JK}` when `∂G_K/∂X^J = ∂G_J/∂X^K`. -/
theorem christoffelSecond_symm (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3)
    {K J : Fin 3} (hsymm : dCov K J = dCov J K) (N : Fin 3) :
    christoffelSecond F dCov N K J = christoffelSecond F dCov N J K := by
  rw [christoffelSecond_def, christoffelSecond_def, hsymm]

/-- For any `C²` coordinate embedding `R : Vec3 → Vec3` generating covariant basis vectors
`G_K(Y) = ∂R/∂Y^K`, Clairaut's theorem implies `Γ^N_{KJ} = Γ^N_{JK}`. -/
theorem christoffelSecond_coordinate_symm {R : Vec3 → Vec3} {X : Vec3} (hR : ContDiffAt ℝ 2 R X)
    (F : DualFrame3) (N K J : Fin 3) :
    christoffelSecond F (fun A B ↦ partialVec3 (fun Y ↦ partialVec3 R A Y) B X) N K J =
      christoffelSecond F (fun A B ↦ partialVec3 (fun Y ↦ partialVec3 R A Y) B X) N J K :=
  christoffelSecond_symm F _ (partialVec3_comm hR K J) N

/-- Metric partial-derivative jet `∂_k g_{ij} = (∂_k g_i) · g_j + g_i · (∂_k g_j)` induced by
covariant-basis partial derivatives `dCov i k = ∂_k g_i`. -/
def metricDerivOfFrame (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3) (k i j : Fin 3) : ℝ :=
  dCov i k ⬝ᵥ F.cov j + F.cov i ⬝ᵥ dCov j k

/-- Defining formula for `metricDerivOfFrame`. -/
theorem metricDerivOfFrame_def (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3)
    (k i j : Fin 3) :
    metricDerivOfFrame F dCov k i j = dCov i k ⬝ᵥ F.cov j + F.cov i ⬝ᵥ dCov j k := by rfl

/-- Equivalence between the curvilinear basis formula `Γ^m_{ij} = (∂_j g_i) · g^m` and
`TauCeti.Manifold.christoffelOfJet` for the metric `g_{ij} = g_i · g_j` whenever the coordinate
frame is torsion-free (`dCov a b = dCov b a`). -/
theorem christoffelSecond_eq_christoffelOfJet (F : DualFrame3) (dCov : Fin 3 → Fin 3 → Vec3)
    (hsymm : ∀ a b : Fin 3, dCov a b = dCov b a) (m i j : Fin 3) :
    christoffelSecond F dCov m i j =
      TauCeti.Manifold.christoffelOfJet F.metricMatrix (metricDerivOfFrame F dCov) i j m := by
  rw [TauCeti.Manifold.christoffelOfJet_def, F.metricMatrix_inv]
  have hkoszul (l : Fin 3) :
      metricDerivOfFrame F dCov i j l + metricDerivOfFrame F dCov j i l -
          metricDerivOfFrame F dCov l i j =
        2 * (dCov i j ⬝ᵥ F.cov l) := by
    simp only [metricDerivOfFrame_def]
    rw [hsymm j i, hsymm l i, hsymm l j, dotProduct_comm (F.cov j) (dCov i l),
      dotProduct_comm (F.cov i) (dCov j l), dotProduct_comm (dCov i l) (F.cov j)]
    ring
  simp_rw [hkoszul, DualFrame3.contraMetricMatrix_apply]
  have hfactor :
      2⁻¹ * ∑ l : Fin 3, (F.contra m ⬝ᵥ F.contra l) * (2 * (dCov i j ⬝ᵥ F.cov l)) =
        ∑ l : Fin 3, (dCov i j ⬝ᵥ F.cov l) * (F.contra m ⬝ᵥ F.contra l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hfactor]
  have hexp := congr_arg (fun w ↦ w ⬝ᵥ F.contra m) (F.contra_expand (dCov i j))
  rw [christoffelSecond_def]
  rw [hexp, sum_dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (F.contra l)]

/-! ### Non-Degenerate Cylindrical Curvilinear Coordinate Frame on `ℝ³` -/

/-- Cylindrical curvilinear dual frame at radius `r ≠ 0` and angle `θ` in `ℝ³`, with
`g_0 = (cos θ, sin θ, 0)`, `g_1 = (-r sin θ, r cos θ, 0)`, `g_2 = (0, 0, 1)` and reciprocal basis
`g^0 = (cos θ, sin θ, 0)`, `g^1 = (-sin θ / r, cos θ / r, 0)`, `g^2 = (0, 0, 1)`. -/
noncomputable def cylindricalDualFrame (r θ : ℝ) (hr : r ≠ 0) : DualFrame3 where
  cov := ![![Real.cos θ, Real.sin θ, 0], ![-r * Real.sin θ, r * Real.cos θ, 0], ![0, 0, 1]]
  contra := ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ / r, Real.cos θ / r, 0], ![0, 0, 1]]
  dual_pair J I := by
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    fin_cases J <;> fin_cases I <;>
      simp [dotProduct, Fin.sum_univ_three, kron3_def]
    · linear_combination hsc
    · ring
    · ring
    · field_simp [hr]
      linear_combination hsc

/-- At `(r, θ) = (2, 0)`, the cylindrical dual frame has covariant vectors `(1,0,0), (0,2,0),
(0,0,1)` and reciprocal vectors `(1,0,0), (0, 1/2, 0), (0,0,1)`. -/
theorem cylindricalDualFrame_two_zero_cov :
    let F := cylindricalDualFrame 2 0 two_ne_zero
    F.cov 0 = ![1, 0, 0] ∧ F.cov 1 = ![0, 2, 0] ∧ F.cov 2 = ![0, 0, 1] ∧
      F.contra 0 = ![1, 0, 0] ∧ F.contra 1 = ![0, 1 / 2, 0] ∧ F.contra 2 = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;> simp [cylindricalDualFrame])

/-- Covariant-basis partial derivatives `∂_j g_l(r, θ, z)` of cylindrical coordinates. -/
noncomputable def cylindricalCovDeriv (r θ : ℝ) : Fin 3 → Fin 3 → Vec3 :=
  ![![![0, 0, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 0]],
    ![![-Real.sin θ, Real.cos θ, 0], ![-r * Real.cos θ, -r * Real.sin θ, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

/-- Christoffel symbols `Γ^m_{li}(r)` of cylindrical coordinates (`Γ^0_{11} = -r`,
`Γ^1_{01} = Γ^1_{10} = 1 / r`, and `0` otherwise). -/
noncomputable def cylindricalChristoffel (r : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, -r, 0], ![0, 0, 0]],
    ![![0, 1 / r, 0], ![1 / r, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]

/-- Defining formula for `cylindricalChristoffel`. -/
theorem cylindricalChristoffel_def (r : ℝ) :
    cylindricalChristoffel r =
      ![![![0, 0, 0], ![0, -r, 0], ![0, 0, 0]],
        ![![0, 1 / r, 0], ![1 / r, 0, 0], ![0, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]] := by
  rfl

/-- Partial derivatives `∂_p Γ^m_{li}(r)` of the cylindrical Christoffel symbols
(`∂_0 Γ^0_{11} = -1`, `∂_0 Γ^1_{01} = ∂_0 Γ^1_{10} = -1 / r^2`, and `0` otherwise). -/
noncomputable def cylindricalChristoffelDeriv (r : ℝ) :
    Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![-1, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
    ![![![0, 0, 0], ![-1 / r ^ 2, 0, 0], ![0, 0, 0]],
      ![![-1 / r ^ 2, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
    ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]]

/-- Defining formula for `cylindricalChristoffelDeriv`. -/
theorem cylindricalChristoffelDeriv_def (r : ℝ) :
    cylindricalChristoffelDeriv r =
      ![![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![-1, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
        ![![![0, 0, 0], ![-1 / r ^ 2, 0, 0], ![0, 0, 0]],
          ![![-1 / r ^ 2, 0, 0], ![0, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]],
        ![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]] := by
  rfl

/-- The Christoffel symbols computed from `cylindricalDualFrame` and `cylindricalCovDeriv` via
`christoffelSecond` match `cylindricalChristoffel r`. -/
theorem christoffelSecond_cylindrical_eq (r θ : ℝ) (hr : r ≠ 0) (m l i : Fin 3) :
    christoffelSecond (cylindricalDualFrame r θ hr) (cylindricalCovDeriv r θ) m l i =
      cylindricalChristoffel r m l i := by
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [christoffelSecond_def]
  fin_cases m <;> fin_cases l <;> fin_cases i <;>
    simp [cylindricalDualFrame, cylindricalCovDeriv, cylindricalChristoffel,
      dotProduct, Fin.sum_univ_three]
  · ring
  · ring
  · linear_combination -r * hsc
  · field_simp [hr]
    linear_combination hsc
  · field_simp [hr]
    linear_combination hsc
  · field_simp [hr]
    ring

/-- Non-degeneracy of the cylindrical witness at `r = 2`: both Christoffel symbols
(`Γ^0_{11} = -2`, `Γ^1_{01} = 1/2`) and their radial derivatives (`∂_r Γ^0_{11} = -1`,
`∂_r Γ^1_{01} = -1/4`) are strictly non-zero. -/
theorem cylindricalChristoffel_nonzero :
    cylindricalChristoffel 2 0 1 1 = -2 ∧
      cylindricalChristoffel 2 1 0 1 = 1 / 2 ∧
      cylindricalChristoffel 2 1 1 0 = 1 / 2 ∧
      cylindricalChristoffelDeriv 2 0 1 1 0 = -1 ∧
      cylindricalChristoffelDeriv 2 1 0 1 0 = -1 / 4 := by
  simp [cylindricalChristoffel, cylindricalChristoffelDeriv]
  norm_num

end Papers.arxiv_2509_10525
