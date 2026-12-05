module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Conservative, pressure-equilibrium-preserving discontinuous Galerkin method for
   compressible, multicomponent flows", arXiv:2501.12532, https://arxiv.org/abs/2501.12532.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12532/README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Data.Set.Restrict
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Polyhedral Discontinuous Galerkin Element, Mass Matrix, and Quadrature Projection

Formalization of elementwise discontinuous Galerkin spaces on bounded open convex polyhedral
cells `κ = openPolyhedron normals thresholds ⊆ EuclideanSpace ℝ (Fin d)`, symmetric positive
definite mass matrices via Gram matrices in `L²(κ)`, facet Gauss--Green divergence identities,
quadrature-based `L²` projection `Π_h = M⁻¹ V_qᵀ W`, constant reproduction, quadrature chain-rule
identity, and the concrete 1D unit-interval `P_1` element witness.

## Main declarations

* `PolyhedralDGElement`: `C¹` linearly independent partition-of-unity basis on a nonempty bounded
  open convex polyhedron with exact basis-integrating quadrature rule.
* `PolyhedralDGElement.massMatrix`, `isSymm_massMatrix`, `posDef_massMatrix`, `det_massMatrix_pos`,
  `isUnit_massMatrix`, `massMatrix_mul_inv`, `inv_mul_massMatrix`, `sum_massMatrix_col_eq_integral`.
* `PolyhedralDGElement.quadInterpMatrix`, `quadWeightMatrix`, `l2ProjVec`, `l2Proj`,
  `l2Proj_const`, `dot_massMatrix_l2Proj_eq_quad`, `dot_massMatrix_l2Proj_hasDerivAt`.
* `PolyhedralDGElement.facetIntegral`, `elem_divergence_const`, `elem_const_surface_normal_zero`.
* `unitIntervalP1Element`: concrete 1D `P_1` nodal element on `(0, 1)` with exact trapezoidal
  quadrature and explicit `2 × 2` mass matrix `[[1/3, 1/6], [1/6, 1/3]]`.

## Source correspondence

* Section 2.1 (`\label{sec:DG-discretization}`, L318–391) and Section 3.2
  (`\label{eq:L2-projection-quadrature}`,
  L786–818) of `PEP_journal_paper.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_12532

open Bornology MeasureTheory Matrix Module Set TauCeti
open scoped ENNReal

/-! ### Polyhedral DG element structure -/

/-- A polyhedral discontinuous Galerkin element on `EuclideanSpace ℝ (Fin d)` with `nf` facets,
`nb` basis functions, and `nq` quadrature nodes. -/
@[ext]
structure PolyhedralDGElement (d nf nb nq : ℕ) where
  /-- Outward unit facet normals `ν_f`. -/
  normals : Fin nf → EuclideanSpace ℝ (Fin d)
  /-- Half-space offsets `c_f` defining `{x | ⟪x, ν_f⟫ < c_f}`. -/
  thresholds : Fin nf → ℝ
  /-- Unit-norm condition `‖ν_f‖ = 1`. -/
  unitNormals : ∀ f : Fin nf, ‖normals f‖ = 1
  /-- Facet normals are pairwise distinct. -/
  pairwiseDistinct : Pairwise fun i j : Fin nf ↦ normals i ≠ normals j
  /-- Nonemptiness of the open cell `κ`. -/
  nonemptyCell : (openPolyhedron normals thresholds).Nonempty
  /-- Boundedness of the open cell `κ`. -/
  boundedCell : IsBounded (openPolyhedron normals thresholds)
  /-- Element basis functions `φ_k : ℝ^d → ℝ`. -/
  basis : Fin nb → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Continuous differentiability (`C¹`) of each basis function. -/
  contDiffBasis : ∀ k : Fin nb, ContDiff ℝ 1 (basis k)
  /-- Linear independence of the basis restricted to the open element `κ`. -/
  linearIndepOn :
    LinearIndependent ℝ (fun k : Fin nb ↦ (openPolyhedron normals thresholds).domRestrict (basis k))
  /-- Partition-of-unity property `∑_k φ_k(x) = 1`. -/
  partitionOfUnity : ∀ x : EuclideanSpace ℝ (Fin d), ∑ k : Fin nb, basis k x = 1
  /-- Quadrature node coordinates `x_{q,i}`. -/
  quadPts : Fin nq → EuclideanSpace ℝ (Fin d)
  /-- Quadrature weights `ω_{q,i}`. -/
  quadWeights : Fin nq → ℝ
  /-- Quadrature exactness on basis functions: `∑_q ω_q φ_k(x_q) = ∫_κ φ_k dx`. -/
  quadExactBasis : ∀ k : Fin nb,
    ∑ q : Fin nq, quadWeights q * basis k (quadPts q) =
      ∫ x in openPolyhedron normals thresholds, basis k x

namespace PolyhedralDGElement

variable {d nf nb nq : ℕ} (elem : PolyhedralDGElement d nf nb nq)

/-- Open polyhedral element domain `κ = openPolyhedron elem.normals elem.thresholds`. -/
noncomputable def cell : Set (EuclideanSpace ℝ (Fin d)) :=
  openPolyhedron elem.normals elem.thresholds

theorem cell_def : elem.cell = openPolyhedron elem.normals elem.thresholds := by rfl

/-- `f`-th boundary facet `Γ_f = polyhedronFacet elem.normals elem.thresholds f`. -/
noncomputable def facet (f : Fin nf) : Set (EuclideanSpace ℝ (Fin d)) :=
  polyhedronFacet elem.normals elem.thresholds f

theorem facet_def (f : Fin nf) :
    elem.facet f = polyhedronFacet elem.normals elem.thresholds f := by rfl

theorem isOpen_cell : IsOpen elem.cell :=
  isOpen_openPolyhedron elem.normals elem.thresholds

theorem measurableSet_cell : MeasurableSet elem.cell :=
  elem.isOpen_cell.measurableSet

theorem measurableSet_facet (f : Fin nf) : MeasurableSet (elem.facet f) :=
  measurableSet_polyhedronFacet elem.normals elem.thresholds f

theorem isFiniteMeasure_cell : IsFiniteMeasure (volume.restrict elem.cell) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact elem.boundedCell.measure_lt_top

/-- Evaluate a modal/nodal coefficient vector `uHat : Fin nb → Fin m → ℝ` at `x ∈ ℝ^d`. -/
def evalField {m : ℕ} (uHat : Fin nb → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin m → ℝ :=
  fun a ↦ ∑ k : Fin nb, elem.basis k x * uHat k a

@[simp, grind =]
theorem evalField_apply {m : ℕ} (uHat : Fin nb → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (a : Fin m) :
    elem.evalField uHat x a = ∑ k : Fin nb, elem.basis k x * uHat k a := by rfl

theorem evalField_const {m : ℕ} (c : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    elem.evalField (fun _ ↦ c) x = c := by
  ext a
  simp only [evalField_apply, ← Finset.sum_mul, elem.partitionOfUnity x, one_mul]

theorem differentiableAt_evalField {m : ℕ} (uHat : Fin nb → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (elem.evalField uHat) x := by
  rw [differentiableAt_pi]
  intro a
  have hs : DifferentiableAt ℝ (fun z ↦ ∑ k : Fin nb, elem.basis k z * uHat k a) x :=
    DifferentiableAt.fun_sum fun k _ ↦
      ((elem.contDiffBasis k).differentiable one_ne_zero x).mul_const (uHat k a)
  exact hs.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ elem.evalField_apply uHat z a)

theorem hasDerivAt_evalField_comp {m : ℕ} {uHat : ℝ → Fin nb → Fin m → ℝ}
    {duHat : Fin nb → Fin m → ℝ} {t : ℝ} (hu : HasDerivAt uHat duHat t)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ elem.evalField (uHat s) x) (elem.evalField duHat x) t := by
  rw [hasDerivAt_pi]
  intro a
  have hs : HasDerivAt (fun s ↦ ∑ k : Fin nb, elem.basis k x * uHat s k a)
      (∑ k : Fin nb, elem.basis k x * duHat k a) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasDerivAt (fun s ↦ uHat s k a) (duHat k a) t :=
      (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hu) k)) a
    simpa only [smul_eq_mul] using hk.const_mul (elem.basis k x)
  exact hs.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ elem.evalField_apply (uHat s) x a)

/-- Scalar `C¹` basis functions belong to `L²(κ)`. -/
theorem basis_memLp (k : Fin nb) : MemLp (elem.basis k) 2 (volume.restrict elem.cell) := by
  have hcomp : IsCompact (closure elem.cell) := elem.boundedCell.isCompact_closure
  have hcont : Continuous (elem.basis k) := (elem.contDiffBasis k).continuous
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict elem.cell) := elem.isFiniteMeasure_cell
  refine memLp_of_bounded (a := -C) (b := C) ?_ hcont.aestronglyMeasurable 2
  filter_upwards [ae_restrict_mem elem.measurableSet_cell] with x hx
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using hC x (subset_closure hx))

/-- `L²(κ)` embedding of the `k`-th basis function. -/
noncomputable def basisLp (k : Fin nb) : Lp ℝ 2 (volume.restrict elem.cell) :=
  (elem.basis_memLp k).toLp (elem.basis k)

private lemma coeFn_sum_ae {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ k ∈ s, f k)) =ᵐ[μ] fun x ↦ ∑ k ∈ s, (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hadd hsum
    simp only [Finset.sum_insert ha, Pi.add_apply] at hadd ⊢
    rw [hadd, hsum]

/-- Linear independence on the open cell `κ` lifts to linear independence in `L²(κ)`. -/
theorem linearIndependent_basisLp : LinearIndependent ℝ elem.basisLp := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hae_sum :
      (⇑(∑ k : Fin nb, c k • elem.basisLp k)) =ᵐ[volume.restrict elem.cell]
        fun z ↦ ∑ k : Fin nb, c k * elem.basis k z := by
    have hterm : ∀ k : Fin nb,
        (⇑(c k • elem.basisLp k)) =ᵐ[volume.restrict elem.cell]
          fun z ↦ c k * elem.basis k z := fun k ↦ by
      filter_upwards [Lp.coeFn_smul (c k) (elem.basisLp k),
        (elem.basis_memLp k).coeFn_toLp] with z h1 h2
      dsimp only [basisLp] at h1 ⊢
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [coeFn_sum_ae (volume.restrict elem.cell) Finset.univ
        (fun k ↦ c k • elem.basisLp k),
      Filter.eventually_all.2 hterm] with z hsum hts
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦ hts k
  have hae_zero :
      (fun z ↦ ∑ k : Fin nb, c k * elem.basis k z) =ᵐ[volume.restrict elem.cell] 0 := by
    have h0 : (⇑(∑ k : Fin nb, c k • elem.basisLp k)) =ᵐ[volume.restrict elem.cell] 0 := by
      rw [hc]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict elem.cell)
    exact hae_sum.symm.trans h0
  have hlin : (∑ k : Fin nb, c k • elem.cell.domRestrict (elem.basis k)) = 0 := by
    ext ⟨x, hx⟩
    by_contra hne
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ k : Fin nb, c k * elem.basis k z
    have hg_cont : Continuous g := by
      have hcont_sum : ∀ s : Finset (Fin nb),
          Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ k ∈ s, c k * elem.basis k z) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert k s hk ih =>
          simp_rw [Finset.sum_insert hk]
          exact (continuous_const.mul (elem.contDiffBasis k).continuous).add ih
      exact hcont_sum Finset.univ
    have hg_ne : g x ≠ 0 := by
      simpa [g, smul_eq_mul, Set.domRestrict_apply] using hne
    have hne_open : IsOpen {z | g z ≠ 0} :=
      (isClosed_singleton.preimage hg_cont).isOpen_compl
    have hU_open : IsOpen (elem.cell ∩ {z | g z ≠ 0}) :=
      elem.isOpen_cell.inter hne_open
    have hU_pos : 0 < volume (elem.cell ∩ {z | g z ≠ 0}) :=
      hU_open.measure_pos volume ⟨x, hx, hg_ne⟩
    have hU_zero : volume (elem.cell ∩ {z | g z ≠ 0}) = 0 := by
      have hnull : (volume.restrict elem.cell) {z | g z ≠ 0} = 0 :=
        MeasureTheory.ae_iff.1 hae_zero
      rwa [Measure.restrict_apply hne_open.measurableSet, Set.inter_comm] at hnull
    exact hU_pos.ne' hU_zero
  exact (Fintype.linearIndependent_iff.1 elem.linearIndepOn) c hlin

/-! ### Mass matrix `M_{ij} = ∫_κ φ_i φ_j dx` -/

/-- Element mass matrix `M_{ij} = ∫_κ φ_i(x) φ_j(x) dx`. -/
noncomputable def massMatrix : Matrix (Fin nb) (Fin nb) ℝ :=
  Matrix.of fun i j ↦ ∫ x in elem.cell, elem.basis i x * elem.basis j x

@[simp, grind =]
theorem massMatrix_apply (i j : Fin nb) :
    elem.massMatrix i j = ∫ x in elem.cell, elem.basis i x * elem.basis j x := by rfl

theorem massMatrix_eq_gram :
    elem.massMatrix = Matrix.gram ℝ elem.basisLp := by
  ext i j
  rw [massMatrix_apply, Matrix.gram_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(elem.basis_memLp i).coeFn_toLp,
    (elem.basis_memLp j).coeFn_toLp] with x hi hj
  dsimp only [basisLp]
  rw [hi, hj, Real.inner_apply]

/-- The mass matrix is symmetric (`Mᵀ = M`). -/
theorem isSymm_massMatrix : elem.massMatrix.IsSymm := by
  ext i j
  simp [massMatrix_apply, mul_comm]

/-- The mass matrix is symmetric positive definite (`PosDef M`) because `{φ_k}` is linearly
independent in `L²(κ)`. -/
theorem posDef_massMatrix : elem.massMatrix.PosDef := by
  rw [elem.massMatrix_eq_gram]
  exact Matrix.posDef_gram_of_linearIndependent elem.linearIndependent_basisLp

theorem det_massMatrix_pos : 0 < elem.massMatrix.det :=
  elem.posDef_massMatrix.det_pos

theorem isUnit_det_massMatrix : IsUnit elem.massMatrix.det :=
  elem.det_massMatrix_pos.ne'.isUnit

theorem isUnit_massMatrix : IsUnit elem.massMatrix :=
  elem.posDef_massMatrix.isUnit

@[simp]
theorem massMatrix_mul_inv : elem.massMatrix * elem.massMatrix⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ elem.isUnit_det_massMatrix

@[simp]
theorem inv_mul_massMatrix : elem.massMatrix⁻¹ * elem.massMatrix = 1 :=
  Matrix.nonsing_inv_mul _ elem.isUnit_det_massMatrix

theorem massMatrix_mulVec_inv (v : Fin nb → ℝ) :
    elem.massMatrix *ᵥ (elem.massMatrix⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, elem.massMatrix_mul_inv, Matrix.one_mulVec]

theorem inv_mulVec_massMatrix (v : Fin nb → ℝ) :
    elem.massMatrix⁻¹ *ᵥ (elem.massMatrix *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, elem.inv_mul_massMatrix, Matrix.one_mulVec]

theorem basis_integrable_mul (i j : Fin nb) :
    Integrable (fun x ↦ elem.basis i x * elem.basis j x) (volume.restrict elem.cell) :=
  (elem.basis_memLp i).integrable_mul (elem.basis_memLp j)

/-- Partition of unity implies `∑_j M_{ij} = ∫_κ φ_i(x) dx`. -/
theorem sum_massMatrix_col_eq_integral (i : Fin nb) :
    ∑ j : Fin nb, elem.massMatrix i j = ∫ x in elem.cell, elem.basis i x := by
  have hsum_int : ∀ s : Finset (Fin nb),
      ∑ j ∈ s, elem.massMatrix i j =
        ∫ x in elem.cell, ∑ j ∈ s, elem.basis i x * elem.basis j x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hfi : Integrable (fun x ↦ elem.basis i x * elem.basis j x)
          (volume.restrict elem.cell) := elem.basis_integrable_mul i j
      have hsi : Integrable (fun x ↦ ∑ k ∈ s, elem.basis i x * elem.basis k x)
          (volume.restrict elem.cell) := by
        clear ih hj
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ihs =>
          simp_rw [Finset.sum_insert hk]
          exact (elem.basis_integrable_mul i k).add ihs
      rw [Finset.sum_insert hj, ih, massMatrix_apply, ← integral_add hfi hsi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        exact (Finset.sum_insert (f := fun k ↦ elem.basis i x * elem.basis k x) hj).symm)
  rw [hsum_int Finset.univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, elem.partitionOfUnity x, mul_one]

theorem sum_massMatrix_row_eq_integral (j : Fin nb) :
    ∑ i : Fin nb, elem.massMatrix i j = ∫ x in elem.cell, elem.basis j x := by
  have hsym : ∀ i : Fin nb, elem.massMatrix i j = elem.massMatrix j i := fun i ↦ by
    simp [massMatrix_apply, mul_comm]
  simp_rw [hsym]
  exact elem.sum_massMatrix_col_eq_integral j

/-! ### Quadrature interpolation, weights, and `L²` projection -/

/-- Quadrature interpolation matrix `(V_q)_{qj} = φ_j(x_q)`. -/
def quadInterpMatrix : Matrix (Fin nq) (Fin nb) ℝ :=
  Matrix.of fun q j ↦ elem.basis j (elem.quadPts q)

@[simp, grind =]
theorem quadInterpMatrix_apply (q : Fin nq) (j : Fin nb) :
    elem.quadInterpMatrix q j = elem.basis j (elem.quadPts q) := by rfl

/-- Diagonal quadrature weight matrix `W = diag(ω_q)`. -/
def quadWeightMatrix : Matrix (Fin nq) (Fin nq) ℝ :=
  Matrix.diagonal elem.quadWeights

@[simp, grind =]
theorem quadWeightMatrix_apply (q₁ q₂ : Fin nq) :
    elem.quadWeightMatrix q₁ q₂ = if q₁ = q₂ then elem.quadWeights q₁ else 0 := by
  simp [quadWeightMatrix, Matrix.diagonal_apply]

/-- Scalar quadrature-based `L²` projection `Π_h f_q = M⁻¹ V_qᵀ W f_q`
(eq. `eq:L2-projection-quadrature`, L803). -/
noncomputable def l2ProjVec (f_q : Fin nq → ℝ) : Fin nb → ℝ :=
  elem.massMatrix⁻¹ *ᵥ (elem.quadInterpMatrixᵀ *ᵥ (elem.quadWeightMatrix *ᵥ f_q))

theorem l2ProjVec_def (f_q : Fin nq → ℝ) :
    elem.l2ProjVec f_q =
      elem.massMatrix⁻¹ *ᵥ (elem.quadInterpMatrixᵀ *ᵥ (elem.quadWeightMatrix *ᵥ f_q)) := by
  rfl

/-- Vector-valued quadrature-based `L²` projection applied componentwise over `Fin m`. -/
noncomputable def l2Proj {m : ℕ} (f_q : Fin nq → Fin m → ℝ) (k : Fin nb) (a : Fin m) : ℝ :=
  elem.l2ProjVec (fun q ↦ f_q q a) k

@[simp, grind =]
theorem l2Proj_apply {m : ℕ} (f_q : Fin nq → Fin m → ℝ) (k : Fin nb) (a : Fin m) :
    elem.l2Proj f_q k a = elem.l2ProjVec (fun q ↦ f_q q a) k := by rfl

theorem l2ProjVec_const (c : ℝ) :
    elem.l2ProjVec (fun _ ↦ c) = fun _ ↦ c := by
  have hW : elem.quadWeightMatrix *ᵥ (fun _ : Fin nq ↦ (1 : ℝ)) = elem.quadWeights := by
    ext q
    simp only [Matrix.mulVec, dotProduct, quadWeightMatrix_apply, mul_one]
    rw [Finset.sum_ite_eq]
    simp
  have h1 : elem.quadInterpMatrixᵀ *ᵥ (elem.quadWeightMatrix *ᵥ fun _ ↦ (1 : ℝ)) =
      elem.massMatrix *ᵥ fun _ ↦ (1 : ℝ) := by
    rw [hW]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, quadInterpMatrix_apply, mul_one]
    rw [elem.sum_massMatrix_col_eq_integral i, cell_def, ← elem.quadExactBasis i]
    refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  have hconst1 : elem.l2ProjVec (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    rw [l2ProjVec_def, h1, elem.inv_mulVec_massMatrix]
  have hlin : elem.l2ProjVec (fun _ ↦ c) = c • elem.l2ProjVec (fun _ ↦ (1 : ℝ)) := by
    have hsm : (fun _ : Fin nq ↦ c) = c • fun _ : Fin nq ↦ (1 : ℝ) := by
      ext q; simp
    rw [hsm, l2ProjVec_def, l2ProjVec_def, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  rw [hlin, hconst1]
  ext k; simp

/-- **Constant reproduction (`eq:L2-projection-quadrature`)**:
Exact basis integration and partition of unity guarantee `Π_h(c) = c` even for dense `M`. -/
@[simp]
theorem l2Proj_const {m : ℕ} (c : Fin m → ℝ) (k : Fin nb) :
    elem.l2Proj (fun _ ↦ c) k = c := by
  ext a
  rw [l2Proj_apply, l2ProjVec_const]

theorem l2Proj_add {m : ℕ} (f_q g_q : Fin nq → Fin m → ℝ) (k : Fin nb) :
    elem.l2Proj (f_q + g_q) k = elem.l2Proj f_q k + elem.l2Proj g_q k := by
  ext a
  have h : (fun q ↦ (f_q + g_q) q a) = (fun q ↦ f_q q a) + fun q ↦ g_q q a := rfl
  rw [l2Proj_apply, Pi.add_apply, l2Proj_apply, l2Proj_apply, l2ProjVec_def, l2ProjVec_def,
    l2ProjVec_def, h, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]

theorem l2Proj_smul {m : ℕ} (c : ℝ) (f_q : Fin nq → Fin m → ℝ) (k : Fin nb) :
    elem.l2Proj (c • f_q) k = c • elem.l2Proj f_q k := by
  ext a
  have h : (fun q ↦ (c • f_q) q a) = c • fun q ↦ f_q q a := rfl
  rw [l2Proj_apply, Pi.smul_apply, smul_eq_mul, l2Proj_apply, l2ProjVec_def, l2ProjVec_def,
    h, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- **Quadrature chain-rule identity (`eq:total-energy-integral-quadrature`, L809–810)**:
`∑_k (Π_h f_q)_k · (M d_t yHat)_k = ∑_q ω_q f_q · d_t y(x_q)` for any dense SPD mass matrix. -/
theorem dot_massMatrix_l2Proj_eq_quad {m : ℕ} (f_q : Fin nq → Fin m → ℝ)
    (dyHat : Fin nb → Fin m → ℝ) :
    (∑ k : Fin nb, elem.l2Proj f_q k ⬝ᵥ fun a ↦ ∑ j : Fin nb, elem.massMatrix k j * dyHat j a) =
      ∑ q : Fin nq, elem.quadWeights q *
        (f_q q ⬝ᵥ elem.evalField dyHat (elem.quadPts q)) := by
  have hcomp : ∀ a : Fin m,
      (∑ k : Fin nb, elem.l2Proj f_q k a * ∑ j : Fin nb, elem.massMatrix k j * dyHat j a) =
        ∑ q : Fin nq, elem.quadWeights q * (f_q q a * elem.evalField dyHat (elem.quadPts q) a) := by
    intro a
    set b : Fin nb → ℝ :=
      elem.quadInterpMatrixᵀ *ᵥ (elem.quadWeightMatrix *ᵥ fun q ↦ f_q q a)
    set d : Fin nb → ℝ := fun j ↦ dyHat j a
    have hM : (elem.massMatrix⁻¹ *ᵥ b) ⬝ᵥ (elem.massMatrix *ᵥ d) = b ⬝ᵥ d := by
      calc (elem.massMatrix⁻¹ *ᵥ b) ⬝ᵥ (elem.massMatrix *ᵥ d)
          = (b ᵥ* elem.massMatrix⁻¹ᵀ) ⬝ᵥ (elem.massMatrix *ᵥ d) := by
            rw [Matrix.vecMul_transpose]
        _ = b ⬝ᵥ (elem.massMatrix⁻¹ᵀ *ᵥ (elem.massMatrix *ᵥ d)) :=
            (Matrix.dotProduct_mulVec b elem.massMatrix⁻¹ᵀ (elem.massMatrix *ᵥ d)).symm
        _ = b ⬝ᵥ ((elem.massMatrixᵀ)⁻¹ *ᵥ (elem.massMatrix *ᵥ d)) := by
            rw [← Matrix.transpose_nonsing_inv]
        _ = b ⬝ᵥ (elem.massMatrix⁻¹ *ᵥ (elem.massMatrix *ᵥ d)) := by
            rw [elem.isSymm_massMatrix.eq]
        _ = b ⬝ᵥ d := by rw [elem.inv_mulVec_massMatrix]
    have hV : b ⬝ᵥ d =
        (elem.quadWeightMatrix *ᵥ fun q ↦ f_q q a) ⬝ᵥ (elem.quadInterpMatrix *ᵥ d) := by
      dsimp only [b]
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have hL : (∑ k : Fin nb, elem.l2Proj f_q k a *
          ∑ j : Fin nb, elem.massMatrix k j * dyHat j a) =
        (elem.massMatrix⁻¹ *ᵥ b) ⬝ᵥ (elem.massMatrix *ᵥ d) := by
      simp only [l2Proj_apply, l2ProjVec_def, b, d, dotProduct, Matrix.mulVec]
    rw [hL, hM, hV]
    simp only [dotProduct, Matrix.mulVec, quadWeightMatrix_apply, quadInterpMatrix_apply,
      evalField_apply, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : (∑ x : Fin nq, if q = x then elem.quadWeights q * f_q x a else 0) =
        elem.quadWeights q * f_q q a := by
      rw [Finset.sum_ite_eq]
      simp
    rw [hq, mul_assoc]
  calc (∑ k : Fin nb, elem.l2Proj f_q k ⬝ᵥ
        fun a ↦ ∑ j : Fin nb, elem.massMatrix k j * dyHat j a)
      = ∑ a : Fin m, ∑ k : Fin nb,
          elem.l2Proj f_q k a * ∑ j : Fin nb, elem.massMatrix k j * dyHat j a := by
          simp_rw [dotProduct]; exact Finset.sum_comm
    _ = ∑ a : Fin m, ∑ q : Fin nq,
          elem.quadWeights q * (f_q q a * elem.evalField dyHat (elem.quadPts q) a) :=
          Finset.sum_congr rfl fun a _ ↦ hcomp a
    _ = ∑ q : Fin nq, elem.quadWeights q *
          (f_q q ⬝ᵥ elem.evalField dyHat (elem.quadPts q)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp_rw [dotProduct, Finset.mul_sum]

/-- Time-derivative chain-rule identity at quadrature points (`eq:total-energy-integral-quadrature`,
L810): along any differentiable coefficient path `t ↦ yHat t`, for any functional `E` whose
Fréchet derivative at `elem.evalField (yHat t) (elem.quadPts q)` is `dotProductCLM (f_q q)`,
the projected pairing `∑_k (Π_h f_q)_k · (M yHat'(t))_k` equals
`∑_q ω_q (E ∘ y(x_q))'(t)`. -/
theorem dot_massMatrix_l2Proj_hasDerivAt {m : ℕ} {E : (Fin m → ℝ) → ℝ}
    {f_q : Fin nq → Fin m → ℝ} {yHat : ℝ → Fin nb → Fin m → ℝ} {dyHat : Fin nb → Fin m → ℝ}
    {t : ℝ} (hy : HasDerivAt yHat dyHat t)
    (hE : ∀ q : Fin nq, HasFDerivAt E
      (∑ a : Fin m, f_q q a •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a)
      (elem.evalField (yHat t) (elem.quadPts q))) :
    HasDerivAt (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        E (elem.evalField (yHat s) (elem.quadPts q)))
      (∑ k : Fin nb, elem.l2Proj f_q k ⬝ᵥ
        fun a ↦ ∑ j : Fin nb, elem.massMatrix k j * dyHat j a) t := by
  rw [elem.dot_massMatrix_l2Proj_eq_quad f_q dyHat]
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  have hcomp := (hE q).comp_hasDerivAt t (elem.hasDerivAt_evalField_comp hy (elem.quadPts q))
  have hsm : HasDerivAt
      (fun s ↦ elem.quadWeights q * E (elem.evalField (yHat s) (elem.quadPts q)))
      (elem.quadWeights q * ∑ i : Fin m, f_q q i * elem.evalField dyHat (elem.quadPts q) i)
      t := by
    refine ((hcomp.const_smul (elem.quadWeights q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [Function.comp_def]
    · simp [smul_apply, ContinuousLinearMap.proj_apply]
  simpa only [dotProduct] using hsm

/-! ### Facet integrals and Gauss--Green element divergence identities -/

/-- Boundary integral on the `f`-th facet of `elem` with respect to `(d - 1)`-dimensional
Euclidean Hausdorff measure `μHE[d - 1]`. -/
noncomputable def facetIntegral (f : Fin nf) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in elem.facet f, g x ∂μHE[d - 1]

theorem facetIntegral_def (f : Fin nf) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    elem.facetIntegral f g = ∫ x in elem.facet f, g x ∂μHE[d - 1] := by rfl

/-- **Element Gauss--Green directional identity (`FacetGaussGreen`)**:
For any `C¹` scalar field `g`, `∫_κ ∂_r g dx = ∑_f ν_{f,r} ∫_{Γ_f} g ds`. -/
theorem elem_divergence_const {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (r : Fin d) :
    ∫ x in elem.cell, fderiv ℝ g x (EuclideanSpace.single r 1) =
      ∑ f : Fin nf, elem.normals f r * elem.facetIntegral f g := by
  have hgg := setIntegral_openPolyhedron_fderiv_apply elem.unitNormals elem.pairwiseDistinct
    elem.thresholds elem.boundedCell hg (EuclideanSpace.single r 1)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by
    rw [finrank_euclideanSpace_fin]
  simp only [cell_def, facetIntegral_def, facet_def, hfin,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul] at hgg ⊢
  exact hgg

/-- Geometric identity `∑_f ν_{f,r} |Γ_f| = 0` for every polyhedral DG element. -/
theorem elem_const_surface_normal_zero (r : Fin d) :
    ∑ f : Fin nf, elem.normals f r * elem.facetIntegral f (fun _ ↦ 1) = 0 := by
  have h := elem.elem_divergence_const (contDiff_const (c := (1 : ℝ))) r
  have hf : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x (EuclideanSpace.single r 1) = 0 := by
    intro x
    rw [(hasFDerivAt_const (1 : ℝ) x).fderiv]
    rfl
  simp_rw [hf, integral_zero] at h
  exact h.symm

end PolyhedralDGElement

/-! ### Concrete 1D `P_1` unit-interval DG element witness -/

section UnitIntervalP1Witness

private def unitIntervalEval : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma unitIntervalEval_symm_preimage :
    unitIntervalEval.symm ⁻¹' openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1) =
      Set.Ioo (0 : ℝ) 1 := by
  ext t
  rw [Set.mem_preimage, openPolyhedron_unitCube 1]
  change (∀ k : Fin 1, 0 < t ∧ t < 1) ↔ 0 < t ∧ t < 1
  exact Fin.forall_fin_one

private lemma setIntegral_unitInterval (f : ℝ → ℝ) :
    (∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1), f (x 0)) =
      ∫ t in (0 : ℝ)..(1 : ℝ), f t := by
  have hmp : MeasurePreserving unitIntervalEval.symm volume volume :=
    unitIntervalEval.symm.measurePreserving
  have hpre := hmp.setIntegral_preimage_emb unitIntervalEval.symm.toHomeomorph.measurableEmbedding
    (s := openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1))
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
  change ∫ t in unitIntervalEval.symm ⁻¹'
      openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1), f t =
      ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1), f (x 0) at hpre
  rw [← hpre, unitIntervalEval_symm_preimage, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_one_sub_sq :
    ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * (1 - t) = 1 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -(1 - t) ^ 3 / 3) (f' := fun t : ℝ ↦ (1 - t) * (1 - t))
    (a := 0) (b := 1)
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := h1.pow 3
      have h3 := (h2.neg).div_const (3 : ℝ)
      convert h3 using 1
      ring)
    ((Continuous.mul (continuous_const.sub continuous_id)
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma intervalIntegral_one_sub_mul_id :
    ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * t = 1 / 6 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) (f' := fun t : ℝ ↦ (1 - t) * t)
    (a := 0) (b := 1)
    (fun t _ ↦ by
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      refine (h2.fun_sub h3).congr_deriv ?_
      norm_num; ring)
    (((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma intervalIntegral_id_mul_id :
    ∫ t in (0 : ℝ)..(1 : ℝ), t * t = 1 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 3 / 3) (f' := fun t : ℝ ↦ t * t)
    (a := 0) (b := 1)
    (fun t _ ↦ by
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      refine h3.congr_deriv ?_
      norm_num; ring)
    ((continuous_id.mul continuous_id).intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma intervalIntegral_one_sub :
    ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) = 1 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t - t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t)
    (a := 0) (b := 1)
    (fun t _ ↦ by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      refine (h1.fun_sub h2).congr_deriv ?_
      norm_num)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma intervalIntegral_id_unit :
    ∫ t in (0 : ℝ)..(1 : ℝ), t = 1 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
    (a := 0) (b := 1)
    (fun t _ ↦ by
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      refine h2.congr_deriv ?_
      norm_num)
    (continuous_id.intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma openPolyhedron_unitCube_fin2 :
    openPolyhedron (fun f : Fin 2 ↦ unitCubeNormal 1 (finSumFinEquiv.symm f))
        (fun f : Fin 2 ↦ unitCubeThreshold 1 (finSumFinEquiv.symm f)) =
      openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1) := by
  ext x
  simp only [mem_openPolyhedron_iff]
  exact ⟨fun h i ↦ by simpa using h (finSumFinEquiv i), fun h f ↦ h (finSumFinEquiv.symm f)⟩

/-- Concrete 1D `P_1` nodal DG element on the unit interval `(0, 1) ⊆ ℝ¹` with basis functions
`φ₀(x) = 1 - x₀`, `φ₁(x) = x₀`, and exact 2-point trapezoidal quadrature at `0` and `1` with
weights `1/2, 1/2`. -/
noncomputable def unitIntervalP1Element : PolyhedralDGElement 1 2 2 2 where
  normals f := unitCubeNormal 1 (finSumFinEquiv.symm f)
  thresholds f := unitCubeThreshold 1 (finSumFinEquiv.symm f)
  unitNormals f := norm_unitCubeNormal 1 (finSumFinEquiv.symm f)
  pairwiseDistinct _ _ hij :=
    pairwise_ne_unitCubeNormal 1 (finSumFinEquiv.symm.injective.ne hij)
  nonemptyCell := by
    rw [openPolyhedron_unitCube_fin2]
    exact (nonempty_and_isBounded_openPolyhedron_unitCube 1).1
  boundedCell := by
    rw [openPolyhedron_unitCube_fin2]
    exact (nonempty_and_isBounded_openPolyhedron_unitCube 1).2
  basis k x := match k with
    | ⟨0, _⟩ => 1 - x 0
    | ⟨1, _⟩ => x 0
  contDiffBasis k := by
    fin_cases k
    · exact contDiff_const.sub (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    · exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  linearIndepOn := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [openPolyhedron_unitCube_fin2, openPolyhedron_unitCube 1] at hc
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 3 : ℝ)
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 / 3 : ℝ)
    have hx₁ : x₁ ∈ {x : EuclideanSpace ℝ (Fin 1) | ∀ k, 0 < x k ∧ x k < 1} := by
      intro _; simp [x₁]; norm_num
    have hx₂ : x₂ ∈ {x : EuclideanSpace ℝ (Fin 1) | ∀ k, 0 < x k ∧ x k < 1} := by
      intro _; simp [x₂]; norm_num
    have h₁ := congrArg (fun f ↦ f ⟨x₁, hx₁⟩) hc
    have h₂ := congrArg (fun f ↦ f ⟨x₂, hx₂⟩) hc
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Set.domRestrict_apply,
      smul_eq_mul, Pi.zero_apply, x₁, x₂] at h₁ h₂
    change c 0 * (1 - (1 / 3 : ℝ)) + c 1 * (1 / 3 : ℝ) = 0 at h₁
    change c 0 * (1 - (2 / 3 : ℝ)) + c 1 * (2 / 3 : ℝ) = 0 at h₂
    intro k
    fin_cases k <;> simp <;> linarith
  partitionOfUnity x := by
    simp [Fin.sum_univ_two]
  quadPts := ![WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 1]
  quadWeights := ![1 / 2, 1 / 2]
  quadExactBasis k := by
    rw [openPolyhedron_unitCube_fin2]
    fin_cases k
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h0 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) 0 = 0 := rfl
      have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0 = 1 := rfl
      change 1 / 2 * (1 - (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) 0) +
          1 / 2 * (1 - (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0) =
        ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1), (1 - x 0)
      rw [h0, h1, setIntegral_unitInterval (fun t : ℝ ↦ 1 - t), intervalIntegral_one_sub]
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h0 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) 0 = 0 := rfl
      have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0 = 1 := rfl
      change 1 / 2 * (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) 0 +
          1 / 2 * (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0 =
        ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1), x 0
      rw [h0, h1, setIntegral_unitInterval (fun t : ℝ ↦ t), intervalIntegral_id_unit]
      norm_num

@[simp]
theorem unitIntervalP1Element_cell :
    unitIntervalP1Element.cell = openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1) := by
  rw [PolyhedralDGElement.cell_def]
  exact openPolyhedron_unitCube_fin2

@[simp]
theorem unitIntervalP1Element_normals_zero :
    unitIntervalP1Element.normals 0 = EuclideanSpace.single 0 1 := by
  have h : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by
    apply finSumFinEquiv.injective; rfl
  change unitCubeNormal 1 (finSumFinEquiv.symm 0) = _
  rw [h]; rfl

@[simp]
theorem unitIntervalP1Element_normals_one :
    unitIntervalP1Element.normals 1 = -EuclideanSpace.single 0 1 := by
  have h : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by
    apply finSumFinEquiv.injective; rfl
  change unitCubeNormal 1 (finSumFinEquiv.symm 1) = _
  rw [h]; rfl

@[simp]
theorem unitIntervalP1Element_thresholds_zero :
    unitIntervalP1Element.thresholds 0 = 1 := by
  have h : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by
    apply finSumFinEquiv.injective; rfl
  change unitCubeThreshold 1 (finSumFinEquiv.symm 0) = _
  rw [h]; rfl

@[simp]
theorem unitIntervalP1Element_thresholds_one :
    unitIntervalP1Element.thresholds 1 = 0 := by
  have h : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by
    apply finSumFinEquiv.injective; rfl
  change unitCubeThreshold 1 (finSumFinEquiv.symm 1) = _
  rw [h]; rfl

@[simp]
theorem unitIntervalP1Element_basis_zero (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalP1Element.basis 0 x = 1 - x 0 := by rfl

@[simp]
theorem unitIntervalP1Element_basis_one (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalP1Element.basis 1 x = x 0 := by rfl

@[simp]
theorem unitIntervalP1Element_quadPts_zero :
    unitIntervalP1Element.quadPts 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) := by rfl

@[simp]
theorem unitIntervalP1Element_quadPts_one :
    unitIntervalP1Element.quadPts 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by rfl

@[simp]
theorem unitIntervalP1Element_quadWeights_zero :
    unitIntervalP1Element.quadWeights 0 = 1 / 2 := by rfl

@[simp]
theorem unitIntervalP1Element_quadWeights_one :
    unitIntervalP1Element.quadWeights 1 = 1 / 2 := by rfl

/-- Explicit mass matrix of `unitIntervalP1Element`: `M = [[1/3, 1/6], [1/6, 1/3]]`. -/
theorem unitIntervalP1Element_massMatrix :
    unitIntervalP1Element.massMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 3 : ℝ) else 1 / 6 := by
  ext i j
  rw [PolyhedralDGElement.massMatrix_apply, unitIntervalP1Element_cell]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  · change ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1),
        (1 - x 0) * (1 - x 0) = 1 / 3
    rw [setIntegral_unitInterval (fun t ↦ (1 - t) * (1 - t)), intervalIntegral_one_sub_sq]
  · change ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1),
        (1 - x 0) * x 0 = 1 / 6
    rw [setIntegral_unitInterval (fun t ↦ (1 - t) * t), intervalIntegral_one_sub_mul_id]
  · change ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1),
        x 0 * (1 - x 0) = 1 / 6
    have hcomm : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * (1 - x 0)) =
        fun x ↦ (1 - x 0) * x 0 := funext fun x ↦ mul_comm _ _
    rw [hcomm, setIntegral_unitInterval (fun t ↦ (1 - t) * t), intervalIntegral_one_sub_mul_id]
  · change ∫ x in openPolyhedron (unitCubeNormal 1) (unitCubeThreshold 1), x 0 * x 0 = 1 / 3
    rw [setIntegral_unitInterval (fun t ↦ t * t), intervalIntegral_id_mul_id]

/-- Explicit inverse mass matrix of `unitIntervalP1Element`: `M⁻¹ = [[4, -2], [-2, 4]]`. -/
theorem unitIntervalP1Element_massMatrix_inv :
    unitIntervalP1Element.massMatrix⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else -2 := by
  have hmul : unitIntervalP1Element.massMatrix *
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else -2) = 1 := by
    rw [unitIntervalP1Element_massMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hunit := unitIntervalP1Element.inv_mul_massMatrix
  calc unitIntervalP1Element.massMatrix⁻¹
      = unitIntervalP1Element.massMatrix⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = unitIntervalP1Element.massMatrix⁻¹ *
          (unitIntervalP1Element.massMatrix *
            Matrix.of (fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else -2)) := by
          rw [hmul]
    _ = (unitIntervalP1Element.massMatrix⁻¹ * unitIntervalP1Element.massMatrix) *
          Matrix.of (fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else -2) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.of (fun i j : Fin 2 ↦ if i = j then (4 : ℝ) else -2) := by
          rw [hunit, Matrix.one_mul]

/-- Explicit facet integrals of the 1D unit interval basis functions via `FacetStratification`:
`facet 0` is `{1}` (normal `+e₀`, `φ₀(1)=0, φ₁(1)=1`) and `facet 1` is `{0}` (normal `-e₀`,
`φ₀(0)=1, φ₁(0)=0`). -/
theorem unitIntervalP1Element_facetMeasure (f : Fin 2) :
    unitIntervalP1Element.facetIntegral f (fun _ ↦ 1) = 1 := by
  rw [PolyhedralDGElement.facetIntegral_def, PolyhedralDGElement.facet_def]
  have hf : polyhedronFacet unitIntervalP1Element.normals unitIntervalP1Element.thresholds f =
      polyhedronFacet (unitCubeNormal 1) (unitCubeThreshold 1) (finSumFinEquiv.symm f) := by
    simp only [polyhedronFacet_def, unitIntervalP1Element, openPolyhedron_unitCube_fin2]
    rfl
  rw [hf, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hmeas := euclideanHausdorffMeasure_polyhedronFacet_unitCube (n := 0) (finSumFinEquiv.symm f)
  change μHE[0] (polyhedronFacet (unitCubeNormal 1) (unitCubeThreshold 1)
    (finSumFinEquiv.symm f)) = 1 at hmeas
  rw [Measure.real, hmeas]
  norm_num

end UnitIntervalP1Witness

end Papers.arxiv_2501_12532
