module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Local Discontinuous Galerkin Rectangular Meshes, Broken Spaces, and Integration by Parts

Foundational meshes, broken tensor-product polynomial spaces $Q^{\mathrm{deg}}$, positive-definite
broken Lebesgue $L^2(\Omega)$ inner products, and coordinatewise box integration by parts for
Kun Huang, Irene M. Gamba, and Chi-Wang Shu, *"A structure-preserving multiscale solver for
particle-wave interaction in non-uniform magnetized plasmas"*, `arXiv:2505.20210v1`.

## Main declarations

* `Papers.arxiv_2505_20210.Grid1D`, `Papers.arxiv_2505_20210.uniformGrid1D`,
  `Papers.arxiv_2505_20210.RectMesh`, `Papers.arxiv_2505_20210.CellIdx`,
  `Papers.arxiv_2505_20210.FaceSide`: strictly increasing 1D partitions and $d$-dimensional
  Cartesian rectangular meshes on `EuclideanSpace ℝ (Fin d)` with open cells, volumes, and
  $(d - 1)$-dimensional faces.
* `Papers.arxiv_2505_20210.QPoly`, `Papers.arxiv_2505_20210.BrokenQSpace`,
  `Papers.arxiv_2505_20210.BrokenVecQSpace`: finite-dimensional broken tensor-product polynomial
  spaces $Q^{\mathrm{deg}}$ over rectangular meshes, cellwise/global evaluations, partial
  derivatives, divergence, and positive-definite broken $L^2(\Omega)$ inner products
  (`brokenL2Inner`, `brokenVecL2Inner`, `brokenVecRieszEquiv`).
* `Papers.arxiv_2505_20210.setIntegral_cell_eq_face_iterated`,
  `Papers.arxiv_2505_20210.cell_ibp_coord`, `Papers.arxiv_2505_20210.cell_divergence_ibp`:
  elementwise rectangular box integration by parts proved from coordinate Fubini slicing and 1D FTC.

## Source correspondence

* `arXiv:2505.20210v1`, Section 5.1, lines 536–553: rectangular partition $T_h$, broken polynomial
  spaces $\mathcal{G}_h$, $\mathcal{V}$, and broken inner products $(\cdot, \cdot)_R$,
  $(\cdot, \cdot)_\Omega$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_2505_20210

/-! ### 1. Strictly increasing 1D partitions and $d$-dimensional Cartesian rectangular meshes -/

/-- Strictly increasing 1D partition of an interval into `N > 0` open sub-cells. -/
structure Grid1D (N : ℕ) where
  pos : 0 < N
  /-- Strictly increasing grid nodes `x_0 < x_1 < ... < x_N`. -/
  nodes : Fin (N + 1) → ℝ
  strictMono : StrictMono nodes

namespace Grid1D

variable {N : ℕ} (G : Grid1D N)

/-- Left endpoint of the `i`-th 1D grid cell. -/
def lower (i : Fin N) : ℝ := G.nodes i.castSucc
/-- Right endpoint of the `i`-th 1D grid cell. -/
def upper (i : Fin N) : ℝ := G.nodes i.succ
/-- Width `x_{i+1} - x_i` of the `i`-th 1D grid cell. -/
def width (i : Fin N) : ℝ := G.upper i - G.lower i
/-- Midpoint `(x_i + x_{i+1}) / 2` of the `i`-th 1D grid cell. -/
noncomputable def midpoint (i : Fin N) : ℝ := (G.lower i + G.upper i) / 2
/-- Open 1D cell `(x_i, x_{i+1})`. -/
def cell (i : Fin N) : Set ℝ := Set.Ioo (G.lower i) (G.upper i)
/-- Closed 1D cell `[x_i, x_{i+1}]`. -/
def closedCell (i : Fin N) : Set ℝ := Set.Icc (G.lower i) (G.upper i)
/-- Open ambient interval `(x_0, x_N)` covered by the 1D partition. -/
def domain : Set ℝ := Set.Ioo (G.nodes 0) (G.nodes (Fin.last N))

@[simp, grind =] theorem lower_apply (i : Fin N) : G.lower i = G.nodes i.castSucc := rfl
@[simp, grind =] theorem upper_apply (i : Fin N) : G.upper i = G.nodes i.succ := rfl
@[simp, grind =] theorem width_apply (i : Fin N) : G.width i = G.upper i - G.lower i := rfl
@[simp, grind =] theorem midpoint_apply (i : Fin N) :
    G.midpoint i = (G.lower i + G.upper i) / 2 := rfl
theorem cell_def (i : Fin N) : G.cell i = Set.Ioo (G.lower i) (G.upper i) := rfl

theorem lower_lt_upper (i : Fin N) : G.lower i < G.upper i :=
  G.strictMono (Fin.castSucc_lt_succ)

theorem lower_le_upper (i : Fin N) : G.lower i ≤ G.upper i := (G.lower_lt_upper i).le
theorem width_pos (i : Fin N) : 0 < G.width i := sub_pos.mpr (G.lower_lt_upper i)

theorem midpoint_mem_cell (i : Fin N) : G.midpoint i ∈ G.cell i := by
  have h : G.nodes i.castSucc < G.nodes i.succ := G.lower_lt_upper i
  dsimp [cell, midpoint, lower, upper]
  exact ⟨by linarith, by linarith⟩

theorem disjoint_cell {i j : Fin N} (hij : i ≠ j) : Disjoint (G.cell i) (G.cell j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle : G.upper i ≤ G.lower j :=
      G.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hxi.2, hxj.1]
  · exact hij rfl
  · have hle : G.upper j ≤ G.lower i :=
      G.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hxj.2, hxi.1]

theorem cell_subset_domain (i : Fin N) : G.cell i ⊆ G.domain := by
  intro x hx
  have h0 : G.nodes 0 ≤ G.lower i := G.strictMono.monotone (Fin.zero_le _)
  have hN : G.upper i ≤ G.nodes (Fin.last N) := G.strictMono.monotone (Fin.le_last _)
  exact ⟨lt_of_le_of_lt h0 hx.1, lt_of_lt_of_le hx.2 hN⟩

end Grid1D

/-- Uniform 1D grid partitioning $(a, b)$ into `N > 0` subintervals of equal width. -/
noncomputable def uniformGrid1D (N : ℕ) (hN : 0 < N) (a b : ℝ) (hab : a < b) : Grid1D N where
  pos := hN
  nodes k := a + (k.val : ℝ) * ((b - a) / (N : ℝ))
  strictMono := by
    intro i j hij
    have hstep : 0 < (b - a) / (N : ℝ) :=
      div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    nlinarith

/-- Cartesian $d$-dimensional rectangular mesh built from 1D partitions along each axis. -/
structure RectMesh (d : ℕ) where
  /-- Number of sub-intervals along each coordinate axis. -/
  N : Fin d → ℕ
  /-- 1D partition along each coordinate axis. -/
  grid : ∀ k : Fin d, Grid1D (N k)

/-- Multi-index identifying a rectangular cell in `M : RectMesh d`. -/
abbrev CellIdx {d : ℕ} (M : RectMesh d) : Type := ∀ k : Fin d, Fin (M.N k)

instance {d : ℕ} (M : RectMesh d) : Nonempty (CellIdx M) :=
  ⟨fun k ↦ ⟨0, (M.grid k).pos⟩⟩

/-- Lower or upper face selector along a coordinate axis of a rectangular cell. -/
inductive FaceSide : Type
  | lower
  | upper
  deriving DecidableEq

instance : Fintype FaceSide where
  elems := {.lower, .upper}
  complete := fun x ↦ by cases x <;> simp

namespace RectMesh

variable {d : ℕ} (M : RectMesh d)

theorem pos (k : Fin d) : 0 < M.N k := (M.grid k).pos

/-- Open rectangular cell `∏_k (x_{k, i_k}, x_{k, i_k+1})` in `ℝ^d`. -/
def cell (idx : CellIdx M) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ (M.grid k).cell (idx k)}

/-- Closed rectangular cell `∏_k [x_{k, i_k}, x_{k, i_k+1}]` in `ℝ^d`. -/
def closedCell (idx : CellIdx M) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ (M.grid k).closedCell (idx k)}

/-- Open ambient box domain `∏_k (x_{k, 0}, x_{k, N_k})` in `ℝ^d`. -/
def domain : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ (M.grid k).domain}

/-- Open `(d - 1)`-dimensional tangential parameter box of a cell face orthogonal to axis `k`. -/
def faceDomain (idx : CellIdx M) (k : Fin d) : Set ({j : Fin d // j ≠ k} → ℝ) :=
  Set.pi Set.univ fun j ↦ (M.grid j.1).cell (idx j.1)

/-- Closed `(d - 1)`-dimensional tangential parameter box of a cell face orthogonal to axis `k`. -/
def closedFaceDomain (idx : CellIdx M) (k : Fin d) : Set ({j : Fin d // j ≠ k} → ℝ) :=
  Set.pi Set.univ fun j ↦ (M.grid j.1).closedCell (idx j.1)

/-- Fixed `k`-th coordinate of the lower or upper face of cell `idx`. -/
def faceCoord (idx : CellIdx M) (k : Fin d) : FaceSide → ℝ
  | .lower => (M.grid k).lower (idx k)
  | .upper => (M.grid k).upper (idx k)

/-- Embedding of tangential coordinates `y` at fixed `k`-th coordinate `t` into `ℝ^d`. -/
def slicePoint (k : Fin d) (t : ℝ) (y : {j : Fin d // j ≠ k} → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if h : j = k then t else y ⟨j, h⟩)

@[simp, grind =] theorem slicePoint_apply_self (k : Fin d) (t : ℝ)
    (y : {j : Fin d // j ≠ k} → ℝ) : slicePoint k t y k = t := by simp [slicePoint]

@[simp, grind =] theorem slicePoint_apply_ne (k : Fin d) (t : ℝ)
    (y : {j : Fin d // j ≠ k} → ℝ) {j : Fin d} (h : j ≠ k) :
    slicePoint k t y j = y ⟨j, h⟩ := by simp [slicePoint, h]

/-- Outward unit normal vector on the lower or upper face orthogonal to axis `k`. -/
def faceNormal (k : Fin d) : FaceSide → EuclideanSpace ℝ (Fin d)
  | .lower => WithLp.toLp 2 (fun j ↦ if j = k then -1 else 0)
  | .upper => WithLp.toLp 2 (fun j ↦ if j = k then 1 else 0)

/-- Signed orientation (`-1` on lower face, `+1` on upper face) along coordinate axis `k`. -/
def faceSign : FaceSide → ℝ
  | .lower => -1
  | .upper => 1

theorem faceDomain_def (idx : CellIdx M) (k : Fin d) :
    M.faceDomain idx k =
      Set.pi Set.univ fun j : {j : Fin d // j ≠ k} ↦ (M.grid j.1).cell (idx j.1) := rfl

@[simp, grind =] theorem faceCoord_lower (idx : CellIdx M) (k : Fin d) :
    M.faceCoord idx k .lower = (M.grid k).lower (idx k) := rfl

@[simp, grind =] theorem faceCoord_upper (idx : CellIdx M) (k : Fin d) :
    M.faceCoord idx k .upper = (M.grid k).upper (idx k) := rfl

@[simp, grind =] theorem faceSign_lower : faceSign .lower = -1 := rfl
@[simp, grind =] theorem faceSign_upper : faceSign .upper = 1 := rfl

@[simp, grind =] theorem faceNormal_apply (k : Fin d) (side : FaceSide) (j : Fin d) :
    faceNormal k side j = if j = k then faceSign side else 0 := by
  cases side <;> simp [faceNormal, faceSign]

theorem faceNormal_dot (k : Fin d) (side : FaceSide) (v : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin d, faceNormal k side j * v j) = faceSign side * v k := by
  simp [faceNormal_apply]

/-- Lebesgue volume `∏_k Δx_{k, i_k}` of rectangular cell `idx`. -/
def cellVolume (idx : CellIdx M) : ℝ :=
  ∏ k : Fin d, (M.grid k).width (idx k)

theorem cellVolume_pos (idx : CellIdx M) : 0 < M.cellVolume idx :=
  Finset.prod_pos fun k _ ↦ (M.grid k).width_pos (idx k)

theorem isOpen_cell (idx : CellIdx M) : IsOpen (M.cell idx) := by
  have heq : M.cell idx = ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹'
      (M.grid k).cell (idx k) := by
    ext x; simp [cell]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)

theorem measurableSet_cell (idx : CellIdx M) : MeasurableSet (M.cell idx) :=
  (M.isOpen_cell idx).measurableSet

theorem isCompact_closedCell (idx : CellIdx M) : IsCompact (M.closedCell idx) := by
  have heq : M.closedCell idx = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.pi Set.univ (fun k : Fin d ↦ (M.grid k).closedCell (idx k)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun k _ ↦ hx k, rfl⟩,
      fun ⟨y, hy, hyx⟩ k ↦ by simpa [← hyx] using hy k (Set.mem_univ k)⟩
  rw [heq]
  exact (isCompact_univ_pi fun k ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem cell_subset_closedCell (idx : CellIdx M) : M.cell idx ⊆ M.closedCell idx :=
  fun _ hx k ↦ Set.Ioo_subset_Icc_self (hx k)

theorem disjoint_cell {idx₁ idx₂ : CellIdx M} (h : idx₁ ≠ idx₂) :
    Disjoint (M.cell idx₁) (M.cell idx₂) := by
  have hex : ∃ k : Fin d, idx₁ k ≠ idx₂ k := by
    by_contra hc; push Not at hc; exact h (funext hc)
  rcases hex with ⟨k, hk⟩
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp ((M.grid k).disjoint_cell hk) (hx₁ k) (hx₂ k)

theorem cell_subset_domain (idx : CellIdx M) : M.cell idx ⊆ M.domain :=
  fun _ hx k ↦ (M.grid k).cell_subset_domain (idx k) (hx k)

theorem volume_real_cell (idx : CellIdx M) :
    volume.real (M.cell idx) = M.cellVolume idx := by
  have hpre : M.cell idx = WithLp.ofLp ⁻¹'
      Set.pi Set.univ (fun k : Fin d ↦ Set.Ioo ((M.grid k).lower (idx k))
        ((M.grid k).upper (idx k))) := by
    ext x; simp [cell, Grid1D.cell]
  have hmeas : MeasurableSet (Set.pi Set.univ (fun k : Fin d ↦
      Set.Ioo ((M.grid k).lower (idx k)) ((M.grid k).upper (idx k)))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [Measure.real, hpre,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    Real.volume_pi_Ioo_toReal (fun k ↦ (M.grid k).lower_le_upper (idx k))]
  rfl

theorem volume_real_faceDomain (idx : CellIdx M) (k : Fin d) :
    volume.real (M.faceDomain idx k) =
      ∏ j : {j : Fin d // j ≠ k}, (M.grid j.1).width (idx j.1) := by
  rw [Measure.real, faceDomain]
  exact Real.volume_pi_Ioo_toReal fun j ↦ (M.grid j.1).lower_le_upper (idx j.1)

theorem cellVolume_eq_width_mul_face (idx : CellIdx M) (k : Fin d) :
    M.cellVolume idx = (M.grid k).width (idx k) * volume.real (M.faceDomain idx k) := by
  classical
  rw [volume_real_faceDomain, cellVolume]
  have hsplit := (Fintype.prod_subtype_mul_prod_subtype (fun j : Fin d ↦ j = k)
    (fun j : Fin d ↦ (M.grid j).width (idx j))).symm
  have huniq : (∏ j : {j : Fin d // j = k}, (M.grid j.1).width (idx j.1)) =
      (M.grid k).width (idx k) := by
    rw [Finset.prod_eq_single ⟨k, rfl⟩]
    · intro b _ hb; exact False.elim (hb (Subtype.ext b.2))
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  rw [hsplit]
  congr 1
  convert huniq

@[simp] theorem faceDomain_update (idx : CellIdx M) (k : Fin d) (m : Fin (M.N k)) :
    M.faceDomain (Function.update idx k m) k = M.faceDomain idx k := by
  ext y
  simp only [faceDomain, Set.mem_pi, Set.mem_univ, forall_const]
  exact forall_congr' fun j ↦ by rw [Function.update_of_ne j.2]

end RectMesh

/-! ### 2. Broken tensor-product polynomial spaces and broken $L^2(\Omega)$ inner products -/

/-- Multivariate polynomials in `d` variables with coordinatewise degree at most `deg k`. -/
noncomputable def QPoly {d : ℕ} (deg : Fin d → ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictSupport ℝ {α : Fin d →₀ ℕ | ∀ k : Fin d, α k ≤ deg k}

theorem QPoly_def {d : ℕ} (deg : Fin d → ℕ) :
    QPoly deg = MvPolynomial.restrictSupport ℝ {α : Fin d →₀ ℕ | ∀ k : Fin d, α k ≤ deg k} := rfl

@[simp, grind =] theorem mem_QPoly_iff {d : ℕ} {deg : Fin d → ℕ} {p : MvPolynomial (Fin d) ℝ} :
    p ∈ QPoly deg ↔ ∀ α ∈ p.support, ∀ k : Fin d, α k ≤ deg k := by
  rw [QPoly_def, MvPolynomial.mem_restrictSupport_iff]
  rfl

theorem C_mem_QPoly {d : ℕ} (deg : Fin d → ℕ) (c : ℝ) :
    MvPolynomial.C c ∈ QPoly deg := by
  rw [mem_QPoly_iff]
  intro α hα k
  have h0 : α = 0 := by
    have hcoeff := MvPolynomial.mem_support_iff.mp hα
    by_contra hne
    exact hcoeff (by simp [MvPolynomial.coeff_C, Ne.symm hne])
  subst h0
  exact Nat.zero_le _

theorem pderiv_mem_QPoly {d : ℕ} {deg : Fin d → ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ QPoly deg) (k : Fin d) :
    MvPolynomial.pderiv k p ∈ QPoly deg := by
  classical
  rw [mem_QPoly_iff] at hp ⊢
  intro β hβ j
  have hderiv : MvPolynomial.pderiv k p =
      ∑ α ∈ p.support,
        MvPolynomial.monomial (α - Finsupp.single k 1) (p.coeff α * (α k : ℝ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ MvPolynomial.pderiv_monomial
  have hcoeff : (MvPolynomial.pderiv k p).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  rw [hderiv, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨α, hα, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [MvPolynomial.coeff_monomial] at hnz
  split_ifs at hnz with hEq
  · subst hEq
    exact (Nat.sub_le _ _).trans (hp α hα j)
  · exact False.elim (hnz rfl)

/-- Equivalence between bounded multi-indices and finite product indices `∀ k, Fin (deg k + 1)`. -/
noncomputable def qPolyIndexEquiv {d : ℕ} (deg : Fin d → ℕ) :
    {α : Fin d →₀ ℕ | ∀ k : Fin d, α k ≤ deg k} ≃ (∀ k : Fin d, Fin (deg k + 1)) where
  toFun α k := ⟨α.1 k, Nat.lt_succ_of_le (α.2 k)⟩
  invFun m := ⟨Finsupp.equivFunOnFinite.symm (fun k ↦ (m k).val),
    fun k ↦ by simp; omega⟩
  left_inv α := Subtype.ext <| Finsupp.ext fun k ↦ by simp
  right_inv m := funext fun k ↦ Fin.ext <| by simp

/-- Canonical monomial basis of `QPoly deg` indexed by `∀ k, Fin (deg k + 1)`. -/
noncomputable def qPolyBasis {d : ℕ} (deg : Fin d → ℕ) :
    Module.Basis (∀ k : Fin d, Fin (deg k + 1)) ℝ (QPoly deg) :=
  (MvPolynomial.basisRestrictSupport ℝ {α : Fin d →₀ ℕ | ∀ k : Fin d, α k ≤ deg k}).reindex
    (qPolyIndexEquiv deg)

instance {d : ℕ} (deg : Fin d → ℕ) : FiniteDimensional ℝ (QPoly deg) :=
  Module.Finite.of_basis (qPolyBasis deg)

theorem finrank_QPoly {d : ℕ} (deg : Fin d → ℕ) :
    Module.finrank ℝ (QPoly deg) = ∏ k : Fin d, (deg k + 1) := by
  rw [Module.finrank_eq_card_basis (qPolyBasis deg), Fintype.card_pi]
  simp

/-- Discontinuous piecewise tensor-product polynomial space `Q^{deg}` on rectangular mesh `M`. -/
@[ext]
structure BrokenQSpace {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ) where
  /-- Local polynomial restriction on each rectangular cell `idx`. -/
  cellPoly : CellIdx M → QPoly deg

/-- Vector-valued broken tensor-product polynomial space `(Q^{deg})^d` on `RectMesh d`. -/
abbrev BrokenVecQSpace {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ) : Type :=
  Fin d → BrokenQSpace M deg

namespace BrokenQSpace

variable {d : ℕ} {M : RectMesh d} {deg : Fin d → ℕ}

noncomputable instance : Zero (BrokenQSpace M deg) := ⟨⟨0⟩⟩
noncomputable instance : Add (BrokenQSpace M deg) := ⟨fun f g ↦ ⟨f.cellPoly + g.cellPoly⟩⟩
noncomputable instance : Neg (BrokenQSpace M deg) := ⟨fun f ↦ ⟨-f.cellPoly⟩⟩
noncomputable instance : Sub (BrokenQSpace M deg) := ⟨fun f g ↦ ⟨f.cellPoly - g.cellPoly⟩⟩
noncomputable instance : SMul ℕ (BrokenQSpace M deg) := ⟨fun n f ↦ ⟨n • f.cellPoly⟩⟩
noncomputable instance : SMul ℤ (BrokenQSpace M deg) := ⟨fun n f ↦ ⟨n • f.cellPoly⟩⟩
noncomputable instance : SMul ℝ (BrokenQSpace M deg) := ⟨fun c f ↦ ⟨c • f.cellPoly⟩⟩

@[simp] theorem zero_cellPoly : (0 : BrokenQSpace M deg).cellPoly = 0 := rfl
@[simp] theorem add_cellPoly (f g : BrokenQSpace M deg) :
    (f + g).cellPoly = f.cellPoly + g.cellPoly := rfl
@[simp] theorem neg_cellPoly (f : BrokenQSpace M deg) : (-f).cellPoly = -f.cellPoly := rfl
@[simp] theorem sub_cellPoly (f g : BrokenQSpace M deg) :
    (f - g).cellPoly = f.cellPoly - g.cellPoly := rfl
@[simp] theorem smul_cellPoly (c : ℝ) (f : BrokenQSpace M deg) :
    (c • f).cellPoly = c • f.cellPoly := rfl

noncomputable instance : AddCommGroup (BrokenQSpace M deg) :=
  Function.Injective.addCommGroup cellPoly (fun _ _ h ↦ BrokenQSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (BrokenQSpace M deg) :=
  Function.Injective.module ℝ ⟨⟨cellPoly, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ BrokenQSpace.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `BrokenQSpace M deg` with cell-indexed polynomials. -/
noncomputable def toCellPi : BrokenQSpace M deg ≃ₗ[ℝ] (CellIdx M → QPoly deg) where
  toFun := cellPoly
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (BrokenQSpace M deg) :=
  Module.Finite.equiv toCellPi.symm

/-- Pointwise evaluation of the polynomial piece `φ.cellPoly idx` at `x ∈ ℝ^d`. -/
noncomputable def evalCell (φ : BrokenQSpace M deg) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval x.ofLp (φ.cellPoly idx).1

theorem evalCell_def (φ : BrokenQSpace M deg) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) :
    φ.evalCell idx x = MvPolynomial.eval x.ofLp (φ.cellPoly idx).1 := rfl

@[simp, grind =] theorem evalCell_zero (idx : CellIdx M) (x : EuclideanSpace ℝ (Fin d)) :
    (0 : BrokenQSpace M deg).evalCell idx x = 0 := by simp [evalCell]

@[simp, grind =] theorem evalCell_add (φ ψ : BrokenQSpace M deg) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (φ + ψ).evalCell idx x = φ.evalCell idx x + ψ.evalCell idx x := by simp [evalCell]

@[simp, grind =] theorem evalCell_sub (φ ψ : BrokenQSpace M deg) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (φ - ψ).evalCell idx x = φ.evalCell idx x - ψ.evalCell idx x := by simp [evalCell]

@[simp, grind =] theorem evalCell_neg (φ : BrokenQSpace M deg) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (-φ).evalCell idx x = -φ.evalCell idx x := by simp [evalCell]

@[simp, grind =] theorem evalCell_smul (c : ℝ) (φ : BrokenQSpace M deg) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (c • φ).evalCell idx x = c * φ.evalCell idx x := by simp [evalCell]

/-- Global piecewise polynomial function extended by zero outside open mesh cells. -/
noncomputable def evalGlobal (φ : BrokenQSpace M deg) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ idx : CellIdx M, (M.cell idx).indicator (φ.evalCell idx) x

theorem evalGlobal_eq_evalCell_of_mem (φ : BrokenQSpace M deg) {idx : CellIdx M}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell idx) :
    φ.evalGlobal x = φ.evalCell idx x := by
  rw [evalGlobal, Finset.sum_eq_single idx]
  · exact Set.indicator_of_mem hx _
  · intro idx' _ hne
    have hnot : x ∉ M.cell idx' :=
      fun hx' ↦ Set.disjoint_left.mp (M.disjoint_cell hne) hx' hx
    exact Set.indicator_of_notMem hnot _
  · intro h; exact False.elim (h (Finset.mem_univ idx))

/-- Globally constant broken polynomial taking value `c` on every cell. -/
noncomputable def const (M : RectMesh d) (deg : Fin d → ℕ) (c : ℝ) : BrokenQSpace M deg :=
  ⟨fun _ ↦ ⟨MvPolynomial.C c, C_mem_QPoly deg c⟩⟩

@[simp, grind =] theorem evalCell_const (c : ℝ) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) : (const M deg c).evalCell idx x = c := by simp [const, evalCell]

/-- Cellwise constant broken polynomial taking value `val idx` on cell `idx`. -/
noncomputable def ofCellConst (M : RectMesh d) (deg : Fin d → ℕ) (val : CellIdx M → ℝ) :
    BrokenQSpace M deg :=
  ⟨fun idx ↦ ⟨MvPolynomial.C (val idx), C_mem_QPoly deg (val idx)⟩⟩

@[simp, grind =] theorem evalCell_ofCellConst (val : CellIdx M → ℝ) (idx : CellIdx M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ofCellConst M deg val).evalCell idx x = val idx := by simp [ofCellConst, evalCell]

/-- Cellwise `k`-th partial derivative of `φ` on cell `idx`. -/
noncomputable def gradCell (φ : BrokenQSpace M deg) (idx : CellIdx M) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (φ.cellPoly idx).1)

@[simp, grind =] theorem gradCell_const (c : ℝ) (idx : CellIdx M) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : (const M deg c).gradCell idx k x = 0 := by
  simp [gradCell, const]

@[simp, grind =] theorem gradCell_ofCellConst (val : CellIdx M → ℝ) (idx : CellIdx M)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : (ofCellConst M deg val).gradCell idx k x = 0 := by
  simp [gradCell, ofCellConst]

@[simp, grind =] theorem gradCell_add (φ ψ : BrokenQSpace M deg) (idx : CellIdx M) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (φ + ψ).gradCell idx k x = φ.gradCell idx k x + ψ.gradCell idx k x := by simp [gradCell]

@[simp, grind =] theorem gradCell_smul (c : ℝ) (φ : BrokenQSpace M deg) (idx : CellIdx M)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (c • φ).gradCell idx k x = c * φ.gradCell idx k x := by simp [gradCell]

private lemma cellPoly_eq_C_of_deg_zero {M : RectMesh d} (φ : BrokenQSpace M 0)
    (idx : CellIdx M) :
    (φ.cellPoly idx).1 = MvPolynomial.C ((φ.cellPoly idx).1.coeff 0) := by
  have hp := (φ.cellPoly idx).2
  rw [mem_QPoly_iff] at hp
  ext α
  by_cases h0 : α = 0
  · subst h0; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right (fun heq ↦ False.elim (h0 heq.symm))]
    by_contra hne
    have hα := hp α (MvPolynomial.mem_support_iff.mpr hne)
    exact h0 (Finsupp.ext fun j ↦ Nat.eq_zero_of_le_zero (hα j))

theorem gradCell_eq_zero_of_deg_zero {M : RectMesh d} (φ : BrokenQSpace M 0)
    (idx : CellIdx M) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    φ.gradCell idx k x = 0 := by
  rw [gradCell, cellPoly_eq_C_of_deg_zero φ idx, MvPolynomial.pderiv_C, map_zero]

theorem evalCell_eq_coeff_zero_of_deg_zero {M : RectMesh d} (φ : BrokenQSpace M 0)
    (idx : CellIdx M) (x : EuclideanSpace ℝ (Fin d)) :
    φ.evalCell idx x = (φ.cellPoly idx).1.coeff 0 := by
  have hc := cellPoly_eq_C_of_deg_zero φ idx
  conv_lhs => rw [evalCell, hc]
  exact MvPolynomial.eval_C ((φ.cellPoly idx).1.coeff 0)

end BrokenQSpace

/-- Cellwise divergence `∑_k ∂_k V_k` of a broken vector polynomial field `V` on cell `idx`. -/
noncomputable def divCell {d : ℕ} {M : RectMesh d} {deg : Fin d → ℕ}
    (V : BrokenVecQSpace M deg) (idx : CellIdx M) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, (V k).gradCell idx k x

@[simp, grind =] theorem divCell_apply {d : ℕ} {M : RectMesh d} {deg : Fin d → ℕ}
    (V : BrokenVecQSpace M deg) (idx : CellIdx M) (x : EuclideanSpace ℝ (Fin d)) :
    divCell V idx x = ∑ k : Fin d, (V k).gradCell idx k x := rfl

theorem divCell_add {d : ℕ} {M : RectMesh d} {deg : Fin d → ℕ}
    (V W : BrokenVecQSpace M deg) (idx : CellIdx M) (x : EuclideanSpace ℝ (Fin d)) :
    divCell (V + W) idx x = divCell V idx x + divCell W idx x := by
  simp [divCell, Finset.sum_add_distrib]

theorem divCell_smul {d : ℕ} {M : RectMesh d} {deg : Fin d → ℕ}
    (c : ℝ) (V : BrokenVecQSpace M deg) (idx : CellIdx M) (x : EuclideanSpace ℝ (Fin d)) :
    divCell (c • V) idx x = c * divCell V idx x := by
  simp [divCell, Finset.mul_sum]

/-! ### Continuity, integrability, and positive-definiteness of broken $L^2(\Omega)$ -/

lemma continuous_mvPoly_eval_eucl {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p₁ p₂ ih₁ ih₂ =>
    simp_rw [map_add]
    exact ih₁.add ih₂
  | mul_X q j ih =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact ih.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)

lemma integrableOn_cell_of_continuous {d : ℕ} (M : RectMesh d) (idx : CellIdx M)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    IntegrableOn F (M.cell idx) volume :=
  (hF.continuousOn.integrableOn_compact (M.isCompact_closedCell idx)).mono_set
    (M.cell_subset_closedCell idx)

lemma integrableOn_faceDomain_of_continuous {d : ℕ} (M : RectMesh d) (idx : CellIdx M)
    (k : Fin d) {F : ({j : Fin d // j ≠ k} → ℝ) → ℝ} (hF : Continuous F) :
    IntegrableOn F (M.faceDomain idx k) volume := by
  have hcomp : IsCompact (M.closedFaceDomain idx k) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : M.faceDomain idx k ⊆ M.closedFaceDomain idx k :=
    fun _ hy j hj ↦ Set.Ioo_subset_Icc_self (hy j hj)
  exact (hF.continuousOn.integrableOn_compact hcomp).mono_set hsub

/-- Broken $L^2(\Omega)$ inner product `∑_{idx} ∫_{R_{idx}} φ ψ` on `BrokenQSpace M deg`. -/
noncomputable def brokenL2Inner {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ ψ : BrokenQSpace M deg) : ℝ :=
  ∑ idx : CellIdx M, ∫ x in M.cell idx, φ.evalCell idx x * ψ.evalCell idx x

theorem brokenL2Inner_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ ψ : BrokenQSpace M deg) :
    brokenL2Inner M φ ψ =
      ∑ idx : CellIdx M, ∫ x in M.cell idx, φ.evalCell idx x * ψ.evalCell idx x := rfl

theorem brokenL2Inner_comm {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ ψ : BrokenQSpace M deg) : brokenL2Inner M φ ψ = brokenL2Inner M ψ φ := by
  simp only [brokenL2Inner_def, mul_comm]

theorem brokenL2Inner_add_left {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ₁ φ₂ ψ : BrokenQSpace M deg) :
    brokenL2Inner M (φ₁ + φ₂) ψ = brokenL2Inner M φ₁ ψ + brokenL2Inner M φ₂ ψ := by
  simp only [brokenL2Inner_def, BrokenQSpace.evalCell_add, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ integral_add ?_ ?_
  · exact integrableOn_cell_of_continuous M idx
      ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _))
  · exact integrableOn_cell_of_continuous M idx
      ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _))

theorem brokenL2Inner_add_right {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ ψ₁ ψ₂ : BrokenQSpace M deg) :
    brokenL2Inner M φ (ψ₁ + ψ₂) = brokenL2Inner M φ ψ₁ + brokenL2Inner M φ ψ₂ := by
  rw [brokenL2Inner_comm, brokenL2Inner_add_left,
    brokenL2Inner_comm M ψ₁, brokenL2Inner_comm M ψ₂]

theorem brokenL2Inner_smul_left {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (c : ℝ) (φ ψ : BrokenQSpace M deg) :
    brokenL2Inner M (c • φ) ψ = c * brokenL2Inner M φ ψ := by
  simp only [brokenL2Inner_def, BrokenQSpace.evalCell_smul, mul_assoc, integral_const_mul,
    Finset.mul_sum]

theorem brokenL2Inner_smul_right {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (c : ℝ) (φ ψ : BrokenQSpace M deg) :
    brokenL2Inner M φ (c • ψ) = c * brokenL2Inner M φ ψ := by
  rw [brokenL2Inner_comm, brokenL2Inner_smul_left, brokenL2Inner_comm]

@[simp] theorem brokenL2Inner_zero_left {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (ψ : BrokenQSpace M deg) : brokenL2Inner M 0 ψ = 0 := by
  simpa using brokenL2Inner_smul_left M 0 0 ψ

@[simp] theorem brokenL2Inner_zero_right {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) : brokenL2Inner M φ 0 = 0 := by
  rw [brokenL2Inner_comm, brokenL2Inner_zero_left]

theorem brokenL2Inner_self_nonneg {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) : 0 ≤ brokenL2Inner M φ φ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun x ↦ mul_self_nonneg (φ.evalCell _ x)

theorem brokenL2Inner_self_eq_zero_iff {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) : brokenL2Inner M φ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact brokenL2Inner_zero_left M 0⟩
  rw [brokenL2Inner_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun idx _ ↦ integral_nonneg fun x ↦ mul_self_nonneg (φ.evalCell idx x))] at h
  ext idx
  have hcell := h idx (Finset.mem_univ idx)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      φ.evalCell idx x * φ.evalCell idx x) :=
    (continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)
  have hint : IntegrableOn (fun x ↦ φ.evalCell idx x * φ.evalCell idx x) (M.cell idx) volume :=
    integrableOn_cell_of_continuous M idx hcont
  have hae : (fun x ↦ φ.evalCell idx x * φ.evalCell idx x) =ᵐ[volume.restrict (M.cell idx)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _) hint).mp hcell
  have heqOn := Measure.eqOn_open_of_ae_eq hae (M.isOpen_cell idx)
    hcont.continuousOn continuousOn_const
  have hp_zero : (φ.cellPoly idx).1 = 0 := by
    refine MvPolynomial.funext_set (fun k : Fin d ↦ (M.grid k).cell (idx k))
      (fun k ↦ Set.Ioo_infinite ((M.grid k).lower_lt_upper (idx k))) fun y hy ↦ ?_
    have hx : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) ∈ M.cell idx :=
      fun k ↦ hy k (Set.mem_univ k)
    have hsq : φ.evalCell idx (WithLp.toLp 2 y) * φ.evalCell idx (WithLp.toLp 2 y) = 0 :=
      heqOn hx
    simpa [BrokenQSpace.evalCell] using mul_self_eq_zero.mp hsq
  have hsub : φ.cellPoly idx = 0 := Subtype.ext hp_zero
  simp [hsub]

theorem brokenL2Inner_eq_global_integral {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ ψ : BrokenQSpace M deg) :
    brokenL2Inner M φ ψ = ∫ x, φ.evalGlobal x * ψ.evalGlobal x := by
  have hprod : (fun x ↦ φ.evalGlobal x * ψ.evalGlobal x) =
      fun x ↦ ∑ idx : CellIdx M,
        (M.cell idx).indicator (fun y ↦ φ.evalCell idx y * ψ.evalCell idx y) x := by
    ext x
    by_cases hmem : ∃ idx : CellIdx M, x ∈ M.cell idx
    · rcases hmem with ⟨idx, hx⟩
      rw [φ.evalGlobal_eq_evalCell_of_mem hx, ψ.evalGlobal_eq_evalCell_of_mem hx]
      symm
      rw [Finset.sum_eq_single idx]
      · exact Set.indicator_of_mem hx (fun y ↦ φ.evalCell idx y * ψ.evalCell idx y)
      · intro idx' _ hne
        have hnot : x ∉ M.cell idx' :=
          fun hx' ↦ Set.disjoint_left.mp (M.disjoint_cell hne) hx' hx
        exact Set.indicator_of_notMem hnot (fun y ↦ φ.evalCell idx' y * ψ.evalCell idx' y)
      · intro h; exact False.elim (h (Finset.mem_univ idx))
    · push Not at hmem
      simp [BrokenQSpace.evalGlobal, Set.indicator_of_notMem (hmem _)]
  rw [hprod, integral_finsetSum]
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [integral_indicator (M.measurableSet_cell idx)]
  · intro idx _
    rw [integrable_indicator_iff (M.measurableSet_cell idx)]
    exact integrableOn_cell_of_continuous M idx
      ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _))

/-- Broken vector $L^2(\Omega)$ inner product `∑_k brokenL2Inner M (V k) (W k)`. -/
noncomputable def brokenVecL2Inner {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (V W : BrokenVecQSpace M deg) : ℝ :=
  ∑ k : Fin d, brokenL2Inner M (V k) (W k)

theorem brokenVecL2Inner_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (V W : BrokenVecQSpace M deg) :
    brokenVecL2Inner M V W = ∑ k : Fin d, brokenL2Inner M (V k) (W k) := rfl

theorem brokenVecL2Inner_comm {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (V W : BrokenVecQSpace M deg) :
    brokenVecL2Inner M V W = brokenVecL2Inner M W V :=
  Finset.sum_congr rfl fun k _ ↦ brokenL2Inner_comm M (V k) (W k)

theorem brokenVecL2Inner_add_left {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (V₁ V₂ W : BrokenVecQSpace M deg) :
    brokenVecL2Inner M (V₁ + V₂) W =
      brokenVecL2Inner M V₁ W + brokenVecL2Inner M V₂ W := by
  simp [brokenVecL2Inner_def, brokenL2Inner_add_left, Finset.sum_add_distrib]

theorem brokenVecL2Inner_add_right {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (V W₁ W₂ : BrokenVecQSpace M deg) :
    brokenVecL2Inner M V (W₁ + W₂) =
      brokenVecL2Inner M V W₁ + brokenVecL2Inner M V W₂ := by
  rw [brokenVecL2Inner_comm, brokenVecL2Inner_add_left,
    brokenVecL2Inner_comm M W₁, brokenVecL2Inner_comm M W₂]

theorem brokenVecL2Inner_smul_left {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (c : ℝ) (V W : BrokenVecQSpace M deg) :
    brokenVecL2Inner M (c • V) W = c * brokenVecL2Inner M V W := by
  simp [brokenVecL2Inner_def, brokenL2Inner_smul_left, Finset.mul_sum]

theorem brokenVecL2Inner_smul_right {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (c : ℝ) (V W : BrokenVecQSpace M deg) :
    brokenVecL2Inner M V (c • W) = c * brokenVecL2Inner M V W := by
  rw [brokenVecL2Inner_comm, brokenVecL2Inner_smul_left, brokenVecL2Inner_comm]

theorem brokenVecL2Inner_self_eq_zero_iff {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (V : BrokenVecQSpace M deg) : brokenVecL2Inner M V V = 0 ↔ V = 0 := by
  rw [brokenVecL2Inner_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ brokenL2Inner_self_nonneg M (V k))]
  simp only [Finset.mem_univ, forall_const, brokenL2Inner_self_eq_zero_iff]
  exact ⟨funext, fun h k ↦ by rw [h]; rfl⟩

/-- Finite-dimensional Riesz isomorphism `E ≃ₗ[ℝ] Dual ℝ E` from an injective bilinear map. -/
noncomputable def rieszEquivOfPosDef {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] Module.Dual ℝ E)
    (hpos : ∀ x : E, B x x = 0 → x = 0) :
    E ≃ₗ[ℝ] Module.Dual ℝ E := by
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact hpos x (by rw [LinearMap.mem_ker.mp hx]; rfl)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
    Subspace.dual_finrank_eq.symm
  exact LinearEquiv.ofBijective B
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Riesz representation isomorphism induced by `brokenVecL2Inner M` on `BrokenVecQSpace M deg`. -/
noncomputable def brokenVecRieszEquiv {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ) :
    BrokenVecQSpace M deg ≃ₗ[ℝ] Module.Dual ℝ (BrokenVecQSpace M deg) :=
  rieszEquivOfPosDef
    { toFun := fun V ↦
        { toFun := fun W ↦ brokenVecL2Inner M V W
          map_add' := fun W₁ W₂ ↦ brokenVecL2Inner_add_right M V W₁ W₂
          map_smul' := fun c W ↦ brokenVecL2Inner_smul_right M c V W }
      map_add' := fun V₁ V₂ ↦ LinearMap.ext fun W ↦ brokenVecL2Inner_add_left M V₁ V₂ W
      map_smul' := fun c V ↦ LinearMap.ext fun W ↦ brokenVecL2Inner_smul_left M c V W }
    (fun V hV ↦ (brokenVecL2Inner_self_eq_zero_iff M V).mp hV)

@[simp] theorem brokenVecRieszEquiv_apply {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (V W : BrokenVecQSpace M deg) :
    brokenVecRieszEquiv M deg V W = brokenVecL2Inner M V W := rfl

@[simp] theorem brokenVecL2Inner_riesz_symm {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (L : Module.Dual ℝ (BrokenVecQSpace M deg)) (V : BrokenVecQSpace M deg) :
    brokenVecL2Inner M ((brokenVecRieszEquiv M deg).symm L) V = L V := by
  rw [← brokenVecRieszEquiv_apply M deg ((brokenVecRieszEquiv M deg).symm L) V]
  exact congrArg (fun f ↦ f V) ((brokenVecRieszEquiv M deg).apply_symm_apply L)

theorem eq_brokenVecRiesz_symm_iff {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (G : BrokenVecQSpace M deg) (L : Module.Dual ℝ (BrokenVecQSpace M deg)) :
    G = (brokenVecRieszEquiv M deg).symm L ↔
      ∀ V : BrokenVecQSpace M deg, brokenVecL2Inner M G V = L V := by
  rw [LinearEquiv.eq_symm_apply, LinearMap.ext_iff]
  rfl

/-! ### 3. Elementwise rectangular box integration by parts (Fubini + 1D FTC) -/

private lemma hasDerivAt_mvPoly_slice {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (k : Fin d)
    (y : {j : Fin d // j ≠ k} → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (RectMesh.slicePoint k s y).ofLp p)
      (MvPolynomial.eval (RectMesh.slicePoint k t y).ofLp (MvPolynomial.pderiv k p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const t a
  | add p₁ p₂ ih₁ ih₂ =>
    have hadd : (fun s : ℝ ↦ MvPolynomial.eval (RectMesh.slicePoint k s y).ofLp (p₁ + p₂)) =
        fun s ↦ MvPolynomial.eval (RectMesh.slicePoint k s y).ofLp p₁ +
          MvPolynomial.eval (RectMesh.slicePoint k s y).ofLp p₂ := by
      ext s; rw [map_add]
    rw [hadd, map_add, map_add]
    exact ih₁.add ih₂
  | mul_X q j ih =>
    have hmul : (fun s : ℝ ↦ MvPolynomial.eval (RectMesh.slicePoint k s y).ofLp
          (q * MvPolynomial.X j)) =
        fun s ↦ MvPolynomial.eval (RectMesh.slicePoint k s y).ofLp q *
          (RectMesh.slicePoint k s y).ofLp j := by
      ext s; simp
    rw [hmul, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul]
    by_cases hjk : j = k
    · subst hjk
      have hd := ih.mul (hasDerivAt_id t)
      simp only [RectMesh.slicePoint_apply_self, id_eq, MvPolynomial.pderiv_X_self,
        map_one, mul_one, MvPolynomial.eval_X] at hd ⊢
      exact hd.congr_deriv (by ring)
    · have hd := ih.mul (hasDerivAt_const t (y ⟨j, hjk⟩))
      simp only [RectMesh.slicePoint_apply_ne k _ y hjk,
        MvPolynomial.pderiv_X_of_ne hjk, map_zero, mul_zero, add_zero,
        MvPolynomial.eval_X] at hd ⊢
      exact hd.congr_deriv (by ring)

theorem setIntegral_cell_eq_face_iterated {d : ℕ} (M : RectMesh d) (idx : CellIdx M) (k : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    (∫ x in M.cell idx, F x) =
      ∫ y in M.faceDomain idx k,
        ∫ t in ((M.grid k).lower (idx k))..((M.grid k).upper (idx k)),
          F (RectMesh.slicePoint k t y) := by
  classical
  let e₁ : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let e₂ : (Fin d → ℝ) ≃ᵐ ({j : Fin d // j = k} → ℝ) × ({j : Fin d // j ≠ k} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (· = k)
  let _u : Unique {j : Fin d // j = k} := ⟨⟨⟨k, rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
  let e₃ : ({j : Fin d // j = k} → ℝ) × ({j : Fin d // j ≠ k} → ℝ) ≃ᵐ
      ℝ × ({j : Fin d // j ≠ k} → ℝ) :=
    (MeasurableEquiv.funUnique {j : Fin d // j = k} ℝ).prodCongr (MeasurableEquiv.refl _)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ ℝ × ({j : Fin d // j ≠ k} → ℝ) :=
    (e₁.trans e₂).trans e₃
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmp₂ : MeasurePreserving e₂ volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (· = k)
  have hmp₃ : MeasurePreserving e₃ volume volume :=
    (volume_preserving_funUnique {j : Fin d // j = k} ℝ).prod (MeasurePreserving.id volume)
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (hmp₃.comp (hmp₂.comp hmp₁)).symm
  have he_symm : ∀ p : ℝ × ({j : Fin d // j ≠ k} → ℝ),
      e.symm p = RectMesh.slicePoint k p.1 p.2 := by
    rintro ⟨t, y⟩
    ext j
    change (e₁.symm (e₂.symm (e₃.symm (t, y)))).ofLp j = _
    have he₁ : ∀ v : Fin d → ℝ, (e₁.symm v).ofLp = v := fun _ ↦ rfl
    have he₃ : e₃.symm (t, y) = (fun _ ↦ t, y) := rfl
    rw [he₁, he₃]
    by_cases hjk : j = k
    · subst hjk; simp [e₂, RectMesh.slicePoint]
    · simp [e₂, RectMesh.slicePoint, hjk]
  have hpre : e.symm ⁻¹' (M.cell idx) = (M.grid k).cell (idx k) ×ˢ M.faceDomain idx k := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, he_symm, RectMesh.cell, Set.mem_ofPred_eq,
      Set.mem_prod, RectMesh.faceDomain, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun h ↦ ⟨by simpa using h k, fun j ↦ by simpa [j.2] using h j.1⟩,
      fun ⟨ht, hy⟩ j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simpa using ht
    · simpa [hjk] using hy ⟨j, hjk⟩
  have hstep₁ : (∫ x in M.cell idx, F x) =
      ∫ p in (M.grid k).cell (idx k) ×ˢ M.faceDomain idx k,
        F (RectMesh.slicePoint k p.1 p.2) := by
    rw [← hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding F (M.cell idx), hpre]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)) fun p _ ↦ ?_
    rw [he_symm]
  have hcont_slice : Continuous (fun q : ({j : Fin d // j ≠ k} → ℝ) × ℝ ↦
      RectMesh.slicePoint k q.2 q.1) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]; exact continuous_snd
    · simp only [hjk, ↓reduceDIte]
      exact (continuous_apply (⟨j, hjk⟩ : {j : Fin d // j ≠ k})).comp continuous_fst
  have hcont_swap : Continuous (fun q : ({j : Fin d // j ≠ k} → ℝ) × ℝ ↦
      F (RectMesh.slicePoint k q.2 q.1)) := hF.comp hcont_slice
  have hint_swap : IntegrableOn
      (fun q : ({j : Fin d // j ≠ k} → ℝ) × ℝ ↦ F (RectMesh.slicePoint k q.2 q.1))
      (M.faceDomain idx k ×ˢ (M.grid k).cell (idx k)) volume := by
    have hcomp : IsCompact (M.closedFaceDomain idx k ×ˢ (M.grid k).closedCell (idx k)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
    have hsub : M.faceDomain idx k ×ˢ (M.grid k).cell (idx k) ⊆
        M.closedFaceDomain idx k ×ˢ (M.grid k).closedCell (idx k) :=
      Set.prod_mono (fun _ hy j hj ↦ Set.Ioo_subset_Icc_self (hy j hj)) Set.Ioo_subset_Icc_self
    exact (hcont_swap.continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hswap := setIntegral_prod_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ({j : Fin d // j ≠ k} → ℝ)))
    ((M.grid k).cell (idx k)) (M.faceDomain idx k)
    (fun p : ℝ × ({j : Fin d // j ≠ k} → ℝ) ↦ F (RectMesh.slicePoint k p.1 p.2))
  rw [← Measure.volume_eq_prod ℝ ({j : Fin d // j ≠ k} → ℝ),
    ← Measure.volume_eq_prod ({j : Fin d // j ≠ k} → ℝ) ℝ] at hswap
  rw [hstep₁, ← hswap]
  have hprod := setIntegral_prod
    (fun q : ({j : Fin d // j ≠ k} → ℝ) × ℝ ↦ F (RectMesh.slicePoint k q.2 q.1))
    (by simpa [Measure.volume_eq_prod] using hint_swap)
  rw [← Measure.volume_eq_prod ({j : Fin d // j ≠ k} → ℝ) ℝ] at hprod
  change (∫ z in M.faceDomain idx k ×ˢ (M.grid k).cell (idx k),
      F (RectMesh.slicePoint k z.2 z.1)) = _
  rw [hprod]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ ?_
  rw [Grid1D.cell, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ((M.grid k).lower_le_upper (idx k))]

theorem cell_ibp_coord {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d) (idx : CellIdx M)
    (k : Fin d) (φ ψ : BrokenQSpace M deg) :
    (∫ x in M.cell idx,
        (φ.gradCell idx k x * ψ.evalCell idx x + φ.evalCell idx x * ψ.gradCell idx k x)) =
      (∫ y in M.faceDomain idx k,
          φ.evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y) *
            ψ.evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y)) -
        (∫ y in M.faceDomain idx k,
          φ.evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y) *
            ψ.evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y)) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      φ.gradCell idx k x * ψ.evalCell idx x + φ.evalCell idx x * ψ.gradCell idx k x) :=
    ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)).add
      ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _))
  rw [setIntegral_cell_eq_face_iterated M idx k hcont]
  have hftc : ∀ y : {j : Fin d // j ≠ k} → ℝ,
      (∫ t in ((M.grid k).lower (idx k))..((M.grid k).upper (idx k)),
        (φ.gradCell idx k (RectMesh.slicePoint k t y) *
          ψ.evalCell idx (RectMesh.slicePoint k t y) +
        φ.evalCell idx (RectMesh.slicePoint k t y) *
          ψ.gradCell idx k (RectMesh.slicePoint k t y))) =
      φ.evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y) *
        ψ.evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y) -
      φ.evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y) *
        ψ.evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y) := by
    intro y
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hasDerivAt_mvPoly_slice (φ.cellPoly idx).1 k y t).mul
        (hasDerivAt_mvPoly_slice (ψ.cellPoly idx).1 k y t)) ?_
    refine Continuous.intervalIntegrable (hcont.comp ?_) _ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]; exact continuous_id
    · simp only [hjk, ↓reduceDIte]; exact continuous_const
  simp_rw [hftc]
  have hcont_face : ∀ c : ℝ, Continuous (fun y : {j : Fin d // j ≠ k} → ℝ ↦
      φ.evalCell idx (RectMesh.slicePoint k c y) *
        ψ.evalCell idx (RectMesh.slicePoint k c y)) := by
    intro c
    refine ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)).comp ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    by_cases hjk : j = k
    · subst hjk; simpa using continuous_const
    · simpa [hjk] using continuous_apply (⟨j, hjk⟩ : {j : Fin d // j ≠ k})
  exact integral_sub (integrableOn_faceDomain_of_continuous M idx k (hcont_face _))
    (integrableOn_faceDomain_of_continuous M idx k (hcont_face _))

/-- Boundary trace pairing `∑_{k, side} ± ∫_{∂R} φ (V · n)` around rectangular cell `idx`. -/
noncomputable def cellTracePairing {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) (idx : CellIdx M) : ℝ :=
  ∑ k : Fin d, ∑ side : FaceSide,
    RectMesh.faceSign side *
      ∫ y in M.faceDomain idx k,
        φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)

theorem cellTracePairing_def {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) (idx : CellIdx M) :
    cellTracePairing M φ V idx =
      ∑ k : Fin d, ∑ side : FaceSide,
        RectMesh.faceSign side *
          ∫ y in M.faceDomain idx k,
            φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) := rfl

theorem cell_divergence_ibp {d : ℕ} {deg : Fin d → ℕ} (M : RectMesh d)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) (idx : CellIdx M) :
    -(∫ x in M.cell idx, φ.evalCell idx x * divCell V idx x) +
        cellTracePairing M φ V idx =
      ∫ x in M.cell idx, ∑ k : Fin d, φ.gradCell idx k x * (V k).evalCell idx x := by
  have hdiv : (∫ x in M.cell idx, φ.evalCell idx x * divCell V idx x) =
      ∑ k : Fin d, ∫ x in M.cell idx, φ.evalCell idx x * (V k).gradCell idx k x := by
    simp_rw [divCell_apply, Finset.mul_sum]
    refine integral_finsetSum _ fun k _ ↦ integrableOn_cell_of_continuous M idx
      ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _))
  have hgrad : (∫ x in M.cell idx, ∑ k : Fin d, φ.gradCell idx k x * (V k).evalCell idx x) =
      ∑ k : Fin d, ∫ x in M.cell idx, φ.gradCell idx k x * (V k).evalCell idx x :=
    integral_finsetSum _ fun k _ ↦ integrableOn_cell_of_continuous M idx
      ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _))
  rw [hdiv, hgrad, cellTracePairing, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hibp := cell_ibp_coord M idx k φ (V k)
  have hadd : (∫ x in M.cell idx,
        (φ.gradCell idx k x * (V k).evalCell idx x + φ.evalCell idx x * (V k).gradCell idx k x)) =
      (∫ x in M.cell idx, φ.gradCell idx k x * (V k).evalCell idx x) +
        (∫ x in M.cell idx, φ.evalCell idx x * (V k).gradCell idx k x) :=
    integral_add
      (integrableOn_cell_of_continuous M idx
        ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)))
      (integrableOn_cell_of_continuous M idx
        ((continuous_mvPoly_eval_eucl _).mul (continuous_mvPoly_eval_eucl _)))
  rw [hadd] at hibp
  have hside : (∑ side : FaceSide,
      RectMesh.faceSign side *
        ∫ y in M.faceDomain idx k,
          φ.evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
      (∫ y in M.faceDomain idx k,
          φ.evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y) *
            (V k).evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y)) -
        (∫ y in M.faceDomain idx k,
          φ.evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y) *
            (V k).evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y)) := by
    have huniv : (Finset.univ : Finset FaceSide) = {.lower, .upper} := rfl
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [RectMesh.faceSign, RectMesh.faceCoord]
    ring
  rw [hside]
  linarith

end Papers.arxiv_2505_20210
