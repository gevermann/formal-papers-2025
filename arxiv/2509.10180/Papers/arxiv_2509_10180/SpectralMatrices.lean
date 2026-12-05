module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.GridOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact

/-! # Spectral Matrix Representations of the Discrete Laplacian and Nonlocal Convolution

This module formalizes the matrix and spectral representations of the discrete spatial operators
from Section 2 of Zhang and Wang (`arXiv:2509.10180v1`), including the staggered one-dimensional
node sets, the Kronecker-product negative discrete Laplacian matrix $A_h = I \otimes D_h +
D_h \otimes I$ and its eigenvalues, the block-circulant nonlocal convolution matrix $A_J$ and its
eigenvalues, the discrete diffusivity gap $\gamma_0$, and the explicit $h$-independent
convolution-Laplacian constant $C_J$.

## Main declarations

- `edgeNodeSet`, `cellNodeSet`, `extCellNodeSet`, `VecEdgeGrid`, `gradH`: one-dimensional staggered
  grid node sets $V_N, C_N, C_{\bar{N}}$ and the discrete vector gradient operator $\nabla_h$.
- `diff1DMatrix`, `negLaplacianMatrix`, `laplacianEigenvalue`, `cosGridMode`,
  `negLaplacianMatrix_mulVec_eq_neg_laplacianH`, `negLaplacianMatrix_isSymm`,
  `negLaplacianMatrix_diag_dominant`, `negLaplacianMatrix_posSemidef`,
  `negLaplacianMatrix_mulVec_cosGridMode`, `negLaplacianMatrix_mulVec_eq_zero_iff`: matrix
  representation $A_h = I \otimes D_h + D_h \otimes I$ of $-\Delta_h$ and its spectral properties.
- `rightCirculant`, `nonlocalDiagConst`, `nonlocalBlock`, `nonlocalBlockCirculant`,
  `nonlocalMatrix`, `nonlocalEigenvalue`, `nonlocalMatrix_eq_blockCirculant`,
  `nonlocalMatrix_mulVec_eq`, `nonlocalMatrix_isSymm`, `nonlocalMatrix_diag_dominant`,
  `nonlocalMatrix_posSemidef`, `nonlocalMatrix_mulVec_oneCellGrid`,
  `nonlocalMatrix_mulVec_cosGridMode`: block-circulant nonlocal convolution matrix $A_J$ and its
  spectral properties.
- `nonlocalGap`, `convLaplacianConst`, `convLaplacianConst_pos`, `convLaplacianConst_spec`,
  `gridStep_sq_cellInner_gridConv_le`: discrete diffusivity gap $\gamma_0$ and explicit
  $h$-independent convolution-Laplacian constant $C_J$.

## Source correspondence

- Section 2.1, node sets $V_N, C_N, C_{\bar{N}}$, $\nabla_h$, $D_h$, Eq. (2.8) $A_h$, and
  $\lambda_{k,l}^{A_h}$ (`NCHV3.tex`, lines 194–202, 227–230,
  262–281, `\label{eq29}`).
- Section 2.2, block-circulant matrix $A_J$ Eq. (2.10), $\lambda_{k,l}^{A_J}$, and diffusivity
  condition Eq. (2.11) $\gamma_0 > 0$ (`NCHV3.tex`, lines 290–316,
  `\label{eq28}`, `\label{eq-assum1}`).
- Section 3.1, $H_h^{-1}$ convolution bound Eq. (3.6) (`NCHV3.tex`,
  lines 422–427, `\label{eq4}`).
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators ContDiff Matrix Kronecker

/-! ### Section 2.1: Staggered Grid Node Sets and Discrete Vector Gradient -/

/-- One-dimensional edge-centered node set $V_N = \{i h \mid i = 0, \dots, N\}$. -/
def edgeNodeSet (L : ℝ) (N : ℕ) : Set ℝ :=
  Set.range fun i : Fin (N + 1) ↦ (i.val : ℝ) * gridStep L N

theorem edgeNodeSet_def (L : ℝ) (N : ℕ) :
    edgeNodeSet L N = Set.range fun i : Fin (N + 1) ↦ (i.val : ℝ) * gridStep L N := by
  delta edgeNodeSet; rfl

/-- One-dimensional interior cell-centered node set
$C_N = \{(i - 1/2) h \mid i = 1, \dots, N\}$. -/
def cellNodeSet (L : ℝ) (N : ℕ) : Set ℝ :=
  Set.range fun i : Fin N ↦ ((i.val : ℝ) + 1 / 2) * gridStep L N

theorem cellNodeSet_def (L : ℝ) (N : ℕ) :
    cellNodeSet L N = Set.range fun i : Fin N ↦ ((i.val : ℝ) + 1 / 2) * gridStep L N := by
  delta cellNodeSet; rfl

/-- One-dimensional ghost-extended cell-centered node set
$C_{\bar{N}} = \{(i - 1/2) h \mid i = 0, \dots, N + 1\}$. -/
def extCellNodeSet (L : ℝ) (N : ℕ) : Set ℝ :=
  Set.range fun i : Fin (N + 2) ↦ ((i.val : ℝ) - 1 / 2) * gridStep L N

theorem extCellNodeSet_def (L : ℝ) (N : ℕ) :
    extCellNodeSet L N = Set.range fun i : Fin (N + 2) ↦ ((i.val : ℝ) - 1 / 2) * gridStep L N := by
  delta extCellNodeSet; rfl

/-- Vector-valued staggered edge grid space
$\vec{\mathcal{E}}_{N \times N}^{per} = \mathcal{E}_{N \times N}^{x, per} \times
\mathcal{E}_{N \times N}^{y, per}$. -/
abbrev VecEdgeGrid (N : ℕ) : Type := EdgeXGrid N × EdgeYGrid N

/-- Discrete staggered gradient $\nabla_h \phi = (D_x \phi, D_y \phi)^T$. -/
def gradH (L : ℝ) {N : ℕ} (φ : CellGrid N) : VecEdgeGrid N :=
  (gradX L φ, gradY L φ)

@[simp]
theorem gradH_fst (L : ℝ) {N : ℕ} (φ : CellGrid N) : (gradH L φ).1 = gradX L φ := by
  delta gradH; rfl

@[simp]
theorem gradH_snd (L : ℝ) {N : ℕ} (φ : CellGrid N) : (gradH L φ).2 = gradY L φ := by
  delta gradH; rfl

theorem divH_gradH (L : ℝ) {N : ℕ} (φ : CellGrid N) :
    divH L (gradH L φ).1 (gradH L φ).2 = laplacianH L φ := by
  rw [gradH_fst, gradH_snd, laplacianH_def]

/-! ### Section 2.1: Matrix Representation $A_h = I \otimes D_h + D_h \otimes I$ and Spectrum -/

/-- One-dimensional periodic negative second-difference matrix $D_h$ of order $N$. -/
def diff1DMatrix (L : ℝ) (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  fun i j ↦
    -((if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0) -
        2 * (if j = i then (1 : ℝ) else 0)) / gridStep L N ^ 2

@[simp]
theorem diff1DMatrix_apply (L : ℝ) (N : ℕ) (i j : ZMod N) :
    diff1DMatrix L N i j =
      -((if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0) -
          2 * (if j = i then (1 : ℝ) else 0)) / gridStep L N ^ 2 := by
  delta diff1DMatrix; rfl

theorem diff1DMatrix_isSymm (L : ℝ) (N : ℕ) : (diff1DMatrix L N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, diff1DMatrix_apply]
  have h1 : (i = j + 1) ↔ (j = i - 1) := ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩
  have h2 : (i = j - 1) ↔ (j = i + 1) := ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩
  have h3 : (i = j) ↔ (j = i) := eq_comm
  simp only [h1, h2, h3]
  ring

theorem diff1DMatrix_mulVec_apply (L : ℝ) (N : ℕ) [NeZero N] (v : ZMod N → ℝ) (i : ZMod N) :
    (diff1DMatrix L N *ᵥ v) i = (2 * v i - v (i + 1) - v (i - 1)) / gridStep L N ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, diff1DMatrix_apply]
  have hsum :
      ∑ j : ZMod N,
        (-((if j = i + 1 then (1 : ℝ) else 0) + (if j = i - 1 then (1 : ℝ) else 0) -
          2 * (if j = i then (1 : ℝ) else 0)) / gridStep L N ^ 2) * v j =
      (∑ j : ZMod N, (-(if j = i + 1 then v j else 0) + -(if j = i - 1 then v j else 0) +
        2 * (if j = i then v j else 0))) / gridStep L N ^ 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

/-- Two-dimensional periodic negative discrete Laplacian matrix
$A_h = I \otimes D_h + D_h \otimes I$. -/
def negLaplacianMatrix (L : ℝ) (N : ℕ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ diff1DMatrix L N +
    diff1DMatrix L N ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ)

theorem negLaplacianMatrix_def (L : ℝ) (N : ℕ) :
    negLaplacianMatrix L N =
      (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ diff1DMatrix L N +
        diff1DMatrix L N ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ) := by
  delta negLaplacianMatrix; rfl

/-- The Kronecker matrix $A_h = I \otimes D_h + D_h \otimes I$ represents $-\Delta_h$ on
periodic cell-centered grid functions. -/
theorem negLaplacianMatrix_mulVec_eq_neg_laplacianH (L : ℝ) (N : ℕ) [NeZero N] (φ : CellGrid N) :
    negLaplacianMatrix L N *ᵥ φ = fun p ↦ -laplacianH L φ p := by
  funext ⟨p1, p2⟩
  rw [negLaplacianMatrix_def, Matrix.add_mulVec, Pi.add_apply]
  have h1 : (((1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ diff1DMatrix L N) *ᵥ φ) (p1, p2) =
      (diff1DMatrix L N *ᵥ fun j ↦ φ (p1, j)) p2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hite : ∀ x : ZMod N,
        (∑ y : ZMod N, (if p1 = x then (1 : ℝ) else 0) * diff1DMatrix L N p2 y * φ (x, y)) =
          if p1 = x then ∑ y : ZMod N, diff1DMatrix L N p2 y * φ (x, y) else 0 := by
      intro x; by_cases hx : p1 = x <;> simp [hx]
    simp_rw [hite]
    simp
  have h2 : ((diff1DMatrix L N ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ)) *ᵥ φ) (p1, p2) =
      (diff1DMatrix L N *ᵥ fun i ↦ φ (i, p2)) p1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type_right]
    have hite : ∀ y : ZMod N,
        (∑ x : ZMod N, diff1DMatrix L N p1 x * (if p2 = y then (1 : ℝ) else 0) * φ (x, y)) =
          if p2 = y then ∑ x : ZMod N, diff1DMatrix L N p1 x * φ (x, y) else 0 := by
      intro y; by_cases hy : p2 = y <;> simp [hy]
    simp_rw [hite]
    simp
  rw [h1, h2, diff1DMatrix_mulVec_apply, diff1DMatrix_mulVec_apply, laplacianH_apply_eq]
  ring

/-- The negative discrete Laplacian matrix $A_h$ is symmetric. -/
theorem negLaplacianMatrix_isSymm (L : ℝ) (N : ℕ) :
    (negLaplacianMatrix L N).IsSymm := by
  ext p q
  simp only [negLaplacianMatrix_def, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hd1 := congrFun (congrFun (diff1DMatrix_isSymm L N) p.2) q.2
  have hd2 := congrFun (congrFun (diff1DMatrix_isSymm L N) p.1) q.1
  simp only [Matrix.transpose_apply] at hd1 hd2
  simp only [hd1, hd2, eq_comm]

/-- The negative discrete Laplacian matrix $A_h$ is diagonally dominant. -/
theorem negLaplacianMatrix_diag_dominant (L : ℝ) (N : ℕ) [NeZero N]
    (p : ZMod N × ZMod N) :
    ∑ q ∈ Finset.univ.erase p, |negLaplacianMatrix L N p q| ≤ negLaplacianMatrix L N p p := by
  have hrow_zero : ∑ q : ZMod N × ZMod N, negLaplacianMatrix L N p q = 0 := by
    have hmul := congrFun (negLaplacianMatrix_mulVec_eq_neg_laplacianH L N (oneCellGrid N)) p
    have hlap : laplacianH L (oneCellGrid N) p = 0 := by simp
    simpa [Matrix.mulVec, dotProduct, hlap] using hmul
  have hoff_nonpos : ∀ q ∈ Finset.univ.erase p, negLaplacianMatrix L N p q ≤ 0 := by
    intro q hq
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    simp only [negLaplacianMatrix_def, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, diff1DMatrix_apply]
    have hnotboth : ¬(p1 = q1 ∧ p2 = q2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    by_cases heq1 : p1 = q1
    · have hne2 : q2 ≠ p2 := fun h ↦ hnotboth ⟨heq1, h.symm⟩
      have hne2' : p2 ≠ q2 := hne2.symm
      simp only [heq1, ↓reduceIte, hne2, hne2', mul_zero, sub_zero, add_zero, one_mul]
      have hnum : 0 ≤ (if q2 = p2 + 1 then (1 : ℝ) else 0) +
          (if q2 = p2 - 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg _)
    · simp only [heq1, ↓reduceIte, zero_mul, zero_add]
      by_cases heq2 : p2 = q2
      · have hne1 : q1 ≠ p1 := fun h ↦ heq1 h.symm
        simp only [heq2, ↓reduceIte, hne1, mul_one, mul_zero, sub_zero]
        have hnum : 0 ≤ (if q1 = p1 + 1 then (1 : ℝ) else 0) +
            (if q1 = p1 - 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg _)
      · simp [heq2]
  have habs :
      ∑ q ∈ Finset.univ.erase p, |negLaplacianMatrix L N p q| =
        -∑ q ∈ Finset.univ.erase p, negLaplacianMatrix L N p q := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ abs_of_nonpos (hoff_nonpos q hq)
  have hsplit := Finset.add_sum_erase Finset.univ (fun q ↦ negLaplacianMatrix L N p q)
    (Finset.mem_univ p)
  linarith

/-- The negative discrete Laplacian matrix $A_h$ is positive semi-definite. -/
theorem negLaplacianMatrix_posSemidef (L : ℝ) (N : ℕ) [NeZero N] :
    (negLaplacianMatrix L N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨negLaplacianMatrix_isSymm L N, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hmul : dotProduct x (negLaplacianMatrix L N *ᵥ x) = gradInner L x x := by
    rw [negLaplacianMatrix_mulVec_eq_neg_laplacianH, gradInner_eq_neg_cellInner_laplacianH]
    simp only [dotProduct, cellInner_def, mul_neg, Finset.sum_neg_distrib]
  rw [hmul]
  exact gradInner_self_nonneg L x

/-- Eigenvalues $\lambda_{k,l}^{A_h} = \frac{2}{h^2}\left(2 - \cos\frac{2k\pi}{N} -
\cos\frac{2l\pi}{N}\right)$ of the negative discrete Laplacian matrix $A_h$. -/
def laplacianEigenvalue (L : ℝ) (N : ℕ) (k l : ℕ) : ℝ :=
  (2 / gridStep L N ^ 2) *
    (2 - Real.cos (2 * (k : ℝ) * Real.pi / (N : ℝ)) -
      Real.cos (2 * (l : ℝ) * Real.pi / (N : ℝ)))

theorem laplacianEigenvalue_nonneg (L : ℝ) (N : ℕ) (k l : ℕ) :
    0 ≤ laplacianEigenvalue L N k l := by
  unfold laplacianEigenvalue
  refine mul_nonneg (div_nonneg zero_le_two (sq_nonneg _)) ?_
  linarith [Real.cos_le_one (2 * (k : ℝ) * Real.pi / (N : ℝ)),
    Real.cos_le_one (2 * (l : ℝ) * Real.pi / (N : ℝ))]

/-- Real Fourier cosine grid mode $\cos(2\pi (k p_1 + l p_2) / N)$ on `CellGrid N`. -/
def cosGridMode (N : ℕ) (k l : ℕ) : CellGrid N :=
  fun p ↦ Real.cos (2 * Real.pi * ((k : ℝ) * (p.1.val : ℝ) + (l : ℝ) * (p.2.val : ℝ)) / (N : ℝ))

theorem cosGridMode_ne_zero (N : ℕ) (k l : ℕ) : cosGridMode N k l ≠ 0 := by
  intro h
  have h0 := congrFun h (0, 0)
  simp [cosGridMode] at h0

private lemma cos_zmod_angle_eq_int {N : ℕ} [NeZero N] (k l : ℕ) (a b : ℤ) :
    Real.cos (2 * Real.pi * ((k : ℝ) * (((a : ZMod N).val : ℝ)) +
        (l : ℝ) * (((b : ZMod N).val : ℝ))) / (N : ℝ)) =
      Real.cos (2 * Real.pi * ((k : ℝ) * (a : ℝ) + (l : ℝ) * (b : ℝ)) / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨qa, hqa⟩ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ZMod N).val : ℤ) a N).mp (by simp)
  obtain ⟨qb, hqb⟩ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((b : ZMod N).val : ℤ) b N).mp (by simp)
  have ha_eq : (a : ℝ) = ((a : ZMod N).val : ℝ) + (N : ℝ) * (qa : ℝ) := by
    have : a = ((a : ZMod N).val : ℤ) + (N : ℤ) * qa := by linarith
    exact_mod_cast this
  have hb_eq : (b : ℝ) = ((b : ZMod N).val : ℝ) + (N : ℝ) * (qb : ℝ) := by
    have : b = ((b : ZMod N).val : ℤ) + (N : ℤ) * qb := by linarith
    exact_mod_cast this
  set m : ℤ := (k : ℤ) * qa + (l : ℤ) * qb
  have hangle :
      2 * Real.pi * ((k : ℝ) * (a : ℝ) + (l : ℝ) * (b : ℝ)) / (N : ℝ) =
        2 * Real.pi * ((k : ℝ) * ((a : ZMod N).val : ℝ) +
          (l : ℝ) * ((b : ZMod N).val : ℝ)) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    rw [ha_eq, hb_eq]
    push_cast [m]
    field_simp [hN_ne]
    ring
  rw [hangle, Real.cos_add_int_mul_two_pi]

/-- Every Fourier cosine mode is an eigenvector of $A_h$ with eigenvalue $\lambda_{k,l}^{A_h}$. -/
theorem negLaplacianMatrix_mulVec_cosGridMode (L : ℝ) (N : ℕ) [NeZero N] (k l : ℕ) :
    negLaplacianMatrix L N *ᵥ cosGridMode N k l =
      laplacianEigenvalue L N k l • cosGridMode N k l := by
  funext ⟨p1, p2⟩
  rw [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  dsimp only
  rw [laplacianH_apply_eq, Pi.smul_apply, smul_eq_mul]
  have hp1_add : (p1 + 1 : ZMod N) = (((p1.val : ℤ) + 1 : ℤ) : ZMod N) := by simp
  have hp1_sub : (p1 - 1 : ZMod N) = (((p1.val : ℤ) - 1 : ℤ) : ZMod N) := by simp
  have hp2_add : (p2 + 1 : ZMod N) = (((p2.val : ℤ) + 1 : ℤ) : ZMod N) := by simp
  have hp2_sub : (p2 - 1 : ZMod N) = (((p2.val : ℤ) - 1 : ℤ) : ZMod N) := by simp
  have hp1_self : p1 = (((p1.val : ℤ) : ℤ) : ZMod N) := by simp
  have hp2_self : p2 = (((p2.val : ℤ) : ℤ) : ZMod N) := by simp
  set θ₀ : ℝ := 2 * Real.pi * ((k : ℝ) * (p1.val : ℝ) + (l : ℝ) * (p2.val : ℝ)) / (N : ℝ)
  set α : ℝ := 2 * (k : ℝ) * Real.pi / (N : ℝ)
  set β : ℝ := 2 * (l : ℝ) * Real.pi / (N : ℝ)
  have hc_xp : cosGridMode N k l (p1 + 1, p2) = Real.cos (θ₀ + α) := by
    unfold cosGridMode
    conv_lhs => rw [hp1_add, hp2_self]
    rw [cos_zmod_angle_eq_int]
    congr 1; push_cast; simp only [θ₀, α]; ring
  have hc_xm : cosGridMode N k l (p1 - 1, p2) = Real.cos (θ₀ - α) := by
    unfold cosGridMode
    conv_lhs => rw [hp1_sub, hp2_self]
    rw [cos_zmod_angle_eq_int]
    congr 1; push_cast; simp only [θ₀, α]; ring
  have hc_yp : cosGridMode N k l (p1, p2 + 1) = Real.cos (θ₀ + β) := by
    unfold cosGridMode
    conv_lhs => rw [hp1_self, hp2_add]
    rw [cos_zmod_angle_eq_int]
    congr 1; push_cast; simp only [θ₀, β]; ring
  have hc_ym : cosGridMode N k l (p1, p2 - 1) = Real.cos (θ₀ - β) := by
    unfold cosGridMode
    conv_lhs => rw [hp1_self, hp2_sub]
    rw [cos_zmod_angle_eq_int]
    congr 1; push_cast; simp only [θ₀, β]; ring
  have hc0 : cosGridMode N k l (p1, p2) = Real.cos θ₀ := rfl
  rw [hc_xp, hc_xm, hc_yp, hc_ym, hc0, Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub]
  unfold laplacianEigenvalue
  simp only [α, β]
  ring

/-- Zero is a simple eigenvalue of $A_h$ with kernel spanned by the constant grid vector
$E_1 = \mathbf{1}$. -/
theorem negLaplacianMatrix_mulVec_eq_zero_iff {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    (φ : CellGrid N) :
    negLaplacianMatrix L N *ᵥ φ = 0 ↔ ∃ c : ℝ, φ = c • oneCellGrid N := by
  rw [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  constructor
  · intro h0
    set c : ℝ := cellInner φ (oneCellGrid N) / ((N : ℝ) ^ 2)
    set ψ : CellGrid N := φ - c • oneCellGrid N
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hψ_mem : ψ ∈ zeroMeanSubspace N := by
      rw [mem_zeroMeanSubspace_iff]
      have h1 : cellInner (oneCellGrid N) (oneCellGrid N) = (N : ℝ) ^ 2 := by
        simp [cellInner_def, Fintype.card_prod, ZMod.card, sq]
      have hsub : ψ = φ + ((-c) • oneCellGrid N) := by funext p; simp [ψ, sub_eq_add_neg]
      rw [hsub, cellInner_add_left, cellInner_smul_left, h1]
      simp only [c]
      field_simp [hN]
      ring
    have hlap_one : laplacianH L (oneCellGrid N) = 0 := by funext p; simp
    have hψ_lap : (fun p ↦ -laplacianH L ψ p) = 0 := by
      funext p
      have hp := congrFun h0 p
      simp only [ψ, laplacianH_sub, laplacianH_smul, hlap_one, smul_zero, sub_zero] at hp ⊢
      exact hp
    have hψ_zero : ψ = 0 :=
      (negLaplacian_eq_zero_iff_of_mem_zeroMeanSubspace hL hψ_mem).mp hψ_lap
    exact ⟨c, sub_eq_zero.mp hψ_zero⟩
  · rintro ⟨c, rfl⟩
    funext p; simp

/-! ### Section 2.2: Block-Circulant Nonlocal Matrix $A_J$, Spectrum, and Diffusivity Gap -/

/-- Right-shift circulant matrix on `ZMod N` with first row `v`, so entry `(i, j)` is
`v (j - i)`. -/
def rightCirculant {α : Type*} {N : ℕ} (v : ZMod N → α) : Matrix (ZMod N) (ZMod N) α :=
  fun i j ↦ v (j - i)

@[simp]
theorem rightCirculant_apply {α : Type*} {N : ℕ} (v : ZMod N → α) (i j : ZMod N) :
    rightCirculant v i j = v (j - i) := by
  delta rightCirculant; rfl

/-- Diagonal constant $c_0 = \sum_{k,l} J_{k+1/2, l+1/2} - J_{N+1/2, N+1/2}$ of the nonlocal
block-circulant matrix. -/
def nonlocalDiagConst {N : ℕ} [NeZero N] (J : VertexGrid N) : ℝ :=
  (∑ q : ZMod N × ZMod N, J q) - J (0, 0)

/-- Circulant block $E_q$ in the block-circulant representation of $A_J$. -/
def nonlocalBlock {N : ℕ} [NeZero N] (J : VertexGrid N) (q : ZMod N) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  rightCirculant fun s ↦
    if q = 0 ∧ s = 0 then -nonlocalDiagConst J else J (q, -s)

/-- Explicit block-circulant representation $-h^2 \mathrm{circ}(E_0, E_{-1}, \dots, E_1)$ of the
nonlocal convolution operator. -/
def nonlocalBlockCirculant (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  fun p p' ↦ -(gridStep L N ^ 2) * rightCirculant (fun r ↦ nonlocalBlock J (-r)) p.1 p'.1 p.2 p'.2

/-- Nonlocal convolution matrix $A_J$ representing $\phi \mapsto [J \circledast \mathbf{1}]\phi -
[J \circledast \phi]$. -/
def nonlocalMatrix (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  fun p p' ↦ (if p = p' then convOne L J else 0) - gridStep L N ^ 2 * J (p.1 - p'.1, p.2 - p'.2)

@[simp]
theorem nonlocalMatrix_apply (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (p p' : ZMod N × ZMod N) :
    nonlocalMatrix L J p p' =
      (if p = p' then convOne L J else 0) - gridStep L N ^ 2 * J (p.1 - p'.1, p.2 - p'.2) := by
  delta nonlocalMatrix; rfl

/-- The operator matrix `nonlocalMatrix` coincides entrywise with the explicit block-circulant
construction `nonlocalBlockCirculant`. -/
theorem nonlocalMatrix_eq_blockCirculant (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) :
    nonlocalMatrix L J = nonlocalBlockCirculant L J := by
  ext p p'
  simp only [nonlocalMatrix_apply, nonlocalBlockCirculant, rightCirculant_apply, nonlocalBlock,
    nonlocalDiagConst, convOne_def]
  have hsub1 : -(p'.1 - p.1) = p.1 - p'.1 := by ring
  have hsub2 : -(p'.2 - p.2) = p.2 - p'.2 := by ring
  by_cases heq : p = p'
  · subst heq
    simp only [↓reduceIte, sub_self, neg_zero, and_self]
    ring
  · have hcond : ¬(p.1 - p'.1 = 0 ∧ p'.2 - p.2 = 0) := by
      rintro ⟨ha, hb⟩
      exact heq (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb).symm)
    rw [hsub1, hsub2]
    simp only [heq, hcond, ↓reduceIte, zero_sub]
    ring

/-- Matrix-vector multiplication by $A_J$ computes $[J \circledast \mathbf{1}]\phi -
[J \circledast \phi]$. -/
theorem nonlocalMatrix_mulVec_eq (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (φ : CellGrid N)
    (p : ZMod N × ZMod N) :
    (nonlocalMatrix L J *ᵥ φ) p = convOne L J * φ p - gridConv L J φ p := by
  simp only [Matrix.mulVec, dotProduct, nonlocalMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, gridConv_apply,
    Finset.mul_sum]
  congr 1
  let eqv : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
    { toFun := fun p' ↦ (p.1 - p'.1, p.2 - p'.2)
      invFun := fun q ↦ (p.1 - q.1, p.2 - q.2)
      left_inv := fun p' ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  refine (Finset.sum_congr rfl fun p' _ ↦ ?_).trans
    (Equiv.sum_comp eqv (fun q ↦ gridStep L N ^ 2 * (J q * φ (p.1 - q.1, p.2 - q.2))))
  simp only [eqv, Equiv.coe_fn_mk, sub_sub_cancel]; ring

/-- For an even periodic kernel $J$, the nonlocal matrix $A_J$ is symmetric. -/
theorem nonlocalMatrix_isSymm (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) :
    (nonlocalMatrix L J).IsSymm := by
  ext p p'
  simp only [Matrix.transpose_apply, nonlocalMatrix_apply, eq_comm (a := p')]
  have heven := (isEvenVertex_iff J).mp hJ_even (p.1 - p'.1, p.2 - p'.2)
  have hneg : (-(p.1 - p'.1), -(p.2 - p'.2)) = (p'.1 - p.1, p'.2 - p.2) := by ext <;> ring
  rw [hneg] at heven
  rw [heven]

/-- Each row of $A_J$ sums to zero, and $E_1 = \mathbf{1}$ is in the kernel of $A_J$. -/
theorem nonlocalMatrix_mulVec_oneCellGrid (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) :
    nonlocalMatrix L J *ᵥ oneCellGrid N = 0 := by
  funext p
  rw [nonlocalMatrix_mulVec_eq, oneCellGrid_apply, gridConv_oneCellGrid, mul_one, sub_self,
    Pi.zero_apply]

/-- For a nonnegative periodic kernel $J \ge 0$, the nonlocal matrix $A_J$ is diagonally
dominant. -/
theorem nonlocalMatrix_diag_dominant (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (p : ZMod N × ZMod N) :
    ∑ p' ∈ Finset.univ.erase p, |nonlocalMatrix L J p p'| ≤ nonlocalMatrix L J p p := by
  have hrow : ∑ p' : ZMod N × ZMod N, nonlocalMatrix L J p p' = 0 := by
    have h1 := congrFun (nonlocalMatrix_mulVec_oneCellGrid L J) p
    simpa [Matrix.mulVec, dotProduct] using h1
  have hoff : ∀ p' ∈ Finset.univ.erase p, nonlocalMatrix L J p p' ≤ 0 := by
    intro p' hp'
    have hne : p ≠ p' := (Finset.mem_erase.mp hp').1.symm
    simp only [nonlocalMatrix_apply, hne, ↓reduceIte, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (hJ_nn _))
  have habs :
      ∑ p' ∈ Finset.univ.erase p, |nonlocalMatrix L J p p'| =
        -∑ p' ∈ Finset.univ.erase p, nonlocalMatrix L J p p' := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p' hp' ↦ abs_of_nonpos (hoff p' hp')
  have hsplit := Finset.add_sum_erase Finset.univ (fun p' ↦ nonlocalMatrix L J p p')
    (Finset.mem_univ p)
  linarith

theorem cellInner_nonlocalMatrix_mulVec_nonneg (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (φ : CellGrid N) :
    0 ≤ cellInner φ (nonlocalMatrix L J *ᵥ φ) := by
  have hrew :
      cellInner φ (nonlocalMatrix L J *ᵥ φ) =
        convOne L J * cellInner φ φ - cellInner φ (gridConv L J φ) := by
    simp only [cellInner_def, nonlocalMatrix_mulVec_eq, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have habs := abs_cellInner_gridConv_le L hJ_nn φ φ one_pos
  have hle : cellInner φ (gridConv L J φ) ≤ convOne L J * cellInner φ φ := by
    have h1 : (1 / 2 : ℝ) * cellInner φ φ + (1 / (2 * (1 : ℝ))) * cellInner φ φ =
        cellInner φ φ := by ring
    rw [h1] at habs
    exact le_of_abs_le habs
  linarith

/-- For an even nonnegative periodic kernel $J$, the nonlocal matrix $A_J$ is positive
semi-definite. -/
theorem nonlocalMatrix_posSemidef (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (hJ_nn : ∀ q, 0 ≤ J q) :
    (nonlocalMatrix L J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨nonlocalMatrix_isSymm L hJ_even, fun φ ↦ ?_⟩
  simpa [dotProduct, cellInner_def] using cellInner_nonlocalMatrix_mulVec_nonneg L hJ_nn φ

/-- Eigenvalues $\lambda_{k,l}^{A_J} = h^2 \sum_{i,j} J_{i+1/2, j+1/2}
\left(1 - \cos\left(\frac{2\pi k i}{N} + \frac{2\pi l j}{N}\right)\right)$ of $A_J$. -/
def nonlocalEigenvalue (L : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (k l : ℕ) : ℝ :=
  gridStep L N ^ 2 *
    ∑ q : ZMod N × ZMod N,
      J q * (1 - Real.cos (2 * Real.pi * ((k : ℝ) * (q.1.val : ℝ) +
        (l : ℝ) * (q.2.val : ℝ)) / (N : ℝ)))

theorem nonlocalEigenvalue_nonneg (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (k l : ℕ) :
    0 ≤ nonlocalEigenvalue L J k l := by
  unfold nonlocalEigenvalue
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hJ_nn q) ?_)
  linarith [Real.cos_le_one
    (2 * Real.pi * ((k : ℝ) * (q.1.val : ℝ) + (l : ℝ) * (q.2.val : ℝ)) / (N : ℝ))]

private lemma sin_zmod_angle_eq_int {N : ℕ} [NeZero N] (k l : ℕ) (a b : ℤ) :
    Real.sin (2 * Real.pi * ((k : ℝ) * (((a : ZMod N).val : ℝ)) +
        (l : ℝ) * (((b : ZMod N).val : ℝ))) / (N : ℝ)) =
      Real.sin (2 * Real.pi * ((k : ℝ) * (a : ℝ) + (l : ℝ) * (b : ℝ)) / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨qa, hqa⟩ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ZMod N).val : ℤ) a N).mp (by simp)
  obtain ⟨qb, hqb⟩ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((b : ZMod N).val : ℤ) b N).mp (by simp)
  have ha_eq : (a : ℝ) = ((a : ZMod N).val : ℝ) + (N : ℝ) * (qa : ℝ) := by
    have : a = ((a : ZMod N).val : ℤ) + (N : ℤ) * qa := by linarith
    exact_mod_cast this
  have hb_eq : (b : ℝ) = ((b : ZMod N).val : ℝ) + (N : ℝ) * (qb : ℝ) := by
    have : b = ((b : ZMod N).val : ℤ) + (N : ℤ) * qb := by linarith
    exact_mod_cast this
  set m : ℤ := (k : ℤ) * qa + (l : ℤ) * qb
  have hangle :
      2 * Real.pi * ((k : ℝ) * (a : ℝ) + (l : ℝ) * (b : ℝ)) / (N : ℝ) =
        2 * Real.pi * ((k : ℝ) * ((a : ZMod N).val : ℝ) +
          (l : ℝ) * ((b : ZMod N).val : ℝ)) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    rw [ha_eq, hb_eq]
    push_cast [m]
    field_simp [hN_ne]
    ring
  rw [hangle, Real.sin_add_int_mul_two_pi]

/-- For an even periodic kernel $J$, every Fourier cosine mode is an eigenvector of $A_J$ with
eigenvalue $\lambda_{k,l}^{A_J}$. -/
theorem nonlocalMatrix_mulVec_cosGridMode (L : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (k l : ℕ) :
    nonlocalMatrix L J *ᵥ cosGridMode N k l =
      nonlocalEigenvalue L J k l • cosGridMode N k l := by
  funext p
  rw [nonlocalMatrix_mulVec_eq, Pi.smul_apply, smul_eq_mul]
  set θp : ℝ := 2 * Real.pi * ((k : ℝ) * (p.1.val : ℝ) + (l : ℝ) * (p.2.val : ℝ)) / (N : ℝ)
  set α : ZMod N × ZMod N → ℝ := fun q ↦
    2 * Real.pi * ((k : ℝ) * (q.1.val : ℝ) + (l : ℝ) * (q.2.val : ℝ)) / (N : ℝ)
  have hshift_cos : ∀ q : ZMod N × ZMod N,
      cosGridMode N k l (p.1 - q.1, p.2 - q.2) =
        Real.cos θp * Real.cos (α q) + Real.sin θp * Real.sin (α q) := by
    intro q
    unfold cosGridMode
    have hq1 : p.1 - q.1 = (((p.1.val : ℤ) - (q.1.val : ℤ) : ℤ) : ZMod N) := by simp
    have hq2 : p.2 - q.2 = (((p.2.val : ℤ) - (q.2.val : ℤ) : ℤ) : ZMod N) := by simp
    rw [hq1, hq2, cos_zmod_angle_eq_int]
    have hdiff :
        2 * Real.pi * ((k : ℝ) * (((p.1.val : ℤ) - (q.1.val : ℤ) : ℤ) : ℝ) +
            (l : ℝ) * (((p.2.val : ℤ) - (q.2.val : ℤ) : ℤ) : ℝ)) / (N : ℝ) =
          θp - α q := by
      push_cast; simp only [θp, α]; ring
    rw [hdiff, Real.cos_sub]
  have hsin_zero : ∑ q : ZMod N × ZMod N, J q * Real.sin (α q) = 0 := by
    let negEqv : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
      { toFun := fun q ↦ (-q.1, -q.2)
        invFun := fun q ↦ (-q.1, -q.2)
        left_inv := fun q ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp }
    have hcomp :
        ∑ q : ZMod N × ZMod N, J q * Real.sin (α q) =
          ∑ q : ZMod N × ZMod N, J (-q.1, -q.2) * Real.sin (α (-q.1, -q.2)) :=
      (Equiv.sum_comp negEqv (fun q ↦ J q * Real.sin (α q))).symm
    have hneg_sin : ∀ q : ZMod N × ZMod N, Real.sin (α (-q.1, -q.2)) = -Real.sin (α q) := by
      intro q
      have hn1 : (-q.1 : ZMod N) = ((-(q.1.val : ℤ) : ℤ) : ZMod N) := by simp
      have hn2 : (-q.2 : ZMod N) = ((-(q.2.val : ℤ) : ℤ) : ZMod N) := by simp
      simp only [α]
      rw [hn1, hn2, sin_zmod_angle_eq_int]
      have harg :
          2 * Real.pi * ((k : ℝ) * ((-(q.1.val : ℤ) : ℤ) : ℝ) +
              (l : ℝ) * ((-(q.2.val : ℤ) : ℤ) : ℝ)) / (N : ℝ) = -α q := by
        push_cast; simp only [α]; ring
      rw [harg, Real.sin_neg]
    have hsum_neg :
        ∑ q : ZMod N × ZMod N, J (-q.1, -q.2) * Real.sin (α (-q.1, -q.2)) =
          -∑ q : ZMod N × ZMod N, J q * Real.sin (α q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [(isEvenVertex_iff J).mp hJ_even q, hneg_sin q, mul_neg]
    linarith
  have hconv :
      gridConv L J (cosGridMode N k l) p =
        (gridStep L N ^ 2 * ∑ q : ZMod N × ZMod N, J q * Real.cos (α q)) * Real.cos θp := by
    rw [gridConv_apply]
    have hsum :
        ∑ q : ZMod N × ZMod N, J q * cosGridMode N k l (p.1 - q.1, p.2 - q.2) =
          Real.cos θp * (∑ q : ZMod N × ZMod N, J q * Real.cos (α q)) +
            Real.sin θp * (∑ q : ZMod N × ZMod N, J q * Real.sin (α q)) := by
      simp_rw [hshift_cos]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum, hsin_zero, mul_zero, add_zero]
    ring
  rw [hconv, convOne_def, nonlocalEigenvalue]
  change (gridStep L N ^ 2 * ∑ q, J q) * Real.cos θp -
      (gridStep L N ^ 2 * ∑ q, J q * Real.cos (α q)) * Real.cos θp =
    (gridStep L N ^ 2 * ∑ q, J q * (1 - Real.cos (α q))) * Real.cos θp
  have hsub_sum :
      (∑ q : ZMod N × ZMod N, J q) - ∑ q : ZMod N × ZMod N, J q * Real.cos (α q) =
        ∑ q : ZMod N × ZMod N, J q * (1 - Real.cos (α q)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  calc
    (gridStep L N ^ 2 * ∑ q, J q) * Real.cos θp -
        (gridStep L N ^ 2 * ∑ q, J q * Real.cos (α q)) * Real.cos θp
      = gridStep L N ^ 2 * ((∑ q, J q) - ∑ q, J q * Real.cos (α q)) * Real.cos θp := by ring
    _ = (gridStep L N ^ 2 * ∑ q, J q * (1 - Real.cos (α q))) * Real.cos θp := by rw [hsub_sum]

/-- Discrete diffusivity gap $\gamma_0 := \varepsilon^2 [J \circledast \mathbf{1}] - 1$. -/
def nonlocalGap (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) : ℝ :=
  ε ^ 2 * convOne L J - 1

theorem nonlocalGap_def (L ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) :
    nonlocalGap L ε J = ε ^ 2 * convOne L J - 1 := by
  delta nonlocalGap; rfl

/-- Explicit $h$-independent constant $C_J > 0$ governing the discrete convolution-Laplacian
estimate for a smooth periodic kernel $J_{\mathrm{cont}}$. -/
def convLaplacianConst (L : ℝ) (J_cont : ℝ × ℝ → ℝ) : ℝ :=
  2 * max (sSup ((fun x ↦ ‖fderiv ℝ J_cont x‖) '' (Set.Icc 0 L ×ˢ Set.Icc 0 L))) 1 ^ 2 * L ^ 4

theorem convLaplacianConst_pos {L : ℝ} (hL : 0 < L) (J_cont : ℝ × ℝ → ℝ) :
    0 < convLaplacianConst L J_cont := by
  unfold convLaplacianConst
  have hmax : (0 : ℝ) < max (sSup ((fun x ↦ ‖fderiv ℝ J_cont x‖) ''
      (Set.Icc 0 L ×ˢ Set.Icc 0 L))) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

/-- Uniform $h$-independent discrete convolution-Laplacian estimate with explicit constant
`convLaplacianConst L J_cont`. -/
theorem convLaplacianConst_spec {L : ℝ} (hL : 0 < L) {J_cont : ℝ × ℝ → ℝ}
    (hJ_smooth : ContDiff ℝ ∞ J_cont)
    (hJ_per_x : ∀ x y, J_cont (x + L, y) = J_cont (x, y))
    (hJ_per_y : ∀ x y, J_cont (x, y + L) = J_cont (x, y))
    (N : ℕ) [NeZero N] (φ ψ : CellGrid N) {α : ℝ} (hα : 0 < α) :
    -(2 * gridStep L N ^ 2 *
        cellInner (gridConv L (restrictVertex L N J_cont) ψ) (laplacianH L φ)) ≤
      (convLaplacianConst L J_cont / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2 := by
  set Kset : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 L
  have hK_comp : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have hf1 : ContDiff ℝ 1 J_cont := hJ_smooth.of_le (by simp)
  have hf_diff : Differentiable ℝ J_cont := hf1.differentiable one_ne_zero
  have hf_cont_fderiv : Continuous fun x ↦ ‖fderiv ℝ J_cont x‖ :=
    (hf1.continuous_fderiv one_ne_zero).norm
  have hbdd : BddAbove ((fun x ↦ ‖fderiv ℝ J_cont x‖) '' Kset) :=
    (hK_comp.image hf_cont_fderiv).bddAbove
  set M : ℝ := max (sSup ((fun x ↦ ‖fderiv ℝ J_cont x‖) '' Kset)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ x ∈ Kset, ‖fderiv ℝ J_cont x‖ ≤ M := fun x hx ↦
    le_trans (le_csSup hbdd (Set.mem_image_of_mem _ hx)) (le_max_left _ _)
  have hh : 0 < gridStep L N := gridStep_pos hL N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hML : (N : ℝ) ^ 2 * gridStep L N ^ 2 = L ^ 2 := mul_gridStep_sq L N
  have hdiff_bound : ∀ q : ZMod N × ZMod N,
      |(restrictVertex L N J_cont (q.1 + 1, q.2) - restrictVertex L N J_cont q) /
          gridStep L N| ≤ M ∧
      |(restrictVertex L N J_cont (q.1, q.2 + 1) - restrictVertex L N J_cont q) /
          gridStep L N| ≤ M := by
    intro q
    set x₀ := (q.1.val : ℝ) * gridStep L N
    set y₀ := (q.2.val : ℝ) * gridStep L N
    have hx₀_nn : 0 ≤ x₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hy₀_nn : 0 ≤ y₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hx₀_le : x₀ + gridStep L N ≤ L := by
      have hq1 : (q.1.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast q.1.val_lt
      calc x₀ + gridStep L N = ((q.1.val : ℝ) + 1) * gridStep L N := by ring
        _ ≤ (N : ℝ) * gridStep L N := mul_le_mul_of_nonneg_right hq1 hh.le
        _ = L := by rw [gridStep_def]; field_simp [hN_ne]
    have hy₀_le : y₀ + gridStep L N ≤ L := by
      have hq2 : (q.2.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast q.2.val_lt
      calc y₀ + gridStep L N = ((q.2.val : ℝ) + 1) * gridStep L N := by ring
        _ ≤ (N : ℝ) * gridStep L N := mul_le_mul_of_nonneg_right hq2 hh.le
        _ = L := by rw [gridStep_def]; field_simp [hN_ne]
    have hwrap_x : restrictVertex L N J_cont (q.1 + 1, q.2) = J_cont (x₀ + gridStep L N, y₀) := by
      simp only [restrictVertex_apply]
      by_cases hw : q.1.val + 1 = N
      · have hq1 : q.1 + 1 = 0 := by
          have : ((q.1.val + 1 : ℕ) : ZMod N) = 0 := by rw [hw, ZMod.natCast_self]
          simpa [Nat.cast_add] using this
        have hx : x₀ + gridStep L N = 0 + L := by
          have hc : (q.1.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hw
          calc x₀ + gridStep L N = ((q.1.val : ℝ) + 1) * gridStep L N := by ring
            _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hc, gridStep_def]
            _ = 0 + L := by field_simp [hN_ne]; ring
        rw [hq1, ZMod.val_zero, Nat.cast_zero, zero_mul, hx, hJ_per_x]
      · have hval : (q.1 + 1).val = q.1.val + 1 := by
          have hc : ((q.1.val + 1 : ℕ) : ZMod N) = q.1 + 1 := by simp [Nat.cast_add]
          rw [← hc, ZMod.val_natCast_of_lt (by have := q.1.val_lt; omega)]
        rw [hval, Nat.cast_add, Nat.cast_one]
        congr 1; ext
        · simp only [x₀]; ring
        · rfl
    have hwrap_y : restrictVertex L N J_cont (q.1, q.2 + 1) = J_cont (x₀, y₀ + gridStep L N) := by
      simp only [restrictVertex_apply]
      by_cases hw : q.2.val + 1 = N
      · have hq2 : q.2 + 1 = 0 := by
          have : ((q.2.val + 1 : ℕ) : ZMod N) = 0 := by rw [hw, ZMod.natCast_self]
          simpa [Nat.cast_add] using this
        have hy : y₀ + gridStep L N = 0 + L := by
          have hc : (q.2.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hw
          calc y₀ + gridStep L N = ((q.2.val : ℝ) + 1) * gridStep L N := by ring
            _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hc, gridStep_def]
            _ = 0 + L := by field_simp [hN_ne]; ring
        rw [hq2, ZMod.val_zero, Nat.cast_zero, zero_mul, hy, hJ_per_y]
      · have hval : (q.2 + 1).val = q.2.val + 1 := by
          have hc : ((q.2.val + 1 : ℕ) : ZMod N) = q.2 + 1 := by simp [Nat.cast_add]
          rw [← hc, ZMod.val_natCast_of_lt (by have := q.2.val_lt; omega)]
        rw [hval, Nat.cast_add, Nat.cast_one]
        congr 1; ext
        · rfl
        · simp only [y₀]; ring
    constructor
    · let gx : ℝ → ℝ := fun t ↦ J_cont (t, y₀)
      have hlt_x : x₀ < x₀ + gridStep L N := by linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gx _ hlt_x
        ((hf_diff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
        (fun t _ ↦ (hf_diff (t, y₀)).hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t y₀)))
      have hc_mem : (c, y₀) ∈ Kset :=
        ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, ⟨hy₀_nn, by linarith⟩⟩
      rw [hwrap_x, restrictVertex_apply]
      change |(gx (x₀ + gridStep L N) - gx x₀) / gridStep L N| ≤ M
      have hdx : gridStep L N = x₀ + gridStep L N - x₀ := by ring
      conv_lhs => arg 1; arg 2; rw [hdx]
      rw [← hslope, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ J_cont (c, y₀) ((1 : ℝ), (0 : ℝ))‖
          ≤ ‖fderiv ℝ J_cont (c, y₀)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * 1 := mul_le_mul (hM_bound _ hc_mem) (by simp) (norm_nonneg _) hM_pos.le
        _ = M := mul_one M
    · let gy : ℝ → ℝ := fun t ↦ J_cont (x₀, t)
      have hlt_y : y₀ < y₀ + gridStep L N := by linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gy _ hlt_y
        ((hf_diff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        (fun t _ ↦ (hf_diff (x₀, t)).hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_const t x₀) (hasDerivAt_id' t)))
      have hc_mem : (x₀, c) ∈ Kset :=
        ⟨⟨hx₀_nn, by linarith⟩, ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
      rw [hwrap_y, restrictVertex_apply]
      change |(gy (y₀ + gridStep L N) - gy y₀) / gridStep L N| ≤ M
      have hdy : gridStep L N = y₀ + gridStep L N - y₀ := by ring
      conv_lhs => arg 1; arg 2; rw [hdy]
      rw [← hslope, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ J_cont (x₀, c) ((0 : ℝ), (1 : ℝ))‖
          ≤ ‖fderiv ℝ J_cont (x₀, c)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * 1 := mul_le_mul (hM_bound _ hc_mem) (by simp) (norm_nonneg _) hM_pos.le
        _ = M := mul_one M
  set f := restrictVertex L N J_cont
  set w := gridConv L f ψ
  have hcs_shift : ∀ p : ZMod N × ZMod N,
      (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 ≤ (N : ℝ) ^ 2 * cellInner ψ ψ := by
    intro p
    let eqv : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
      { toFun := fun q ↦ (p.1 - q.1, p.2 - q.2)
        invFun := fun q ↦ (p.1 - q.1, p.2 - q.2)
        left_inv := fun q ↦ by ext <;> simp
        right_inv := fun q ↦ by ext <;> simp }
    have hsh : ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)| =
        ∑ q : ZMod N × ZMod N, (1 : ℝ) * |ψ q| :=
      (Equiv.sum_comp eqv (fun q ↦ |ψ q|)).trans (by simp)
    rw [hsh]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N × ZMod N))
      (fun _ ↦ (1 : ℝ)) (fun q ↦ |ψ q|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_mul, sq_abs] at hcs
    simpa [cellInner_def, sq] using hcs
  have hgx_eq : ∀ p : ZMod N × ZMod N,
      gradX L w p = gridStep L N ^ 2 *
        ∑ q : ZMod N × ZMod N, ((f (q.1 + 1, q.2) - f q) / gridStep L N) *
          ψ (p.1 - q.1, p.2 - q.2) := by
    intro p
    let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
      Equiv.prodCongr (Equiv.addRight (1 : ZMod N)) (Equiv.refl (ZMod N))
    have hsh : ∑ q : ZMod N × ZMod N, f q * ψ (p.1 + 1 - q.1, p.2 - q.2) =
        ∑ q : ZMod N × ZMod N, f (q.1 + 1, q.2) * ψ (p.1 - q.1, p.2 - q.2) :=
      (Equiv.sum_comp e (fun q ↦ f q * ψ (p.1 + 1 - q.1, p.2 - q.2))).symm.trans
        (Finset.sum_congr rfl fun q _ ↦ by simp [e, Prod.map, add_sub_add_right_eq_sub])
    simp only [w, gradX_apply, gridConv_apply]
    rw [hsh, ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
    congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hgy_eq : ∀ p : ZMod N × ZMod N,
      gradY L w p = gridStep L N ^ 2 *
        ∑ q : ZMod N × ZMod N, ((f (q.1, q.2 + 1) - f q) / gridStep L N) *
          ψ (p.1 - q.1, p.2 - q.2) := by
    intro p
    let e : (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) :=
      Equiv.prodCongr (Equiv.refl (ZMod N)) (Equiv.addRight (1 : ZMod N))
    have hsh : ∑ q : ZMod N × ZMod N, f q * ψ (p.1 - q.1, p.2 + 1 - q.2) =
        ∑ q : ZMod N × ZMod N, f (q.1, q.2 + 1) * ψ (p.1 - q.1, p.2 - q.2) :=
      (Equiv.sum_comp e (fun q ↦ f q * ψ (p.1 - q.1, p.2 + 1 - q.2))).symm.trans
        (Finset.sum_congr rfl fun q _ ↦ by simp [e, Prod.map, add_sub_add_right_eq_sub])
    simp only [w, gradY_apply, gridConv_apply]
    rw [hsh, ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
    congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hgx_sq : ∀ p, gradX L w p ^ 2 ≤ M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := fun p ↦ by
    have hnn : 0 ≤ gridStep L N ^ 2 *
        (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have habs : |gradX L w p| ≤ gridStep L N ^ 2 *
        (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) := by
      rw [hgx_eq, abs_mul, abs_of_nonneg (sq_nonneg _), Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ ↦ ?_)) (sq_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdiff_bound q).1 (abs_nonneg _)
    calc gradX L w p ^ 2
        ≤ (gridStep L N ^ 2 *
            (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|)) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
      _ = gridStep L N ^ 4 * M ^ 2 *
            (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 := by ring
      _ ≤ gridStep L N ^ 4 * M ^ 2 * ((N : ℝ) ^ 2 * cellInner ψ ψ) :=
          mul_le_mul_of_nonneg_left (hcs_shift p) (by positivity)
      _ = M ^ 2 * ((N : ℝ) ^ 2 * gridStep L N ^ 2) * (gridStep L N ^ 2 * cellInner ψ ψ) := by ring
      _ = M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := by rw [hML, l2Norm_sq]
  have hgy_sq : ∀ p, gradY L w p ^ 2 ≤ M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := fun p ↦ by
    have hnn : 0 ≤ gridStep L N ^ 2 *
        (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have habs : |gradY L w p| ≤ gridStep L N ^ 2 *
        (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) := by
      rw [hgy_eq, abs_mul, abs_of_nonneg (sq_nonneg _), Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun q _ ↦ ?_)) (sq_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdiff_bound q).2 (abs_nonneg _)
    calc gradY L w p ^ 2
        ≤ (gridStep L N ^ 2 *
            (M * ∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|)) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
      _ = gridStep L N ^ 4 * M ^ 2 *
            (∑ q : ZMod N × ZMod N, |ψ (p.1 - q.1, p.2 - q.2)|) ^ 2 := by ring
      _ ≤ gridStep L N ^ 4 * M ^ 2 * ((N : ℝ) ^ 2 * cellInner ψ ψ) :=
          mul_le_mul_of_nonneg_left (hcs_shift p) (by positivity)
      _ = M ^ 2 * ((N : ℝ) ^ 2 * gridStep L N ^ 2) * (gridStep L N ^ 2 * cellInner ψ ψ) := by ring
      _ = M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2 := by rw [hML, l2Norm_sq]
  have hh1_w : h1SemiNorm L w ^ 2 ≤ convLaplacianConst L J_cont * l2Norm L ψ ^ 2 := by
    rw [h1SemiNorm_sq, gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum]
    have hsx : ∑ p, gradX L w p * gradX L w p ≤ (N : ℝ) ^ 2 * (M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2) := by
      have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by simpa [sq] using hgx_sq p
      simpa [Fintype.card_prod, ZMod.card, sq] using hle
    have hsy : ∑ p, gradY L w p * gradY L w p ≤ (N : ℝ) ^ 2 * (M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2) := by
      have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by simpa [sq] using hgy_sq p
      simpa [Fintype.card_prod, ZMod.card, sq] using hle
    calc gridStep L N ^ 2 * ((∑ p, gradX L w p * gradX L w p) + ∑ p, gradY L w p * gradY L w p)
        ≤ gridStep L N ^ 2 * (2 * ((N : ℝ) ^ 2 * (M ^ 2 * L ^ 2 * l2Norm L ψ ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 * M ^ 2 * ((N : ℝ) ^ 2 * gridStep L N ^ 2) * L ^ 2 * l2Norm L ψ ^ 2 := by ring
      _ = convLaplacianConst L J_cont * l2Norm L ψ ^ 2 := by
          rw [hML]; unfold convLaplacianConst; simp only [M, Kset]; ring
  have hyoung : 2 * (gridStep L N ^ 2 * gradInner L w φ) ≤
      (1 / α) * h1SemiNorm L w ^ 2 + α * h1SemiNorm L φ ^ 2 := by
    rw [h1SemiNorm_sq, h1SemiNorm_sq, gradInner_def, gradInner_def, gradInner_def,
      edgeXInner_eq_sum, edgeYInner_eq_sum, edgeXInner_eq_sum, edgeYInner_eq_sum,
      edgeXInner_eq_sum, edgeYInner_eq_sum]
    have hpt : ∀ a b : ℝ, 2 * a * b ≤ (1 / α) * (a * a) + α * (b * b) := fun a b ↦ by
      have hsq : 0 ≤ (a - α * b) ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
      have hid : (1 / α) * (a * a) + α * (b * b) - 2 * a * b = (a - α * b) ^ 2 / α := by
        field_simp [hα.ne']; ring
      linarith
    have hx_le : 2 * ∑ p, gradX L w p * gradX L φ p ≤
        (1 / α) * ∑ p, gradX L w p * gradX L w p + α * ∑ p, gradX L φ p * gradX L φ p := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ ↦ by linarith [hpt (gradX L w p) (gradX L φ p)]
    have hy_le : 2 * ∑ p, gradY L w p * gradY L φ p ≤
        (1 / α) * ∑ p, gradY L w p * gradY L w p + α * ∑ p, gradY L φ p * gradY L φ p := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ ↦ by linarith [hpt (gradY L w p) (gradY L φ p)]
    calc 2 * (gridStep L N ^ 2 * ((∑ p, gradX L w p * gradX L φ p) +
            ∑ p, gradY L w p * gradY L φ p))
        = gridStep L N ^ 2 * (2 * ((∑ p, gradX L w p * gradX L φ p) +
            ∑ p, gradY L w p * gradY L φ p)) := by ring
      _ ≤ gridStep L N ^ 2 * ((1 / α) * ((∑ p, gradX L w p * gradX L w p) +
            ∑ p, gradY L w p * gradY L w p) + α * ((∑ p, gradX L φ p * gradX L φ p) +
            ∑ p, gradY L φ p * gradY L φ p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (1 / α) * (gridStep L N ^ 2 * ((∑ p, gradX L w p * gradX L w p) +
            ∑ p, gradY L w p * gradY L w p)) + α * (gridStep L N ^ 2 *
            ((∑ p, gradX L φ p * gradX L φ p) + ∑ p, gradY L φ p * gradY L φ p)) := by ring
  have hsbp := summation_by_parts_grad L w φ
  calc -(2 * gridStep L N ^ 2 * cellInner w (laplacianH L φ))
      = 2 * (gridStep L N ^ 2 * gradInner L w φ) := by linarith
    _ ≤ (1 / α) * h1SemiNorm L w ^ 2 + α * h1SemiNorm L φ ^ 2 := hyoung
    _ ≤ (1 / α) * (convLaplacianConst L J_cont * l2Norm L ψ ^ 2) + α * h1SemiNorm L φ ^ 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hh1_w (by positivity)) _
    _ = (convLaplacianConst L J_cont / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2 := by ring

/-- Key $H_h^{-1}$ interpolation bound for discrete periodic convolution on zero-mean grid
functions: $h^2 ([J \circledast \psi] \| \psi) \le \frac{C_J \tau \varepsilon^2}{2} \|\psi\|_2^2 +
\frac{1}{2 \tau \varepsilon^2} \|\psi\|_{-1}^2$. -/
theorem gridStep_sq_cellInner_gridConv_le {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hε : 0 < ε)
    {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    {ψ : CellGrid N} (hψ : ψ ∈ zeroMeanSubspace N) :
    gridStep L N ^ 2 * cellInner (gridConv L J ψ) ψ ≤
      (C_J * τ * ε ^ 2 / 2) * l2Norm L ψ ^ 2 +
        (1 / (2 * τ * ε ^ 2)) * hMinus1Norm L hL ψ ^ 2 := by
  set φ := invNegLaplacian L hL ψ
  have hlap : (fun p ↦ -laplacianH L φ p) = ψ :=
    negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hψ
  have hinner : cellInner (gridConv L J ψ) ψ = -cellInner (gridConv L J ψ) (laplacianH L φ) := by
    calc cellInner (gridConv L J ψ) ψ
        = cellInner (gridConv L J ψ) (fun p ↦ -laplacianH L φ p) := by rw [hlap]
      _ = -cellInner (gridConv L J ψ) (laplacianH L φ) := cellInner_neg_right _ _
  have hα_pos : 0 < 1 / (τ * ε ^ 2) := by positivity
  have hbnd := hCJ φ ψ (1 / (τ * ε ^ 2)) hα_pos
  have hh1 : h1SemiNorm L φ ^ 2 = hMinus1Norm L hL ψ ^ 2 :=
    (hMinus1Norm_sq_eq_h1SemiNorm_invNegLaplacian L hL hψ).symm
  rw [hh1] at hbnd
  have hdiv : C_J / (1 / (τ * ε ^ 2)) = C_J * τ * ε ^ 2 := by
    field_simp [hτ.ne', hε.ne']
  have hhalf : (1 / (τ * ε ^ 2)) * hMinus1Norm L hL ψ ^ 2 =
      2 * ((1 / (2 * τ * ε ^ 2)) * hMinus1Norm L hL ψ ^ 2) := by ring
  rw [hdiv, hhalf] at hbnd
  rw [hinner, mul_neg]
  linarith

end

end Papers.arxiv_2509_10180
