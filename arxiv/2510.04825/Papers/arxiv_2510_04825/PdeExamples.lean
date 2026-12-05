module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleanor Jones and Yuji Nakatsukasa, "SubApSnap: Solving parameter-dependent linear systems with a
snapshot and subsampling", arXiv:2510.04825v1 (submitted 2025-10-06, announced 2025-10-07),
https://arxiv.org/abs/2510.04825v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Papers.arxiv_2510_04825.ParameterPerturbation

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Benchmark Differential-Equation Models for SubApSnap

Formalization of the finite-difference differential-equation systems in Section 5.2
(`\label{ex:tridiag}`) and Section 6.1 of Jones and Nakatsukasa (`arXiv:2510.04825`, published
`2025-10-06`):

1. **Shifted 1D Poisson tridiagonal system (`ex:tridiag`, `main.tex:967–975`)**:
   `A(p) = T_m - p I` (`Matrix.poissonTridiag m`), symmetry and positive definiteness /
   invertibility for `p < 4 sin²(π / (2(m + 1)))` (in particular all `p ∈ [-10, -9]`), `1`-Lipschitz
   continuity in `p`, and exact zero SubApSnap residual at snapshot points.
2. **2D stationary heat equation 5-point FD system (Section 6.1, `main.tex:1093–1109`)**:
   uniform `m × m` Dirichlet finite-difference matrix on `[-1, 1]^2` with conductivity
   `σ_p(x) = 1 + p` inside the unit disk `‖x‖₂ ≤ 1` and `1` elsewhere (`heatFDMatrix`):
   5-point stencil sparsity, symmetry, discrete Dirichlet energy identity, strict positive
   definiteness and invertibility for all `p > -1` (in particular `[0, 5]` and on the `100 × 100`
   grid), affine stiffness decomposition `K₀ + p • K₁`, and Lipschitz stability for both smooth `p`
   and the non-smooth `|p|` variant (`main.tex:1109`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_04825`:

- `tridiagParamMatrix`, `tridiagParamRhs`, `isSymm_tridiagParamMatrix`,
  `posDef_tridiagParamMatrix_of_lt`, `isUnit_tridiagParamMatrix_of_lt`,
  `l2_opNorm_sub_tridiagParamMatrix_le`, `tridiagParamMatrix_snapshot_zero_res`.
- `heatConductivity`, `heatMeshStep`, `heatXEdgeMid`, `heatYEdgeMid`, `heatXEdgeVec`,
  `heatYEdgeVec`, `heatFDStiffness₀`, `heatFDStiffness₁`, `heatFDMatrix`,
  `heatFDMatrix_eq_add_smul`, `isSymm_heatFDMatrix`, `heatFDMatrix_apply_eq_zero_of_not_adj`,
  `dotProduct_mulVec_heatFDMatrix`, `posDef_heatFDMatrix`, `isUnit_heatFDMatrix`,
  `heatFDMatrix_lipschitz`, `posDef_heatFDMatrix_abs`, `heatFDMatrix_abs_lipschitz`,
  `heatFDMatrix_benchmark_100`.

## Source correspondence

- `main.tex` (`arXiv:2510.04825`, published `2025-10-06`):
  - Eq. `\label{ex:tridiag}` (lines 967–975): `tridiagParamMatrix`, `tridiagParamRhs`,
    `posDef_tridiagParamMatrix_of_lt`, `l2_opNorm_sub_tridiagParamMatrix_le`,
    `tridiagParamMatrix_snapshot_zero_res`.
  - Section 6.1 (lines 1093–1109): `heatConductivity`, `heatFDMatrix`, `posDef_heatFDMatrix`,
    `heatFDMatrix_lipschitz`, `posDef_heatFDMatrix_abs`, `heatFDMatrix_abs_lipschitz`,
    `heatFDMatrix_benchmark_100`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_04825

/-! ### 1. Shifted 1D Tridiagonal Poisson Example (`\label{ex:tridiag}`) -/

section TridiagExample

/-- Parameter-dependent tridiagonal matrix `A(p) = T_m - p I`. -/
noncomputable def tridiagParamMatrix (m : ℕ) (p : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.poissonTridiag m - p • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional unfolding of `tridiagParamMatrix`. -/
theorem tridiagParamMatrix_def (m : ℕ) (p : ℝ) :
    tridiagParamMatrix m p = Matrix.poissonTridiag m - p • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rfl

/-- Componentwise exponential-sine right-hand side `b(p)_i = exp(b₀(i) * sin(p/10) * p)`. -/
noncomputable def tridiagParamRhs {m : ℕ} (b₀ : Fin m → ℝ) (p : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ Real.exp (b₀ i * Real.sin (p / 10) * p)

/-- Definitional unfolding of `tridiagParamRhs`. -/
theorem tridiagParamRhs_def {m : ℕ} (b₀ : Fin m → ℝ) (p : ℝ) :
    tridiagParamRhs b₀ p = WithLp.toLp 2 fun i ↦ Real.exp (b₀ i * Real.sin (p / 10) * p) := by rfl

/-- `tridiagParamMatrix m p` is symmetric for every `m` and `p`. -/
theorem isSymm_tridiagParamMatrix (m : ℕ) (p : ℝ) : (tridiagParamMatrix m p).IsSymm := by
  rw [tridiagParamMatrix_def]
  exact (Matrix.isSymm_poissonTridiag m).sub ((Matrix.isSymm_one).smul p)

/-- For `m ≥ 1` (`[NeZero m]`) and `p < 4 sin²(π / (2(m + 1)))` (in particular for all
`p ≤ 0`, such as `p ∈ [-10, -9]`), `tridiagParamMatrix m p` is strictly positive definite. -/
theorem posDef_tridiagParamMatrix_of_lt (m : ℕ) [NeZero m] {p : ℝ}
    (hp : p < 4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) :
    (tridiagParamMatrix m p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_tridiagParamMatrix m p)) fun c hc ↦ ?_
  rw [star_trivial]
  have hmin := (Matrix.isSymm_poissonTridiag m).minEigenvalue_mul_dotProduct_le c
  rw [Matrix.minEigenvalue_poissonTridiag m] at hmin
  have hc_pos : 0 < dotProduct c c := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    have hle : c i₀ * c i₀ ≤ ∑ i : Fin m, c i * c i :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (c i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀) hle
  have hsub : dotProduct c (tridiagParamMatrix m p *ᵥ c) =
      dotProduct c (Matrix.poissonTridiag m *ᵥ c) - p * dotProduct c c := by
    simp [tridiagParamMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hsub]
  nlinarith

/-- Nonsingularity (`IsUnit`) of `tridiagParamMatrix m p` whenever
`p < 4 sin²(π / (2(m + 1)))`. -/
theorem isUnit_tridiagParamMatrix_of_lt (m : ℕ) [NeZero m] {p : ℝ}
    (hp : p < 4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) :
    IsUnit (tridiagParamMatrix m p) :=
  (posDef_tridiagParamMatrix_of_lt m hp).isUnit

/-- `tridiagParamMatrix m` is `1`-Lipschitz on all of `ℝ`:
`‖A(p) - A(q)‖₂ ≤ |p - q|`. -/
theorem l2_opNorm_sub_tridiagParamMatrix_le (m : ℕ) (p q : ℝ) :
    ‖tridiagParamMatrix m p - tridiagParamMatrix m q‖ ≤ |p - q| := by
  have hdiff : tridiagParamMatrix m p - tridiagParamMatrix m q =
      (q - p) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [tridiagParamMatrix_def]
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, hij]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  calc |p - q| * ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ |p - q| * 1 :=
        mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg _)
    _ = |p - q| := mul_one _

/-- At any snapshot parameter `p_j` whose exact solution `X.col j` solves
`tridiagParamMatrix m (p_j) *ᵥ X.col j = tridiagParamRhs b₀ (p_j)`, the SubApSnap residual
vanishes identically. -/
theorem tridiagParamMatrix_snapshot_zero_res {s m r : ℕ} (b₀ : Fin m → ℝ) (p : Fin r → ℝ)
    (S : Matrix (Fin s) (Fin m) ℝ) (X : Matrix (Fin m) (Fin r) ℝ) (j : Fin r)
    (hcol : tridiagParamMatrix m (p j) *ᵥ X.col j = (tridiagParamRhs b₀ (p j)).ofLp)
    (hinj : Function.Injective (S * (tridiagParamMatrix m (p j) * X)).mulVec) :
    ‖(tridiagParamMatrix m (p j)).toEuclideanLin
        (subApSnapSol S (tridiagParamMatrix m (p j)) X (tridiagParamRhs b₀ (p j))) -
      tridiagParamRhs b₀ (p j)‖ = 0 := by
  rw [subApSnapSol_def]
  exact (subApSnap_residual_eq_zero_of_col_eq j hcol hinj
    (subApSnapCoeff_isLeastSquaresSol S (tridiagParamMatrix m (p j)) X
      (tridiagParamRhs b₀ (p j)))).2.2

end TridiagExample

/-! ### 2. 2D Stationary Heat PDE 5-Point Finite-Difference System (Section 6.1) -/

section HeatPDE

/-- Unit-disk piecewise conductivity `σ_p(x) = 1 + p` on `{x : ‖x‖₂ ≤ 1}` and `1` elsewhere. -/
noncomputable def heatConductivity (p : ℝ) (x : ℝ × ℝ) : ℝ :=
  if x.1 ^ 2 + x.2 ^ 2 ≤ 1 then 1 + p else 1

/-- Definitional unfolding of `heatConductivity`. -/
theorem heatConductivity_def (p : ℝ) (x : ℝ × ℝ) :
    heatConductivity p x = if x.1 ^ 2 + x.2 ^ 2 ≤ 1 then 1 + p else 1 := by rfl

/-- Uniform mesh size `h = 2 / (m + 1)` on `[-1, 1]^2` for an `m × m` interior grid. -/
noncomputable def heatMeshStep (m : ℕ) : ℝ := 2 / ((m : ℝ) + 1)

/-- Definitional unfolding of `heatMeshStep`. -/
theorem heatMeshStep_def (m : ℕ) : heatMeshStep m = 2 / ((m : ℝ) + 1) := by rfl

/-- Horizontal FD edge midpoint on the `m × m` uniform grid on `[-1, 1]^2`. -/
noncomputable def heatXEdgeMid (m : ℕ) (i : Fin (m + 1)) (j : Fin m) : ℝ × ℝ :=
  (-1 + ((i : ℝ) + 1 / 2) * heatMeshStep m, -1 + ((j : ℝ) + 1) * heatMeshStep m)

/-- Definitional unfolding of `heatXEdgeMid`. -/
theorem heatXEdgeMid_def (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    heatXEdgeMid m i j =
      (-1 + ((i : ℝ) + 1 / 2) * heatMeshStep m, -1 + ((j : ℝ) + 1) * heatMeshStep m) := by rfl

/-- Vertical FD edge midpoint on the `m × m` uniform grid on `[-1, 1]^2`. -/
noncomputable def heatYEdgeMid (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : ℝ × ℝ :=
  (-1 + ((i : ℝ) + 1) * heatMeshStep m, -1 + ((j : ℝ) + 1 / 2) * heatMeshStep m)

/-- Definitional unfolding of `heatYEdgeMid`. -/
theorem heatYEdgeMid_def (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    heatYEdgeMid m i j =
      (-1 + ((i : ℝ) + 1) * heatMeshStep m, -1 + ((j : ℝ) + 1 / 2) * heatMeshStep m) := by rfl

/-- Discrete horizontal difference functional `(xEdgeVec m i j) ⬝ᵥ u` with homogeneous
Dirichlet boundary conditions `u = 0` outside the interior `m × m` grid. -/
def heatXEdgeVec (m : ℕ) (i : Fin (m + 1)) (j : Fin m) : (Fin m × Fin m) → ℝ :=
  fun k ↦ if k.2 = j then
    if (k.1 : ℕ) + 1 = (i : ℕ) then -1 else if (k.1 : ℕ) = (i : ℕ) then 1 else 0 else 0

/-- Definitional unfolding of `heatXEdgeVec`. -/
theorem heatXEdgeVec_def (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    heatXEdgeVec m i j = fun k ↦
      if k.2 = j then
        if (k.1 : ℕ) + 1 = (i : ℕ) then -1 else if (k.1 : ℕ) = (i : ℕ) then 1 else 0 else 0 := by
  rfl

/-- Entry formula for `heatXEdgeVec`. -/
@[simp, grind =]
theorem heatXEdgeVec_apply (m : ℕ) (i : Fin (m + 1)) (j : Fin m) (k : Fin m × Fin m) :
    heatXEdgeVec m i j k =
      if k.2 = j then
        if (k.1 : ℕ) + 1 = (i : ℕ) then -1 else if (k.1 : ℕ) = (i : ℕ) then 1 else 0 else 0 := by
  rfl

/-- Discrete vertical difference functional `(yEdgeVec m i j) ⬝ᵥ u` with homogeneous Dirichlet
boundary conditions `u = 0` outside the interior `m × m` grid. -/
def heatYEdgeVec (m : ℕ) (i : Fin m) (j : Fin (m + 1)) : (Fin m × Fin m) → ℝ :=
  fun k ↦ if k.1 = i then
    if (k.2 : ℕ) + 1 = (j : ℕ) then -1 else if (k.2 : ℕ) = (j : ℕ) then 1 else 0 else 0

/-- Definitional unfolding of `heatYEdgeVec`. -/
theorem heatYEdgeVec_def (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    heatYEdgeVec m i j = fun k ↦
      if k.1 = i then
        if (k.2 : ℕ) + 1 = (j : ℕ) then -1 else if (k.2 : ℕ) = (j : ℕ) then 1 else 0 else 0 := by
  rfl

/-- Entry formula for `heatYEdgeVec`. -/
@[simp, grind =]
theorem heatYEdgeVec_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) (k : Fin m × Fin m) :
    heatYEdgeVec m i j k =
      if k.1 = i then
        if (k.2 : ℕ) + 1 = (j : ℕ) then -1 else if (k.2 : ℕ) = (j : ℕ) then 1 else 0 else 0 := by
  rfl

/-- Background (`p = 0`, constant conductivity `1`) 5-point Dirichlet FD stiffness matrix `K₀`
on the `m × m` uniform grid on `[-1, 1]^2`. -/
noncomputable def heatFDStiffness₀ (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (1 / heatMeshStep m ^ 2) •
    ((∑ e : Fin (m + 1) × Fin m,
        Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) +
      (∑ e : Fin m × Fin (m + 1),
        Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2)))

/-- Definitional unfolding of `heatFDStiffness₀`. -/
theorem heatFDStiffness₀_def (m : ℕ) :
    heatFDStiffness₀ m = (1 / heatMeshStep m ^ 2) •
      ((∑ e : Fin (m + 1) × Fin m,
          Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) +
        (∑ e : Fin m × Fin (m + 1),
          Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2))) := by rfl

/-- Disk-indicator stiffness increment `K₁` multiplying `p` in `A(p) = K₀ + p K₁`. -/
noncomputable def heatFDStiffness₁ (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (1 / heatMeshStep m ^ 2) •
    ((∑ e : Fin (m + 1) × Fin m,
        (if (heatXEdgeMid m e.1 e.2).1 ^ 2 + (heatXEdgeMid m e.1 e.2).2 ^ 2 ≤ 1 then (1 : ℝ)
          else 0) • Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) +
      (∑ e : Fin m × Fin (m + 1),
        (if (heatYEdgeMid m e.1 e.2).1 ^ 2 + (heatYEdgeMid m e.1 e.2).2 ^ 2 ≤ 1 then (1 : ℝ)
          else 0) • Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2)))

/-- Definitional unfolding of `heatFDStiffness₁`. -/
theorem heatFDStiffness₁_def (m : ℕ) :
    heatFDStiffness₁ m = (1 / heatMeshStep m ^ 2) •
      ((∑ e : Fin (m + 1) × Fin m,
          (if (heatXEdgeMid m e.1 e.2).1 ^ 2 + (heatXEdgeMid m e.1 e.2).2 ^ 2 ≤ 1 then (1 : ℝ)
            else 0) • Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) +
        (∑ e : Fin m × Fin (m + 1),
          (if (heatYEdgeMid m e.1 e.2).1 ^ 2 + (heatYEdgeMid m e.1 e.2).2 ^ 2 ≤ 1 then (1 : ℝ)
            else 0) • Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2))) := by
  rfl

/-- Genuine 5-point uniform-grid Dirichlet finite-difference matrix `A(p)` for `-∇ · (σ_p ∇ u)
= f` on `[-1, 1]^2`. -/
noncomputable def heatFDMatrix (m : ℕ) (p : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (1 / heatMeshStep m ^ 2) •
    ((∑ e : Fin (m + 1) × Fin m,
        heatConductivity p (heatXEdgeMid m e.1 e.2) •
          Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) +
      (∑ e : Fin m × Fin (m + 1),
        heatConductivity p (heatYEdgeMid m e.1 e.2) •
          Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2)))

/-- Definitional unfolding of `heatFDMatrix`. -/
theorem heatFDMatrix_def (m : ℕ) (p : ℝ) :
    heatFDMatrix m p = (1 / heatMeshStep m ^ 2) •
      ((∑ e : Fin (m + 1) × Fin m,
          heatConductivity p (heatXEdgeMid m e.1 e.2) •
            Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) +
        (∑ e : Fin m × Fin (m + 1),
          heatConductivity p (heatYEdgeMid m e.1 e.2) •
            Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2))) := by rfl

/-- Affine decomposition `heatFDMatrix m p = heatFDStiffness₀ m + p • heatFDStiffness₁ m`. -/
theorem heatFDMatrix_eq_add_smul (m : ℕ) (p : ℝ) :
    heatFDMatrix m p = heatFDStiffness₀ m + p • heatFDStiffness₁ m := by
  have hcond (x : ℝ × ℝ) :
      heatConductivity p x = 1 + p * (if x.1 ^ 2 + x.2 ^ 2 ≤ 1 then (1 : ℝ) else 0) := by
    rw [heatConductivity_def]
    split_ifs <;> ring
  have hx (e : Fin (m + 1) × Fin m) :
      heatConductivity p (heatXEdgeMid m e.1 e.2) •
          Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2) =
        Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2) +
          p • ((if (heatXEdgeMid m e.1 e.2).1 ^ 2 + (heatXEdgeMid m e.1 e.2).2 ^ 2 ≤ 1
            then (1 : ℝ) else 0) •
            Matrix.vecMulVec (heatXEdgeVec m e.1 e.2) (heatXEdgeVec m e.1 e.2)) := by
    rw [hcond, add_smul, one_smul, mul_smul]
  have hy (e : Fin m × Fin (m + 1)) :
      heatConductivity p (heatYEdgeMid m e.1 e.2) •
          Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2) =
        Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2) +
          p • ((if (heatYEdgeMid m e.1 e.2).1 ^ 2 + (heatYEdgeMid m e.1 e.2).2 ^ 2 ≤ 1
            then (1 : ℝ) else 0) •
            Matrix.vecMulVec (heatYEdgeVec m e.1 e.2) (heatYEdgeVec m e.1 e.2)) := by
    rw [hcond, add_smul, one_smul, mul_smul]
  simp only [heatFDMatrix, heatFDStiffness₀, heatFDStiffness₁, hx, hy, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_comm (1 / heatMeshStep m ^ 2) p]
  abel

/-- `heatFDMatrix m p` is symmetric for every `m` and `p`. -/
theorem isSymm_heatFDMatrix (m : ℕ) (p : ℝ) : (heatFDMatrix m p).IsSymm := by
  refine Matrix.IsSymm.smul (Matrix.IsSymm.add ?_ ?_) _
  · rw [Matrix.IsSymm, ← Matrix.ext_iff]
    intro i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, mul_comm]
  · rw [Matrix.IsSymm, ← Matrix.ext_iff]
    intro i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, mul_comm]

/-- Five-point stencil sparsity of `heatFDMatrix m p`: `(A(p))_{(i₁, j₁), (i₂, j₂)} = 0`
whenever `|i₁ - i₂| + |j₁ - j₂| > 1`. -/
theorem heatFDMatrix_apply_eq_zero_of_not_adj (m : ℕ) (p : ℝ) (a b : Fin m × Fin m)
    (hfar : 1 < Int.natAbs ((a.1 : ℤ) - b.1) + Int.natAbs ((a.2 : ℤ) - b.2)) :
    heatFDMatrix m p a b = 0 := by
  have hx0 : ∀ e : Fin (m + 1) × Fin m,
      heatXEdgeVec m e.1 e.2 a * heatXEdgeVec m e.1 e.2 b = 0 := fun e ↦ by
    dsimp [heatXEdgeVec]
    by_cases ha2 : a.2 = e.2 <;> by_cases hb2 : b.2 = e.2 <;> simp [ha2, hb2]
    have h2 : (a.2 : ℕ) = (b.2 : ℕ) := congrArg Fin.val (ha2.trans hb2.symm)
    split_ifs <;> simp <;> omega
  have hy0 : ∀ e : Fin m × Fin (m + 1),
      heatYEdgeVec m e.1 e.2 a * heatYEdgeVec m e.1 e.2 b = 0 := fun e ↦ by
    dsimp [heatYEdgeVec]
    by_cases ha1 : a.1 = e.1 <;> by_cases hb1 : b.1 = e.1 <;> simp [ha1, hb1]
    have h1 : (a.1 : ℕ) = (b.1 : ℕ) := congrArg Fin.val (ha1.trans hb1.symm)
    split_ifs <;> simp <;> omega
  simp only [heatFDMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun e _ ↦ by rw [hx0 e, mul_zero]),
    Finset.sum_eq_zero (fun e _ ↦ by rw [hy0 e, mul_zero]), add_zero, mul_zero]

private lemma dotProduct_mulVec_vecMulVec_self {α : Type*} [Fintype α] (g u : α → ℝ) :
    dotProduct u (Matrix.vecMulVec g g *ᵥ u) = (dotProduct g u) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
  calc ∑ i : α, u i * ∑ j : α, g i * g j * u j
      = ∑ i : α, (u i * g i) * ∑ j : α, g j * u j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : α, u i * g i) * ∑ j : α, g j * u j := (Finset.sum_mul ..).symm
    _ = (∑ i : α, g i * u i) * ∑ j : α, g j * u j := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Discrete Dirichlet quadratic form identity for `heatFDMatrix m p`. -/
theorem dotProduct_mulVec_heatFDMatrix (m : ℕ) (p : ℝ) (u : (Fin m × Fin m) → ℝ) :
    dotProduct u (heatFDMatrix m p *ᵥ u) =
      (1 / heatMeshStep m ^ 2) *
        ((∑ e : Fin (m + 1) × Fin m,
            heatConductivity p (heatXEdgeMid m e.1 e.2) *
              (dotProduct (heatXEdgeVec m e.1 e.2) u) ^ 2) +
          (∑ e : Fin m × Fin (m + 1),
            heatConductivity p (heatYEdgeMid m e.1 e.2) *
              (dotProduct (heatYEdgeVec m e.1 e.2) u) ^ 2)) := by
  simp only [heatFDMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
    dotProduct_mulVec_vecMulVec_self]

private lemma heatXEdgeVec_dotProduct_zero (m : ℕ) (j : Fin m) (u : (Fin m × Fin m) → ℝ)
    (hm : 0 < m) :
    dotProduct (heatXEdgeVec m ⟨0, Nat.succ_pos m⟩ j) u = u (⟨0, hm⟩, j) := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hinner (i' : Fin m) :
      (∑ j' : Fin m, heatXEdgeVec m ⟨0, Nat.succ_pos m⟩ j (i', j') * u (i', j')) =
        if (i' : ℕ) = 0 then u (i', j) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [heatXEdgeVec]
    · intro j' _ hj'; simp [heatXEdgeVec, hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i' _ hi'
    have hne : (i' : ℕ) ≠ 0 := fun h ↦ hi' (Fin.ext h)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ (⟨0, hm⟩ : Fin m)) hi

private lemma heatXEdgeVec_dotProduct_succ (m : ℕ) (k : ℕ) (hk : k + 1 < m) (j : Fin m)
    (u : (Fin m × Fin m) → ℝ) :
    dotProduct (heatXEdgeVec m ⟨k + 1, by omega⟩ j) u =
      u (⟨k + 1, hk⟩, j) - u (⟨k, by omega⟩, j) := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hinner (i' : Fin m) :
      (∑ j' : Fin m, heatXEdgeVec m ⟨k + 1, by omega⟩ j (i', j') * u (i', j')) =
        if (i' : ℕ) = k then -u (i', j) else if (i' : ℕ) = k + 1 then u (i', j) else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases h0 : (i' : ℕ) = k
      · simp [heatXEdgeVec, h0]
      · by_cases h1 : (i' : ℕ) = k + 1
        · simp [heatXEdgeVec, h1]
        · simp [heatXEdgeVec, h0, h1]
    · intro j' _ hj'; simp [heatXEdgeVec, hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  let k₀ : Fin m := ⟨k, by omega⟩
  let k₁ : Fin m := ⟨k + 1, hk⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hk1_mem : k₁ ∈ Finset.univ.erase k₀ :=
    Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega,
      Finset.mem_univ k₁⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase k₀) _ hk1_mem]
  have hrest : ∑ i' ∈ (Finset.univ.erase k₀).erase k₁,
      (if (i' : ℕ) = k then -u (i', j) else if (i' : ℕ) = k + 1 then u (i', j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i' hi' ↦ ?_
    have hne1 : (i' : ℕ) ≠ k + 1 := fun h ↦
      (Finset.mem_erase.mp hi').1 (Fin.ext h)
    have hne0 : (i' : ℕ) ≠ k := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1 (Fin.ext h)
    simp [hne0, hne1]
  rw [hrest, add_zero]
  have hk0_eq : (if (k₀ : ℕ) = k then -u (k₀, j)
      else if (k₀ : ℕ) = k + 1 then u (k₀, j) else 0) = -u (k₀, j) := by simp [k₀]
  have hk1_eq : (if (k₁ : ℕ) = k then -u (k₁, j)
      else if (k₁ : ℕ) = k + 1 then u (k₁, j) else 0) = u (k₁, j) := by
    simp [k₁]
  rw [hk0_eq, hk1_eq]
  ring

/-- **Strict positive definiteness of the 2D 5-point heat PDE FD matrix**: for every grid
dimension `m : ℕ` and every `p > -1` (so conductivity `σ_p(x) > 0`), `heatFDMatrix m p` is
symmetric positive definite. -/
theorem posDef_heatFDMatrix (m : ℕ) {p : ℝ} (hp : -1 < p) : (heatFDMatrix m p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_heatFDMatrix m p)) fun u hu ↦ ?_
  rw [star_trivial]
  have hcond_pos : ∀ x : ℝ × ℝ, 0 < heatConductivity p x := fun x ↦ by
    rw [heatConductivity_def]
    split_ifs <;> linarith
  have hmesh_pos : 0 < 1 / heatMeshStep m ^ 2 := by dsimp [heatMeshStep]; positivity
  by_contra hle
  push Not at hle
  rw [dotProduct_mulVec_heatFDMatrix] at hle
  have hsum_le : (∑ e : Fin (m + 1) × Fin m,
        heatConductivity p (heatXEdgeMid m e.1 e.2) *
          (dotProduct (heatXEdgeVec m e.1 e.2) u) ^ 2) +
      (∑ e : Fin m × Fin (m + 1),
        heatConductivity p (heatYEdgeMid m e.1 e.2) *
          (dotProduct (heatYEdgeVec m e.1 e.2) u) ^ 2) ≤ 0 :=
    le_of_not_gt fun hpos ↦ hle.not_gt (mul_pos hmesh_pos hpos)
  have hx_nn : ∀ e : Fin (m + 1) × Fin m,
      0 ≤ heatConductivity p (heatXEdgeMid m e.1 e.2) *
        (dotProduct (heatXEdgeVec m e.1 e.2) u) ^ 2 := fun e ↦
    mul_nonneg (hcond_pos _).le (sq_nonneg _)
  have hy_nn : ∀ e : Fin m × Fin (m + 1),
      0 ≤ heatConductivity p (heatYEdgeMid m e.1 e.2) *
        (dotProduct (heatYEdgeVec m e.1 e.2) u) ^ 2 := fun e ↦
    mul_nonneg (hcond_pos _).le (sq_nonneg _)
  have hy_sum_nn : 0 ≤ ∑ e : Fin m × Fin (m + 1),
      heatConductivity p (heatYEdgeMid m e.1 e.2) *
        (dotProduct (heatYEdgeVec m e.1 e.2) u) ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ hy_nn e
  have hx_sum0 : (∑ e : Fin (m + 1) × Fin m,
      heatConductivity p (heatXEdgeMid m e.1 e.2) *
        (dotProduct (heatXEdgeVec m e.1 e.2) u) ^ 2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun e _ ↦ hx_nn e)
  have hx_each (i : Fin (m + 1)) (j : Fin m) :
      dotProduct (heatXEdgeVec m i j) u = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hx_nn e).mp hx_sum0 (i, j)
      (Finset.mem_univ _)
    rcases mul_eq_zero.mp h0 with hc | hs
    · exact absurd hc (hcond_pos _).ne'
    · exact sq_eq_zero_iff.mp hs
  have hall : ∀ (k : ℕ) (hk : k < m) (j : Fin m), u (⟨k, hk⟩, j) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hm j
      have h0 := hx_each ⟨0, Nat.succ_pos m⟩ j
      rwa [heatXEdgeVec_dotProduct_zero m j u hm] at h0
    | succ k ih =>
      intro hk j
      have hs := hx_each ⟨k + 1, by omega⟩ j
      rw [heatXEdgeVec_dotProduct_succ m k hk j u, ih (by omega) j, sub_zero] at hs
      exact hs
  exact hu (funext fun ⟨⟨k, hk⟩, j⟩ ↦ hall k hk j)

/-- Nonsingularity (`IsUnit`) of `heatFDMatrix m p` for every `p > -1`. -/
theorem isUnit_heatFDMatrix (m : ℕ) {p : ℝ} (hp : -1 < p) : IsUnit (heatFDMatrix m p) :=
  (posDef_heatFDMatrix m hp).isUnit

/-- Global Lipschitz continuity of `p ↦ heatFDMatrix m p` on `ℝ`:
`‖A(p) - A(q)‖₂ ≤ ‖heatFDStiffness₁ m‖₂ * |p - q|`. -/
theorem heatFDMatrix_lipschitz (m : ℕ) (p q : ℝ) :
    ‖heatFDMatrix m p - heatFDMatrix m q‖ ≤ ‖heatFDStiffness₁ m‖ * |p - q| := by
  have hdiff : heatFDMatrix m p - heatFDMatrix m q = (p - q) • heatFDStiffness₁ m := by
    rw [heatFDMatrix_eq_add_smul, heatFDMatrix_eq_add_smul, add_sub_add_left_eq_sub, ← sub_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Non-smooth `|p|` heat PDE variant: `heatFDMatrix m |p|` is strictly positive definite for
every real `p : ℝ`. -/
theorem posDef_heatFDMatrix_abs (m : ℕ) (p : ℝ) : (heatFDMatrix m |p|).PosDef :=
  posDef_heatFDMatrix m (by linarith [abs_nonneg p])

/-- Lipschitz continuity of the non-smooth `|p|` heat PDE variant:
`‖heatFDMatrix m |p| - heatFDMatrix m |q|‖₂ ≤ ‖heatFDStiffness₁ m‖₂ * |p - q|`. -/
theorem heatFDMatrix_abs_lipschitz (m : ℕ) (p q : ℝ) :
    ‖heatFDMatrix m |p| - heatFDMatrix m |q|‖ ≤ ‖heatFDStiffness₁ m‖ * |p - q| :=
  (heatFDMatrix_lipschitz m |p| |q|).trans
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub p q) (norm_nonneg _))

/-- Benchmark `100 × 100` (`n = 10000`) uniform-grid instantiation on `p ∈ [0, 5]`. -/
theorem heatFDMatrix_benchmark_100 {p : ℝ} (hp : p ∈ Set.Icc 0 5) :
    (heatFDMatrix 100 p).PosDef ∧ IsUnit (heatFDMatrix 100 p) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 5,
        ‖heatFDMatrix 100 p - heatFDMatrix 100 q‖ ≤ ‖heatFDStiffness₁ 100‖ * |p - q| :=
  ⟨posDef_heatFDMatrix 100 (by linarith [hp.1]), isUnit_heatFDMatrix 100 (by linarith [hp.1]),
    fun q _ ↦ heatFDMatrix_lipschitz 100 p q⟩

end HeatPDE

end Papers.arxiv_2510_04825
