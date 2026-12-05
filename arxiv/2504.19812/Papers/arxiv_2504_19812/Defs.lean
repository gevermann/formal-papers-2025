module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Affine Model Discrepancy Parameterization, Weighted Operator Norms, and Noise Model

This module formalizes the mass-weighted Hilbert-space inner products, Schatten 2-inner products,
affine model discrepancy parameterization, parameter mass matrix, and additive Gaussian noise
precision/covariance structure in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for Joseph Hart, Bart van Bloemen Waanders, Jixian Li, Timbwaoga A. J. Ouermi, and
Chris R. Johnson, *Hyper-differential sensitivity analysis with respect to model discrepancy:
Prior distributions* (`arXiv:2504.19812`, `main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.weightedInner`, `Papers.arxiv-2504.19812.weightedNormSq`,
  `Papers.arxiv-2504.19812.weightedTrace`: mass-weighted inner products, squared norms, and
  covariance traces, connected to canonical Hilbert-space Gram matrices `Matrix.gram ℝ φ` via
  `weightedNormSq_gram` and shown strictly positive on positive-definite pairs via
  `weightedTrace_pos_of_posDef`.
* `Papers.arxiv-2504.19812.weightedAdjoint`, `Papers.arxiv-2504.19812.schatten2Inner`,
  `Papers.arxiv-2504.19812.schatten2NormSq`: weighted operator adjoint `A* = M_z⁻¹ Aᵀ M_u` and
  Schatten 2-inner product `Tr₂(M_z⁻¹ A₂ᵀ M_u A₁) = Tr₂(A₂* A₁)`.
* `Papers.arxiv-2504.19812.u0`, `Papers.arxiv-2504.19812.linOp`,
  `Papers.arxiv-2504.19812.delta`, `Papers.arxiv-2504.19812.evalMatrix`,
  `Papers.arxiv-2504.19812.paramMass`, `Papers.arxiv-2504.19812.weightedInner_paramMass`:
  affine discrepancy operator `δ(z, θ) = u₀(θ) + L(θ) M_z z`, its Kronecker evaluation matrix
  `[I_{n_u}, I_{n_u} ⊗ zᵀ M_z]`, and parameter mass matrix `M_θ = diag(M_u, M_u ⊗ M_z)`.
* `Papers.arxiv-2504.19812.noiseCovariance`, `Papers.arxiv-2504.19812.noisePrecision`,
  `Papers.arxiv-2504.19812.weightedNormSq_noisePrecision`: additive Gaussian noise covariance
  `W_d⁻¹ = α_d I_N ⊗ M_u⁻¹` and state-space data misfit norm decomposition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`):
* Section 2 (`main.tex` line 161): `Matrix.gram ℝ φ`, `weightedNormSq_gram`.
* Section 2.2 (`eqn:u0_L`, `eqn:delta_kron`, lines 208–256): `weightedInner`, `weightedNormSq`,
  `weightedAdjoint`, `weightedInner_weightedAdjoint`, `schatten2Inner`, `schatten2NormSq`, `u0`,
  `linOp`, `delta`, `evalMatrix`, `delta_eq_evalMatrix_mulVec`, `paramMass`,
  `weightedInner_paramMass`.
* Section 3.1 (`main.tex` lines 274–276): `noiseCovariance`, `noisePrecision`,
  `noisePrecision_mul_noiseCovariance`, `weightedNormSq_noisePrecision`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19812

open scoped Matrix Kronecker RealInnerProductSpace MatrixOrder

/-! ### 1. Mass-weighted inner products, traces, and Schatten 2-inner products -/

section WeightedLinearAlgebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The `M`-weighted inner product `(x, y)_M = yᵀ M x` on `ι → ℝ`. -/
def weightedInner (M : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  y ⬝ᵥ M.mulVec x

theorem weightedInner_def (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    weightedInner M x y = y ⬝ᵥ M.mulVec x := by rfl

@[simp, grind =]
theorem weightedInner_apply (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    weightedInner M x y = y ⬝ᵥ M.mulVec x := by rfl

/-- The `M`-weighted squared norm `‖x‖_M² = xᵀ M x` on `ι → ℝ`. -/
def weightedNormSq (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ M.mulVec x

theorem weightedNormSq_def (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedNormSq M x = x ⬝ᵥ M.mulVec x := by rfl

/-- Diagonal evaluation `(x, x)_M = ‖x‖_M²` of `weightedInner`. -/
theorem weightedInner_self (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedInner M x x = weightedNormSq M x := by
  rw [weightedInner_def, weightedNormSq_def]

@[simp, grind =]
theorem weightedNormSq_zero (M : Matrix ι ι ℝ) :
    weightedNormSq M 0 = 0 := by
  simp [weightedNormSq_def]

@[simp, grind =]
theorem weightedNormSq_smul (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    weightedNormSq M (c • x) = c ^ 2 * weightedNormSq M x := by
  simp [weightedNormSq_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]

/-- Symmetry of the `M`-weighted inner product for symmetric `M`. -/
theorem weightedInner_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    weightedInner M x y = weightedInner M y x := by
  rw [weightedInner_def, weightedInner_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hM.eq, dotProduct_comm]

/-- Nonnegativity of `weightedNormSq M x` for positive-semidefinite `M`. -/
theorem weightedNormSq_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) :
    0 ≤ weightedNormSq M x := by
  simpa [weightedNormSq_def] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hM).2 x

/-- Strict positivity of `weightedNormSq M x` for positive-definite `M` and `x ≠ 0`. -/
theorem weightedNormSq_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < weightedNormSq M x := by
  simpa [weightedNormSq_def] using (Matrix.posDef_iff_dotProduct_mulVec.1 hM).2 hx

/-- Coordinate isometry for the canonical Hilbert-space Gram matrix `Matrix.gram ℝ φ`:
`‖c‖_{Matrix.gram ℝ φ}² = ‖∑ i, c i • φ i‖²`. -/
theorem weightedNormSq_gram {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : ι → H) (c : ι → ℝ) :
    weightedNormSq (Matrix.gram ℝ φ) c = ‖∑ i, c i • φ i‖ ^ 2 := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) φ c c
  rw [star_trivial, real_inner_self_eq_norm_sq, ← weightedNormSq_def] at h
  exact h

/-- The `M`-weighted trace `Tr_M(C) = Tr₂(M C)` of a covariance matrix `C` with respect to a
mass matrix `M`. -/
def weightedTrace (M C : Matrix ι ι ℝ) : ℝ :=
  (M * C).trace

theorem weightedTrace_def (M C : Matrix ι ι ℝ) :
    weightedTrace M C = (M * C).trace := by rfl

@[simp, grind =]
theorem weightedTrace_add (M C₁ C₂ : Matrix ι ι ℝ) :
    weightedTrace M (C₁ + C₂) = weightedTrace M C₁ + weightedTrace M C₂ := by
  simp [weightedTrace_def, Matrix.mul_add, Matrix.trace_add]

@[simp, grind =]
theorem weightedTrace_smul (M C : Matrix ι ι ℝ) (c : ℝ) :
    weightedTrace M (c • C) = c * weightedTrace M C := by
  simp [weightedTrace_def, Matrix.mul_smul, Matrix.trace_smul]

/-- Whenever `ι` is nonempty and both `M` and `C` are positive definite, the `M`-weighted trace
`Tr_M(C)` is strictly positive. -/
theorem weightedTrace_pos_of_posDef [Nonempty ι]
    {M C : Matrix ι ι ℝ} (hM : M.PosDef) (hC : C.PosDef) :
    0 < weightedTrace M C := by
  classical
  set S := CFC.sqrt M
  have hS_symm : Sᵀ = S := by
    have hH := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hSS : S * S = M := by
    simpa [S, hS_symm] using hM.posSemidef.sqrt_mul_transpose_sqrt
  have htr_eq : weightedTrace M C = (S * C * S).trace := by
    calc weightedTrace M C
        = ((S * S) * C).trace := by rw [weightedTrace_def, hSS]
      _ = (S * (S * C)).trace := by rw [Matrix.mul_assoc]
      _ = ((S * C) * S).trace := Matrix.trace_mul_comm S _
  rw [htr_eq, Matrix.trace]
  have hdiag_eq : ∀ i : ι,
      (S * C * S).diag i =
        (S.mulVec (Pi.single i 1)) ⬝ᵥ C.mulVec (S.mulVec (Pi.single i 1)) := by
    intro i
    have h1 : (S * C * S).diag i =
        (Pi.single i (1 : ℝ)) ⬝ᵥ (S * C * S).mulVec (Pi.single i 1) := by
      simp [Matrix.diag_apply, Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hS_symm]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (S * C * S).diag i := by
    intro i _
    rw [hdiag_eq i]
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hC.posSemidef).2 _
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [hdiag_eq i₀]
  have hne : S.mulVec (Pi.single i₀ (1 : ℝ)) ≠ 0 := by
    intro h0
    have hM0 : M.mulVec (Pi.single i₀ (1 : ℝ)) = 0 := by
      rw [← hSS, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hsingle_ne : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ≠ 0 := by
      intro hs
      have h1 := congrFun hs i₀
      simp at h1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hM).2 hsingle_ne
    rw [hM0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.1 hC).2 hne

/-- The Hilbert-space adjoint `A* = M_z⁻¹ Aᵀ M_u` of a linear operator `A : (κ → ℝ) → (ι → ℝ)`
with domain weighted by `M_z` and codomain weighted by `M_u`. -/
noncomputable def weightedAdjoint [DecidableEq κ] (M_z : Matrix κ κ ℝ) (M_u : Matrix ι ι ℝ)
    (A : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  M_z⁻¹ * Aᵀ * M_u

theorem weightedAdjoint_def [DecidableEq κ] (M_z : Matrix κ κ ℝ) (M_u : Matrix ι ι ℝ)
    (A : Matrix ι κ ℝ) :
    weightedAdjoint M_z M_u A = M_z⁻¹ * Aᵀ * M_u := by rfl

/-- Adjointness identity `(A x, y)_{M_u} = (x, A* y)_{M_z}` for symmetric `M_u` and symmetric
nonsingular `M_z`. -/
theorem weightedInner_weightedAdjoint [DecidableEq κ]
    {M_z : Matrix κ κ ℝ} (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    {M_u : Matrix ι ι ℝ} (hMu_symm : M_u.IsSymm)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    weightedInner M_u (A.mulVec x) y =
      weightedInner M_z x ((weightedAdjoint M_z M_u A).mulVec y) := by
  rw [weightedInner_def, weightedInner_symm hMz_symm, weightedInner_def, weightedAdjoint_def]
  calc y ⬝ᵥ M_u.mulVec (A.mulVec x)
      = (y ᵥ* M_u) ⬝ᵥ A.mulVec x := Matrix.dotProduct_mulVec y M_u (A.mulVec x)
    _ = ((y ᵥ* M_u) ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec (y ᵥ* M_u) A x
    _ = (Aᵀ.mulVec (M_u.mulVec y)) ⬝ᵥ x := by
        rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hMu_symm.eq]
    _ = ((M_z * M_z⁻¹).mulVec (Aᵀ.mulVec (M_u.mulVec y))) ⬝ᵥ x := by
        rw [Matrix.mul_nonsing_inv _ hMz_unit, Matrix.one_mulVec]
    _ = (M_z.mulVec ((M_z⁻¹ * Aᵀ * M_u).mulVec y)) ⬝ᵥ x := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = x ⬝ᵥ M_z.mulVec ((M_z⁻¹ * Aᵀ * M_u).mulVec y) := dotProduct_comm _ _

/-- The Schatten 2-inner product `Tr₂(M_z⁻¹ A₂ᵀ M_u A₁) = Tr₂(A₂* A₁)` on linear operators
between `(κ → ℝ, M_z)` and `(ι → ℝ, M_u)`. -/
noncomputable def schatten2Inner [DecidableEq κ] (M_z : Matrix κ κ ℝ) (M_u : Matrix ι ι ℝ)
    (A₁ A₂ : Matrix ι κ ℝ) : ℝ :=
  (M_z⁻¹ * A₂ᵀ * M_u * A₁).trace

theorem schatten2Inner_def [DecidableEq κ] (M_z : Matrix κ κ ℝ) (M_u : Matrix ι ι ℝ)
    (A₁ A₂ : Matrix ι κ ℝ) :
    schatten2Inner M_z M_u A₁ A₂ = (M_z⁻¹ * A₂ᵀ * M_u * A₁).trace := by rfl

/-- Equivalence between `schatten2Inner` and the operator trace `Tr₂(A₂* A₁)`. -/
theorem schatten2Inner_eq_trace_weightedAdjoint_mul [DecidableEq κ]
    (M_z : Matrix κ κ ℝ) (M_u : Matrix ι ι ℝ) (A₁ A₂ : Matrix ι κ ℝ) :
    schatten2Inner M_z M_u A₁ A₂ = (weightedAdjoint M_z M_u A₂ * A₁).trace := by rfl

/-- The squared Schatten 2-norm `‖A‖²_{ℒ(M_z, M_u)} = Tr₂(M_z⁻¹ Aᵀ M_u A)`. -/
noncomputable def schatten2NormSq [DecidableEq κ] (M_z : Matrix κ κ ℝ)
    (M_u : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) : ℝ :=
  schatten2Inner M_z M_u A A

theorem schatten2NormSq_def [DecidableEq κ] (M_z : Matrix κ κ ℝ) (M_u : Matrix ι ι ℝ)
    (A : Matrix ι κ ℝ) :
    schatten2NormSq M_z M_u A = (M_z⁻¹ * Aᵀ * M_u * A).trace := by rfl

end WeightedLinearAlgebra

/-! ### 2. Affine discrepancy parameterization, parameter mass matrix, and noise model -/

section DiscrepancyParam

variable {ι_u ι_z : Type*}

/-- Offset component `u₀(θ) = θ₀ ∈ ℝ^{ι_u}` of a discrepancy parameter vector
`θ : ι_u ⊕ (ι_u × ι_z) → ℝ`. -/
def u0 (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) : ι_u → ℝ :=
  fun i ↦ θ (Sum.inl i)

theorem u0_def (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    u0 θ = fun i ↦ θ (Sum.inl i) := by rfl

@[simp, grind =]
theorem u0_apply (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) (i : ι_u) :
    u0 θ i = θ (Sum.inl i) := by rfl

@[simp, grind =]
theorem u0_zero : u0 (0 : ι_u ⊕ (ι_u × ι_z) → ℝ) = 0 := by rfl

@[simp, grind =]
theorem u0_add (θ₁ θ₂ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    u0 (θ₁ + θ₂) = u0 θ₁ + u0 θ₂ := by rfl

@[simp, grind =]
theorem u0_smul (c : ℝ) (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    u0 (c • θ) = c • u0 θ := by rfl

/-- Linear-operator block `L(θ) ∈ ℝ^{ι_u × ι_z}` whose `i`-th row is `θᵢᵀ`. -/
def linOp (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) : Matrix ι_u ι_z ℝ :=
  Matrix.of fun i j ↦ θ (Sum.inr (i, j))

theorem linOp_def (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    linOp θ = Matrix.of fun i j ↦ θ (Sum.inr (i, j)) := by rfl

@[simp, grind =]
theorem linOp_apply (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) (i : ι_u) (j : ι_z) :
    linOp θ i j = θ (Sum.inr (i, j)) := by rfl

@[simp, grind =]
theorem linOp_zero : linOp (0 : ι_u ⊕ (ι_u × ι_z) → ℝ) = 0 := by rfl

@[simp, grind =]
theorem linOp_add (θ₁ θ₂ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    linOp (θ₁ + θ₂) = linOp θ₁ + linOp θ₂ := by rfl

@[simp, grind =]
theorem linOp_smul (c : ℝ) (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    linOp (c • θ) = c • linOp θ := by rfl

/-- Affine model discrepancy operator `δ(z, θ) = u₀(θ) + L(θ) M_z z`. -/
def delta [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ)
    (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) : ι_u → ℝ :=
  u0 θ + (linOp θ).mulVec (M_z.mulVec z)

theorem delta_def [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ)
    (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z z θ = u0 θ + (linOp θ).mulVec (M_z.mulVec z) := by rfl

@[simp, grind =]
theorem delta_zero_param [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ) :
    delta (ι_u := ι_u) M_z z 0 = 0 := by
  ext i; simp [delta_def]

@[simp, grind =]
theorem delta_add_param [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ)
    (θ₁ θ₂ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z z (θ₁ + θ₂) = delta M_z z θ₁ + delta M_z z θ₂ := by
  ext i
  simp only [delta_def, Pi.add_apply, u0_add, linOp_add, Matrix.add_mulVec]
  ring

@[simp, grind =]
theorem delta_smul_param [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ)
    (c : ℝ) (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z z (c • θ) = c • delta M_z z θ := by
  ext i
  simp only [delta_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0_smul, linOp_smul,
    Matrix.smul_mulVec]
  ring

/-- Affine increment identity `δ(z + Δz, θ) - δ(z, θ) = L(θ) M_z Δz`. -/
theorem delta_add_sub [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z Δz : ι_z → ℝ)
    (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z (z + Δz) θ - delta M_z z θ = (linOp θ).mulVec (M_z.mulVec Δz) := by
  ext i
  simp [delta_def, Matrix.mulVec_add]

/-- Kronecker-block evaluation matrix `[I_{n_u}, I_{n_u} ⊗ zᵀ M_z]` mapping `θ ↦ δ(z, θ)`. -/
def evalMatrix [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ) :
    Matrix ι_u (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.of fun i p ↦ match p with
    | Sum.inl j => (1 : Matrix ι_u ι_u ℝ) i j
    | Sum.inr (j, k) => (1 : Matrix ι_u ι_u ℝ) i j * (z ᵥ* M_z) k

theorem evalMatrix_def [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ) :
    evalMatrix (ι_u := ι_u) M_z z = Matrix.of fun i p ↦ match p with
      | Sum.inl j => (1 : Matrix ι_u ι_u ℝ) i j
      | Sum.inr (j, k) => (1 : Matrix ι_u ι_u ℝ) i j * (z ᵥ* M_z) k := by rfl

@[simp, grind =]
theorem evalMatrix_inl [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ)
    (i j : ι_u) :
    evalMatrix M_z z i (Sum.inl j) = (1 : Matrix ι_u ι_u ℝ) i j := by rfl

@[simp, grind =]
theorem evalMatrix_inr [DecidableEq ι_u] [Fintype ι_z] (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ)
    (i j : ι_u) (k : ι_z) :
    evalMatrix M_z z i (Sum.inr (j, k)) = (1 : Matrix ι_u ι_u ℝ) i j * (z ᵥ* M_z) k := by rfl

/-- Unconditional matrix-vector representation `δ(z, θ) = (evalMatrix M_zᵀ z) θ` for any matrix
`M_z`. -/
theorem delta_eq_evalMatrix_transpose_mulVec [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    (M_z : Matrix ι_z ι_z ℝ) (z : ι_z → ℝ) (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z z θ = (evalMatrix M_zᵀ z).mulVec θ := by
  ext i
  rw [delta_def, Pi.add_apply, u0_apply]
  symm
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ j : ι_u, evalMatrix M_zᵀ z i (Sum.inl j) * θ (Sum.inl j)) = θ (Sum.inl i) := by
    simp [Matrix.one_apply]
  have h2 : (∑ j : ι_u, ∑ k : ι_z,
      evalMatrix M_zᵀ z i (Sum.inr (j, k)) * θ (Sum.inr (j, k))) =
      (linOp θ).mulVec (M_z.mulVec z) i := by
    have hvec : z ᵥ* M_zᵀ = M_z.mulVec z := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hinner (j : ι_u) :
        (∑ k : ι_z, evalMatrix M_zᵀ z i (Sum.inr (j, k)) * θ (Sum.inr (j, k))) =
          if i = j then (linOp θ).mulVec (M_z.mulVec z) i else 0 := by
      by_cases hij : i = j
      · subst hij
        simp only [evalMatrix_inr, Matrix.one_apply_eq, one_mul, ↓reduceIte, hvec, Matrix.mulVec,
          dotProduct, linOp_apply]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      · simp [evalMatrix_inr, hij]
    simp_rw [hinner]
    simp
  rw [h1, h2]

/-- Kronecker-block representation `δ(z, θ) = [I_{n_u}, I_{n_u} ⊗ zᵀ M_z] θ` for symmetric
`M_z`. -/
theorem delta_eq_evalMatrix_mulVec [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    {M_z : Matrix ι_z ι_z ℝ} (hMz : M_z.IsSymm) (z : ι_z → ℝ)
    (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z z θ = (evalMatrix M_z z).mulVec θ := by
  simpa [hMz.eq] using delta_eq_evalMatrix_transpose_mulVec M_z z θ

/-- Parameter-space mass matrix `M_θ = diag(M_u, M_u ⊗ M_z)`. -/
def paramMass (M_u : Matrix ι_u ι_u ℝ) (M_z : Matrix ι_z ι_z ℝ) :
    Matrix (ι_u ⊕ (ι_u × ι_z)) (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.fromBlocks M_u 0 0 (M_u ⊗ₖ M_z)

theorem paramMass_def (M_u : Matrix ι_u ι_u ℝ) (M_z : Matrix ι_z ι_z ℝ) :
    paramMass M_u M_z = Matrix.fromBlocks M_u 0 0 (M_u ⊗ₖ M_z) := by rfl

@[simp, grind =]
theorem paramMass_inl_inl (M_u : Matrix ι_u ι_u ℝ) (M_z : Matrix ι_z ι_z ℝ) (i j : ι_u) :
    paramMass M_u M_z (Sum.inl i) (Sum.inl j) = M_u i j := by rfl

@[simp, grind =]
theorem paramMass_inl_inr (M_u : Matrix ι_u ι_u ℝ) (M_z : Matrix ι_z ι_z ℝ)
    (i j : ι_u) (k : ι_z) :
    paramMass M_u M_z (Sum.inl i) (Sum.inr (j, k)) = 0 := by rfl

@[simp, grind =]
theorem paramMass_inr_inl (M_u : Matrix ι_u ι_u ℝ) (M_z : Matrix ι_z ι_z ℝ)
    (i j : ι_u) (k : ι_z) :
    paramMass M_u M_z (Sum.inr (i, k)) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem paramMass_inr_inr (M_u : Matrix ι_u ι_u ℝ) (M_z : Matrix ι_z ι_z ℝ)
    (i j : ι_u) (k l : ι_z) :
    paramMass M_u M_z (Sum.inr (i, k)) (Sum.inr (j, l)) = M_u i j * M_z k l := by rfl

private lemma sum_comm_quad [Fintype ι_u] [Fintype ι_z]
    (f : ι_u → ι_z → ι_u → ι_z → ℝ) :
    (∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, ∑ l : ι_z, f i k j l) =
      ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u, f i k j l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Decomposition of the `M_θ`-weighted inner product on `ℝ^{n_θ}` as the sum of the `M_u`-weighted
state inner product on `u₀` and the Schatten 2-inner product on `L(·) M_z`. -/
theorem weightedInner_paramMass [Fintype ι_u] [Fintype ι_z] [DecidableEq ι_z]
    (M_u : Matrix ι_u ι_u ℝ) {M_z : Matrix ι_z ι_z ℝ}
    (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    (θ ϑ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    weightedInner (paramMass M_u M_z) θ ϑ =
      weightedInner M_u (u0 θ) (u0 ϑ) +
        schatten2Inner M_z M_u (linOp θ * M_z) (linOp ϑ * M_z) := by
  have hschatten :
      schatten2Inner M_z M_u (linOp θ * M_z) (linOp ϑ * M_z) =
        ((linOp ϑ)ᵀ * M_u * linOp θ * M_z).trace := by
    rw [schatten2Inner_def, Matrix.transpose_mul, hMz_symm.eq]
    have hmul : M_z⁻¹ * (M_z * (linOp ϑ)ᵀ) * M_u * (linOp θ * M_z) =
        (linOp ϑ)ᵀ * M_u * linOp θ * M_z := by
      calc M_z⁻¹ * (M_z * (linOp ϑ)ᵀ) * M_u * (linOp θ * M_z)
          = (M_z⁻¹ * M_z) * (linOp ϑ)ᵀ * M_u * (linOp θ * M_z) := by
            simp only [Matrix.mul_assoc]
        _ = (linOp ϑ)ᵀ * M_u * linOp θ * M_z := by
            rw [Matrix.nonsing_inv_mul _ hMz_unit, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    rw [hmul]
  rw [hschatten, weightedInner_def, weightedInner_def, dotProduct, Fintype.sum_sum_type]
  have hleft :
      ∑ i : ι_u, ϑ (Sum.inl i) * (paramMass M_u M_z).mulVec θ (Sum.inl i) =
      u0 ϑ ⬝ᵥ M_u.mulVec (u0 θ) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      paramMass_inl_inl, paramMass_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, u0_apply]
  have hright :
      ∑ p : ι_u × ι_z, ϑ (Sum.inr p) * (paramMass M_u M_z).mulVec θ (Sum.inr p) =
      ((linOp ϑ)ᵀ * M_u * linOp θ * M_z).trace := by
    rw [Fintype.sum_prod_type]
    have h1 :
        (∑ i : ι_u, ∑ k : ι_z, ϑ (Sum.inr (i, k)) *
          (paramMass M_u M_z).mulVec θ (Sum.inr (i, k))) =
        ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
          ϑ (Sum.inr (i, k)) * M_u i j * θ (Sum.inr (j, l)) * M_z k l := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        paramMass_inr_inl, paramMass_inr_inr, zero_mul, Finset.sum_const_zero, zero_add,
        Finset.mul_sum]
      rw [sum_comm_quad]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      linOp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hMz_symm.apply l k]
  rw [hleft, hright]

/-- Additive Gaussian noise covariance matrix `W_d⁻¹ = α_d (I_N ⊗ M_u⁻¹)` across `N` discrepancy
evaluations. -/
noncomputable def noiseCovariance {ι_N : Type*} [DecidableEq ι_N] [Fintype ι_u] [DecidableEq ι_u]
    (α_d : ℝ) (M_u : Matrix ι_u ι_u ℝ) : Matrix (ι_N × ι_u) (ι_N × ι_u) ℝ :=
  α_d • ((1 : Matrix ι_N ι_N ℝ) ⊗ₖ M_u⁻¹)

theorem noiseCovariance_def {ι_N : Type*} [DecidableEq ι_N] [Fintype ι_u] [DecidableEq ι_u]
    (α_d : ℝ) (M_u : Matrix ι_u ι_u ℝ) :
    noiseCovariance (ι_N := ι_N) α_d M_u = α_d • ((1 : Matrix ι_N ι_N ℝ) ⊗ₖ M_u⁻¹) := by rfl

/-- Additive Gaussian noise precision matrix `W_d = α_d⁻¹ (I_N ⊗ M_u)` inducing the state-space
data misfit norm. -/
noncomputable def noisePrecision {ι_N : Type*} [DecidableEq ι_N]
    (α_d : ℝ) (M_u : Matrix ι_u ι_u ℝ) : Matrix (ι_N × ι_u) (ι_N × ι_u) ℝ :=
  α_d⁻¹ • ((1 : Matrix ι_N ι_N ℝ) ⊗ₖ M_u)

theorem noisePrecision_def {ι_N : Type*} [DecidableEq ι_N]
    (α_d : ℝ) (M_u : Matrix ι_u ι_u ℝ) :
    noisePrecision (ι_N := ι_N) α_d M_u = α_d⁻¹ • ((1 : Matrix ι_N ι_N ℝ) ⊗ₖ M_u) := by rfl

/-- Exact inversion `W_d * W_d⁻¹ = I` for `α_d ≠ 0` and nonsingular `M_u`. -/
theorem noisePrecision_mul_noiseCovariance {ι_N : Type*} [Fintype ι_N] [DecidableEq ι_N]
    [Fintype ι_u] [DecidableEq ι_u]
    {α_d : ℝ} (hα : α_d ≠ 0) {M_u : Matrix ι_u ι_u ℝ} (hMu : IsUnit M_u.det) :
    noisePrecision (ι_N := ι_N) α_d M_u * noiseCovariance (ι_N := ι_N) α_d M_u = 1 := by
  rw [noisePrecision_def, noiseCovariance_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hα, one_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ hMu, Matrix.one_kronecker_one]

/-- State-space data misfit norm decomposition `rᵀ W_d r = α_d⁻¹ ∑ ℓ, ‖r_ℓ‖_{M_u}²`. -/
theorem weightedNormSq_noisePrecision {ι_N : Type*} [Fintype ι_N] [DecidableEq ι_N]
    [Fintype ι_u] (α_d : ℝ) (M_u : Matrix ι_u ι_u ℝ) (r : ι_N → ι_u → ℝ) :
    weightedNormSq (noisePrecision (ι_N := ι_N) α_d M_u) (Function.uncurry r) =
      α_d⁻¹ * ∑ ℓ : ι_N, weightedNormSq M_u (r ℓ) := by
  rw [weightedNormSq_def, noisePrecision_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, weightedNormSq_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_comm]
  simp

end DiscrepancyParam

end Papers.arxiv_2504_19812
