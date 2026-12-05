module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Papers.arxiv_2506_23024.Spectral
public import Papers.arxiv_2506_23024.SpectralConvergence

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# PDE Collocation Error Decomposition and Fornberg Finite-Difference Surrogates

Formalizes Section 5.2 and Appendix D.2 of `arXiv:2506.23024v1` under standard Lean axioms:
1. `LinearDiffOp`, `LinearDiffOp.coeffSup`, `pdeCollocationMatrix`, `collocationRHS`,
   `pdeCondSq`, and `nodalDiffSurrogate` (Definition D.6);
2. `opBias` (Definition D.7) and automatic boundedness on continuous-coefficient operators;
3. Repaired Theorem D.8 (`bwler_pde_formal_repaired`,
   `bwler_pde_formal_nodalSurrogate`, Notes 3–5);
4. Local Fornberg stencils on the Chebyshev–Gauss–Lobatto grid (`cglFornbergMatrix`,
   `cglFornbergSurrogate`), unconditional stencil mesh-ratio and weight stability bounds,
   `O(N^(-k))` nodal truncation error (`abs_cglFornbergSurrogate_sub_apply_le`), repaired
   Corollary D.9 (`cor_fd_pde_repaired`, Note 6), and Theorem 5.1
   (`bwler_pde_informal_inhomogeneous`, `bwler_pde_informal`).
-/

namespace Papers.arxiv_2506_23024

@[expose] public section

open Filter Set
open scoped Asymptotics Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial Topology

/-! ### 1. Linear Differential Operators and CGL Collocation (Definition D.6) -/

/-- Univariate linear differential operator `L = ∑_{α=0}^d a_α(x) ∂_x^α` on `ℝ`. -/
@[ext] structure LinearDiffOp (d : ℕ) where
  /-- Variable coefficient `a_α : ℝ → ℝ` multiplying the `α`-th derivative `∂_x^α`. -/
  coeff : Fin (d + 1) → ℝ → ℝ

/-- Pointwise evaluation `(L u)(x) = ∑_{α=0}^d a_α(x) (d^α u / dx^α)(x)`. -/
noncomputable def LinearDiffOp.apply {d : ℕ} (L : LinearDiffOp d) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ α : Fin (d + 1), L.coeff α x * iteratedDeriv (α : ℕ) u x

/-- Definitional formula for `LinearDiffOp.apply`. -/
theorem LinearDiffOp.apply_def {d : ℕ} (L : LinearDiffOp d) (u : ℝ → ℝ) (x : ℝ) :
    L.apply u x = ∑ α : Fin (d + 1), L.coeff α x * iteratedDeriv (α : ℕ) u x := rfl

/-- Applying `L` to the zero function yields zero everywhere. -/
@[simp] theorem LinearDiffOp.apply_zero {d : ℕ} (L : LinearDiffOp d) (x : ℝ) :
    L.apply (fun _ ↦ 0) x = 0 := by simp [LinearDiffOp.apply_def]

/-- Pointwise additivity of `LinearDiffOp.apply` on `C^d` functions. -/
theorem LinearDiffOp.apply_add {d : ℕ} (L : LinearDiffOp d) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ d u x) (hv : ContDiffAt ℝ d v x) :
    L.apply (fun y ↦ u y + v y) x = L.apply u x + L.apply v x := by
  rw [LinearDiffOp.apply_def, LinearDiffOp.apply_def, LinearDiffOp.apply_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hle : ((α : ℕ) : WithTop ℕ∞) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
  rw [show (fun y ↦ u y + v y) = u + v from rfl,
    iteratedDeriv_add (hu.of_le hle) (hv.of_le hle), mul_add]

/-- Pointwise scalar homogeneity of `LinearDiffOp.apply` on `C^d` functions. -/
theorem LinearDiffOp.apply_smul {d : ℕ} (L : LinearDiffOp d) (c : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ d u x) : L.apply (fun y ↦ c * u y) x = c * L.apply u x := by
  simp only [LinearDiffOp.apply_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hle : ((α : ℕ) : WithTop ℕ∞) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
  rw [iteratedDeriv_const_mul c (hu.of_le hle)]; ring

/-- Pointwise linearity under subtraction of `LinearDiffOp.apply` on `C^d` functions. -/
theorem LinearDiffOp.apply_sub {d : ℕ} (L : LinearDiffOp d) {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ d u x) (hv : ContDiffAt ℝ d v x) :
    L.apply (fun y ↦ u y - v y) x = L.apply u x - L.apply v x := by
  rw [show (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℝ) * v y from funext fun _ ↦ by ring,
    L.apply_add hu (contDiffAt_const.mul hv), L.apply_smul (-1) hv]; ring

/-- Supremum `sup_{x ∈ [-1, 1]} |a_α(x)|` of the `α`-th coefficient of `L` on `[-1, 1]`. -/
noncomputable def LinearDiffOp.coeffSup {d : ℕ} (L : LinearDiffOp d) (α : Fin (d + 1)) : ℝ :=
  sSup ((fun x ↦ |L.coeff α x|) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional formula for `LinearDiffOp.coeffSup`. -/
theorem LinearDiffOp.coeffSup_def {d : ℕ} (L : LinearDiffOp d) (α : Fin (d + 1)) :
    L.coeffSup α = sSup ((fun x ↦ |L.coeff α x|) '' Set.Icc (-1 : ℝ) 1) := rfl

/-- Nonnegativity of `LinearDiffOp.coeffSup`. -/
theorem LinearDiffOp.coeffSup_nonneg {d : ℕ} (L : LinearDiffOp d) (α : Fin (d + 1)) :
    0 ≤ L.coeffSup α := by
  rw [LinearDiffOp.coeffSup_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩
  exact abs_nonneg _

/-- Pointwise bound `|L.coeff α x| ≤ L.coeffSup α` on `[-1, 1]` when `L.coeff` is continuous on
`[-1, 1]`. -/
theorem LinearDiffOp.abs_coeff_le_coeffSup {d : ℕ} (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1)) (α : Fin (d + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |L.coeff α x| ≤ L.coeffSup α := by
  rw [LinearDiffOp.coeffSup_def]
  exact le_csSup (isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn (hL_cont α)))
    ⟨x, hx, rfl⟩

/-- Smoothness of each CGL barycentric basis function `barycentricBasis N j`. -/
theorem contDiff_barycentricBasis (N : ℕ) (j : Fin (N + 1)) (n : ℕ) :
    ContDiff ℝ n (barycentricBasis N j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show barycentricBasis 0 j = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
      have h := barycentricBasis_sum_eq_one 0 x; rw [Fin.sum_univ_one] at h
      simpa [Fin.eq_zero j] using h]; exact contDiff_const
  · rw [show barycentricBasis N j = fun x ↦ (Lagrange.basis Finset.univ (cglNode N) j).eval x
      from funext (barycentricBasis_eq_eval_basis hN j)]; exact Polynomial.contDiff_eval _ n

/-- Expansion of `L.apply (barycentricEval N θ)` in the CGL barycentric basis. -/
theorem LinearDiffOp.apply_barycentricEval {d : ℕ} (L : LinearDiffOp d) (N : ℕ)
    (θ : Fin (N + 1) → ℝ) (x : ℝ) : L.apply (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * L.apply (barycentricBasis N j) x := by
  have hfun : barycentricEval N θ = ∑ j : Fin (N + 1), fun y ↦ θ j * barycentricBasis N j y :=
    funext fun y ↦ by
      rw [barycentricEval_eq_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hfun, LinearDiffOp.apply_def]
  have hlin : ∑ α : Fin (d + 1), L.coeff α x * iteratedDeriv (α : ℕ)
        (∑ j : Fin (N + 1), fun y ↦ θ j * barycentricBasis N j y) x =
      ∑ α : Fin (d + 1), ∑ j : Fin (N + 1),
        L.coeff α x * (θ j * iteratedDeriv (α : ℕ) (barycentricBasis N j) x) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hle : ((α : ℕ) : WithTop ℕ∞) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
    rw [iteratedDeriv_sum (fun j _ ↦
        ((contDiff_const.mul (contDiff_barycentricBasis N j d)).contDiffAt).of_le hle),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [iteratedDeriv_const_mul (θ j) ((contDiff_barycentricBasis N j d).contDiffAt.of_le hle)]
  rw [hlin, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearDiffOp.apply_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Square PDE collocation matrix `ATilde_{i,j} = (LTilde ℓ_j)(x_i)` at CGL nodes. -/
noncomputable def pdeCollocationMatrix (N : ℕ) (LTilde : (ℝ → ℝ) → ℝ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ LTilde (barycentricBasis N j) (cglNode N i)

/-- Definitional formula for `pdeCollocationMatrix`. -/
theorem pdeCollocationMatrix_def (N : ℕ) (LTilde : (ℝ → ℝ) → ℝ → ℝ) :
    pdeCollocationMatrix N LTilde =
      Matrix.of fun i j ↦ LTilde (barycentricBasis N j) (cglNode N i) := rfl

/-- Entrywise evaluation of `pdeCollocationMatrix`. -/
@[simp] theorem pdeCollocationMatrix_apply (N : ℕ) (LTilde : (ℝ → ℝ) → ℝ → ℝ)
    (i j : Fin (N + 1)) :
    pdeCollocationMatrix N LTilde i j = LTilde (barycentricBasis N j) (cglNode N i) := rfl

/-- Collocation right-hand side vector `bTilde_i = g(x_i)` at CGL nodes. -/
noncomputable def collocationRHS (N : ℕ) (g : ℝ → ℝ) : Fin (N + 1) → ℝ := fun i ↦ g (cglNode N i)

/-- Definitional formula for `collocationRHS`. -/
theorem collocationRHS_def (N : ℕ) (g : ℝ → ℝ) :
    collocationRHS N g = fun i ↦ g (cglNode N i) := rfl

/-- Entrywise evaluation of `collocationRHS`. -/
@[simp] theorem collocationRHS_apply (N : ℕ) (g : ℝ → ℝ) (i : Fin (N + 1)) :
    collocationRHS N g i = g (cglNode N i) := rfl

/-- Squared condition number `κ²(ATilde) = λ_max(ATildeᵀ * ATilde) / λ_min(ATildeᵀ * ATilde)`. -/
noncomputable def pdeCondSq {p : ℕ} (ATilde : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (ATildeᵀ * ATilde).lambdaMax / (ATildeᵀ * ATilde).lambdaMin

/-- Definitional formula for `pdeCondSq`. -/
theorem pdeCondSq_def {p : ℕ} (ATilde : Matrix (Fin p) (Fin p) ℝ) :
    pdeCondSq ATilde = (ATildeᵀ * ATilde).lambdaMax / (ATildeᵀ * ATilde).lambdaMin := rfl

/-- Lower bound `1 ≤ pdeCondSq ATilde` when `ATildeᵀ * ATilde` is positive definite (`1 ≤ p`). -/
theorem one_le_pdeCondSq {p : ℕ} (hp : 1 ≤ p) {ATilde : Matrix (Fin p) (Fin p) ℝ}
    (hPosDef : (ATildeᵀ * ATilde).PosDef) : 1 ≤ pdeCondSq ATilde := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := hPosDef.isHermitian.exists_eigenvalues_eq_lambdaMin
  have hsymm : (ATildeᵀ * ATilde).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (one_le_div (hi ▸ hPosDef.eigenvalues_pos i)).mpr hsymm.lambdaMin_le_lambdaMax

/-- Matrix-vector product `(ATilde *ᵥ θ)_i = LTilde (barycentricEval N θ) x_i` when `LTilde` is
linear on the CGL barycentric subspace. -/
theorem pdeCollocationMatrix_mulVec_eval (N : ℕ) (LTilde : (ℝ → ℝ) → ℝ → ℝ)
    (hLTilde : ∀ θ x, LTilde (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * LTilde (barycentricBasis N j) x)
    (θ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (pdeCollocationMatrix N LTilde *ᵥ θ) i = LTilde (barycentricEval N θ) (cglNode N i) := by
  rw [Matrix.mulVec, dotProduct, hLTilde θ (cglNode N i)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [pdeCollocationMatrix_apply, mul_comm]

/-- Nodal differentiation surrogate
`(LTilde u)(x) = ∑ α, L.coeff α x * barycentricEval N (D α *ᵥ (u ∘ cglNode N)) x`. -/
noncomputable def nodalDiffSurrogate (N d : ℕ) (L : LinearDiffOp d)
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ α : Fin (d + 1), L.coeff α x * barycentricEval N (D α *ᵥ fun k ↦ u (cglNode N k)) x

/-- Definitional formula for `nodalDiffSurrogate`. -/
theorem nodalDiffSurrogate_def (N d : ℕ) (L : LinearDiffOp d)
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nodalDiffSurrogate N d L D u x = ∑ α : Fin (d + 1),
      L.coeff α x * barycentricEval N (D α *ᵥ fun k ↦ u (cglNode N k)) x := rfl

/-- Evaluation of `nodalDiffSurrogate` at a CGL node `cglNode N i`. -/
@[simp] theorem nodalDiffSurrogate_node (N d : ℕ) (L : LinearDiffOp d)
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : ℝ → ℝ) (i : Fin (N + 1)) :
    nodalDiffSurrogate N d L D u (cglNode N i) =
      ∑ α : Fin (d + 1), L.coeff α (cglNode N i) * (D α *ᵥ fun k ↦ u (cglNode N k)) i := by
  rw [nodalDiffSurrogate_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [barycentricEval_node]

/-- Scalar homogeneity of `nodalDiffSurrogate`. -/
theorem nodalDiffSurrogate_smul (N d : ℕ) (L : LinearDiffOp d)
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nodalDiffSurrogate N d L D (fun y ↦ c * u y) x = c * nodalDiffSurrogate N d L D u x := by
  simp only [nodalDiffSurrogate_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show (D α *ᵥ fun k ↦ c * u (cglNode N k)) =
      fun j ↦ c * (D α *ᵥ fun k ↦ u (cglNode N k)) j from funext fun _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, barycentricEval_const_mul]; ring

/-- Expansion of `nodalDiffSurrogate` on `barycentricEval N θ` in the CGL barycentric basis. -/
theorem nodalDiffSurrogate_barycentricEval (N d : ℕ) (L : LinearDiffOp d)
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (θ : Fin (N + 1) → ℝ) (x : ℝ) :
    nodalDiffSurrogate N d L D (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * nodalDiffSurrogate N d L D (barycentricBasis N j) x := by
  have hnode : (fun k ↦ barycentricEval N θ (cglNode N k)) = θ :=
    funext (barycentricEval_node N θ)
  have hbas : ∀ (α : Fin (d + 1)) (j : Fin (N + 1)),
      (D α *ᵥ fun k ↦ barycentricBasis N j (cglNode N k)) = fun r ↦ D α r j := fun α j ↦
    funext fun r ↦ by simp [Matrix.mulVec, dotProduct, barycentricBasis_node, Finset.sum_ite_eq]
  simp only [nodalDiffSurrogate_def, hnode, hbas, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [barycentricEval_eq_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuity of `nodalDiffSurrogate N d L D (barycentricBasis N j)` on `[-1, 1]` when every
coefficient `L.coeff α` is continuous on `[-1, 1]`. -/
theorem continuousOn_nodalDiffSurrogate_barycentricBasis (N d : ℕ) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin (N + 1)) :
    ContinuousOn (nodalDiffSurrogate N d L D (barycentricBasis N j)) (Set.Icc (-1 : ℝ) 1) := by
  have hcont_eval : ∀ v : Fin (N + 1) → ℝ, Continuous (barycentricEval N v) := fun v ↦ by
    rw [show barycentricEval N v = fun x ↦ ∑ k : Fin (N + 1), barycentricBasis N k x * v k from
      funext (barycentricEval_eq_sum N v)]
    exact continuous_finsetSum _ fun k _ ↦
      (contDiff_barycentricBasis N k 0).continuous.mul continuous_const
  rw [show nodalDiffSurrogate N d L D (barycentricBasis N j) = fun x ↦ ∑ α : Fin (d + 1),
    L.coeff α x * barycentricEval N (D α *ᵥ fun k ↦ barycentricBasis N j (cglNode N k)) x from
      funext (nodalDiffSurrogate_def N d L D (barycentricBasis N j))]
  exact continuousOn_finsetSum _ fun α _ ↦ (hL_cont α).mul (hcont_eval _).continuousOn

/-- Invertibility of a square matrix `A` whose Gram matrix `Aᵀ * A` is positive definite. -/
theorem isUnit_of_posDef_transpose_mul_self {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hPosDef : (Aᵀ * A).PosDef) : IsUnit A := by
  have hdet_sq : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hPosDef.isUnit
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet_sq
  exact (Matrix.isUnit_iff_isUnit_det A).mpr
    (Ne.isUnit fun h0 ↦ by rw [h0, mul_zero] at hdet_sq; exact not_isUnit_zero hdet_sq)

/-- Exact linear-system and normal-equation identities for `A⁻¹ *ᵥ b` when `(Aᵀ * A).PosDef`. -/
theorem mulVec_nonsing_inv_eq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hPosDef : (Aᵀ * A).PosDef) (b : Fin p → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ b) = b ∧ Aᵀ *ᵥ (A *ᵥ (A⁻¹ *ᵥ b)) = Aᵀ *ᵥ b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_posDef_transpose_mul_self hPosDef)
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  exact ⟨hsol, by rw [hsol]⟩

/-! ### 2. Operator Misspecification (Definition D.7) -/

/-- Set of discrepancies `|(L - LTilde) p x|` over degree-`≤ N` polynomials with `‖p‖_∞ ≤ 1`. -/
def opBiasSet (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ) : Set ℝ :=
  {r : ℝ | ∃ p : ℝ[X], p.degree ≤ N ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) ∧
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, r = |L (fun y ↦ p.eval y) x - LTilde (fun y ↦ p.eval y) x|}

/-- Operator misspecification (Definition D.7): `ε_op(N) = sup_{deg(p)≤N, ‖p‖_∞≤1} ‖(L-L̃)p‖_∞`. -/
noncomputable def opBias (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ) : ℝ := sSup (opBiasSet N L LTilde)

/-- Definitional formula for `opBias`. -/
theorem opBias_def (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ) :
    opBias N L LTilde = sSup (opBiasSet N L LTilde) := rfl

/-- Nonemptiness of `opBiasSet N L LTilde` witnessed by the zero polynomial at `x = 0`. -/
theorem opBiasSet_nonempty (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ) :
    (opBiasSet N L LTilde).Nonempty :=
  ⟨|L (fun y ↦ (0 : ℝ[X]).eval y) 0 - LTilde (fun y ↦ (0 : ℝ[X]).eval y) 0|,
    ⟨0, by simp, fun _ _ ↦ by simp, 0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

/-- Nonnegativity `0 ≤ opBias N L LTilde`. -/
theorem opBias_nonneg (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ) : 0 ≤ opBias N L LTilde := by
  rw [opBias_def]; refine Real.sSup_nonneg ?_; rintro r ⟨_, _, _, _, _, rfl⟩; exact abs_nonneg _

private theorem opBias_le_of_basis_bound (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ)
    (hL_lin : ∀ θ x, L (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * L (barycentricBasis N j) x)
    (hLTilde_lin : ∀ θ x, LTilde (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * LTilde (barycentricBasis N j) x)
    {B : ℝ} (hB : ∀ j : Fin (N + 1), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |L (barycentricBasis N j) x - LTilde (barycentricBasis N j) x| ≤ B) :
    BddAbove (opBiasSet N L LTilde) ∧ opBias N L LTilde ≤ (N + 1 : ℝ) * B := by
  have hub : ∀ r ∈ opBiasSet N L LTilde, r ≤ (N + 1 : ℝ) * B := by
    rintro r ⟨p, hp_deg, hp_bnd, x, hx, rfl⟩
    rw [show (fun y ↦ p.eval y) = barycentricEval N (fun j ↦ p.eval (cglNode N j)) from
      funext fun y ↦ (barycentricEval_exact_poly N
        (Polynomial.natDegree_le_of_degree_le hp_deg) y).symm,
      hL_lin _ x, hLTilde_lin _ x, ← Finset.sum_sub_distrib]
    exact (((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub, abs_mul])).trans
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul (hp_bnd (cglNode N j) (cglNode_mem_Icc N j))
        (hB j x hx) (abs_nonneg _) zero_le_one)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  exact ⟨⟨(N + 1 : ℝ) * B, hub⟩, csSup_le (opBiasSet_nonempty N L LTilde) hub⟩

/-- Automatic `BddAbove` for `opBiasSet N L.apply LTilde` when `L.coeff` and `LTilde` on the CGL
basis are continuous on `[-1, 1]`. -/
theorem opBiasSet_bddAbove_of_linearDiffOp {d : ℕ} (N : ℕ) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    (LTilde : (ℝ → ℝ) → ℝ → ℝ) (hLTilde_lin : ∀ θ x, LTilde (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * LTilde (barycentricBasis N j) x)
    (hLTilde_cont : ∀ j, ContinuousOn (LTilde (barycentricBasis N j)) (Set.Icc (-1 : ℝ) 1)) :
    BddAbove (opBiasSet N L.apply LTilde) := by
  have hbd : ∀ j : Fin (N + 1), ∃ M : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |L.apply (barycentricBasis N j) x - LTilde (barycentricBasis N j) x| ≤ M := fun j ↦ by
    have hL_j : ContinuousOn (L.apply (barycentricBasis N j)) (Set.Icc (-1 : ℝ) 1) := by
      rw [show L.apply (barycentricBasis N j) = fun x ↦ ∑ α : Fin (d + 1),
        L.coeff α x * iteratedDeriv (α : ℕ) (barycentricBasis N j) x from
          funext (L.apply_def (barycentricBasis N j))]
      exact continuousOn_finsetSum _ fun α _ ↦ (hL_cont α).mul
        ((contDiff_barycentricBasis N j (α : ℕ)).continuous_iteratedDeriv (m := α)
          le_rfl).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn (hL_j.sub (hLTilde_cont j)))
    exact ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩
  classical
  choose M_j hM_j using hbd
  refine (opBias_le_of_basis_bound N L.apply LTilde (L.apply_barycentricEval N) hLTilde_lin
    (B := ∑ j : Fin (N + 1), |M_j j|) fun j x hx ↦ ?_).1
  exact ((hM_j j x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (M_j j')) (Finset.mem_univ j))

private theorem abs_sub_le_opBias_mul (N : ℕ) (L LTilde : (ℝ → ℝ) → ℝ → ℝ)
    (hL_smul : ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), L (fun y ↦ c * f y) x = c * L f x)
    (hLTilde_smul : ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), LTilde (fun y ↦ c * f y) x = c * LTilde f x)
    (hBdd : BddAbove (opBiasSet N L LTilde)) {p : ℝ[X]} (hp_deg : p.degree ≤ N)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |L (fun y ↦ p.eval y) x - LTilde (fun y ↦ p.eval y) x| ≤ opBias N L LTilde * B := by
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · have hp0 : p = 0 := by
      by_contra hne; exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
        ((Finset.finite_toSet _).subset fun y hy ↦ Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hne).mpr (abs_nonpos_iff.mp (hB y hy))))
    rw [show (fun y ↦ p.eval y) = fun _ ↦ (0 : ℝ) * 1 from funext fun _ ↦ by simp [hp0],
      hL_smul 0, hLTilde_smul 0]; simp
  · let q : ℝ[X] := Polynomial.C B⁻¹ * p
    have hq_deg : q.degree ≤ N := (Polynomial.degree_mul_le _ _).trans
      ((add_le_add (Polynomial.degree_C_le : (Polynomial.C B⁻¹).degree ≤ 0) le_rfl).trans
        (by simpa using hp_deg))
    have hq_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1 := fun y hy ↦ by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        abs_of_pos (inv_pos.mpr hB_pos)]
      exact (inv_mul_le_iff₀ hB_pos).mpr (by simpa using hB y hy)
    have hle : |L (fun y ↦ q.eval y) x - LTilde (fun y ↦ q.eval y) x| ≤ opBias N L LTilde :=
      le_csSup hBdd ⟨q, hq_deg, hq_bnd, x, hx, rfl⟩
    rw [show (fun y ↦ q.eval y) = fun y ↦ B⁻¹ * p.eval y from funext fun y ↦ by simp [q],
      hL_smul B⁻¹, hLTilde_smul B⁻¹, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hB_pos)] at hle
    exact ((inv_mul_le_iff₀ hB_pos).mp hle).trans_eq (mul_comm _ _)

/-! ### 3. Repaired PDE Error Decomposition (Theorem D.8) -/

/-- Bridge identifying `barycentricEval N (f ∘ cglNode N)` with `(chebyshevCGLInterpolant N f).eval`
everywhere on `ℝ`. -/
theorem barycentricEval_cglNode_eq_chebyshevCGLInterpolant (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    barycentricEval N (fun j ↦ f (cglNode N j)) x = (chebyshevCGLInterpolant N f).eval x := by
  have hp_nat := Polynomial.natDegree_le_of_degree_le (degree_chebyshevCGLInterpolant_le N f)
  rw [show (fun j ↦ f (cglNode N j)) =
      fun j ↦ (chebyshevCGLInterpolant N f).eval (cglNode N j) from funext fun j ↦ by
        rw [cglNode_eq_clenshawCurtisNode, eval_chebyshevCGLInterpolant_node],
    barycentricEval_exact_poly N hp_nat x]

/-- Smoothness on `[-1, 1]` of the real restriction of a function holomorphic on
`Complex.bernsteinEllipse ρ` (`1 < ρ`). -/
theorem contDiffAt_of_differentiableOn_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    {u : ℝ → ℝ} (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (n : ℕ∞) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ContDiffAt ℝ n u x := by
  have hopen := Complex.isOpen_bernsteinEllipse hρ
  have hx_ell := Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
  have hcd_C : ContDiffAt ℂ n F (x : ℂ) :=
    ((hF_diff.analyticOnNhd hopen (x : ℂ) hx_ell).contDiffAt).of_le le_top
  exact (Complex.reCLM.contDiff.contDiffAt.comp x ((hcd_C.restrict_scalars ℝ).comp x
    Complex.ofRealCLM.contDiff.contDiffAt)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((hopen.preimage Complex.continuous_ofReal).mem_nhds hx_ell) fun t ht ↦ hu t ht)

private lemma lebesgueFunction_le_lebesgueConstant (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction N x ≤ lebesgueConstant N := by
  have hsum_cont : ∀ s : Finset (Fin (N + 1)),
      Continuous (fun y ↦ ∑ j ∈ s, |barycentricBasis N j y|) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (contDiff_barycentricBasis N j 0).continuous.abs.add ih
  have hcont : Continuous (lebesgueFunction N) := by
    rw [show lebesgueFunction N = fun y ↦ ∑ j ∈ Finset.univ, |barycentricBasis N j y| from
      funext (lebesgueFunction_def N)]; exact hsum_cont Finset.univ
  rw [lebesgueConstant_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn) ⟨x, hx, rfl⟩

private theorem abs_barycentricEval_le_lebesgueConstant_mul_sup (N : ℕ) (v : Fin (N + 1) → ℝ)
    {B : ℝ} (hB : ∀ j : Fin (N + 1), |v j| ≤ B) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |barycentricEval N v x| ≤ lebesgueConstant N * B := by
  rw [barycentricEval_eq_sum]
  calc |∑ j : Fin (N + 1), barycentricBasis N j x * v j|
      ≤ ∑ j : Fin (N + 1), |barycentricBasis N j x| * B := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _))
    _ = lebesgueFunction N x * B := by rw [← Finset.sum_mul, lebesgueFunction_def]
    _ ≤ lebesgueConstant N * B := mul_le_mul_of_nonneg_right
        (lebesgueFunction_le_lebesgueConstant N hx) ((abs_nonneg (v 0)).trans (hB 0))

/-- Pointwise stability bound `|barycentricEval N v x| ≤ lebesgueConstant N * ‖v‖₂` on `[-1, 1]`. -/
theorem abs_barycentricEval_le_lebesgueConstant_mul_norm (N : ℕ) (v : Fin (N + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |barycentricEval N v x| ≤ lebesgueConstant N * ‖WithLp.toLp 2 v‖ :=
  abs_barycentricEval_le_lebesgueConstant_mul_sup N v
    (fun j ↦ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) j) hx

private lemma norm_toLp_le_sqrt_mul_sup {p : ℕ} (r : Fin p → ℝ) {R : ℝ} (hR_nn : 0 ≤ R)
    (hR : ∀ i : Fin p, |r i| ≤ R) : ‖WithLp.toLp 2 r‖ ≤ Real.sqrt (p : ℝ) * R := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 r)), EuclideanSpace.real_norm_sq_eq]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact (Finset.sum_le_sum fun i _ ↦
    sq_le_sq.mpr ((hR i).trans_eq (abs_of_nonneg hR_nn).symm)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma nodalDiffSurrogate_chebyshevCGLInterpolant_node (N d : ℕ) (L : LinearDiffOp d)
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : ℝ → ℝ) (i : Fin (N + 1)) :
    nodalDiffSurrogate N d L D (fun y ↦ (chebyshevCGLInterpolant N u).eval y) (cglNode N i) =
      nodalDiffSurrogate N d L D u (cglNode N i) := by
  rw [nodalDiffSurrogate_node, nodalDiffSurrogate_node, show
    (fun j ↦ (chebyshevCGLInterpolant N u).eval (cglNode N j)) = fun j ↦ u (cglNode N j) from
    funext fun j ↦ by rw [cglNode_eq_clenshawCurtisNode, eval_chebyshevCGLInterpolant_node]]

private theorem bwler_pde_formal_nodal {N d : ℕ} (hN : 1 ≤ N) (L : LinearDiffOp d)
    (LTilde : (ℝ → ℝ) → ℝ → ℝ) (hLTilde_lin : ∀ θ x, LTilde (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * LTilde (barycentricBasis N j) x)
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u g : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (hpde : ∀ i : Fin (N + 1), L.apply u (cglNode N i) = g (cglNode N i))
    (hPosDef : ((pdeCollocationMatrix N LTilde)ᵀ * pdeCollocationMatrix N LTilde).PosDef)
    {R_max : ℝ} (hR_nn : 0 ≤ R_max) (hR : ∀ i : Fin (N + 1),
      |LTilde (fun y ↦ (chebyshevCGLInterpolant N u).eval y) (cglNode N i) -
        L.apply u (cglNode N i)| ≤ R_max) (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let ATilde := pdeCollocationMatrix N LTilde; let bTilde := collocationRHS N g
    let θHat := ATilde⁻¹ *ᵥ bTilde; let η := (N + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
    let θt := leastSquaresGD (N + 1) ATilde bTilde η 0 t
    |u x - barycentricEval N θt x| ≤ 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1) +
      lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) * R_max +
      lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
  intro ATilde bTilde θHat η θt
  let θStar : Fin (N + 1) → ℝ := fun j ↦ u (cglNode N j)
  let uStar : ℝ → ℝ := fun y ↦ (chebyshevCGLInterpolant N u).eval y
  have huStar_eq : uStar = barycentricEval N θStar :=
    funext fun y ↦ (barycentricEval_cglNode_eq_chebyshevCGLInterpolant N u y).symm
  have hbsub : ∀ f₁ f₂ : Fin (N + 1) → ℝ,
      barycentricEval N f₁ x - barycentricEval N f₂ x = barycentricEval N (f₁ - f₂) x :=
    fun f₁ f₂ ↦ by
      rw [show f₁ - f₂ = f₁ + fun j ↦ (-1 : ℝ) * f₂ j from funext fun _ ↦ by
        simp only [Pi.sub_apply, Pi.add_apply]; ring, barycentricEval_add,
        barycentricEval_const_mul]; ring
  have hexpr : |u x - uStar x| ≤ 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1) :=
    chebyshevCGLInterpolant_sub_norm_le hρ hF_diff hF_real hF_bound
      (fun y hy ↦ hu y (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨y, hy, rfl⟩)) hN hx
  obtain ⟨hsol, hnormEq⟩ := mulVec_nonsing_inv_eq hPosDef bTilde
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det ATilde).mp (isUnit_of_posDef_transpose_mul_self hPosDef)
  have hres : ATilde *ᵥ (θStar - θHat) = fun i ↦
      LTilde uStar (cglNode N i) - L.apply u (cglNode N i) := funext fun i ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hsol]; dsimp only [bTilde]
    rw [collocationRHS_apply, ← hpde i, huStar_eq,
      pdeCollocationMatrix_mulVec_eval N LTilde hLTilde_lin θStar i]
  have hleb_nn : 0 ≤ lebesgueConstant N := (zero_le_one).trans (one_le_lebesgueConstant hN)
  have hθ_bias : ‖WithLp.toLp 2 (θStar - θHat)‖ ≤
      ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) * R_max := by
    rw [show θStar - θHat = ATilde⁻¹ *ᵥ (ATilde *ᵥ (θStar - θHat)) by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ATilde hdet, Matrix.one_mulVec]]
    exact (ATilde⁻¹.l2_opNorm_mulVec (WithLp.toLp 2 (ATilde *ᵥ (θStar - θHat)))).trans
      ((mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_mul_sup (ATilde *ᵥ (θStar - θHat)) hR_nn
        fun i ↦ by rw [hres]; exact hR i) (norm_nonneg _)).trans_eq (by push_cast; ring))
  have hbias : |uStar x - barycentricEval N θHat x| ≤
      lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) * R_max := by
    rw [huStar_eq, hbsub]; exact (abs_barycentricEval_le_lebesgueConstant_mul_norm N _ hx).trans
      ((mul_le_mul_of_nonneg_left hθ_bias hleb_nn).trans_eq (by ring))
  have hgd := leastSquaresGD_norm_sub_le_optimal (m := N + 1) (p := N + 1) (by omega) (by omega)
    ATilde hPosDef bTilde 0 θHat hnormEq t
  have hopt_θ : ‖WithLp.toLp 2 (θHat - θt)‖ ≤
      ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
    rw [show WithLp.toLp 2 (θHat - θt) = -WithLp.toLp 2 (θt - θHat) from by ext j; simp, norm_neg]
    have hgd_le : ‖WithLp.toLp 2 (θt - θHat)‖ ≤ Real.exp (-(t : ℝ) / pdeCondSq ATilde) *
        ‖WithLp.toLp 2 ((0 : Fin (N + 1) → ℝ) - θHat)‖ := by
      simpa only [θt, η, pdeCondSq_def, Nat.cast_add, Nat.cast_one] using hgd.1.trans hgd.2
    exact hgd_le.trans_eq (by
      rw [show WithLp.toLp 2 ((0 : Fin (N + 1) → ℝ) - θHat) = -WithLp.toLp 2 θHat from by
        ext j; simp, norm_neg, mul_comm])
  have hopt : |barycentricEval N θHat x - barycentricEval N θt x| ≤
      lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
    rw [hbsub]; exact (abs_barycentricEval_le_lebesgueConstant_mul_norm N _ hx).trans
      ((mul_le_mul_of_nonneg_left hopt_θ hleb_nn).trans_eq (by ring))
  have h1 := abs_add_le (u x - uStar x) (uStar x - barycentricEval N θHat x)
  have h2 := abs_add_le (u x - barycentricEval N θHat x)
    (barycentricEval N θHat x - barycentricEval N θt x)
  rw [sub_add_sub_cancel] at h1 h2; linarith

/-- `O(N^(2d) ρ^(-N))` derivative-interpolation error bound `|L u x - L u* x|` (Erratum 4),
expressed directly in terms of `L.coeffSup`. -/
noncomputable def pdeDerivInterpBound {d : ℕ} (L : LinearDiffOp d) (N : ℕ) (ρ M_u : ℝ) : ℝ :=
  L.coeffSup 0 * (4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1)) +
    ∑ α : Fin (d + 1), if (α : ℕ) = 0 then 0 else
      L.coeffSup α * (4 ^ ((α : ℕ) + 1) * ((2 * (α : ℕ)).factorial : ℝ) * M_u *
        (N : ℝ) ^ (2 * (α : ℕ)) * ρ ^ (2 * (α : ℕ)) * ρ ^ (-(N : ℤ)) /
        (ρ - 1) ^ (2 * (α : ℕ) + 1))

/-- Definitional formula for `pdeDerivInterpBound`. -/
theorem pdeDerivInterpBound_def {d : ℕ} (L : LinearDiffOp d) (N : ℕ) (ρ M_u : ℝ) :
    pdeDerivInterpBound L N ρ M_u = L.coeffSup 0 * (4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1)) +
      ∑ α : Fin (d + 1), if (α : ℕ) = 0 then 0 else
        L.coeffSup α * (4 ^ ((α : ℕ) + 1) * ((2 * (α : ℕ)).factorial : ℝ) * M_u *
          (N : ℝ) ^ (2 * (α : ℕ)) * ρ ^ (2 * (α : ℕ)) * ρ ^ (-(N : ℤ)) /
          (ρ - 1) ^ (2 * (α : ℕ) + 1)) := rfl

private lemma abs_apply_sub_chebyshevCGLInterpolant_le {d N : ℕ} (hN : 1 ≤ N)
    (L : LinearDiffOp d) (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |L.apply u x - L.apply (fun y ↦ (chebyshevCGLInterpolant N u).eval y) x| ≤
      pdeDerivInterpBound L N ρ M_u := by
  rw [LinearDiffOp.apply_def, LinearDiffOp.apply_def, ← Finset.sum_sub_distrib,
    pdeDerivInterpBound_def]
  have hterm : ∀ α : Fin (d + 1),
      |L.coeff α x * iteratedDeriv (α : ℕ) u x -
        L.coeff α x * iteratedDeriv (α : ℕ) (fun y ↦ (chebyshevCGLInterpolant N u).eval y) x| ≤
      (if α = 0 then L.coeffSup 0 * (4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1)) else 0) +
      (if (α : ℕ) = 0 then 0 else
        L.coeffSup α * (4 ^ ((α : ℕ) + 1) * ((2 * (α : ℕ)).factorial : ℝ) * M_u *
          (N : ℝ) ^ (2 * (α : ℕ)) * ρ ^ (2 * (α : ℕ)) * ρ ^ (-(N : ℤ)) /
          (ρ - 1) ^ (2 * (α : ℕ) + 1))) := fun α ↦ by
    rw [← mul_sub, abs_mul]; by_cases hα0 : (α : ℕ) = 0
    · obtain rfl : α = 0 := Fin.ext hα0
      simp only [↓reduceIte, add_zero, Fin.val_zero, iteratedDeriv_zero]
      exact mul_le_mul (L.abs_coeff_le_coeffSup hL_cont 0 hx)
        (chebyshevCGLInterpolant_sub_norm_le hρ hF_diff hF_real hF_bound
          (fun y hy ↦ hu y (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨y, hy, rfl⟩)) hN hx)
        (abs_nonneg _) (L.coeffSup_nonneg 0)
    · simp only [show α ≠ 0 from fun h ↦ hα0 (congrArg Fin.val h), hα0, ↓reduceIte, zero_add]
      exact mul_le_mul (L.abs_coeff_le_coeffSup hL_cont α hx)
        (iteratedDeriv_chebyshevCGLInterpolant_sub_norm_le hρ hF_diff hF_real hF_bound hu hN
          (Nat.one_le_iff_ne_zero.mpr hα0) hx) (abs_nonneg _) (L.coeffSup_nonneg α)
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ hterm α)).trans_eq
    (by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp)

/-- **Repaired Theorem D.8 (Notes 3–5)**: expressivity–bias–optimization decomposition
for CGL PDE collocation with continuous-coefficient `L` and linear homogeneous surrogate `LTilde`
continuous on the CGL basis. -/
theorem bwler_pde_formal_repaired {N d : ℕ} (hN : 1 ≤ N) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    (LTilde : (ℝ → ℝ) → ℝ → ℝ) (hLTilde_lin : ∀ θ x, LTilde (barycentricEval N θ) x =
      ∑ j : Fin (N + 1), θ j * LTilde (barycentricBasis N j) x)
    (hLTilde_smul : ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), LTilde (fun y ↦ c * f y) x = c * LTilde f x)
    (hLTilde_cont : ∀ j, ContinuousOn (LTilde (barycentricBasis N j)) (Set.Icc (-1 : ℝ) 1))
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u g : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (hpde : ∀ i : Fin (N + 1), L.apply u (cglNode N i) = g (cglNode N i))
    (hPosDef : ((pdeCollocationMatrix N LTilde)ᵀ * pdeCollocationMatrix N LTilde).PosDef)
    (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let ATilde := pdeCollocationMatrix N LTilde; let bTilde := collocationRHS N g
    let θHat := ATilde⁻¹ *ᵥ bTilde; let η := (N + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
    let θt := leastSquaresGD (N + 1) ATilde bTilde η 0 t
    let E₀ := 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1)
    |u x - barycentricEval N θt x| ≤
      E₀ + lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
        (pdeDerivInterpBound L N ρ M_u + opBias N L.apply LTilde * (M_u + E₀)) +
        lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
  have hBdd := opBiasSet_bddAbove_of_linearDiffOp N L hL_cont LTilde hLTilde_lin hLTilde_cont
  have hM_nn : 0 ≤ M_u :=
    (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  let E₀ : ℝ := 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1)
  have hE₀_nn : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have huStar_bnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |(chebyshevCGLInterpolant N u).eval y| ≤ M_u + E₀ := fun y hy ↦ by
    have huy : |u y| ≤ M_u := by
      rw [hu y (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨y, hy, rfl⟩)]
      exact (Complex.abs_re_le_norm _).trans
        (hF_bound _ (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨y, hy, rfl⟩))
    have htri := abs_add_le (u y) ((chebyshevCGLInterpolant N u).eval y - u y)
    rw [add_sub_cancel, abs_sub_comm] at htri
    linarith [chebyshevCGLInterpolant_sub_norm_le hρ hF_diff hF_real hF_bound
      (fun z hz ↦ hu z (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨z, hz, rfl⟩)) hN hy]
  have hderiv_nn : 0 ≤ pdeDerivInterpBound L N ρ M_u :=
    (abs_nonneg _).trans (abs_apply_sub_chebyshevCGLInterpolant_le hN L hL_cont hρ hF_diff hF_real
      hF_bound hu (x := 0) ⟨by norm_num, by norm_num⟩)
  refine bwler_pde_formal_nodal hN L LTilde hLTilde_lin hρ hF_diff hF_real hF_bound hu hpde
    hPosDef (add_nonneg hderiv_nn (mul_nonneg (opBias_nonneg N L.apply LTilde)
      (add_nonneg hM_nn hE₀_nn))) (fun i ↦ ?_) t hx
  have hi := cglNode_mem_Icc N i
  have h1 := abs_sub_le_opBias_mul N L.apply LTilde (fun c f y ↦ by
      simp only [LinearDiffOp.apply_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [iteratedDeriv_const_mul_field]; ring)
    hLTilde_smul hBdd (degree_chebyshevCGLInterpolant_le N u)
    (add_nonneg hM_nn hE₀_nn) huStar_bnd hi
  have h2 := abs_apply_sub_chebyshevCGLInterpolant_le hN L hL_cont hρ hF_diff hF_real
    hF_bound hu hi
  rw [abs_sub_comm] at h1; rw [abs_sub_comm (L.apply u (cglNode N i))] at h2
  have htri := abs_add_le (LTilde (fun y ↦ (chebyshevCGLInterpolant N u).eval y) (cglNode N i) -
      L.apply (fun y ↦ (chebyshevCGLInterpolant N u).eval y) (cglNode N i))
    (L.apply (fun y ↦ (chebyshevCGLInterpolant N u).eval y) (cglNode N i) -
      L.apply u (cglNode N i))
  rw [sub_add_sub_cancel] at htri; linarith

/-- Specialization of `bwler_pde_formal_repaired` to any nodal differentiation surrogate
`nodalDiffSurrogate N d L D`, automatically discharging basis linearity, scalar homogeneity, and
basis continuity from `hL_cont`. -/
theorem bwler_pde_formal_nodalSurrogate {N d : ℕ} (hN : 1 ≤ N) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    (D : Fin (d + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u g : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (hpde : ∀ i : Fin (N + 1), L.apply u (cglNode N i) = g (cglNode N i))
    (hPosDef :
      ((pdeCollocationMatrix N (nodalDiffSurrogate N d L D))ᵀ *
        pdeCollocationMatrix N (nodalDiffSurrogate N d L D)).PosDef)
    (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let LTilde := nodalDiffSurrogate N d L D
    let ATilde := pdeCollocationMatrix N LTilde; let bTilde := collocationRHS N g
    let θHat := ATilde⁻¹ *ᵥ bTilde; let η := (N + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
    let θt := leastSquaresGD (N + 1) ATilde bTilde η 0 t
    let E₀ := 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1)
    |u x - barycentricEval N θt x| ≤
      E₀ + lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
        (pdeDerivInterpBound L N ρ M_u + opBias N L.apply LTilde * (M_u + E₀)) +
        lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) :=
  bwler_pde_formal_repaired hN L hL_cont (nodalDiffSurrogate N d L D)
    (nodalDiffSurrogate_barycentricEval N d L D) (nodalDiffSurrogate_smul N d L D)
    (continuousOn_nodalDiffSurrogate_barycentricBasis N d L hL_cont D)
    hρ hF_diff hF_real hF_bound hu hpde hPosDef t hx

/-! ### 4. Fornberg Finite-Difference Stencils on CGL Grids, Corollary D.9, and Theorem 5.1 -/

private lemma iteratedDeriv_sub_const_pow (d r : ℕ) (x₀ : ℝ) :
    iteratedDeriv d (fun t : ℝ ↦ (t - x₀) ^ r) x₀ =
      if r = d then (d.factorial : ℝ) else 0 := by
  rw [show (fun t : ℝ ↦ (t - x₀) ^ r) = fun t ↦ (fun y : ℝ ↦ y ^ r) (t + -x₀) from
      funext fun t ↦ by simp [sub_eq_add_neg],
    congr_fun (iteratedDeriv_comp_add_const d (fun y : ℝ ↦ y ^ r) (-x₀)) x₀,
    add_neg_cancel, iteratedDeriv_pow]
  rcases Nat.lt_trichotomy r d with hlt | rfl | hgt
  · simp [hlt.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp [Nat.descFactorial_self]
  · simp [hgt.ne', zero_pow (by omega : r - d ≠ 0)]

/-- **Fornberg finite-difference Taylor truncation bound** on an injective `(d + k)`-point stencil
(`1 ≤ k`) within radius `h` of `y i₀` for `u` of class `C^(d + k)`. -/
theorem fornberg_taylor_error_bound {d k : ℕ} (hk : 1 ≤ k) {y : Fin (d + k) → ℝ}
    (hy_inj : Function.Injective y) (i₀ : Fin (d + k)) {u : ℝ → ℝ}
    (hu : ∀ j : Fin (d + k), ∀ t ∈ Set.uIcc (y i₀) (y j), ContDiffAt ℝ (d + k) u t)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ j : Fin (d + k), ∀ t ∈ Set.uIoo (y i₀) (y j), |iteratedDeriv (d + k) u t| ≤ M)
    {h : ℝ} (hh : ∀ j : Fin (d + k), |y j - y i₀| ≤ h) :
    |(NumericalAnalysis.fornbergDiffMatrix y d *ᵥ fun j ↦ u (y j)) i₀ -
        iteratedDeriv d u (y i₀)| ≤
      (∑ j : Fin (d + k), |NumericalAnalysis.fornbergDiffMatrix y d i₀ j|) *
        M * h ^ (d + k) / ((d + k).factorial : ℝ) := by
  let n : ℕ := d + k - 1; have hn1 : n + 1 = d + k := Nat.sub_add_cancel (by omega)
  let x₀ : ℝ := y i₀
  let T : ℝ[X] := ∑ r ∈ Finset.range (d + k),
    Polynomial.C ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ r
  have hT_deg : T.degree < Fintype.card (Fin (d + k)) := by
    rw [Fintype.card_fin]; refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (d + k))]; intro r hr
    exact (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
      (by rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one])).trans_lt
      (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hr)))
  have hT_eval : ∀ x : ℝ, T.eval x = taylorWithinEval u n Set.univ x₀ x := fun x ↦ by
    rw [taylor_within_apply, hn1]; simp only [T, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      iteratedDerivWithin_univ, smul_eq_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hT_deriv : (Polynomial.derivative^[d] T).eval x₀ = iteratedDeriv d u x₀ := by
    rw [← NumericalAnalysis.iteratedDeriv_polynomial_eval T d x₀,
      show (fun t : ℝ ↦ T.eval t) = ∑ r ∈ Finset.range (d + k), fun t : ℝ ↦
        ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x₀) * (t - x₀) ^ r from funext fun t ↦ by
      simp only [T, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Finset.sum_apply],
      iteratedDeriv_sum fun r _ ↦
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow r)).contDiffAt]
    have hterm : ∀ r ∈ Finset.range (d + k), iteratedDeriv d
        (fun t : ℝ ↦ ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x₀) * (t - x₀) ^ r) x₀ =
        if r = d then iteratedDeriv d u x₀ else 0 := fun r _ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_const_pow d r x₀]
      split_ifs with hrd
      · rw [hrd]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (by omega : d < d + k)]
  have hexact := NumericalAnalysis.fornbergDiffMatrix_mulVec_eval hy_inj d T hT_deg i₀
  rw [hT_deriv] at hexact
  rw [show y i₀ = x₀ from rfl, show (NumericalAnalysis.fornbergDiffMatrix y d *ᵥ
      fun j ↦ u (y j)) i₀ - iteratedDeriv d u x₀ = ∑ j : Fin (d + k),
        NumericalAnalysis.fornbergDiffMatrix y d i₀ j * (u (y j) - T.eval (y j)) by
    rw [← hexact, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  calc |∑ j : Fin (d + k),
        NumericalAnalysis.fornbergDiffMatrix y d i₀ j * (u (y j) - T.eval (y j))|
      ≤ ∑ j : Fin (d + k),
          |NumericalAnalysis.fornbergDiffMatrix y d i₀ j| * |u (y j) - T.eval (y j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin (d + k), |NumericalAnalysis.fornbergDiffMatrix y d i₀ j| *
          (M * h ^ (d + k) / ((d + k).factorial : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [hT_eval]
        have hu_j : ∀ t ∈ Set.uIcc x₀ (y j), ContDiffAt ℝ (n + 1 : ℕ) u t := by
          simpa [hn1] using hu j
        have hM_j : ∀ t ∈ Set.uIoo x₀ (y j), |iteratedDeriv (n + 1) u t| ≤ M := by
          simpa [hn1] using hM j
        have hrem := TauCeti.abs_sub_taylorWithinEval_le hu_j hM_j
        rw [hn1] at hrem; exact hrem.trans (by gcongr; exact hh j)
    _ = (∑ j : Fin (d + k), |NumericalAnalysis.fornbergDiffMatrix y d i₀ j|) *
          M * h ^ (d + k) / ((d + k).factorial : ℝ) := by rw [← Finset.sum_mul]; ring

/-- Second-order `O(h^2)` accuracy of the centered 3-point first-derivative stencil on `C^5`
functions. -/
theorem centeredFirstDeriv_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun h : ℝ ↦ NumericalAnalysis.oddAvgDiff h u x / h - iteratedDeriv 1 u x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have h35 : (fun h : ℝ ↦ h ^ 5) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) :=
    (Asymptotics.isLittleO_pow_pow (by decide : 3 < 5)).isBigO.mono nhdsWithin_le_nhds
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0)).mul
    ((((NumericalAnalysis.oddAvgDiff_taylor_isBigO hu x).mono nhdsWithin_le_nhds).trans h35).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[≠] 0)).const_mul_left
        ((1 / 6 : ℝ) * iteratedDeriv 3 u x)))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]; ring
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ 3 = h * h ^ 2 by ring]; field_simp [hh]

/-- Second-order `O(h^2)` accuracy of the centered 3-point second-derivative stencil on `C^6`
functions. -/
theorem centeredSecondDeriv_sub_deriv2_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h : ℝ ↦ NumericalAnalysis.evenCenteredDiff 1 h u x / h ^ 2 - iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have h46 : (fun h : ℝ ↦ h ^ 6) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) :=
    (Asymptotics.isLittleO_pow_pow (by decide : 4 < 6)).isBigO.mono nhdsWithin_le_nhds
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[≠] 0)).mul
    ((((NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO hu x).mono
      nhdsWithin_le_nhds).trans h46).add ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 4)
        (𝓝[≠] 0)).const_mul_left ((1 / 12 : ℝ) * iteratedDeriv 4 u x)))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]; ring
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]; field_simp [hh]

/-- Contiguous `m`-point local stencil on the `(N + 1)`-point CGL grid (`m ≤ N + 1`). -/
def cglLocalStencil (N m : ℕ) (hmN : m ≤ N + 1) (i : Fin (N + 1)) (r : Fin m) : Fin (N + 1) :=
  ⟨min (i : ℕ) (N + 1 - m) + (r : ℕ), by have hr := r.isLt; omega⟩

/-- Definitional formula for `cglLocalStencil`. -/
theorem cglLocalStencil_def (N m : ℕ) (hmN : m ≤ N + 1) (i : Fin (N + 1)) (r : Fin m) :
    cglLocalStencil N m hmN i r =
      ⟨min (i : ℕ) (N + 1 - m) + (r : ℕ), by have hr := r.isLt; omega⟩ := rfl

/-- Injectivity of `cglLocalStencil N m hmN i`. -/
theorem injective_cglLocalStencil (N m : ℕ) (hmN : m ≤ N + 1) (i : Fin (N + 1)) :
    Function.Injective (cglLocalStencil N m hmN i) := fun _ _ hrs ↦ Fin.ext (by
  have hval := congrArg Fin.val hrs; dsimp [cglLocalStencil] at hval; omega)

/-- Local stencil index corresponding to the global CGL node `i`. -/
def cglLocalCenter (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N + 1) (i : Fin (N + 1)) : Fin m :=
  ⟨(i : ℕ) - min (i : ℕ) (N + 1 - m), by have hi := i.isLt; omega⟩

/-- The local center index maps back to the global CGL node `i`. -/
@[simp] theorem cglLocalStencil_center (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N + 1)
    (i : Fin (N + 1)) : cglLocalStencil N m hmN i (cglLocalCenter N m hm hmN i) = i :=
  Fin.ext (by dsimp [cglLocalStencil, cglLocalCenter]; omega)

/-- Diameter bound `|cglNode N (cglLocalStencil N m hmN i r) - cglNode N i| ≤ (m - 1) * π / N`. -/
theorem abs_cglNode_cglLocalStencil_sub_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hmN : m ≤ N + 1) (i : Fin (N + 1)) (r : Fin m) :
    |cglNode N (cglLocalStencil N m hmN i r) - cglNode N i| ≤
      ((m - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlip := Real.lipschitzWith_cos.dist_le_mul
    (((cglLocalStencil N m hmN i r : ℕ) : ℝ) * Real.pi / (N : ℝ)) ((i : ℝ) * Real.pi / (N : ℝ))
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← cglNode_def] at hlip
  refine hlip.trans ?_
  have hidxZ : |((cglLocalStencil N m hmN i r : ℕ) : ℤ) - (i : ℤ)| ≤ (m - 1 : ℕ) := by
    dsimp [cglLocalStencil]; have hr := r.isLt; have hi := i.isLt
    rw [abs_le]; constructor <;> omega
  have hidx : |((cglLocalStencil N m hmN i r : ℕ) : ℝ) - (i : ℝ)| ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hidxZ
  rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hN_pos]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hidx Real.pi_pos.le) hN_pos.le

/-- Global `(N + 1) × (N + 1)` differentiation matrix built from local Fornberg FD stencils. -/
noncomputable def localFornbergMatrix (N α m : ℕ)
    (stencil : Fin (N + 1) → Fin m → Fin (N + 1)) (center : Fin (N + 1) → Fin m) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ ∑ r : Fin m, if stencil i r = j then
    NumericalAnalysis.fornbergDiffMatrix (cglNode N ∘ stencil i) α (center i) r else 0

/-- Definitional formula for `localFornbergMatrix`. -/
theorem localFornbergMatrix_def (N α m : ℕ)
    (stencil : Fin (N + 1) → Fin m → Fin (N + 1)) (center : Fin (N + 1) → Fin m) :
    localFornbergMatrix N α m stencil center = Matrix.of fun i j ↦
      ∑ r : Fin m, if stencil i r = j then
        NumericalAnalysis.fornbergDiffMatrix (cglNode N ∘ stencil i) α (center i) r else 0 := rfl

/-- Matrix-vector action of `localFornbergMatrix` as local Fornberg evaluation at `center i`. -/
@[simp] theorem localFornbergMatrix_mulVec (N α m : ℕ)
    (stencil : Fin (N + 1) → Fin m → Fin (N + 1)) (center : Fin (N + 1) → Fin m)
    (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (localFornbergMatrix N α m stencil center *ᵥ v) i =
      (NumericalAnalysis.fornbergDiffMatrix (cglNode N ∘ stencil i) α *ᵥ
        (fun r ↦ v (stencil i r))) (center i) := by
  simp only [Matrix.mulVec, dotProduct, localFornbergMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single (stencil i r) (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [mul_comm]

/-- Global `(N + 1) × (N + 1)` Fornberg finite-difference matrix of order `k` (`1 ≤ k`,
`d + k ≤ N + 1`) for the `α`-th derivative on the CGL grid. -/
noncomputable def cglFornbergMatrix (N d k : ℕ) (hk : 1 ≤ k) (hdk : d + k ≤ N + 1)
    (α : Fin (d + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  localFornbergMatrix N (α : ℕ) ((α : ℕ) + k)
    (cglLocalStencil N ((α : ℕ) + k) (by omega))
    (cglLocalCenter N ((α : ℕ) + k) (by omega) (by omega))

/-- Definitional formula for `cglFornbergMatrix`. -/
theorem cglFornbergMatrix_def (N d k : ℕ) (hk : 1 ≤ k) (hdk : d + k ≤ N + 1)
    (α : Fin (d + 1)) : cglFornbergMatrix N d k hk hdk α =
      localFornbergMatrix N (α : ℕ) ((α : ℕ) + k)
        (cglLocalStencil N ((α : ℕ) + k) (by omega))
        (cglLocalCenter N ((α : ℕ) + k) (by omega) (by omega)) := rfl

/-- Order-`k` local Fornberg finite-difference surrogate for `L` on the `(N + 1)`-point CGL grid. -/
noncomputable def cglFornbergSurrogate (N d k : ℕ) (hk : 1 ≤ k) (hdk : d + k ≤ N + 1)
    (L : LinearDiffOp d) : (ℝ → ℝ) → ℝ → ℝ :=
  nodalDiffSurrogate N d L (cglFornbergMatrix N d k hk hdk)

/-- Definitional formula for `cglFornbergSurrogate`. -/
theorem cglFornbergSurrogate_def (N d k : ℕ) (hk : 1 ≤ k) (hdk : d + k ≤ N + 1)
    (L : LinearDiffOp d) :
    cglFornbergSurrogate N d k hk hdk L =
      nodalDiffSurrogate N d L (cglFornbergMatrix N d k hk hdk) := rfl

private lemma cglFornbergMatrix_zero_mulVec {N d k : ℕ} (hk : 1 ≤ k) (hdk : d + k ≤ N + 1)
    (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (cglFornbergMatrix N d k hk hdk 0 *ᵥ v) i = v i := by
  have hmN : ((0 : Fin (d + 1)) : ℕ) + k ≤ N + 1 := by simp; omega
  rw [cglFornbergMatrix_def, localFornbergMatrix_mulVec]
  have hforn := NumericalAnalysis.fornbergDiffMatrix_zero
    ((injective_cglNode N).comp (injective_cglLocalStencil N _ hmN i))
  change (NumericalAnalysis.fornbergDiffMatrix
    (cglNode N ∘ cglLocalStencil N (((0 : Fin (d + 1)) : ℕ) + k) hmN i) 0 *ᵥ
      fun r ↦ v (cglLocalStencil N (((0 : Fin (d + 1)) : ℕ) + k) hmN i r))
    (cglLocalCenter N (((0 : Fin (d + 1)) : ℕ) + k) (by omega) hmN i) = v i
  rw [hforn, Matrix.one_mulVec, cglLocalStencil_center]

/-- Local stencil mesh-ratio constant `((m - 1) * (π / 2) * (2 * m + 1))` on the CGL grid. -/
noncomputable def cglMeshRatioConst (m : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) * (Real.pi / 2) * (2 * (m : ℝ) + 1)

/-- Definitional formula for `cglMeshRatioConst`. -/
theorem cglMeshRatioConst_def (m : ℕ) :
    cglMeshRatioConst m = ((m - 1 : ℕ) : ℝ) * (Real.pi / 2) * (2 * (m : ℝ) + 1) := rfl

private lemma sin_nat_div_two_N_bounds {N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ 2 * N) :
    let M : ℕ := min K (2 * N - K)
    (M : ℝ) / (N : ℝ) ≤ Real.sin ((K : ℝ) * Real.pi / (2 * (N : ℝ))) ∧
      Real.sin ((K : ℝ) * Real.pi / (2 * (N : ℝ))) ≤
        (M : ℝ) * Real.pi / (2 * (N : ℝ)) := by
  intro M
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM_le_N : M ≤ N := by dsimp [M]; omega
  have hsin_eq : Real.sin ((K : ℝ) * Real.pi / (2 * (N : ℝ))) =
      Real.sin ((M : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    by_cases hle : K ≤ 2 * N - K
    · rw [show M = K from min_eq_left hle]
    · rw [show M = 2 * N - K from min_eq_right (le_of_not_ge hle), Nat.cast_sub hK]
      have hang : (((2 * N : ℕ) : ℝ) - (K : ℝ)) * Real.pi / (2 * (N : ℝ)) =
          Real.pi - (K : ℝ) * Real.pi / (2 * (N : ℝ)) := by push_cast; field_simp [hN_pos.ne']
      rw [hang, Real.sin_pi_sub]
  rw [hsin_eq]
  have hθ_nn : 0 ≤ (M : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
  have hθ_le : (M : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    have hMN : (M : ℝ) ≤ N := Nat.cast_le.mpr hM_le_N
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  refine ⟨?_, Real.sin_le hθ_nn⟩
  exact (le_of_eq (by field_simp [Real.pi_ne_zero, hN_pos.ne'])).trans (Real.mul_le_sin hθ_nn hθ_le)

private lemma cos_nat_div_sub_cos_nat_div {N a b : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) :
    Real.cos ((a : ℝ) * Real.pi / (N : ℝ)) - Real.cos ((b : ℝ) * Real.pi / (N : ℝ)) =
      2 * Real.sin (((a + b : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) *
        Real.sin (((b - a : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.cos_sub_cos, show ((a : ℝ) * Real.pi / (N : ℝ) + (b : ℝ) * Real.pi / (N : ℝ)) / 2 =
      ((a + b : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) by push_cast; field_simp [hN_ne],
    show ((a : ℝ) * Real.pi / (N : ℝ) - (b : ℝ) * Real.pi / (N : ℝ)) / 2 =
      -(((b - a : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) by
        rw [Nat.cast_sub hab]; field_simp [hN_ne]; ring,
    Real.sin_neg]
  ring

private lemma cglLocalStencil_mesh_step {N m s j r : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    (hs : s + m ≤ N + 1) (hjr : j < r) (hr : r < m) :
    Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) -
      Real.cos (((s + (m - 1) : ℕ) : ℝ) * Real.pi / (N : ℝ)) ≤
      cglMeshRatioConst m *
        (Real.cos (((s + j : ℕ) : ℝ) * Real.pi / (N : ℝ)) -
          Real.cos (((s + r : ℕ) : ℝ) * Real.pi / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs1 : s ≤ s + (m - 1) := Nat.le_add_right s (m - 1)
  have hs2 : s + j ≤ s + r := Nat.add_le_add_left hjr.le s
  have hhi_sin := cos_nat_div_sub_cos_nat_div hN hs1
  have hyjr_sin := cos_nat_div_sub_cos_nat_div hN hs2
  have hsum0 : s + (s + (m - 1)) = 2 * s + (m - 1) := by omega
  have hsub0 : s + (m - 1) - s = m - 1 := by omega
  have hsum1 : s + j + (s + r) = 2 * s + j + r := by omega
  have hsub1 : s + r - (s + j) = r - j := by omega
  rw [hsum0, hsub0] at hhi_sin
  rw [hsum1, hsub1] at hyjr_sin
  set K₀ : ℕ := 2 * s + (m - 1)
  set K₁ : ℕ := 2 * s + j + r
  set M₀ : ℕ := min K₀ (2 * N - K₀)
  set M₁ : ℕ := min K₁ (2 * N - K₁)
  have hK₀_le : K₀ ≤ 2 * N := by omega
  have hK₁_le : K₁ ≤ 2 * N := by omega
  have hM₁_pos : 1 ≤ M₁ := by omega
  have hM₀_le_add : M₀ ≤ M₁ + (m - 2) := by omega
  obtain ⟨hb₀_lo, hb₀_hi⟩ := sin_nat_div_two_N_bounds hN hK₀_le
  obtain ⟨hb₁_lo, _⟩ := sin_nat_div_two_N_bounds hN hK₁_le
  obtain ⟨hd₀_lo, hd₀_hi⟩ := sin_nat_div_two_N_bounds hN (K := m - 1) (by omega)
  obtain ⟨hd₁_lo, _⟩ := sin_nat_div_two_N_bounds hN (K := r - j) (by omega)
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hM₀R : (M₀ : ℝ) ≤ ((m : ℝ) - 1) * (M₁ : ℝ) := by
    have hM₁R : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁_pos
    have hadd : (M₀ : ℝ) ≤ (M₁ : ℝ) + ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hM₀_le_add
    rw [Nat.cast_sub hm] at hadd; push_cast at hadd; nlinarith
  have hfac1 : Real.sin ((K₀ : ℝ) * Real.pi / (2 * (N : ℝ))) ≤
      (2 * (m : ℝ) + 1) * Real.sin ((K₁ : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    have hpi2 : Real.pi / 2 ≤ 2 := Real.pi_div_two_le_two
    calc Real.sin ((K₀ : ℝ) * Real.pi / (2 * (N : ℝ)))
        ≤ (M₀ : ℝ) * Real.pi / (2 * (N : ℝ)) := hb₀_hi
      _ ≤ (((m : ℝ) - 1) * (M₁ : ℝ)) * Real.pi / (2 * (N : ℝ)) := by gcongr
      _ = (((m : ℝ) - 1) * (Real.pi / 2)) * ((M₁ : ℝ) / (N : ℝ)) := by ring
      _ ≤ (2 * (m : ℝ) + 1) * ((M₁ : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (2 * (m : ℝ) + 1) * Real.sin ((K₁ : ℝ) * Real.pi / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hb₁_lo (by positivity)
  have hmin0 : min (m - 1) (2 * N - (m - 1)) = m - 1 := min_eq_left (by omega)
  have hmin1 : min (r - j) (2 * N - (r - j)) = r - j := min_eq_left (by omega)
  have hfac2 : Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) ≤
      ((m - 1 : ℕ) : ℝ) * (Real.pi / 2) *
        Real.sin (((r - j : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) := by
    have h1 : (1 : ℝ) ≤ ((r - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - j)
    calc Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)))
        ≤ ((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) := by simpa [hmin0] using hd₀_hi
      _ = ((m - 1 : ℕ) : ℝ) * (Real.pi / 2) * (1 / (N : ℝ)) := by ring
      _ ≤ ((m - 1 : ℕ) : ℝ) * (Real.pi / 2) * (((r - j : ℕ) : ℝ) / (N : ℝ)) := by gcongr
      _ ≤ ((m - 1 : ℕ) : ℝ) * (Real.pi / 2) *
            Real.sin (((r - j : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (by simpa [hmin1] using hd₁_lo) (by positivity)
  have hsin1_nn : 0 ≤ Real.sin ((K₁ : ℝ) * Real.pi / (2 * (N : ℝ))) :=
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hb₁_lo
  have hsin0_nn : 0 ≤ Real.sin (((m - 1 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ))) :=
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hd₀_lo
  rw [hhi_sin, hyjr_sin, cglMeshRatioConst_def]
  have hmul := mul_le_mul hfac1 hfac2 hsin0_nn (mul_nonneg (by positivity) hsin1_nn)
  nlinarith

private lemma cglLocalStencil_strictAnti {N m : ℕ} (hmN : m ≤ N + 1) (i : Fin (N + 1)) :
    StrictAnti (cglNode N ∘ cglLocalStencil N m hmN i) :=
  fun _ _ hab ↦ strictAnti_cglNode N (Fin.lt_def.mpr (by
    simp only [cglLocalStencil_def]; have := Fin.lt_def.mp hab; omega))

private lemma cglLocalStencil_diam_le {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N + 1)
    (i : Fin (N + 1)) :
    cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) -
      cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) ≤
      ((m - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
  have hN : 1 ≤ N := by omega
  let s : ℕ := min (i : ℕ) (N + 1 - m)
  have hpos : 0 < cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) -
      cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) :=
    sub_pos.mpr (cglLocalStencil_strictAnti hmN i (Fin.lt_def.mpr (by dsimp; omega)))
  have hlip := Real.lipschitzWith_cos.dist_le_mul
    ((s : ℝ) * Real.pi / (N : ℝ)) (((s + (m - 1) : ℕ) : ℝ) * Real.pi / (N : ℝ))
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  have hdiff : |(s : ℝ) * Real.pi / (N : ℝ) - ((s + (m - 1) : ℕ) : ℝ) * Real.pi / (N : ℝ)| =
      ((m - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
    rw [show (s : ℝ) * Real.pi / (N : ℝ) - ((s + (m - 1) : ℕ) : ℝ) * Real.pi / (N : ℝ) =
      -(((m - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) by push_cast; ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hy0 : cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) =
      Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) := by
    rw [cglNode_def, cglLocalStencil_def]; simp [s]
  have hyl : cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) =
      Real.cos (((s + (m - 1) : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
    rw [cglNode_def, cglLocalStencil_def]
  rw [← abs_of_pos hpos, hy0, hyl]
  exact hlip.trans_eq hdiff

private lemma cglLocalStencil_dist_le_diam {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N + 1)
    (i : Fin (N + 1)) (r c : Fin m) :
    |cglNode N (cglLocalStencil N m hmN i r) - cglNode N (cglLocalStencil N m hmN i c)| ≤
      cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) -
      cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) := by
  have hanti := cglLocalStencil_strictAnti hmN i
  have hr1 : cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) ≤
      cglNode N (cglLocalStencil N m hmN i r) :=
    hanti.antitone (Fin.le_def.mpr (by have := r.isLt; dsimp; omega))
  have hr2 : cglNode N (cglLocalStencil N m hmN i r) ≤
      cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) :=
    hanti.antitone (Fin.le_def.mpr (Nat.zero_le (r : ℕ)))
  have hc1 : cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) ≤
      cglNode N (cglLocalStencil N m hmN i c) :=
    hanti.antitone (Fin.le_def.mpr (by have := c.isLt; dsimp; omega))
  have hc2 : cglNode N (cglLocalStencil N m hmN i c) ≤
      cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) :=
    hanti.antitone (Fin.le_def.mpr (Nat.zero_le (c : ℕ)))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma cglLocalStencil_diam_le_meshRatio {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N + 1)
    (i : Fin (N + 1)) (j r : Fin m) (hjr : j ≠ r) :
    cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) -
      cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) ≤
      cglMeshRatioConst m *
        |cglNode N (cglLocalStencil N m hmN i j) - cglNode N (cglLocalStencil N m hmN i r)| := by
  have hN : 1 ≤ N := by omega
  have hanti := cglLocalStencil_strictAnti hmN i
  let s : ℕ := min (i : ℕ) (N + 1 - m)
  have hs : s + m ≤ N + 1 := by dsimp [s]; omega
  have hstep : ∀ {a b : Fin m}, a < b →
      cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) -
        cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) ≤
        cglMeshRatioConst m *
          (cglNode N (cglLocalStencil N m hmN i a) - cglNode N (cglLocalStencil N m hmN i b)) := by
    intro a b hab
    have hy0 : cglNode N (cglLocalStencil N m hmN i ⟨0, by omega⟩) =
        Real.cos ((s : ℝ) * Real.pi / (N : ℝ)) := by
      rw [cglNode_def, cglLocalStencil_def]; simp [s]
    have hyl : cglNode N (cglLocalStencil N m hmN i ⟨m - 1, by omega⟩) =
        Real.cos (((s + (m - 1) : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      rw [cglNode_def, cglLocalStencil_def]
    have hya : cglNode N (cglLocalStencil N m hmN i a) =
        Real.cos (((s + (a : ℕ) : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      rw [cglNode_def, cglLocalStencil_def]
    have hyb : cglNode N (cglLocalStencil N m hmN i b) =
        Real.cos (((s + (b : ℕ) : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      rw [cglNode_def, cglLocalStencil_def]
    rw [hy0, hyl, hya, hyb]
    exact cglLocalStencil_mesh_step hN hm hs hab b.isLt
  rcases lt_trichotomy j r with hjlt | rfl | hrlt
  · have hlt : cglNode N (cglLocalStencil N m hmN i r) <
        cglNode N (cglLocalStencil N m hmN i j) := hanti hjlt
    rw [abs_of_pos (sub_pos.mpr hlt)]; exact hstep hjlt
  · exact absurd rfl hjr
  · have hlt : cglNode N (cglLocalStencil N m hmN i j) <
        cglNode N (cglLocalStencil N m hmN i r) := hanti hrlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]; exact hstep hrlt

/-- **Unconditional CGL local stencil spacing and mesh-ratio bounds**: for `2 ≤ m` and
`m ≤ N + 1`, the stencil diameter `h_i = y 0 - y (m - 1)` satisfies `0 < h_i`,
`h_i ≤ (m - 1) * π / N`, `|y r - y c| ≤ h_i`, and `h_i ≤ cglMeshRatioConst m * |y j - y r|`
for all distinct `j ≠ r`. -/
theorem cglLocalStencil_spacing_and_mesh_ratio {N m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N + 1)
    (i : Fin (N + 1)) :
    let y : Fin m → ℝ := cglNode N ∘ cglLocalStencil N m hmN i
    let h_i : ℝ := y ⟨0, by omega⟩ - y ⟨m - 1, by omega⟩
    0 < h_i ∧ h_i ≤ ((m - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) ∧
      (∀ r c : Fin m, |y r - y c| ≤ h_i) ∧
      (∀ j r : Fin m, j ≠ r → h_i ≤ cglMeshRatioConst m * |y j - y r|) :=
  ⟨sub_pos.mpr (cglLocalStencil_strictAnti hmN i (Fin.lt_def.mpr (by dsimp; omega))),
    cglLocalStencil_diam_le hm hmN i,
    cglLocalStencil_dist_le_diam hm hmN i,
    cglLocalStencil_diam_le_meshRatio hm hmN i⟩

private lemma coeff_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    {h : ℝ} (hh_nn : 0 ≤ h) (hz : ∀ r ∈ s, |z r| ≤ h) :
    (∀ l > s.card, (∏ r ∈ s, (Polynomial.X - Polynomial.C (z r))).coeff l = 0) ∧
      (∀ l ≤ s.card, |(∏ r ∈ s, (Polynomial.X - Polynomial.C (z r))).coeff l| ≤
        (2 : ℝ) ^ s.card * h ^ (s.card - l)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Finset.prod_empty, Nat.le_zero]
    refine ⟨fun l hl ↦ by simp [Polynomial.coeff_one, show l ≠ 0 by omega], ?_⟩
    rintro _ rfl; simp
  | @insert a s ha ih =>
    have hza : |z a| ≤ h := hz a (Finset.mem_insert_self a s)
    obtain ⟨ih_gt, ih_le⟩ := ih (fun r hr ↦ hz r (Finset.mem_insert_of_mem hr))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    set Q : ℝ[X] := ∏ r ∈ s, (Polynomial.X - Polynomial.C (z r))
    have hmul_eq : (Polynomial.X - Polynomial.C (z a)) * Q =
        Polynomial.X * Q - Polynomial.C (z a) * Q := sub_mul _ _ _
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        ih_gt l' (by omega), ih_gt (l' + 1) (by omega)]; ring
    · rcases l with _ | l'
      · rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
          zero_sub, abs_neg, abs_mul, Nat.sub_zero, pow_succ (2 : ℝ) s.card, pow_succ' h s.card]
        calc |z a| * |Q.coeff 0|
            ≤ h * ((2 : ℝ) ^ s.card * h ^ s.card) :=
              mul_le_mul hza (by simpa using ih_le 0 (Nat.zero_le _)) (abs_nonneg _) hh_nn
          _ = (2 : ℝ) ^ s.card * (h * h ^ s.card) := by ring
          _ ≤ ((2 : ℝ) ^ s.card * 2) * (h * h ^ s.card) :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (pow_nonneg zero_le_two s.card) one_le_two)
                (by positivity)
      · rw [hmul_eq, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hl) with rfl | hlt
        · rw [ih_gt (s.card + 1) (by omega), mul_zero, sub_zero, Nat.sub_self, pow_zero, mul_one,
            pow_succ]
          have hle := ih_le s.card le_rfl
          simp only [Nat.sub_self, pow_zero, mul_one] at hle
          linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s.card]
        · have hsub : s.card - l' = (s.card - (l' + 1)) + 1 := by omega
          calc |Q.coeff l' - z a * Q.coeff (l' + 1)|
              ≤ |Q.coeff l'| + |z a| * |Q.coeff (l' + 1)| :=
                (abs_sub _ _).trans_eq (by rw [abs_mul])
            _ ≤ (2 : ℝ) ^ s.card * h ^ (s.card - l') +
                  h * ((2 : ℝ) ^ s.card * h ^ (s.card - (l' + 1))) :=
                add_le_add (ih_le l' hlt.le) (mul_le_mul hza (ih_le (l' + 1) (by omega))
                  (abs_nonneg _) hh_nn)
            _ = (2 : ℝ) ^ (s.card + 1) * h ^ (s.card + 1 - (l' + 1)) := by
                rw [Nat.succ_sub_succ, hsub, pow_succ h, pow_succ (2 : ℝ)]; ring

/-- Explicit `(α, k)`-only stability bound for `(∑ r, |fornbergDiffMatrix y α c r|) * h_i ^ α`
on the `(α + k)`-point local CGL stencil. -/
noncomputable def cglFornbergWeightBound (α k : ℕ) : ℝ :=
  if α = 0 then 1
  else ((α + k : ℕ) : ℝ) * (α.factorial : ℝ) * (2 * cglMeshRatioConst (α + k)) ^ (α + k - 1)

/-- Definitional formula for `cglFornbergWeightBound`. -/
theorem cglFornbergWeightBound_def (α k : ℕ) :
    cglFornbergWeightBound α k = if α = 0 then 1
      else ((α + k : ℕ) : ℝ) * (α.factorial : ℝ) *
        (2 * cglMeshRatioConst (α + k)) ^ (α + k - 1) := rfl

/-- Nonnegativity of `cglFornbergWeightBound α k`. -/
theorem cglFornbergWeightBound_nonneg (α k : ℕ) : 0 ≤ cglFornbergWeightBound α k := by
  rw [cglFornbergWeightBound_def]; split_ifs
  · positivity
  · have hmr : 0 ≤ cglMeshRatioConst (α + k) := by rw [cglMeshRatioConst_def]; positivity
    positivity

/-- **Unconditional Fornberg weight-sum stability on CGL local stencils**: for `1 ≤ α`, `1 ≤ k`,
and `α + k ≤ N + 1`, the `(α + k)`-point local CGL stencil satisfies
`(∑ r, |fornbergDiffMatrix y α c r|) * h_i ^ α ≤ cglFornbergWeightBound α k`. -/
theorem cglLocalStencil_fornberg_weight_bound {N α k : ℕ} (hα : 1 ≤ α) (hk : 1 ≤ k)
    (hαk : α + k ≤ N + 1) (i : Fin (N + 1)) :
    let m : ℕ := α + k
    let y : Fin m → ℝ := cglNode N ∘ cglLocalStencil N m hαk i
    let c : Fin m := cglLocalCenter N m (by omega) hαk i
    let h_i : ℝ := y ⟨0, by omega⟩ - y ⟨m - 1, by omega⟩
    (∑ r : Fin m, |NumericalAnalysis.fornbergDiffMatrix y α c r|) * h_i ^ α ≤
      cglFornbergWeightBound α k := by
  intro m y c h_i
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨hhi_pos, _, hrad, hmesh⟩ := cglLocalStencil_spacing_and_mesh_ratio hm hαk i
  have hhi_pos' : 0 < h_i := hhi_pos
  have hrad' : ∀ r c : Fin m, |y r - y c| ≤ h_i := hrad
  have hmesh' : ∀ j r : Fin m, j ≠ r → h_i ≤ cglMeshRatioConst m * |y j - y r| := hmesh
  have hy_inj : Function.Injective y :=
    (injective_cglNode N).comp (injective_cglLocalStencil N m hαk i)
  let y' : Fin m → ℝ := fun r ↦ y r + (-y c)
  have hshift := NumericalAnalysis.fornbergDiffMatrix_add_const hy_inj (-y c) α
  have hR_nn : 0 ≤ cglMeshRatioConst m := by rw [cglMeshRatioConst_def]; positivity
  have hentry : ∀ j : Fin m, |NumericalAnalysis.fornbergDiffMatrix y α c j| * h_i ^ α ≤
      (α.factorial : ℝ) * (2 * cglMeshRatioConst m) ^ (m - 1) := fun j ↦ by
    have hforn_eq : NumericalAnalysis.fornbergDiffMatrix y α c j =
        NumericalAnalysis.fornbergDiffMatrix y' α c j := hshift.symm ▸ rfl
    rw [hforn_eq, NumericalAnalysis.fornbergDiffMatrix_apply,
      show y' c = 0 from add_neg_cancel _,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
    let s : Finset (Fin m) := Finset.univ.erase j
    have hcard : s.card = m - 1 := by simp [s]
    have hbasis : Lagrange.basis Finset.univ y' j =
        Polynomial.C (∏ r ∈ s, (y' j - y' r)⁻¹) *
          ∏ r ∈ s, (Polynomial.X - Polynomial.C (y' r)) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, s, Finset.prod_mul_distrib, map_prod]
    rw [hbasis, Polynomial.coeff_C_mul, abs_mul, abs_mul, Nat.abs_cast]
    have hinv_le : |∏ r ∈ s, (y' j - y' r)⁻¹| ≤ (cglMeshRatioConst m * h_i⁻¹) ^ (m - 1) := by
      rw [Finset.abs_prod, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_
      have hr_ne : j ≠ r := (Finset.mem_erase.mp hr).1.symm
      have hyjr_eq : y' j - y' r = y j - y r := by dsimp [y']; ring
      have hyjr_pos : 0 < |y j - y r| := abs_pos.mpr (sub_ne_zero.mpr (hy_inj.ne hr_ne))
      rw [hyjr_eq, abs_inv]
      have hm_div : h_i * h_i⁻¹ ≤ (cglMeshRatioConst m * |y j - y r|) * h_i⁻¹ :=
        mul_le_mul_of_nonneg_right (hmesh' j r hr_ne) (inv_nonneg.mpr hhi_pos'.le)
      rw [mul_inv_cancel₀ hhi_pos'.ne'] at hm_div
      exact (inv_le_iff_one_le_mul₀ hyjr_pos).mpr (by linarith)
    have hcoeff_le : |(∏ r ∈ s, (Polynomial.X - Polynomial.C (y' r))).coeff α| ≤
        (2 : ℝ) ^ (m - 1) * h_i ^ (m - 1 - α) := by
      have hbd := (coeff_prod_X_sub_C_le s y' hhi_pos'.le
        (fun r _ ↦ by simpa [y', sub_eq_add_neg] using hrad' r c)).2 α
        (by rw [hcard]; dsimp [m]; omega)
      simpa [hcard] using hbd
    calc (α.factorial : ℝ) *
          (|∏ r ∈ s, (y' j - y' r)⁻¹| *
            |(∏ r ∈ s, (Polynomial.X - Polynomial.C (y' r))).coeff α|) * h_i ^ α
        ≤ (α.factorial : ℝ) * ((cglMeshRatioConst m * h_i⁻¹) ^ (m - 1) *
            ((2 : ℝ) ^ (m - 1) * h_i ^ (m - 1 - α))) * h_i ^ α := by gcongr
      _ = (α.factorial : ℝ) * (2 * cglMeshRatioConst m) ^ (m - 1) *
            ((h_i⁻¹) ^ (m - 1) * (h_i ^ (m - 1 - α) * h_i ^ α)) := by rw [mul_pow, mul_pow]; ring
      _ = (α.factorial : ℝ) * (2 * cglMeshRatioConst m) ^ (m - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by dsimp [m]; omega : α ≤ m - 1), ← mul_pow,
            inv_mul_cancel₀ hhi_pos'.ne', one_pow, mul_one]
  rw [Finset.sum_mul, cglFornbergWeightBound_def]
  simp only [show α ≠ 0 by omega, ↓reduceIte]
  exact (Finset.sum_le_sum fun j _ ↦ hentry j).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, m, mul_assoc])

/-- Explicit `N`-independent nodal truncation prefactor for `cglFornbergSurrogate` on an analytic
function bounded by `M_u` on `Complex.bernsteinEllipse ρ`. -/
noncomputable def cglFornbergTruncConst {d : ℕ} (L : LinearDiffOp d) (k : ℕ) (ρ M_u : ℝ) : ℝ :=
  ∑ α : Fin (d + 1), if (α : ℕ) = 0 then 0 else
    L.coeffSup α * cglFornbergWeightBound (α : ℕ) k *
      bernsteinIteratedDerivBound ((α : ℕ) + k) ρ M_u *
      ((((α : ℕ) + k - 1 : ℕ) : ℝ) * Real.pi) ^ k / (((α : ℕ) + k).factorial : ℝ)

/-- Definitional formula for `cglFornbergTruncConst`. -/
theorem cglFornbergTruncConst_def {d : ℕ} (L : LinearDiffOp d) (k : ℕ) (ρ M_u : ℝ) :
    cglFornbergTruncConst L k ρ M_u = ∑ α : Fin (d + 1), if (α : ℕ) = 0 then 0 else
      L.coeffSup α * cglFornbergWeightBound (α : ℕ) k *
        bernsteinIteratedDerivBound ((α : ℕ) + k) ρ M_u *
        ((((α : ℕ) + k - 1 : ℕ) : ℝ) * Real.pi) ^ k / (((α : ℕ) + k).factorial : ℝ) := rfl

/-- **Unconditional `O(N^(-k))` nodal truncation error for `cglFornbergSurrogate`** on any analytic
function `u` extending to `Complex.bernsteinEllipse ρ` (`1 < ρ`) with modulus at most `M_u`. -/
theorem abs_cglFornbergSurrogate_sub_apply_le {N d k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hdk : d + k ≤ N + 1) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (i : Fin (N + 1)) :
    |cglFornbergSurrogate N d k hk hdk L u (cglNode N i) - L.apply u (cglNode N i)| ≤
      cglFornbergTruncConst L k ρ M_u * (N : ℝ) ^ (-(k : ℤ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [cglFornbergSurrogate_def, nodalDiffSurrogate_node, LinearDiffOp.apply_def,
    ← Finset.sum_sub_distrib, cglFornbergTruncConst_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  by_cases hα0 : (α : ℕ) = 0
  · obtain rfl : α = 0 := Fin.ext hα0
    simp [cglFornbergMatrix_zero_mulVec]
  · have hα1 : 1 ≤ (α : ℕ) := Nat.one_le_iff_ne_zero.mpr hα0
    have hαk : (α : ℕ) + k ≤ N + 1 := by omega
    have hm2 : 2 ≤ (α : ℕ) + k := by omega
    simp only [hα0, ↓reduceIte]
    let m : ℕ := (α : ℕ) + k
    let stencil := cglLocalStencil N m hαk i
    let center := cglLocalCenter N m (by omega) hαk i
    let y : Fin m → ℝ := cglNode N ∘ stencil
    let h_i : ℝ := y ⟨0, by omega⟩ - y ⟨m - 1, by omega⟩
    obtain ⟨hhi_pos, hhi_le, hrad, _⟩ := cglLocalStencil_spacing_and_mesh_ratio hm2 hαk i
    have hw_le := cglLocalStencil_fornberg_weight_bound hα1 hk hαk i
    have hw_nn : 0 ≤ cglFornbergWeightBound (α : ℕ) k := cglFornbergWeightBound_nonneg _ _
    have hM_nn : 0 ≤ bernsteinIteratedDerivBound m ρ M_u :=
      (abs_nonneg _).trans (abs_iteratedDeriv_le_bernsteinIteratedDerivBound hρ hF_diff hF_real
        hF_bound hu m (x := 0) ⟨by norm_num, by norm_num⟩)
    have hforn := fornberg_taylor_error_bound (d := (α : ℕ)) (k := k) hk
      ((injective_cglNode N).comp (injective_cglLocalStencil N m hαk i)) center
      (fun r t ht ↦ contDiffAt_of_differentiableOn_bernsteinEllipse hρ hF_diff hu _
        (Set.uIcc_subset_Icc (cglNode_mem_Icc N _) (cglNode_mem_Icc N _) ht)) hM_nn
      (fun r t ht ↦ abs_iteratedDeriv_le_bernsteinIteratedDerivBound hρ hF_diff hF_real hF_bound
        hu m ⟨(le_min (cglNode_mem_Icc N _).1 (cglNode_mem_Icc N _).1).trans ht.1.le,
          ht.2.le.trans (max_le (cglNode_mem_Icc N _).2 (cglNode_mem_Icc N _).2)⟩)
      (fun r ↦ hrad r center)
    have hcenter_node : y center = cglNode N i := by
      simp [y, stencil, center, cglLocalStencil_center]
    rw [cglFornbergMatrix_def, localFornbergMatrix_mulVec, ← hcenter_node]
    have hpow_hk : h_i ^ k ≤ ((((m - 1 : ℕ) : ℝ) * Real.pi) / (N : ℝ)) ^ k :=
      pow_le_pow_left₀ hhi_pos.le hhi_le k
    have hforn_le : |(NumericalAnalysis.fornbergDiffMatrix y (α : ℕ) *ᵥ fun r ↦ u (y r)) center -
        iteratedDeriv (α : ℕ) u (y center)| ≤
        cglFornbergWeightBound (α : ℕ) k * bernsteinIteratedDerivBound m ρ M_u *
          ((((m - 1 : ℕ) : ℝ) * Real.pi) ^ k / (m.factorial : ℝ)) * (N : ℝ) ^ (-(k : ℤ)) := by
      refine hforn.trans ?_; rw [pow_add h_i (α : ℕ) k]
      calc (∑ r : Fin m, |NumericalAnalysis.fornbergDiffMatrix y (α : ℕ) center r|) *
            bernsteinIteratedDerivBound m ρ M_u * (h_i ^ (α : ℕ) * h_i ^ k) / (m.factorial : ℝ)
          = ((∑ r : Fin m, |NumericalAnalysis.fornbergDiffMatrix y (α : ℕ) center r|) *
              h_i ^ (α : ℕ)) * bernsteinIteratedDerivBound m ρ M_u * h_i ^ k /
              (m.factorial : ℝ) := by ring
        _ ≤ cglFornbergWeightBound (α : ℕ) k * bernsteinIteratedDerivBound m ρ M_u *
              ((((m - 1 : ℕ) : ℝ) * Real.pi) / (N : ℝ)) ^ k / (m.factorial : ℝ) := by gcongr
        _ = _ := by rw [div_pow, zpow_neg, zpow_natCast]; ring
    exact (mul_le_mul (L.abs_coeff_le_coeffSup hL_cont α (hcenter_node ▸ cglNode_mem_Icc N i))
      hforn_le (abs_nonneg _) (L.coeffSup_nonneg α)).trans_eq (by dsimp [m]; ring)

/-- **Repaired Corollary D.9 (Note 6)**: for an analytic solution `u` of `L u = g` on
`Complex.bernsteinEllipse ρ` (`1 < ρ`), the `k`-th order local Fornberg CGL surrogate
`cglFornbergSurrogate N d k hk hdk L` achieves `O(N^(-k))` nodal truncation error, yielding an
explicit, callback-free expressivity–bias–optimization error bound. -/
theorem cor_fd_pde_repaired {N d k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hdk : d + k ≤ N + 1)
    (L : LinearDiffOp d) (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u g : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (hpde : ∀ i : Fin (N + 1), L.apply u (cglNode N i) = g (cglNode N i))
    (hPosDef :
      ((pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L))ᵀ *
        pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L)).PosDef)
    (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let ATilde := pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L)
    let bTilde := collocationRHS N g; let θHat := ATilde⁻¹ *ᵥ bTilde
    let η := (N + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
    let θt := leastSquaresGD (N + 1) ATilde bTilde η 0 t
    |u x - barycentricEval N θt x| ≤ 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1) +
      lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
        (cglFornbergTruncConst L k ρ M_u * (N : ℝ) ^ (-(k : ℤ))) +
      lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
  have hCtr_nn : 0 ≤ cglFornbergTruncConst L k ρ M_u := by
    rw [cglFornbergTruncConst_def]; refine Finset.sum_nonneg fun α _ ↦ ?_
    split_ifs
    · exact le_rfl
    · have h1 := L.coeffSup_nonneg α
      have h2 := cglFornbergWeightBound_nonneg (α : ℕ) k
      have h3 : 0 ≤ bernsteinIteratedDerivBound ((α : ℕ) + k) ρ M_u :=
        (abs_nonneg _).trans (abs_iteratedDeriv_le_bernsteinIteratedDerivBound hρ hF_diff hF_real
          hF_bound hu ((α : ℕ) + k) (x := 0) ⟨by norm_num, by norm_num⟩)
      positivity
  refine bwler_pde_formal_nodal hN L (cglFornbergSurrogate N d k hk hdk L)
    (nodalDiffSurrogate_barycentricEval N d L (cglFornbergMatrix N d k hk hdk))
    hρ hF_diff hF_real hF_bound hu hpde hPosDef
    (R_max := cglFornbergTruncConst L k ρ M_u * (N : ℝ) ^ (-(k : ℤ)))
    (by positivity) (fun i ↦ ?_) t hx
  rw [cglFornbergSurrogate_def, nodalDiffSurrogate_chebyshevCGLInterpolant_node,
    ← cglFornbergSurrogate_def]
  exact abs_cglFornbergSurrogate_sub_apply_le hN hk hdk L hL_cont hρ hF_diff hF_real hF_bound hu i

/-- **Asymptotic precision–conditioning tradeoff (Theorem 5.1, inhomogeneous `L u = g`
form)** for the `k`-th order local Fornberg CGL surrogate `cglFornbergSurrogate`. -/
theorem bwler_pde_informal_inhomogeneous {d k : ℕ} (hk : 1 ≤ k) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u g : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (hpde : ∀ x ∈ Set.Icc (-1 : ℝ) 1, L.apply u x = g x) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ (N : ℕ), 1 ≤ N → ∀ (hdk : d + k ≤ N + 1),
        ((pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L))ᵀ *
          pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L)).PosDef →
        ∀ (t : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
        let ATilde := pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L)
        let bTilde := collocationRHS N g; let θHat := ATilde⁻¹ *ᵥ bTilde
        let η := (N + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
        let θt := leastSquaresGD (N + 1) ATilde bTilde η 0 t
        |u x - barycentricEval N θt x| ≤ C₁ * ρ ^ (-(N : ℤ)) +
          C₂ * (1 + Real.log (N : ℝ)) * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
            (N : ℝ) ^ (-(k : ℤ)) +
          C₃ * (1 + Real.log (N : ℝ)) * ‖WithLp.toLp 2 θHat‖ *
            Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
  let C_fd : ℝ := cglFornbergTruncConst L k ρ M_u
  let C₁ : ℝ := max (4 * M_u / (ρ - 1)) 1
  let L_log : ℝ := 2 * Real.pi + 6
  let C₂ : ℝ := max (L_log * C_fd) 1
  have hL_log : 3 ≤ L_log := by dsimp [L_log]; linarith [Real.pi_pos]
  have hC_fd_nn : 0 ≤ C_fd := by
    dsimp [C_fd]; rw [cglFornbergTruncConst_def]; refine Finset.sum_nonneg fun α _ ↦ ?_
    split_ifs
    · exact le_rfl
    · have h1 := L.coeffSup_nonneg α
      have h2 := cglFornbergWeightBound_nonneg (α : ℕ) k
      have h3 : 0 ≤ bernsteinIteratedDerivBound ((α : ℕ) + k) ρ M_u :=
        (abs_nonneg _).trans (abs_iteratedDeriv_le_bernsteinIteratedDerivBound hρ hF_diff hF_real
          hF_bound hu ((α : ℕ) + k) (x := 0) ⟨by norm_num, by norm_num⟩)
      positivity
  refine ⟨C₁, by positivity, C₂, by positivity, L_log, by linarith, ?_⟩
  intro N hN hdk hPosDef t x hx ATilde bTilde θHat η θt
  have hmain := cor_fd_pde_repaired hN hk hdk L hL_cont hρ hF_diff hF_real hF_bound hu
    (fun i ↦ hpde (cglNode N i) (cglNode_mem_Icc N i)) hPosDef t hx
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hleb_le : lebesgueConstant N ≤ L_log * (1 + Real.log (N : ℝ)) := by
    have hleb := lebesgueConstant_le_log hN
    dsimp [L_log] at hL_log ⊢
    nlinarith
  have h1 : 4 * M_u * ρ ^ (-(N : ℤ)) / (ρ - 1) ≤ C₁ * ρ ^ (-(N : ℤ)) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (zero_lt_one.trans hρ).le _)
  have h2 : lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
      (C_fd * (N : ℝ) ^ (-(k : ℤ))) ≤
      C₂ * (1 + Real.log (N : ℝ)) * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
        (N : ℝ) ^ (-(k : ℤ)) := by
    calc lebesgueConstant N * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
          (C_fd * (N : ℝ) ^ (-(k : ℤ)))
        ≤ (L_log * (1 + Real.log (N : ℝ))) * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
            (C_fd * (N : ℝ) ^ (-(k : ℤ))) := by gcongr
      _ = (L_log * C_fd) * (1 + Real.log (N : ℝ)) * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
            (N : ℝ) ^ (-(k : ℤ)) := by ring
      _ ≤ C₂ * (1 + Real.log (N : ℝ)) * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
            (N : ℝ) ^ (-(k : ℤ)) := by gcongr; exact le_max_left _ _
  have h3 : lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde) ≤
      L_log * (1 + Real.log (N : ℝ)) * ‖WithLp.toLp 2 θHat‖ *
        Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by
    calc lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / pdeCondSq ATilde)
        ≤ (L_log * (1 + Real.log (N : ℝ))) * ‖WithLp.toLp 2 θHat‖ *
            Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by gcongr
      _ = L_log * (1 + Real.log (N : ℝ)) * ‖WithLp.toLp 2 θHat‖ *
            Real.exp (-(t : ℝ) / pdeCondSq ATilde) := by ring
  exact hmain.trans (add_le_add (add_le_add h1 h2) h3)

/-- **Homogeneous specialization of Theorem 5.1 (`L u = 0`)** for the `k`-th order
local Fornberg CGL surrogate `cglFornbergSurrogate`. -/
theorem bwler_pde_informal {d k : ℕ} (hk : 1 ≤ k) (L : LinearDiffOp d)
    (hL_cont : ∀ α, ContinuousOn (L.coeff α) (Set.Icc (-1 : ℝ) 1))
    {ρ M_u : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_u) {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, (x : ℂ) ∈ Complex.bernsteinEllipse ρ → u x = (F (x : ℂ)).re)
    (hpde : ∀ x ∈ Set.Icc (-1 : ℝ) 1, L.apply u x = 0) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ (N : ℕ), 1 ≤ N → ∀ (hdk : d + k ≤ N + 1),
        ((pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L))ᵀ *
          pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L)).PosDef →
        ∀ (t : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
        let ATilde := pdeCollocationMatrix N (cglFornbergSurrogate N d k hk hdk L)
        let bTilde := collocationRHS N 0; let θHat := ATilde⁻¹ *ᵥ bTilde
        let η := (N + 1 : ℝ) / (2 * (ATildeᵀ * ATilde).lambdaMax)
        let θt := leastSquaresGD (N + 1) ATilde bTilde η 0 t
        |u x - barycentricEval N θt x| ≤ C₁ * ρ ^ (-(N : ℤ)) +
          C₂ * (1 + Real.log (N : ℝ)) * ‖ATilde⁻¹‖ * Real.sqrt (N + 1 : ℝ) *
            (N : ℝ) ^ (-(k : ℤ)) +
          C₃ * (1 + Real.log (N : ℝ)) * ‖WithLp.toLp 2 θHat‖ *
            Real.exp (-(t : ℝ) / pdeCondSq ATilde) :=
  bwler_pde_informal_inhomogeneous hk L hL_cont hρ hF_diff hF_real hF_bound hu hpde

end

end Papers.arxiv_2506_23024

