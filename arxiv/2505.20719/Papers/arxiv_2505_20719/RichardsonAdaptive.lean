module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Preconditioned Richardson Iteration and Locally Optimal Weight

Formalization of the preconditioned Richardson iteration, its spectral-radius convergence
characterization, and the locally optimal weight $\omega'_k$ with its 1-step GMRES / FGMRES
equivalences from Suzuki and Iwashita, *A Nested Krylov Method Using Half-Precision Arithmetic*
(`arXiv:2505.20719v1`).

## Main declarations

- `Papers.arxiv_2505_20719.precondRichardsonStep`,
  `Papers.arxiv_2505_20719.precondRichardsonSeq`,
  `Papers.arxiv_2505_20719.precondRichardsonLinStep`,
  `Papers.arxiv_2505_20719.precondRichardsonLinSeq`,
  `Papers.arxiv_2505_20719.precondRichardsonSeq_inv_eq_richardsonSmootherIter`,
  `Papers.arxiv_2505_20719.forall_tendsto_precondRichardsonSeq_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2505_20719.localOptimalWeight`,
  `Papers.arxiv_2505_20719.isLeast_norm_sub_localOptimalWeight`,
  `Papers.arxiv_2505_20719.precondRichardsonLinStep_localOptimalWeight_eq_gmresIterate`,
  `Papers.arxiv_2505_20719.fgmresUpdate_one_eq_precondRichardsonLinStep`,
  `Papers.arxiv_2505_20719.exists_isFlexibleArnoldi_one_eq_precondRichardsonLinStep`.

## Source correspondence

- `fxr.tex`, Section 4.3 (`fxr.tex:299-316`) and Section 6.1
  (`fxr.tex:643`): preconditioned Richardson iteration, `m_4 = 1` reduction, spectral-radius
  criterion, locally optimal weight $\omega'_k$, and GMRES(1) / FGMRES(1) equivalences.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2505_20719

/-! ### 1. Preconditioned Richardson Iteration -/

section PrecondRichardsonSeq

variable {I R : Type*} [Fintype I] [Ring R]

/-- One step $z \mapsto z + \omega M (v - A z)$ of the preconditioned Richardson iteration. -/
def precondRichardsonStep (A M : Matrix I I R) (ω : R) (v z : I → R) : I → R :=
  z + ω • (M *ᵥ (v - A *ᵥ z))

/-- Definitional expansion of `Papers.arxiv_2505_20719.precondRichardsonStep`. -/
theorem precondRichardsonStep_def (A M : Matrix I I R) (ω : R) (v z : I → R) :
    precondRichardsonStep A M ω v z = z + ω • (M *ᵥ (v - A *ᵥ z)) := rfl

@[simp, grind =]
theorem precondRichardsonStep_zero_omega (A M : Matrix I I R) (v z : I → R) :
    precondRichardsonStep A M 0 v z = z := by
  simp [precondRichardsonStep_def]

@[simp, grind =]
theorem precondRichardsonStep_zero_vec (A M : Matrix I I R) (ω : R) (v : I → R) :
    precondRichardsonStep A M ω v 0 = ω • (M *ᵥ v) := by
  simp [precondRichardsonStep_def]

/-- Non-stationary preconditioned Richardson sequence starting from `z₀` with scalar weights
`ω : ℕ → R`. -/
def precondRichardsonSeq (A M : Matrix I I R) (ω : ℕ → R) (v z₀ : I → R) : ℕ → I → R
  | 0 => z₀
  | k + 1 => precondRichardsonStep A M (ω k) v (precondRichardsonSeq A M ω v z₀ k)

@[simp, grind =]
theorem precondRichardsonSeq_zero (A M : Matrix I I R) (ω : ℕ → R) (v z₀ : I → R) :
    precondRichardsonSeq A M ω v z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem precondRichardsonSeq_succ (A M : Matrix I I R) (ω : ℕ → R) (v z₀ : I → R) (k : ℕ) :
    precondRichardsonSeq A M ω v z₀ (k + 1) =
      precondRichardsonStep A M (ω k) v (precondRichardsonSeq A M ω v z₀ k) := rfl

/-- Reduction at `m₄ = 1` with `z₀ = 0` and `ω ≡ 1`: one preconditioned Richardson step applies
`M` directly to `v`. -/
theorem precondRichardsonSeq_one_step (A M : Matrix I I R) (v : I → R) :
    precondRichardsonSeq A M (fun _ ↦ 1) v 0 1 = M *ᵥ v := by
  simp [precondRichardsonStep_def]

end PrecondRichardsonSeq

section PrecondRichardsonBridge

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- With `M = 1`, `precondRichardsonStep` specializes to `Matrix.richardsonStep`. -/
@[simp, grind =]
theorem precondRichardsonStep_one_left (A : Matrix I I R) (ω : R) (v z : I → R) :
    precondRichardsonStep A 1 ω v z = A.richardsonStep ω v z := by
  rw [precondRichardsonStep_def, Matrix.one_mulVec, Matrix.richardsonStep_def]

/-- Exact equivalence between `precondRichardsonSeq` starting at `0` with preconditioner `P⁻¹`
and `Matrix.richardsonSmootherIter`. -/
theorem precondRichardsonSeq_inv_eq_richardsonSmootherIter (A P : Matrix I I R) (ω : ℕ → R)
    (v : I → R) (k : ℕ) :
    precondRichardsonSeq A P⁻¹ ω v 0 k = Matrix.richardsonSmootherIter A P ω v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [precondRichardsonSeq_succ, precondRichardsonStep_def, ih,
      Matrix.richardsonSmootherIter_succ]

/-- When `P` is a unit with inverse `M` (`P * M = 1`), `precondRichardsonSeq A M ω v 0 k` agrees
with `Matrix.richardsonSmootherIter A P ω v k`. -/
theorem precondRichardsonSeq_eq_richardsonSmootherIter_of_mul_eq_one {A M P : Matrix I I R}
    (hP : IsUnit P) (hPM : P * M = 1) (ω : ℕ → R) (v : I → R) (k : ℕ) :
    precondRichardsonSeq A M ω v 0 k = Matrix.richardsonSmootherIter A P ω v k := by
  have hM : M = P⁻¹ := Matrix.inv_eq_right_inv hPM |>.symm
  have _ := hP
  rw [hM, precondRichardsonSeq_inv_eq_richardsonSmootherIter]

omit [DecidableEq I] in
/-- Residual recurrence for non-stationary preconditioned Richardson iteration:
$r_{k+1} = r_k - \omega_k A M r_k$. -/
theorem sub_mulVec_precondRichardsonSeq_succ (A M : Matrix I I R) (ω : ℕ → R) (v z₀ : I → R)
    (k : ℕ) :
    v - A *ᵥ precondRichardsonSeq A M ω v z₀ (k + 1) =
      (v - A *ᵥ precondRichardsonSeq A M ω v z₀ k) -
        ω k • (A *ᵥ (M *ᵥ (v - A *ᵥ precondRichardsonSeq A M ω v z₀ k))) := by
  rw [precondRichardsonSeq_succ, precondRichardsonStep_def, Matrix.mulVec_add,
    Matrix.mulVec_smul, sub_add_eq_sub_sub]

/-- Non-stationary polynomial product formula for the preconditioned Richardson residual:
$r_k = \bigl(\prod_{t=0}^{k-1} (1 - \omega_t X)\bigr)(A M) r_0$. -/
theorem sub_mulVec_precondRichardsonSeq_eq_aeval_prod (A M : Matrix I I R) (ω : ℕ → R)
    (v z₀ : I → R) (k : ℕ) :
    v - A *ᵥ precondRichardsonSeq A M ω v z₀ k =
      (Polynomial.aeval (A * M)
        (∏ t ∈ Finset.range k, (1 - Polynomial.C (ω t) * Polynomial.X))) *ᵥ (v - A *ᵥ z₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sub_mulVec_precondRichardsonSeq_succ, ih, Finset.prod_range_succ, mul_comm, map_mul,
      ← Matrix.mulVec_mulVec]
    have hlin : Polynomial.aeval (A * M) (1 - Polynomial.C (ω k) * Polynomial.X) =
        1 - ω k • (A * M) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hlin, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Stationary residual power identity:
$v - A z_k = (I - \omega A M)^k (v - A z_0)$. -/
theorem sub_mulVec_precondRichardsonSeq_const (A M : Matrix I I R) (ω : R) (v z₀ : I → R)
    (k : ℕ) :
    v - A *ᵥ precondRichardsonSeq A M (fun _ ↦ ω) v z₀ k =
      (1 - ω • (A * M)) ^ k *ᵥ (v - A *ᵥ z₀) := by
  rw [sub_mulVec_precondRichardsonSeq_eq_aeval_prod, Finset.prod_const, Finset.card_range, map_pow]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Stationary residual power identity starting at $z_0 = 0$ ($r_0 = v$, matching Algorithm 1):
$v - A z_k = (I - \omega A M)^k v$. -/
theorem sub_mulVec_precondRichardsonSeq_const_zero (A M : Matrix I I R) (ω : R) (v : I → R)
    (k : ℕ) :
    v - A *ᵥ precondRichardsonSeq A M (fun _ ↦ ω) v 0 k =
      (1 - ω • (A * M)) ^ k *ᵥ v := by
  simpa using sub_mulVec_precondRichardsonSeq_const A M ω v 0 k

/-- Non-stationary polynomial product formula for preconditioned Richardson error propagation when
$A z_\star = v$:
$z_\star - z_k = \bigl(\prod_{t=0}^{k-1} (1 - \omega_t X)\bigr)(M A)(z_\star - z_0)$. -/
theorem sub_precondRichardsonSeq_eq_aeval_prod (A M : Matrix I I R) (ω : ℕ → R) {v zStar : I → R}
    (hz : A *ᵥ zStar = v) (z₀ : I → R) (k : ℕ) :
    zStar - precondRichardsonSeq A M ω v z₀ k =
      (Polynomial.aeval (M * A)
        (∏ t ∈ Finset.range k, (1 - Polynomial.C (ω t) * Polynomial.X))) *ᵥ (zStar - z₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [precondRichardsonSeq_succ, precondRichardsonStep_def]
    have hres : v - A *ᵥ precondRichardsonSeq A M ω v z₀ k =
        A *ᵥ (zStar - precondRichardsonSeq A M ω v z₀ k) := by
      rw [← hz, Matrix.mulVec_sub]
    rw [hres, sub_add_eq_sub_sub, ih, Finset.prod_range_succ, mul_comm, map_mul,
      ← Matrix.mulVec_mulVec]
    have hlin : Polynomial.aeval (M * A) (1 - Polynomial.C (ω k) * Polynomial.X) =
        1 - ω k • (M * A) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hlin, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Stationary error propagation identity when $A z_\star = v$:
$z_\star - z_k = (I - \omega M A)^k (z_\star - z_0)$. -/
theorem sub_precondRichardsonSeq_const (A M : Matrix I I R) (ω : R) {v zStar : I → R}
    (hz : A *ᵥ zStar = v) (z₀ : I → R) (k : ℕ) :
    zStar - precondRichardsonSeq A M (fun _ ↦ ω) v z₀ k =
      (1 - ω • (M * A)) ^ k *ᵥ (zStar - z₀) := by
  rw [sub_precondRichardsonSeq_eq_aeval_prod A M _ hz z₀ k, Finset.prod_const, Finset.card_range,
    map_pow]
  simp [Algebra.algebraMap_eq_smul_one]

end PrecondRichardsonBridge

section PrecondRichardsonLin

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Euclidean-space version of one preconditioned Richardson step:
$z \mapsto z + \omega M (v - A z)$. -/
noncomputable def precondRichardsonLinStep (A M : Matrix I I 𝕜) (ω : 𝕜)
    (v z : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  z + ω • M.toEuclideanLin (v - A.toEuclideanLin z)

/-- Definitional expansion of `Papers.arxiv_2505_20719.precondRichardsonLinStep`. -/
theorem precondRichardsonLinStep_def (A M : Matrix I I 𝕜) (ω : 𝕜) (v z : EuclideanSpace 𝕜 I) :
    precondRichardsonLinStep A M ω v z = z + ω • M.toEuclideanLin (v - A.toEuclideanLin z) := rfl

@[simp, grind =]
theorem precondRichardsonLinStep_zero_omega (A M : Matrix I I 𝕜) (v z : EuclideanSpace 𝕜 I) :
    precondRichardsonLinStep A M 0 v z = z := by
  simp [precondRichardsonLinStep_def]

@[simp, grind =]
theorem precondRichardsonLinStep_zero_vec (A M : Matrix I I 𝕜) (ω : 𝕜)
    (v : EuclideanSpace 𝕜 I) :
    precondRichardsonLinStep A M ω v 0 = ω • M.toEuclideanLin v := by
  simp [precondRichardsonLinStep_def]

@[simp, grind =]
theorem ofLp_precondRichardsonLinStep (A M : Matrix I I 𝕜) (ω : 𝕜) (v z : EuclideanSpace 𝕜 I) :
    (precondRichardsonLinStep A M ω v z).ofLp =
      precondRichardsonStep A M ω v.ofLp z.ofLp := by
  rfl

/-- Form of `precondRichardsonLinStep` using `Matrix.linearResidual`. -/
theorem precondRichardsonLinStep_eq_add_smul_linearResidual (A M : Matrix I I 𝕜) (ω : 𝕜)
    (v z : EuclideanSpace 𝕜 I) :
    precondRichardsonLinStep A M ω v z = z + ω • M.toEuclideanLin (A.linearResidual v z) := by
  rw [precondRichardsonLinStep_def, Matrix.linearResidual_def]

/-- Euclidean-space non-stationary preconditioned Richardson sequence starting from `z₀`. -/
noncomputable def precondRichardsonLinSeq (A M : Matrix I I 𝕜) (ω : ℕ → 𝕜)
    (v z₀ : EuclideanSpace 𝕜 I) : ℕ → EuclideanSpace 𝕜 I
  | 0 => z₀
  | k + 1 => precondRichardsonLinStep A M (ω k) v (precondRichardsonLinSeq A M ω v z₀ k)

@[simp, grind =]
theorem precondRichardsonLinSeq_zero (A M : Matrix I I 𝕜) (ω : ℕ → 𝕜)
    (v z₀ : EuclideanSpace 𝕜 I) :
    precondRichardsonLinSeq A M ω v z₀ 0 = z₀ := rfl

@[simp, grind =]
theorem precondRichardsonLinSeq_succ (A M : Matrix I I 𝕜) (ω : ℕ → 𝕜)
    (v z₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    precondRichardsonLinSeq A M ω v z₀ (k + 1) =
      precondRichardsonLinStep A M (ω k) v (precondRichardsonLinSeq A M ω v z₀ k) := rfl

@[simp, grind =]
theorem ofLp_precondRichardsonLinSeq (A M : Matrix I I 𝕜) (ω : ℕ → 𝕜)
    (v z₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    (precondRichardsonLinSeq A M ω v z₀ k).ofLp =
      precondRichardsonSeq A M ω v.ofLp z₀.ofLp k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [precondRichardsonLinSeq_succ, ofLp_precondRichardsonLinStep, ih,
      precondRichardsonSeq_succ]

/-- Euclidean-space `m₄ = 1` reduction at `z₀ = 0, ω ≡ 1`. -/
theorem precondRichardsonLinSeq_one_step (A M : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    precondRichardsonLinSeq A M (fun _ ↦ 1) v 0 1 = M.toEuclideanLin v := by
  simp [precondRichardsonLinStep_def]

/-- Exact residual recurrence for `precondRichardsonLinSeq` in terms of `Matrix.linearResidual`. -/
theorem linearResidual_precondRichardsonLinSeq_succ (A M : Matrix I I 𝕜) (ω : ℕ → 𝕜)
    (v z₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.linearResidual v (precondRichardsonLinSeq A M ω v z₀ (k + 1)) =
      A.linearResidual v (precondRichardsonLinSeq A M ω v z₀ k) -
        ω k • A.toEuclideanLin
          (M.toEuclideanLin (A.linearResidual v (precondRichardsonLinSeq A M ω v z₀ k))) := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [Matrix.linearResidual_apply]
  have hrec := congr_fun (sub_mulVec_precondRichardsonSeq_succ A M ω v.ofLp z₀.ofLp k) i
  simpa [Matrix.linearResidual_def, Matrix.toLpLin_apply] using hrec

/-- Stationary residual power identity on `EuclideanSpace`:
`A.linearResidual v z_k = (1 - ω • (A * M))^k (A.linearResidual v z₀)`. -/
theorem linearResidual_precondRichardsonLinSeq_const (A M : Matrix I I 𝕜) (ω : 𝕜)
    (v z₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.linearResidual v (precondRichardsonLinSeq A M (fun _ ↦ ω) v z₀ k) =
      ((1 - ω • (A * M)) ^ k).toEuclideanLin (A.linearResidual v z₀) := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [Matrix.linearResidual_apply, ofLp_precondRichardsonLinSeq]
  have h := congr_fun (sub_mulVec_precondRichardsonSeq_const A M ω v.ofLp z₀.ofLp k) i
  simpa only [Matrix.linearResidual_def, Matrix.toLpLin_apply, Pi.sub_apply,
    WithLp.ofLp_sub] using h

end PrecondRichardsonLin

section SpectralConvergence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Global convergence of stationary preconditioned Richardson over `ℂ` when `IsUnit A`:
`precondRichardsonSeq A M (fun _ ↦ ω) v z₀ k → A⁻¹ *ᵥ v` for all `v, z₀` if and only if
`spectralRadius ℂ (1 - ω • (M * A)) < 1`. -/
theorem forall_tendsto_precondRichardsonSeq_iff_spectralRadius_lt_one {A : Matrix I I ℂ}
    (hA : IsUnit A) (M : Matrix I I ℂ) (ω : ℂ) :
    (∀ v z₀ : I → ℂ,
      Tendsto (fun k ↦ precondRichardsonSeq A M (fun _ ↦ ω) v z₀ k) atTop (nhds (A⁻¹ *ᵥ v))) ↔
      spectralRadius ℂ (1 - ω • (M * A)) < 1 := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hsol : ∀ v : I → ℂ, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun hconv u ↦ ?_, fun hpow v z₀ ↦ ?_⟩
  · have h0 := hconv 0 (-u)
    simp only [Matrix.mulVec_zero] at h0
    have herr : ∀ k : ℕ, (1 - ω • (M * A)) ^ k *ᵥ u =
        -(precondRichardsonSeq A M (fun _ ↦ ω) 0 (-u) k) := fun k ↦ by
      have hs := sub_precondRichardsonSeq_const A M ω (hsol 0) (-u) k
      simpa [Matrix.mulVec_zero] using hs.symm
    simpa [herr] using h0.neg
  · rw [← tendsto_sub_nhds_zero_iff]
    have herr : ∀ k : ℕ, precondRichardsonSeq A M (fun _ ↦ ω) v z₀ k - A⁻¹ *ᵥ v =
        -((1 - ω • (M * A)) ^ k *ᵥ (A⁻¹ *ᵥ v - z₀)) := fun k ↦ by
      rw [← sub_precondRichardsonSeq_const A M ω (hsol v) z₀ k, neg_sub]
    simpa [herr] using (hpow (A⁻¹ *ᵥ v - z₀)).neg

end SpectralConvergence

/-! ### 2. Locally Optimal Weight and 1-Step GMRES / FGMRES Equivalence -/

section LocalOptimalWeight

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The locally optimal Richardson weight
$\omega' = \langle A M r, r \rangle / \|A M r\|_2^2$ minimizing the 2-norm of the next residual
$r - \omega A M r$. -/
noncomputable def localOptimalWeight (A M : Matrix I I 𝕜) (r : EuclideanSpace 𝕜 I) : 𝕜 :=
  ⟪A.toEuclideanLin (M.toEuclideanLin r), r⟫_𝕜 /
    ((‖A.toEuclideanLin (M.toEuclideanLin r)‖ ^ 2 : ℝ) : 𝕜)

/-- Definitional expansion of `Papers.arxiv_2505_20719.localOptimalWeight`. -/
theorem localOptimalWeight_def (A M : Matrix I I 𝕜) (r : EuclideanSpace 𝕜 I) :
    localOptimalWeight A M r =
      ⟪A.toEuclideanLin (M.toEuclideanLin r), r⟫_𝕜 /
        ((‖A.toEuclideanLin (M.toEuclideanLin r)‖ ^ 2 : ℝ) : 𝕜) := rfl

@[simp, grind =]
theorem localOptimalWeight_zero_vec (A M : Matrix I I 𝕜) :
    localOptimalWeight A M 0 = 0 := by
  simp [localOptimalWeight_def]

@[simp, grind =]
theorem localOptimalWeight_zero_left (M : Matrix I I 𝕜) (r : EuclideanSpace 𝕜 I) :
    localOptimalWeight 0 M r = 0 := by
  simp [localOptimalWeight_def]

@[simp, grind =]
theorem localOptimalWeight_zero_right (A : Matrix I I 𝕜) (r : EuclideanSpace 𝕜 I) :
    localOptimalWeight A 0 r = 0 := by
  simp [localOptimalWeight_def]

/-- Over `ℝ`, `localOptimalWeight` matches `(r, A M r) / (A M r, A M r)` as in Algorithm 1. -/
theorem localOptimalWeight_real_eq (A M : Matrix I I ℝ) (r : EuclideanSpace ℝ I) :
    localOptimalWeight A M r =
      ⟪r, A.toEuclideanLin (M.toEuclideanLin r)⟫_ℝ /
        ⟪A.toEuclideanLin (M.toEuclideanLin r), A.toEuclideanLin (M.toEuclideanLin r)⟫_ℝ := by
  rw [localOptimalWeight_def, real_inner_comm r, real_inner_self_eq_norm_sq]
  rfl

/-- Next-step residual identity for `precondRichardsonLinStep`. -/
theorem linearResidual_precondRichardsonLinStep (A M : Matrix I I 𝕜) (ω : 𝕜)
    (v z : EuclideanSpace 𝕜 I) :
    A.linearResidual v (precondRichardsonLinStep A M ω v z) =
      A.linearResidual v z - ω • A.toEuclideanLin (M.toEuclideanLin (A.linearResidual v z)) := by
  rw [Matrix.linearResidual_def, precondRichardsonLinStep_def, Matrix.linearResidual_def, map_add,
    map_smul]
  abel

/-- `localOptimalWeight A M r` globally minimizes `‖r - ω • A (M r)‖` when `A (M r) ≠ 0`. -/
theorem isLeast_norm_sub_localOptimalWeight (A M : Matrix I I 𝕜) {r : EuclideanSpace 𝕜 I}
    (ht : A.toEuclideanLin (M.toEuclideanLin r) ≠ 0) :
    IsLeast
      (Set.range fun ω : 𝕜 ↦ ‖r - ω • A.toEuclideanLin (M.toEuclideanLin r)‖)
      ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ := by
  simpa only [localOptimalWeight_def] using Matrix.isLeast_norm_sub_smul_bicgstab r ht

/-- `IsLeast` formulation in terms of `A.linearResidual v (precondRichardsonLinStep A M ω v z)`. -/
theorem isLeast_norm_linearResidual_precondRichardsonLinStep (A M : Matrix I I 𝕜)
    {v z : EuclideanSpace 𝕜 I}
    (ht : A.toEuclideanLin (M.toEuclideanLin (A.linearResidual v z)) ≠ 0) :
    IsLeast
      (Set.range fun ω : 𝕜 ↦ ‖A.linearResidual v (precondRichardsonLinStep A M ω v z)‖)
      ‖A.linearResidual v
        (precondRichardsonLinStep A M (localOptimalWeight A M (A.linearResidual v z)) v z)‖ := by
  simpa only [linearResidual_precondRichardsonLinStep] using
    isLeast_norm_sub_localOptimalWeight A M ht

/-- Uniqueness of the locally optimal weight minimizing `‖r - ω • A (M r)‖` when `A (M r) ≠ 0`. -/
theorem norm_sub_localOptimalWeight_eq_iff (A M : Matrix I I 𝕜) {r : EuclideanSpace 𝕜 I}
    (ht : A.toEuclideanLin (M.toEuclideanLin r) ≠ 0) (ω : 𝕜) :
    ‖r - ω • A.toEuclideanLin (M.toEuclideanLin r)‖ =
        ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ ↔
      ω = localOptimalWeight A M r := by
  simpa only [localOptimalWeight_def] using Matrix.norm_sub_smul_eq_bicgstab_iff r ht ω

/-- Non-increase of the residual norm for `localOptimalWeight` (unconditional). -/
theorem norm_sub_localOptimalWeight_le (A M : Matrix I I 𝕜) (r : EuclideanSpace 𝕜 I) :
    ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ ≤ ‖r‖ := by
  by_cases ht : A.toEuclideanLin (M.toEuclideanLin r) = 0
  · rw [ht, smul_zero, sub_zero]
  · simpa using (isLeast_norm_sub_localOptimalWeight A M ht).2 ⟨0, by simp⟩

/-- Strict residual decrease when `⟪A (M r), r⟫_𝕜 ≠ 0`. -/
theorem norm_sub_localOptimalWeight_lt (A M : Matrix I I 𝕜) {r : EuclideanSpace 𝕜 I}
    (hinner : ⟪A.toEuclideanLin (M.toEuclideanLin r), r⟫_𝕜 ≠ 0) :
    ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ < ‖r‖ := by
  let t := A.toEuclideanLin (M.toEuclideanLin r)
  have ht : t ≠ 0 := fun ht0 ↦ hinner (by simp [t, ht0])
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hω_ne : localOptimalWeight A M r ≠ 0 := by
    rw [localOptimalWeight_def]
    exact div_ne_zero hinner (RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 ht_pos.ne'))
  have hsq := Matrix.norm_sub_smul_sq_eq_bicgstab r ht (0 : 𝕜)
  dsimp only at hsq
  rw [zero_smul, sub_zero, zero_sub, norm_neg, ← localOptimalWeight_def] at hsq
  have hexcess : 0 < ‖localOptimalWeight A M r‖ ^ 2 * ‖t‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hω_ne)) (sq_pos_of_pos ht_pos)
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Exact equivalence between 1-step right-preconditioned GMRES and the locally optimal Richardson
step: when `IsUnit (A * M)`, `M ((A * M).gmresIterate r 0 1) = ω' • M r`. -/
theorem toEuclideanLin_gmresIterate_one_eq {A M : Matrix I I 𝕜} (hAM : IsUnit (A * M))
    (r : EuclideanSpace 𝕜 I) :
    M.toEuclideanLin ((A * M).gmresIterate r 0 1) =
      localOptimalWeight A M r • M.toEuclideanLin r := by
  have hmem := Matrix.gmresIterate_sub_mem_krylovSubspace hAM r 0 1
  simp only [sub_zero, map_zero, Module.End.krylovSubspace_one,
    Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨ω, hω⟩
  by_cases hr : r = 0
  · subst hr
    simp only [smul_zero] at hω
    rw [← hω, localOptimalWeight_zero_vec, zero_smul, map_zero]
  · have hAM_r : (A * M).toEuclideanLin r ≠ 0 := by
      intro h0
      have hmul : (A * M) *ᵥ r.ofLp = 0 := by
        simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp h0
      have hr0 : r.ofLp = 0 :=
        Matrix.mulVec_injective_iff_isUnit.mpr hAM (hmul.trans (Matrix.mulVec_zero _).symm)
      exact hr (WithLp.ofLp_injective 2 hr0)
    have ht : A.toEuclideanLin (M.toEuclideanLin r) ≠ 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hAM_r
    have hleast := Matrix.isLeast_norm_sub_gmresIterate hAM r 0 1
    simp only [map_zero, sub_zero] at hleast
    have hle1 :
        ‖r - (A * M).toEuclideanLin ((A * M).gmresIterate r 0 1)‖ ≤
          ‖r - (A * M).toEuclideanLin (localOptimalWeight A M r • r)‖ := by
      refine hleast.2 ⟨localOptimalWeight A M r • r, ?_, rfl⟩
      rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton]
      exact ⟨localOptimalWeight A M r, rfl⟩
    rw [← hω, map_smul, map_smul] at hle1
    have hle1' :
        ‖r - ω • A.toEuclideanLin (M.toEuclideanLin r)‖ ≤
          ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hle1
    have hle2 :
        ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ ≤
          ‖r - ω • A.toEuclideanLin (M.toEuclideanLin r)‖ :=
      (isLeast_norm_sub_localOptimalWeight A M ht).2 ⟨ω, rfl⟩
    have heq := (norm_sub_localOptimalWeight_eq_iff A M ht ω).mp (le_antisymm hle1' hle2)
    rw [← hω, heq, map_smul]

/-- Starting at `z₀ = 0`, one locally optimal preconditioned Richardson step on `r` equals
`M ((A * M).gmresIterate r 0 1)` whenever `IsUnit (A * M)`. -/
theorem precondRichardsonLinStep_localOptimalWeight_eq_gmresIterate {A M : Matrix I I 𝕜}
    (hAM : IsUnit (A * M)) (r : EuclideanSpace 𝕜 I) :
    precondRichardsonLinStep A M (localOptimalWeight A M r) r 0 =
      M.toEuclideanLin ((A * M).gmresIterate r 0 1) := by
  rw [precondRichardsonLinStep_zero_vec, toEuclideanLin_gmresIterate_one_eq hAM r]

/-- Equivalence between 1-step `IsFlexibleArnoldi` / `fgmresUpdate` and the locally optimal
preconditioned Richardson step when the single search direction is a nonzero scalar multiple of
`M r`. -/
theorem fgmresUpdate_one_eq_precondRichardsonLinStep {A M : Matrix I I 𝕜}
    {Z : Matrix I (Fin 1) 𝕜} {V : Matrix I (Fin 2) 𝕜} {H : Matrix (Fin 2) (Fin 1) 𝕜}
    (hflex : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β c : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hc : c ≠ 0)
    (hZ : Z.toEuclideanLin (EuclideanSpace.single 0 1) =
      c • M.toEuclideanLin (b - A.toEuclideanLin x₀))
    (ht : A.toEuclideanLin (M.toEuclideanLin (b - A.toEuclideanLin x₀)) ≠ 0) :
    Matrix.fgmresUpdate x₀ Z H β =
      precondRichardsonLinStep A M (localOptimalWeight A M (b - A.toEuclideanLin x₀)) b x₀ := by
  let r := b - A.toEuclideanLin x₀
  let y := Matrix.fgmresCoeff H β
  have hy : y = y.ofLp 0 • EuclideanSpace.single (0 : Fin 1) 1 := by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j
    simp [EuclideanSpace.single]
  have hZy : Z.toEuclideanLin y = (y.ofLp 0 * c) • M.toEuclideanLin r := by
    dsimp only [r]
    conv_lhs => rw [hy]
    rw [map_smul, hZ, smul_smul]
  let yOpt : EuclideanSpace 𝕜 (Fin 1) :=
    (localOptimalWeight A M r * c⁻¹) • EuclideanSpace.single (0 : Fin 1) 1
  have hZyOpt : Z.toEuclideanLin yOpt = localOptimalWeight A M r • M.toEuclideanLin r := by
    rw [map_smul, hZ, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hle1 :
      ‖A.linearResidual b (Matrix.fgmresUpdate x₀ Z H β)‖ ≤
        ‖A.linearResidual b (x₀ + Z.toEuclideanLin yOpt)‖ :=
    hflex.norm_linearResidual_fgmresUpdate_le hres₀ yOpt
  rw [Matrix.fgmresUpdate_def, show Matrix.fgmresCoeff H β = y from rfl, hZy, hZyOpt,
    Matrix.linearResidual_def, Matrix.linearResidual_def, map_add, map_add, map_smul, map_smul]
    at hle1
  have hle1' :
      ‖r - (y.ofLp 0 * c) • A.toEuclideanLin (M.toEuclideanLin r)‖ ≤
        ‖r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)‖ := by
    have hs1 : b - (A.toEuclideanLin x₀ + (y.ofLp 0 * c) • A.toEuclideanLin (M.toEuclideanLin r)) =
        r - (y.ofLp 0 * c) • A.toEuclideanLin (M.toEuclideanLin r) := by
      dsimp [r]; abel
    have hs2 : b - (A.toEuclideanLin x₀ +
        localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r)) =
        r - localOptimalWeight A M r • A.toEuclideanLin (M.toEuclideanLin r) := by
      dsimp [r]; abel
    simpa only [hs1, hs2] using hle1
  have hle2 := (isLeast_norm_sub_localOptimalWeight A M ht).2 ⟨y.ofLp 0 * c, rfl⟩
  have heq := (norm_sub_localOptimalWeight_eq_iff A M ht (y.ofLp 0 * c)).mp (le_antisymm hle1' hle2)
  rw [Matrix.fgmresUpdate_def, show Matrix.fgmresCoeff H β = y from rfl, hZy, heq,
    precondRichardsonLinStep_def]

/-- Constructive 1-step `IsFlexibleArnoldi` / `fgmresUpdate` equivalence on any index set with
`2 ≤ Fintype.card I`: for any initial residual `r = b - A x₀` with `A (M r) ≠ 0`, there exists a
1-step flexible Arnoldi decomposition `(varPrecondBasis (fun _ ↦ M) V, V, H)` whose `fgmresUpdate`
equals `precondRichardsonLinStep A M (localOptimalWeight A M r) b x₀`. -/
theorem exists_isFlexibleArnoldi_one_eq_precondRichardsonLinStep (hcard : 2 ≤ Fintype.card I)
    (A M : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (ht : A.toEuclideanLin (M.toEuclideanLin (b - A.toEuclideanLin x₀)) ≠ 0) :
    ∃ (V : Matrix I (Fin 2) 𝕜) (H : Matrix (Fin 2) (Fin 1) 𝕜),
      A.IsFlexibleArnoldi (Matrix.varPrecondBasis (fun _ : Fin 1 ↦ M) V) V H ∧
      b - A.toEuclideanLin x₀ =
        (‖b - A.toEuclideanLin x₀‖ : 𝕜) • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
      Matrix.fgmresUpdate x₀ (Matrix.varPrecondBasis (fun _ : Fin 1 ↦ M) V) H
          (‖b - A.toEuclideanLin x₀‖ : 𝕜) =
        precondRichardsonLinStep A M (localOptimalWeight A M (b - A.toEuclideanLin x₀)) b x₀ := by
  classical
  let r := b - A.toEuclideanLin x₀
  have hr : r ≠ 0 := fun hr0 ↦ ht (by simp [r, hr0])
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hrK : (‖r‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr_pos.ne'
  let v₀ : EuclideanSpace 𝕜 I := ((‖r‖ : 𝕜)⁻¹) • r
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  let z₀ := A.toEuclideanLin (M.toEuclideanLin v₀)
  let h₀₀ : 𝕜 := ⟪v₀, z₀⟫_𝕜
  let w : EuclideanSpace 𝕜 I := z₀ - h₀₀ • v₀
  have hv₀_orth_w : ⟪v₀, w⟫_𝕜 = 0 := by
    dsimp [w, h₀₀]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀_norm]
    simp
  have exists_unit_orth : ∃ v₁ : EuclideanSpace 𝕜 I, ‖v₁‖ = 1 ∧ ⟪v₀, v₁⟫_𝕜 = 0 := by
    have horth_ne : (𝕜 ∙ v₀)ᗮ ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ v₀)
      rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace] at hsum
      have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; exact one_ne_zero)
      have hle1 : Module.finrank 𝕜 (𝕜 ∙ v₀) = 1 := finrank_span_singleton hv₀_ne
      omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    refine ⟨((‖u‖ : 𝕜)⁻¹) • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    · rw [inner_smul_right,
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v₀) hu_mem,
        mul_zero]
  let h₁₀ : 𝕜 := if w = 0 then 0 else (‖w‖ : 𝕜)
  let v₁ : EuclideanSpace 𝕜 I := if hw : w = 0 then exists_unit_orth.choose else ((‖w‖ : 𝕜)⁻¹) • w
  have hv₁_norm : ‖v₁‖ = 1 := by
    by_cases hw : w = 0
    · simp only [v₁, hw, ↓reduceDIte]
      exact exists_unit_orth.choose_spec.1
    · simp only [v₁, hw, ↓reduceDIte, norm_smul, norm_inv, RCLike.norm_ofReal]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  have hv₀_orth_v₁ : ⟪v₀, v₁⟫_𝕜 = 0 := by
    by_cases hw : w = 0
    · simp only [v₁, hw, ↓reduceDIte]
      exact exists_unit_orth.choose_spec.2
    · simp only [v₁, hw, ↓reduceDIte, inner_smul_right, hv₀_orth_w, mul_zero]
  have hw_eq : w = h₁₀ • v₁ := by
    by_cases hw : w = 0
    · simp [h₁₀, hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hwK : (‖w‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hw_pos.ne'
      simp only [h₁₀, v₁, hw, ↓reduceDIte, ↓reduceIte, smul_smul, mul_inv_cancel₀ hwK, one_smul]
  have hz₀_eq : z₀ = h₀₀ • v₀ + h₁₀ • v₁ := by
    rw [← hw_eq]
    dsimp [w]
    abel
  let V : Matrix I (Fin 2) 𝕜 := Matrix.of fun i j ↦ if j = 0 then v₀.ofLp i else v₁.ofLp i
  let H : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then h₀₀ else h₁₀
  have hV_unitary : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext a b'
    have hinner : ∀ x y : EuclideanSpace 𝕜 I,
        (∑ i : I, star (x.ofLp i) * y.ofLp i) = ⟪x, y⟫_𝕜 := fun x y ↦ by
      simp [PiLp.inner_apply, mul_comm]
    fin_cases a <;> fin_cases b'
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
        V]
      change (∑ i : I, star (v₀.ofLp i) * v₀.ofLp i) = 1
      rw [hinner v₀ v₀, inner_self_eq_norm_sq_to_K, hv₀_norm]
      simp
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V]
      change (∑ i : I, star (v₀.ofLp i) * v₁.ofLp i) = (1 : Matrix (Fin 2) (Fin 2) 𝕜) 0 1
      rw [Matrix.one_apply_ne (by decide), hinner v₀ v₁, hv₀_orth_v₁]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V]
      change (∑ i : I, star (v₁.ofLp i) * v₀.ofLp i) = (1 : Matrix (Fin 2) (Fin 2) 𝕜) 1 0
      rw [Matrix.one_apply_ne (by decide), hinner v₁ v₀, ← inner_conj_symm, hv₀_orth_v₁, map_zero]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
        V]
      change (∑ i : I, star (v₁.ofLp i) * v₁.ofLp i) = 1
      rw [hinner v₁ v₁, inner_self_eq_norm_sq_to_K, hv₁_norm]
      simp
  have hH_hess : H.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> omega
  have hcol0 : A *ᵥ (fun i ↦ (M *ᵥ fun s ↦ V s (0 : Fin 1).castSucc) i) =
      V *ᵥ fun s ↦ H s 0 := by
    have hV0 : (fun s ↦ V s (0 : Fin 1).castSucc) = v₀.ofLp := by
      ext i
      simp [V]
    have hV_lin : V *ᵥ (fun s ↦ H s 0) = (h₀₀ • v₀ + h₁₀ • v₁).ofLp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, V, H, Matrix.of_apply,
        WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      ring
    rw [hV0, hV_lin, ← hz₀_eq]
    rfl
  have hflex : A.IsFlexibleArnoldi (Matrix.varPrecondBasis (fun _ : Fin 1 ↦ M) V) V H := by
    refine Matrix.IsFlexibleArnoldi.of_varPrecond hV_unitary hH_hess fun j ↦ ?_
    fin_cases j
    exact hcol0
  have hVe0 : V.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) 1) = v₀ := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.toLpLin_apply, V, EuclideanSpace.single]
  have hres₀ : r = (‖r‖ : 𝕜) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [hVe0]
    simp [v₀, smul_smul, mul_inv_cancel₀ hrK]
  have hZe0 : (Matrix.varPrecondBasis (fun _ : Fin 1 ↦ M) V).toEuclideanLin
      (EuclideanSpace.single (0 : Fin 1) 1) = ((‖r‖ : 𝕜)⁻¹) • M.toEuclideanLin r := by
    rw [Matrix.varPrecondBasis_const]
    have hfirst : (M * V.firstCols).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) 1) =
        M.toEuclideanLin (V.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) 1)) := by
      apply WithLp.ofLp_injective 2
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.firstCols_apply, EuclideanSpace.single, PiLp.ofLp_single]
      simp [V]
    rw [hfirst, hVe0, map_smul]
  refine ⟨V, H, hflex, hres₀, ?_⟩
  exact fgmresUpdate_one_eq_precondRichardsonLinStep hflex hres₀ (inv_ne_zero hrK) hZe0 ht

end LocalOptimalWeight

end Papers.arxiv_2505_20719
