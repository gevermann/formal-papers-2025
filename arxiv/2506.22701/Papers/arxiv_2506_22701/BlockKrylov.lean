module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.SubGaussian.Basic
import Papers.arxiv_2506_22701.PolyApproxInv

/-!
# Block Krylov Subspaces and Hutchinson–Krylov Trace Estimation

Formalization of Section 2 (`main.tex` L91–143) and its trace-estimation corollaries for Section 3
of Shi Jie Yu, *Lower bounds for trace estimation via Block Krylov and other methods*
(`arXiv:2506.22701`):

1. **Block Krylov subspaces as polynomial approximation spaces** (`blockKrylovSubspace`,
   `mem_blockKrylovSubspace_iff_exists_poly`, `aeval_mul_mem_blockKrylovSubspace`):
   for $A \in \mathbb{R}^{d \times d}$ and $V \in \mathbb{R}^{d \times b}$,
   $\mathcal{K}_m(A, V) = \mathrm{span}\{V, AV, \dots, A^{m-1}V\} = \{Q(A) V \mid \deg(Q) < m\}$,
   so degree-$D$ polynomial approximations live in $\mathcal{K}_{D+1}(A, V)$.
2. **Hutchinson–Krylov trace estimator** (`hutchinsonKrylovEst`,
   `integral_hutchinsonKrylovEst_eq_trace`, `integral_hutchinsonKrylovEst_eq_trace_rademacher`,
   `integral_hutchinsonKrylovEst_eq_trace_gaussian`): unbiasedness of the sample-average
   estimator $\frac{1}{N} \sum_{s=1}^N \mathbf{z}_s^T Q(A) \mathbf{z}_s$ for $\mathrm{tr}(Q(A))$.
3. **Spectral approximation transfer and MVP complexity reduction**
   (`abs_trace_aeval_sub_traceSpectralFun_le`, `abs_dotProduct_aeval_sub_cfc_le`,
   `abs_integral_hutchinsonKrylovEst_sub_traceSpectralFun_le`, `hutchinsonKrylovMvpCost`,
   `hutchinsonKrylovMvpCost_le_of_degree_le`): transferring uniform scalar polynomial bounds on a
   spectral domain $s \subseteq \mathbb{R}$ to trace errors, quadratic-form errors, expected
   estimator bias, and $N \cdot D$ matrix-vector-product complexity bounds.
4. **Hutchinson–Krylov trace bounds for $A^{-1/2}$ and $A^{-1}$**
   (`exists_hutchinsonKrylov_approx_inv_sqrt`, `exists_hutchinsonKrylov_approx_inv`): additive and
   relative-error trace guarantees of polynomial degree $O(\sqrt{\kappa} \ln(\kappa / \delta))$.
5. **Non-vacuity witness** (`exists_blockKrylov_trace_approx_witness`): concrete $2 \times 2$
   diagonal SPD witness verifying all hypotheses jointly.

## Main declarations

- `Papers.«arxiv-2506.22701».blockKrylovSubspace`, `blockKrylovSubspace_def`,
  `blockKrylovSubspace_zero`, `blockKrylovSubspace_mono`, `pow_mul_mem_blockKrylovSubspace`,
  `mem_blockKrylovSubspace_iff_exists_poly`, `aeval_mul_mem_blockKrylovSubspace`.
- `Papers.«arxiv-2506.22701».hutchinsonKrylovEst`, `hutchinsonKrylovEst_def`,
  `hutchinsonKrylovEst_zero`, `integral_hutchinsonKrylovEst_eq_trace`,
  `integral_hutchinsonKrylovEst_eq_trace_rademacher`,
  `integral_hutchinsonKrylovEst_eq_trace_gaussian`.
- `Papers.«arxiv-2506.22701».abs_trace_aeval_sub_traceSpectralFun_le`,
  `abs_dotProduct_aeval_sub_cfc_le`, `abs_integral_hutchinsonKrylovEst_sub_traceSpectralFun_le`,
  `hutchinsonKrylovMvpCost`, `hutchinsonKrylovMvpCost_def`, `hutchinsonKrylovMvpCost_zero`,
  `hutchinsonKrylovMvpCost_le_of_degree_le`.
- `Papers.«arxiv-2506.22701».exists_hutchinsonKrylov_approx_inv_sqrt`,
  `exists_hutchinsonKrylov_approx_inv`, `exists_blockKrylov_trace_approx_witness`.

## Source correspondence

- `main.tex` (`arXiv:2506.22701`):
  - Section 2.1 (L93–103): `blockKrylovSubspace`, `mem_blockKrylovSubspace_iff_exists_poly`,
    `aeval_mul_mem_blockKrylovSubspace`.
  - Section 2.2.1 (L108–117): `hutchinsonKrylovEst`, `integral_hutchinsonKrylovEst_eq_trace`,
    `integral_hutchinsonKrylovEst_eq_trace_rademacher`,
    `integral_hutchinsonKrylovEst_eq_trace_gaussian`.
  - Section 2.2.2 (`\label{sec:trace_to_poly_reduction}`, L118–143):
    `abs_trace_aeval_sub_traceSpectralFun_le`, `abs_dotProduct_aeval_sub_cfc_le`,
    `abs_integral_hutchinsonKrylovEst_sub_traceSpectralFun_le`, `hutchinsonKrylovMvpCost`,
    `hutchinsonKrylovMvpCost_le_of_degree_le`.
  - Section 3 (`\label{sec:upperbk}` + Section 2.2.2):
    `exists_hutchinsonKrylov_approx_inv_sqrt`, `exists_hutchinsonKrylov_approx_inv`,
    `exists_blockKrylov_trace_approx_witness`.
-/

public section

noncomputable section

open MeasureTheory Matrix Polynomial ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_22701

/-! ### 1. Block Krylov Subspaces -/

section BlockKrylovSubspace

/-- The order-$m$ Block Krylov subspace
$\mathcal{K}_m(A, V) = \mathrm{span}_{\mathbb{R}}\{V, AV, A^2 V, \dots, A^{m-1} V\}$
as an $\mathbb{R}$-submodule of `Matrix (Fin d) (Fin b) ℝ`. -/
def blockKrylovSubspace {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) (m : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin b) ℝ) :=
  Module.End.krylovSubspace (Matrix.mulLeftLinearMap ℝ (Fin b) A) V m

/-- Definitional expansion of `blockKrylovSubspace`. -/
theorem blockKrylovSubspace_def {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) (m : ℕ) :
    blockKrylovSubspace A V m =
      Module.End.krylovSubspace (Matrix.mulLeftLinearMap ℝ (Fin b) A) V m := by rfl

/-- The order-`0` Block Krylov subspace is `⊥`. -/
@[simp, grind =]
theorem blockKrylovSubspace_zero {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) : blockKrylovSubspace A V 0 = ⊥ := by
  rw [blockKrylovSubspace_def, Module.End.krylovSubspace_zero]

/-- Monotonicity of Block Krylov subspaces in the iteration order `m`. -/
theorem blockKrylovSubspace_mono {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) {k m : ℕ} (hkm : k ≤ m) :
    blockKrylovSubspace A V k ≤ blockKrylovSubspace A V m :=
  Module.End.krylovSubspace_mono (Matrix.mulLeftLinearMap ℝ (Fin b) A) V hkm

/-- Every block power `A ^ j * V` with `j < m` lies in `blockKrylovSubspace A V m`. -/
theorem pow_mul_mem_blockKrylovSubspace {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) {j m : ℕ} (hj : j < m) :
    A ^ j * V ∈ blockKrylovSubspace A V m := by
  have h := Module.End.pow_apply_mem_krylovSubspace
    (Matrix.mulLeftLinearMap ℝ (Fin b) A) V hj
  rwa [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply] at h

private lemma aeval_mulLeftLinearMap_apply {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) (Q : ℝ[X]) :
    Polynomial.aeval (Matrix.mulLeftLinearMap ℝ (Fin b) A) Q V =
      Polynomial.aeval A Q * V := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Matrix.add_mul, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply,
      Matrix.smul_mul]

/-- **Polynomial characterization of Block Krylov subspaces** (Section 2.1):
$Y \in \mathcal{K}_m(A, V)$ if and only if $Y = Q(A) V$ for some polynomial $Q$ with
$\deg(Q) < m$. -/
theorem mem_blockKrylovSubspace_iff_exists_poly {d b : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V Y : Matrix (Fin d) (Fin b) ℝ) (m : ℕ) :
    Y ∈ blockKrylovSubspace A V m ↔
      ∃ Q ∈ Polynomial.degreeLT ℝ m, Polynomial.aeval A Q * V = Y := by
  rw [blockKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  constructor
  · rintro ⟨Q, hQ, hQY⟩
    exact ⟨Q, hQ, (aeval_mulLeftLinearMap_apply A V Q).symm.trans hQY⟩
  · rintro ⟨Q, hQ, hQY⟩
    exact ⟨Q, hQ, (aeval_mulLeftLinearMap_apply A V Q).trans hQY⟩

/-- Any matrix polynomial action `Q(A) * V` with `Q.natDegree ≤ D` lies in the
`(D + 1)`-iteration Block Krylov subspace `blockKrylovSubspace A V (D + 1)`. -/
theorem aeval_mul_mem_blockKrylovSubspace {d b D : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin b) ℝ) {Q : ℝ[X]} (hQ : Q.natDegree ≤ D) :
    Polynomial.aeval A Q * V ∈ blockKrylovSubspace A V (D + 1) := by
  refine (mem_blockKrylovSubspace_iff_exists_poly A V (Polynomial.aeval A Q * V) (D + 1)).mpr ?_
  refine ⟨Q, Polynomial.mem_degreeLT.mpr ?_, rfl⟩
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ))

end BlockKrylovSubspace

/-! ### 2. Hutchinson–Krylov Trace Estimator -/

section HutchinsonKrylov

/-- The Hutchinson–Krylov trace estimator averaging `N` random probe quadratic forms
$\frac{1}{N} \sum_{s=1}^N \mathbf{z}_s^T Q(A) \mathbf{z}_s$. -/
def hutchinsonKrylovEst {Ω : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (Q : ℝ[X])
    (N : ℕ) (Z : Fin N → Fin d → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A Q) N Z ω

/-- Definitional expansion of `hutchinsonKrylovEst`. -/
lemma hutchinsonKrylovEst_def {Ω : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (Q : ℝ[X])
    (N : ℕ) (Z : Fin N → Fin d → Ω → ℝ) (ω : Ω) :
    hutchinsonKrylovEst A Q N Z ω =
      ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A Q) N Z ω := by rfl

/-- With `N = 0` probe vectors, `hutchinsonKrylovEst` vanishes. -/
@[simp, grind =]
lemma hutchinsonKrylovEst_zero {Ω : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (Q : ℝ[X])
    (Z : Fin 0 → Fin d → Ω → ℝ) (ω : Ω) :
    hutchinsonKrylovEst A Q 0 Z ω = 0 := by
  rw [hutchinsonKrylovEst_def, ProbabilityTheory.hutchinsonSampleEst_zero]

private lemma integrable_hutchinsonEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {X : Fin d → Ω → ℝ}
    (hindep : iIndepFun X P) (hint : ∀ i, Integrable (X i) P)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P) :
    Integrable (fun ω ↦ ProbabilityTheory.hutchinsonEst M X ω) P := by
  simp_rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa [mul_assoc, sq] using (hsq i).const_mul (M i i)
  · simpa [mul_assoc] using
      (IndepFun.integrable_mul (hindep.indepFun hij) (hint i) (hint j)).const_mul (M i j)

private lemma integral_hutchinsonSampleEst_eq_trace_of_single {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} (hN : 0 < N) (M : Matrix (Fin d) (Fin d) ℝ)
    {Z : Fin N → Fin d → Ω → ℝ}
    (hind : ∀ s : Fin N, Integrable (fun ω ↦ ProbabilityTheory.hutchinsonEst M (Z s) ω) P)
    (hsingle : ∀ s : Fin N, ∫ ω, ProbabilityTheory.hutchinsonEst M (Z s) ω ∂P = M.trace) :
    ∫ ω, ProbabilityTheory.hutchinsonSampleEst M N Z ω ∂P = M.trace := by
  simp_rw [ProbabilityTheory.hutchinsonSampleEst_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ ↦ hind s]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNr]

/-- **Unbiasedness of `hutchinsonKrylovEst`** (Section 2.2.1): for `0 < N` and integrable
zero-mean unit-variance probe vectors with independent coordinates,
`∫ ω, hutchinsonKrylovEst A Q N Z ω ∂P = (Polynomial.aeval A Q).trace`. -/
theorem integral_hutchinsonKrylovEst_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N : ℕ} (hN : 0 < N) (A : Matrix (Fin d) (Fin d) ℝ) (Q : ℝ[X])
    {Z : Fin N → Fin d → Ω → ℝ}
    (hindep : ∀ s : Fin N, iIndepFun (Z s) P)
    (hint : ∀ s i, Integrable (Z s i) P)
    (hsq : ∀ s i, Integrable (fun ω ↦ Z s i ω ^ 2) P)
    (hmean : ∀ s i, ∫ ω, Z s i ω ∂P = 0)
    (hvar : ∀ s i, ∫ ω, Z s i ω ^ 2 ∂P = 1) :
    ∫ ω, hutchinsonKrylovEst A Q N Z ω ∂P = (Polynomial.aeval A Q).trace := by
  rw [show (fun ω ↦ hutchinsonKrylovEst A Q N Z ω) =
      fun ω ↦ ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A Q) N Z ω from rfl]
  exact integral_hutchinsonSampleEst_eq_trace_of_single hN (Polynomial.aeval A Q)
    (fun s ↦ integrable_hutchinsonEst (Polynomial.aeval A Q) (hindep s) (hint s) (hsq s))
    (fun s ↦ ProbabilityTheory.integral_hutchinsonEst_eq_trace (Polynomial.aeval A Q)
      (hindep s) (hint s) (hsq s) (hmean s) (hvar s))

/-- Unbiasedness of `hutchinsonKrylovEst` for Rademacher probe vectors. -/
theorem integral_hutchinsonKrylovEst_eq_trace_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} (hN : 0 < N) (A : Matrix (Fin d) (Fin d) ℝ) (Q : ℝ[X])
    {ε : Fin N → Fin d → Ω → ℝ}
    (hindep : ∀ s : Fin N, iIndepFun (ε s) P)
    (hε : ∀ s i, HasLaw (ε s i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, hutchinsonKrylovEst A Q N ε ω ∂P = (Polynomial.aeval A Q).trace := by
  rw [show (fun ω ↦ hutchinsonKrylovEst A Q N ε ω) =
      fun ω ↦ ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A Q) N ε ω from rfl]
  exact integral_hutchinsonSampleEst_eq_trace_of_single hN (Polynomial.aeval A Q)
    (fun s ↦ integrable_hutchinsonEst (Polynomial.aeval A Q) (hindep s)
      (fun i ↦ (hε s i).integrable_comp (TauCeti.Probability.integrable_rademacherMeasure id))
      (fun i ↦ (hε s i).integrable_comp (TauCeti.Probability.integrable_pow_rademacherMeasure 2)))
    (fun s ↦ ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher
      (Polynomial.aeval A Q) (hindep s) (hε s))

/-- Unbiasedness of `hutchinsonKrylovEst` for standard Gaussian probe vectors. -/
theorem integral_hutchinsonKrylovEst_eq_trace_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} (hN : 0 < N) (A : Matrix (Fin d) (Fin d) ℝ) (Q : ℝ[X])
    {Z : Fin N → Fin d → Ω → ℝ}
    (hindep : ∀ s : Fin N, iIndepFun (Z s) P)
    (hZ : ∀ s i, HasLaw (Z s i) (gaussianReal 0 1) P) :
    ∫ ω, hutchinsonKrylovEst A Q N Z ω ∂P = (Polynomial.aeval A Q).trace := by
  have : IsProbabilityMeasure P := (hindep ⟨0, hN⟩).isProbabilityMeasure
  have hsub (s : Fin N) (i : Fin d) := hasSubgaussianMGF_of_hasLaw_gaussianReal (hZ s i)
  rw [show (fun ω ↦ hutchinsonKrylovEst A Q N Z ω) =
      fun ω ↦ ProbabilityTheory.hutchinsonSampleEst (Polynomial.aeval A Q) N Z ω from rfl]
  exact integral_hutchinsonSampleEst_eq_trace_of_single hN (Polynomial.aeval A Q)
    (fun s ↦ integrable_hutchinsonEst (Polynomial.aeval A Q) (hindep s)
      (fun i ↦ (hsub s i).integrable) (fun i ↦ ((hsub s i).memLp 2).integrable_sq))
    (fun s ↦ ProbabilityTheory.integral_hutchinsonEst_eq_trace_gaussian
      (Polynomial.aeval A Q) (hindep s) (hZ s))

end HutchinsonKrylov

/-! ### 3. Spectral Approximation Transfer and Complexity Reduction -/

section SpectralReduction

private lemma aeval_eq_cfc_eval {d : ℕ} (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (Q : ℝ[X]) :
    Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q =
      cfc (fun t ↦ Q.eval t) (A : Matrix (Fin d) (Fin d) ℝ) :=
  (cfc_polynomial Q (A : Matrix (Fin d) (Fin d) ℝ)
    (isHermitian_iff_isSelfAdjoint.mpr A.2).isSelfAdjoint).symm

/-- **Trace error transfer** (Section 2.2.2): if every eigenvalue of a symmetric matrix `A`
lies in `s : Set ℝ` and `|Q.eval t - f t| ≤ ε` on `s` (`0 ≤ ε`), then
`|(aeval A Q).trace - traceSpectralFun f A| ≤ d * ε`. -/
theorem abs_trace_aeval_sub_traceSpectralFun_le {d : ℕ}
    (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (Q : ℝ[X]) (f : ℝ → ℝ)
    {s : Set ℝ} {ε : ℝ}
    (hspec : ∀ i : Fin d, (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ s)
    (hε : ∀ t ∈ s, |Q.eval t - f t| ≤ ε) :
    |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
        Matrix.traceSpectralFun f A| ≤ (d : ℝ) * ε := by
  have hA : (A : Matrix (Fin d) (Fin d) ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  rw [aeval_eq_cfc_eval A Q, hA.trace_cfc (fun t ↦ Q.eval t),
    Matrix.traceSpectralFun_eq_sum_eigenvalues f A, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |Q.eval (hA.eigenvalues i) - f (hA.eigenvalues i)|
      ≤ ∑ _i : Fin d, ε := Finset.sum_le_sum fun i _ ↦ hε _ (hspec i)
    _ = (d : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Quadratic form error transfer** (Section 2.2.2): if every eigenvalue of symmetric `A`
lies in `s : Set ℝ` and `|Q.eval t - f t| ≤ ε` on `s`, then for every `z : Fin d → ℝ`,
`|z ⬝ᵥ (aeval A Q *ᵥ z) - z ⬝ᵥ (cfc f A *ᵥ z)| ≤ ε * (z ⬝ᵥ z)`. -/
theorem abs_dotProduct_aeval_sub_cfc_le {d : ℕ}
    (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (Q : ℝ[X]) (f : ℝ → ℝ)
    {s : Set ℝ} {ε : ℝ}
    (hspec : ∀ i : Fin d, (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ s)
    (hε : ∀ t ∈ s, |Q.eval t - f t| ≤ ε) (z : Fin d → ℝ) :
    |z ⬝ᵥ (Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q *ᵥ z) -
        z ⬝ᵥ (cfc f (A : Matrix (Fin d) (Fin d) ℝ) *ᵥ z)| ≤ ε * (z ⬝ᵥ z) := by
  have hA : (A : Matrix (Fin d) (Fin d) ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  have hinner_q :
      z ⬝ᵥ (Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q *ᵥ z) =
        RCLike.re ⟪(cfc (fun t ↦ Q.eval t) (A : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x,
          x⟫_ℝ := by
    rw [aeval_eq_cfc_eval A Q, RCLike.re_to_real, real_inner_comm]
    simpa [x, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.inner_toEuclideanCLM (cfc (fun t ↦ Q.eval t) (A : Matrix (Fin d) (Fin d) ℝ))
        x x).symm
  have hinner_f :
      z ⬝ᵥ (cfc f (A : Matrix (Fin d) (Fin d) ℝ) *ᵥ z) =
        RCLike.re ⟪(cfc f (A : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x, x⟫_ℝ := by
    rw [RCLike.re_to_real, real_inner_comm]
    simpa [x, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.inner_toEuclideanCLM (cfc f (A : Matrix (Fin d) (Fin d) ℝ)) x x).symm
  have hnorm_sq : ‖x‖ ^ 2 = z ⬝ᵥ z := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  rw [hinner_q, hinner_f, Matrix.re_inner_toEuclideanLin_cfc_eq_sum hA (fun t ↦ Q.eval t) x,
    Matrix.re_inner_toEuclideanLin_cfc_eq_sum hA f x, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |Q.eval (hA.eigenvalues i) * ‖⟪hA.eigenvectorBasis i, x⟫_ℝ‖ ^ 2 -
          f (hA.eigenvalues i) * ‖⟪hA.eigenvectorBasis i, x⟫_ℝ‖ ^ 2|
      = ∑ i : Fin d,
          |Q.eval (hA.eigenvalues i) - f (hA.eigenvalues i)| *
            ‖⟪hA.eigenvectorBasis i, x⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖⟪hA.eigenvectorBasis i, x⟫_ℝ‖)]
    _ ≤ ∑ i : Fin d, ε * ‖⟪hA.eigenvectorBasis i, x⟫_ℝ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hε _ (hspec i)) (sq_nonneg _)
    _ = ε * ∑ i : Fin d, ‖⟪hA.eigenvectorBasis i, x⟫_ℝ‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = ε * ‖x‖ ^ 2 := by rw [OrthonormalBasis.sum_sq_norm_inner_right]
    _ = ε * (z ⬝ᵥ z) := by rw [hnorm_sq]

/-- **Expected Hutchinson–Krylov bias bound** (Section 2.2.2): combining unbiasedness of
`hutchinsonKrylovEst` with the trace error transfer bound gives
`|E[hutchinsonKrylovEst A Q N Z] - traceSpectralFun f A| ≤ d * ε`. -/
theorem abs_integral_hutchinsonKrylovEst_sub_traceSpectralFun_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d N : ℕ} (hN : 0 < N)
    (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (Q : ℝ[X]) (f : ℝ → ℝ)
    {s : Set ℝ} {ε : ℝ}
    (hspec : ∀ i : Fin d, (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ s)
    (hε : ∀ t ∈ s, |Q.eval t - f t| ≤ ε)
    {Z : Fin N → Fin d → Ω → ℝ}
    (hindep : ∀ s' : Fin N, iIndepFun (Z s') P)
    (hint : ∀ s' i, Integrable (Z s' i) P)
    (hsq : ∀ s' i, Integrable (fun ω ↦ Z s' i ω ^ 2) P)
    (hmean : ∀ s' i, ∫ ω, Z s' i ω ∂P = 0)
    (hvar : ∀ s' i, ∫ ω, Z s' i ω ^ 2 ∂P = 1) :
    |∫ ω, hutchinsonKrylovEst (A : Matrix (Fin d) (Fin d) ℝ) Q N Z ω ∂P -
        Matrix.traceSpectralFun f A| ≤ (d : ℝ) * ε := by
  rw [integral_hutchinsonKrylovEst_eq_trace hN (A : Matrix (Fin d) (Fin d) ℝ) Q
    hindep hint hsq hmean hvar]
  exact abs_trace_aeval_sub_traceSpectralFun_le A Q f hspec hε

/-- Total matrix-vector-product (MVP) query count `N * D` for `N` probe vectors and degree `D`. -/
def hutchinsonKrylovMvpCost (N D : ℕ) : ℕ := N * D

/-- Definitional expansion of `hutchinsonKrylovMvpCost`. -/
lemma hutchinsonKrylovMvpCost_def (N D : ℕ) :
    hutchinsonKrylovMvpCost N D = N * D := by rfl

/-- Zero probe vectors require zero matrix-vector products. -/
@[simp, grind =]
lemma hutchinsonKrylovMvpCost_zero (D : ℕ) :
    hutchinsonKrylovMvpCost 0 D = 0 := by
  simp [hutchinsonKrylovMvpCost_def]

/-- **Complexity reduction to polynomial approximation** (Section 2.2.2,
`\label{sec:trace_to_poly_reduction}`): if `Q.natDegree ≤ D` with `(D : ℝ) ≤ C * g`, then
`(hutchinsonKrylovMvpCost N Q.natDegree : ℝ) ≤ C * ((N : ℝ) * g)` and for every probe vector
`z : Fin d → ℝ` (viewed as a `d × 1` column block), `Q(A) z ∈ K_{D + 1}(A, z)`. -/
theorem hutchinsonKrylovMvpCost_le_of_degree_le {d N D : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ D) {C g : ℝ} (hD : (D : ℝ) ≤ C * g) :
    (hutchinsonKrylovMvpCost N Q.natDegree : ℝ) ≤ C * ((N : ℝ) * g) ∧
      ∀ z : Fin d → ℝ,
        Polynomial.aeval A Q * Matrix.replicateCol (Fin 1) z ∈
          blockKrylovSubspace A (Matrix.replicateCol (Fin 1) z) (D + 1) := by
  refine ⟨?_, fun z ↦ aeval_mul_mem_blockKrylovSubspace A (Matrix.replicateCol (Fin 1) z) hQ⟩
  rw [hutchinsonKrylovMvpCost_def, Nat.cast_mul]
  have hQ_le : (Q.natDegree : ℝ) ≤ C * g := (Nat.cast_le.mpr hQ).trans hD
  calc (N : ℝ) * (Q.natDegree : ℝ)
      ≤ (N : ℝ) * (C * g) := mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg N)
    _ = C * ((N : ℝ) * g) := by ring

end SpectralReduction

/-! ### 4. Hutchinson–Krylov Trace Approximation Bounds for $A^{-1/2}$ and $A^{-1}$ -/

section TraceApproxBounds

private lemma traceSpectralFun_inv_sqrt_ge_card_div {d : ℕ}
    (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) {κ : ℝ}
    (hspec : ∀ i : Fin d,
      (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Icc (1 : ℝ) κ) :
    (d : ℝ) / Real.sqrt κ ≤
      Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A := by
  rw [Matrix.traceSpectralFun_eq_sum_eigenvalues]
  have hterm : ∀ i : Fin d,
      1 / Real.sqrt κ ≤
        ((isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i) ^ (-(1 / 2 : ℝ)) := by
    intro i
    have hi := hspec i
    have hi_pos : 0 < (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i :=
      lt_of_lt_of_le zero_lt_one hi.1
    rw [Real.rpow_neg hi_pos.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hi_pos) (Real.sqrt_le_sqrt hi.2)
  calc (d : ℝ) / Real.sqrt κ
      = ∑ _i : Fin d, 1 / Real.sqrt κ := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ i : Fin d,
          ((isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i

private lemma traceSpectralFun_inv_eq_trace_inv {d : ℕ}
    (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (hspec : ∀ i : Fin d,
      (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Ioi (0 : ℝ)) :
    Matrix.traceSpectralFun Inv.inv A = (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace := by
  have hA : (A : Matrix (Fin d) (Fin d) ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  have hpos : (A : Matrix (Fin d) (Fin d) ℝ).PosDef :=
    hA.posDef_iff_eigenvalues_pos.mpr hspec
  have hunit : IsUnit (A : Matrix (Fin d) (Fin d) ℝ) := hpos.isUnit
  have hc : cfc (fun x : ℝ ↦ x⁻¹) (A : Matrix (Fin d) (Fin d) ℝ) =
      (A : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact cfc_ringInverse_id (R := ℝ) (a := (A : Matrix (Fin d) (Fin d) ℝ))
      hunit hA.isSelfAdjoint
  rw [Matrix.traceSpectralFun_def, hc]

private lemma traceSpectralFun_inv_ge_card_div {d : ℕ}
    (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) {κ : ℝ}
    (hspec : ∀ i : Fin d,
      (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Icc (1 : ℝ) κ) :
    (d : ℝ) / κ ≤ Matrix.traceSpectralFun Inv.inv A := by
  rw [Matrix.traceSpectralFun_eq_sum_eigenvalues]
  have hterm : ∀ i : Fin d,
      1 / κ ≤ ((isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i)⁻¹ := by
    intro i
    have hi := hspec i
    have hi_pos : 0 < (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i :=
      lt_of_lt_of_le zero_lt_one hi.1
    rw [one_div]
    exact inv_anti₀ hi_pos hi.2
  calc (d : ℝ) / κ
      = ∑ _i : Fin d, 1 / κ := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ i : Fin d, ((isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i)⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ hterm i

/-- **Hutchinson–Krylov trace approximation for $A^{-1/2}$** (Sections 2.2.2 and 3.1):
for any $\kappa \ge 2$ and $0 < \delta < 1/2$, there exists a polynomial $Q \in \mathbb{R}[X]$ of
degree at most $12 \sqrt{\kappa} \ln(\kappa / \delta)$ such that for every dimension $d$ and every
symmetric matrix $A$ with eigenvalues in $[1, \kappa]$, both the additive trace error bound
$\le d \delta / \sqrt{\kappa}$ and the relative error bound $\le \delta \, \mathrm{tr}(A^{-1/2})$
hold. -/
theorem exists_hutchinsonKrylov_approx_inv_sqrt {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∃ Q : ℝ[X],
      (Q.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) ∧
      ∀ {d : ℕ} (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)),
        (∀ i : Fin d,
          (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Icc (1 : ℝ) κ) →
        |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
            Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A| ≤
          (d : ℝ) * (δ / Real.sqrt κ) ∧
        |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
            Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A| ≤
          δ * Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A := by
  obtain ⟨Q, hQ_deg, hQ_err⟩ := exists_poly_approx_inv_sqrt_explicit hκ hδ0 hδ1
  refine ⟨Q, hQ_deg, fun {d} A hspec ↦ ?_⟩
  have hadd :
      |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
          Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A| ≤
        (d : ℝ) * (δ / Real.sqrt κ) :=
    abs_trace_aeval_sub_traceSpectralFun_le A Q (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) hspec hQ_err
  have hlb := traceSpectralFun_inv_sqrt_ge_card_div A hspec
  have hmul : (d : ℝ) * (δ / Real.sqrt κ) = δ * ((d : ℝ) / Real.sqrt κ) := by ring
  exact ⟨hadd, hadd.trans (hmul ▸ mul_le_mul_of_nonneg_left hlb hδ0.le)⟩

/-- **Hutchinson–Krylov trace approximation for $A^{-1}$** (Sections 2.2.2 and 3.2):
for any $\kappa \ge 2$ and $0 < \delta < 1/2$, there exists a polynomial $Q \in \mathbb{R}[X]$ of
degree at most $12 \sqrt{\kappa} \ln(\kappa / \delta)$ such that for every dimension $d$ and every
symmetric matrix $A$ with eigenvalues in $[1, \kappa]$,
`traceSpectralFun Inv.inv A = (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace`, and both the additive
trace error bound $\le d \delta / \kappa$ and the relative error bound
$\le \delta \, \mathrm{tr}(A^{-1})$ hold. -/
theorem exists_hutchinsonKrylov_approx_inv {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∃ Q : ℝ[X],
      (Q.natDegree : ℝ) ≤ 12 * Real.sqrt κ * Real.log (κ / δ) ∧
      ∀ {d : ℕ} (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)),
        (∀ i : Fin d,
          (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Icc (1 : ℝ) κ) →
        Matrix.traceSpectralFun Inv.inv A = (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ∧
        |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
            (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace| ≤ (d : ℝ) * (δ / κ) ∧
        |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
            (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace| ≤
          δ * (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace := by
  obtain ⟨Q, hQ_deg, hQ_err⟩ := exists_poly_approx_inv_explicit hκ hδ0 hδ1
  refine ⟨Q, hQ_deg, fun {d} A hspec ↦ ?_⟩
  have hpos_spec : ∀ i : Fin d,
      (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Ioi (0 : ℝ) :=
    fun i ↦ lt_of_lt_of_le zero_lt_one (hspec i).1
  have htr : Matrix.traceSpectralFun Inv.inv A = (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace :=
    traceSpectralFun_inv_eq_trace_inv A hpos_spec
  have hadd :
      |(Polynomial.aeval (A : Matrix (Fin d) (Fin d) ℝ) Q).trace -
          (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace| ≤ (d : ℝ) * (δ / κ) := by
    rw [← htr]
    exact abs_trace_aeval_sub_traceSpectralFun_le A Q Inv.inv hspec hQ_err
  have hlb : (d : ℝ) / κ ≤ (A : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace :=
    htr ▸ traceSpectralFun_inv_ge_card_div A hspec
  have hmul : (d : ℝ) * (δ / κ) = δ * ((d : ℝ) / κ) := by ring
  exact ⟨htr, hadd, hadd.trans (hmul ▸ mul_le_mul_of_nonneg_left hlb hδ0.le)⟩

end TraceApproxBounds

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete non-scalar $2 \times 2$ SPD witness `A = diag(1, 2)` with `κ = 2` and `δ = 1 / 4`,
verifying all hypotheses of the Block Krylov polynomial approximation, spectral error transfer, and
trace-approximation theorems jointly. -/
theorem exists_blockKrylov_trace_approx_witness :
    ∃ (A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)) (Q_half Q_inv : ℝ[X]),
      A.1 = Matrix.diagonal ![1, 2] ∧
      (∀ i : Fin 2,
        (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Icc (1 : ℝ) 2) ∧
      (Q_half.natDegree : ℝ) ≤ 12 * Real.sqrt 2 * Real.log (2 / (1 / 4 : ℝ)) ∧
      |(Polynomial.aeval (A : Matrix (Fin 2) (Fin 2) ℝ) Q_half).trace -
          Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A| ≤
        (1 / 4 : ℝ) * Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) A ∧
      (Q_inv.natDegree : ℝ) ≤ 12 * Real.sqrt 2 * Real.log (2 / (1 / 4 : ℝ)) ∧
      |(Polynomial.aeval (A : Matrix (Fin 2) (Fin 2) ℝ) Q_inv).trace -
          (A : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.trace| ≤
        (1 / 4 : ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.trace ∧
      ∀ z : Fin 2 → ℝ,
        Polynomial.aeval (A : Matrix (Fin 2) (Fin 2) ℝ) Q_inv * Matrix.replicateCol (Fin 1) z ∈
          blockKrylovSubspace (A : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.replicateCol (Fin 1) z)
            (Q_inv.natDegree + 1) := by
  let A_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA_herm : A_mat.IsHermitian := Matrix.isHermitian_diagonal ![1, 2]
  let A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨A_mat, Matrix.isHermitian_iff_isSelfAdjoint.mp hA_herm⟩
  have heig : ∀ i : Fin 2,
      (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues i ∈ Set.Icc (1 : ℝ) 2 := by
    intro i
    have hmem := (isHermitian_iff_isSelfAdjoint.mpr A.2).eigenvalues_mem_spectrum_real i
    change _ ∈ spectrum ℝ A_mat at hmem
    rw [spectrum_diagonal] at hmem
    rcases hmem with ⟨j, hj⟩
    rw [← hj]
    fin_cases j <;> simp [Set.mem_Icc]
  obtain ⟨Q_half, hQ_half_deg, hQ_half⟩ :=
    exists_hutchinsonKrylov_approx_inv_sqrt (κ := 2) (δ := 1 / 4)
      le_rfl (by norm_num) (by norm_num)
  obtain ⟨Q_inv, hQ_inv_deg, hQ_inv⟩ :=
    exists_hutchinsonKrylov_approx_inv (κ := 2) (δ := 1 / 4) le_rfl (by norm_num) (by norm_num)
  exact ⟨A, Q_half, Q_inv, rfl, heig, hQ_half_deg, (hQ_half A heig).2, hQ_inv_deg,
    (hQ_inv A heig).2.2, fun z ↦
      aeval_mul_mem_blockKrylovSubspace A_mat (Matrix.replicateCol (Fin 1) z) le_rfl⟩

end Witness

end Papers.arxiv_2506_22701
