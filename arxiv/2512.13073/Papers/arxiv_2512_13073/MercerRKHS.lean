module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jocelyn Nembé, "Spectral Equivariance and
   Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal
   Polynomial and Kernel Estimation", arXiv:2512.13073 (v1), https://arxiv.org/abs/2512.13073.
   Original paper copyright (c) 2025 Jocelyn Nembé, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Statistics.Nonparametric.ProjectionEstimator
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis

import PaperLib.Analysis.SpecialFunctions.Mehler

/-!
# Base Mercer RKHS, Orthogonal Polynomial Systems, and Spectral Truncation

This module formalizes the foundational orthogonal-polynomial, Hilbert–Schmidt integral-operator,
Mercer reproducing kernel Hilbert space (RKHS), and finite-rank spectral projection theory from
Section 2, Section 4.1, and Section 5.1 of Jocelyn Nembé, *Spectral Equivariance and Geometric
Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal Polynomial and
Kernel Estimation* (`arXiv:2512.13073v1`):

1. **Gram–Schmidt existence, uniqueness up to sign, and classical families**: recursive
   Gram–Schmidt construction `Papers.«arxiv-2512.13073».gramSchmidtOrthonormalPoly` of exact-degree
   orthonormal
   polynomial systems with positive leading coefficients for nondegenerate finite-moment measures,
   uniqueness up to sign `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_unique_sign`, and
   concrete
   instantiations for Hermite, Legendre, Laguerre, and Jacobi polynomial systems.
2. **Classical orthogonal polynomial series estimators and Sobolev MISE rates**:
   `Papers.«arxiv-2512.13073».polySeriesEstimator`, exact finite-sample Parseval mean integrated
   squared error decomposition `Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise`,
   minimax-optimal bounded-density polynomial Sobolev rate $O(n^{-2s/(2s+1)})$ via
   `Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise_le_rpow_of_sobolev`, and its
   unconditional Gaussian–Hermite non-vacuity witness
`Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise_le_rpow_of_sobolev_nonvacuity_witness`.
3. **Product $L^2(\mu \otimes \mu)$ outer products, spectral kernels, and Hilbert–Schmidt
   operators**: `Papers.«arxiv-2512.13073».outerLp`, convergent spectral kernel
   `Papers.«arxiv-2512.13073».mercerKernelLp`,
   Hilbert–Schmidt integral operator `Papers.«arxiv-2512.13073».hsIntegralOp`, compactness,
   self-adjointness,
   positivity, eigenfunction equations $T_e P_k = \lambda_k P_k$, and $L^2(\mu)$ spectral series.
4. **Canonical `Mathlib` `RKHS` realization of Mercer spaces**:
`Papers.«arxiv-2512.13073».mercerEval`,
   automatic $L^2(\mu)$-orthonormal injectivity
   `Papers.«arxiv-2512.13073».mercerEval_injective_of_l2_orthonormal`,
   the Hilbert space `Papers.«arxiv-2512.13073».MercerSpace` carrying a genuine `RKHS` instance with
   weighted
   $\ell^2$ inner product $\sum_k \theta_k \phi_k / \lambda_k$ and reproducing kernel
   $K_e(x, y) = \sum_k \lambda_k \varphi_k(x) \varphi_k(y)$, and a concrete Mehler–Hermite RKHS
   instantiation `Papers.«arxiv-2512.13073».HermiteMercerSpace`.
5. **Spectral truncation as orthogonal projection**: finite-rank truncation operator
   `Papers.«arxiv-2512.13073».spectralTruncation` onto `Papers.«arxiv-2512.13073».finiteEigenSpan`,
   identification with
   `Submodule.starProjection` (`Papers.«arxiv-2512.13073».spectralTruncation_eq_starProjection`),
   self-adjointness,
   idempotence, contractivity, best-$L^2$ approximation, and strong convergence to the identity.

## Main declarations

* `Papers.«arxiv-2512.13073».gramSchmidtOrthonormalPoly`,
  `Papers.«arxiv-2512.13073».exists_isOrthonormalPolySystem`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_unique_sign`,
  `Papers.«arxiv-2512.13073».exists_sign_of_isOrthonormalPolySystem`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_eq_of_leadingCoeff_pos`.
* `Papers.«arxiv-2512.13073».orthonormalHermitePoly`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_orthonormalHermitePoly`,
  `Papers.«arxiv-2512.13073».coeFn_gaussianHermiteHilbertBasis_eq_orthonormalHermitePoly`,
  `Papers.«arxiv-2512.13073».orthonormalLegendreUnitPoly`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_orthonormalLegendreUnitPoly`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_scaledLegendrePoly_uniform`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_orthonormalLaguerrePoly`,
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_orthonormalJacobiPoly`.
* `Papers.«arxiv-2512.13073».polySeriesEstimator`,
  `Papers.«arxiv-2512.13073».isL2OrthonormalOn_eval_of_isOrthonormalPolySystem`,
  `Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise`,
  `Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise_le_rpow_of_sobolev`,
`Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise_le_rpow_of_sobolev_nonvacuity_witness`.
* `Papers.«arxiv-2512.13073».outerLp`, `Papers.«arxiv-2512.13073».inner_outerLp`,
  `Papers.«arxiv-2512.13073».norm_outerLp`,
  `Papers.«arxiv-2512.13073».orthonormal_outerLp_diag`, `Papers.«arxiv-2512.13073».mercerKernelLp`,
  `Papers.«arxiv-2512.13073».hasSum_mercerKernelLp`,
  `Papers.«arxiv-2512.13073».norm_mercerKernelLp_sq`.
* `Papers.«arxiv-2512.13073».hsIntegralOp`, `Papers.«arxiv-2512.13073».coeFn_hsIntegralOp`,
  `Papers.«arxiv-2512.13073».isCompactOperator_hsIntegralOp`,
  `Papers.«arxiv-2512.13073».isSelfAdjoint_hsIntegralOp_of_symm`,
  `Papers.«arxiv-2512.13073».hsIntegralOp_apply_basis`,
  `Papers.«arxiv-2512.13073».hasSum_hsIntegralOp_apply`,
  `Papers.«arxiv-2512.13073».isSelfAdjoint_hsIntegralOp_of_mercer`,
  `Papers.«arxiv-2512.13073».isPositive_hsIntegralOp_of_mercer`.
* `Papers.«arxiv-2512.13073».mercerEval`,
  `Papers.«arxiv-2512.13073».mercerEval_injective_of_l2_orthonormal`,
  `Papers.«arxiv-2512.13073».MercerSpace`, `Papers.«arxiv-2512.13073».MercerSpace.coeff`,
  `Papers.«arxiv-2512.13073».MercerSpace.inner_eq_tsum_div`,
  `Papers.«arxiv-2512.13073».MercerSpace.summable_sq_div`,
  `Papers.«arxiv-2512.13073».MercerSpace.apply_eq_tsum`,
  `Papers.«arxiv-2512.13073».MercerSpace.kernel_apply_one`,
  `Papers.«arxiv-2512.13073».HermiteMercerSpace`,
  `Papers.«arxiv-2512.13073».hermiteMercerSpace_kernel_apply_one`.
* `Papers.«arxiv-2512.13073».spectralTruncation`, `Papers.«arxiv-2512.13073».finiteEigenSpan`,
  `Papers.«arxiv-2512.13073».spectralTruncation_eq_starProjection`,
  `Papers.«arxiv-2512.13073».isSelfAdjoint_spectralTruncation`,
  `Papers.«arxiv-2512.13073».spectralTruncation_idem`,
  `Papers.«arxiv-2512.13073».norm_spectralTruncation_le`,
  `Papers.«arxiv-2512.13073».norm_sub_spectralTruncation_le_of_mem`,
  `Papers.«arxiv-2512.13073».tendsto_spectralTruncation_atTop`.

## Source correspondence

* `\label{sec:orthopoly}` (Section 2.1, orthonormal polynomial bases and classical examples):
  `Papers.«arxiv-2512.13073».gramSchmidtOrthonormalPoly` through
  `Papers.«arxiv-2512.13073».isOrthonormalPolySystem_orthonormalJacobiPoly`.
* `\label{eq:series_estimator}` (Section 2.2, orthogonal series density estimator and Sobolev MISE):
  `Papers.«arxiv-2512.13073».polySeriesEstimator` through
`Papers.«arxiv-2512.13073».integral_polySeriesEstimator_mise_le_rpow_of_sobolev_nonvacuity_witness`.
* `\label{eq:mercer_kernel}` (Section 2.3, Mercer kernel and RKHS inner product):
  `Papers.«arxiv-2512.13073».mercerEval` through
  `Papers.«arxiv-2512.13073».hermiteMercerSpace_kernel_apply_one`.
* `\label{eq:integral_op}`, `\label{eq:eigen}`, `\label{eq:spectral_expansion}` (Section 2.3 and
  Section 4.1, Hilbert–Schmidt integral operator and $L^2(\mu \otimes \mu)$ spectral expansion):
  `Papers.«arxiv-2512.13073».outerLp` through
  `Papers.«arxiv-2512.13073».isPositive_hsIntegralOp_of_mercer`.
* `\label{eq:estimator_base}`, `\label{prop:projection_base}` (Section 2.3 and Section 5.1,
  spectral truncation as orthogonal projection onto $\mathrm{span}\{P_0, \ldots, P_K\}$):
  `Papers.«arxiv-2512.13073».spectralTruncation` through
  `Papers.«arxiv-2512.13073».coeFn_spectralTruncation_of_ae_eq_eval`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Polynomial ProbabilityTheory Set Submodule
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2512_13073

/-! ### Section 1: Gram–Schmidt Orthonormal Polynomials and Classical Families -/

section OrthonormalPolynomials

/-- Orthonormal polynomial sequence constructed recursively from the monomial basis `{X ^ k}` by
the Gram–Schmidt process with respect to `polyInner μ`. -/
def gramSchmidtOrthonormalPoly (μ : Measure ℝ) : ℕ → ℝ[X]
  | k =>
    let q : ℝ[X] := X ^ k - ∑ j ∈ (Finset.range k).attach,
      C (polyInner μ (X ^ k) (gramSchmidtOrthonormalPoly μ j.1)) *
        gramSchmidtOrthonormalPoly μ j.1
    C ((Real.sqrt (polyInner μ q q))⁻¹) * q
termination_by k => k
decreasing_by exact Finset.mem_range.mp j.2

/-- Recursive unfolding formula for `gramSchmidtOrthonormalPoly` over `Finset.range k`. -/
theorem gramSchmidtOrthonormalPoly_def (μ : Measure ℝ) (k : ℕ) :
    gramSchmidtOrthonormalPoly μ k =
      let q : ℝ[X] := X ^ k - ∑ j ∈ Finset.range k,
        C (polyInner μ (X ^ k) (gramSchmidtOrthonormalPoly μ j)) *
          gramSchmidtOrthonormalPoly μ j
      C ((Real.sqrt (polyInner μ q q))⁻¹) * q := by
  rw [gramSchmidtOrthonormalPoly]; dsimp only
  rw [Finset.sum_attach (Finset.range k) fun j ↦
    C (polyInner μ (X ^ k) (gramSchmidtOrthonormalPoly μ j)) * gramSchmidtOrthonormalPoly μ j]

private lemma monic_sub_of_natDegree_lt {k : ℕ} {r : ℝ[X]} (hr : r = 0 ∨ r.natDegree < k) :
    ((X : ℝ[X]) ^ k - r).Monic ∧ ((X : ℝ[X]) ^ k - r).natDegree = k := by
  have hX : ((X : ℝ[X]) ^ k).Monic := monic_X_pow k
  rcases hr with rfl | hrlt
  · simp [hX]
  · have hlt : r.degree < ((X : ℝ[X]) ^ k).degree :=
      degree_le_natDegree.trans_lt ((WithBot.coe_lt_coe.mpr hrlt).trans_eq (degree_X_pow k).symm)
    refine ⟨hX.sub_of_left hlt, ?_⟩
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa only [degree_neg] using hlt),
      natDegree_X_pow]

private lemma sum_C_mul_eq_zero_or_natDegree_lt {k : ℕ} {P : ℕ → ℝ[X]} {c : ℕ → ℝ}
    (hdeg : ∀ j < k, (P j).natDegree = j) :
    (∑ j ∈ Finset.range k, C (c j) * P j) = 0 ∨
      (∑ j ∈ Finset.range k, C (c j) * P j).natDegree < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · left; simp
  by_cases hzero : ∑ j ∈ Finset.range k, C (c j) * P j = 0; · exact Or.inl hzero
  right
  refine (natDegree_sum_le (Finset.range k) fun j ↦ C (c j) * P j).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hk, fun j hj ↦ ?_⟩
  have hjk : j < k := Finset.mem_range.mp hj
  exact natDegree_mul_le.trans_lt (by simp [hdeg j hjk, hjk])

private lemma gramSchmidtOrthonormalPoly_props {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hndeg : ∀ p : ℝ[X], polyInner μ p p = 0 → p = 0) :
    ∀ N : ℕ,
      (∀ k < N, (gramSchmidtOrthonormalPoly μ k).natDegree = k) ∧
      (∀ k < N, 0 < (gramSchmidtOrthonormalPoly μ k).leadingCoeff) ∧
      (∀ m < N, ∀ n < N,
        polyInner μ (gramSchmidtOrthonormalPoly μ m) (gramSchmidtOrthonormalPoly μ n) =
          if m = n then 1 else 0) := by
  intro N; induction N with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hdeg, hlc, horth⟩
    let q : ℝ[X] := X ^ k - ∑ j ∈ Finset.range k,
      C (polyInner μ (X ^ k) (gramSchmidtOrthonormalPoly μ j)) * gramSchmidtOrthonormalPoly μ j
    have hq : q.Monic ∧ q.natDegree = k :=
      monic_sub_of_natDegree_lt (sum_C_mul_eq_zero_or_natDegree_lt hdeg)
    have hqq_pos : 0 < polyInner μ q q :=
      lt_of_le_of_ne (polyInner_self_nonneg μ q) fun h0 ↦ hq.1.ne_zero (hndeg q h0.symm)
    let c : ℝ := (Real.sqrt (polyInner μ q q))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hqq_pos)
    have hPk : gramSchmidtOrthonormalPoly μ k = C c * q := gramSchmidtOrthonormalPoly_def μ k
    have hdeg_k : (gramSchmidtOrthonormalPoly μ k).natDegree = k := by
      rw [hPk, natDegree_C_mul hc_pos.ne', hq.2]
    have hlc_k : 0 < (gramSchmidtOrthonormalPoly μ k).leadingCoeff := by
      rw [hPk, leadingCoeff_mul, leadingCoeff_C, hq.1.leadingCoeff, mul_one]; exact hc_pos
    have hq_orth : ∀ j < k, polyInner μ q (gramSchmidtOrthonormalPoly μ j) = 0 := fun j hj ↦ by
      dsimp only [q]; rw [polyInner_sub_left hμ, polyInner_sum_left hμ]
      rw [Finset.sum_eq_single j
        (fun i hi hij ↦ by
          rw [polyInner_C_mul_left, horth i (Finset.mem_range.mp hi) j hj, ite_eq_right hij,
            mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hj)).elim)]
      rw [polyInner_C_mul_left, horth j hj j hj, ite_eq_left rfl, mul_one, sub_self]
    have hPk_self :
        polyInner μ (gramSchmidtOrthonormalPoly μ k) (gramSchmidtOrthonormalPoly μ k) = 1 := by
      rw [hPk, polyInner_C_mul_left, polyInner_C_mul_right]
      have hsq := Real.mul_self_sqrt hqq_pos.le
      dsimp only [c]; field_simp [(Real.sqrt_pos.mpr hqq_pos).ne']; linarith
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun m hm n hn ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [hdeg j hlt, hdeg_k]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [hlc j hlt, hlc_k]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | hmk_eq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnk | hnk_eq
      · exact horth m hmk n hnk
      · subst hnk_eq
        rw [ite_eq_right hmk.ne, polyInner_comm, hPk, polyInner_C_mul_left, hq_orth m hmk, mul_zero]
      · subst hmk_eq
        rw [ite_eq_right hnk.ne', hPk, polyInner_C_mul_left, hq_orth n hnk, mul_zero]
      · subst hmk_eq hnk_eq; simpa using hPk_self

/-- For a measure `μ` with finite moments of all orders and positive definite polynomial inner
product, `gramSchmidtOrthonormalPoly μ` is an orthonormal polynomial system. -/
theorem isOrthonormalPolySystem_gramSchmidtOrthonormalPoly {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hndeg : ∀ p : ℝ[X], polyInner μ p p = 0 → p = 0) :
    IsOrthonormalPolySystem μ (gramSchmidtOrthonormalPoly μ) := by
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ memLp_two_eval_of_hasFiniteMoments hμ (gramSchmidtOrthonormalPoly μ n),
    fun m n ↦ (gramSchmidtOrthonormalPoly_props hμ hndeg (max m n + 1)).2.2 m
      (Nat.lt_succ_of_le (le_max_left m n)) n (Nat.lt_succ_of_le (le_max_right m n))⟩

/-- The `k`-th Gram–Schmidt polynomial has exact natural degree `k`. -/
theorem natDegree_gramSchmidtOrthonormalPoly {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hndeg : ∀ p : ℝ[X], polyInner μ p p = 0 → p = 0) (k : ℕ) :
    (gramSchmidtOrthonormalPoly μ k).natDegree = k :=
  (gramSchmidtOrthonormalPoly_props hμ hndeg (k + 1)).1 k (Nat.lt_succ_self k)

/-- The `k`-th Gram–Schmidt polynomial has exact degree `(k : WithBot ℕ)`. -/
theorem degree_gramSchmidtOrthonormalPoly {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hndeg : ∀ p : ℝ[X], polyInner μ p p = 0 → p = 0) (k : ℕ) :
    (gramSchmidtOrthonormalPoly μ k).degree = (k : WithBot ℕ) := by
  rw [degree_eq_natDegree ((isOrthonormalPolySystem_gramSchmidtOrthonormalPoly hμ hndeg).ne_zero k),
    natDegree_gramSchmidtOrthonormalPoly hμ hndeg k]

/-- Every Gram–Schmidt orthonormal polynomial has strictly positive leading coefficient. -/
theorem leadingCoeff_gramSchmidtOrthonormalPoly_pos {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hndeg : ∀ p : ℝ[X], polyInner μ p p = 0 → p = 0) (k : ℕ) :
    0 < (gramSchmidtOrthonormalPoly μ k).leadingCoeff :=
  (gramSchmidtOrthonormalPoly_props hμ hndeg (k + 1)).2.1 k (Nat.lt_succ_self k)

/-- **Gram–Schmidt existence of orthonormal polynomials**: if `μ` has finite moments of all orders
and `polyInner μ` is nondegenerate on `ℝ[X]`, there exists an orthonormal polynomial system `P` of
exact degrees `natDegree (P k) = k` with positive leading coefficients. -/
theorem exists_isOrthonormalPolySystem {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hndeg : ∀ p : ℝ[X], polyInner μ p p = 0 → p = 0) :
    ∃ P : ℕ → ℝ[X], IsOrthonormalPolySystem μ P ∧ (∀ k, (P k).natDegree = k) ∧
      ∀ k, 0 < (P k).leadingCoeff :=
  ⟨gramSchmidtOrthonormalPoly μ, isOrthonormalPolySystem_gramSchmidtOrthonormalPoly hμ hndeg,
    natDegree_gramSchmidtOrthonormalPoly hμ hndeg,
    leadingCoeff_gramSchmidtOrthonormalPoly_pos hμ hndeg⟩

private lemma eq_sum_range_of_natDegree_eq {P : ℕ → ℝ[X]} (hP_ne : ∀ k, P k ≠ 0)
    (hdegP : ∀ k, (P k).natDegree = k) :
    ∀ (n : ℕ) (f : ℝ[X]), f.natDegree ≤ n →
      ∃ c : ℕ → ℝ, f = ∑ j ∈ Finset.range (n + 1), C (c j) * P j := by
  intro n; induction n with
  | zero =>
    intro f hf
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hf
    have hP0C : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdegP 0)
    have hP0_ne : (P 0).coeff 0 ≠ 0 := fun h0 ↦ hP_ne 0 (hP0C.trans (by simp [h0]))
    let a₀ : ℝ := f.coeff 0 / (P 0).coeff 0
    refine ⟨fun _ ↦ a₀, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, hP0C, ← map_mul]
    dsimp only [a₀]; rw [div_mul_cancel₀ _ hP0_ne, ← hfC]
  | succ m ih =>
    intro f hf
    let a : ℝ := f.coeff (m + 1) / (P (m + 1)).leadingCoeff
    let g : ℝ[X] := f - C a * P (m + 1)
    have hg_deg : g.natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      dsimp only [g]; rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hjm | hgt
      · subst hjm
        have hlc_ne : (P (m + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hP_ne (m + 1))
        have hcj : (P (m + 1)).coeff (m + 1) = (P (m + 1)).leadingCoeff := by
          rw [← Polynomial.coeff_natDegree, hdegP (m + 1)]
        rw [hcj]; dsimp only [a]; rw [div_mul_cancel₀ _ hlc_ne, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hgt),
          coeff_eq_zero_of_natDegree_lt (by rw [hdegP (m + 1)]; exact hgt), mul_zero, sub_zero]
    obtain ⟨c₀, hg_eq⟩ := ih g hg_deg
    refine ⟨fun j ↦ if j = m + 1 then a else c₀ j, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left rfl]
    have hsum_eq : ∑ j ∈ Finset.range (m + 1), C (if j = m + 1 then a else c₀ j) * P j =
        ∑ j ∈ Finset.range (m + 1), C (c₀ j) * P j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_range.mp hj).ne]
    rw [hsum_eq, ← hg_eq]; dsimp only [g]; abel

/-- **Uniqueness of orthonormal polynomial systems up to sign (scalar factor form)**: any two
exact-degree orthonormal polynomial systems `P` and `Q` with respect to `μ` satisfy
`Q k = C s * P k` with `|s| = 1` at every degree `k`. -/
theorem exists_sign_of_isOrthonormalPolySystem {μ : Measure ℝ} {P Q : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdegP : ∀ k, (P k).natDegree = k)
    (hQ : IsOrthonormalPolySystem μ Q) (hdegQ : ∀ k, (Q k).natDegree = k) (k : ℕ) :
    ∃ s : ℝ, |s| = 1 ∧ Q k = C s * P k := by
  obtain ⟨c, hQk⟩ := eq_sum_range_of_natDegree_eq hP.ne_zero hdegP k (Q k) (hdegQ k).le
  have hc_lt : ∀ j < k, c j = 0 := fun j hjk ↦ by
    obtain ⟨d, hPj⟩ := eq_sum_range_of_natDegree_eq hQ.ne_zero hdegQ j (P j) (hdegP j).le
    have hcj : polyInner μ (Q k) (P j) = c j := by
      have h := polyInner_sum_eq_coeff hP (Finset.range (k + 1)) c j
      rwa [← hQk, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_lt hjk))] at h
    rw [← hcj, polyInner_comm, hPj, polyInner_sum_eq_coeff hQ (Finset.range (j + 1)) d k,
      ite_eq_right (by rw [Finset.mem_range]; omega)]
  have hQk_single : Q k = C (c k) * P k := by
    rw [hQk, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj ↦ by rw [hc_lt j (Finset.mem_range.mp hj), map_zero, zero_mul],
      zero_add]
  have hsq : c k ^ 2 = 1 := by
    have h1 := hQ.polyInner_self k
    rwa [hQk_single, polyInner_C_mul_left, polyInner_C_mul_right, hP.polyInner_self k, mul_one,
      ← sq] at h1
  refine ⟨c k, ?_, hQk_single⟩
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hsq, one_pow])

/-- **Uniqueness of orthonormal polynomial systems up to sign**: any two exact-degree orthonormal
polynomial systems `P` and `Q` with respect to `μ` satisfy `Q k = P k ∨ Q k = -P k` for all `k`. -/
theorem isOrthonormalPolySystem_unique_sign {μ : Measure ℝ} {P Q : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdegP : ∀ k, (P k).natDegree = k)
    (hQ : IsOrthonormalPolySystem μ Q) (hdegQ : ∀ k, (Q k).natDegree = k) (k : ℕ) :
    Q k = P k ∨ Q k = -P k := by
  obtain ⟨s, hs, hQk⟩ := exists_sign_of_isOrthonormalPolySystem hP hdegP hQ hdegQ k
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · left; simpa using hQk
  · right; simp [hQk]

/-- Two exact-degree orthonormal polynomial systems with positive leading coefficients coincide. -/
theorem isOrthonormalPolySystem_eq_of_leadingCoeff_pos {μ : Measure ℝ} {P Q : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdegP : ∀ k, (P k).natDegree = k)
    (hlcP : ∀ k, 0 < (P k).leadingCoeff)
    (hQ : IsOrthonormalPolySystem μ Q) (hdegQ : ∀ k, (Q k).natDegree = k)
    (hlcQ : ∀ k, 0 < (Q k).leadingCoeff) : Q = P := by
  funext k
  rcases isOrthonormalPolySystem_unique_sign hP hdegP hQ hdegQ k with h | h
  · exact h
  · exfalso; have hq := hlcQ k; rw [h, leadingCoeff_neg] at hq; linarith [hlcP k]

/-! #### Classical Orthonormal Polynomial Families -/

/-- The `k`-th orthonormal probabilists' Hermite polynomial `(k!)^{-1/2} H_k(X)` over `ℝ`. -/
def orthonormalHermitePoly (k : ℕ) : ℝ[X] :=
  C ((Real.sqrt (k.factorial : ℝ))⁻¹) * TauCeti.hermiteℝ k

/-- Definitional expansion of `orthonormalHermitePoly`. -/
theorem orthonormalHermitePoly_def (k : ℕ) :
    orthonormalHermitePoly k = C ((Real.sqrt (k.factorial : ℝ))⁻¹) * TauCeti.hermiteℝ k := by rfl

@[simp, grind =] theorem eval_orthonormalHermitePoly (k : ℕ) (x : ℝ) :
    (orthonormalHermitePoly k).eval x =
      (Real.sqrt (k.factorial : ℝ))⁻¹ * (TauCeti.hermiteℝ k).eval x := by
  simp [orthonormalHermitePoly_def]

/-- Exact natural degree of `orthonormalHermitePoly k`. -/
@[simp] theorem natDegree_orthonormalHermitePoly (k : ℕ) :
    (orthonormalHermitePoly k).natDegree = k := by
  have hc : (Real.sqrt (k.factorial : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne'
  apply natDegree_eq_of_degree_eq_some
  rw [orthonormalHermitePoly_def, degree_C_mul hc, TauCeti.degree_hermiteℝ]

/-- The standard Gaussian measure `gaussianReal 0 1` on `ℝ` has finite moments of all orders. -/
theorem hasFiniteMoments_gaussianReal_zero_one : HasFiniteMoments (gaussianReal 0 1) :=
  hasFiniteMoments_iff.mpr fun n ↦ TauCeti.integrable_pow_gaussianReal 0 1 n

/-- **Hermite orthonormality**: `orthonormalHermitePoly` forms an orthonormal polynomial system
with respect to the standard Gaussian measure `gaussianReal 0 1`. -/
theorem isOrthonormalPolySystem_orthonormalHermitePoly :
    IsOrthonormalPolySystem (gaussianReal 0 1) orthonormalHermitePoly := by
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ memLp_two_eval_of_hasFiniteMoments hasFiniteMoments_gaussianReal_zero_one _,
    fun m n ↦ ?_⟩
  rw [polyInner_def]
  have hpt : (fun x : ℝ ↦ (orthonormalHermitePoly m).eval x * (orthonormalHermitePoly n).eval x) =
      fun x ↦ ((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹) *
        (aeval x (Polynomial.hermite m) * aeval x (Polynomial.hermite n)) := funext fun x ↦ by
    rw [eval_orthonormalHermitePoly, eval_orthonormalHermitePoly, TauCeti.eval_hermiteℝ,
      TauCeti.eval_hermiteℝ]; ring
  rw [hpt, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne', mul_one,
      inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
  · ring

/-- Element-level identification between `TauCeti.gaussianHermiteHilbertBasis ℝ k` and polynomial
evaluation of `orthonormalHermitePoly k`. -/
theorem coeFn_gaussianHermiteHilbertBasis_eq_orthonormalHermitePoly (k : ℕ) :
    ⇑(TauCeti.gaussianHermiteHilbertBasis ℝ k) =ᵐ[gaussianReal 0 1]
      fun x ↦ (orthonormalHermitePoly k).eval x := by
  filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ k] with x hx
  rw [hx, Algebra.algebraMap_self, RingHom.id_apply, eval_orthonormalHermitePoly,
    TauCeti.eval_hermiteℝ, div_eq_inv_mul]

/-- The `k`-th orthonormal Legendre polynomial on `([-1, 1], dx)`, realized as
`Polynomial.orthonormalJacobiPoly 0 0 k`. -/
def orthonormalLegendreUnitPoly (k : ℕ) : ℝ[X] := Polynomial.orthonormalJacobiPoly 0 0 k

/-- Definitional expansion of `orthonormalLegendreUnitPoly`. -/
theorem orthonormalLegendreUnitPoly_def (k : ℕ) :
    orthonormalLegendreUnitPoly k = Polynomial.orthonormalJacobiPoly 0 0 k := by rfl

@[simp, grind =] theorem eval_orthonormalLegendreUnitPoly (k : ℕ) (x : ℝ) :
    (orthonormalLegendreUnitPoly k).eval x = (Polynomial.orthonormalJacobiPoly 0 0 k).eval x := by
  rfl

/-- Exact natural degree of `orthonormalLegendreUnitPoly k`. -/
@[simp] theorem natDegree_orthonormalLegendreUnitPoly (k : ℕ) :
    (orthonormalLegendreUnitPoly k).natDegree = k :=
  Polynomial.natDegree_orthonormalJacobiPoly (by norm_num) (by norm_num) k

/-- **Jacobi orthonormality**: for `-1 < α` and `-1 < β`, `Polynomial.orthonormalJacobiPoly α β`
forms an orthonormal polynomial system with respect to `Polynomial.jacobiMeasure α β`. -/
theorem isOrthonormalPolySystem_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsOrthonormalPolySystem (Polynomial.jacobiMeasure α β)
      (Polynomial.orthonormalJacobiPoly α β) := by
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ Polynomial.memLp_two_eval_jacobiMeasure hα hβ _, fun m n ↦ ?_⟩
  rw [polyInner_def]; exact Polynomial.integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hβ m n

/-- **Legendre orthonormality (`jacobiMeasure 0 0` form)**: `orthonormalLegendreUnitPoly` forms an
orthonormal polynomial system with respect to `Polynomial.jacobiMeasure 0 0`. -/
theorem isOrthonormalPolySystem_orthonormalLegendreUnitPoly :
    IsOrthonormalPolySystem (Polynomial.jacobiMeasure 0 0) orthonormalLegendreUnitPoly :=
  isOrthonormalPolySystem_orthonormalJacobiPoly (by norm_num) (by norm_num)

private lemma jacobiMeasure_zero_zero_eq_restrict_Icc :
    Polynomial.jacobiMeasure 0 0 = volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  rw [Polynomial.jacobiMeasure_def]
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (Polynomial.jacobiWeight 0 0 x)) = 1 := funext fun x ↦ by
    rw [Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    rfl
  rw [hw, withDensity_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **Legendre orthonormality (Lebesgue restriction form)**: `orthonormalLegendreUnitPoly` is
orthonormal with respect to `volume.restrict (Set.Icc (-1 : ℝ) 1)`. -/
theorem isOrthonormalPolySystem_orthonormalLegendreUnitPoly_restrict :
    IsOrthonormalPolySystem (volume.restrict (Set.Icc (-1 : ℝ) 1)) orthonormalLegendreUnitPoly :=
  jacobiMeasure_zero_zero_eq_restrict_Icc ▸ isOrthonormalPolySystem_orthonormalLegendreUnitPoly

/-- **Scaled Legendre orthonormality on the uniform probability measure on `[-1, 1]`**:
`√2 · P_k` forms an orthonormal polynomial system with respect to
`(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)`. -/
theorem isOrthonormalPolySystem_scaledLegendrePoly_uniform :
    IsOrthonormalPolySystem ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1))
      (fun k ↦ C (Real.sqrt 2) * Polynomial.orthonormalJacobiPoly 0 0 k) := by
  let μ₀ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hL := isOrthonormalPolySystem_orthonormalLegendreUnitPoly_restrict
  have hfin : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • μ₀) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num)
      (by dsimp only [μ₀]; rw [Measure.restrict_apply_univ, Real.volume_Icc];
          exact ENNReal.ofReal_lt_top)⟩
  have hmom : HasFiniteMoments ((2 : ℝ≥0∞)⁻¹ • μ₀) :=
    hasFiniteMoments_of_ae_abs_le (R := 1) <|
      Measure.ae_smul_measure
        ((ae_restrict_mem (μ := volume) (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc).mono
          fun _ hx ↦ abs_le.mpr hx) _
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ memLp_two_eval_of_hasFiniteMoments hmom _, fun m n ↦ ?_⟩
  rw [polyInner_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  have hpt : (fun x : ℝ ↦ (C (Real.sqrt 2) * Polynomial.orthonormalJacobiPoly 0 0 m).eval x *
        (C (Real.sqrt 2) * Polynomial.orthonormalJacobiPoly 0 0 n).eval x) =
      fun x ↦ 2 * ((orthonormalLegendreUnitPoly m).eval x *
        (orthonormalLegendreUnitPoly n).eval x) := funext fun x ↦ by
    simp only [eval_mul, eval_C, eval_orthonormalLegendreUnitPoly]
    calc Real.sqrt 2 * (Polynomial.orthonormalJacobiPoly 0 0 m).eval x *
          (Real.sqrt 2 * (Polynomial.orthonormalJacobiPoly 0 0 n).eval x)
        = (Real.sqrt 2 * Real.sqrt 2) * ((Polynomial.orthonormalJacobiPoly 0 0 m).eval x *
            (Polynomial.orthonormalJacobiPoly 0 0 n).eval x) := by ring
      _ = 2 * ((Polynomial.orthonormalJacobiPoly 0 0 m).eval x *
            (Polynomial.orthonormalJacobiPoly 0 0 n).eval x) := by
          rw [Real.mul_self_sqrt (by positivity)]
  rw [hpt, integral_const_mul, ← polyInner_def, hL.polyInner_eq m n]; ring

/-- **Laguerre orthonormality**: for `0 < r` and `0 < rate`,
`Polynomial.orthonormalLaguerrePoly r rate` forms an orthonormal polynomial system with respect to
`ProbabilityTheory.gammaMeasure r rate`. -/
theorem isOrthonormalPolySystem_orthonormalLaguerrePoly {r rate : ℝ}
    (hr : 0 < r) (hrate : 0 < rate) :
    IsOrthonormalPolySystem (gammaMeasure r rate) (Polynomial.orthonormalLaguerrePoly r rate) := by
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ (Lp.memLp (Polynomial.laguerreHilbertBasis ℝ hr hrate n)).ae_eq
    ((Polynomial.coeFn_laguerreHilbertBasis ℝ hr hrate n).mono fun x hx ↦ by simpa using hx),
    fun m n ↦ ?_⟩
  rw [polyInner_def]
  exact Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure hr hrate m n

end OrthonormalPolynomials

/-! ### Section 2: Classical Orthogonal Series Estimators and Sobolev MISE -/

section SeriesEstimator

/-- Classical orthogonal polynomial series density estimator truncated at degree `K`:
`x ↦ ∑ k ∈ Finset.range (K + 1), (n⁻¹ ∑ i, P_k(X_i)) * P_k(x)`. -/
def polySeriesEstimator {κ : Type*} [Fintype κ] (P : ℕ → ℝ[X]) (K : ℕ) (X : κ → ℝ) : ℝ → ℝ :=
  MeasureTheory.projectionEstimator (fun k x ↦ (P k).eval x) (Finset.range (K + 1)) X

/-- Unfolding lemma identifying `polySeriesEstimator` with `MeasureTheory.projectionEstimator`. -/
theorem polySeriesEstimator_def {κ : Type*} [Fintype κ] (P : ℕ → ℝ[X]) (K : ℕ) (X : κ → ℝ) :
    polySeriesEstimator P K X =
      MeasureTheory.projectionEstimator (fun k x ↦ (P k).eval x) (Finset.range (K + 1)) X := by rfl

@[simp, grind =] theorem polySeriesEstimator_apply {κ : Type*} [Fintype κ] (P : ℕ → ℝ[X]) (K : ℕ)
    (X : κ → ℝ) (x : ℝ) :
    polySeriesEstimator P K X x =
      ∑ k ∈ Finset.range (K + 1),
        MeasureTheory.empiricalFourierCoeff (fun j y ↦ (P j).eval y) X k * (P k).eval x := by
  rw [polySeriesEstimator_def, MeasureTheory.projectionEstimator_apply]

/-- Evaluation of any orthonormal polynomial system `P` is `IsL2OrthonormalOn` over every finite
index set `S : Finset ℕ`. -/
theorem isL2OrthonormalOn_eval_of_isOrthonormalPolySystem {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (S : Finset ℕ) :
    MeasureTheory.IsL2OrthonormalOn (fun k x ↦ (P k).eval x) S μ := by
  rw [MeasureTheory.isL2OrthonormalOn_iff]
  refine ⟨fun j _ ↦ hP.memLp j, fun j _ ↦ ?_, fun j _ k _ hjk ↦ ?_⟩
  · simpa only [polyInner_def, sq] using hP.polyInner_self j
  · simpa only [polyInner_def] using hP.polyInner_ne hjk

/-- Exact finite-sample Parseval bias–variance decomposition of Mean Integrated Squared Error
for `polySeriesEstimator` under pairwise independent observations from `f dμ`. -/
theorem integral_polySeriesEstimator_mise {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure ℝ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P) (K : ℕ)
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    {X : κ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) ν)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') ν)
    (hmap : ∀ i, ν.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hPQ : ∀ k ∈ Finset.range (K + 1),
      MemLp (fun y ↦ (P k).eval y) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    ∫ ω, (∫ y, (polySeriesEstimator P K (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂ν =
      (∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range (K + 1), (∫ y, f y * (P k).eval y ∂μ) ^ 2) +
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (K + 1),
            (∫ y, (P k).eval y ^ 2 * f y ∂μ - (∫ y, f y * (P k).eval y ∂μ) ^ 2) := by
  simp_rw [polySeriesEstimator_def]
  exact MeasureTheory.integral_projectionEstimator_mise
    (isL2OrthonormalOn_eval_of_isOrthonormalPolySystem hP (Finset.range (K + 1)))
    hf_meas hf_nn hf hX hindep hmap hPQ

/-- Minimax-optimal Sobolev polynomial rate $O(n^{-2s/(2s+1)})$ for `polySeriesEstimator`
under `μ`-a.e. bounded density `f ≤ᵐ[μ] M` (`0 ≤ M`) and ellipsoid radius `0 ≤ R`. -/
theorem integral_polySeriesEstimator_mise_le_rpow_of_sobolev {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {μ : Measure ℝ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P) {f : ℝ → ℝ} (hf_meas : AEMeasurable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * (P k).eval y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hsumm : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ s) ^ 2 * (∫ y, f y * (P k).eval y ∂μ) ^ 2))
    (hellip : ∑' k : ℕ, (((k : ℝ) + 1) ^ s) ^ 2 * (∫ y, f y * (P k).eval y ∂μ) ^ 2 ≤ R ^ 2)
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ᵐ y ∂μ, f y ≤ M) {X : κ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) ν) (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') ν)
    (hmap : ∀ i, ν.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    let K : ℕ := Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * s + 1))) - 1
    ∫ ω, (∫ y, (polySeriesEstimator P K (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂ν ≤
      (R ^ 2 + 2 * M) * (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) := by
  intro K; let r : ℝ := (Fintype.card κ : ℝ) ^ (1 / (2 * s + 1)); let N : ℕ := Nat.ceil r
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hcard_pos _
  rw [integral_polySeriesEstimator_mise hP K hf_meas hf_nn hf hX hindep hmap fun k _ ↦
      ((hP.memLp k).smul_measure ENNReal.ofReal_ne_top).mono_measure
        ((withDensity_mono (hf_le.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal hy)).trans_eq
          (withDensity_const _)), Nat.sub_add_cancel (Nat.ceil_pos.mpr hr_pos)]
  let θ : ℕ → ℝ := fun k ↦ ∫ y, f y * (P k).eval y ∂μ; let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ s
  have haN : 0 < a N := Real.rpow_pos_of_pos (by positivity) s
  have hbias : ∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range N, θ k ^ 2 ≤ R ^ 2 / a N ^ 2 := by
    rw [show ∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range N, θ k ^ 2 = ∑' m, θ (m + N) ^ 2 by
      linarith [hparseval.tsum_eq, hparseval.summable.sum_add_tsum_nat_add N]]
    have hle := ((summable_nat_add_iff N).mpr hparseval.summable).tsum_le_tsum (fun m : ℕ ↦ by
      have ham : a N ≤ a (m + N) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N m) 1) hs.le
      rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos haN), mul_comm (θ (m + N) ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) ham) (sq_nonneg _))
      (((summable_nat_add_iff N).mpr hsumm).mul_right (a N ^ 2)⁻¹)
    rw [tsum_mul_right, ← div_eq_mul_inv] at hle
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, a k ^ 2 * θ k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hle.trans (div_le_div_of_nonneg_right
      (by linarith [hsumm.sum_add_tsum_nat_add N]) (sq_nonneg _))
  have hvar : ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (∫ y, (P k).eval y ^ 2 * f y ∂μ - θ k ^ 2) ≤ M * (N : ℝ) / (Fintype.card κ : ℝ) := by
    rw [div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ ↦ M)
      fun k _ ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hsq : Integrable (fun y ↦ (P k).eval y ^ 2) μ := (hP.memLp k).integrable_sq
    linarith [sq_nonneg (θ k), show ∫ y, (P k).eval y ^ 2 * f y ∂μ ≤ M from
      (integral_mono_ae ((hsq.const_mul M).mono' (hsq.aestronglyMeasurable.mul
        hf.aestronglyMeasurable) <| by
          filter_upwards [hf_nn, hf_le] with y hnn hle
          change |(P k).eval y ^ 2 * f y| ≤ M * (P k).eval y ^ 2
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn), mul_comm]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (hsq.const_mul M) <|
        hf_le.mono fun y hy ↦ (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans_eq
          (mul_comm _ _)).trans_eq (by rw [integral_const_mul, show ∫ y, (P k).eval y ^ 2 ∂μ = 1
            from by simpa only [polyInner_def, sq] using hP.polyInner_self k, mul_one])]
  have hterm1 : R ^ 2 / a N ^ 2 ≤ R ^ 2 * (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) := by
    rw [show a N ^ 2 = ((N : ℝ) + 1) ^ (2 * s) from by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring,
      div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) = r ^ (-(2 * s)) from by
        rw [← Real.rpow_mul hcard_pos.le]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr_pos
      (by linarith [Nat.le_ceil r]) (by linarith)) (pow_nonneg hR 2)
  have hterm2 : M * (N : ℝ) / (Fintype.card κ : ℝ) ≤
      2 * M * (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) := by
    have h1 : (1 : ℝ) ≤ r := Real.one_le_rpow
      (by exact_mod_cast Fintype.card_pos (α := κ)) (by positivity)
    have hr_div : r / (Fintype.card κ : ℝ) = (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) := by
      calc r / (Fintype.card κ : ℝ)
          = (Fintype.card κ : ℝ) ^ (1 / (2 * s + 1)) / (Fintype.card κ : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = (Fintype.card κ : ℝ) ^ (1 / (2 * s + 1) - 1) := (Real.rpow_sub hcard_pos _ _).symm
        _ = (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) := by
              congr 1; rw [div_sub_one (by linarith)]; ring
    calc M * (N : ℝ) / (Fintype.card κ : ℝ)
        ≤ M * (2 * r) / (Fintype.card κ : ℝ) := by
            gcongr; linarith [Nat.ceil_lt_add_one hr_pos.le]
      _ = 2 * M * (r / (Fintype.card κ : ℝ)) := by ring
      _ = 2 * M * (Fintype.card κ : ℝ) ^ (-2 * s / (2 * s + 1)) := by rw [hr_div]
  linarith

/-- Non-vacuity witness for `integral_polySeriesEstimator_mise_le_rpow_of_sobolev` on
`orthonormalHermitePoly`, `μ = gaussianReal 0 1`, `f = 1`, `s = 1`, `R = 2`, `M = 1`, `Fin 2`. -/
theorem integral_polySeriesEstimator_mise_le_rpow_of_sobolev_nonvacuity_witness :
    let μ : Measure ℝ := gaussianReal 0 1; let f : ℝ → ℝ := fun _ ↦ 1
    let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let K : ℕ := Nat.ceil ((Fintype.card (Fin 2) : ℝ) ^ (1 / (2 * (1 : ℝ) + 1))) - 1
    IsOrthonormalPolySystem μ orthonormalHermitePoly ∧
    HasSum (fun k : ℕ ↦ (∫ y, f y * (orthonormalHermitePoly k).eval y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ) ∧
    Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (1 : ℝ)) ^ 2 *
      (∫ y, f y * (orthonormalHermitePoly k).eval y ∂μ) ^ 2) ∧
    (∑' k : ℕ, (((k : ℝ) + 1) ^ (1 : ℝ)) ^ 2 *
      (∫ y, f y * (orthonormalHermitePoly k).eval y ∂μ) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
    (∀ᵐ y ∂μ, f y ≤ (1 : ℝ)) ∧ (Pairwise fun i i' : Fin 2 ↦ IndepFun (X i) (X i') ν) ∧
    (∀ i : Fin 2, ν.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) ∧
    ∫ ω, (∫ y, (polySeriesEstimator orthonormalHermitePoly K (fun i ↦ X i ω) y - f y) ^ 2 ∂μ)
      ∂ν ≤ ((2 : ℝ) ^ 2 + 2 * (1 : ℝ)) *
        (Fintype.card (Fin 2) : ℝ) ^ (-2 * (1 : ℝ) / (2 * (1 : ℝ) + 1)) := by
  intro μ f ν X K; have hP := isOrthonormalPolySystem_orthonormalHermitePoly
  have hcoeff (k : ℕ) : ∫ y, f y * (orthonormalHermitePoly k).eval y ∂μ = if k =
    0 then 1 else 0 := by
    rw [show (fun y : ℝ ↦ f y * (orthonormalHermitePoly k).eval y) =
        fun y ↦ (orthonormalHermitePoly 0).eval y * (orthonormalHermitePoly k).eval y from
      funext fun y ↦ by simp [f, eval_orthonormalHermitePoly, TauCeti.eval_hermiteℝ],
      ← polyInner_def, hP.polyInner_eq 0 k]; by_cases hk : k = 0 <;> simp [hk, eq_comm]
  have hterm : HasSum (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (1 : ℝ)) ^ 2 *
      (∫ y, f y * (orthonormalHermitePoly k).eval y ∂μ) ^ 2) 1 := by
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    ext k; rw [hcoeff k]; split_ifs with hk <;> simp [hk]
  have hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * (orthonormalHermitePoly k).eval y ∂μ) ^ 2)
      (∫ y, f y ^ 2 ∂μ) := by
    rw [show ∫ y, f y ^ 2 ∂μ = 1 by simp [f, μ]]; convert hasSum_ite_eq 0 (1 : ℝ) using 1
    ext k; rw [hcoeff k]; split_ifs with hk <;> simp
  have hindep : Pairwise fun i i' : Fin 2 ↦ IndepFun (X i) (X i') ν := fun _ _ hij ↦
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij
  have hmap (i : Fin 2) : ν.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
    simpa [f] using
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq
  exact ⟨hP, hparseval, hterm.summable, hterm.tsum_eq.le.trans (by norm_num),
    ae_of_all _ fun _ ↦ le_rfl, hindep, hmap, integral_polySeriesEstimator_mise_le_rpow_of_sobolev
      hP aemeasurable_const (ae_of_all _ fun _ ↦ zero_le_one) (memLp_const 1) hparseval
      (by norm_num) (by norm_num) hterm.summable (hterm.tsum_eq.le.trans (by norm_num))
      (by norm_num) (ae_of_all _ fun _ ↦ le_rfl)
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hindep hmap⟩

end SeriesEstimator

/-! ### Section 3: Product $L^2(\mu \otimes \mu)$ Outer Products and Spectral Integral Operators -/

section HilbertSchmidtSpectral

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]

/-- Any two functions `u, v : Lp ℝ 2 μ` have product `z ↦ u z.1 * v z.2` in `L²(μ.prod μ)`. -/
theorem memLp_outer (u v : Lp ℝ 2 μ) :
    MemLp (fun z : E × E ↦ u z.1 * v z.2) 2 (μ.prod μ) :=
  MeasureTheory.isHilleTamarkinKernel_two_iff_memLp.mpr <|
    MeasureTheory.isHilleTamarkinKernel_mul (Real.holderConjugate_iff.mpr (by norm_num))
      (by simpa using Lp.memLp u) (by simpa using Lp.memLp v)

/-- Separable outer product `(u ⊗ v)(x, y) = u(x) v(y)` in `Lp ℝ 2 (μ.prod μ)` for
`u, v : Lp ℝ 2 μ`. -/
def outerLp (u v : Lp ℝ 2 μ) : Lp ℝ 2 (μ.prod μ) :=
  (memLp_outer u v).toLp (fun z ↦ u z.1 * v z.2)

/-- Unfolding lemma for `outerLp`. -/
theorem outerLp_def (u v : Lp ℝ 2 μ) :
    outerLp u v = (memLp_outer u v).toLp (fun z ↦ u z.1 * v z.2) := by rfl

/-- Almost-everywhere evaluation of `outerLp u v` on `μ.prod μ`. -/
theorem coeFn_outerLp (u v : Lp ℝ 2 μ) : ⇑(outerLp u v) =ᵐ[μ.prod μ] fun z ↦ u z.1 * v z.2 :=
  (memLp_outer u v).coeFn_toLp

/-- Inner product of two outer products in `Lp ℝ 2 (μ.prod μ)` factors as the product of
`Lp ℝ 2 μ` inner products. -/
theorem inner_outerLp (u₁ v₁ u₂ v₂ : Lp ℝ 2 μ) :
    ⟪outerLp u₁ v₁, outerLp u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hcongr : ∫ z, inner ℝ (outerLp u₁ v₁ z) (outerLp u₂ v₂ z) ∂(μ.prod μ) =
      ∫ z, (u₁ z.1 * u₂ z.1) * (v₁ z.2 * v₂ z.2) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_outerLp u₁ v₁, coeFn_outerLp u₂ v₂] with z hz₁ hz₂
    rw [hz₁, hz₂, RCLike.inner_apply, RCLike.conj_to_real]; ring
  rw [hcongr, integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ u₁ x * u₂ x) (fun y ↦ v₁ y * v₂ y)]
  congr 1 <;> refine integral_congr_ae (.of_forall fun x ↦ ?_) <;>
    simp [RCLike.inner_apply, mul_comm]

/-- Norm of `outerLp u v` in `Lp ℝ 2 (μ.prod μ)` equals `‖u‖ * ‖v‖`. -/
@[simp] theorem norm_outerLp (u v : Lp ℝ 2 μ) : ‖outerLp u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_outerLp, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, mul_pow]

@[simp, grind =] theorem outerLp_zero_left (v : Lp ℝ 2 μ) : outerLp 0 v = 0 := by
  rw [← norm_eq_zero, norm_outerLp, norm_zero, zero_mul]

@[simp, grind =] theorem outerLp_zero_right (u : Lp ℝ 2 μ) : outerLp u 0 = 0 := by
  rw [← norm_eq_zero, norm_outerLp, norm_zero, mul_zero]

/-- Linearity of `outerLp` in the first argument: addition. -/
theorem outerLp_add_left (u₁ u₂ v : Lp ℝ 2 μ) :
    outerLp (u₁ + u₂) v = outerLp u₁ v + outerLp u₂ v := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_outerLp (u₁ + u₂) v, coeFn_outerLp u₁ v, coeFn_outerLp u₂ v,
    Lp.coeFn_add (outerLp u₁ v) (outerLp u₂ v),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add u₁ u₂)] with z hz hz₁ hz₂ hadd hu
  dsimp only [Function.comp_def] at hu
  rw [hz, hadd, Pi.add_apply, hz₁, hz₂, hu, Pi.add_apply, add_mul]

/-- Linearity of `outerLp` in the second argument: addition. -/
theorem outerLp_add_right (u v₁ v₂ : Lp ℝ 2 μ) :
    outerLp u (v₁ + v₂) = outerLp u v₁ + outerLp u v₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_outerLp u (v₁ + v₂), coeFn_outerLp u v₁, coeFn_outerLp u v₂,
    Lp.coeFn_add (outerLp u v₁) (outerLp u v₂),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add v₁ v₂)] with z hz hz₁ hz₂ hadd hv
  dsimp only [Function.comp_def] at hv
  rw [hz, hadd, Pi.add_apply, hz₁, hz₂, hv, Pi.add_apply, mul_add]

/-- Linearity of `outerLp` in the first argument: scalar multiplication. -/
theorem outerLp_smul_left (c : ℝ) (u v : Lp ℝ 2 μ) : outerLp (c • u) v = c • outerLp u v := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_outerLp (c • u) v, coeFn_outerLp u v, Lp.coeFn_smul c (outerLp u v),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c u)] with z hz hz₀ hsm hu
  dsimp only [Function.comp_def] at hu
  rw [hz, hsm, Pi.smul_apply, hz₀, hu, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Linearity of `outerLp` in the second argument: scalar multiplication. -/
theorem outerLp_smul_right (c : ℝ) (u v : Lp ℝ 2 μ) : outerLp u (c • v) = c • outerLp u v := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_outerLp u (c • v), coeFn_outerLp u v, Lp.coeFn_smul c (outerLp u v),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c v)] with z hz hz₀ hsm hv
  dsimp only [Function.comp_def] at hv
  rw [hz, hsm, Pi.smul_apply, hz₀, hv, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- For any `HilbertBasis` `P` of `Lp ℝ 2 μ`, the diagonal outer products `k ↦ outerLp (P k) (P k)`
form an orthonormal sequence in `Lp ℝ 2 (μ.prod μ)`. -/
theorem orthonormal_outerLp_diag (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) :
    Orthonormal ℝ (fun k : ℕ ↦ outerLp (P k) (P k)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_outerLp, orthonormal_iff_ite.mp P.orthonormal i j]; split_ifs <;> ring

/-- Spectral kernel `∑' k, lam k • (P k ⊗ P k)` in `Lp ℝ 2 (μ.prod μ)` associated with a
`HilbertBasis` `P` and eigenvalue sequence `lam : ℕ → ℝ`. -/
def mercerKernelLp (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) : Lp ℝ 2 (μ.prod μ) :=
  ∑' k, lam k • outerLp (P k) (P k)

/-- Unfolding lemma for `mercerKernelLp`. -/
theorem mercerKernelLp_def (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) :
    mercerKernelLp P lam = ∑' k, lam k • outerLp (P k) (P k) := by rfl

private lemma memℓp_two_of_summable_sq {w : ℕ → ℝ} (hw : Summable (fun k ↦ (w k) ^ 2)) :
    Memℓp w 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Real.norm_eq_abs, sq_abs] using hw

/-- Unconditional `L²(μ ⊗ μ)` convergence of the Mercer spectral expansion
`∑' k, lam k • outerLp (P k) (P k)` when `∑' k, (lam k) ^ 2 < ∞`. -/
theorem hasSum_mercerKernelLp (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2)) :
    HasSum (fun k ↦ lam k • outerLp (P k) (P k)) (mercerKernelLp P lam) := by
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨lam, memℓp_two_of_summable_sq hlam⟩
  have hortho := (orthonormal_outerLp_diag P).orthogonalFamily
  have hsum : HasSum (fun k ↦ lam k • outerLp (P k) (P k)) (hortho.linearIsometry w) := by
    simpa [w] using hortho.hasSum_linearIsometry w
  rwa [mercerKernelLp_def, hsum.tsum_eq]

/-- Hilbert–Schmidt squared `L²(μ ⊗ μ)` norm identity
`‖mercerKernelLp P lam‖ ^ 2 = ∑' k, lam k ^ 2`. -/
theorem norm_mercerKernelLp_sq (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2)) :
    ‖mercerKernelLp P lam‖ ^ 2 = ∑' k, (lam k) ^ 2 := by
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨lam, memℓp_two_of_summable_sq hlam⟩
  have hortho := (orthonormal_outerLp_diag P).orthogonalFamily
  have hsum : HasSum (fun k ↦ lam k • outerLp (P k) (P k)) (hortho.linearIsometry w) := by
    simpa [w] using hortho.hasSum_linearIsometry w
  rw [mercerKernelLp_def, hsum.tsum_eq, LinearIsometry.norm_map]
  simpa [w, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w

/-- Bounded Hilbert–Schmidt integral operator `(T_e f)(x) = ∫ y, K_e(x, y) f(y) ∂μ` on `Lp ℝ 2 μ`
for a square-integrable kernel `K_e ∈ L²(μ ⊗ μ)`. -/
def hsIntegralOp (K_e : E → E → ℝ) (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  MeasureTheory.regularKernelCLM K_e 2 (MeasureTheory.isRegularKernelLp_two_of_memLp hK)

/-- Unfolding lemma for `hsIntegralOp`. -/
theorem hsIntegralOp_def (K_e : E → E → ℝ) (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) :
    hsIntegralOp K_e hK =
      MeasureTheory.regularKernelCLM K_e 2 (MeasureTheory.isRegularKernelLp_two_of_memLp hK) := by
  rfl

/-- Almost-everywhere integral formula `(hsIntegralOp K_e hK f)(x) = ∫ y, K_e x y * f y ∂μ`. -/
theorem coeFn_hsIntegralOp (K_e : E → E → ℝ) (hK : MemLp (uncurry K_e) 2 (μ.prod μ))
    (f : Lp ℝ 2 μ) : hsIntegralOp K_e hK f =ᵐ[μ] fun x ↦ ∫ y, K_e x y * f y ∂μ :=
  MeasureTheory.coeFn_regularKernelCLM (MeasureTheory.isRegularKernelLp_two_of_memLp hK) f

/-- Every Hilbert–Schmidt integral operator `hsIntegralOp K_e hK` on `Lp ℝ 2 μ` is compact. -/
theorem isCompactOperator_hsIntegralOp (K_e : E → E → ℝ) (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) :
    IsCompactOperator (hsIntegralOp K_e hK) :=
  MeasureTheory.isCompactOperator_regularKernelCLM_two hK _

/-- Almost-everywhere symmetric Hilbert–Schmidt kernels induce self-adjoint operators on `Lp ℝ 2 μ`.
-/
theorem isSelfAdjoint_hsIntegralOp_of_ae_symm {K_e : E → E → ℝ}
    (hK : MemLp (uncurry K_e) 2 (μ.prod μ))
    (hsymm : ∀ᵐ z : E × E ∂(μ.prod μ), K_e z.2 z.1 = K_e z.1 z.2) :
    IsSelfAdjoint (hsIntegralOp K_e hK) :=
  MeasureTheory.isSelfAdjoint_regularKernelCLM_two_ae hK _ (hsymm.mono fun _ hz ↦ by simpa using hz)

/-- Pointwise symmetric Hilbert–Schmidt kernels induce self-adjoint operators on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_hsIntegralOp_of_symm {K_e : E → E → ℝ}
    (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) (hsymm : ∀ x y, K_e y x = K_e x y) :
    IsSelfAdjoint (hsIntegralOp K_e hK) :=
  isSelfAdjoint_hsIntegralOp_of_ae_symm hK (.of_forall fun z ↦ hsymm z.1 z.2)

/-- Bilinear form identity `⟪g, hsIntegralOp K_e hK f⟫_ℝ = ⟪hK.toLp (uncurry K_e), outerLp g f⟫_ℝ`
relating matrix elements of `hsIntegralOp` on `L²(μ)` to inner products in `L²(μ ⊗ μ)`. -/
theorem inner_hsIntegralOp_eq_inner_outerLp (K_e : E → E → ℝ)
    (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) (g f : Lp ℝ 2 μ) :
    ⟪g, hsIntegralOp K_e hK f⟫_ℝ = ⟪hK.toLp (uncurry K_e), outerLp g f⟫_ℝ := by
  let KLp := hK.toLp (uncurry K_e)
  have hint_prod : Integrable (fun z : E × E ↦ K_e z.1 z.2 * (g z.1 * f z.2)) (μ.prod μ) := by
    refine ((Lp.memLp KLp).integrable_mul (Lp.memLp (outerLp g f))).congr ?_
    filter_upwards [hK.coeFn_toLp, coeFn_outerLp g f] with z hKz hoz
    dsimp only [KLp, Pi.mul_apply]; rw [hKz, hoz]; rfl
  rw [L2.inner_def, L2.inner_def]
  have hRHS : ∫ z, inner ℝ (KLp z) (outerLp g f z) ∂(μ.prod μ) =
      ∫ z, K_e z.1 z.2 * (g z.1 * f z.2) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp, coeFn_outerLp g f] with z hKz hoz
    dsimp only [KLp]; rw [hKz, hoz, RCLike.inner_apply, RCLike.conj_to_real]; dsimp [uncurry]; ring
  rw [hRHS, integral_prod _ hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hsIntegralOp K_e hK f] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm _ (g x), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Spectral bilinear expansion of `⟪g, hsIntegralOp K_e hK f⟫_ℝ` when `K_e` has `L²(μ ⊗ μ)`
spectral representation `mercerKernelLp P lam`. -/
theorem hasSum_inner_hsIntegralOp_of_mercer {K_e : E → E → ℝ}
    (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) {P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2))
    (hmercer : hK.toLp (uncurry K_e) = mercerKernelLp P lam) (g f : Lp ℝ 2 μ) :
    HasSum (fun k ↦ lam k * (⟪P k, g⟫_ℝ * ⟪P k, f⟫_ℝ)) ⟪g, hsIntegralOp K_e hK f⟫_ℝ := by
  rw [inner_hsIntegralOp_eq_inner_outerLp, hmercer, real_inner_comm]
  refine ((hasSum_mercerKernelLp P hlam).mapL (innerSL ℝ (outerLp g f))).congr_fun fun k ↦ ?_
  rw [innerSL_apply_apply, real_inner_smul_right,
    real_inner_comm (outerLp (P k) (P k)) (outerLp g f), inner_outerLp]

/-- **Eigenfunction equation $T_e P_k = \lambda_k P_k$**: when `K_e` has spectral expansion
`mercerKernelLp P lam`, each basis element `P k` is an eigenfunction of `hsIntegralOp K_e hK`
with eigenvalue `lam k`. -/
theorem hsIntegralOp_apply_basis {K_e : E → E → ℝ} (hK : MemLp (uncurry K_e) 2 (μ.prod μ))
    {P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {lam : ℕ → ℝ} (hlam : Summable (fun k ↦ (lam k) ^ 2))
    (hmercer : hK.toLp (uncurry K_e) = mercerKernelLp P lam) (k : ℕ) :
    hsIntegralOp K_e hK (P k) = lam k • P k := by
  apply P.repr.injective; ext m
  rw [P.repr_apply_apply, P.repr_apply_apply]
  refine (hasSum_inner_hsIntegralOp_of_mercer hK hlam hmercer (P m) (P k)).unique ?_
  convert hasSum_ite_eq k ⟪P m, lam k • P k⟫_ℝ using 1; ext j
  rw [orthonormal_iff_ite.mp P.orthonormal j k]
  split_ifs with hjk
  · subst hjk; rw [mul_one, real_inner_smul_right, real_inner_comm (P j) (P m)]
  · ring

/-- **$L^2(\mu)$ spectral series of $T_e f$**: for every `f : Lp ℝ 2 μ`,
`hsIntegralOp K_e hK f = ∑' k, (lam k * ⟪P k, f⟫_ℝ) • P k` unconditionally in `Lp ℝ 2 μ`. -/
theorem hasSum_hsIntegralOp_apply {K_e : E → E → ℝ} (hK : MemLp (uncurry K_e) 2 (μ.prod μ))
    {P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {lam : ℕ → ℝ} (hlam : Summable (fun k ↦ (lam k) ^ 2))
    (hmercer : hK.toLp (uncurry K_e) = mercerKernelLp P lam) (f : Lp ℝ 2 μ) :
    HasSum (fun k ↦ (lam k * ⟪P k, f⟫_ℝ) • P k) (hsIntegralOp K_e hK f) := by
  refine (P.hasSum_repr (hsIntegralOp K_e hK f)).congr_fun fun k ↦ ?_
  congr 1; rw [P.repr_apply_apply]
  refine ((hasSum_inner_hsIntegralOp_of_mercer hK hlam hmercer (P k) f).unique ?_).symm
  convert hasSum_ite_eq k (lam k * ⟪P k, f⟫_ℝ) using 1; ext j
  rw [orthonormal_iff_ite.mp P.orthonormal j k]; split_ifs with hjk <;> [subst hjk; skip] <;> ring

/-- Any Hilbert–Schmidt operator with real Mercer expansion `mercerKernelLp P lam` is self-adjoint.
-/
theorem isSelfAdjoint_hsIntegralOp_of_mercer {K_e : E → E → ℝ}
    (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) {P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2))
    (hmercer : hK.toLp (uncurry K_e) = mercerKernelLp P lam) :
    IsSelfAdjoint (hsIntegralOp K_e hK) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro f g
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm g (hsIntegralOp K_e hK f)]
  exact (hasSum_inner_hsIntegralOp_of_mercer hK hlam hmercer g f).unique <|
    (hasSum_inner_hsIntegralOp_of_mercer hK hlam hmercer f g).congr_fun fun _ ↦ by ring

/-- When all eigenvalues satisfy `0 ≤ lam k`, `hsIntegralOp K_e hK` is a positive operator on
`Lp ℝ 2 μ`. -/
theorem isPositive_hsIntegralOp_of_mercer {K_e : E → E → ℝ}
    (hK : MemLp (uncurry K_e) 2 (μ.prod μ)) {P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} {lam : ℕ → ℝ}
    (hlam : Summable (fun k ↦ (lam k) ^ 2))
    (hmercer : hK.toLp (uncurry K_e) = mercerKernelLp P lam) (hnn : ∀ k, 0 ≤ lam k) :
    (hsIntegralOp K_e hK).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_hsIntegralOp_of_mercer hK hlam hmercer), fun f ↦ ?_⟩
  rw [real_inner_comm]
  exact (hasSum_inner_hsIntegralOp_of_mercer hK hlam hmercer f f).nonneg fun k ↦
    mul_nonneg (hnn k) (mul_self_nonneg _)

end HilbertSchmidtSpectral

/-! ### Section 4: Canonical `Mathlib` `RKHS` Construction of Mercer Spaces -/

section MercerRKHS

/-- Mercer synthesis map associating to `θ : ℓ²(ℕ, ℝ)` the function
`x ↦ ∑' k, √(lam k) * θ k * φ k x`. -/
def mercerEval {E : Type*} (φ : ℕ → E → ℝ) (lam : ℕ → ℝ)
    (θ : lp (fun _ : ℕ ↦ ℝ) 2) (x : E) : ℝ :=
  ∑' k, Real.sqrt (lam k) * θ k * φ k x

/-- Unfolding lemma for `mercerEval`. -/
theorem mercerEval_def {E : Type*} (φ : ℕ → E → ℝ) (lam : ℕ → ℝ) (θ : lp (fun _ : ℕ ↦ ℝ) 2) :
    mercerEval φ lam θ = fun x ↦ ∑' k, Real.sqrt (lam k) * θ k * φ k x := by rfl

@[simp, grind =] theorem mercerEval_apply {E : Type*} (φ : ℕ → E → ℝ) (lam : ℕ → ℝ)
    (θ : lp (fun _ : ℕ ↦ ℝ) 2) (x : E) :
    mercerEval φ lam θ x = ∑' k, Real.sqrt (lam k) * θ k * φ k x := by rfl

/-- **Automatic injectivity of `mercerEval` under $L^2(\mu)$-orthonormality**: if `(φ k)` is
orthonormal in `L²(μ)`, `0 < lam k` for all `k`, and `Summable lam`, then `mercerEval φ lam` is
injective on `ℓ²(ℕ, ℝ)`. -/
theorem mercerEval_injective_of_l2_orthonormal {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {φ : ℕ → E → ℝ} {lam : ℕ → ℝ} (hpos : ∀ k, 0 < lam k) (hlam : Summable lam)
    (hφ : ∀ k, MemLp (φ k) 2 μ)
    (horth : ∀ j k, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0) :
    Function.Injective (mercerEval φ lam) := by
  intro θ₁ θ₂ h_eq
  have hae_summ : ∀ᵐ x ∂μ, Summable (fun k ↦ lam k * (φ k x) ^ 2) := by
    have hmeas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (lam k * (φ k x) ^ 2)) μ := fun k ↦
      (((hφ k).aestronglyMeasurable.pow 2).const_mul (lam k)).aemeasurable.ennreal_ofReal
    have hlint : ∫⁻ x, (∑' k, ENNReal.ofReal (lam k * (φ k x) ^ 2)) ∂μ < ∞ := by
      rw [lintegral_tsum hmeas]
      have hterm : ∀ k, ∫⁻ x, ENNReal.ofReal (lam k * (φ k x) ^ 2) ∂μ = ENNReal.ofReal (lam k) :=
          fun k ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hφ k).integrable_sq.const_mul (lam k))
            (.of_forall fun _ ↦ mul_nonneg (hpos k).le (sq_nonneg _)),
          integral_const_mul, show (fun x ↦ φ k x ^ 2) = fun x ↦ φ k x * φ k x from
            funext fun x ↦ sq (φ k x),
          horth k k, ite_eq_left rfl, mul_one]
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hpos k).le) hlam]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint.ne] with x hx
    exact (ENNReal.summable_toReal hx.ne).congr fun k ↦
      ENNReal.toReal_ofReal (mul_nonneg (hpos k).le (sq_nonneg _))
  have hθ_summ_ae : ∀ θ : lp (fun _ : ℕ ↦ ℝ) 2,
      ∀ᵐ x ∂μ, Summable (fun k ↦ Real.sqrt (lam k) * θ k * φ k x) := fun θ ↦ by
    have hθ2 : Summable (fun k ↦ (θ k) ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (lp.memℓp θ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    filter_upwards [hae_summ] with x hx
    refine Summable.of_norm_bounded ((hθ2.add hx).mul_left (1 / 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_right_comm]
    have hl2 : (Real.sqrt (lam k) * |φ k x|) ^ 2 = lam k * (φ k x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hpos k).le, sq_abs]
    linarith [sq_nonneg (|θ k| - Real.sqrt (lam k) * |φ k x|), sq_abs (θ k)]
  let δ : lp (fun _ : ℕ ↦ ℝ) 2 := θ₁ - θ₂
  let d : ℕ → ℝ := fun k ↦ δ k
  have hδ_ae : ∀ᵐ x ∂μ, mercerEval φ lam δ x = 0 := by
    filter_upwards [hθ_summ_ae θ₁, hθ_summ_ae θ₂] with x hs₁ hs₂
    have hexp : mercerEval φ lam δ x = mercerEval φ lam θ₁ x - mercerEval φ lam θ₂ x := by
      simp only [mercerEval_apply, δ, lp.coeFn_sub, Pi.sub_apply]
      simp_rw [mul_sub, sub_mul]; exact hs₁.tsum_sub hs₂
    rw [hexp, congrFun h_eq x, sub_self]
  have hd_summ_l1 : Summable (fun k ↦ |Real.sqrt (lam k) * d k|) := by
    have hd2 : Summable (fun k ↦ (d k) ^ 2) := by
      simpa [d, Real.norm_eq_abs, sq_abs] using
        (lp.memℓp δ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_) ((hlam.add hd2).div_const 2)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [sq_nonneg (Real.sqrt (lam k) - |d k|), Real.sq_sqrt (hpos k).le, sq_abs (d k)]
  ext m; change θ₁ m = θ₂ m; rw [show θ₁ m = θ₂ m ↔ d m = 0 from sub_eq_zero.symm]
  have hnorm_km : ∀ k, ∫⁻ x, ‖(Real.sqrt (lam k) * d k) * (φ k x * φ m x)‖ₑ ∂μ ≤
      ENNReal.ofReal |Real.sqrt (lam k) * d k| := fun k ↦ by
    have hint_km : Integrable (fun x ↦ |φ k x * φ m x|) μ := ((hφ k).integrable_mul (hφ m)).abs
    have hle_one : ∫ x, |φ k x * φ m x| ∂μ ≤ 1 := by
      have hpt : ∀ x, |φ k x * φ m x| ≤ ((φ k x) ^ 2 + (φ m x) ^ 2) / 2 := fun x ↦ by
        rw [abs_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        linarith [sq_nonneg (|φ k x| - |φ m x|), sq_abs (φ k x), sq_abs (φ m x)]
      refine (integral_mono hint_km
        ((((hφ k).integrable_sq).add ((hφ m).integrable_sq)).div_const 2) hpt).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_div, integral_add (hφ k).integrable_sq (hφ m).integrable_sq]
      simp_rw [sq]; rw [horth k k, horth m m, ite_eq_left rfl]; norm_num
    have hrew : (fun x ↦ ‖(Real.sqrt (lam k) * d k) * (φ k x * φ m x)‖ₑ) =
        fun x ↦ ENNReal.ofReal |Real.sqrt (lam k) * d k| * ENNReal.ofReal |φ k x * φ m x| :=
      funext fun x ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hrew, lintegral_const_mul'' _ hint_km.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_km (.of_forall fun _ ↦ abs_nonneg _)]
    exact (by gcongr : _ ≤ ENNReal.ofReal |Real.sqrt (lam k) * d k| * ENNReal.ofReal 1).trans_eq
      (by simp)
  have htsum_ne_top : ∑' k, ∫⁻ x, ‖(Real.sqrt (lam k) * d k) * (φ k x * φ m x)‖ₑ ∂μ ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hnorm_km) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hd_summ_l1]
    exact ENNReal.ofReal_lt_top
  have hint_zero : ∫ x, mercerEval φ lam δ x * φ m x ∂μ = 0 :=
    (integral_congr_ae (f := fun x ↦ mercerEval φ lam δ x * φ m x) (g := fun _ ↦ (0 : ℝ))
      (hδ_ae.mono fun x hx ↦ by dsimp only; rw [hx, zero_mul])).trans (integral_zero E ℝ)
  let F : ℕ → E → ℝ := fun k x ↦ (Real.sqrt (lam k) * d k) * (φ k x * φ m x)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k ↦
    (((hφ k).integrable_mul (hφ m)).const_mul (Real.sqrt (lam k) * d k)).aestronglyMeasurable
  have hint_tsum : ∫ x, mercerEval φ lam δ x * φ m x ∂μ = Real.sqrt (lam m) * d m := by
    have hrew : (fun x ↦ mercerEval φ lam δ x * φ m x) = fun x ↦ ∑' k, F k x := funext fun x ↦ by
      rw [mercerEval_apply, ← tsum_mul_right]; exact tsum_congr fun k ↦ by dsimp only [F, d]; ring
    rw [hrew, integral_tsum hF_meas htsum_ne_top]
    have hterm : (fun k ↦ ∫ x, F k x ∂μ) =
        fun k ↦ if k = m then Real.sqrt (lam m) * d m else 0 := funext fun k ↦ by
      dsimp only [F]; rw [integral_const_mul, horth k m]
      split_ifs with hkm <;> [subst hkm; skip] <;> ring
    rw [hterm, tsum_ite_eq]
  exact (mul_eq_zero.mp (hint_tsum.symm.trans hint_zero)).resolve_left
    (Real.sqrt_pos.mpr (hpos m)).ne'

/-- **Mercer Reproducing Kernel Hilbert Space** associated with feature functions `φ : ℕ → E → ℝ`,
positive eigenvalues `lam : ℕ → ℝ`, pointwise square-summability
`∀ x, Summable (fun k ↦ lam k * (φ k x) ^ 2)`, and injective synthesis `mercerEval φ lam`. -/
@[ext, nolint unusedArguments]
structure MercerSpace {E : Type*} (φ : ℕ → E → ℝ) (lam : ℕ → ℝ)
    (hpos : ∀ k, 0 < lam k)
    (hsumm : ∀ x : E, Summable (fun k ↦ lam k * (φ k x) ^ 2))
    (hinj : Function.Injective (mercerEval φ lam)) where
  /-- Underlying `ℓ²(ℕ, ℝ)` normalized coordinate sequence `u_k = θ_k / √(lam k)`. -/
  raw : lp (fun _ : ℕ ↦ ℝ) 2

namespace MercerSpace

variable {E : Type*} {φ : ℕ → E → ℝ} {lam : ℕ → ℝ}
  {hpos : ∀ k, 0 < lam k}
  {hsumm : ∀ x : E, Summable (fun k ↦ lam k * (φ k x) ^ 2)}
  {hinj : Function.Injective (mercerEval φ lam)}

/-- Normed additive commutative group structure on `MercerSpace` inherited from `ℓ²(ℕ, ℝ)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MercerSpace φ lam hpos hsumm hinj) where
  add f g := ⟨f.raw + g.raw⟩
  add_assoc f g h := MercerSpace.ext (add_assoc f.raw g.raw h.raw)
  zero := ⟨0⟩
  zero_add f := MercerSpace.ext (zero_add f.raw)
  add_zero f := MercerSpace.ext (add_zero f.raw)
  nsmul n f := ⟨n • f.raw⟩
  nsmul_zero f := MercerSpace.ext (zero_nsmul f.raw)
  nsmul_succ n f := MercerSpace.ext (succ_nsmul f.raw n)
  neg f := ⟨-f.raw⟩
  sub f g := ⟨f.raw - g.raw⟩
  sub_eq_add_neg f g := MercerSpace.ext (sub_eq_add_neg f.raw g.raw)
  zsmul z f := ⟨z • f.raw⟩
  zsmul_zero' f := MercerSpace.ext (zero_zsmul f.raw)
  zsmul_succ' n f := MercerSpace.ext (SubNegMonoid.zsmul_succ' n f.raw)
  zsmul_neg' n f := MercerSpace.ext (SubNegMonoid.zsmul_neg' n f.raw)
  neg_add_cancel f := MercerSpace.ext (neg_add_cancel f.raw)
  add_comm f g := MercerSpace.ext (add_comm f.raw g.raw)
  norm f := ‖f.raw‖
  dist f g := dist f.raw g.raw
  dist_self f := dist_self f.raw
  dist_comm f g := dist_comm f.raw g.raw
  dist_triangle f g h := dist_triangle f.raw g.raw h.raw
  edist_dist f g := edist_dist f.raw g.raw
  dist_eq f g := by change dist f.raw g.raw = ‖-f.raw + g.raw‖; rw [dist_eq_norm_neg_add]
  eq_of_dist_eq_zero h := MercerSpace.ext (eq_of_dist_eq_zero h)

/-- Real inner product space structure on `MercerSpace` inherited from `ℓ²(ℕ, ℝ)`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (MercerSpace φ lam hpos hsumm hinj) where
  smul c f := ⟨c • f.raw⟩
  one_smul f := MercerSpace.ext (one_smul ℝ f.raw)
  mul_smul a b f := MercerSpace.ext (mul_smul a b f.raw)
  smul_zero a := MercerSpace.ext (smul_zero a)
  smul_add a f g := MercerSpace.ext (smul_add a f.raw g.raw)
  add_smul a b f := MercerSpace.ext (add_smul a b f.raw)
  zero_smul f := MercerSpace.ext (zero_smul ℝ f.raw)
  norm_smul_le a f := (norm_smul a f.raw).le
  inner f g := ⟪f.raw, g.raw⟫_ℝ
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner f.raw
  conj_inner_symm f g := inner_conj_symm f.raw g.raw
  add_left f g h := inner_add_left f.raw g.raw h.raw
  smul_left f g r := inner_smul_left f.raw g.raw r

@[simp] theorem raw_zero : (0 : MercerSpace φ lam hpos hsumm hinj).raw = 0 := by rfl
@[simp] theorem raw_add (f g : MercerSpace φ lam hpos hsumm hinj) :
    (f + g).raw = f.raw + g.raw := by rfl
@[simp] theorem raw_neg (f : MercerSpace φ lam hpos hsumm hinj) : (-f).raw = -f.raw := by rfl
@[simp] theorem raw_sub (f g : MercerSpace φ lam hpos hsumm hinj) :
    (f - g).raw = f.raw - g.raw := by rfl
@[simp] theorem raw_smul (c : ℝ) (f : MercerSpace φ lam hpos hsumm hinj) :
    (c • f).raw = c • f.raw := by rfl
@[simp] theorem inner_raw (f g : MercerSpace φ lam hpos hsumm hinj) :
    ⟪f, g⟫_ℝ = ⟪f.raw, g.raw⟫_ℝ := by rfl
@[simp] theorem norm_raw (f : MercerSpace φ lam hpos hsumm hinj) : ‖f‖ = ‖f.raw‖ := by rfl

/-- Canonical linear isometric equivalence between `MercerSpace` and `ℓ²(ℕ, ℝ)`. -/
def rawEquiv : MercerSpace φ lam hpos hsumm hinj ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun := raw
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Completeness of `MercerSpace` transferred isometrically from `ℓ²(ℕ, ℝ)`. -/
instance instCompleteSpace : CompleteSpace (MercerSpace φ lam hpos hsumm hinj) :=
  rawEquiv.toIsometryEquiv.completeSpace

/-- Canonical feature vector `(√(lam k) * φ k x)_{k ∈ ℕ}` in `MercerSpace` representing point
evaluation at `x : E`. -/
def featureVec (x : E) : MercerSpace φ lam hpos hsumm hinj :=
  ⟨⟨fun k ↦ Real.sqrt (lam k) * φ k x, memℓp_two_of_summable_sq <|
    (hsumm x).congr fun k ↦ by rw [mul_pow, Real.sq_sqrt (hpos k).le]⟩⟩

@[simp] theorem featureVec_raw_apply (x : E) (k : ℕ) :
    (featureVec (hpos := hpos) (hsumm := hsumm) (hinj := hinj) x).raw k =
      Real.sqrt (lam k) * φ k x := by rfl

theorem inner_featureVec (x : E) (f : MercerSpace φ lam hpos hsumm hinj) :
    ⟪featureVec x, f⟫_ℝ = mercerEval φ lam f.raw x := by
  rw [inner_raw, lp.inner_eq_tsum, mercerEval_apply]
  refine tsum_congr fun k ↦ ?_
  rw [featureVec_raw_apply, RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Genuine `Mathlib` `RKHS` instance on `MercerSpace φ lam hpos hsumm hinj` with domain `E` and
scalar codomain `ℝ`. -/
instance instRKHS : RKHS ℝ (MercerSpace φ lam hpos hsumm hinj) E ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦ innerSL ℝ (featureVec x)
  coeCLM_injective f g hfg := MercerSpace.ext <| hinj <| funext fun x ↦ by
    simpa only [ContinuousLinearMap.pi_apply, innerSL_apply_apply, inner_featureVec] using
      congrFun hfg x

/-- Unnormalized expansion coefficient `θ_k = √(lam k) * f.raw k` so that
`f(x) = ∑' k, coeff f k * φ k x`. -/
def coeff (f : MercerSpace φ lam hpos hsumm hinj) (k : ℕ) : ℝ := Real.sqrt (lam k) * f.raw k

/-- Unfolding lemma for `MercerSpace.coeff`. -/
theorem coeff_def (f : MercerSpace φ lam hpos hsumm hinj) :
    coeff f = fun k ↦ Real.sqrt (lam k) * f.raw k := by rfl

@[simp, grind =] theorem coeff_apply (f : MercerSpace φ lam hpos hsumm hinj) (k : ℕ) :
    coeff f k = Real.sqrt (lam k) * f.raw k := by rfl

/-- Weighted `ℓ²` norm-finiteness `∑' k, (coeff f k) ^ 2 / lam k < ∞` in `MercerSpace`. -/
theorem summable_sq_div (f : MercerSpace φ lam hpos hsumm hinj) :
    Summable (fun k ↦ (coeff f k) ^ 2 / lam k) := by
  have hf2 : Summable (fun k ↦ (f.raw k) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (lp.memℓp f.raw).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine hf2.congr fun k ↦ ?_
  rw [coeff_apply, mul_pow, Real.sq_sqrt (hpos k).le, mul_div_cancel_left₀ _ (hpos k).ne']

/-- Weighted `ℓ²` inner product formula `⟪f, g⟫_ℝ = ∑' k, coeff f k * coeff g k / lam k`. -/
theorem inner_eq_tsum_div (f g : MercerSpace φ lam hpos hsumm hinj) :
    ⟪f, g⟫_ℝ = ∑' k, coeff f k * coeff g k / lam k := by
  rw [inner_raw, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_apply, coeff_apply, RCLike.inner_apply, RCLike.conj_to_real]
  have h1 : (g.raw k : ℝ) * (f.raw k : ℝ) =
      (Real.sqrt (lam k) * Real.sqrt (lam k)) * ((f.raw k : ℝ) * (g.raw k : ℝ)) / lam k := by
    rw [Real.mul_self_sqrt (hpos k).le, mul_div_cancel_left₀ _ (hpos k).ne', mul_comm]
  rw [h1]; ring

/-- Squared RKHS norm identity `‖f‖ ^ 2 = ∑' k, (coeff f k) ^ 2 / lam k`. -/
theorem norm_sq_eq_tsum_div (f : MercerSpace φ lam hpos hsumm hinj) :
    ‖f‖ ^ 2 = ∑' k, (coeff f k) ^ 2 / lam k := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tsum_div]
  exact tsum_congr fun _ ↦ by rw [sq]

/-- Pointwise expansion `(f : E → ℝ) x = ∑' k, coeff f k * φ k x` of any element of `MercerSpace`.
-/
theorem apply_eq_tsum (f : MercerSpace φ lam hpos hsumm hinj) (x : E) :
    (f : E → ℝ) x = ∑' k, coeff f k * φ k x := by
  change (ContinuousLinearMap.pi fun y ↦ innerSL ℝ (featureVec y)) f x = _
  rw [ContinuousLinearMap.pi_apply, innerSL_apply_apply, inner_featureVec, mercerEval_apply]; rfl

/-- Identification of the canonical reproducing kernel vector `RKHS.kerFun _ x 1` with
`featureVec x`. -/
theorem kerFun_one_eq_featureVec (x : E) :
    RKHS.kerFun (MercerSpace φ lam hpos hsumm hinj) x 1 = featureVec x := by
  apply ext_inner_right ℝ; intro f
  rw [RKHS.kerFun_inner, inner_featureVec, RCLike.inner_apply, RCLike.conj_to_real, mul_one,
    apply_eq_tsum, mercerEval_apply]; rfl

/-- **Mercer reproducing kernel identity**: evaluating `RKHS.kernel` of `MercerSpace` at `1 : ℝ`
recovers the Mercer bilinear series `∑' k, lam k * φ k x * φ k y`. -/
theorem kernel_apply_one (x y : E) :
    RKHS.kernel (MercerSpace φ lam hpos hsumm hinj) x y 1 = ∑' k, lam k * φ k x * φ k y := by
  let kval : ℝ := RKHS.kernel (MercerSpace φ lam hpos hsumm hinj) x y 1
  have h : ⟪kval, (1 : ℝ)⟫_ℝ =
      ⟪RKHS.kerFun (MercerSpace φ lam hpos hsumm hinj) y 1,
        RKHS.kerFun (MercerSpace φ lam hpos hsumm hinj) x 1⟫_ℝ :=
    RKHS.kernel_inner (MercerSpace φ lam hpos hsumm hinj) x y (1 : ℝ) (1 : ℝ)
  rw [RCLike.inner_apply, RCLike.conj_to_real, one_mul, kerFun_one_eq_featureVec,
    kerFun_one_eq_featureVec, inner_raw, lp.inner_eq_tsum] at h
  change kval = _; rw [h]
  refine tsum_congr fun k ↦ ?_
  rw [featureVec_raw_apply, featureVec_raw_apply, RCLike.inner_apply, RCLike.conj_to_real]
  calc (Real.sqrt (lam k) * φ k x) * (Real.sqrt (lam k) * φ k y)
      = (Real.sqrt (lam k) * Real.sqrt (lam k)) * φ k x * φ k y := by ring
    _ = lam k * φ k x * φ k y := by rw [Real.mul_self_sqrt (hpos k).le]

end MercerSpace

/-! #### Concrete Non-Vacuity Witness: Mehler–Hermite RKHS on `ℝ` -/

/-- Pointwise diagonal summability of the Mehler–Hermite kernel for `0 < ρ < 1`. -/
theorem summable_hermite_mercer {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    Summable (fun k : ℕ ↦ ρ ^ k * ((orthonormalHermitePoly k).eval x) ^ 2) := by
  refine (Real.hasSum_hermite_bilinear (by rw [abs_of_pos hρ0]; exact hρ1) x x).summable.congr
    fun k ↦ ?_
  rw [eval_orthonormalHermitePoly, TauCeti.eval_hermiteℝ, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg k.factorial)]; ring

/-- Injectivity of `mercerEval` for the Mehler–Hermite feature system on `ℝ` (`0 < ρ < 1`). -/
theorem injective_hermite_mercer {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Function.Injective
      (mercerEval (fun k x ↦ (orthonormalHermitePoly k).eval x) (fun k ↦ ρ ^ k)) :=
  mercerEval_injective_of_l2_orthonormal (μ := gaussianReal 0 1)
    (fun k ↦ pow_pos hρ0 k) (summable_geometric_of_lt_one hρ0.le hρ1)
    isOrthonormalPolySystem_orthonormalHermitePoly.memLp
    (fun j k ↦ by
      simpa only [polyInner_def] using
        isOrthonormalPolySystem_orthonormalHermitePoly.polyInner_eq j k)

/-- Concrete infinite-dimensional Mehler–Hermite RKHS on `ℝ` with geometric eigenvalues `ρ ^ k`
(`0 < ρ < 1`) and orthonormal probabilists' Hermite eigenfunctions. -/
abbrev HermiteMercerSpace (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : Type :=
  MercerSpace (fun k x ↦ (orthonormalHermitePoly k).eval x) (fun k ↦ ρ ^ k)
    (fun k ↦ pow_pos hρ0 k) (summable_hermite_mercer hρ0 hρ1) (injective_hermite_mercer hρ0 hρ1)

/-- Closed-form reproducing kernel of `HermiteMercerSpace`: `RKHS.kernel _ x y 1` equals Mehler's
Gaussian kernel
`1 / √(1 - ρ ^ 2) * exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))`. -/
theorem hermiteMercerSpace_kernel_apply_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x y : ℝ) :
    RKHS.kernel (HermiteMercerSpace ρ hρ0 hρ1) x y 1 =
      1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))) := by
  rw [MercerSpace.kernel_apply_one,
    ← (Real.hasSum_hermite_bilinear (by rw [abs_of_pos hρ0]; exact hρ1) x y).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [eval_orthonormalHermitePoly, eval_orthonormalHermitePoly, TauCeti.eval_hermiteℝ,
    TauCeti.eval_hermiteℝ]
  calc ρ ^ k * ((Real.sqrt (k.factorial : ℝ))⁻¹ * (aeval x) (Polynomial.hermite k)) *
        ((Real.sqrt (k.factorial : ℝ))⁻¹ * (aeval y) (Polynomial.hermite k))
      = ρ ^ k * ((Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k.factorial : ℝ))⁻¹) *
          (aeval x) (Polynomial.hermite k) * (aeval y) (Polynomial.hermite k) := by ring
    _ = ρ ^ k / (k.factorial : ℝ) * (aeval x) (Polynomial.hermite k) *
          (aeval y) (Polynomial.hermite k) := by
          rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k.factorial), div_eq_mul_inv]

end MercerRKHS

/-! ### Section 5: Spectral Truncation and Orthogonal Projection Property -/

section SpectralTruncation

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Finite-rank spectral truncation operator `S_{e, K} : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` sending
`f ↦ ∑ k ∈ Finset.range (K + 1), ⟪P k, f⟫_ℝ • P k`. -/
def spectralTruncation (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ k ∈ Finset.range (K + 1), (innerSL ℝ (P k)).smulRight (P k)

/-- Unfolding lemma for `spectralTruncation`. -/
theorem spectralTruncation_def (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    spectralTruncation P K = ∑ k ∈ Finset.range (K + 1), (innerSL ℝ (P k)).smulRight (P k) := by
  rfl

@[simp, grind =] theorem spectralTruncation_apply (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ)
    (f : Lp ℝ 2 μ) :
    spectralTruncation P K f = ∑ k ∈ Finset.range (K + 1), ⟪P k, f⟫_ℝ • P k := by
  simp [spectralTruncation_def]

/-- Finite-dimensional span `span ℝ {P 0, ..., P K}` of the first `K + 1` basis elements in
`Lp ℝ 2 μ`. -/
def finiteEigenSpan (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (P '' ↑(Finset.range (K + 1)))

/-- Unfolding lemma for `finiteEigenSpan`. -/
theorem finiteEigenSpan_def (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    finiteEigenSpan P K = Submodule.span ℝ (P '' ↑(Finset.range (K + 1))) := by rfl

/-- `finiteEigenSpan P K` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFiniteEigenSpan (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    FiniteDimensional ℝ (finiteEigenSpan P K) :=
  FiniteDimensional.span_of_finite ℝ (((Finset.range (K + 1)).finite_toSet).image P)

/-- `finiteEigenSpan P K` is a complete subspace of `Lp ℝ 2 μ`, hence admits an orthogonal
projection. -/
instance instCompleteSpaceFiniteEigenSpan (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    CompleteSpace (finiteEigenSpan P K) := inferInstance

/-- Every value of `spectralTruncation P K` lies in `finiteEigenSpan P K`. -/
theorem spectralTruncation_mem_finiteEigenSpan (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ)
    (f : Lp ℝ 2 μ) : spectralTruncation P K f ∈ finiteEigenSpan P K := by
  rw [spectralTruncation_apply, finiteEigenSpan_def]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- **Orthogonal projection property**: `spectralTruncation P K f` equals the Hilbert-space
orthogonal projection `(finiteEigenSpan P K).starProjection f` onto `span {P 0, ..., P K}`. -/
theorem spectralTruncation_eq_starProjection (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ)
    (f : Lp ℝ 2 μ) : spectralTruncation P K f = (finiteEigenSpan P K).starProjection f := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (spectralTruncation_mem_finiteEigenSpan P K f) fun w hw ↦ ?_
  rw [finiteEigenSpan_def] at hw
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
    (fun c u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
  rcases hu with ⟨m, hm, rfl⟩; rw [Finset.mem_coe] at hm
  rw [spectralTruncation_apply, inner_sub_left, sum_inner]
  rw [Finset.sum_eq_single m
    (fun k _ hkm ↦ by
      rw [real_inner_smul_left, orthonormal_iff_ite.mp P.orthonormal k m, ite_eq_right hkm,
        mul_zero])
    (fun hnot ↦ (hnot hm).elim)]
  rw [real_inner_smul_left, orthonormal_iff_ite.mp P.orthonormal m m, ite_eq_left rfl, mul_one,
    real_inner_comm, sub_self]

/-- Operator-level identity `spectralTruncation P K = (finiteEigenSpan P K).starProjection`. -/
theorem spectralTruncation_eq_starProjection_clm (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    spectralTruncation P K = (finiteEigenSpan P K).starProjection :=
  ContinuousLinearMap.ext (spectralTruncation_eq_starProjection P K)

/-- `spectralTruncation P K` is self-adjoint on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_spectralTruncation (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    IsSelfAdjoint (spectralTruncation P K) := by
  rw [spectralTruncation_eq_starProjection_clm, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact Submodule.starProjection_isSymmetric (finiteEigenSpan P K)

/-- `spectralTruncation P K` is idempotent: `S_{e, K}(S_{e, K} f) = S_{e, K} f`. -/
theorem spectralTruncation_idem (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) (f : Lp ℝ 2 μ) :
    spectralTruncation P K (spectralTruncation P K f) = spectralTruncation P K f := by
  rw [spectralTruncation_eq_starProjection, Submodule.starProjection_eq_self_iff]
  exact spectralTruncation_mem_finiteEigenSpan P K f

/-- Operator-level idempotence
`spectralTruncation P K ∘L spectralTruncation P K = spectralTruncation P K`. -/
@[simp] theorem spectralTruncation_comp_self (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    spectralTruncation P K ∘L spectralTruncation P K = spectralTruncation P K :=
  ContinuousLinearMap.ext (spectralTruncation_idem P K)

/-- Operator-norm contractivity `‖spectralTruncation P K‖ ≤ 1`. -/
theorem norm_spectralTruncation_le (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ) :
    ‖spectralTruncation P K‖ ≤ 1 := by
  rw [spectralTruncation_eq_starProjection_clm]
  exact Submodule.starProjection_norm_le (finiteEigenSpan P K)

/-- Best `L²(μ)` approximation property: `spectralTruncation P K f` minimizes `‖f - g‖` over all
`g ∈ finiteEigenSpan P K`. -/
theorem norm_sub_spectralTruncation_le_of_mem (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (K : ℕ)
    (f : Lp ℝ 2 μ) {g : Lp ℝ 2 μ} (hg : g ∈ finiteEigenSpan P K) :
    ‖f - spectralTruncation P K f‖ ≤ ‖f - g‖ := by
  let U := finiteEigenSpan P K
  have hg0 : Uᗮ.starProjection g = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hg,
      sub_self]
  have hsub : f - U.starProjection f = Uᗮ.starProjection (f - g) := by
    rw [map_sub, hg0, sub_zero, Submodule.starProjection_orthogonal_val]
  rw [spectralTruncation_eq_starProjection, hsub]
  exact Submodule.norm_starProjection_apply_le Uᗮ (f - g)

/-- Strong convergence `spectralTruncation P K f → f` in `Lp ℝ 2 μ` as `K → ∞`. -/
theorem tendsto_spectralTruncation_atTop (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    Tendsto (fun K ↦ spectralTruncation P K f) atTop (𝓝 f) := by
  have hsum : HasSum (fun k ↦ ⟪P k, f⟫_ℝ • P k) f := by
    simpa only [P.repr_apply_apply] using P.hasSum_repr f
  simpa only [spectralTruncation_apply, Function.comp_def] using
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Explicit `μ`-a.e. polynomial series representation of `spectralTruncation b K f` when the
`HilbertBasis` `b` is represented `μ`-a.e. by an orthonormal polynomial sequence `Q : ℕ → ℝ[X]`. -/
theorem coeFn_spectralTruncation_of_ae_eq_eval {μ : Measure ℝ}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {Q : ℕ → ℝ[X]}
    (hQ : ∀ k, ⇑(b k) =ᵐ[μ] fun x ↦ (Q k).eval x) (K : ℕ) (f : Lp ℝ 2 μ) :
    ⇑(spectralTruncation b K f) =ᵐ[μ]
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (∫ y, f y * (Q k).eval y ∂μ) * (Q k).eval x := by
  have hcoeff : ∀ k, ⟪b k, f⟫_ℝ = ∫ y, f y * (Q k).eval y ∂μ := fun k ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hQ k] with y hy
    rw [hy, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hae_all : ∀ᵐ x ∂μ, ∀ k : Finset.range (K + 1),
      (⟪b k.1, f⟫_ℝ • b k.1 : Lp ℝ 2 μ) x = ⟪b k.1, f⟫_ℝ * (Q k.1).eval x := by
    rw [ae_all_iff]; intro k
    filter_upwards [Lp.coeFn_smul ⟪b k.1, f⟫_ℝ (b k.1), hQ k.1] with x hsm hqk
    rw [hsm, Pi.smul_apply, smul_eq_mul, hqk]
  rw [spectralTruncation_apply]
  filter_upwards [Lp.coeFn_finsetSum (Finset.range (K + 1)) (fun k ↦ ⟪b k, f⟫_ℝ • b k),
    hae_all] with x hsum hx
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hx ⟨k, hk⟩, hcoeff k]

end SpectralTruncation

end Papers.arxiv_2512_13073

end
