module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_13727.LinearDynamics
public import Papers.arxiv_2504_13727.LowRankSuppression
public import Papers.arxiv_2504_13727.NetworkStructures

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm
import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Symmetric and Orthogonal Non-Normal Rank-One Models (`arXiv:2504.13727`)

Formalization of the rank-one network models from Sections 2 and 3, the Section 2 (`L249`)
singular-value sign discrepancy, and the Appendix B (`SuppLin`, `L1024`) ODE leak-term
discrepancy of Yue Wan and Robert Rosenbaum, *High-dimensional dynamics in low-dimensional
networks* (`arXiv:2504.13727`).

## Main declarations

* **Section 2 symmetric rank-one model & `L249` discrepancy**: `symmRankOneSVD`,
  `isCompactSVD_symmRankOneSVD`, `symmRankOne_charpoly_root_eq`, `symmRankOne_charpoly_aeval_self`,
  `symmRankOne_charpoly_aeval_zero`, `symmRankOne_hasSpectralStabilityMargin_iff`,
  `symmRankOne_sub_one_isHurwitzStable_iff`, `symmRankOne_isUnit_one_sub_iff`,
  `symmRankOne_one_sub_inv`, `symmRankOne_one_sub_singularValues_zero`,
  `symmRankOne_one_sub_singularValues_pos`, `symmRankOne_one_sub_inv_singularValues_last`,
  `symmRankOne_one_sub_inv_singularValues_lt`, `symmRankOne_perturbed_isUnit_one_sub`,
  `symmRankOne_perturbed_inv_singularValues_last`, `symmRankOne_perturbed_inv_singularValues_lt`,
  `symmRankOne_perturbed_isHighDimCovarianceSeq`, `symmRankOne_line249_discrepancy`,
  `symmRankOne_line249_witness`.
* **Section 3 orthogonal non-normal rank-one model & covariance spectrum**: `orthRankOneSVD`,
  `isCompactSVD_orthRankOneSVD`, `orthRankOne_mul_self_eq_zero`, `orthRankOne_one_sub_mul_one_add`,
  `orthRankOne_isUnit_one_sub`, `orthRankOne_one_sub_inv`, `orthRankOne_charpoly_root_eq_zero`,
  `orthRankOne_hasSpectralStabilityMargin`, `orthRankOneCov`, `orthRankOneEigPlus`,
  `orthRankOneEigMinus`, `orthRankOneBottomVec`, `orthRankOneCov_mulVec_bottomVec`,
  `orthRankOneBottomVec_dot_self`, `orthRankOneCov_quad_u`, `orthRankOneCov_quad_v`,
  `orthRankOneCov_quad_orth`, `orthRankOneCov_eigenvalues₀`, `orthRankOneCov_eigenvalues₀_card_one`,
  `orthRankOneCov_isLowDimCovarianceSeq`, `orthRankOneBottomVec_quad`,
  `orthRankOneBottomVec_dot_v_sq`, `tendsto_orthRankOneBottomVec`.
* **Appendix B (`SuppLin`, `L1024`) leak-term discrepancy**:
  `fixedPoint_const_solves_leakODE_not_literal`, `tanhField_appendixB_counterexample`.

## Source correspondence

* Section 2 (lines 179–269, Eq. `\label{Edzdt1}`, Figure `\ref{F1}`):
  symmetric rank-one weight model and steady-state inverse spectrum.
* Section 3 (lines 272–319, Figure `\ref{F2}`): orthogonal non-normal rank-one model,
  steady-state covariance eigenspectrum, and low-dimensional dominance.
* Appendix B (`\label{SuppLin}`, lines 1022–1034): fixed-point ODE leak-term analysis.

## Formalization Notes

* **Section 2 (line 249)**: For $W_0 = c \mathbf{u}\mathbf{u}^T$ with $c < 0$, the prose states that
  $[I - W]^{-1}$ has a small singular value near $1 / (1 - |c|)$. Since $1 - c = 1 + |c|$, the
  exact suppressed singular value of $(I - W_0)^{-1}$ is $1 / (1 + |c|) > 0$ (whereas
  $1 / (1 - |c|) < 0$ whenever $c < -1$).
* **Appendix B (`SuppLin`, line 1024)**: The displayed ODE $\tau d\mathbf{z}/dt =
  \mathbf{F}(\mathbf{z}, \boldsymbol{\eta})$ omits the leak term $-\mathbf{z}$; every nonzero
  fixed point $\mathbf{F}(\mathbf{z}_0, \boldsymbol{\eta}_0) = \mathbf{z}_0$ solves
  $\tau d\mathbf{z}/dt = -\mathbf{z} + \mathbf{F}(\mathbf{z}, \boldsymbol{\eta})$ and fails
  $\tau d\mathbf{z}/dt = \mathbf{F}(\mathbf{z}, \boldsymbol{\eta})$.
-/

@[expose] public section

open Filter Matrix Polynomial Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_13727

section PrivateHelpers

private lemma pos_of_dotProduct_eq_one {N : ℕ} {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) : 0 < N :=
  Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hu

private lemma inner_withLp_eq_dotProduct {N : ℕ} (a b : Fin N → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = a ⬝ᵥ b := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma toEuclideanLin_one_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x := by
  rw [← toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma toEuclideanLin_vecMulVec {N : ℕ} (a b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (Matrix.vecMulVec a b).toEuclideanLin x = ⟪WithLp.toLp 2 b, x⟫_ℝ • WithLp.toLp 2 a := by
  ext i
  have hi : ⟪WithLp.toLp 2 b, x⟫_ℝ = b ⬝ᵥ x.ofLp := by
    simpa [WithLp.toLp_ofLp] using inner_withLp_eq_dotProduct b x.ofLp
  rw [hi]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, vecMulVec_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_toLp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMulVec_mulVec' {N : ℕ} (a b x : Fin N → ℝ) :
    Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  simpa using Matrix.vecMulVec_mulVec a b x

private lemma aeval_charpoly_smul_vecMulVec {N : ℕ} (c : ℝ) (u v : Fin N → ℝ) (μ : ℂ) :
    Polynomial.aeval μ (c • Matrix.vecMulVec u v).charpoly =
      μ ^ N - (c : ℂ) * ((u ⬝ᵥ v : ℝ) : ℂ) * μ ^ (N - 1) := by
  have hsmul : c • Matrix.vecMulVec u v = Matrix.vecMulVec (c • u) v := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [hsmul, Matrix.charpoly_vecMulVec, Fintype.card_fin, smul_dotProduct, smul_eq_mul,
    map_sub, map_pow, Polynomial.aeval_X, map_smul, map_pow, Polynomial.aeval_X, Algebra.smul_def,
    Complex.coe_algebraMap]
  push_cast; ring

private lemma isHermitian_eigenvalues₀_eq_of_eigenbasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {μ : Fin N → ℝ} (hμ : Antitone μ) (hb : ∀ i, A.toEuclideanLin (b i) = μ i • b i)
    (k : Fin N) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k) = μ k := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := finCongr (Fintype.card_fin N)
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace (b.reindex e.symm) (fun _ _ hij ↦ hμ hij)
    (fun i ↦ by simpa [OrthonormalBasis.reindex_apply] using hb (e i))
  exact (congrFun heq (Fin.cast (Fintype.card_fin N).symm k)).trans (by simp [e])

private lemma sq_singularValues_of_symm_eigenbasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {σ : Fin N → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσ : Antitone σ)
    (hb : ∀ i, A.toEuclideanLin (b i) = σ i • b i) (k : Fin N) :
    A.toEuclideanLin.singularValues k = σ k := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
    (fun _ _ hij ↦ pow_le_pow_left₀ (hσ₀ _) (hσ hij) 2)
    (fun i ↦ by rw [LinearMap.comp_apply, hb i, map_smul, hadj, hb i, smul_smul, sq]; simp) k
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg k) (hσ₀ k)).mp hsq

private lemma mul_transpose_eigenvalues₀_eq_sq_singularValues {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (hk : k < N) :
    let hH : (Q * Qᵀ).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self Q
    hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, hk⟩) =
      (Q.toEuclideanLin.singularValues k) ^ 2 := by
  intro hH
  have hk' : k < Fintype.card (Fin N) := by simpa using hk
  have hlin : Q.toEuclideanLin ∘ₗ LinearMap.adjoint Q.toEuclideanLin = (Q * Qᵀ).toEuclideanLin := by
    rw [← conjTranspose_eq_transpose_of_trivial Q, ← toEuclideanLin_conjTranspose_eq_adjoint]
    ext x i; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  have hcongr := congrFun (LinearMap.IsSymmetric.eigenvalues_congr hlin
    Q.toEuclideanLin.isSymmetric_self_comp_adjoint (isSymmetric_toEuclideanLin_iff.mpr hH)
    finrank_euclideanSpace) ⟨k, hk'⟩
  rw [Q.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    finrank_euclideanSpace hk']
  simpa [Matrix.IsHermitian.eigenvalues₀] using hcongr.symm

private lemma rankOneSVD_eval_eq {N : ℕ} (a b : Fin N → ℝ) (c : ℝ) :
    (⟨Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * a i, fun _ ↦ |c|,
      Matrix.of fun j _ ↦ b j⟩ : CompactSVD N N 1).eval = c • Matrix.vecMulVec a b := by
  ext i j
  rw [CompactSVD.eval_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  split_ifs with hc
  · rw [abs_of_nonneg hc]; ring
  · rw [abs_of_neg (lt_of_not_ge hc)]; ring

private lemma isCompactSVD_rankOne_raw {N : ℕ} {a b : Fin N → ℝ} (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (c : ℝ) :
    (⟨Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * a i, fun _ ↦ |c|,
      Matrix.of fun j _ ↦ b j⟩ : CompactSVD N N 1).IsCompactSVD
      (c • Matrix.vecMulVec a b) := by
  rw [CompactSVD.isCompactSVD_iff]
  refine ⟨?_, ?_, fun _ ↦ abs_nonneg c, (rankOneSVD_eval_eq a b c).symm⟩
  · ext p q; fin_cases p; fin_cases q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte]
    calc ∑ x : Fin N, ((if 0 ≤ c then (1 : ℝ) else -1) * a x) *
            ((if 0 ≤ c then (1 : ℝ) else -1) * a x)
        = a ⬝ᵥ a := Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
      _ = 1 := ha
  · ext p q; fin_cases p; fin_cases q
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hb

section L2NormHelper
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_toEuclideanLin_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin A - toEuclideanLin B)‖ = ‖A - B‖ := by
  rw [show toEuclideanLin A - toEuclideanLin B = toEuclideanLin (A - B) from (map_sub _ A B).symm,
    ← coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

end L2NormHelper

end PrivateHelpers

/-! ### 1. Symmetric Rank-One Model (`Sec. 2`, `L249`) -/

section SymmetricRankOne

variable {N : ℕ}

/-- Compact rank-one SVD candidate for `c • vecMulVec u u`, placing the sign of `c` on `U`
and `|c|` on `s 0`. -/
noncomputable def symmRankOneSVD (u : Fin N → ℝ) (c : ℝ) : CompactSVD N N 1 :=
  ⟨Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * u i, fun _ ↦ |c|,
    Matrix.of fun j _ ↦ u j⟩

/-- Definitional expansion of `symmRankOneSVD`. -/
theorem symmRankOneSVD_def (u : Fin N → ℝ) (c : ℝ) :
    symmRankOneSVD u c =
      ⟨Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * u i,
        fun _ ↦ |c|, Matrix.of fun j _ ↦ u j⟩ := rfl

/-- Left singular matrix of `symmRankOneSVD`. -/
@[simp, grind =] theorem symmRankOneSVD_U (u : Fin N → ℝ) (c : ℝ) :
    (symmRankOneSVD u c).U = Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * u i := rfl

/-- Singular values vector of `symmRankOneSVD`. -/
@[simp, grind =] theorem symmRankOneSVD_s (u : Fin N → ℝ) (c : ℝ) :
    (symmRankOneSVD u c).s = fun _ ↦ |c| := rfl

/-- Right singular matrix of `symmRankOneSVD`. -/
@[simp, grind =] theorem symmRankOneSVD_V (u : Fin N → ℝ) (c : ℝ) :
    (symmRankOneSVD u c).V = Matrix.of fun j _ ↦ u j := rfl

/-- Evaluated matrix of `symmRankOneSVD u c` equals `c • vecMulVec u u`. -/
@[simp, grind =] theorem symmRankOneSVD_eval (u : Fin N → ℝ) (c : ℝ) :
    (symmRankOneSVD u c).eval = c • Matrix.vecMulVec u u := rankOneSVD_eval_eq u u c

/-- When `u ⬝ᵥ u = 1`, `symmRankOneSVD u c` is a valid compact SVD of `c • vecMulVec u u`. -/
theorem isCompactSVD_symmRankOneSVD {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) :
    (symmRankOneSVD u c).IsCompactSVD (c • Matrix.vecMulVec u u) :=
  isCompactSVD_rankOne_raw hu hu c

/-- Every complex eigenvalue of `c • vecMulVec u u` (`u ⬝ᵥ u = 1`) equals `c` or `0`. -/
theorem symmRankOne_charpoly_root_eq {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) {μ : ℂ}
    (hμ : Polynomial.aeval μ (c • Matrix.vecMulVec u u).charpoly = 0) :
    μ = (c : ℂ) ∨ μ = 0 := by
  have hN := pos_of_dotProduct_eq_one hu
  rw [aeval_charpoly_smul_vecMulVec, hu, Complex.ofReal_one, mul_one,
    show μ ^ N - (c : ℂ) * μ ^ (N - 1) = μ ^ (N - 1) * (μ - c) by
      rw [mul_sub, ← pow_succ, Nat.sub_add_cancel hN, mul_comm (μ ^ (N - 1))]] at hμ
  exact (mul_eq_zero.mp hμ).elim
    (fun h ↦ Or.inr (eq_zero_of_pow_eq_zero h)) (fun h ↦ Or.inl (sub_eq_zero.mp h))

/-- For `u ⬝ᵥ u = 1`, `(c : ℂ)` is a root of `(c • vecMulVec u u).charpoly`. -/
theorem symmRankOne_charpoly_aeval_self {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) :
    Polynomial.aeval (c : ℂ) (c • Matrix.vecMulVec u u).charpoly = 0 := by
  have hN := pos_of_dotProduct_eq_one hu
  rw [aeval_charpoly_smul_vecMulVec, hu, Complex.ofReal_one, mul_one,
    show (c : ℂ) ^ N = (c : ℂ) * (c : ℂ) ^ (N - 1) by rw [← pow_succ', Nat.sub_add_cancel hN],
    sub_self]

/-- When `2 ≤ N` and `u ⬝ᵥ u = 1`, `0` is a root of `(c • vecMulVec u u).charpoly`. -/
theorem symmRankOne_charpoly_aeval_zero {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hN : 2 ≤ N)
    (c : ℝ) :
    Polynomial.aeval (0 : ℂ) (c • Matrix.vecMulVec u u).charpoly = 0 := by
  rw [aeval_charpoly_smul_vecMulVec, hu, Complex.ofReal_one, mul_one,
    zero_pow (by omega), zero_pow (by omega), mul_zero, sub_zero]

/-- Spectral stability margin criterion for `c • vecMulVec u u`. -/
theorem symmRankOne_hasSpectralStabilityMargin_iff {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (c d : ℝ) :
    HasSpectralStabilityMargin (c • Matrix.vecMulVec u u) d ↔
      0 < d ∧ c ≤ 1 - d ∧ (2 ≤ N → d ≤ 1) := by
  rw [hasSpectralStabilityMargin_iff]
  refine ⟨fun ⟨hd, hroots⟩ ↦ ⟨hd, ?_, fun hN ↦ ?_⟩, fun ⟨hd, hcd, hdN⟩ ↦ ⟨hd, fun μ hμ ↦ ?_⟩⟩
  · simpa only [Complex.ofReal_re] using hroots (c : ℂ) (symmRankOne_charpoly_aeval_self hu c)
  · have hre := hroots 0 (symmRankOne_charpoly_aeval_zero hu hN c)
    simp only [Complex.zero_re] at hre; linarith
  · rcases symmRankOne_charpoly_root_eq hu c hμ with rfl | rfl
    · simpa only [Complex.ofReal_re] using hcd
    · by_cases hN2 : 2 ≤ N
      · simp only [Complex.zero_re]; linarith [hdN hN2]
      · have hN1 : N = 1 := by have := pos_of_dotProduct_eq_one hu; omega
        rw [aeval_charpoly_smul_vecMulVec, hu, hN1] at hμ
        have hc0 : c = 0 := Complex.ofReal_eq_zero.mp (by simpa using hμ)
        subst hc0; simpa only [Complex.zero_re] using hcd

/-- Hurwitz stability criterion for the symmetric rank-one Jacobian `c • vecMulVec u u - 1`. -/
theorem symmRankOne_sub_one_isHurwitzStable_iff {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) :
    (c • Matrix.vecMulVec u u - 1).IsHurwitzStable ↔ c < 1 := by
  constructor
  · intro h
    let uC : Fin N → ℂ := fun i ↦ (u i : ℂ)
    have huC : uC ⬝ᵥ uC = 1 := by simpa [uC, dotProduct] using congrArg ((↑) : ℝ → ℂ) hu
    have huC0 : uC ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at huC; exact zero_ne_one huC
    have heig : ((c • Matrix.vecMulVec u u - 1).map (algebraMap ℝ ℂ)) *ᵥ uC =
        ((c : ℂ) - 1) • uC := by
      ext i; simp only [Matrix.mulVec, dotProduct, map_apply, Complex.coe_algebraMap, smul_eq_mul,
        Pi.smul_apply, uC]
      calc ∑ j : Fin N, ((c * (u i * u j) - if i = j then 1 else 0 : ℝ) : ℂ) * (u j : ℂ)
          = (c : ℂ) * (u i : ℂ) * (uC ⬝ᵥ uC) -
              ∑ j : Fin N, (if i = j then (u j : ℂ) else 0) := by
            simp_rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib,
              dotProduct, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun j _ ↦ by ring
            · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        _ = ((c : ℂ) - 1) * (u i : ℂ) := by
            rw [huC, Finset.sum_ite_eq Finset.univ i fun j ↦ (u j : ℂ)]
            simp only [Finset.mem_univ, ↓reduceIte]; ring
    have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).1 h ((c : ℂ) - 1) uC huC0 heig
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hre; linarith
  · intro hc
    exact ((symmRankOne_hasSpectralStabilityMargin_iff hu c (min ((1 - c) / 2) 1)).mpr
      ⟨lt_min (by linarith) one_pos, by linarith [min_le_left ((1 - c) / 2) 1],
        fun _ ↦ min_le_right _ _⟩).isHurwitzStable_sub_one

/-- Sherman–Morrison invertibility equivalence for `1 - c • vecMulVec u u` (`u ⬝ᵥ u = 1`). -/
theorem symmRankOne_isUnit_one_sub_iff {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) :
    IsUnit (1 - c • Matrix.vecMulVec u u) ↔ c ≠ 1 := by
  rw [sub_eq_add_neg, ← neg_smul,
    Matrix.sherman_morrison_isUnit_add_smul_iff (A := (1 : Matrix (Fin N) (Fin N) ℝ))
      isUnit_one (-c) u u]
  simp only [inv_one, one_mulVec, hu, mul_one, ne_eq]
  exact ⟨fun h h1 ↦ h (by linarith), fun h h1 ↦ h (by linarith)⟩

/-- Sherman–Morrison exact inverse formula for `1 - c • vecMulVec u u` when `c ≠ 1`. -/
theorem symmRankOne_one_sub_inv {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) {c : ℝ} (hc : c ≠ 1) :
    (1 - c • Matrix.vecMulVec u u)⁻¹ = 1 + (c / (1 - c)) • Matrix.vecMulVec u u := by
  rw [sub_eq_add_neg, ← neg_smul]
  have hd : 1 + (-c) * (u ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℝ)⁻¹ *ᵥ u)) ≠ 0 := by
    simp only [inv_one, one_mulVec, hu, mul_one]; exact sub_ne_zero.mpr hc.symm
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec isUnit_one (-c) hd,
    inv_one, one_mulVec, vecMul_one, hu, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private lemma symmRankOne_one_sub_singularValues_aux {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c ≤ 0) (k : Fin N) :
    ((1 - c • Matrix.vecMulVec u u).toEuclideanLin).singularValues k =
      if (k : ℕ) = 0 then 1 + |c| else 1 := by
  have hN := pos_of_dotProduct_eq_one hu
  let A : Matrix (Fin N) (Fin N) ℝ := 1 - c • Matrix.vecMulVec u u
  have hA : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial]
    congr 2; ext i j; simp [vecMulVec_apply, mul_comm]
  let u₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  have hu₂ : ‖u₂‖ = 1 := by
    have hsq : ‖u₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_withLp_eq_dotProduct, hu]
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg u₂])
  let k₀ : Fin N := ⟨0, hN⟩
  let v₀ : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ if i = k₀ then u₂ else 0
  have hv₀ : Orthonormal ℝ (({k₀} : Set (Fin N)).domRestrict v₀) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)
    subst hab; simp [v₀, Set.mem_singleton_iff.mp a.2, hu₂]
  obtain ⟨b, hb⟩ := hv₀.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have hbk₀ : b k₀ = u₂ := by simpa [v₀] using hb k₀ (Set.mem_singleton k₀)
  let σ : Fin N → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 + |c| else 1
  have hσ₀ : ∀ i, 0 ≤ σ i := fun i ↦ by dsimp only [σ]; split_ifs <;> linarith [abs_nonneg c]
  have hσ_anti : Antitone σ := fun i j hij ↦ by
    dsimp only [σ]; split_ifs <;> first | exact le_rfl | linarith [abs_nonneg c] |
      (have : (i : ℕ) ≤ j := hij; omega)
  have heig : ∀ i, A.toEuclideanLin (b i) = σ i • b i := fun i ↦ by
    have hact : A.toEuclideanLin (b i) = b i - (c * ⟪u₂, b i⟫_ℝ) • u₂ := by
      simp only [A, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_one_apply, toEuclideanLin_vecMulVec, smul_smul]; rfl
    rw [hact]
    by_cases hi0 : i = k₀
    · subst hi0; rw [hbk₀, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
      simp only [σ, show (k₀ : ℕ) = 0 from rfl, ↓reduceIte, abs_of_nonpos hc]; module
    · have horth : ⟪u₂, b i⟫_ℝ = 0 := by
        rw [← hbk₀]; simp [orthonormal_iff_ite.mp b.orthonormal k₀ i, Ne.symm hi0]
      simp only [σ, show (i : ℕ) ≠ 0 from fun h ↦ hi0 (Fin.ext h), ↓reduceIte, horth,
        mul_zero, zero_smul, sub_zero, one_smul]
  exact sq_singularValues_of_symm_eigenbasis hA b hσ₀ hσ_anti heig k

/-- Leading singular value of `1 - c • vecMulVec u u` for `c ≤ 0` and `u ⬝ᵥ u = 1`. -/
theorem symmRankOne_one_sub_singularValues_zero {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c ≤ 0) :
    ((1 - c • Matrix.vecMulVec u u).toEuclideanLin).singularValues 0 = 1 + |c| := by
  simpa using symmRankOne_one_sub_singularValues_aux hu hc ⟨0, pos_of_dotProduct_eq_one hu⟩

/-- Subleading singular values of `1 - c • vecMulVec u u` for `c ≤ 0` and `0 < j < N`. -/
theorem symmRankOne_one_sub_singularValues_pos {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c ≤ 0) {j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    ((1 - c • Matrix.vecMulVec u u).toEuclideanLin).singularValues j = 1 := by
  simpa [Nat.ne_of_gt hj0] using symmRankOne_one_sub_singularValues_aux hu hc ⟨j, hjN⟩

/-- Smallest singular value of `(1 - c • vecMulVec u u)⁻¹` for `c ≤ 0` and `u ⬝ᵥ u = 1`. -/
theorem symmRankOne_one_sub_inv_singularValues_last {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c ≤ 0) :
    ((1 - c • Matrix.vecMulVec u u)⁻¹.toEuclideanLin).singularValues (N - 1) = (1 + |c|)⁻¹ := by
  have hN := pos_of_dotProduct_eq_one hu
  have hunit := (symmRankOne_isUnit_one_sub_iff hu c).mpr (by linarith)
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
  have h := Matrix.singularValues_inv_apply hunit iLast
  rw [show iLast.rev = ⟨0, hN⟩ from Fin.ext (by simp [iLast, Fin.val_rev]; omega)] at h
  simpa [iLast] using h.trans (congrArg (·⁻¹) (symmRankOne_one_sub_singularValues_zero hu hc))

/-- Top `N - 1` singular values of `(1 - c • vecMulVec u u)⁻¹` equal `1` for `c ≤ 0`. -/
theorem symmRankOne_one_sub_inv_singularValues_lt {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c : ℝ} (hc : c ≤ 0) {k : ℕ} (hk : k < N - 1) :
    ((1 - c • Matrix.vecMulVec u u)⁻¹.toEuclideanLin).singularValues k = 1 := by
  have hunit := (symmRankOne_isUnit_one_sub_iff hu c).mpr (by linarith)
  let ik : Fin N := ⟨k, by omega⟩
  have h := Matrix.singularValues_inv_apply hunit ik
  have h1 := symmRankOne_one_sub_singularValues_pos hu hc
    (by simp [ik, Fin.val_rev]; omega) ik.rev.isLt
  simpa [ik] using h.trans (by rw [h1, inv_one])

section PerturbedSymmRankOne

open scoped Matrix.Norms.L2Operator

/-- Invertibility of `1 - (c • vecMulVec u u + W₁)` when `c ≤ 0` and `‖W₁‖ ≤ ρ < 1`. -/
theorem symmRankOne_perturbed_isUnit_one_sub (u : Fin N → ℝ)
    {c ρ : ℝ} (hc : c ≤ 0) {W₁ : Matrix (Fin N) (Fin N) ℝ} (hW₁ : ‖W₁‖ ≤ ρ) (hρ : ρ < 1) :
    IsUnit (1 - (c • Matrix.vecMulVec u u + W₁)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun h ↦ hv (by simpa [x] using congrArg WithLp.ofLp h)
  have hmv' : (1 - c • Matrix.vecMulVec u u) *ᵥ v - W₁ *ᵥ v = 0 := by
    rwa [← Matrix.sub_mulVec, ← sub_add_eq_sub_sub]
  have hsplit : (1 - c • Matrix.vecMulVec u u).toEuclideanLin x = W₁.toEuclideanLin x := by
    rw [← sub_eq_zero]; ext i
    simp only [PiLp.sub_apply, toEuclideanLin, toLpLin_apply]
    exact congrFun hmv' i
  have hinner : ‖x‖ ^ 2 ≤ ⟪x, (1 - c • Matrix.vecMulVec u u).toEuclideanLin x⟫_ℝ := by
    have hact : (1 - c • Matrix.vecMulVec u u).toEuclideanLin x =
        x - (c * ⟪WithLp.toLp 2 u, x⟫_ℝ) • WithLp.toLp 2 u := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_one_apply, toEuclideanLin_vecMulVec, smul_smul]
    have hcomm : ⟪x, WithLp.toLp 2 u⟫_ℝ = ⟪WithLp.toLp 2 u, x⟫_ℝ := real_inner_comm _ _
    rw [hact, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hcomm]
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg ⟪WithLp.toLp 2 u, x⟫_ℝ)]
  have hnorm : ‖x‖ ≤ ‖W₁.toEuclideanLin x‖ := by
    rw [← hsplit]
    have hle := hinner.trans (le_trans (le_abs_self _)
      (abs_real_inner_le_norm x ((1 - c • Matrix.vecMulVec u u).toEuclideanLin x)))
    exact le_of_mul_le_mul_left (by simpa [sq] using hle) (norm_pos_iff.mpr hx0)
  have hW₁_le : ‖W₁.toEuclideanLin x‖ ≤ ρ * ‖x‖ := by
    rw [← toEuclideanCLM_apply]
    exact ((toEuclideanCLM (𝕜 := ℝ) W₁).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by rwa [l2_opNorm_toEuclideanCLM]) (norm_nonneg x))
  nlinarith [norm_pos_iff.mpr hx0]

private lemma symmRankOne_perturbed_inv_singularValues_aux (u : Fin N → ℝ)
    {c ρ σ₀ : ℝ} (hc : c ≤ 0) {W₁ : Matrix (Fin N) (Fin N) ℝ} (hW₁ : ‖W₁‖ ≤ ρ) (hρ : ρ < 1)
    (k : Fin N)
    (hσ₀ : ((1 - c • Matrix.vecMulVec u u).toEuclideanLin).singularValues (k.rev : ℕ) = σ₀)
    (hpos : 0 < σ₀ - ρ) :
    let W := c • Matrix.vecMulVec u u + W₁
    (σ₀ + ρ)⁻¹ ≤ ((1 - W)⁻¹.toEuclideanLin).singularValues k ∧
      ((1 - W)⁻¹.toEuclideanLin).singularValues k ≤ (σ₀ - ρ)⁻¹ := by
  intro W
  have hunit := symmRankOne_perturbed_isUnit_one_sub u hc hW₁ hρ
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (1 - W)) (toEuclideanLin (1 - c • Matrix.vecMulVec u u)) k.rev
  rw [l2_opNorm_toEuclideanLin_sub,
    show (1 - W) - (1 - c • Matrix.vecMulVec u u) = -W₁ by simp [W],
    norm_neg, hσ₀] at hweyl
  obtain ⟨hlow, hup⟩ := abs_le.mp hweyl
  have hσ_lo : σ₀ - ρ ≤ (toEuclideanLin (1 - W)).singularValues k.rev := by linarith
  have hσ_hi : (toEuclideanLin (1 - W)).singularValues k.rev ≤ σ₀ + ρ := by linarith
  have hσ_pos : 0 < (toEuclideanLin (1 - W)).singularValues k.rev := lt_of_lt_of_le hpos hσ_lo
  have hinv := Matrix.singularValues_inv_apply hunit k
  change ((1 - W)⁻¹.toEuclideanLin).singularValues k =
    ((toEuclideanLin (1 - W)).singularValues k.rev)⁻¹ at hinv
  rw [hinv]
  exact ⟨(inv_le_inv₀ (by linarith) hσ_pos).mpr hσ_hi,
    (inv_le_inv₀ hσ_pos hpos).mpr hσ_lo⟩

/-- Weyl singular-value bounds for the smallest singular value of `(1 - W)⁻¹` under
`W = c • vecMulVec u u + W₁` (`c ≤ 0`, `‖W₁‖ ≤ ρ < 1`). -/
theorem symmRankOne_perturbed_inv_singularValues_last {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c ρ : ℝ} (hc : c ≤ 0) {W₁ : Matrix (Fin N) (Fin N) ℝ} (hW₁ : ‖W₁‖ ≤ ρ) (hρ : ρ < 1) :
    let W := c • Matrix.vecMulVec u u + W₁
    (1 + |c| + ρ)⁻¹ ≤ ((1 - W)⁻¹.toEuclideanLin).singularValues (N - 1) ∧
      ((1 - W)⁻¹.toEuclideanLin).singularValues (N - 1) ≤ (1 + |c| - ρ)⁻¹ := by
  have hN := pos_of_dotProduct_eq_one hu
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
  have hrev0 : (iLast.rev : ℕ) = 0 := by simp [iLast, Fin.val_rev]; omega
  exact symmRankOne_perturbed_inv_singularValues_aux u hc hW₁ hρ iLast
    (by rw [hrev0]; exact symmRankOne_one_sub_singularValues_zero hu hc)
    (by linarith [abs_nonneg c])

/-- Weyl singular-value bounds for the top `N - 1` singular values of `(1 - W)⁻¹` under
`W = c • vecMulVec u u + W₁` (`c ≤ 0`, `‖W₁‖ ≤ ρ < 1`). -/
theorem symmRankOne_perturbed_inv_singularValues_lt {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    {c ρ : ℝ} (hc : c ≤ 0) {W₁ : Matrix (Fin N) (Fin N) ℝ} (hW₁ : ‖W₁‖ ≤ ρ) (hρ : ρ < 1)
    {k : ℕ} (hk : k < N - 1) :
    let W := c • Matrix.vecMulVec u u + W₁
    (1 + ρ)⁻¹ ≤ ((1 - W)⁻¹.toEuclideanLin).singularValues k ∧
      ((1 - W)⁻¹.toEuclideanLin).singularValues k ≤ (1 - ρ)⁻¹ := by
  let ik : Fin N := ⟨k, by omega⟩
  exact symmRankOne_perturbed_inv_singularValues_aux u hc hW₁ hρ ik
    (symmRankOne_one_sub_singularValues_pos hu hc (by simp [ik, Fin.val_rev]; omega) ik.rev.isLt)
    (by linarith)

/-- High-dimensionality of steady-state covariance for the perturbed symmetric rank-one model
with `c N ≤ 0` and `‖W₁ N‖ ≤ ρ < 1` eventually. -/
theorem symmRankOne_perturbed_isHighDimCovarianceSeq
    (u : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ) (W₁ : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hc : ∀ᶠ N in atTop, c N ≤ 0)
    (hW₁ : ∀ᶠ N in atTop, ‖W₁ N‖ ≤ ρ) (hρ : ρ < 1) :
    let W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ :=
      fun N ↦ c N • Matrix.vecMulVec (u N) (u N) + W₁ N
    let C : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N ↦ (1 - W N)⁻¹ * ((1 - W N)⁻¹)ᵀ
    have hC : ∀ N, (C N).IsHermitian := fun N ↦ by
      dsimp only [C]; rw [← conjTranspose_eq_transpose_of_trivial]
      exact isHermitian_mul_conjTranspose_self _
    IsHighDimCovarianceSeq hC := by
  intro W C hC
  rw [isHighDimCovarianceSeq_iff, isLowDimCovarianceSeq_iff]
  rintro ⟨r, hr, _, _, hlim⟩
  obtain ⟨N₀, hN₀⟩ := hW₁.exists
  have hρ_nn : 0 ≤ ρ := (norm_nonneg (W₁ N₀)).trans hN₀
  let c₀ : ℝ := ((1 + ρ)⁻¹ / (1 - ρ)⁻¹) ^ 2
  have hc₀_pos : 0 < c₀ :=
    sq_pos_of_pos (div_pos (inv_pos.2 (by linarith)) (inv_pos.2 (by linarith)))
  have hlt := (tendsto_order.mp (hlim 0 r (by omega) le_rfl)).2 c₀ hc₀_pos
  obtain ⟨N, hNu, hNc, hNW₁, hNgt, hNlt⟩ :=
    (hu.and (hc.and (hW₁.and ((eventually_gt_atTop (r + 1)).and hlt)))).exists
  have hrN : r < N := by omega
  have h0N : 0 < N := by omega
  rw [dite_eq_left_of_eq_true (eq_true ⟨hrN, h0N⟩),
    mul_transpose_eigenvalues₀_eq_sq_singularValues (1 - W N)⁻¹ hrN,
    mul_transpose_eigenvalues₀_eq_sq_singularValues (1 - W N)⁻¹ h0N] at hNlt
  have hbr := symmRankOne_perturbed_inv_singularValues_lt hNu hNc hNW₁ hρ (k := r) (by omega)
  have hb0 := symmRankOne_perturbed_inv_singularValues_lt hNu hNc hNW₁ hρ (k := 0) (by omega)
  have hinv_pos : 0 < (1 + ρ)⁻¹ := inv_pos.2 (by linarith)
  have h0_pos : 0 < (1 - W N)⁻¹.toEuclideanLin.singularValues 0 := lt_of_lt_of_le hinv_pos hb0.1
  have hc₀_le : c₀ ≤ ((1 - W N)⁻¹.toEuclideanLin.singularValues r) ^ 2 /
      ((1 - W N)⁻¹.toEuclideanLin.singularValues 0) ^ 2 := by
    rw [show c₀ = (1 + ρ)⁻¹ ^ 2 / (1 - ρ)⁻¹ ^ 2 by simp only [c₀, div_pow]]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hinv_pos.le hbr.1 2)
      (sq_pos_of_pos h0_pos) (pow_le_pow_left₀ h0_pos.le hb0.2 2)
  linarith

end PerturbedSymmRankOne

/-- Singular-value sign discrepancy for symmetric rank-one weights when `c < -1`:
`1 / (1 - |c|) < 0`, whereas `σ_{N-1}((1 - W₀)⁻¹) = 1 / (1 + |c|) > 0`. -/
theorem symmRankOne_line249_discrepancy {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) {c : ℝ} (hc : c < -1) :
    1 / (1 - |c|) < 0 ∧
      0 < ((1 - c • Matrix.vecMulVec u u)⁻¹.toEuclideanLin).singularValues (N - 1) ∧
      ((1 - c • Matrix.vecMulVec u u)⁻¹.toEuclideanLin).singularValues (N - 1) =
        1 / (1 + |c|) := by
  have habs : 1 < |c| := by rw [abs_of_neg (by linarith)]; linarith
  have hsv := symmRankOne_one_sub_inv_singularValues_last hu (by linarith : c ≤ 0)
  rw [one_div, one_div]
  exact ⟨inv_lt_zero.mpr (by linarith), hsv ▸ inv_pos.mpr (by linarith [abs_nonneg c]), hsv⟩

/-- Concrete `N = 2`, `c = -10` witness for the symmetric rank-one singular-value discrepancy. -/
theorem symmRankOne_line249_witness :
    let u : Fin 2 → ℝ := ![1, 0]
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := (-10 : ℝ) • Matrix.vecMulVec u u
    u ⬝ᵥ u = 1 ∧ (W₀ - 1).IsHurwitzStable ∧ HasSpectralStabilityMargin W₀ 1 ∧
      IsUnit (1 - W₀) ∧ 1 / (1 - |(-10 : ℝ)|) = -(1 / 9 : ℝ) ∧
      ((1 - W₀)⁻¹.toEuclideanLin).singularValues 1 = 1 / 11 ∧
      1 / (1 - |(-10 : ℝ)|) < 0 ∧ 0 < ((1 - W₀)⁻¹.toEuclideanLin).singularValues 1 := by
  intro u W₀
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_two]
  have hdisc := symmRankOne_line249_discrepancy hu (c := -10) (by norm_num)
  have hval : ((1 - W₀)⁻¹.toEuclideanLin).singularValues 1 = 1 / 11 := by
    simpa [W₀] using hdisc.2.2.trans (by norm_num)
  refine ⟨hu, (symmRankOne_sub_one_isHurwitzStable_iff hu (-10)).mpr (by norm_num),
    (symmRankOne_hasSpectralStabilityMargin_iff hu (-10) 1).mpr
      ⟨one_pos, by norm_num, fun _ ↦ le_rfl⟩,
    (symmRankOne_isUnit_one_sub_iff hu (-10)).mpr (by norm_num), by norm_num, hval,
    hdisc.1, ?_⟩
  rw [hval]; norm_num

end SymmetricRankOne

/-! ### 2. Orthogonal Non-Normal Rank-One Model (`Sec. 3`) -/

section OrthogonalRankOne

variable {N : ℕ}

/-- Compact rank-one SVD candidate for `c • vecMulVec u v`. -/
noncomputable def orthRankOneSVD (u v : Fin N → ℝ) (c : ℝ) : CompactSVD N N 1 :=
  ⟨Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * u i, fun _ ↦ |c|,
    Matrix.of fun j _ ↦ v j⟩

/-- Definitional expansion of `orthRankOneSVD`. -/
theorem orthRankOneSVD_def (u v : Fin N → ℝ) (c : ℝ) :
    orthRankOneSVD u v c =
      ⟨Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * u i,
        fun _ ↦ |c|, Matrix.of fun j _ ↦ v j⟩ := rfl

/-- Left singular matrix of `orthRankOneSVD`. -/
@[simp, grind =] theorem orthRankOneSVD_U (u v : Fin N → ℝ) (c : ℝ) :
    (orthRankOneSVD u v c).U =
      Matrix.of fun i _ ↦ (if 0 ≤ c then (1 : ℝ) else -1) * u i := rfl

/-- Singular values vector of `orthRankOneSVD`. -/
@[simp, grind =] theorem orthRankOneSVD_s (u v : Fin N → ℝ) (c : ℝ) :
    (orthRankOneSVD u v c).s = fun _ ↦ |c| := rfl

/-- Right singular matrix of `orthRankOneSVD`. -/
@[simp, grind =] theorem orthRankOneSVD_V (u v : Fin N → ℝ) (c : ℝ) :
    (orthRankOneSVD u v c).V = Matrix.of fun j _ ↦ v j := rfl

/-- Evaluated matrix of `orthRankOneSVD u v c` equals `c • vecMulVec u v`. -/
@[simp, grind =] theorem orthRankOneSVD_eval (u v : Fin N → ℝ) (c : ℝ) :
    (orthRankOneSVD u v c).eval = c • Matrix.vecMulVec u v := rankOneSVD_eval_eq u v c

/-- When `u ⬝ᵥ u = 1` and `v ⬝ᵥ v = 1`, `orthRankOneSVD u v c` is a compact SVD of
`c • vecMulVec u v`. -/
theorem isCompactSVD_orthRankOneSVD {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (c : ℝ) :
    (orthRankOneSVD u v c).IsCompactSVD (c • Matrix.vecMulVec u v) :=
  isCompactSVD_rankOne_raw hu hv c

/-- Orthogonal rank-one matrices `W₀ = c • vecMulVec u v` (`u ⬝ᵥ v = 0`) are nilpotent:
`W₀ * W₀ = 0`. -/
theorem orthRankOne_mul_self_eq_zero {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    (c • Matrix.vecMulVec u v) * (c • Matrix.vecMulVec u v) = 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm v u, huv,
    zero_smul, Matrix.vecMulVec_zero, smul_zero, smul_zero]

/-- Exact inverse identity `(1 - W₀) * (1 + W₀) = 1` for `W₀ = c • vecMulVec u v`. -/
theorem orthRankOne_one_sub_mul_one_add {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    (1 - c • Matrix.vecMulVec u v) * (1 + c • Matrix.vecMulVec u v) = 1 := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    orthRankOne_mul_self_eq_zero huv c, sub_zero, sub_add_cancel]

/-- For `u ⬝ᵥ v = 0`, `1 - c • vecMulVec u v` is invertible for every `c : ℝ`. -/
theorem orthRankOne_isUnit_one_sub {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    IsUnit (1 - c • Matrix.vecMulVec u v) :=
  ⟨⟨1 - c • Matrix.vecMulVec u v, 1 + c • Matrix.vecMulVec u v,
    orthRankOne_one_sub_mul_one_add huv c, by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        orthRankOne_mul_self_eq_zero huv c, add_zero, add_sub_cancel_right]⟩, rfl⟩

/-- Exact inverse `(1 - c • vecMulVec u v)⁻¹ = 1 + c • vecMulVec u v` when `u ⬝ᵥ v = 0`. -/
theorem orthRankOne_one_sub_inv {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    (1 - c • Matrix.vecMulVec u v)⁻¹ = 1 + c • Matrix.vecMulVec u v :=
  Matrix.inv_eq_right_inv (orthRankOne_one_sub_mul_one_add huv c)

/-- Every complex eigenvalue of `c • vecMulVec u v` (`u ⬝ᵥ v = 0`) is `0`. -/
theorem orthRankOne_charpoly_root_eq_zero {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (c : ℝ) {μ : ℂ}
    (hμ : Polynomial.aeval μ (c • Matrix.vecMulVec u v).charpoly = 0) : μ = 0 := by
  rw [aeval_charpoly_smul_vecMulVec, huv, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at hμ
  rcases eq_or_ne N 0 with rfl | hN
  · simp at hμ
  · exact eq_zero_of_pow_eq_zero hμ

/-- Every orthogonal rank-one matrix `c • vecMulVec u v` (`u ⬝ᵥ v = 0`) has spectral stability
margin `1` for every `c : ℝ`. -/
theorem orthRankOne_hasSpectralStabilityMargin {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    HasSpectralStabilityMargin (c • Matrix.vecMulVec u v) 1 := by
  rw [hasSpectralStabilityMargin_iff]
  exact ⟨one_pos, fun μ hμ ↦ by rw [orthRankOne_charpoly_root_eq_zero huv c hμ]; norm_num⟩

/-- Steady-state isotropic covariance `(1 - c • vecMulVec u v)⁻¹ * ((1 - c • vecMulVec u v)⁻¹)ᵀ`.
-/
noncomputable def orthRankOneCov (u v : Fin N → ℝ) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - c • Matrix.vecMulVec u v)⁻¹ * ((1 - c • Matrix.vecMulVec u v)⁻¹)ᵀ

/-- Definitional expansion of `orthRankOneCov`. -/
theorem orthRankOneCov_def (u v : Fin N → ℝ) (c : ℝ) :
    orthRankOneCov u v c =
      (1 - c • Matrix.vecMulVec u v)⁻¹ * ((1 - c • Matrix.vecMulVec u v)⁻¹)ᵀ := rfl

/-- `orthRankOneCov u v c` is Hermitian (symmetric). -/
theorem orthRankOneCov_isHermitian (u v : Fin N → ℝ) (c : ℝ) :
    (orthRankOneCov u v c).IsHermitian := by
  rw [orthRankOneCov_def, ← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_mul_conjTranspose_self _

/-- Exact rank-two perturbation formula for `orthRankOneCov u v c` when `u ⬝ᵥ v = 0` and
`v ⬝ᵥ v = 1`. -/
theorem orthRankOneCov_eq {u v : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (hv : v ⬝ᵥ v = 1) (c : ℝ) :
    orthRankOneCov u v c =
      1 + c • (Matrix.vecMulVec u v + Matrix.vecMulVec v u) +
        (c ^ 2) • Matrix.vecMulVec u u := by
  rw [orthRankOneCov_def, orthRankOne_one_sub_inv huv c]
  have hT : (c • Matrix.vecMulVec u v)ᵀ = c • Matrix.vecMulVec v u := by
    rw [Matrix.transpose_smul]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  have hsq : (c • Matrix.vecMulVec u v) * (c • Matrix.vecMulVec v u) =
      (c ^ 2) • Matrix.vecMulVec u u := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.vecMulVec_mul_vecMulVec, hv,
      one_smul, sq]
  simp only [transpose_add, transpose_one, hT, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hsq, smul_add]
  abel

/-- Larger non-unit eigenvalue `λ₊(c) = 1 + c² / 2 + |c| √(c² / 4 + 1)`. -/
noncomputable def orthRankOneEigPlus (c : ℝ) : ℝ :=
  1 + c ^ 2 / 2 + |c| * Real.sqrt (c ^ 2 / 4 + 1)

/-- Definitional expansion of `orthRankOneEigPlus`. -/
theorem orthRankOneEigPlus_def (c : ℝ) :
    orthRankOneEigPlus c = 1 + c ^ 2 / 2 + |c| * Real.sqrt (c ^ 2 / 4 + 1) := rfl

/-- Smaller non-unit eigenvalue `λ₋(c) = 1 + c² / 2 - |c| √(c² / 4 + 1)`. -/
noncomputable def orthRankOneEigMinus (c : ℝ) : ℝ :=
  1 + c ^ 2 / 2 - |c| * Real.sqrt (c ^ 2 / 4 + 1)

/-- Definitional expansion of `orthRankOneEigMinus`. -/
theorem orthRankOneEigMinus_def (c : ℝ) :
    orthRankOneEigMinus c = 1 + c ^ 2 / 2 - |c| * Real.sqrt (c ^ 2 / 4 + 1) := rfl

private noncomputable def orthRankOneScale (c : ℝ) : ℝ := |c| / 2 + Real.sqrt (c ^ 2 / 4 + 1)

private noncomputable def orthRankOneSign (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

private lemma one_le_orthRankOneScale (c : ℝ) : 1 ≤ orthRankOneScale c := by
  have h1 : 1 ≤ Real.sqrt (c ^ 2 / 4 + 1) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg c] : (1 : ℝ) ≤ c ^ 2 / 4 + 1)
  dsimp only [orthRankOneScale]; linarith [abs_nonneg c]

private lemma sq_orthRankOneScale (c : ℝ) : orthRankOneScale c ^ 2 = orthRankOneEigPlus c := by
  dsimp only [orthRankOneScale, orthRankOneEigPlus]
  have hsq : Real.sqrt (c ^ 2 / 4 + 1) ^ 2 = c ^ 2 / 4 + 1 := Real.sq_sqrt (by positivity)
  have habs : |c| ^ 2 = c ^ 2 := sq_abs c
  nlinarith

private lemma orthRankOneScale_sq_eq (c : ℝ) :
    orthRankOneScale c ^ 2 = |c| * orthRankOneScale c + 1 := by
  dsimp only [orthRankOneScale]
  have hsq : Real.sqrt (c ^ 2 / 4 + 1) ^ 2 = c ^ 2 / 4 + 1 := Real.sq_sqrt (by positivity)
  have habs : |c| ^ 2 = c ^ 2 := sq_abs c
  nlinarith

/-- Product identity `λ₊(c) * λ₋(c) = 1`. -/
theorem orthRankOneEigPlus_mul_orthRankOneEigMinus (c : ℝ) :
    orthRankOneEigPlus c * orthRankOneEigMinus c = 1 := by
  dsimp only [orthRankOneEigPlus, orthRankOneEigMinus]
  have hsq : Real.sqrt (c ^ 2 / 4 + 1) ^ 2 = c ^ 2 / 4 + 1 := Real.sq_sqrt (by positivity)
  have habs : |c| ^ 2 = c ^ 2 := sq_abs c
  nlinarith

/-- Ordering `1 ≤ λ₊(c)` for all `c : ℝ`. -/
theorem one_le_orthRankOneEigPlus (c : ℝ) : 1 ≤ orthRankOneEigPlus c := by
  rw [← sq_orthRankOneScale c]; have := one_le_orthRankOneScale c; nlinarith

/-- Strict positivity `0 < λ₋(c)` for all `c : ℝ`. -/
theorem orthRankOneEigMinus_pos (c : ℝ) : 0 < orthRankOneEigMinus c :=
  pos_of_mul_pos_right (by rw [orthRankOneEigPlus_mul_orthRankOneEigMinus]; exact one_pos)
    (lt_of_lt_of_le one_pos (one_le_orthRankOneEigPlus c)).le

/-- Ordering `λ₋(c) ≤ 1` for all `c : ℝ`. -/
theorem orthRankOneEigMinus_le_one (c : ℝ) : orthRankOneEigMinus c ≤ 1 := by
  have hprod := orthRankOneEigPlus_mul_orthRankOneEigMinus c
  have hge := one_le_orthRankOneEigPlus c
  have hpos := orthRankOneEigMinus_pos c
  nlinarith

/-- Exact reciprocal identity `λ₋(c) = λ₊(c)⁻¹`. -/
theorem orthRankOneEigMinus_eq_inv (c : ℝ) :
    orthRankOneEigMinus c = (orthRankOneEigPlus c)⁻¹ :=
  eq_inv_of_mul_eq_one_right (orthRankOneEigPlus_mul_orthRankOneEigMinus c)

/-- Explicit unit bottom eigenvector `w₋` of `orthRankOneCov u v c`, aligned toward `v` as
`|c| → ∞`. -/
noncomputable def orthRankOneBottomVec (u v : Fin N → ℝ) (c : ℝ) : Fin N → ℝ :=
  let t := |c| / 2 + Real.sqrt (c ^ 2 / 4 + 1)
  let sg := if 0 ≤ c then (1 : ℝ) else -1
  (Real.sqrt (t ^ 2 + 1))⁻¹ • ((-sg) • u + t • v)

/-- Definitional expansion of `orthRankOneBottomVec`. -/
theorem orthRankOneBottomVec_def (u v : Fin N → ℝ) (c : ℝ) :
    orthRankOneBottomVec u v c =
      let t := |c| / 2 + Real.sqrt (c ^ 2 / 4 + 1)
      let sg := if 0 ≤ c then (1 : ℝ) else -1
      (Real.sqrt (t ^ 2 + 1))⁻¹ • ((-sg) • u + t • v) := rfl

private noncomputable def orthRankOneTopVec (u v : Fin N → ℝ) (c : ℝ) : Fin N → ℝ :=
  let t := |c| / 2 + Real.sqrt (c ^ 2 / 4 + 1)
  let sg := if 0 ≤ c then (1 : ℝ) else -1
  (Real.sqrt (t ^ 2 + 1))⁻¹ • ((sg * t) • u + v)

private lemma orthRankOneBottomVec_eq (u v : Fin N → ℝ) (c : ℝ) :
    orthRankOneBottomVec u v c = (Real.sqrt (orthRankOneScale c ^ 2 + 1))⁻¹ •
      ((-orthRankOneSign c) • u + orthRankOneScale c • v) := rfl

private lemma orthRankOneTopVec_eq (u v : Fin N → ℝ) (c : ℝ) :
    orthRankOneTopVec u v c = (Real.sqrt (orthRankOneScale c ^ 2 + 1))⁻¹ •
      ((orthRankOneSign c * orthRankOneScale c) • u + (1 : ℝ) • v) := by
  dsimp only [orthRankOneTopVec, orthRankOneScale, orthRankOneSign]; rw [one_smul]

private lemma dotProduct_lin_comb {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    (a₁ • u + b₁ • v) ⬝ᵥ (a₂ • u + b₂ • v) = a₁ * a₂ + b₁ * b₂ := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  simp [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hu, hv, huv, hvu]
  ring

private lemma orthRankOneCov_mulVec_lin {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (c a b : ℝ) :
    orthRankOneCov u v c *ᵥ (a • u + b • v) =
      (a * (1 + c ^ 2) + b * c) • u + (a * c + b) • v := by
  rw [orthRankOneCov_eq huv hv c]
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  simp only [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec', dotProduct_add,
    dotProduct_smul, smul_eq_mul, hu, hv, huv, hvu, mul_zero, add_zero, zero_add]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma orthRankOne_top_bottom_orthonormal {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    orthRankOneTopVec u v c ⬝ᵥ orthRankOneTopVec u v c = 1 ∧
      orthRankOneBottomVec u v c ⬝ᵥ orthRankOneBottomVec u v c = 1 ∧
      orthRankOneTopVec u v c ⬝ᵥ orthRankOneBottomVec u v c = 0 := by
  rw [orthRankOneTopVec_eq, orthRankOneBottomVec_eq]
  set t := orthRankOneScale c
  set sg := orthRankOneSign c
  set d := Real.sqrt (t ^ 2 + 1)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsg_sq : sg ^ 2 = 1 := by dsimp only [sg, orthRankOneSign]; split_ifs <;> norm_num
  have h1 : (sg * t) * (sg * t) + 1 * 1 = d ^ 2 := by rw [hd_sq]; linear_combination t ^ 2 * hsg_sq
  have h2 : (-sg) * (-sg) + t * t = d ^ 2 := by rw [hd_sq]; linear_combination hsg_sq
  have h3 : (sg * t) * (-sg) + 1 * t = 0 := by linear_combination -t * hsg_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, dotProduct_lin_comb hu hv huv, h1, smul_eq_mul,
      smul_eq_mul]
    field_simp [hd_pos.ne']
  · rw [smul_dotProduct, dotProduct_smul, dotProduct_lin_comb hu hv huv, h2, smul_eq_mul,
      smul_eq_mul]
    field_simp [hd_pos.ne']
  · rw [smul_dotProduct, dotProduct_smul, dotProduct_lin_comb hu hv huv, h3, smul_zero, smul_zero]

private lemma orthRankOneCov_mulVec_top {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    orthRankOneCov u v c *ᵥ orthRankOneTopVec u v c =
      orthRankOneEigPlus c • orthRankOneTopVec u v c := by
  rw [orthRankOneTopVec_eq]
  set t := orthRankOneScale c
  set sg := orthRankOneSign c
  have ht_sq : t ^ 2 = |c| * t + 1 := orthRankOneScale_sq_eq c
  rw [mulVec_smul, orthRankOneCov_mulVec_lin hu hv huv c (sg * t) 1, ← sq_orthRankOneScale c]
  have h12 : sg * t * (1 + c ^ 2) + 1 * c = t ^ 2 * (sg * t) ∧ sg * t * c + 1 = t ^ 2 := by
    by_cases hc : 0 ≤ c
    · have hsg : sg = 1 := by simp [sg, orthRankOneSign, hc]
      have habs : |c| = c := abs_of_nonneg hc
      rw [hsg]; rw [habs] at ht_sq
      exact ⟨by linear_combination -(t + c) * ht_sq, by linear_combination -ht_sq⟩
    · have hsg : sg = -1 := by simp [sg, orthRankOneSign, hc]
      have habs : |c| = -c := abs_of_neg (lt_of_not_ge hc)
      rw [hsg]; rw [habs] at ht_sq
      exact ⟨by linear_combination (t - c) * ht_sq, by linear_combination -ht_sq⟩
  rw [h12.1, h12.2]; ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- `orthRankOneBottomVec u v c` is an eigenvector of `orthRankOneCov u v c` with eigenvalue
`orthRankOneEigMinus c`. -/
theorem orthRankOneCov_mulVec_bottomVec {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    orthRankOneCov u v c *ᵥ orthRankOneBottomVec u v c =
      orthRankOneEigMinus c • orthRankOneBottomVec u v c := by
  rw [orthRankOneBottomVec_eq]
  set t := orthRankOneScale c
  set sg := orthRankOneSign c
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (one_le_orthRankOneScale c)
  have ht_sq : t ^ 2 = |c| * t + 1 := orthRankOneScale_sq_eq c
  rw [mulVec_smul, orthRankOneCov_mulVec_lin hu hv huv c (-sg) t,
    orthRankOneEigMinus_eq_inv, ← sq_orthRankOneScale c]
  have hmul : t ^ 2 * (-sg * (1 + c ^ 2) + t * c) = -sg ∧ t ^ 2 * (-sg * c + t) = t := by
    by_cases hc : 0 ≤ c
    · have hsg : sg = 1 := by simp [sg, orthRankOneSign, hc]
      have habs : |c| = c := abs_of_nonneg hc
      rw [hsg]; rw [habs] at ht_sq
      exact ⟨by linear_combination (c * t - 1) * ht_sq, by linear_combination t * ht_sq⟩
    · have hsg : sg = -1 := by simp [sg, orthRankOneSign, hc]
      have habs : |c| = -c := abs_of_neg (lt_of_not_ge hc)
      rw [hsg]; rw [habs] at ht_sq
      exact ⟨by linear_combination (c * t + 1) * ht_sq, by linear_combination t * ht_sq⟩
  have h1 : -sg * (1 + c ^ 2) + t * c = (t ^ 2)⁻¹ * -sg :=
    eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 ht_pos.ne') |>.mpr hmul.1
  have h2 : -sg * c + t = (t ^ 2)⁻¹ * t :=
    eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 ht_pos.ne') |>.mpr hmul.2
  rw [h1, h2]; ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Unit norm identity `orthRankOneBottomVec u v c ⬝ᵥ orthRankOneBottomVec u v c = 1`. -/
theorem orthRankOneBottomVec_dot_self {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    orthRankOneBottomVec u v c ⬝ᵥ orthRankOneBottomVec u v c = 1 :=
  (orthRankOne_top_bottom_orthonormal hu hv huv c).2.1

/-- Directional variance along `u`: `u ⬝ᵥ (orthRankOneCov u v c *ᵥ u) = 1 + c²`. -/
theorem orthRankOneCov_quad_u {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    u ⬝ᵥ (orthRankOneCov u v c *ᵥ u) = 1 + c ^ 2 := by
  have hmul : orthRankOneCov u v c *ᵥ u = (1 + c ^ 2) • u + c • v := by
    simpa using orthRankOneCov_mulVec_lin hu hv huv c 1 0
  rw [hmul, dotProduct_add, dotProduct_smul, dotProduct_smul, hu, huv]; ring

/-- Directional variance along `v`: `v ⬝ᵥ (orthRankOneCov u v c *ᵥ v) = 1`. -/
theorem orthRankOneCov_quad_v {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    v ⬝ᵥ (orthRankOneCov u v c *ᵥ v) = 1 := by
  have hmul : orthRankOneCov u v c *ᵥ v = c • u + v := by
    simpa using orthRankOneCov_mulVec_lin hu hv huv c 0 1
  rw [hmul, dotProduct_add, dotProduct_smul, show v ⬝ᵥ u = 0 by rw [dotProduct_comm, huv], hv]; ring

/-- Directional variance along any `w` orthogonal to both `u` and `v`. -/
theorem orthRankOneCov_quad_orth {u v w : Fin N → ℝ} (huv : u ⬝ᵥ v = 0) (hv : v ⬝ᵥ v = 1)
    (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) (c : ℝ) :
    w ⬝ᵥ (orthRankOneCov u v c *ᵥ w) = w ⬝ᵥ w := by
  rw [orthRankOneCov_eq huv hv c]
  simp [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec', huw, hvw]

/-- Exact eigenvalues of `orthRankOneCov u v c` for `2 ≤ N`: `λ₊` at `0`, `λ₋` at `N - 1`,
and `1` on all intermediate indices `0 < k < N - 1`. -/
theorem orthRankOneCov_eigenvalues₀ {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (hN : 2 ≤ N) (c : ℝ) :
    let hC := orthRankOneCov_isHermitian u v c
    hC.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨0, by omega⟩) =
        orthRankOneEigPlus c ∧
      hC.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨N - 1, by omega⟩) =
        orthRankOneEigMinus c ∧
      ∀ k : ℕ, (hk0 : 0 < k) → (hkN : k < N - 1) →
        hC.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨k, by omega⟩) = 1 := by
  intro hC
  let t := orthRankOneScale c
  let sg := orthRankOneSign c
  let d := Real.sqrt (t ^ 2 + 1)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hsg_ne : sg ≠ 0 := by dsimp only [sg, orthRankOneSign]; split_ifs <;> norm_num
  let wPlus : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (orthRankOneTopVec u v c)
  let wMinus : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (orthRankOneBottomVec u v c)
  obtain ⟨htop_dot, hbot_dot, horth_dot⟩ := orthRankOne_top_bottom_orthonormal hu hv huv c
  let i₀ : Fin N := ⟨0, by omega⟩
  let iLast : Fin N := ⟨N - 1, by omega⟩
  have hi_ne : i₀ ≠ iLast := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀, iLast] at this; omega
  let vecs : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ if i = i₀ then wPlus else wMinus
  have hdom : ∀ x : ↥({i₀, iLast} : Set (Fin N)),
      (x.1 = i₀ → ({i₀, iLast} : Set (Fin N)).domRestrict vecs x = wPlus) ∧
      (x.1 = iLast → ({i₀, iLast} : Set (Fin N)).domRestrict vecs x = wMinus) := fun x ↦
    ⟨fun h ↦ by simp [vecs, h], fun h ↦ by simp [vecs, h, hi_ne.symm]⟩
  have hvecs : Orthonormal ℝ (({i₀, iLast} : Set (Fin N)).domRestrict vecs) := by
    rw [orthonormal_iff_ite]; intro a b
    rcases Set.mem_insert_iff.mp a.2 with ha | ha <;>
      rcases Set.mem_insert_iff.mp b.2 with hb | hb
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab; simp only [↓reduceIte, (hdom a).1 ha]
      exact (inner_withLp_eq_dotProduct _ _).trans htop_dot
    · have hb' := Set.mem_singleton_iff.mp hb
      have hab : a ≠ b := fun h ↦ hi_ne (ha.symm.trans ((congrArg Subtype.val h).trans hb'))
      simp only [hab, ↓reduceIte, (hdom a).1 ha, (hdom b).2 hb']
      exact (inner_withLp_eq_dotProduct _ _).trans horth_dot
    · have ha' := Set.mem_singleton_iff.mp ha
      have hab : a ≠ b := fun h ↦ hi_ne (hb.symm.trans ((congrArg Subtype.val h).symm.trans ha'))
      simp only [hab, ↓reduceIte, (hdom a).2 ha', (hdom b).1 hb]
      exact (inner_withLp_eq_dotProduct _ _).trans (by rw [dotProduct_comm, horth_dot])
    · have hb' := Set.mem_singleton_iff.mp hb
      have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp ha).trans hb'.symm)
      subst hab; simp only [↓reduceIte, (hdom a).2 hb']
      exact (inner_withLp_eq_dotProduct _ _).trans hbot_dot
  obtain ⟨b, hb⟩ := hvecs.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have hb0 : b i₀ = wPlus := by simpa [vecs] using hb i₀ (Set.mem_insert i₀ {iLast})
  have hbLast : b iLast = wMinus := by
    simpa [vecs, hi_ne.symm] using hb iLast (Set.mem_insert_of_mem i₀ (Set.mem_singleton iLast))
  let μ : Fin N → ℝ := fun i ↦
    if (i : ℕ) = 0 then orthRankOneEigPlus c
    else if (i : ℕ) = N - 1 then orthRankOneEigMinus c else 1
  have hμ_anti : Antitone μ := by
    have hge := one_le_orthRankOneEigPlus c; have hle := orthRankOneEigMinus_le_one c
    intro i j hij
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    by_cases hi0 : (i : ℕ) = 0
    · simp only [μ, hi0, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases hiL : (i : ℕ) = N - 1
      · have hjL : (j : ℕ) = N - 1 := by have := j.isLt; omega
        simp only [μ, hiL, hjL, le_rfl]
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        simp only [μ, hi0, hiL, hj0, ↓reduceIte]
        split_ifs <;> linarith
  have hμ_last : μ iLast = orthRankOneEigMinus c := by
    simp [μ, iLast, show N - 1 ≠ 0 by omega]
  have heig : ∀ i, (orthRankOneCov u v c).toEuclideanLin (b i) = μ i • b i := by
    intro i
    by_cases hi0 : i = i₀
    · subst hi0; rw [hb0]; simp only [μ, show (i₀ : ℕ) = 0 from rfl, ↓reduceIte]; ext r
      simpa [wPlus, toEuclideanLin, toLpLin_apply] using
        congrFun (orthRankOneCov_mulVec_top hu hv huv c) r
    · by_cases hiL : i = iLast
      · subst hiL; rw [hbLast, hμ_last]; ext r
        simpa [wMinus, toEuclideanLin, toLpLin_apply] using
          congrFun (orthRankOneCov_mulVec_bottomVec hu hv huv c) r
      · have hi0' : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hiL' : (i : ℕ) ≠ N - 1 := fun h ↦ hiL (Fin.ext h)
        simp only [μ, hi0', hiL', ↓reduceIte, one_smul]
        have hwp : orthRankOneTopVec u v c ⬝ᵥ (b i).ofLp = 0 := by
          rw [← inner_withLp_eq_dotProduct, WithLp.toLp_ofLp]
          change ⟪wPlus, b i⟫_ℝ = 0; rw [← hb0]
          simp [orthonormal_iff_ite.mp b.orthonormal i₀ i, Ne.symm hi0]
        have hwm : orthRankOneBottomVec u v c ⬝ᵥ (b i).ofLp = 0 := by
          rw [← inner_withLp_eq_dotProduct, WithLp.toLp_ofLp]
          change ⟪wMinus, b i⟫_ℝ = 0; rw [← hbLast]
          simp [orthonormal_iff_ite.mp b.orthonormal iLast i, Ne.symm hiL]
        have eq1 : sg * t * (u ⬝ᵥ (b i).ofLp) + (v ⬝ᵥ (b i).ofLp) = 0 := by
          rw [orthRankOneTopVec_eq] at hwp
          have h1 : d⁻¹ * (sg * t * (u ⬝ᵥ (b i).ofLp) + (v ⬝ᵥ (b i).ofLp)) = 0 := by
            have hwp' := hwp
            simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at hwp'
            dsimp only [t, sg, d]; linear_combination hwp'
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hd_pos.ne')
        have eq2 : (-sg) * (u ⬝ᵥ (b i).ofLp) + t * (v ⬝ᵥ (b i).ofLp) = 0 := by
          rw [orthRankOneBottomVec_eq] at hwm
          have h2 : d⁻¹ * ((-sg) * (u ⬝ᵥ (b i).ofLp) + t * (v ⬝ᵥ (b i).ofLp)) = 0 := by
            have hwm' := hwm
            simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at hwm'
            dsimp only [t, sg, d]; linear_combination hwm'
          exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hd_pos.ne')
        have ht2_pos : t ^ 2 + 1 ≠ 0 := by positivity
        have hv_dot : v ⬝ᵥ (b i).ofLp = 0 :=
          (mul_eq_zero.mp (by linear_combination eq1 + t * eq2 :
            (t ^ 2 + 1) * (v ⬝ᵥ (b i).ofLp) = 0)).resolve_left ht2_pos
        have hu_dot : u ⬝ᵥ (b i).ofLp = 0 :=
          (mul_eq_zero.mp (by linear_combination t * eq1 - eq2 :
            (sg * (t ^ 2 + 1)) * (u ⬝ᵥ (b i).ofLp) = 0)).resolve_left (mul_ne_zero hsg_ne ht2_pos)
        rw [orthRankOneCov_eq huv hv c]; ext r
        simp [toEuclideanLin, toLpLin_apply, vecMulVec_mulVec', hu_dot, hv_dot]
  have heig_eq := isHermitian_eigenvalues₀_eq_of_eigenbasis hC b hμ_anti heig
  refine ⟨by
      have h := heig_eq i₀; simp only [μ, show (i₀ : ℕ) = 0 from rfl, ↓reduceIte] at h; exact h,
    by have h := heig_eq iLast; rw [hμ_last] at h; exact h,
    fun k hk0 hkN ↦ ?_⟩
  have h := heig_eq ⟨k, by omega⟩
  simp only [μ, Nat.ne_of_gt hk0, Nat.ne_of_lt hkN, ↓reduceIte] at h
  exact h

/-- For `2 ≤ N` and `c ≠ 0`, eigenvalue `1` of `orthRankOneCov u v c` has multiplicity `N - 2`. -/
theorem orthRankOneCov_eigenvalues₀_card_one {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) (hN : 2 ≤ N) {c : ℝ} (hc : c ≠ 0) :
    let hC := orthRankOneCov_isHermitian u v c
    (Finset.univ.filter fun i : Fin (Fintype.card (Fin N)) ↦ hC.eigenvalues₀ i = 1).card =
      N - 2 := by
  intro hC
  obtain ⟨hplus, hminus, hmid⟩ := orthRankOneCov_eigenvalues₀ hu hv huv hN c
  have hgt : 1 < orthRankOneEigPlus c := by
    rw [orthRankOneEigPlus_def]
    have hsqrt : 0 < Real.sqrt (c ^ 2 / 4 + 1) := Real.sqrt_pos.mpr (by positivity)
    linarith [sq_nonneg c, mul_pos (abs_pos.mpr hc) hsqrt]
  have hlt : orthRankOneEigMinus c < 1 := by
    have hprod := orthRankOneEigPlus_mul_orthRankOneEigMinus c
    have hpos := orthRankOneEigMinus_pos c; nlinarith
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin N)) ↦ hC.eigenvalues₀ i = 1) =
      Finset.univ.filter fun i : Fin (Fintype.card (Fin N)) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < N - 1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi0 : (i : ℕ) = 0
    · have heq : hC.eigenvalues₀ i = orthRankOneEigPlus c := by
        rw [show i = Fin.cast (Fintype.card_fin N).symm ⟨0, by omega⟩ from Fin.ext hi0, hplus]
      rw [heq]; exact ⟨fun h ↦ absurd h hgt.ne', fun ⟨h1, _⟩ ↦ by omega⟩
    · by_cases hiL : (i : ℕ) = N - 1
      · have heq : hC.eigenvalues₀ i = orthRankOneEigMinus c := by
          rw [show i = Fin.cast (Fintype.card_fin N).symm ⟨N - 1, by omega⟩ from Fin.ext hiL,
            hminus]
        rw [heq]; exact ⟨fun h ↦ absurd h hlt.ne, fun ⟨_, hL⟩ ↦ absurd hiL (Nat.ne_of_lt hL)⟩
      · have hkN : (i : ℕ) < N := by simpa [Fintype.card_fin] using i.isLt
        have hk0 : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        have hkN1 : (i : ℕ) < N - 1 := by omega
        have heq : hC.eigenvalues₀ i = 1 := by
          rw [show i = Fin.cast (Fintype.card_fin N).symm ⟨(i : ℕ), hkN⟩ from Fin.ext rfl,
            hmid (i : ℕ) hk0 hkN1]
        rw [heq]; exact ⟨fun _ ↦ ⟨hk0, hkN1⟩, fun _ ↦ rfl⟩
  rw [hfilt, Finset.card_bij (t := Finset.Ico 1 (N - 1))
    (fun (i : Fin (Fintype.card (Fin N))) _ ↦ (i : ℕ))
    (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by rw [Fintype.card_fin]; have := Finset.mem_Ico.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩),
    Nat.card_Ico]
  omega

private lemma tendsto_orthRankOneEigPlus_atTop {c : ℕ → ℝ}
    (hc : Tendsto (fun N ↦ |c N|) atTop atTop) :
    Tendsto (fun N ↦ orthRankOneEigPlus (c N)) atTop atTop := by
  refine tendsto_atTop_mono (fun N ↦ ?_) hc
  rw [orthRankOneEigPlus_def]
  have hsqrt : 1 ≤ Real.sqrt (c N ^ 2 / 4 + 1) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg (c N)] : (1 : ℝ) ≤ c N ^ 2 / 4 + 1)
  nlinarith [abs_nonneg (c N), sq_nonneg (c N)]

/-- Low-dimensionality (rank `1`) of `orthRankOneCov (u N) (v N) (c N)` when `|c N| → ∞`. -/
theorem orthRankOneCov_isLowDimCovarianceSeq
    (u v : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ)
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hv : ∀ᶠ N in atTop, v N ⬝ᵥ v N = 1)
    (huv : ∀ᶠ N in atTop, u N ⬝ᵥ v N = 0)
    (hc : Tendsto (fun N ↦ |c N|) atTop atTop) :
    IsLowDimCovarianceSeq (fun N ↦ orthRankOneCov_isHermitian (u N) (v N) (c N)) := by
  rw [isLowDimCovarianceSeq_iff]
  refine ⟨1, le_rfl, eventually_gt_atTop 1, ?_, ?_⟩
  · filter_upwards [hu, hv, huv, eventually_ge_atTop 2] with N hNu hNv hNuv hN2 k hk _
    obtain rfl : k = 0 := by omega
    rw [show Fin.cast (Fintype.card_fin N).symm ⟨0, hk⟩ =
        Fin.cast (Fintype.card_fin N).symm ⟨0, by omega⟩ from Fin.ext rfl,
      (orthRankOneCov_eigenvalues₀ hNu hNv hNuv hN2 (c N)).1]
    exact lt_of_lt_of_le one_pos (one_le_orthRankOneEigPlus (c N))
  · intro k j hk hj
    obtain rfl : k = 0 := by omega
    have hbound : ∀ᶠ N in atTop,
        (0 ≤ if h : j < N ∧ 0 < N then
          (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨j, h.1⟩) /
          (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨0, h.2⟩) else 0) ∧
        ((if h : j < N ∧ 0 < N then
          (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨j, h.1⟩) /
          (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨0, h.2⟩) else 0) ≤
          (orthRankOneEigPlus (c N))⁻¹) := by
      filter_upwards [hu, hv, huv, eventually_gt_atTop (max j 1)] with N hNu hNv hNuv hN
      have hjN : j < N := lt_of_le_of_lt (le_max_left j 1) hN
      have h0N : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hjN
      have hN2 : 2 ≤ N := lt_of_le_of_lt (le_max_right j 1) hN
      rw [dite_eq_left_of_eq_true (eq_true ⟨hjN, h0N⟩)]
      obtain ⟨hplus, hminus, hmid⟩ := orthRankOneCov_eigenvalues₀ hNu hNv hNuv hN2 (c N)
      rw [show Fin.cast (Fintype.card_fin N).symm ⟨0, h0N⟩ =
          Fin.cast (Fintype.card_fin N).symm ⟨0, by omega⟩ from Fin.ext rfl, hplus]
      have hpos : 0 < orthRankOneEigPlus (c N) :=
        lt_of_lt_of_le one_pos (one_le_orthRankOneEigPlus (c N))
      have hnum : 0 ≤ (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩) ∧
          (orthRankOneCov_isHermitian (u N) (v N) (c N)).eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩) ≤ 1 := by
        by_cases hjL : j = N - 1
        · subst hjL
          rw [show Fin.cast (Fintype.card_fin N).symm ⟨N - 1, hjN⟩ =
              Fin.cast (Fintype.card_fin N).symm ⟨N - 1, by omega⟩ from Fin.ext rfl, hminus]
          exact ⟨(orthRankOneEigMinus_pos (c N)).le, orthRankOneEigMinus_le_one (c N)⟩
        · rw [show Fin.cast (Fintype.card_fin N).symm ⟨j, hjN⟩ =
              Fin.cast (Fintype.card_fin N).symm ⟨j, by omega⟩ from Fin.ext rfl,
            hmid j (by omega) (by omega)]
          exact ⟨zero_le_one, le_rfl⟩
      refine ⟨div_nonneg hnum.1 hpos.le, ?_⟩
      rw [← one_div]
      exact div_le_div_of_nonneg_right hnum.2 hpos.le
    exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
      (tendsto_inv_atTop_zero.comp (tendsto_orthRankOneEigPlus_atTop hc))

/-- Variance along the unit bottom eigenvector `orthRankOneBottomVec`:
`w₋ ⬝ᵥ (cov *ᵥ w₋) = λ₋(c) = λ₊(c)⁻¹`. -/
theorem orthRankOneBottomVec_quad {u v : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (c : ℝ) :
    orthRankOneBottomVec u v c ⬝ᵥ
        (orthRankOneCov u v c *ᵥ orthRankOneBottomVec u v c) = orthRankOneEigMinus c ∧
      orthRankOneEigMinus c = (orthRankOneEigPlus c)⁻¹ := by
  rw [orthRankOneCov_mulVec_bottomVec hu hv huv c, dotProduct_smul,
    orthRankOneBottomVec_dot_self hu hv huv c, smul_eq_mul, mul_one]
  exact ⟨rfl, orthRankOneEigMinus_eq_inv c⟩

/-- Squared alignment `(v ⬝ᵥ orthRankOneBottomVec u v c)^2 = 1 - (λ₊(c) + 1)⁻¹`. -/
theorem orthRankOneBottomVec_dot_v_sq {u v : Fin N → ℝ} (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (c : ℝ) :
    (v ⬝ᵥ orthRankOneBottomVec u v c) ^ 2 = 1 - (orthRankOneEigPlus c + 1)⁻¹ := by
  rw [orthRankOneBottomVec_eq]
  set t := orthRankOneScale c
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have hdot : v ⬝ᵥ ((Real.sqrt (t ^ 2 + 1))⁻¹ • ((-orthRankOneSign c) • u + t • v)) =
      (Real.sqrt (t ^ 2 + 1))⁻¹ * t := by
    simp [dotProduct_smul, dotProduct_add, hvu, hv]
  rw [hdot, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← sq_orthRankOneScale c]
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Asymptotic suppression and `v`-alignment of the bottom eigenvector `w₋` as `|c N| → ∞`. -/
theorem tendsto_orthRankOneBottomVec (u v : (N : ℕ) → Fin N → ℝ) (c : ℕ → ℝ)
    (hu : ∀ᶠ N in atTop, u N ⬝ᵥ u N = 1) (hv : ∀ᶠ N in atTop, v N ⬝ᵥ v N = 1)
    (huv : ∀ᶠ N in atTop, u N ⬝ᵥ v N = 0) (hc : Tendsto (fun N ↦ |c N|) atTop atTop) :
    Tendsto (fun N ↦ orthRankOneBottomVec (u N) (v N) (c N) ⬝ᵥ
        (orthRankOneCov (u N) (v N) (c N) *ᵥ orthRankOneBottomVec (u N) (v N) (c N)))
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (v N ⬝ᵥ orthRankOneBottomVec (u N) (v N) (c N)) ^ 2) atTop (𝓝 1) := by
  have hplus := tendsto_orthRankOneEigPlus_atTop hc
  refine ⟨(tendsto_inv_atTop_zero.comp hplus).congr' ?_, ?_⟩
  · filter_upwards [hu, hv, huv] with N hNu hNv hNuv
    have hq := orthRankOneBottomVec_quad hNu hNv hNuv (c N)
    exact (hq.1.trans hq.2).symm
  · have hadd : Tendsto (fun N ↦ orthRankOneEigPlus (c N) + 1) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ by linarith) hplus
    have hinv : Tendsto (fun N ↦ (orthRankOneEigPlus (c N) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    have htend : Tendsto (fun N ↦ 1 - (orthRankOneEigPlus (c N) + 1)⁻¹) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rwa [sub_zero] at h
    refine htend.congr' ?_
    filter_upwards [hv, huv] with N hNv hNuv
    exact (orthRankOneBottomVec_dot_v_sq hNv hNuv (c N)).symm

end OrthogonalRankOne

/-! ### 3. Appendix B ODE Leak-Term Discrepancy (`SuppLin`, `L1024`) -/

section AppendixBErratum

/-- For any `τ ≠ 0` and any nonzero fixed point `F (z₀, η₀) = z₀`, the constant trajectory
`t ↦ z₀` satisfies the leak ODE `τ z' = -z + F(z, η₀)` (and `z' = τ⁻¹ (-z + F(z, η₀))`),
and fails the literal equation `τ z' = F(z, η₀)` (and `z' = τ⁻¹ F(z, η₀)`). -/
theorem fixedPoint_const_solves_leakODE_not_literal {N : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    (hfix : F (z₀, η₀) = z₀) (hz₀ : z₀ ≠ 0) :
    let z : ℝ → Fin N → ℝ := fun _ ↦ z₀
    (∀ t : ℝ, HasDerivAt z (deriv z t) t ∧ τ • deriv z t = -z t + F (z t, η₀) ∧
        deriv z t = τ⁻¹ • (-z t + F (z t, η₀))) ∧
      (∀ t : ℝ, τ • deriv z t ≠ F (z t, η₀) ∧ deriv z t ≠ τ⁻¹ • F (z t, η₀)) := by
  intro z
  have hder : ∀ t : ℝ, HasDerivAt z 0 t := fun t ↦ hasDerivAt_const t z₀
  refine ⟨fun t ↦ ⟨(hder t).deriv ▸ hder t, ?_, ?_⟩, fun t ↦ ?_⟩
  · simp [z, (hder t).deriv, hfix]
  · simp [z, (hder t).deriv, hfix]
  · simp only [z, (hder t).deriv, smul_zero, hfix]
    exact ⟨hz₀.symm, (smul_ne_zero (inv_ne_zero hτ) hz₀).symm⟩

/-- Concrete `N = 1` hyperbolic-tangent witness showing that a nonzero stable fixed point
`F (z₀, η₀) = z₀` solves `τ z' = -z + F(z, η₀)` (`tanhField`) and fails `τ z' = F(z, η₀)`. -/
theorem tanhField_appendixB_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let z₀ : Fin 1 → ℝ := ![1]
    let η₀ : Fin 1 → ℝ := ![1]
    let F : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p ↦ p.1 + tanhField W p.1 p.2
    let z : ℝ → Fin 1 → ℝ := fun _ ↦ z₀
    F (z₀, η₀) = z₀ ∧ z₀ ≠ 0 ∧ (W - 1).IsHurwitzStable ∧
      (∀ t : ℝ, HasDerivAt z (deriv z t) t ∧ (1 : ℝ) • deriv z t = tanhField W (z t) η₀) ∧
      (∀ t : ℝ, (1 : ℝ) • deriv z t ≠ F (z t, η₀)) := by
  intro W z₀ η₀ F z
  have hfix : F (z₀, η₀) = z₀ := by ext i; simp [F, W, z₀, η₀, tanhField_def]
  have hz₀ : z₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [z₀] at h0
  have hW : (W - 1).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro μ hμ
    have hpoly : (W - 1).charpoly = Polynomial.X + 1 := by
      rw [show W - 1 = Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) by
        ext i j; fin_cases i; fin_cases j; simp [W], Matrix.charpoly_diagonal]
      simp [sub_eq_add_neg]
    rw [hpoly, map_add, Polynomial.aeval_X, map_one] at hμ
    rw [eq_neg_of_add_eq_zero_left hμ]; norm_num
  obtain ⟨hleak, hlit⟩ := fixedPoint_const_solves_leakODE_not_literal (τ := 1) one_ne_zero hfix hz₀
  exact ⟨hfix, hz₀, hW, fun t ↦ ⟨(hleak t).1, by simpa [F, z] using (hleak t).2.1⟩,
    fun t ↦ (hlit t).1⟩

end AppendixBErratum

end Papers.arxiv_2504_13727
