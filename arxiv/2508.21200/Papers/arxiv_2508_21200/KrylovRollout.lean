module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import Papers.arxiv_2508_21200.TimeIntegration

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Hermitian Lanczos Krylov Projection and Conservative LREI Rollout Invariants

Hermitian Lanczos decompositions built on canonical `Matrix.IsLanczosDecomp`
(`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos`), residual-vector and
Arnoldi-to-Lanczos bridges, Krylov subspace containment, Ritz-pair residual identities,
Ritz-eigenvector Galerkin diagonalization, constructive three-term Lanczos realization on
Hermitian `lreiSymSum` operators, Krylov complexity counts, discrete-time conservative spectral
projection invariants, and nontrivial `Fin 2` witnesses from Mirzaei, Hashemi, and
Azimi-Mousolou, *LREI: A fast numerical solver for quantum Landau–Lifshitz equations*
(`arXiv:2508.21200`).

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `lanczosLastUnit`, `isTridiagonal_of_isUpperHessenberg_of_isHermitian`,
  `norm_toLp_mulVec_of_isUnitaryCols`, `isLanczosDecomp_of_residual`,
  `isLanczosDecomp_of_isHermitian_of_isArnoldiDecomp`,
  `krylovSubspace_le_range_of_isLanczosDecomp`, `ritz_residual_ofLp_eq_of_isLanczosDecomp`,
  `norm_ritz_residual_eq_of_isLanczosDecomp`,
  `conjTranspose_mulVec_ritz_residual_eq_zero_of_isLanczosDecomp`,
  `mulVec_ritz_eq_of_subdiag_eq_zero`,
  `ritzVectors_isUnitaryCols_and_galerkin_of_isLanczosDecomp`,
  `exists_isLanczosDecomp_lreiSymSum`: Hermitian Lanczos decompositions via
  `Matrix.IsLanczosDecomp`, Krylov subspace inclusion, exact Ritz residual formulas,
  invariant-subspace breakdown eigenpairs, Galerkin Ritz diagonalization, and constructive
  realization on `lreiSymSum`.
- `lreiKrylovDim`, `lreiMatVecMulCount`, `lreiLanczosStorage`, `lreiLanczosStorage_lt_sq`:
  Krylov projection dimension $2 r + 1$, matrix-free operation count $4 j N r$, and Lanczos basis
  storage bound $N (2 r + 1) < N^2$.
- `lreiReconstruct`, `lreiSymSum_lreiRKStage_lreiReconstruct`,
  `lreiSymSum_lreiRKStep_lreiReconstruct`, `lreiSymSum_lreiABStep_lreiReconstruct`,
  `rank_lreiSymSum_lreiRKStage_one_lt_lreiKrylovDim`,
  `isLowRankEigenDecomp_lreiReconstruct_seq`,
  `posSemidef_lreiReconstruct_seq`, `rank_lreiReconstruct_seq`,
  `trace_pow_lreiReconstruct_seq`, `charpoly_lreiReconstruct_seq`,
  `spectrum_lreiReconstruct_seq`, `eigenvalues_lreiReconstruct_seq`,
  `isDensityMatrix_lreiReconstruct_seq`, `isPureDensityMatrix_lreiReconstruct_seq`,
  `exists_isLowRankVelocityPair_fin_two`, `exists_not_isLowRankVelocityPair_fin_two`,
  `exists_isLanczosDecomp_fin_two`, `exists_not_isLanczosDecomp_fin_two`: discrete-time
  conservative spectral-projection invariants, stage-2 Krylov rank bound, and concrete `Fin 2`
  witnesses.

## Source correspondence

- `main_doc.tex`:
  - Section 3.7 (lines 485–548): `lanczosLastUnit`, `isLanczosDecomp_of_residual`,
    `isLanczosDecomp_of_isHermitian_of_isArnoldiDecomp`,
    `krylovSubspace_le_range_of_isLanczosDecomp`, `ritz_residual_ofLp_eq_of_isLanczosDecomp`,
    `norm_ritz_residual_eq_of_isLanczosDecomp`,
    `conjTranspose_mulVec_ritz_residual_eq_zero_of_isLanczosDecomp`,
    `mulVec_ritz_eq_of_subdiag_eq_zero`,
    `ritzVectors_isUnitaryCols_and_galerkin_of_isLanczosDecomp`,
    `exists_isLanczosDecomp_lreiSymSum`, `lreiKrylovDim`, `lreiMatVecMulCount`,
    `lreiLanczosStorage`, `rank_lreiSymSum_lreiRKStage_one_lt_lreiKrylovDim`.
  - Section 3.8 (`\label{sect:ab}`, lines 550–574) and Section 5.1 (lines 624–629):
    `lreiSymSum_lreiABStep_lreiReconstruct`.
  - Section 5.1 (lines 624–629): `lreiReconstruct`, `lreiSymSum_lreiRKStage_lreiReconstruct`,
    `lreiSymSum_lreiRKStep_lreiReconstruct`, `isLowRankEigenDecomp_lreiReconstruct_seq`,
    `posSemidef_lreiReconstruct_seq`, `rank_lreiReconstruct_seq`,
    `trace_pow_lreiReconstruct_seq`, `charpoly_lreiReconstruct_seq`,
    `spectrum_lreiReconstruct_seq`, `eigenvalues_lreiReconstruct_seq`,
    `isDensityMatrix_lreiReconstruct_seq`, `isPureDensityMatrix_lreiReconstruct_seq`.

## Formalization notes

None.
-/

public section

open Polynomial
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

open Matrix

namespace Papers.arxiv_2508_21200

/-! ### 4. Hermitian Lanczos Decomposition, Ritz Residuals, and Krylov Complexity -/

section HermitianLanczos

/-- Last canonical unit vector $e_{m-1} \in \mathbb{C}^m$ with entry $1$ at $j + 1 = m$ and $0$
elsewhere. -/
def lanczosLastUnit (m : ℕ) (j : Fin m) : ℂ := if j.1 + 1 = m then 1 else 0
/-- Definitional formula for `lanczosLastUnit`. -/
lemma lanczosLastUnit_def (m : ℕ) (j : Fin m) :
    lanczosLastUnit m j = if j.1 + 1 = m then 1 else 0 := by rfl
@[simp, grind =]
lemma lanczosLastUnit_apply (m : ℕ) (j : Fin m) :
    lanczosLastUnit m j = if j.1 + 1 = m then 1 else 0 := by rfl
@[simp]
lemma star_lanczosLastUnit (m : ℕ) : star (lanczosLastUnit m) = lanczosLastUnit m := by
  ext j; simp only [Pi.star_apply, lanczosLastUnit_apply]; split_ifs <;> simp
lemma lanczosLastUnit_last {m : ℕ} (hm : 0 < m) :
    lanczosLastUnit m ⟨m - 1, by omega⟩ = 1 := by
  rw [lanczosLastUnit_apply, ite_eq_left (by dsimp; omega)]
lemma lanczosLastUnit_of_lt {m : ℕ} {j : Fin m} (hj : j.1 + 1 < m) :
    lanczosLastUnit m j = 0 := by rw [lanczosLastUnit_apply, ite_eq_right (by omega)]

private lemma vecMulVec_lanczosLastUnit_mulVec {N : Type*} {m : ℕ} (hm : 0 < m)
    (fRes : N → ℂ) (y : Fin m → ℂ) :
    vecMulVec fRes (star (lanczosLastUnit m)) *ᵥ y = y ⟨m - 1, by omega⟩ • fRes := by
  ext i
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [vecMulVec_apply, Pi.star_apply, lanczosLastUnit_last hm]; simp [mul_comm]
  · intro j _ hj
    have hjlt : j.1 + 1 < m := by
      have hne : j.1 ≠ m - 1 := fun h ↦ hj (Fin.ext h)
      have := j.2; omega
    rw [vecMulVec_apply, Pi.star_apply, lanczosLastUnit_of_lt hjlt]; simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma of_ite_succ_eq_vecMulVec {N : Type*} {m : ℕ} (β_sub : ℝ)
    (q_next : EuclideanSpace ℂ N) :
    (Matrix.of fun i (j : Fin m) ↦
        if (j : ℕ) + 1 = m then (β_sub : ℂ) * q_next.ofLp i else 0) =
      vecMulVec ((β_sub : ℂ) • q_next.ofLp) (star (lanczosLastUnit m)) := by
  ext i j
  simp only [Matrix.of_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_lanczosLastUnit,
    lanczosLastUnit_apply]
  split_ifs <;> ring

/-- Every upper-Hessenberg Hermitian complex matrix $T \in M_m(\mathbb{C})$ is tridiagonal. -/
theorem isTridiagonal_of_isUpperHessenberg_of_isHermitian {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℂ} (hHess : T.IsUpperHessenberg) (hHerm : T.IsHermitian) :
    T.IsTridiagonal :=
  Matrix.IsUpperHessenberg.isTridiagonal_of_isHermitian hHess hHerm

private lemma star_ofLp_dotProduct_self_complex {I : Type*} [Fintype I]
    (w : EuclideanSpace ℂ I) : star w.ofLp ⬝ᵥ w.ofLp = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, RCLike.star_def, RCLike.conj_mul]

/-- Euclidean $L^2$ norm preservation `‖U y‖_2 = ‖y‖_2` for any matrix `U` with unitary columns. -/
theorem norm_toLp_mulVec_of_isUnitaryCols {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
    {U : Matrix N r ℂ} (hU : U.IsUnitaryCols) (y : EuclideanSpace ℂ r) :
    ‖(WithLp.toLp 2 (U *ᵥ y.ofLp) : EuclideanSpace ℂ N)‖ = ‖y‖ := by
  let v : EuclideanSpace ℂ N := WithLp.toLp 2 (U *ᵥ y.ofLp)
  have hv_dot : star v.ofLp ⬝ᵥ v.ofLp = star y.ofLp ⬝ᵥ y.ofLp := by
    change star (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ y.ofLp) = star y.ofLp ⬝ᵥ y.ofLp
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, isUnitaryCols_iff.mp hU, vecMul_one]
  have hsq : ‖v‖ ^ 2 = ‖y‖ ^ 2 := by
    have hc : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) :=
      (star_ofLp_dotProduct_self_complex v).symm.trans
        (hv_dot.trans (star_ofLp_dotProduct_self_complex y))
    exact_mod_cast hc
  nlinarith [norm_nonneg v, norm_nonneg y]

section LanczosFixedDim
variable {N : Type*} [Fintype N] {m : ℕ}

/-- Construction of a canonical `Matrix.IsLanczosDecomp` from an unnormalized residual vector
$f_{\mathrm{res}} \in \mathbb{C}^N$ satisfying $K U = U T + f_{\mathrm{res}} e_{m-1}^{\mathrm{H}}$
and $U^{\mathrm{H}} f_{\mathrm{res}} = 0$, setting $\beta_{\mathrm{sub}} = \|f_{\mathrm{res}}\|$
and $q_{\mathrm{next}} = \|f_{\mathrm{res}}\|^{-1} f_{\mathrm{res}}$. -/
theorem isLanczosDecomp_of_residual [DecidableEq N]
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {fRes : EuclideanSpace ℂ N}
    (hU : U.IsUnitaryCols) (hT_tri : T.IsTridiagonal) (hT_herm : T.IsHermitian)
    (horth : Uᴴ *ᵥ fRes.ofLp = 0)
    (hKU : K * U = U * T + vecMulVec fRes.ofLp (star (lanczosLastUnit m))) :
    K.IsLanczosDecomp U T ‖fRes‖ (‖fRes‖⁻¹ • fRes) ∧
      (‖fRes‖ : ℂ) • (‖fRes‖⁻¹ • fRes) = fRes := by
  have hsmul : (‖fRes‖ : ℂ) • (‖fRes‖⁻¹ • fRes) = fRes := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
    rcases eq_or_ne (‖fRes‖ : ℂ) 0 with h0 | hne
    · have hf0 : fRes = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
      simp [hf0]
    · rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have horth' : Uᴴ.toEuclideanLin (‖fRes‖⁻¹ • fRes) = 0 := by
    have hsmul_c : (‖fRes‖⁻¹ : ℝ) • fRes = ((‖fRes‖⁻¹ : ℝ) : ℂ) • fRes := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [Complex.real_smul]
    have h0 : Uᴴ.toEuclideanLin fRes = 0 := by
      change WithLp.toLp 2 (Uᴴ *ᵥ fRes.ofLp) = 0
      rw [horth]
      rfl
    rw [hsmul_c, map_smul, h0, smul_zero]
  have hnorm : ‖‖fRes‖⁻¹ • fRes‖ = 0 ∨ ‖‖fRes‖⁻¹ • fRes‖ = 1 := by
    rcases eq_or_ne fRes 0 with rfl | hne
    · left; simp
    · right; exact norm_smul_inv_norm hne
  have hKU' : K * U = U * T + Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then (‖fRes‖ : ℂ) * (‖fRes‖⁻¹ • fRes).ofLp i else 0 := by
    rw [of_ite_succ_eq_vecMulVec]
    have hvec : (‖fRes‖ : ℂ) • (‖fRes‖⁻¹ • fRes).ofLp = fRes.ofLp := by
      simpa using congr_arg (WithLp.ofLp (p := 2)) hsmul
    rw [hvec]
    exact hKU
  exact ⟨isLanczosDecomp_iff.mpr ⟨isUnitaryCols_iff.mp hU, horth', hnorm, hT_tri, hT_herm, hKU'⟩,
    hsmul⟩

/-- Arnoldi-to-Lanczos bridge: for any Hermitian matrix $K \in M_N(\mathbb{C})$, an $m$-step
Arnoldi decomposition `K.IsArnoldiDecomp U T (β_sub : ℂ) q_next` is automatically a canonical
`Matrix.IsLanczosDecomp`. -/
theorem isLanczosDecomp_of_isHermitian_of_isArnoldiDecomp [DecidableEq N]
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (hK : K.IsHermitian) (hA : K.IsArnoldiDecomp U T (β_sub : ℂ) q_next) :
    K.IsLanczosDecomp U T β_sub q_next :=
  hA.isLanczosDecomp hK

/-- Krylov subspace containment: in any length-$m$ Lanczos decomposition ($m > 0$), the order-$m$
Krylov subspace $\mathcal{K}_m(K, u_0)$ generated by the first column $u_0 = U e_0$ lies in the
column space of $U$. -/
theorem krylovSubspace_le_range_of_isLanczosDecomp [DecidableEq N] (hm : 0 < m)
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (h : K.IsLanczosDecomp U T β_sub q_next) :
    Module.End.krylovSubspace (K.toEuclideanLin : Module.End ℂ (EuclideanSpace ℂ N))
        (WithLp.toLp 2 (U *ᵥ Pi.single ⟨0, hm⟩ 1)) m ≤
      LinearMap.range U.toEuclideanLin := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hpow_eucl : ∀ j : ℕ,
      ((K.toEuclideanLin : Module.End ℂ (EuclideanSpace ℂ N)) ^ j) = (K ^ j).toEuclideanLin :=
    fun j ↦ by
      induction j with
      | zero => ext; simp
      | succ j ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih, toEuclideanLin, toLpLin_mul_same]
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩; rw [Set.mem_Iio] at hj
  refine ⟨WithLp.toLp 2 ((T ^ j) *ᵥ Pi.single ⟨0, hm⟩ 1), ?_⟩
  dsimp only; rw [hpow_eucl j]
  exact congr_arg (WithLp.toLp 2) (h.pow_mulVec_single_zero hj).symm

/-- Exact Ritz-pair residual vector formula: for $m > 0$, if
`K.IsLanczosDecomp U T β_sub q_next` and $T y = \theta y$, then $v = U y$ satisfies
$K v - \theta v = (y_{m-1} \beta_{\mathrm{sub}}) q_{\mathrm{next}}$. -/
theorem ritz_residual_ofLp_eq_of_isLanczosDecomp [DecidableEq N] (hm : 0 < m)
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (h : K.IsLanczosDecomp U T β_sub q_next) {θ : ℝ} {y : EuclideanSpace ℂ (Fin m)}
    (hy : T *ᵥ y.ofLp = (θ : ℂ) • y.ofLp) :
    let v : EuclideanSpace ℂ N := WithLp.toLp 2 (U *ᵥ y.ofLp)
    K *ᵥ v.ofLp - (θ : ℂ) • v.ofLp =
      (y.ofLp ⟨m - 1, by omega⟩ * (β_sub : ℂ)) • q_next.ofLp := by
  intro v
  rcases isLanczosDecomp_iff.mp h with ⟨-, -, -, -, -, hKU_raw⟩
  have hKU : K * U = U * T + vecMulVec ((β_sub : ℂ) • q_next.ofLp) (star (lanczosLastUnit m)) :=
    hKU_raw.trans (congr_arg (U * T + ·) (of_ite_succ_eq_vecMulVec β_sub q_next))
  have hKv : K *ᵥ v.ofLp =
      (θ : ℂ) • v.ofLp + (y.ofLp ⟨m - 1, by omega⟩ * (β_sub : ℂ)) • q_next.ofLp := by
    calc K *ᵥ (U *ᵥ y.ofLp) = (K * U) *ᵥ y.ofLp := by rw [mulVec_mulVec]
      _ = U *ᵥ (T *ᵥ y.ofLp) +
            vecMulVec ((β_sub : ℂ) • q_next.ofLp) (star (lanczosLastUnit m)) *ᵥ y.ofLp := by
          rw [hKU, add_mulVec, mulVec_mulVec]
      _ = (θ : ℂ) • (U *ᵥ y.ofLp) +
            (y.ofLp ⟨m - 1, by omega⟩ * (β_sub : ℂ)) • q_next.ofLp := by
          rw [hy, mulVec_smul, vecMulVec_lanczosLastUnit_mulVec hm, smul_smul]
  rw [hKv, add_sub_cancel_left]

/-- Exact Ritz-pair Euclidean residual norm formula: for $m > 0$, if
`K.IsLanczosDecomp U T β_sub q_next` and $T y = \theta y$, then $v = U y$ has $\|v\|_2 = \|y\|_2$
and $\|K v - \theta v\|_2 = |y_{m-1}| \, |\beta_{\mathrm{sub}}| \, \|q_{\mathrm{next}}\|_2$. -/
theorem norm_ritz_residual_eq_of_isLanczosDecomp [DecidableEq N] (hm : 0 < m)
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (h : K.IsLanczosDecomp U T β_sub q_next) {θ : ℝ} {y : EuclideanSpace ℂ (Fin m)}
    (hy : T *ᵥ y.ofLp = (θ : ℂ) • y.ofLp) :
    let v : EuclideanSpace ℂ N := WithLp.toLp 2 (U *ᵥ y.ofLp)
    ‖v‖ = ‖y‖ ∧
      K *ᵥ v.ofLp - (θ : ℂ) • v.ofLp =
        (y.ofLp ⟨m - 1, by omega⟩ * (β_sub : ℂ)) • q_next.ofLp ∧
      ‖(WithLp.toLp 2 (K *ᵥ v.ofLp) : EuclideanSpace ℂ N) - (θ : ℂ) • v‖ =
        ‖y.ofLp ⟨m - 1, by omega⟩‖ * |β_sub| * ‖q_next‖ := by
  intro v
  have hres := ritz_residual_ofLp_eq_of_isLanczosDecomp hm h hy
  have hlp : (WithLp.toLp 2 (K *ᵥ v.ofLp) : EuclideanSpace ℂ N) - (θ : ℂ) • v =
      (y.ofLp ⟨m - 1, by omega⟩ * (β_sub : ℂ)) • q_next :=
    WithLp.ofLp_injective 2 hres
  refine ⟨norm_toLp_mulVec_of_isUnitaryCols
    (isUnitaryCols_iff.mpr (isLanczosDecomp_iff.mp h).1) y, hres, ?_⟩
  rw [hlp, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Galerkin orthogonality of the Ritz residual: $U^{\mathrm{H}} (K v - \theta v) = 0$. -/
theorem conjTranspose_mulVec_ritz_residual_eq_zero_of_isLanczosDecomp [DecidableEq N] (hm : 0 < m)
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (h : K.IsLanczosDecomp U T β_sub q_next) {θ : ℝ} {y : EuclideanSpace ℂ (Fin m)}
    (hy : T *ᵥ y.ofLp = (θ : ℂ) • y.ofLp) :
    let v : EuclideanSpace ℂ N := WithLp.toLp 2 (U *ᵥ y.ofLp)
    Uᴴ *ᵥ (K *ᵥ v.ofLp - (θ : ℂ) • v.ofLp) = 0 := by
  intro v
  have hq0 : Uᴴ *ᵥ q_next.ofLp = 0 := by
    simpa [toLpLin_apply] using
      congr_arg (WithLp.ofLp (p := 2)) (isLanczosDecomp_iff.mp h).2.1
  rw [ritz_residual_ofLp_eq_of_isLanczosDecomp hm h hy, mulVec_smul, hq0, smul_zero]

/-- Invariant-subspace breakdown eigenpair identity: when $\beta_{\mathrm{sub}} = 0$ in
`K.IsLanczosDecomp U T β_sub q_next`, every Ritz pair $(\theta, v = U y)$ satisfies
$K v = \theta v$. -/
theorem mulVec_ritz_eq_of_subdiag_eq_zero [DecidableEq N]
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (h : K.IsLanczosDecomp U T β_sub q_next) (hβ : β_sub = 0)
    {θ : ℝ} {y : EuclideanSpace ℂ (Fin m)} (hy : T *ᵥ y.ofLp = (θ : ℂ) • y.ofLp) :
    let v : EuclideanSpace ℂ N := WithLp.toLp 2 (U *ᵥ y.ofLp)
    K *ᵥ v.ofLp = (θ : ℂ) • v.ofLp := by
  intro v
  calc K *ᵥ v.ofLp = (K * U) *ᵥ y.ofLp := by rw [mulVec_mulVec]
    _ = (U * T) *ᵥ y.ofLp := by rw [h.mul_eq_of_eq_zero hβ]
    _ = U *ᵥ (T *ᵥ y.ofLp) := by rw [mulVec_mulVec]
    _ = (θ : ℂ) • v.ofLp := by rw [hy, mulVec_smul]

/-- Ritz-eigenvector orthonormal basis and Galerkin diagonalization: for any
`h : K.IsLanczosDecomp U T β_sub q_next` with Hermitian tridiagonal compression
`hT : T.IsHermitian`, the Ritz basis matrix $V_{\mathrm{ritz}} = U W$
($W = h_T.\mathrm{eigenvectorUnitary}$) has orthonormal columns and satisfies
$V_{\mathrm{ritz}}^{\mathrm{H}} K V_{\mathrm{ritz}} = \mathrm{diag}(\lambda(T))$. -/
theorem ritzVectors_isUnitaryCols_and_galerkin_of_isLanczosDecomp [DecidableEq N]
    {K : Matrix N N ℂ} {U : Matrix N (Fin m) ℂ} {T : Matrix (Fin m) (Fin m) ℂ}
    {β_sub : ℝ} {q_next : EuclideanSpace ℂ N}
    (h : K.IsLanczosDecomp U T β_sub q_next) :
    let hT : T.IsHermitian := (isLanczosDecomp_iff.mp h).2.2.2.2.1
    let V_ritz : Matrix N (Fin m) ℂ := U * hT.eigenvectorUnitary.1
    V_ritz.IsUnitaryCols ∧
      V_ritzᴴ * K * V_ritz = diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) := by
  intro hT V_ritz
  have hU : U.IsUnitaryCols := isUnitaryCols_iff.mpr (isLanczosDecomp_iff.mp h).1
  have hW : (hT.eigenvectorUnitary.1).IsUnitaryCols :=
    IsUnitaryCols.of_mem_unitaryGroup hT.eigenvectorUnitary.2
  have hW_mul : (hT.eigenvectorUnitary.1)ᴴ * hT.eigenvectorUnitary.1 = 1 :=
    isUnitaryCols_iff.mp hW
  have hspec : T = hT.eigenvectorUnitary.1 * diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) *
      (hT.eigenvectorUnitary.1)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hT.spectral_theorem
  have hdiag : (hT.eigenvectorUnitary.1)ᴴ * T * hT.eigenvectorUnitary.1 =
      diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) := by
    calc (hT.eigenvectorUnitary.1)ᴴ * T * hT.eigenvectorUnitary.1
        = (hT.eigenvectorUnitary.1)ᴴ *
            (hT.eigenvectorUnitary.1 * diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) *
              (hT.eigenvectorUnitary.1)ᴴ) *
            hT.eigenvectorUnitary.1 :=
          congr_arg (fun M ↦ (hT.eigenvectorUnitary.1)ᴴ * M * hT.eigenvectorUnitary.1) hspec
      _ = ((hT.eigenvectorUnitary.1)ᴴ * hT.eigenvectorUnitary.1) *
            diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) *
            ((hT.eigenvectorUnitary.1)ᴴ * hT.eigenvectorUnitary.1) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) := by
          rw [hW_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hU.mul hW, ?_⟩
  dsimp only [V_ritz]
  calc (U * hT.eigenvectorUnitary.1)ᴴ * K * (U * hT.eigenvectorUnitary.1)
      = (hT.eigenvectorUnitary.1)ᴴ * (Uᴴ * K * U) * hT.eigenvectorUnitary.1 := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (hT.eigenvectorUnitary.1)ᴴ * T * hT.eigenvectorUnitary.1 := by
          rw [h.conjTranspose_mul_mul]
    _ = diagonal (fun j ↦ (hT.eigenvalues j : ℂ)) := hdiag
end LanczosFixedDim

/-- Constructive three-term Lanczos realization on any Hermitian low-rank symmetric sum
$K = \mathrm{lreiSymSum}(A, B, V)$: whenever the $m$-th Krylov subspace generated by
$u_0 \in \mathbb{C}^N$ has full dimension $m$, `Matrix.lanczosQ`, `Matrix.lanczosT`,
`Matrix.lanczosSubdiag`, and `Matrix.lanczosVec` form a canonical `Matrix.IsLanczosDecomp`
of $K$. -/
theorem exists_isLanczosDecomp_lreiSymSum {N r ι : Type*} [Fintype N] [DecidableEq N]
    [Fintype r] [Fintype ι] (A B V : ι → Matrix N r ℂ)
    (hK : (lreiSymSum A B V).IsHermitian) (u₀ : EuclideanSpace ℂ N) (m : ℕ)
    (hdim : Module.finrank ℂ
      (Module.End.krylovSubspace (lreiSymSum A B V).toEuclideanLin u₀ m) = m) :
    let K := lreiSymSum A B V
    K.IsLanczosDecomp (lanczosQ K u₀ m) (lanczosT K u₀ m)
      (lanczosSubdiag K u₀ (m - 1)) (lanczosVec K u₀ m) :=
  Matrix.isLanczosDecomp_lanczos hK hdim

/-- Practical Krylov projection dimension $m(r) = 2 r + 1$ used by LREI to extract the $r$ active
eigenpairs of a rank-$(\le 2 s r)$ stage or step matrix. -/
def lreiKrylovDim (r : ℕ) : ℕ := 2 * r + 1
/-- Definitional formula for `lreiKrylovDim`. -/
lemma lreiKrylovDim_def (r : ℕ) : lreiKrylovDim r = 2 * r + 1 := by rfl
@[simp, grind =]
lemma lreiKrylovDim_eq (r : ℕ) : lreiKrylovDim r = 2 * r + 1 := by rfl
/-- `lreiKrylovDim r` is strictly positive and strictly exceeds $r$. -/
theorem lt_lreiKrylovDim (r : ℕ) : 0 < lreiKrylovDim r ∧ r < lreiKrylovDim r := by
  rw [lreiKrylovDim_def]; omega

/-- Scalar multiplication count $4 j N r$ for one evaluation of `lreiMatVec` over $j$
low-rank pairs of size $N \times r$. -/
def lreiMatVecMulCount (j N r : ℕ) : ℕ := 4 * j * N * r
/-- Definitional formula for `lreiMatVecMulCount`. -/
lemma lreiMatVecMulCount_def (j N r : ℕ) : lreiMatVecMulCount j N r = 4 * j * N * r := by rfl
@[simp, grind =]
lemma lreiMatVecMulCount_eq (j N r : ℕ) : lreiMatVecMulCount j N r = 4 * j * N * r := by rfl

/-- Entry count $N (2 r + 1)$ of the Lanczos basis matrix $U_m$ at Krylov dimension
$m = \mathrm{lreiKrylovDim}(r)$. -/
def lreiLanczosStorage (N r : ℕ) : ℕ := N * lreiKrylovDim r
/-- Definitional formula for `lreiLanczosStorage`. -/
lemma lreiLanczosStorage_def (N r : ℕ) : lreiLanczosStorage N r = N * lreiKrylovDim r := by rfl
@[simp, grind =]
lemma lreiLanczosStorage_eq (N r : ℕ) : lreiLanczosStorage N r = N * (2 * r + 1) := by
  rw [lreiLanczosStorage_def, lreiKrylovDim_def]
/-- Storage advantage over dense $N \times N$ storage: whenever $0 < N$ and $2 r + 1 < N$,
`lreiLanczosStorage N r < N ^ 2`. -/
theorem lreiLanczosStorage_lt_sq {N r : ℕ} (hN : 0 < N) (hr : lreiKrylovDim r < N) :
    lreiLanczosStorage N r < N ^ 2 := by
  rw [lreiLanczosStorage_def, sq]; exact Nat.mul_lt_mul_of_pos_left hr hN
end HermitianLanczos

/-! ### 5. Conservative LREI Spectral-Projection Rollout Invariants and Witnesses -/

private lemma isHermitian_mul_diagonal_ofReal_conjTranspose {N r : Type*}
    [Fintype r] [DecidableEq r] (lam₀ : r → ℝ) (V₁ : Matrix N r ℂ) :
    (V₁ * diagonal (fun q ↦ (lam₀ q : ℂ)) * V₁ᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, show star (fun q : r ↦ (lam₀ q : ℂ)) = fun q ↦ (lam₀ q : ℂ) from
      funext fun q ↦ Complex.conj_ofReal (lam₀ q), Matrix.mul_assoc]

section ConservativeLREIRollout

section ReconstructAlgebraic
variable {N r : Type*} [Fintype r] [DecidableEq r]

/-- Low-rank spectral-projection state reconstruction $V_1 \mathrm{diag}(\lambda_0)
V_1^{\mathrm{H}}$ pairing an updated orthonormal support matrix $V_1 \in M_{N \times r}(\mathbb{C})$
with the conserved initial eigenvalue vector $\lambda_0 : r \to \mathbb{R}$. -/
noncomputable def lreiReconstruct (lam₀ : r → ℝ) (V₁ : Matrix N r ℂ) : Matrix N N ℂ :=
  V₁ * diagonal (fun q ↦ (lam₀ q : ℂ)) * V₁ᴴ
/-- Definitional formula for `lreiReconstruct`. -/
lemma lreiReconstruct_def (lam₀ : r → ℝ) (V₁ : Matrix N r ℂ) :
    lreiReconstruct lam₀ V₁ = V₁ * diagonal (fun q ↦ (lam₀ q : ℂ)) * V₁ᴴ := by rfl
@[simp, grind =]
lemma lreiReconstruct_apply (lam₀ : r → ℝ) (V₁ : Matrix N r ℂ) (i j : N) :
    lreiReconstruct lam₀ V₁ i j = ∑ q : r, V₁ i q * (lam₀ q : ℂ) * star (V₁ j q) := by
  simp only [lreiReconstruct_def, Matrix.mul_apply, diagonal_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single q (fun p _ hpq ↦ by simp [hpq])
    (fun hq ↦ absurd (Finset.mem_univ q) hq)]; simp
/-- `lreiReconstruct lam₀ V₁` is unconditionally Hermitian for every $\lambda_0$ and $V_1$. -/
theorem isHermitian_lreiReconstruct (lam₀ : r → ℝ) (V₁ : Matrix N r ℂ) :
    (lreiReconstruct lam₀ V₁).IsHermitian :=
  isHermitian_mul_diagonal_ofReal_conjTranspose lam₀ V₁
/-- Every step $k \in \mathbb{N}$ of an LREI support rollout is Hermitian. -/
theorem isHermitian_lreiReconstruct_seq (lam₀ : r → ℝ) (VSeq : ℕ → Matrix N r ℂ) (k : ℕ) :
    (lreiReconstruct lam₀ (VSeq k)).IsHermitian :=
  isHermitian_lreiReconstruct lam₀ (VSeq k)
/-- Conservative projected LREI-RK stage expansion: when each active projected stage velocity
$f(\mathrm{lreiReconstruct}(\lambda_0, V_\ell))$ ($\ell < m$) admits low-rank factors
$(Z_\ell, W_\ell)$ over $V_\ell$, `lreiSymSum` over `lreiRKStageA` and `lreiRKStageB` equals
$\mathrm{lreiReconstruct}(\lambda_0, V_0) + h \sum_{\ell < m} a_{m,\ell}\,
f(\mathrm{lreiReconstruct}(\lambda_0, V_\ell))$. -/
theorem lreiSymSum_lreiRKStage_lreiReconstruct {s : ℕ} {m : Fin s} (hm : 0 < m.1)
    (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (V Z W : Fin s → Matrix N r ℂ)
    (hvel : ∀ ℓ : Fin s, ℓ.1 < m.1 →
      IsLowRankVelocityPair (f (lreiReconstruct lam₀ (V ℓ))) (V ℓ) (Z ℓ) (W ℓ)) :
    lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
        (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
      lreiReconstruct lam₀ (V ⟨0, lt_trans hm m.2⟩) +
        h • ∑ ℓ : Fin s,
          if ℓ.1 < m.1 then T.matrix m ℓ • f (lreiReconstruct lam₀ (V ℓ)) else 0 := by
  rw [lreiSymSum_lreiRKStage, ← lreiReconstruct_def]; congr 2
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ.1 < m.1
  · rw [ite_eq_left hℓ, ite_eq_left hℓ, (hvel ℓ hℓ).eq]
  · rw [ite_eq_right hℓ, ite_eq_right hℓ]
/-- Conservative projected LREI-RK final-step expansion: when each projected stage velocity
$f(\mathrm{lreiReconstruct}(\lambda_0, V_\ell))$ admits low-rank factors $(Z_\ell, W_\ell)$ over
$V_\ell$, `lreiSymSum` over `lreiRKStepA` and `lreiRKStepB` equals
$\mathrm{lreiReconstruct}(\lambda_0, V_0) + h \sum_{\ell=0}^{s-1} b_\ell\,
f(\mathrm{lreiReconstruct}(\lambda_0, V_\ell))$. -/
theorem lreiSymSum_lreiRKStep_lreiReconstruct {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ) (V Z W : Fin s → Matrix N r ℂ)
    (hvel : ∀ ℓ : Fin s,
      IsLowRankVelocityPair (f (lreiReconstruct lam₀ (V ℓ))) (V ℓ) (Z ℓ) (W ℓ)) :
    lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V =
      lreiReconstruct lam₀ (V ⟨0, hs⟩) +
        h • ∑ ℓ : Fin s, T.weights ℓ • f (lreiReconstruct lam₀ (V ℓ)) := by
  rw [lreiSymSum_lreiRKStep, ← lreiReconstruct_def]; congr 2
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [(hvel ℓ).eq]
/-- Conservative projected LREI-AB step expansion: when each history velocity
$f(\mathrm{lreiReconstruct}(\lambda_0, V_{\mathrm{hist},\ell}))$ admits low-rank factors
$(Z_{\mathrm{hist},\ell}, W_{\mathrm{hist},\ell})$ over $V_{\mathrm{hist},\ell}$, `lreiSymSum`
over `lreiABStepA` and `lreiABStepB` equals `LinearMultistep.adamsBashforthStep` starting at
$\mathrm{lreiReconstruct}(\lambda_0, V_{\mathrm{hist},0})$. -/
theorem lreiSymSum_lreiABStep_lreiReconstruct {m : ℕ} (hm : 0 < m)
    (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ) (f : Matrix N N ℂ → Matrix N N ℂ)
    (VHist ZHist WHist : Fin m → Matrix N r ℂ)
    (hvel : ∀ ℓ : Fin m,
      IsLowRankVelocityPair (f (lreiReconstruct lam₀ (VHist ℓ)))
        (VHist ℓ) (ZHist ℓ) (WHist ℓ)) :
    lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist =
      LinearMultistep.adamsBashforthStep bLag h (lreiReconstruct lam₀ (VHist ⟨0, hm⟩))
        (fun ℓ ↦ f (lreiReconstruct lam₀ (VHist ℓ))) :=
  lreiSymSum_lreiABStep_of_isLowRankVelocityPair hm lam₀ bLag h f _ _ VHist ZHist WHist
    (lreiReconstruct_def lam₀ (VHist ⟨0, hm⟩)) hvel
end ReconstructAlgebraic

section RolloutProperties
variable {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
  {ρ₀ : Matrix N N ℂ} {V₀ : Matrix N r ℂ} {lam₀ : r → ℝ}

/-- Reconstructing at the initial support $V_0$ recovers $\rho_0$. -/
theorem IsLowRankEigenDecomp.lreiReconstruct_self (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀) :
    lreiReconstruct lam₀ V₀ = ρ₀ := h₀.eq_mul_diagonal_mul_conjTranspose.symm
/-- Updating the orthonormal-column support to any $V_1$ preserves `IsLowRankEigenDecomp`
with the identical positive spectrum $\lambda_0$. -/
theorem IsLowRankEigenDecomp.isLowRankEigenDecomp_lreiReconstruct
    (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀) {V₁ : Matrix N r ℂ} (hV₁ : V₁.IsUnitaryCols) :
    IsLowRankEigenDecomp (lreiReconstruct lam₀ V₁) V₁ lam₀ := by
  rw [isLowRankEigenDecomp_iff, lreiReconstruct_def]; exact ⟨hV₁, h₀.lam_pos, rfl⟩
/-- Initial-step consistency `ρSeq 0 = ρ₀` for any LREI support rollout starting at
`VSeq 0 = V₀`. -/
theorem lreiReconstruct_seq_zero (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV0 : VSeq 0 = V₀) :
    lreiReconstruct lam₀ (VSeq 0) = ρ₀ := by rw [hV0, h₀.lreiReconstruct_self]
/-- Every step $k \in \mathbb{N}$ of an LREI support rollout satisfies
`IsLowRankEigenDecomp (lreiReconstruct lam₀ (VSeq k)) (VSeq k) lam₀`. -/
theorem isLowRankEigenDecomp_lreiReconstruct_seq (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k : ℕ) :
    IsLowRankEigenDecomp (lreiReconstruct lam₀ (VSeq k)) (VSeq k) lam₀ :=
  h₀.isLowRankEigenDecomp_lreiReconstruct (hV k)
/-- Discrete-time non-negativity conservation: every step $k \in \mathbb{N}$ of an LREI rollout
is positive semidefinite. -/
theorem posSemidef_lreiReconstruct_seq (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k : ℕ) :
    (lreiReconstruct lam₀ (VSeq k)).PosSemidef :=
  (isLowRankEigenDecomp_lreiReconstruct_seq h₀ hV k).posSemidef
/-- Discrete-time exact rank conservation $\mathrm{rank}(\rho_k) = \mathrm{rank}(\rho_0)$ across
all steps $k \in \mathbb{N}$. -/
theorem rank_lreiReconstruct_seq (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k : ℕ) :
    (lreiReconstruct lam₀ (VSeq k)).rank = ρ₀.rank :=
  (isLowRankEigenDecomp_lreiReconstruct_seq h₀ hV k).rank_eq_card.trans h₀.rank_eq_card.symm
/-- Discrete-time trace-power conservation $\mathrm{Tr}(\rho_k^\ell) = \mathrm{Tr}(\rho_0^\ell)$
for all steps $k \in \mathbb{N}$ and all exponents $\ell \in \mathbb{N}$. -/
theorem trace_pow_lreiReconstruct_seq [DecidableEq N] (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k ℓ : ℕ) :
    ((lreiReconstruct lam₀ (VSeq k)) ^ ℓ).trace = (ρ₀ ^ ℓ).trace := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [pow_zero, pow_zero]
  · exact ((isLowRankEigenDecomp_lreiReconstruct_seq h₀ hV k).trace_pow_eq ℓ hℓ).trans
      (h₀.trace_pow_eq ℓ hℓ).symm
/-- Discrete-time characteristic-polynomial conservation $\chi_{\rho_k} = \chi_{\rho_0}$ across
all steps $k \in \mathbb{N}$. -/
theorem charpoly_lreiReconstruct_seq [DecidableEq N] (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k : ℕ) :
    (lreiReconstruct lam₀ (VSeq k)).charpoly = ρ₀.charpoly :=
  charpoly_eq_of_trace_pow_eq fun ℓ _ _ ↦ trace_pow_lreiReconstruct_seq h₀ hV k ℓ
/-- Discrete-time spectrum conservation $\mathrm{spectrum}_{\mathbb{C}}(\rho_k) =
\mathrm{spectrum}_{\mathbb{C}}(\rho_0)$ across all steps $k \in \mathbb{N}$. -/
theorem spectrum_lreiReconstruct_seq [DecidableEq N] (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k : ℕ) :
    spectrum ℂ (lreiReconstruct lam₀ (VSeq k)) = spectrum ℂ ρ₀ := by
  ext z; simp only [mem_spectrum_iff_isRoot_charpoly, charpoly_lreiReconstruct_seq h₀ hV k]
/-- Discrete-time Hermitian eigenvalue conservation $\lambda(\rho_k) = \lambda(\rho_0)$ across
all steps $k \in \mathbb{N}$. -/
theorem eigenvalues_lreiReconstruct_seq [DecidableEq N] (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols) (k : ℕ) :
    (isHermitian_lreiReconstruct_seq lam₀ VSeq k).eigenvalues = h₀.isHermitian.eigenvalues :=
  (IsHermitian.eigenvalues_eq_eigenvalues_iff (isHermitian_lreiReconstruct_seq lam₀ VSeq k)
    h₀.isHermitian).mpr (charpoly_lreiReconstruct_seq h₀ hV k)
/-- Discrete-time `Matrix.IsDensityMatrix` conservation across all steps $k \in \mathbb{N}$ of an
LREI support rollout. -/
theorem isDensityMatrix_lreiReconstruct_seq (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols)
    (hD : IsDensityMatrix ρ₀) (k : ℕ) :
    IsDensityMatrix (lreiReconstruct lam₀ (VSeq k)) :=
  (isLowRankEigenDecomp_lreiReconstruct_seq h₀ hV k).isDensityMatrix_iff.mpr
    (h₀.isDensityMatrix_iff.mp hD)
/-- Discrete-time `IsPureDensityMatrix` conservation across all steps $k \in \mathbb{N}$ of
an LREI support rollout. -/
theorem isPureDensityMatrix_lreiReconstruct_seq (h₀ : IsLowRankEigenDecomp ρ₀ V₀ lam₀)
    {VSeq : ℕ → Matrix N r ℂ} (hV : ∀ k : ℕ, (VSeq k).IsUnitaryCols)
    (hP : IsPureDensityMatrix ρ₀) (k : ℕ) :
    IsPureDensityMatrix (lreiReconstruct lam₀ (VSeq k)) := by
  classical
  have hk := isLowRankEigenDecomp_lreiReconstruct_seq h₀ hV k
  have hsq : diagonal (fun q : r ↦ (lam₀ q : ℂ) ^ 2) = diagonal (fun q : r ↦ (lam₀ q : ℂ)) := by
    calc diagonal (fun q : r ↦ (lam₀ q : ℂ) ^ 2)
        = (V₀ᴴ * V₀) * diagonal (fun q : r ↦ (lam₀ q : ℂ) ^ 2) * (V₀ᴴ * V₀) := by
            rw [isUnitaryCols_iff.mp h₀.isUnitaryCols, Matrix.one_mul, Matrix.mul_one]
      _ = V₀ᴴ * (ρ₀ ^ 2) * V₀ := by rw [h₀.pow_eq 2 (by decide)]; simp only [Matrix.mul_assoc]
      _ = V₀ᴴ * ρ₀ * V₀ := by rw [sq, (isPureDensityMatrix_iff.mp hP).2]
      _ = (V₀ᴴ * V₀) * diagonal (fun q : r ↦ (lam₀ q : ℂ)) * (V₀ᴴ * V₀) := by
            conv_lhs => rw [h₀.eq_mul_diagonal_mul_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = diagonal (fun q : r ↦ (lam₀ q : ℂ)) := by
            rw [isUnitaryCols_iff.mp h₀.isUnitaryCols, Matrix.one_mul, Matrix.mul_one]
  refine isPureDensityMatrix_iff.mpr ⟨isDensityMatrix_lreiReconstruct_seq h₀ hV
    (isPureDensityMatrix_iff.mp hP).1 k, ?_⟩
  rw [← sq, hk.pow_eq 2 (by decide), hsq, ← hk.eq_mul_diagonal_mul_conjTranspose]
/-- Stage-2 rank bound below the Krylov projection dimension: when $m = 1$, the stage matrix
$K_2$ built from `lreiRKStageA` and `lreiRKStageB` has rank strictly less than
`lreiKrylovDim (Fintype.card r)` ($2 |r| + 1$). -/
theorem rank_lreiSymSum_lreiRKStage_one_lt_lreiKrylovDim {s : ℕ} {m : Fin s}
    (hm : m.1 = 1) (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s)
    (V Z W : Fin s → Matrix N r ℂ) :
    (lreiSymSum (lreiRKStageA (hm ▸ Nat.one_pos) lam₀ h T V Z) (lreiRKStageB m h T W)
      (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)).rank <
        lreiKrylovDim (Fintype.card r) :=
  lt_of_le_of_lt (rank_lreiSymSum_lreiRKStage_le (hm ▸ Nat.one_pos) lam₀ h T V Z W)
    (by rw [hm, lreiKrylovDim_def]; omega)
end RolloutProperties

/-- Concrete nontrivial positive witness for `IsLowRankVelocityPair` on
`Matrix (Fin 2) (Fin 2) ℂ` with nonzero off-diagonal Hermitian velocity. -/
theorem exists_isLowRankVelocityPair_fin_two :
    ∃ (v : Matrix (Fin 2) (Fin 2) ℂ) (V₁ Z W : Matrix (Fin 2) (Fin 1) ℂ),
      v ≠ 0 ∧ v.IsHermitian ∧ IsLowRankVelocityPair v V₁ Z W := by
  let V₁ : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 0 then 1 else 0
  let Z : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨Z * V₁ᴴ + V₁ * Zᴴ, V₁, Z, Z, ?_,
    (isLowRankVelocityPair_self V₁ Z Z).isHermitian_of_eq, isLowRankVelocityPair_self V₁ Z Z⟩
  intro h0; have h10 := congr_fun (congr_fun h0 1) 0; simp [V₁, Z, Matrix.mul_apply] at h10

/-- Concrete negative witness for `IsLowRankVelocityPair` on `Matrix (Fin 2) (Fin 2) ℂ`:
the rank-2 identity matrix cannot be represented relative to $V_1 = e_0$ for any factors
$Z, W \in M_{2 \times 1}(\mathbb{C})$. -/
theorem exists_not_isLowRankVelocityPair_fin_two :
    ∃ (v : Matrix (Fin 2) (Fin 2) ℂ) (V₁ : Matrix (Fin 2) (Fin 1) ℂ),
      ∀ Z W : Matrix (Fin 2) (Fin 1) ℂ, ¬ IsLowRankVelocityPair v V₁ Z W := by
  let V₁ : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨1, V₁, fun Z W h ↦ ?_⟩
  have h11 := congr_fun (congr_fun h.eq 1) 1; simp [V₁, Matrix.mul_apply] at h11

/-- Concrete nontrivial positive witness for canonical `Matrix.IsLanczosDecomp` on
`Matrix (Fin 2) (Fin 2) ℂ` with nonzero Hermitian $K$ and nonzero subdiagonal factor
$\beta_{\mathrm{sub}} = 1$. -/
theorem exists_isLanczosDecomp_fin_two :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 2) (Fin 1) ℂ)
      (T : Matrix (Fin 1) (Fin 1) ℂ) (β_sub : ℝ) (q_next : EuclideanSpace ℂ (Fin 2)),
      K.IsHermitian ∧ β_sub ≠ 0 ∧ K.IsLanczosDecomp U T β_sub q_next := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = j then 0 else 1
  let U : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 0 then 1 else 0
  let q_next : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨K, U, 0, 1, q_next, ?_, one_ne_zero, isLanczosDecomp_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  · ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  · apply WithLp.ofLp_injective 2
    ext j; fin_cases j; simp [U, q_next, toEuclideanLin, toLpLin_apply]
  · right; simp [q_next]
  · exact isTridiagonal_zero
  · exact isHermitian_zero
  · ext i j; fin_cases j; fin_cases i <;> simp [K, U, q_next, Matrix.mul_apply]

/-- Concrete negative witness for canonical `Matrix.IsLanczosDecomp` on
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_not_isLanczosDecomp_fin_two :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℂ) (U : Matrix (Fin 2) (Fin 1) ℂ)
      (T : Matrix (Fin 1) (Fin 1) ℂ) (β_sub : ℝ) (q_next : EuclideanSpace ℂ (Fin 2)),
      ¬ K.IsLanczosDecomp U T β_sub q_next :=
  ⟨1, 0, 0, 0, 0,
    fun h ↦ not_isUnitaryCols_zero (isUnitaryCols_iff.mpr (isLanczosDecomp_iff.mp h).1)⟩

end ConservativeLREIRollout

end Papers.arxiv_2508_21200
