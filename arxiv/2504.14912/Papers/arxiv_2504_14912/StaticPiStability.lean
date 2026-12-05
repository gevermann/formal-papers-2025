module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar
   Sar, Dibakar Ghosh, "Dynamics of pulsating swarmalators on a ring", arXiv:2504.14912 (v1),
   https://arxiv.org/abs/2504.14912v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14912.StaticPi
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Stability Spectrum of the Static $\pi$ State

Formalizes the eigenvalue, characteristic polynomial, block determinant, and linear stability
results in Section III.B.1 of Ghosh, O'Keeffe, Sar, and Ghosh for the static $\pi$ state of the
1D pulsating swarmalator model on the ring, under standard Lean axioms.

## Main declarations

- `matA0_sub_matA1`: matrix identity $\mathbf{A}_0 - \mathbf{A}_1 = -2 I$.
- `charpoly_matA0`, `charpoly_matA1`, `det_matA0`, `det_matA1`,
  `eval_zero_charpoly_matA1_ne_zero`: exact characteristic polynomials and determinants
  $\chi_{\mathbf{A}_0}(X) = X(X+1)^{N-1}$ and $\chi_{\mathbf{A}_1}(X) = (X-2)(X-1)^{N-1}$.
- `det_fromBlocks_symm`, `charpoly_fromBlocks_symm`: symmetric $2 \times 2$ block matrix
  determinant and characteristic polynomial factorizations.
- `det_staticPiJacobian_factor`, `det_staticPiJacobian_eq_zero`,
  `charpoly_staticPiJacobian`, `staticPiTransversePoly`,
  `charpoly_staticPiJacobian_eq_X_mul_transverse`: exact characteristic polynomial
  $\chi_{M_{s\pi}}(X) = X(X+J)^{N-1}(X+K)^N$ and zero-mode factorization.
- `staticPiTransversePoly_roots_neg_iff`, `staticPiJacobian_stable_iff`: linear stability
  characterization $0 < J \land 0 < K$.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.B.1
  (`Stability of the static \pi state`, lines 236–255).

## Source clarificatory notes

- Line 236 states that $\mathbf{A}_1$ has eigenvalues $0$ and $1$ with multiplicities $1$ and
  $N - 1$; in fact $\mathbf{A}_1 = \frac{1}{N}\mathbf{1}\mathbf{1}^T + I$ has eigenvalues $2$
  (multiplicity $1$) and $1$ (multiplicity $N - 1$), and $\det \mathbf{A}_1 = 2 \ne 0$
  (`charpoly_matA1`, `det_matA1`, `eval_zero_charpoly_matA1_ne_zero`).
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators

/-! ### Spectra and Determinants of $\mathbf{A}_0$ and $\mathbf{A}_1$ -/

/-- Exact matrix identity $\mathbf{A}_0 - \mathbf{A}_1 = -2 I$ (line 243). -/
theorem matA0_sub_matA1 (N : ℕ) :
    matA0 N - matA1 N = -(2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  simp only [Matrix.sub_apply, matA0_apply, matA1_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> ring

private lemma smul_matA0_eq_vecMulVec_sub_scalar (N : ℕ) (c : ℝ) :
    c • matA0 N =
      Matrix.vecMulVec (fun _ : Fin N => c / (N : ℝ)) (fun _ : Fin N => (1 : ℝ)) -
        Matrix.scalar (Fin N) c := by
  ext i j
  simp only [Matrix.smul_apply, matA0_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, mul_one]
  split_ifs <;> ring

private lemma smul_matA1_eq_vecMulVec_sub_scalar (N : ℕ) (c : ℝ) :
    c • matA1 N =
      Matrix.vecMulVec (fun _ : Fin N => c / (N : ℝ)) (fun _ : Fin N => (1 : ℝ)) -
        Matrix.scalar (Fin N) (-c) := by
  ext i j
  simp only [Matrix.smul_apply, matA1_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, mul_one]
  split_ifs <;> ring

private lemma charpoly_smul_matA0 {N : ℕ} (hN : 0 < N) (c : ℝ) :
    (c • matA0 N).charpoly = Polynomial.X * (Polynomial.X + Polynomial.C c) ^ (N - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [smul_matA0_eq_vecMulVec_sub_scalar, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec]
  have hdot : (fun _ : Fin N => c / (N : ℝ)) ⬝ᵥ (fun _ : Fin N => (1 : ℝ)) = c := by
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hcard : N = (N - 1) + 1 := by omega
  rw [hdot]
  conv_lhs => rw [hcard]
  simp only [Fintype.card_fin, Polynomial.smul_eq_C_mul, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp, Nat.add_sub_cancel]
  rw [pow_succ']
  ring

/-- Characteristic polynomial of $\mathbf{A}_0$ for $N > 0$:
$\chi_{\mathbf{A}_0}(X) = X (X + 1)^{N - 1}$ (eigenvalues $0$ with multiplicity $1$ and $-1$ with
multiplicity $N - 1$, line 236). -/
theorem charpoly_matA0 {N : ℕ} (hN : 0 < N) :
    (matA0 N).charpoly = Polynomial.X * (Polynomial.X + 1) ^ (N - 1) := by
  simpa using charpoly_smul_matA0 hN 1

/-- Characteristic polynomial of $\mathbf{A}_1$ for $N > 0$:
$\chi_{\mathbf{A}_1}(X) = (X - 2) (X - 1)^{N - 1}$ (eigenvalues $2$ with multiplicity $1$ and $1$
with multiplicity $N - 1$). -/
theorem charpoly_matA1 {N : ℕ} (hN : 0 < N) :
    (matA1 N).charpoly = (Polynomial.X - 2) * (Polynomial.X - 1) ^ (N - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : (1 : ℝ) • matA1 N = matA1 N := one_smul ℝ _
  rw [← h1, smul_matA1_eq_vecMulVec_sub_scalar, Matrix.charpoly_sub_scalar,
    Matrix.charpoly_vecMulVec]
  have hdot : (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) ⬝ᵥ (fun _ : Fin N => (1 : ℝ)) = 1 := by
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hcard : N = (N - 1) + 1 := by omega
  rw [hdot]
  conv_lhs => rw [hcard]
  simp only [Fintype.card_fin, Polynomial.smul_eq_C_mul, one_mul, Polynomial.sub_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_neg, Polynomial.C_1, Nat.add_sub_cancel]
  rw [pow_succ']
  ring

private lemma scalar_zero_sub_eq_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.scalar (Fin N) 0 - M = -M := by
  ext i j
  simp [Matrix.scalar_apply]

/-- Determinant of $\mathbf{A}_0$ vanishes for $N > 0$. -/
theorem det_matA0 {N : ℕ} (hN : 0 < N) : (matA0 N).det = 0 := by
  have hev := Matrix.eval_charpoly (matA0 N) 0
  rw [charpoly_matA0 hN, scalar_zero_sub_eq_neg, Matrix.det_neg, Fintype.card_fin] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
  have hpow : ((-1 : ℝ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  exact mul_eq_zero.mp hev.symm |>.resolve_left hpow

/-- Determinant of $\mathbf{A}_1$ equals $2$ for all $N > 0$. -/
theorem det_matA1 {N : ℕ} (hN : 0 < N) : (matA1 N).det = 2 := by
  have hev := Matrix.eval_charpoly (matA1 N) 0
  rw [charpoly_matA1 hN, scalar_zero_sub_eq_neg, Matrix.det_neg, Fintype.card_fin] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_one, zero_sub] at hev
  have hpowN : (-1 : ℝ) ^ N = -((-1 : ℝ) ^ (N - 1)) := by
    have hN1 : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN1, pow_succ]
    ring
  have hmul : (-1 : ℝ) ^ N * (matA1 N).det = (-1 : ℝ) ^ N * 2 := by
    rw [← hev, hpowN]
    ring
  exact mul_left_cancel₀ (pow_ne_zero N (by norm_num)) hmul

/-- Counterexample to line 236 (which states that $\mathbf{A}_1$ has eigenvalues $0$ and $1$):
for all $N > 0$, $0$ is not a root of $\chi_{\mathbf{A}_1}$, whereas $2$ is a root. -/
theorem eval_zero_charpoly_matA1_ne_zero {N : ℕ} (hN : 0 < N) :
    Polynomial.eval 0 (matA1 N).charpoly ≠ 0 := by
  rw [charpoly_matA1 hN]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_one, zero_sub]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

/-! ### Block Matrix Factorization and Stability of $M_{s\pi}$ -/

/-- Symmetric $2 \times 2$ block determinant identity (lines 237–241):
$\det \begin{pmatrix} C & D \\ D & C \end{pmatrix} = \det(C + D)\det(C - D)$ over any
commutative ring. -/
theorem det_fromBlocks_symm {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (C D : Matrix n n R) :
    (Matrix.fromBlocks C D D C).det = (C + D).det * (C - D).det := by
  let L : Matrix (n ⊕ n) (n ⊕ n) R := Matrix.fromBlocks 1 0 (-1) 1
  let U : Matrix (n ⊕ n) (n ⊕ n) R := Matrix.fromBlocks 1 0 1 1
  have hmul : L * Matrix.fromBlocks C D D C * U = Matrix.fromBlocks (C + D) D 0 (C - D) := by
    dsimp [L, U]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg, add_comm]
  have hL : L.det = 1 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hU : U.det = 1 := by
    dsimp [U]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁] at hdet
  exact hdet

/-- Symmetric $2 \times 2$ block characteristic polynomial identity over any commutative ring:
$\chi_{\begin{pmatrix} C & D \\ D & C \end{pmatrix}} = \chi_{C+D} \cdot \chi_{C-D}$. -/
theorem charpoly_fromBlocks_symm {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (C D : Matrix n n R) :
    (Matrix.fromBlocks C D D C).charpoly = (C + D).charpoly * (C - D).charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks, det_fromBlocks_symm]
  have hadd : Matrix.charmatrix C + -D.map Polynomial.C = Matrix.charmatrix (C + D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.charmatrix_apply, Matrix.map_apply,
      map_add]
    ring
  have hsub : Matrix.charmatrix C - -D.map Polynomial.C = Matrix.charmatrix (C - D) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.charmatrix_apply, Matrix.map_apply,
      map_sub]
    ring
  rw [hadd, hsub]
  rfl

private lemma staticPi_blocks_add (N : ℕ) (J K : ℝ) :
    staticPiBlockDiag N J K 0 0 + staticPiBlockOff N J K 0 0 = J • matA0 N := by
  ext i j
  simp only [Matrix.add_apply, staticPiBlockDiag_apply, staticPiBlockOff_apply, sub_self,
    Real.cos_zero, mul_one, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma staticPi_blocks_sub (N : ℕ) (J K : ℝ) :
    staticPiBlockDiag N J K 0 0 - staticPiBlockOff N J K 0 0 =
      (-K) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  simp only [Matrix.sub_apply, staticPiBlockDiag_apply, staticPiBlockOff_apply, sub_self,
    Real.cos_zero, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, matA0_apply,
    matA1_apply]
  split_ifs <;> ring

/-- Exact block determinant factorization of $M_{s\pi}$ (line 243):
$\det(M_{s\pi}) = \det(J\mathbf{A}_0)\det(-K I)$. -/
theorem det_staticPiJacobian_factor (N : ℕ) (J K : ℝ) :
    (staticPiJacobian N J K).det =
      (J • matA0 N).det * ((-K) • (1 : Matrix (Fin N) (Fin N) ℝ)).det := by
  rw [staticPiJacobian_eq_fromBlocks, det_fromBlocks_symm, staticPi_blocks_add,
    staticPi_blocks_sub]

/-- For $N > 0$, $\det(M_{s\pi}) = 0$ due to the rotational symmetry zero mode. -/
theorem det_staticPiJacobian_eq_zero {N : ℕ} (hN : 0 < N) (J K : ℝ) :
    (staticPiJacobian N J K).det = 0 := by
  rw [det_staticPiJacobian_factor, Matrix.det_smul, Fintype.card_fin, det_matA0 hN, mul_zero,
    zero_mul]

/-- Exact characteristic polynomial of $M_{s\pi}$ for all $N > 0$ (lines 246–253):
$\chi_{M_{s\pi}}(X) = X (X + J)^{N - 1} (X + K)^N$. -/
theorem charpoly_staticPiJacobian {N : ℕ} (hN : 0 < N) (J K : ℝ) :
    (staticPiJacobian N J K).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C J) ^ (N - 1) *
        (Polynomial.X + Polynomial.C K) ^ N := by
  rw [staticPiJacobian_eq_fromBlocks, charpoly_fromBlocks_symm, staticPi_blocks_add,
    staticPi_blocks_sub, charpoly_smul_matA0 hN J]
  have hdiag : (-K) • (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal (fun _ : Fin N => -K) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.charpoly_diagonal]
  simp only [Polynomial.C_neg, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Transverse factor $(X + J)^{N-1} (X + K)^N$ of $\chi_{M_{s\pi}}$ obtained by factoring out
the single rotational-symmetry zero mode $X$. -/
noncomputable def staticPiTransversePoly (N : ℕ) (J K : ℝ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C J) ^ (N - 1) * (Polynomial.X + Polynomial.C K) ^ N

@[simp]
lemma staticPiTransversePoly_eval (N : ℕ) (J K lam : ℝ) :
    (staticPiTransversePoly N J K).eval lam = (lam + J) ^ (N - 1) * (lam + K) ^ N := by
  simp [staticPiTransversePoly]

/-- Factorization of $\chi_{M_{s\pi}}$ into the zero mode $X$ and the transverse polynomial. -/
theorem charpoly_staticPiJacobian_eq_X_mul_transverse {N : ℕ} (hN : 0 < N) (J K : ℝ) :
    (staticPiJacobian N J K).charpoly = Polynomial.X * staticPiTransversePoly N J K := by
  rw [charpoly_staticPiJacobian hN, staticPiTransversePoly, mul_assoc]

/-- Transverse linear stability characterization (line 254): for $N \ge 2$, every root of the
transverse factor $(X + J)^{N - 1}(X + K)^N$ is strictly negative iff $J > 0 \land K > 0$. -/
theorem staticPiTransversePoly_roots_neg_iff {N : ℕ} (hN : 2 ≤ N) (J K : ℝ) :
    (∀ lam : ℝ, (staticPiTransversePoly N J K).IsRoot lam → lam < 0) ↔ 0 < J ∧ 0 < K := by
  have hN1 : 0 < N - 1 := by omega
  have hN0 : 0 < N := by omega
  constructor
  · intro hroots
    have hJroot : (staticPiTransversePoly N J K).IsRoot (-J) := by
      rw [Polynomial.IsRoot, staticPiTransversePoly_eval]
      simp [zero_pow hN1.ne']
    have hKroot : (staticPiTransversePoly N J K).IsRoot (-K) := by
      rw [Polynomial.IsRoot, staticPiTransversePoly_eval]
      simp [zero_pow hN0.ne']
    have hJneg : -J < 0 := hroots (-J) hJroot
    have hKneg : -K < 0 := hroots (-K) hKroot
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hJ, hK⟩ lam hlam
    rw [Polynomial.IsRoot, staticPiTransversePoly_eval] at hlam
    rcases mul_eq_zero.mp hlam with h1 | h2
    · have hadd : lam + J = 0 := eq_zero_of_pow_eq_zero h1
      linarith
    · have hadd : lam + K = 0 := eq_zero_of_pow_eq_zero h2
      linarith

/-- Full eigenvalue stability characterization of $M_{s\pi}$ (line 254): for $N \ge 2$, zero is a
simple eigenvalue (`rootMultiplicity 0 = 1`) and every nonzero eigenvalue is strictly negative iff
$J > 0 \land K > 0$. -/
theorem staticPiJacobian_stable_iff {N : ℕ} (hN : 2 ≤ N) (J K : ℝ) :
    (Polynomial.rootMultiplicity 0 (staticPiJacobian N J K).charpoly = 1 ∧
      ∀ lam : ℝ, (staticPiJacobian N J K).charpoly.IsRoot lam → lam ≠ 0 → lam < 0) ↔
      0 < J ∧ 0 < K := by
  have hN0 : 0 < N := by omega
  have hN1 : 0 < N - 1 := by omega
  rw [charpoly_staticPiJacobian_eq_X_mul_transverse hN0]
  constructor
  · rintro ⟨hmult, hneg⟩
    have hJ0 : J ≠ 0 := by
      intro hJ
      have hdiv : (Polynomial.X : Polynomial ℝ) ^ 2 ∣
          Polynomial.X * staticPiTransversePoly N J K := by
        rw [staticPiTransversePoly, hJ, Polynomial.C_0, add_zero]
        have hX : (Polynomial.X : Polynomial ℝ) ∣ (Polynomial.X : Polynomial ℝ) ^ (N - 1) :=
          dvd_pow_self (Polynomial.X : Polynomial ℝ) hN1.ne'
        rw [sq]
        exact mul_dvd_mul_left Polynomial.X (dvd_mul_of_dvd_left hX _)
      have hne : (Polynomial.X * staticPiTransversePoly N J K) ≠ 0 := by
        rw [staticPiTransversePoly]
        exact mul_ne_zero Polynomial.X_ne_zero
          (mul_ne_zero (pow_ne_zero _ (Polynomial.X_add_C_ne_zero J))
            (pow_ne_zero _ (Polynomial.X_add_C_ne_zero K)))
      have hle : 2 ≤ Polynomial.rootMultiplicity 0
          (Polynomial.X * staticPiTransversePoly N J K) := by
        rw [Polynomial.le_rootMultiplicity_iff hne]
        simpa using hdiv
      omega
    have hK0 : K ≠ 0 := by
      intro hK
      have hdiv : (Polynomial.X : Polynomial ℝ) ^ 2 ∣
          Polynomial.X * staticPiTransversePoly N J K := by
        rw [staticPiTransversePoly, hK, Polynomial.C_0, add_zero]
        have hX : (Polynomial.X : Polynomial ℝ) ∣ (Polynomial.X : Polynomial ℝ) ^ N :=
          dvd_pow_self (Polynomial.X : Polynomial ℝ) hN0.ne'
        rw [sq]
        exact mul_dvd_mul_left Polynomial.X (dvd_mul_of_dvd_right hX _)
      have hne : (Polynomial.X * staticPiTransversePoly N J K) ≠ 0 := by
        rw [staticPiTransversePoly]
        exact mul_ne_zero Polynomial.X_ne_zero
          (mul_ne_zero (pow_ne_zero _ (Polynomial.X_add_C_ne_zero J))
            (pow_ne_zero _ (Polynomial.X_add_C_ne_zero K)))
      have hle : 2 ≤ Polynomial.rootMultiplicity 0
          (Polynomial.X * staticPiTransversePoly N J K) := by
        rw [Polynomial.le_rootMultiplicity_iff hne]
        simpa using hdiv
      omega
    have hJroot : (Polynomial.X * staticPiTransversePoly N J K).IsRoot (-J) := by
      simp [Polynomial.IsRoot, zero_pow hN1.ne']
    have hKroot : (Polynomial.X * staticPiTransversePoly N J K).IsRoot (-K) := by
      simp [Polynomial.IsRoot, zero_pow hN0.ne']
    have hJneg : -J < 0 := hneg (-J) hJroot (neg_ne_zero.mpr hJ0)
    have hKneg : -K < 0 := hneg (-K) hKroot (neg_ne_zero.mpr hK0)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hJ, hK⟩
    have hT0 : (staticPiTransversePoly N J K).eval 0 ≠ 0 := by
      rw [staticPiTransversePoly_eval, zero_add, zero_add]
      exact mul_ne_zero (pow_ne_zero _ hJ.ne') (pow_ne_zero _ hK.ne')
    have hX : Polynomial.rootMultiplicity 0 (Polynomial.X : Polynomial ℝ) = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
    have hTmult : Polynomial.rootMultiplicity 0 (staticPiTransversePoly N J K) = 0 :=
      Polynomial.rootMultiplicity_eq_zero hT0
    have hne : (Polynomial.X * staticPiTransversePoly N J K) ≠ 0 := by
      rw [staticPiTransversePoly]
      exact mul_ne_zero Polynomial.X_ne_zero
        (mul_ne_zero (pow_ne_zero _ (Polynomial.X_add_C_ne_zero J))
          (pow_ne_zero _ (Polynomial.X_add_C_ne_zero K)))
    refine ⟨?_, ?_⟩
    · rw [Polynomial.rootMultiplicity_mul hne, hX, hTmult, add_zero]
    · intro lam hlam hlam0
      rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X] at hlam
      have hT : (staticPiTransversePoly N J K).IsRoot lam :=
        (mul_eq_zero.mp hlam).resolve_left hlam0
      exact (staticPiTransversePoly_roots_neg_iff hN J K).mpr ⟨hJ, hK⟩ lam hT

end Papers.arxiv_2504_14912
