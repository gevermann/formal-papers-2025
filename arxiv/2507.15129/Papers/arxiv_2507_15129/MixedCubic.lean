module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2507_15129.LogLowerBound
public import Papers.arxiv_2507_15129.Triangularization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Mixed Cubic Polynomial $(x + 1)^2 (x - 1)$ and Rank-3 Conjugation Formulae

This module formalizes Section 2 and Appendix A of Igor Rivin, *Counting Matrices in
$\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial: Preliminary Upper
Bounds* (`arXiv:2507.15129`).

## Main declarations

* `Papers.arxiv_2507_15129.exists_sl3_conj_mixedUpperTri`: proves the upper triangular
  normal-form reduction (`lem:triangular-mixed`) that every $A \in \mathrm{SL}_3(\mathbb{Z})$ with
  characteristic polynomial $(x + 1)^2 (x - 1)$ is integrally conjugate to $T(a, b, c)$, and
  `Papers.arxiv_2507_15129.isQDiagonalizable_of_conj_mixedUpperTri_iff` proves that $A$ is
  diagonalizable over $\mathbb{Q}$ if and only if $a = 0$.
* `Papers.arxiv_2507_15129.upperUnipotent3_conj_mixedUpperTri` and
  `Papers.arxiv_2507_15129.lowerUnipotent3_conj_mixedUpperTri_apply`: prove the explicit rank-3
  conjugation identities of Appendix A (`app:conjugation`).
* `Papers.arxiv_2507_15129.not_literal_appendix_lower_conj_upperTriangular`,
  `Papers.arxiv_2507_15129.not_literal_lem_poly_mixed`, and
  `Papers.arxiv_2507_15129.not_literal_appendix_totalDegree_le_three`: refute the upper-triangular
  display typo in Appendix A and the total-degree $\le 2$ / $\le 3$ claims in `lem:poly-mixed` and
  Appendix A, paired with the sharp degree-4 bound
  `Papers.arxiv_2507_15129.repaired_lem_poly_mixed`.
* `Papers.arxiv_2507_15129.not_literal_lem_height_ineq_mixed` and
  `Papers.arxiv_2507_15129.repaired_lem_height_ineq_mixed`: refute the literal parameter bounds in
  `lem:height-ineq-mixed` and prove the exact entrywise height inequalities.
* `Papers.arxiv_2507_15129.mixed_count_lower_bound_log`,
  `Papers.arxiv_2507_15129.not_literal_prop_mixed_bound`, and
  `Papers.arxiv_2507_15129.not_literal_thm_main_mixed`: prove
  $N_{(x+1)^2(x-1)}(H) \ge \frac{1}{48} H^3 \log H$ for $H \ge 3$ and refute the $O(H^3)$ upper
  bound of `prop:mixed-bound` and `thm:main`.

## Source correspondence

* `main.tex` lines 105--227 (`lem:triangular-mixed`,
  `lem:poly-mixed`, `lem:height-ineq-mixed`, `prop:mixed-bound`).
* `main.tex` lines 452--511 (`app:conjugation`).

## Formalization Notes

See `README.md#formalization-notes` for full details on `lem:poly-mixed`,
`lem:height-ineq-mixed`, `prop:mixed-bound`, and the display typo in Appendix A.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial Filter Asymptotics

/-! ### Upper triangular reduction and $\mathbb{Q}$-diagonalizability (`lem:triangular-mixed`) -/

/-- Every $A \in \mathrm{SL}_3(\mathbb{Z})$ with characteristic polynomial $(x + 1)^2 (x - 1)$ is
conjugate in $\mathrm{SL}_3(\mathbb{Z})$ to $T(a, b, c)$ for some $a, b, c \in \mathbb{Z}$. -/
theorem exists_sl3_conj_mixedUpperTri (A : SpecialLinearGroup (Fin 3) ℤ)
    (hchar : (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = mixedPoly) :
    ∃ a b c : ℤ, IsIntegrallyConjugate A (mixedUpperTri a b c) := by
  let μ : Fin 3 → ℤ := ![-1, -1, 1]
  have hprod : (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = ∏ i : Fin 3, (X - C (μ i)) := by
    rw [hchar, mixedPoly_def, Fin.prod_univ_three]
    dsimp [μ]
    simp only [map_neg, map_one, sub_neg_eq_add]
    ring
  obtain ⟨P, htri, hdiag⟩ := exists_sl_conj_upperTriangular_of_charpoly_prod A μ hprod
  let U : Matrix (Fin 3) (Fin 3) ℤ := ((P * A * P⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ)
  refine ⟨U 0 1, U 0 2, U 1 2, isIntegrallyConjugate_iff.mpr ⟨P, ?_⟩⟩
  apply Subtype.ext
  rw [coe_mixedUpperTri]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [μ] using hdiag 0
  · simp [U]
  · simp [U]
  · simpa using htri (by decide : (0 : Fin 3) < 1)
  · simpa [μ] using hdiag 1
  · simp [U]
  · simpa using htri (by decide : (0 : Fin 3) < 2)
  · simpa using htri (by decide : (1 : Fin 3) < 2)
  · simpa [μ] using hdiag 2

private def qDiagConjMat (b c : ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => -(b : ℚ) / 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => -(c : ℚ) / 2
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

private def qDiagConjInvMat (b c : ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => (b : ℚ) / 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => (c : ℚ) / 2
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

private def qDiagConjGL (b c : ℤ) : GeneralLinearGroup (Fin 3) ℚ where
  val := qDiagConjMat b c
  inv := qDiagConjInvMat b c
  val_inv := by
    refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]

/-- The upper triangular matrix $T(a, b, c)$ is diagonalizable over $\mathbb{Q}$ if and only if
$a = 0$. -/
theorem isQDiagonalizable_mixedUpperTriMat_iff (a b c : ℤ) :
    IsQDiagonalizable (mixedUpperTriMat a b c) ↔ a = 0 := by
  constructor
  · rw [isQDiagonalizable_iff]
    rintro ⟨P, hDiag⟩
    let T_Q : Matrix (Fin 3) (Fin 3) ℚ := (mixedUpperTriMat a b c).map (Int.castRingHom ℚ)
    let D : Matrix (Fin 3) (Fin 3) ℚ := P.val * T_Q * P⁻¹.val
    have hD_tri : D.IsUpperTriangular := by
      intro i j hij
      exact hDiag (ne_of_gt hij)
    have hD_char : D.charpoly = (X + 1) ^ 2 * (X - 1) := by
      have hconj : D.charpoly = T_Q.charpoly := by
        dsimp [D]
        rw [Matrix.charpoly_mul_comm, ← mul_assoc]
        have hPinv : P⁻¹.val * P.val = 1 := Units.inv_mul P
        rw [hPinv, one_mul]
      have hmap :
          T_Q.charpoly =
            Polynomial.map (Int.castRingHom ℚ) (mixedUpperTriMat a b c).charpoly :=
        Matrix.charpoly_map (mixedUpperTriMat a b c) (Int.castRingHom ℚ)
      rw [hconj, hmap, charpoly_mixedUpperTriMat, mixedPoly_def]
      simp
    have hD_diag_sq : ∀ i : Fin 3, (D i i + 1) * (D i i - 1) = 0 := by
      intro i
      have heval0 : D.charpoly.eval (D i i) = 0 := by
        rw [Matrix.charpoly_of_isUpperTriangular D hD_tri, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp
      rw [hD_char] at heval0
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at heval0
      rcases mul_eq_zero.mp heval0 with hsq | hsub
      · have hplus : D i i + 1 = 0 := eq_zero_of_pow_eq_zero hsq
        rw [hplus, zero_mul]
      · rw [hsub, mul_zero]
    have hD_ann : (D + 1) * (D - 1) = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simpa using hD_diag_sq i
        · have hne : D i j = 0 := hDiag hij
          simp [Matrix.one_apply_ne hij, hne]
      · intro k _ hki
        have hne : D i k = 0 := hDiag hki.symm
        simp [Matrix.one_apply_ne hki.symm, hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i))
    have hT_ann : (T_Q + 1) * (T_Q - 1) = 0 := by
      have hP1 : P⁻¹.val * P.val = 1 := Units.inv_mul P
      have hP2 : P.val * P⁻¹.val = 1 := Units.mul_inv P
      have hT_from_D : T_Q = P⁻¹.val * D * P.val := by
        dsimp [D]
        have h2 : P⁻¹.val * (P.val * T_Q * P⁻¹.val) * P.val =
            (P⁻¹.val * P.val) * T_Q * (P⁻¹.val * P.val) := by
          simp [mul_assoc]
        rw [h2, hP1, one_mul, mul_one]
      have h1 : T_Q + 1 = P⁻¹.val * (D + 1) * P.val := by
        rw [hT_from_D, mul_add, add_mul, mul_one, hP1]
      have h2 : T_Q - 1 = P⁻¹.val * (D - 1) * P.val := by
        rw [hT_from_D, mul_sub, sub_mul, mul_one, hP1]
      have hprod :
          (P⁻¹.val * (D + 1) * P.val) * (P⁻¹.val * (D - 1) * P.val) =
            P⁻¹.val * ((D + 1) * (P.val * P⁻¹.val) * (D - 1)) * P.val := by
        simp [mul_assoc]
      rw [h1, h2, hprod, hP2, mul_one, hD_ann, mul_zero, zero_mul]
    have h01 : ((T_Q + 1) * (T_Q - 1)) 0 1 = -2 * (a : ℚ) := by
      simp [T_Q, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    rw [hT_ann] at h01
    have haQ : (a : ℚ) = 0 := by
      change (0 : ℚ) = -2 * (a : ℚ) at h01
      linarith
    exact_mod_cast haQ
  · rintro rfl
    rw [isQDiagonalizable_iff]
    refine ⟨qDiagConjGL b c, ?_⟩
    have hEq :
        (qDiagConjGL b c).val * (mixedUpperTriMat 0 b c).map (Int.castRingHom ℚ) *
            (qDiagConjGL b c)⁻¹.val =
          Matrix.diagonal ![-1, -1, 1] := by
      change qDiagConjMat b c * (mixedUpperTriMat 0 b c).map (Int.castRingHom ℚ) *
          qDiagConjInvMat b c = Matrix.diagonal ![-1, -1, 1]
      refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [qDiagConjMat, qDiagConjInvMat, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hEq]
    exact Matrix.isDiag_diagonal _

/-- Invariance of `IsQDiagonalizable` under $\mathrm{SL}_n(\mathbb{Z})$-conjugation, giving the
full characterization in `lem:triangular-mixed`: if $A$ is integrally conjugate to $T(a, b, c)$,
then $A$ is diagonalizable over $\mathbb{Q}$ if and only if $a = 0$. -/
theorem isQDiagonalizable_of_conj_mixedUpperTri_iff (A : SpecialLinearGroup (Fin 3) ℤ)
    {a b c : ℤ} (hconj : IsIntegrallyConjugate A (mixedUpperTri a b c)) :
    IsQDiagonalizable (A : Matrix (Fin 3) (Fin 3) ℤ) ↔ a = 0 := by
  rw [← isQDiagonalizable_mixedUpperTriMat_iff a b c]
  rcases isIntegrallyConjugate_iff.mp hconj with ⟨P, hP⟩
  let Q : GeneralLinearGroup (Fin 3) ℚ :=
    { val := P.val.map (Int.castRingHom ℚ)
      inv := (P⁻¹).val.map (Int.castRingHom ℚ)
      val_inv := by
        rw [← Matrix.map_mul]
        have hmul : P.val * (P⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P)
        rw [hmul]
        simp
      inv_val := by
        rw [← Matrix.map_mul]
        have hmul : (P⁻¹).val * P.val = 1 := congrArg Subtype.val (inv_mul_cancel P)
        rw [hmul]
        simp }
  have hQ_conj :
      Q.val * (A : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ) * Q⁻¹.val =
        (mixedUpperTriMat a b c).map (Int.castRingHom ℚ) := by
    change (P.val.map (Int.castRingHom ℚ)) * (A.val.map (Int.castRingHom ℚ)) *
        ((P⁻¹).val.map (Int.castRingHom ℚ)) =
      (mixedUpperTriMat a b c).map (Int.castRingHom ℚ)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    have hZ : P.val * A.val * (P⁻¹).val = mixedUpperTriMat a b c := by
      have := congrArg Subtype.val hP
      simpa only [SpecialLinearGroup.coe_mul, coe_mixedUpperTri] using this
    rw [hZ]
  rw [isQDiagonalizable_iff, isQDiagonalizable_iff]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R * Q⁻¹, ?_⟩
    have hmul :
        (R * Q⁻¹).val * (mixedUpperTriMat a b c).map (Int.castRingHom ℚ) * (R * Q⁻¹)⁻¹.val =
          R.val * (A : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ) * R⁻¹.val := by
      rw [← hQ_conj]
      have hinv : (R * Q⁻¹)⁻¹ = Q * R⁻¹ := by
        rw [_root_.mul_inv_rev, inv_inv]
      rw [hinv]
      have h1 : Q⁻¹.val * Q.val = 1 := Units.inv_mul Q
      calc
        (R.val * Q⁻¹.val) * (Q.val * (A.val.map (Int.castRingHom ℚ)) * Q⁻¹.val) *
            (Q.val * R⁻¹.val)
            = R.val * ((Q⁻¹.val * Q.val) * (A.val.map (Int.castRingHom ℚ)) *
                (Q⁻¹.val * Q.val)) * R⁻¹.val := by
              simp only [mul_assoc]
        _ = R.val * (A.val.map (Int.castRingHom ℚ)) * R⁻¹.val := by
              rw [h1, one_mul, mul_one]
    rw [hmul]
    exact hR
  · rintro ⟨R, hR⟩
    refine ⟨R * Q, ?_⟩
    have hmul :
        (R * Q).val * (A : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ) * (R * Q)⁻¹.val =
          R.val * (mixedUpperTriMat a b c).map (Int.castRingHom ℚ) * R⁻¹.val := by
      have hinv : (R * Q)⁻¹ = Q⁻¹ * R⁻¹ := _root_.mul_inv_rev R Q
      rw [hinv]
      calc
        (R.val * Q.val) * (A.val.map (Int.castRingHom ℚ)) * (Q⁻¹.val * R⁻¹.val)
            = R.val * (Q.val * (A.val.map (Int.castRingHom ℚ)) * Q⁻¹.val) * R⁻¹.val := by
              simp only [mul_assoc]
        _ = R.val * (mixedUpperTriMat a b c).map (Int.castRingHom ℚ) * R⁻¹.val := by
              rw [hQ_conj]
    rw [hmul]
    exact hR

/-! ### Appendix A conjugation identities and Lemma 2.2 (`lem:poly-mixed`) -/

/-- Explicit upper-unipotent conjugation formula (`main.tex` line 462):
$U(x, y, z) T(a, b, c) U(x, y, z)^{-1} = T(a, b + cx - az + 2y, c + 2z)$. -/
theorem upperUnipotent3_conj_mixedUpperTri (a b c x y z : ℤ) :
    unipotentUpperTri x y z * mixedUpperTri a b c * (unipotentUpperTri x y z)⁻¹ =
      mixedUpperTri a (b + c * x - a * z + 2 * y) (c + 2 * z) := by
  rw [inv_unipotentUpperTri]
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, coe_unipotentUpperTri, coe_mixedUpperTri]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring
  · simp only [mixedUpperTriMat_apply, unipotentUpperTriMat_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    ring

/-- Explicit 9-entry matrix of $L(u, v, w) T(a, b, c) L(u, v, w)^{-1}$ matching Appendix A
(`main.tex` lines 497--505). -/
def mixedLowerConjExplicit (a b c u v w : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1 - a * u + b * (u * w - v)
    | 0, 1 => a - b * w
    | 0, 2 => b
    | 1, 0 => -a * u ^ 2 + (b * u + c) * (u * w - v)
    | 1, 1 => -1 + a * u - w * (b * u + c)
    | 1, 2 => b * u + c
    | 2, 0 => -a * u * v + u * w - v + (u * w - v) * (b * v + c * w + 1)
    | 2, 1 => a * v - w * (b * v + c * w + 2)
    | 2, 2 => 1 + b * v + c * w

/-- Exact identity $L(u, v, w) T(a, b, c) L(u, v, w)^{-1} = \mathrm{mixedLowerConjExplicit}$
from Appendix A (`main.tex` lines 488--506). -/
theorem lowerUnipotent3_conj_mixedUpperTri_apply (a b c u v w : ℤ) :
    ((lowerUnipotent3 u v w * mixedUpperTri a b c * (lowerUnipotent3 u v w)⁻¹ :
      SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      mixedLowerConjExplicit a b c u v w := by
  rw [inv_lowerUnipotent3]
  simp only [SpecialLinearGroup.coe_mul, coe_lowerUnipotent3, coe_mixedUpperTri]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [mixedLowerConjExplicit, Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- Refutation of the display typo in Appendix A (`main.tex` lines 465--470) asserting that
$L(u, v, w) A(a, b, c) L(u, v, w)^{-1}$ remains upper triangular. -/
theorem not_literal_appendix_lower_conj_upperTriangular :
    ¬ ∀ a b c u v w : ℤ,
        (((lowerUnipotent3 u v w * mixedUpperTri a b c * (lowerUnipotent3 u v w)⁻¹ :
          SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)).IsUpperTriangular := by
  intro h
  have htri := h 1 0 0 1 0 0
  have h10 :
      (((lowerUnipotent3 1 0 0 * mixedUpperTri 1 0 0 * (lowerUnipotent3 1 0 0)⁻¹ :
        SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)) 1 0 = 0 :=
    htri (by decide : (0 : Fin 3) < 1)
  rw [lowerUnipotent3_conj_mixedUpperTri_apply] at h10
  dsimp [mixedLowerConjExplicit] at h10
  omega

private noncomputable def mixedLmv : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => MvPolynomial.X 3 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => MvPolynomial.X 4 | 2, 1 => MvPolynomial.X 5 | 2, 2 => 1

private noncomputable def mixedTmv : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1 | 0, 1 => MvPolynomial.X 0 | 0, 2 => MvPolynomial.X 1
    | 1, 0 => 0 | 1, 1 => -1 | 1, 2 => MvPolynomial.X 2
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

private noncomputable def mixedLimv : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => -MvPolynomial.X 3 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4
    | 2, 1 => -MvPolynomial.X 5 | 2, 2 => 1

/-- Generic $3 \times 3$ matrix of multivariate polynomials in $(a, b, c, u_{21}, u_{31}, u_{32})$
representing $L(u_{21}, u_{31}, u_{32}) T(a, b, c) L(u_{21}, u_{31}, u_{32})^{-1}$ over
`MvPolynomial (Fin 6) ℤ`. -/
noncomputable def mixedConjMvPoly : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 6) ℤ) :=
  mixedLmv * mixedTmv * mixedLimv

/-- Evaluating `mixedConjMvPoly` at $(a, b, c, u_{21}, u_{31}, u_{32})$ yields the exact entries
of $L(u_{21}, u_{31}, u_{32}) T(a, b, c) L(u_{21}, u_{31}, u_{32})^{-1}$. -/
theorem eval_mixedConjMvPoly (a b c u21 u31 u32 : ℤ) (i j : Fin 3) :
    MvPolynomial.eval ![a, b, c, u21, u31, u32] (mixedConjMvPoly i j) =
      (((lowerUnipotent3 u21 u31 u32 * mixedUpperTri a b c *
        (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) i j := by
  rw [inv_lowerUnipotent3]
  simp only [SpecialLinearGroup.coe_mul, coe_lowerUnipotent3, coe_mixedUpperTri]
  unfold mixedConjMvPoly
  simp only [Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 0, 1 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 0, 2 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 1, 0 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 1, 1 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 1, 2 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 2, 0 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 2, 1 => simp [mixedLmv, mixedTmv, mixedLimv]
  | 2, 2 => simp [mixedLmv, mixedTmv, mixedLimv]
  | _ + 3, _ => omega
  | _, _ + 3 => omega

private theorem totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℤ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = (-1 : ℤ) • p := by simp
  rw [h]
  exact MvPolynomial.totalDegree_smul_le (-1 : ℤ) p

private theorem totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (totalDegree_neg_le q))

/-- Explicit polynomial expansion of the $(2, 1)$-entry `mixedConjMvPoly 1 0`. -/
theorem mixedConjMvPoly_one_zero :
    mixedConjMvPoly 1 0 =
      MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 5 -
        MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 -
        MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5 -
        MvPolynomial.X 2 * MvPolynomial.X 4 := by
  unfold mixedConjMvPoly
  simp only [Matrix.mul_apply, Fin.sum_univ_three, mixedLmv, mixedTmv, mixedLimv, Matrix.of_apply]
  ring

/-- Exact total degree of the $(2, 1)$-entry `mixedConjMvPoly 1 0` is $4$. -/
theorem totalDegree_mixedConjMvPoly_one_zero :
    (mixedConjMvPoly 1 0).totalDegree = 4 := by
  let p4 : MvPolynomial (Fin 6) ℤ :=
    MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 5
  let q3 : MvPolynomial (Fin 6) ℤ :=
    -(MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2) -
      MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5 -
      MvPolynomial.X 2 * MvPolynomial.X 4
  have hdecomp : mixedConjMvPoly 1 0 = p4 + q3 := by
    rw [mixedConjMvPoly_one_zero]
    dsimp [p4, q3]
    ring
  have hp4_deg : p4.totalDegree = 4 := by
    let s : Fin 6 →₀ ℕ :=
      Finsupp.single 1 1 + Finsupp.single 3 2 + Finsupp.single 5 1
    have hp4_mon : p4 = MvPolynomial.monomial s (1 : ℤ) := by
      dsimp [p4, s]
      rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
      simp only [MvPolynomial.monomial_mul_monomial, mul_one]
      rw [← Finsupp.single_add]
    rw [hp4_mon, MvPolynomial.totalDegree_monomial s one_ne_zero]
    dsimp [s]
    have hsum1 :
        (Finsupp.single (1 : Fin 6) 1 + Finsupp.single 3 2 + Finsupp.single 5 1).sum
            (fun _ e ↦ e) =
          (Finsupp.single (1 : Fin 6) 1 + Finsupp.single 3 2).sum (fun _ e ↦ e) +
            (Finsupp.single (5 : Fin 6) 1).sum (fun _ e ↦ e) :=
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    have hsum2 :
        (Finsupp.single (1 : Fin 6) 1 + Finsupp.single 3 2).sum (fun _ e ↦ e) =
          (Finsupp.single (1 : Fin 6) 1).sum (fun _ e ↦ e) +
            (Finsupp.single (3 : Fin 6) 2).sum (fun _ e ↦ e) :=
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [hsum1, hsum2, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
  have hXdeg : ∀ k : Fin 6, (MvPolynomial.X k : MvPolynomial (Fin 6) ℤ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X
  have hq3_le : q3.totalDegree ≤ 3 := by
    let Xv : Fin 6 → MvPolynomial (Fin 6) ℤ := MvPolynomial.X
    change (-(Xv 0 * Xv 3 ^ 2) - Xv 1 * Xv 3 * Xv 4 +
      Xv 2 * Xv 3 * Xv 5 - Xv 2 * Xv 4).totalDegree ≤ 3
    have ht1 : (-(Xv 0 * Xv 3 ^ 2)).totalDegree ≤ 3 := by
      refine (totalDegree_neg_le _).trans ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [hXdeg 0, MvPolynomial.totalDegree_X_pow 3 2]
    have ht2 : (Xv 1 * Xv 3 * Xv 4).totalDegree ≤ 3 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h12 : (Xv 1 * Xv 3).totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [hXdeg 1, hXdeg 3]
      rw [hXdeg 4]
      omega
    have ht3 : (Xv 2 * Xv 3 * Xv 5).totalDegree ≤ 3 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h12 : (Xv 2 * Xv 3).totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [hXdeg 2, hXdeg 3]
      rw [hXdeg 5]
      omega
    have ht4 : (Xv 2 * Xv 4).totalDegree ≤ 3 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [hXdeg 2, hXdeg 4]
      omega
    have hs1 : (-(Xv 0 * Xv 3 ^ 2) - Xv 1 * Xv 3 * Xv 4).totalDegree ≤ 3 :=
      (totalDegree_sub_le _ _).trans (max_le ht1 ht2)
    have hs2 :
        ((-(Xv 0 * Xv 3 ^ 2) - Xv 1 * Xv 3 * Xv 4) + Xv 2 * Xv 3 * Xv 5).totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le hs1 ht3)
    exact (totalDegree_sub_le _ _).trans (max_le hs2 ht4)
  rw [hdecomp, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
  · exact hp4_deg
  · omega

/-- Refutation of Lemma 2.2 (`lem:poly-mixed`, `main.tex` lines 127--134): the entries of
$L T(a, b, c) L^{-1}$ do not have total degree at most $2$ in
$(a, b, c, u_{21}, u_{31}, u_{32})$. -/
theorem not_literal_lem_poly_mixed :
    ¬ ∀ i j : Fin 3, (mixedConjMvPoly i j).totalDegree ≤ 2 := by
  intro h
  have h10 := h 1 0
  rw [totalDegree_mixedConjMvPoly_one_zero] at h10
  omega

/-- Refutation of the Appendix A parenthetical claim (`main.tex` line 507) that all entries of
$L A(a, b, c) L^{-1}$ have total degree at most $3$ in the six parameters. -/
theorem not_literal_appendix_totalDegree_le_three :
    ¬ ∀ i j : Fin 3, (mixedConjMvPoly i j).totalDegree ≤ 3 := by
  intro h
  have h10 := h 1 0
  rw [totalDegree_mixedConjMvPoly_one_zero] at h10
  omega

private theorem totalDegree_matrix_mul_le {σ : Type*} {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)) {d₁ d₂ : ℕ}
    (hM : ∀ i j, (M i j).totalDegree ≤ d₁) (hN : ∀ i j, (N i j).totalDegree ≤ d₂) :
    ∀ i j, ((M * N) i j).totalDegree ≤ d₁ + d₂ := by
  intro i j
  rw [Matrix.mul_apply]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro k _
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hM i k) (hN k j))

/-- Repaired Lemma 2.2 (`lem:poly-mixed`): every entry of `mixedConjMvPoly` has total degree at
most $4$ in $(a, b, c, u_{21}, u_{31}, u_{32})$, and $4$ is sharp by
`totalDegree_mixedConjMvPoly_one_zero`. -/
theorem repaired_lem_poly_mixed :
    ∀ i j : Fin 3, (mixedConjMvPoly i j).totalDegree ≤ 4 := by
  unfold mixedConjMvPoly
  have hXdeg : ∀ k : Fin 6, (MvPolynomial.X k : MvPolynomial (Fin 6) ℤ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X
  have hL : ∀ i j : Fin 3, (mixedLmv i j).totalDegree ≤ 1 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => simp [mixedLmv]
    | 0, 1 => simp [mixedLmv]
    | 0, 2 => simp [mixedLmv]
    | 1, 0 => simp [mixedLmv, hXdeg]
    | 1, 1 => simp [mixedLmv]
    | 1, 2 => simp [mixedLmv]
    | 2, 0 => simp [mixedLmv, hXdeg]
    | 2, 1 => simp [mixedLmv, hXdeg]
    | 2, 2 => simp [mixedLmv]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hT : ∀ i j : Fin 3, (mixedTmv i j).totalDegree ≤ 1 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hneg1 : (-1 : MvPolynomial (Fin 6) ℤ).totalDegree = 0 := by
      have hC : (-1 : MvPolynomial (Fin 6) ℤ) = MvPolynomial.C (-1 : ℤ) := by simp
      rw [hC, MvPolynomial.totalDegree_C]
    match i, j with
    | 0, 0 => simp [mixedTmv, hneg1]
    | 0, 1 => simp [mixedTmv, hXdeg]
    | 0, 2 => simp [mixedTmv, hXdeg]
    | 1, 0 => simp [mixedTmv]
    | 1, 1 => simp [mixedTmv, hneg1]
    | 1, 2 => simp [mixedTmv, hXdeg]
    | 2, 0 => simp [mixedTmv]
    | 2, 1 => simp [mixedTmv]
    | 2, 2 => simp [mixedTmv]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hLi : ∀ i j : Fin 3, (mixedLimv i j).totalDegree ≤ 2 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => simp [mixedLimv]
    | 0, 1 => simp [mixedLimv]
    | 0, 2 => simp [mixedLimv]
    | 1, 0 =>
      dsimp [mixedLimv]
      exact (totalDegree_neg_le _).trans (by rw [hXdeg 3]; omega)
    | 1, 1 => simp [mixedLimv]
    | 1, 2 => simp [mixedLimv]
    | 2, 0 =>
      dsimp [mixedLimv]
      refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [hXdeg 3, hXdeg 5]
      · rw [hXdeg 4]
        omega
    | 2, 1 =>
      dsimp [mixedLimv]
      exact (totalDegree_neg_le _).trans (by rw [hXdeg 5]; omega)
    | 2, 2 => simp [mixedLimv]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hLT := totalDegree_matrix_mul_le _ _ hL hT
  exact totalDegree_matrix_mul_le _ _ hLT hLi

/-! ### Height inequalities (`lem:height-ineq-mixed`) -/

/-- Refutation of Lemma 2.3 (`lem:height-ineq-mixed`, `main.tex` lines 142--151): neither
$|a| \le H$ nor the bound $|u_{21}| \le C_2 H / (1 + |a| + |c|)$ holds for all conjugates
$B = L T(a, b, c) L^{-1}$ satisfying $\|B\|_\infty \le H$. -/
theorem not_literal_lem_height_ineq_mixed :
    ¬ ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
        ∀ (a b c u21 u31 u32 : ℤ) (H : ℝ),
          1 ≤ H →
          infHeight (((lowerUnipotent3 u21 u31 u32 * mixedUpperTri a b c *
            (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
              Matrix (Fin 3) (Fin 3) ℤ)) ≤ H →
          |(a : ℝ)| ≤ H ∧
            |(b : ℝ)| ≤ H + C₁ * (|(a : ℝ)| + |(c : ℝ)|) *
              (|(u21 : ℝ)| + |(u31 : ℝ)| + |(u32 : ℝ)|) ∧
            |(c : ℝ)| ≤ H ∧
            |(u21 : ℝ)| ≤ C₂ * (H / (1 + |(a : ℝ)| + |(c : ℝ)|)) ∧
            |(u31 : ℝ)| ≤ C₂ * (H / (1 + |(a : ℝ)| + |(c : ℝ)|)) ∧
            |(u32 : ℝ)| ≤ C₂ * (H / (1 + |(a : ℝ)| + |(c : ℝ)|)) := by
  rintro ⟨_, _, C₂, hC₂_pos, hbound⟩
  let u : ℤ := ⌊C₂⌋ + 1
  have hB :
      (((lowerUnipotent3 u 0 0 * mixedUpperTri 0 0 0 *
        (lowerUnipotent3 u 0 0)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) = mixedUpperTriMat 0 0 0 := by
    rw [lowerUnipotent3_conj_mixedUpperTri_apply]
    refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
    · simp [mixedLowerConjExplicit]
  have hH1 :
      infHeight (((lowerUnipotent3 u 0 0 * mixedUpperTri 0 0 0 *
        (lowerUnipotent3 u 0 0)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) ≤ 1 := by
    rw [hB, infHeight_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 0, 1 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 0, 2 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 1, 0 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 1, 1 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 1, 2 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 2, 0 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 2, 1 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | 2, 2 =>
      simp only [mixedUpperTriMat_apply]
      norm_num
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hu_le := (hbound 0 0 0 u 0 0 1 le_rfl hH1).2.2.2.1
  simp only [Int.cast_zero, abs_zero, add_zero, div_one, mul_one] at hu_le
  have hu_gt : C₂ < (u : ℝ) := by
    dsimp [u]
    push_cast
    exact Int.lt_floor_add_one C₂
  have hu_pos : 0 < (u : ℝ) := hC₂_pos.trans hu_gt
  rw [abs_of_pos hu_pos] at hu_le
  linarith

/-- Explicit counterexample to $|a| \le H$ alone in `lem:height-ineq-mixed`: at
$(a, b, c, u_{21}, u_{31}, u_{32}) = (3, 1, 0, 0, 0, 1)$ and $H = 2$, $\|B\|_\infty = 2 \le H$
while $|a| = 3 > H$. -/
theorem not_literal_mixed_abs_a_le_height :
    ¬ ∀ (a b c u21 u31 u32 : ℤ) (H : ℝ),
        1 ≤ H →
        infHeight (((lowerUnipotent3 u21 u31 u32 * mixedUpperTri a b c *
          (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
            Matrix (Fin 3) (Fin 3) ℤ)) ≤ H →
        |(a : ℝ)| ≤ H := by
  intro h
  have hB_le :
      infHeight (((lowerUnipotent3 0 0 1 * mixedUpperTri 3 1 0 *
        (lowerUnipotent3 0 0 1)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ)) ≤ 2 := by
    rw [lowerUnipotent3_conj_mixedUpperTri_apply, infHeight_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => norm_num [mixedLowerConjExplicit]
    | 0, 1 => norm_num [mixedLowerConjExplicit]
    | 0, 2 => norm_num [mixedLowerConjExplicit]
    | 1, 0 => norm_num [mixedLowerConjExplicit]
    | 1, 1 => norm_num [mixedLowerConjExplicit]
    | 1, 2 => norm_num [mixedLowerConjExplicit]
    | 2, 0 => norm_num [mixedLowerConjExplicit]
    | 2, 1 => norm_num [mixedLowerConjExplicit]
    | 2, 2 => norm_num [mixedLowerConjExplicit]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have ha := h 3 1 0 0 0 1 2 (by norm_num) hB_le
  norm_num at ha

/-- Repaired height inequalities for $B = L(u_{21}, u_{31}, u_{32}) T(a, b, c)
L(u_{21}, u_{31}, u_{32})^{-1}$: $\|B\|_\infty \le H$ forces $|b| \le H$,
$|a - b u_{32}| \le H$, $|b u_{21} + c| \le H$, $|a| \le H + |b| |u_{32}|$, and
$|c| \le H + |b| |u_{21}|$ (so $|a| \le H$ and $|c| \le H$ hold whenever $b = 0$). -/
theorem repaired_lem_height_ineq_mixed {a b c u21 u31 u32 : ℤ} {H : ℝ}
    (hB : infHeight (((lowerUnipotent3 u21 u31 u32 * mixedUpperTri a b c *
      (lowerUnipotent3 u21 u31 u32)⁻¹ : SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ)) ≤ H) :
    |(b : ℝ)| ≤ H ∧
      |((a - b * u32 : ℤ) : ℝ)| ≤ H ∧
      |((b * u21 + c : ℤ) : ℝ)| ≤ H ∧
      |(a : ℝ)| ≤ H + |(b : ℝ)| * |(u32 : ℝ)| ∧
      |(c : ℝ)| ≤ H + |(b : ℝ)| * |(u21 : ℝ)| := by
  have hH0 : 0 ≤ H := (infHeight_nonneg _).trans hB
  rw [lowerUnipotent3_conj_mixedUpperTri_apply, infHeight_le_iff hH0] at hB
  have hb : |(b : ℝ)| ≤ H := by
    simpa [mixedLowerConjExplicit] using hB 0 2
  have habw : |((a - b * u32 : ℤ) : ℝ)| ≤ H := by
    simpa [mixedLowerConjExplicit] using hB 0 1
  have hbuc : |((b * u21 + c : ℤ) : ℝ)| ≤ H := by
    simpa [mixedLowerConjExplicit] using hB 1 2
  have ha_bound : |(a : ℝ)| ≤ H + |(b : ℝ)| * |(u32 : ℝ)| := by
    have hsplit : (a : ℝ) = ((a - b * u32 : ℤ) : ℝ) + (b : ℝ) * (u32 : ℝ) := by
      push_cast
      ring
    have htri : |(a : ℝ)| ≤ |((a - b * u32 : ℤ) : ℝ)| + |(b : ℝ)| * |(u32 : ℝ)| := by
      calc
        |(a : ℝ)| = |((a - b * u32 : ℤ) : ℝ) + (b : ℝ) * (u32 : ℝ)| := by rw [hsplit]
        _ ≤ |((a - b * u32 : ℤ) : ℝ)| + |(b : ℝ) * (u32 : ℝ)| := abs_add_le _ _
        _ = |((a - b * u32 : ℤ) : ℝ)| + |(b : ℝ)| * |(u32 : ℝ)| := by rw [abs_mul]
    linarith
  have hc_bound : |(c : ℝ)| ≤ H + |(b : ℝ)| * |(u21 : ℝ)| := by
    have hsplit : (c : ℝ) = ((b * u21 + c : ℤ) : ℝ) - (b : ℝ) * (u21 : ℝ) := by
      push_cast
      ring
    have htri : |(c : ℝ)| ≤ |((b * u21 + c : ℤ) : ℝ)| + |(b : ℝ)| * |(u21 : ℝ)| := by
      calc
        |(c : ℝ)| = |((b * u21 + c : ℤ) : ℝ) - (b : ℝ) * (u21 : ℝ)| := by rw [hsplit]
        _ ≤ |((b * u21 + c : ℤ) : ℝ)| + |(b : ℝ) * (u21 : ℝ)| := abs_sub _ _
        _ = |((b * u21 + c : ℤ) : ℝ)| + |(b : ℝ)| * |(u21 : ℝ)| := by rw [abs_mul]
    linarith
  exact ⟨hb, habw, hbuc, ha_bound, hc_bound⟩

/-! ### Counting for the mixed polynomial (`prop:mixed-bound`) -/

/-- Logarithmic lower bound for the mixed cubic polynomial $(x + 1)^2 (x - 1)$:
$N_{(x+1)^2(x-1)}(H) \ge \frac{1}{48} H^3 \log H$ for all $H \ge 3$. -/
theorem mixed_count_lower_bound_log {H : ℝ} (hH : 3 ≤ H) :
    (1 / 48 : ℝ) * H ^ 3 * Real.log H ≤ (countingMixed H : ℝ) := by
  have h := splitTwoEigen_count_lower_bound_log (n := 3) (a := 1) (b := 2)
    (by decide) rfl (by decide) hH
  have hchoose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hchoose, splitTwoEigenPoly_one_two] at h
  simpa [countingMixed_def] using h

/-- Refutation of Proposition 2.4 (`prop:mixed-bound`, `main.tex` lines 163--165):
$N_{(x+1)^2(x-1)}(H)$ is not $O(H^3)$ as $H \to \infty$. -/
theorem not_literal_prop_mixed_bound :
    ¬ ((fun H : ℝ ↦ (countingMixed H : ℝ)) =O[atTop] fun H : ℝ ↦ H ^ 3) := by
  refine not_isBigO_pow_of_log_lower_bound (c := 1 / 48) (by norm_num) ?_
  intro H hH
  exact mixed_count_lower_bound_log hH

/-- Refutation of the mixed-polynomial half of `thm:main` (`main.tex` lines 79--86): there is no
constant $C > 0$ such that $N_{(x+1)^2(x-1)}(H) \le C H^3$ for all $H \ge 2$. -/
theorem not_literal_thm_main_mixed :
    ¬ ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → (countingMixed H : ℝ) ≤ C * H ^ 3 := by
  have h := not_exists_const_pow_bound_splitTwoEigen (n := 3) (a := 1) (b := 2)
    (by decide) rfl (by decide) 2
  have hchoose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hchoose, splitTwoEigenPoly_one_two] at h
  simpa [countingMixed_def] using h

end Papers.arxiv_2507_15129
