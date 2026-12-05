module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Principal Non-singularity of
   Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$",
   arXiv:2505.01189, https://arxiv.org/abs/2505.01189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01189.Basic
public import Papers.arxiv_2505_01189.CyclotomicIdeals
public import Papers.arxiv_2505_01189.MainTheorem
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Finite-Field Chebotarëv Bound and Corollary 1

Formalization of Lemma 4 (`\label{LmZ}`, Zhang 2019 Theorem A) and Corollary 1
from Weiqi Zhou, *Principal Non-singularity of Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$
and $\mathbb Z_2^k \times \mathbb Z_q$* (`arXiv:2505.01189`).

## Main declarations

- `submatrixOrdered`: square submatrix `A[I, J]` indexed by `Fin I.card` via the canonical
  increasing enumerations of `I` and `J` when `I.card = J.card`.
- `chebotarev_cyclotomicSubring_prime`, `chebotarev_complexFourierMatrix_prime`: Chebotarëv's
  theorem over $\mathbb Z[\zeta_p]$ and $\mathbb C$ — for prime `p`, every minor of $F_p$ is
  non-zero (proved via the bialternant Schur factorization `TauCeti.diagramSchurPoly_mul_alternant`
  and specialization at $1$ modulo $\langle 1 - \zeta_p \rangle$).
- `zhangThreshold`: explicit effective threshold $\Gamma_p$ given by the maximum absolute field norm
  of all minors of $F_p(\zeta_p)$ in $\mathbb Z[\zeta_p]$.
- `zhang_chebotarev_field`, `zhang_chebotarev_galoisField` (Lemma 4 / `\label{LmZ}`): for every
  odd prime `p` and every prime `q > zhangThreshold p` generating $(\mathbb Z/p\mathbb Z)^\times$,
  all minors of $F_p$ over $\mathbb F_{q^{p-1}}$ are non-vanishing.
- `isPrincipallyNonsingular_complexFourierMatrix_prime_kronecker`,
  `isPrincipallyNonsingularUponPerm_complexFourierMatrix_mul_primes` (Corollary 1 /
  `\label{CorPQ}`): for distinct odd primes `p, q` such that `q` generates
  $(\mathbb Z/p\mathbb Z)^\times$ and `q > zhangThreshold p`, $F_p \otimes F_q$ is principally
  non-singular (and $F_{pq}$ is principally non-singular upon permutation).
- `exists_odd_prime_gt_and_orderOf_eq_totient`: Dirichlet prime-progression witness proving that
  infinitely many such primes `q > zhangThreshold p` exist for every odd prime `p`.

## Source correspondence

Corresponds to `fpq.tex`, Section 2, Lemma 4 and
Corollary 1.

## Formalization Notes

None.
-/

@[expose] public section

open Algebra Ideal NumberField Polynomial
open scoped Matrix Kronecker

namespace Papers.arxiv_2505_01189

/-! ### Ordered rectangular submatrices and Schur–alternant minor factorization -/

section SchurMinor

/-- The square submatrix $A[\mathcal I, \mathcal J]$ indexed by `Fin I.card` using the canonical
strictly increasing enumerations of `I` and `J` when `I.card = J.card`. -/
def submatrixOrdered {α R : Type*} [LinearOrder α]
    (A : Matrix α α R) (I J : Finset α) (hIJ : I.card = J.card) :
    Matrix (Fin I.card) (Fin I.card) R :=
  A.submatrix (fun a ↦ (I.orderIsoOfFin rfl a).1) (fun b ↦ (J.orderIsoOfFin hIJ.symm b).1)

/-- For `I = J`, the determinant of `submatrixOrdered A I I rfl` equals `principalMinor A I`. -/
theorem submatrixOrdered_det_self {α R : Type*} [LinearOrder α] [CommRing R]
    (A : Matrix α α R) (I : Finset α) :
    (submatrixOrdered A I I rfl).det = principalMinor A I := by
  classical
  let e : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
  have hsub : submatrixOrdered A I I rfl = (principalSubmatrix A I).reindex e.symm e.symm := by
    ext a b
    rfl
  rw [hsub, Matrix.det_reindex_self, ← principalMinor_def]

/-- Ring homomorphisms commute with `(submatrixOrdered A I J hIJ).det`. -/
theorem map_submatrixOrdered_det {α R S : Type*} [LinearOrder α] [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix α α R) (I J : Finset α) (hIJ : I.card = J.card) :
    f (submatrixOrdered A I J hIJ).det = (submatrixOrdered (A.map f) I J hIJ).det := by
  rw [RingHom.map_det]
  rfl

private lemma fin_rev_strictAnti (r : ℕ) : StrictAnti (fun b : Fin r ↦ r - 1 - b.1) := by
  intro a b hab
  dsimp only
  have ha : a.1 < r := a.2
  have hb : b.1 < r := b.2
  have hlt : a.1 < b.1 := hab
  omega

private lemma fourierMatrix_minor_schur_factorization
    {p r : ℕ} (eI eJ : Fin r ↪o Fin p) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ r ∧
      (∀ b : Fin r, μ.betaNumber r b = (eJ (Fin.rev b)).1) ∧
      ∀ {R : Type*} [CommRing R] (ζ : R),
        (Matrix.of fun a b : Fin r ↦ ζ ^ ((eI a).1 * (eJ b).1)).det =
          MvPolynomial.eval (fun a : Fin r ↦ ζ ^ (eI a).1) (TauCeti.diagramSchurPoly r R μ) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (ζ ^ (eI b).1 - ζ ^ (eI a).1) := by
  let η : Fin r → ℕ := fun b ↦ (eJ (Fin.rev b)).1
  have hη_anti : StrictAnti η := by
    intro a b hab
    have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
    exact eJ.strictMono hrev
  obtain ⟨μ, hμ, hbeta⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hη_anti
  refine ⟨μ, hμ, hbeta, ?_⟩
  intro R _ ζ
  let x : Fin r → R := fun a ↦ ζ ^ (eI a).1
  have hschur := TauCeti.diagramSchurPoly_mul_alternant (R := R) r μ hμ
  have hbeta_fun : (fun j : Fin r ↦ μ.betaNumber r j) = η := funext hbeta
  rw [hbeta_fun] at hschur
  have heval := congrArg (MvPolynomial.eval x) hschur
  rw [map_mul] at heval
  have hAlt_rhs :
      MvPolynomial.eval x (TauCeti.alternant (Fin r) R η) =
        (Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
          (Matrix.of fun a b : Fin r ↦ ζ ^ ((eI a).1 * (eJ b).1)).det := by
    rw [TauCeti.alternant_def, RingHom.map_det]
    have hmat :
        ((MvPolynomial.eval x).mapMatrix
          (Matrix.of fun a b : Fin r ↦ (MvPolynomial.X a : MvPolynomial (Fin r) R) ^ η b)) =
          (Matrix.of fun a b : Fin r ↦ ζ ^ ((eI a).1 * (eJ b).1)).submatrix
            id (Fin.revPerm (n := r)) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
        MvPolynomial.eval_X, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, x, η, ← pow_mul]
    rw [hmat, ← Matrix.det_transpose]
    change ((Matrix.of fun a b : Fin r ↦ ζ ^ ((eI a).1 * (eJ b).1)).transpose.submatrix
      (Fin.revPerm (n := r)) id).det = _
    rw [Matrix.det_permute (Fin.revPerm (n := r)) _, Matrix.det_transpose]
  have hAlt_lhs :
      MvPolynomial.eval x (TauCeti.alternant (Fin r) R (fun j : Fin r ↦ r - 1 - j.1)) =
        (Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
          ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (ζ ^ (eI b).1 - ζ ^ (eI a).1) := by
    have hcomp :
        (fun j : Fin r ↦ r - 1 - j.1) = (fun j : Fin r ↦ j.1) ∘ (Fin.revPerm (n := r)) := by
      ext j
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hcomp, TauCeti.alternant_comp_perm (Fin.revPerm (n := r)) (fun j : Fin r ↦ j.1),
      TauCeti.alternant_fin_val_eq_vandermonde r, Units.smul_def, zsmul_eq_mul,
      map_mul, map_intCast]
    congr 1
    simp only [map_prod, map_sub, MvPolynomial.eval_X, x]
  rw [hAlt_lhs, hAlt_rhs] at heval
  have hunit : IsUnit ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : R) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := r))) with h1 | hm1
    · rw [h1, Units.val_one, Int.cast_one]; exact isUnit_one
    · rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
  have hrearr :
      (Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
          (MvPolynomial.eval x (TauCeti.diagramSchurPoly r R μ) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (ζ ^ (eI b).1 - ζ ^ (eI a).1)) =
        (Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
          (Matrix.of fun a b : Fin r ↦ ζ ^ ((eI a).1 * (eJ b).1)).det := by
    calc
      (Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
          (MvPolynomial.eval x (TauCeti.diagramSchurPoly r R μ) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (ζ ^ (eI b).1 - ζ ^ (eI a).1))
        = MvPolynomial.eval x (TauCeti.diagramSchurPoly r R μ) *
            ((Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
              ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (ζ ^ (eI b).1 - ζ ^ (eI a).1)) := by ring
      _ = (Equiv.Perm.sign (Fin.revPerm (n := r)) : R) *
            (Matrix.of fun a b : Fin r ↦ ζ ^ ((eI a).1 * (eJ b).1)).det := heval
  exact (hunit.mul_right_inj.mp hrearr).symm

private lemma poly_X_pow_sub_X_pow_eq {u v : ℕ} (huv : u < v) :
    (X : ℚ[X]) ^ u - X ^ v =
      -(X - 1) * (X ^ u * ∑ k ∈ Finset.range (v - u), X ^ k) := by
  have hgeom : (X - 1) * (∑ k ∈ Finset.range (v - u), (X : ℚ[X]) ^ k) =
      X ^ (v - u) - 1 := by
    rw [mul_comm]
    exact geom_sum_mul X (v - u)
  have hv_eq : u + (v - u) = v := Nat.add_sub_of_le huv.le
  calc
    (X : ℚ[X]) ^ u - X ^ v
      = -(X ^ (u + (v - u)) - X ^ u) := by rw [hv_eq]; ring
    _ = -(X ^ u * (X ^ (v - u) - 1)) := by rw [pow_add]; ring
    _ = -(X ^ u * ((X - 1) * ∑ k ∈ Finset.range (v - u), X ^ k)) := by rw [hgeom]
    _ = -(X - 1) * (X ^ u * ∑ k ∈ Finset.range (v - u), X ^ k) := by ring

private lemma eval_one_diagramSchurPoly_not_dvd_prime
    {p r : ℕ} (hp : p.Prime) (eJ : Fin r ↪o Fin p)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ r)
    (hbeta : ∀ b : Fin r, μ.betaNumber r b = (eJ (Fin.rev b)).1) :
    ¬ ((p : ℤ) ∣ MvPolynomial.eval (fun _ : Fin r ↦ (1 : ℤ)) (TauCeti.diagramSchurPoly r ℤ μ)) := by
  let η : Fin r → ℕ := fun b ↦ (eJ (Fin.rev b)).1
  have hη_anti : StrictAnti η := fun a b hab ↦ eJ.strictMono (Fin.rev_lt_rev.mpr hab)
  have hschur := TauCeti.diagramSchurPoly_mul_alternant (R := ℚ[X]) r μ hμ
  have hbeta_fun : (fun j : Fin r ↦ μ.betaNumber r j) = η := funext hbeta
  rw [hbeta_fun] at hschur
  let y : Fin r → ℚ[X] := fun a ↦ X ^ (r - 1 - a.1)
  have heval := congrArg (MvPolynomial.eval y) hschur
  rw [map_mul] at heval
  have hAlt_lhs :
      MvPolynomial.eval y (TauCeti.alternant (Fin r) ℚ[X] (fun j : Fin r ↦ r - 1 - j.1)) =
        (Equiv.Perm.sign (Fin.revPerm (n := r)) : ℚ[X]) *
          ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ (r - 1 - b.1) - X ^ (r - 1 - a.1)) := by
    have hcomp :
        (fun j : Fin r ↦ r - 1 - j.1) = (fun j : Fin r ↦ j.1) ∘ (Fin.revPerm (n := r)) := by
      ext j
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hcomp, TauCeti.alternant_comp_perm (Fin.revPerm (n := r)) (fun j : Fin r ↦ j.1),
      TauCeti.alternant_fin_val_eq_vandermonde r, Units.smul_def, zsmul_eq_mul,
      map_mul, map_intCast]
    congr 1
    simp only [map_prod, map_sub, MvPolynomial.eval_X, y]
  have hAlt_rhs :
      MvPolynomial.eval y (TauCeti.alternant (Fin r) ℚ[X] η) =
        (Equiv.Perm.sign (Fin.revPerm (n := r)) : ℚ[X]) *
          ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ η b - X ^ η a) := by
    rw [TauCeti.alternant_def, RingHom.map_det]
    have hmat_t :
        ((MvPolynomial.eval y).mapMatrix
          (Matrix.of fun a b : Fin r ↦ (MvPolynomial.X a : MvPolynomial (Fin r) ℚ[X]) ^ η b)) =
          ((Matrix.of fun b a : Fin r ↦
            (MvPolynomial.X b : MvPolynomial (Fin r) ℚ[X]) ^ (r - 1 - a.1)).map
              (MvPolynomial.eval fun b : Fin r ↦ (X : ℚ[X]) ^ η b)).transpose := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
        MvPolynomial.eval_X, Matrix.transpose_apply, y, ← pow_mul, mul_comm]
    rw [hmat_t, Matrix.det_transpose]
    have hdet_eval :
        ((Matrix.of fun b a : Fin r ↦
          (MvPolynomial.X b : MvPolynomial (Fin r) ℚ[X]) ^ (r - 1 - a.1)).map
            (MvPolynomial.eval fun b : Fin r ↦ (X : ℚ[X]) ^ η b)).det =
          MvPolynomial.eval (fun b : Fin r ↦ (X : ℚ[X]) ^ η b)
            (TauCeti.alternant (Fin r) ℚ[X] (fun a : Fin r ↦ r - 1 - a.1)) := by
      rw [TauCeti.alternant_def, RingHom.map_det]
      rfl
    rw [hdet_eval]
    have hcomp :
        (fun a : Fin r ↦ r - 1 - a.1) = (fun a : Fin r ↦ a.1) ∘ (Fin.revPerm (n := r)) := by
      ext a
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hcomp, TauCeti.alternant_comp_perm (Fin.revPerm (n := r)) (fun a : Fin r ↦ a.1),
      TauCeti.alternant_fin_val_eq_vandermonde r, Units.smul_def, zsmul_eq_mul,
      map_mul, map_intCast]
    congr 1
    simp only [map_prod, map_sub, MvPolynomial.eval_X]
  rw [hAlt_lhs, hAlt_rhs] at heval
  have hunit : IsUnit ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : ℚ[X]) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := r))) with h1 | hm1
    · rw [h1, Units.val_one, Int.cast_one]; exact isUnit_one
    · rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
  have hpoly_id :
      MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) *
          ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ (r - 1 - b.1) - X ^ (r - 1 - a.1)) =
        ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ η b - X ^ η a) := by
    apply hunit.mul_right_inj.mp
    calc
      (Equiv.Perm.sign (Fin.revPerm (n := r)) : ℚ[X]) *
          (MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ (r - 1 - b.1) - X ^ (r - 1 - a.1)))
        = MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) *
            ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℚ[X]) *
              ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
                ((X : ℚ[X]) ^ (r - 1 - b.1) - X ^ (r - 1 - a.1))) := by ring
      _ = (Equiv.Perm.sign (Fin.revPerm (n := r)) : ℚ[X]) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ η b - X ^ η a) := heval
  let linProd : ℚ[X] := ∏ a : Fin r, ∏ _b ∈ Finset.Ioi a, (-(X - 1 : ℚ[X]))
  let lhsNum : ℚ[X] :=
    ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
      ((X : ℚ[X]) ^ (r - 1 - b.1) *
        ∑ k ∈ Finset.range ((r - 1 - a.1) - (r - 1 - b.1)), X ^ k)
  let rhsNum : ℚ[X] :=
    ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
      ((X : ℚ[X]) ^ η b * ∑ k ∈ Finset.range (η a - η b), X ^ k)
  have hlhs_fac :
      (∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ (r - 1 - b.1) - X ^ (r - 1 - a.1))) =
        linProd * lhsNum := by
    dsimp only [linProd, lhsNum]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b hb ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    exact poly_X_pow_sub_X_pow_eq (fin_rev_strictAnti r hab)
  have hrhs_fac :
      (∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ η b - X ^ η a)) =
        linProd * rhsNum := by
    dsimp only [linProd, rhsNum]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b hb ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    exact poly_X_pow_sub_X_pow_eq (hη_anti hab)
  have hlin_ne : linProd ≠ 0 := by
    dsimp only [linProd]
    rw [Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b _
    exact neg_ne_zero.mpr (X_sub_C_ne_zero (1 : ℚ))
  have hnum_eq :
      MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) * lhsNum = rhsNum := by
    apply mul_left_cancel₀ hlin_ne
    calc
      linProd * (MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) * lhsNum)
        = MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) * (linProd * lhsNum) := by ring
      _ = MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ) *
            ∏ a : Fin r, ∏ b ∈ Finset.Ioi a,
              ((X : ℚ[X]) ^ (r - 1 - b.1) - X ^ (r - 1 - a.1)) := by rw [hlhs_fac]
      _ = ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((X : ℚ[X]) ^ η b - X ^ η a) := hpoly_id
      _ = linProd * rhsNum := hrhs_fac
  have heval1 := congrArg (Polynomial.eval (1 : ℚ)) hnum_eq
  rw [Polynomial.eval_mul] at heval1
  have hschur_one :
      (MvPolynomial.eval y (TauCeti.diagramSchurPoly r ℚ[X] μ)).eval (1 : ℚ) =
        ((MvPolynomial.eval (fun _ : Fin r ↦ (1 : ℤ)) (TauCeti.diagramSchurPoly r ℤ μ) : ℤ) :
          ℚ) := by
    rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
    change (Polynomial.evalRingHom (1 : ℚ))
        (∑ T : TauCeti.BoundedSSYT r μ,
          ∏ i : Fin r, (y i) ^ (TauCeti.BoundedSSYT.weight T i)) =
      ((∑ T : TauCeti.BoundedSSYT r μ,
          ∏ i : Fin r, (1 : ℤ) ^ (TauCeti.BoundedSSYT.weight T i) : ℤ) : ℚ)
    simp [y]
  have hlhs1 : lhsNum.eval (1 : ℚ) =
      ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (((r - 1 - a.1) - (r - 1 - b.1) : ℕ) : ℚ) := by
    dsimp only [lhsNum]
    simp [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hrhs1 : rhsNum.eval (1 : ℚ) =
      ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((η a - η b : ℕ) : ℚ) := by
    dsimp only [rhsNum]
    simp [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hschur_one, hlhs1, hrhs1] at heval1
  have hint_id :
      MvPolynomial.eval (fun _ : Fin r ↦ (1 : ℤ)) (TauCeti.diagramSchurPoly r ℤ μ) *
          (∏ a : Fin r, ∏ b ∈ Finset.Ioi a, (((r - 1 - a.1) - (r - 1 - b.1) : ℕ) : ℤ)) =
        ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((η a - η b : ℕ) : ℤ) := by
    exact_mod_cast heval1
  intro hdvd
  have hdvd_rhs : (p : ℤ) ∣ ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((η a - η b : ℕ) : ℤ) := by
    rw [← hint_id]
    exact dvd_mul_of_dvd_left hdvd _
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_dvd : ¬ ((p : ℤ) ∣ ∏ a : Fin r, ∏ b ∈ Finset.Ioi a, ((η a - η b : ℕ) : ℤ)) := by
    refine Finset.prod_induction _ (fun z ↦ ¬ ((p : ℤ) ∣ z))
      (fun x y hx hy hxy ↦ (hp_prime_int.dvd_mul.mp hxy).elim hx hy) hp_prime_int.not_dvd_one
      fun a _ ↦ Finset.prod_induction _ (fun z ↦ ¬ ((p : ℤ) ∣ z))
        (fun x y hx hy hxy ↦ (hp_prime_int.dvd_mul.mp hxy).elim hx hy) hp_prime_int.not_dvd_one
        fun b hb hdvd_diff ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    have hdiff_pos : 0 < η a - η b := Nat.sub_pos_of_lt (hη_anti hab)
    have hdiff_lt : η a - η b < p :=
      lt_of_le_of_lt (Nat.sub_le _ _) (eJ (Fin.rev a)).2
    have hdvd_nat : p ∣ η a - η b := Int.ofNat_dvd.mp hdvd_diff
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt hdvd_nat
  exact hnot_dvd hdvd_rhs

end SchurMinor

/-! ### Chebotarëv's theorem over $\mathbb Z[\zeta_p]$ and $\mathbb C$ -/

section ChebotarevPrime

/-- **Chebotarëv's Theorem over $\mathbb Z[\zeta_p]$**:
For every prime `p`, every square submatrix of `fourierMatrix p (cyclotomicZeta p)` over
`CyclotomicSubring p` has non-zero determinant. -/
theorem chebotarev_cyclotomicSubring_prime {p : ℕ} (hp : p.Prime)
    (I J : Finset (Fin p)) (hIJ : I.card = J.card) :
    (submatrixOrdered (fourierMatrix p (cyclotomicZeta p)) I J hIJ).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let r := I.card
  let eI : Fin r ↪o Fin p := I.orderEmbOfFin rfl
  let eJ : Fin r ↪o Fin p := J.orderEmbOfFin hIJ.symm
  have hmat_eq : submatrixOrdered (fourierMatrix p (cyclotomicZeta p)) I J hIJ =
      Matrix.of fun a b : Fin r ↦ (cyclotomicZeta p) ^ ((eI a).1 * (eJ b).1) := by
    ext a b
    rfl
  rw [hmat_eq]
  obtain ⟨μ, hμ, hbeta, hfac⟩ := fourierMatrix_minor_schur_factorization eI eJ
  rw [hfac (cyclotomicZeta p)]
  refine mul_ne_zero ?_ ?_
  · let qEquiv := cyclotomicPrimeQuotientEquivZMod hp
    let f : CyclotomicSubring p →+* ZMod p :=
      qEquiv.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {1 - cyclotomicZeta p}))
    have hf_ζ : f (cyclotomicZeta p) = 1 := by
      have hmem : 1 - cyclotomicZeta p ∈ Ideal.span {1 - cyclotomicZeta p} :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one] at hmem
      have hq1 : Ideal.Quotient.mk (Ideal.span {1 - cyclotomicZeta p}) (cyclotomicZeta p) = 1 :=
        (sub_eq_zero.mp hmem).symm
      simp [f, hq1]
    intro hschur0
    have hf0 : f (MvPolynomial.eval (fun a : Fin r ↦ (cyclotomicZeta p) ^ (eI a).1)
        (TauCeti.diagramSchurPoly r (CyclotomicSubring p) μ)) = 0 := by
      rw [hschur0, map_zero]
    have hf_eq_int :
        f (MvPolynomial.eval (fun a : Fin r ↦ (cyclotomicZeta p) ^ (eI a).1)
            (TauCeti.diagramSchurPoly r (CyclotomicSubring p) μ)) =
          ((MvPolynomial.eval (fun _ : Fin r ↦ (1 : ℤ)) (TauCeti.diagramSchurPoly r ℤ μ) : ℤ) :
            ZMod p) := by
      rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
      simp [hf_ζ]
    rw [hf_eq_int, ZMod.intCast_zmod_eq_zero_iff_dvd] at hf0
    exact eval_one_diagramSchurPoly_not_dvd_prime hp eJ hμ hbeta hf0
  · have hζ : IsPrimitiveRoot (cyclotomicZeta p) p := isPrimitiveRoot_cyclotomicZeta p
    rw [Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    rw [sub_ne_zero]
    intro heq
    have hab : a < b := Finset.mem_Ioi.mp hb
    have h1 : (eI b).1 ∈ (Finset.range p : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (eI b).2)
    have h2 : (eI a).1 ∈ (Finset.range p : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (eI a).2)
    have hval_eq : (eI b).1 = (eI a).1 := hζ.injOn_pow h1 h2 heq
    have hne : eI a ≠ eI b := ne_of_lt (eI.strictMono hab)
    exact hne (Fin.ext hval_eq.symm)

/-- **Chebotarëv's Theorem over $\mathbb C$**:
For every prime `p`, every square submatrix of `complexFourierMatrix p` has non-zero determinant. -/
theorem chebotarev_complexFourierMatrix_prime {p : ℕ} (hp : p.Prime)
    (I J : Finset (Fin p)) (hIJ : I.card = J.card) :
    (submatrixOrdered (complexFourierMatrix p) I J hIJ).det ≠ 0 := by
  let valHom : CyclotomicSubring p →+* ℂ := (CyclotomicSubring p).val
  have hmat : (fourierMatrix p (cyclotomicZeta p)).map valHom = complexFourierMatrix p := by
    ext j k
    rfl
  intro h0
  rw [← hmat, ← map_submatrixOrdered_det valHom] at h0
  exact chebotarev_cyclotomicSubring_prime hp I J hIJ
    ((injective_iff_map_eq_zero valHom).mp Subtype.val_injective _ h0)

/-- For every prime `p`, `complexFourierMatrix p` is principally non-singular. -/
theorem isPrincipallyNonsingular_complexFourierMatrix_prime {p : ℕ} (hp : p.Prime) :
    IsPrincipallyNonsingular (complexFourierMatrix p) := by
  intro I
  rw [← submatrixOrdered_det_self]
  exact chebotarev_complexFourierMatrix_prime hp I I rfl

end ChebotarevPrime

/-! ### Lemma 4 (`\label{LmZ}`, Zhang 2019 Theorem A): Finite-field Chebotarëv bound -/

section LemmaZ

/-- Effective threshold $\Gamma_p$ from Lemma 4 (`\label{LmZ}`, Zhang 2019 Theorem A): the maximum
of $|\mathrm{Norm}_{\mathbb Q(\zeta_p)/\mathbb Q}(\det F_p(\zeta_p)[I, J])|$ over all equal-sized
subsets $I, J \subseteq \mathbb Z_p$. -/
noncomputable def zhangThreshold (p : ℕ) : ℕ :=
  if hp : p ≠ 0 then
    have : NeZero p := ⟨hp⟩
    Finset.univ.sup fun IJ : Finset (Fin p) × Finset (Fin p) ↦
      if hIJ : IJ.1.card = IJ.2.card then
        (Algebra.norm ℤ (cyclotomicSubringEquivRingOfIntegers p
          (submatrixOrdered (fourierMatrix p (cyclotomicZeta p)) IJ.1 IJ.2 hIJ).det)).natAbs
      else 0
  else 0

private lemma exists_ringHom_cyclotomicSubring_of_isPrimitiveRoot
    {p : ℕ} (hp : p.Prime) {F : Type*} [Field F] {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    ∃ ψ : CyclotomicSubring p →+* F, ψ (cyclotomicZeta p) = ζ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζℂ : IsPrimitiveRoot (stdRootOfUnity p) p := isPrimitiveRoot_stdRootOfUnity p
  let pb : PowerBasis ℤ (CyclotomicSubring p) :=
    Algebra.adjoin.powerBasis' (hζℂ.isIntegral hp.pos)
  have hgen : pb.gen = cyclotomicZeta p := by
    ext
    simp [pb, Algebra.adjoin.powerBasis'_gen]
  have hmin : minpoly ℤ pb.gen = Polynomial.cyclotomic p ℤ := by
    have hminℂ := (Polynomial.cyclotomic_eq_minpoly hζℂ hp.pos).symm
    have hgen_val : (algebraMap (CyclotomicSubring p) ℂ) pb.gen = stdRootOfUnity p := by
      simp only [pb, Algebra.adjoin.powerBasis'_gen]
      rfl
    have hmin_alg : minpoly ℤ pb.gen = minpoly ℤ (stdRootOfUnity p) := by
      rw [← hgen_val]
      exact (minpoly.algebraMap_eq
        (FaithfulSMul.algebraMap_injective (CyclotomicSubring p) ℂ) pb.gen).symm
    rw [hmin_alg, hminℂ]
  have haeval : Polynomial.aeval ζ (minpoly ℤ pb.gen) = 0 := by
    rw [hmin, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hp.pos
  let ψAlg : CyclotomicSubring p →ₐ[ℤ] F := pb.lift ζ haeval
  refine ⟨ψAlg.toRingHom, ?_⟩
  change ψAlg (cyclotomicZeta p) = ζ
  rw [← hgen]
  exact pb.lift_gen ζ haeval

/-- **Finite-field Chebotarëv theorem (field-general form of Lemma 4 / `\label{LmZ}`)**:
Let `p` and `q` be primes with `zhangThreshold p < q`, and let `F` be any field of characteristic
`q` containing a primitive `p`-th root of unity `ζ`. Then every square submatrix of
`fourierMatrix p ζ` over `F` has non-zero determinant. -/
theorem zhang_chebotarev_field {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_gt : zhangThreshold p < q)
    {F : Type*} [Field F] [CharP F q] {ζ : F} (hζ : IsPrimitiveRoot ζ p)
    (I J : Finset (Fin p)) (hIJ : I.card = J.card) :
    (submatrixOrdered (fourierMatrix p ζ) I J hIJ).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField.{0} p ℚ) :=
    @CyclotomicField.isCyclotomicExtension p inferInstance ℚ _ ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsGalois ℚ (CyclotomicField.{0} p ℚ) :=
    IsCyclotomicExtension.isGalois {p} ℚ (CyclotomicField.{0} p ℚ)
  intro hdet0
  obtain ⟨ψ, hψ_ζ⟩ := exists_ringHom_cyclotomicSubring_of_isPrimitiveRoot hp hζ
  let d : CyclotomicSubring p :=
    (submatrixOrdered (fourierMatrix p (cyclotomicZeta p)) I J hIJ).det
  have hd_ne : d ≠ 0 := chebotarev_cyclotomicSubring_prime hp I J hIJ
  have hψ_d : ψ d = 0 := by
    dsimp only [d]
    rw [map_submatrixOrdered_det ψ]
    have hmat : (fourierMatrix p (cyclotomicZeta p)).map ψ = fourierMatrix p ζ := by
      ext j k
      simp [fourierMatrix_apply, hψ_ζ]
    rw [hmat, hdet0]
  let e := cyclotomicSubringEquivRingOfIntegers p
  let x : 𝓞 (CyclotomicField.{0} p ℚ) := e d
  have hx_ne : x ≠ 0 := by
    intro hx0
    exact hd_ne (e.injective (hx0.trans (map_zero e).symm))
  let 𝔮 : Ideal (𝓞 (CyclotomicField.{0} p ℚ)) := Ideal.map e.toRingHom (RingHom.ker ψ)
  have hker_prime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have h𝔮_prime : 𝔮.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  have hx_mem : x ∈ 𝔮 :=
    Ideal.mem_map_of_mem e.toRingHom (RingHom.mem_ker.mpr hψ_d)
  have hq_mem : (q : 𝓞 (CyclotomicField.{0} p ℚ)) ∈ 𝔮 := by
    have hq_ker : (q : CyclotomicSubring p) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    have hmem : e.toRingHom (q : CyclotomicSubring p) ∈ 𝔮 :=
      Ideal.mem_map_of_mem e.toRingHom hq_ker
    simpa only [map_natCast] using hmem
  have habsNorm_dvd_x : Ideal.absNorm 𝔮 ∣ (Algebra.norm ℤ x).natAbs :=
    Int.ofNat_dvd_left.mp (Ideal.absNorm_dvd_norm_of_mem hx_mem)
  have habsNorm_dvd_q :
      Ideal.absNorm 𝔮 ∣ q ^ Module.finrank ℤ (𝓞 (CyclotomicField.{0} p ℚ)) := by
    have hdvd := Int.ofNat_dvd_left.mp (Ideal.absNorm_dvd_norm_of_mem hq_mem)
    rw [Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
    exact hdvd
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hq_mem
    exact Nat.cast_ne_zero.mpr hq.ne_zero hq_mem
  have habsNorm_ne_one : Ideal.absNorm 𝔮 ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact h𝔮_prime.ne_top
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd habsNorm_ne_one
  have hr_eq_q : r = q :=
    (Nat.prime_dvd_prime_iff_eq hr_prime hq).mp
      (hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd habsNorm_dvd_q))
  have hq_dvd_norm : q ∣ (Algebra.norm ℤ x).natAbs :=
    hr_eq_q ▸ dvd_trans hr_dvd habsNorm_dvd_x
  have hnorm_ne : Algebra.norm ℤ x ≠ 0 := by
    intro h0
    have h0ℚ : (Algebra.norm ℤ x : ℚ) = 0 := by exact_mod_cast h0
    rw [Algebra.coe_norm_int, Algebra.norm_eq_zero_iff] at h0ℚ
    exact hx_ne (FaithfulSMul.algebraMap_injective
      (𝓞 (CyclotomicField.{0} p ℚ)) (CyclotomicField.{0} p ℚ)
      (h0ℚ.trans (map_zero _).symm))
  have hnorm_pos : 0 < (Algebra.norm ℤ x).natAbs := Int.natAbs_pos.mpr hnorm_ne
  have hle_thresh : (Algebra.norm ℤ x).natAbs ≤ zhangThreshold p := by
    unfold zhangThreshold
    simp only [hp.ne_zero, ne_eq, not_false_eq_true, dite_true]
    have hle := Finset.le_sup (f := fun IJ : Finset (Fin p) × Finset (Fin p) ↦
      if hIJ : IJ.1.card = IJ.2.card then
        (Algebra.norm ℤ (cyclotomicSubringEquivRingOfIntegers p
          (submatrixOrdered (fourierMatrix p (cyclotomicZeta p)) IJ.1 IJ.2 hIJ).det)).natAbs
      else 0) (Finset.mem_univ (I, J))
    dsimp only at hle
    simp only [hIJ, dite_true] at hle
    exact hle
  have hq_le : q ≤ (Algebra.norm ℤ x).natAbs := Nat.le_of_dvd hnorm_pos hq_dvd_norm
  omega

/-- **Lemma 4 (`\label{LmZ}`, Zhang 2019 Theorem A over $\mathbb F_{q^{p-1}}$)**:
For every odd prime `p`, if `q > zhangThreshold p` is an odd prime generating
$(\mathbb Z/p\mathbb Z)^\times$, then for any primitive `p`-th root of unity `ζ` in
`GaloisField q (p - 1)`, all minors of `fourierMatrix p ζ` over `GaloisField q (p - 1)` are
non-vanishing. -/
theorem zhang_chebotarev_galoisField {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_gt : zhangThreshold p < q)
    {ζ : @GaloisField q ⟨hq⟩ (p - 1)} (hζ : IsPrimitiveRoot ζ p)
    (I J : Finset (Fin p)) (hIJ : I.card = J.card) :
    (submatrixOrdered (fourierMatrix p ζ) I J hIJ).det ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  exact zhang_chebotarev_field hp hq hq_gt hζ I J hIJ

end LemmaZ

/-! ### Corollary 1: Principal non-singularity of $F_p \otimes F_q$ -/

section CorollaryPQ

/-- **Corollary 1**:
Let `p` and `q` be distinct odd primes. If `q` generates $(\mathbb Z/p\mathbb Z)^\times$
(`orderOf (q : ZMod p) = p.totient`) and `zhangThreshold p < q`, then
`complexFourierMatrix p ⊗ₖ complexFourierMatrix q` is principally non-singular. -/
theorem isPrincipallyNonsingular_complexFourierMatrix_prime_kronecker
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hgen : orderOf (q : ZMod p) = p.totient)
    (hq_gt : zhangThreshold p < q) :
    IsPrincipallyNonsingular (complexFourierMatrix p ⊗ₖ complexFourierMatrix q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm
  let I : Ideal (CyclotomicSubring (p * q)) := Ideal.span {1 - cyclotomicZetaRight p q}
  have hI_prime : I.IsPrime :=
    (isPrime_span_one_sub_zetaRight_iff hq hq_odd hcop).mpr hgen
  have : I.IsPrime := hI_prime
  have : Nontrivial (CyclotomicSubring (p * q) ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr hI_prime.ne_top
  let eQuot : (CyclotomicSubring (p * q) ⧸ I) ≃+* GaloisField q p.totient :=
    cyclotomicQuotientEquivGaloisField hq_odd hcop hgen
  have hchar : ringChar (CyclotomicSubring (p * q) ⧸ I) = 0 ∨
      q ≤ ringChar (CyclotomicSubring (p * q) ⧸ I) := by
    right
    have hcharP : CharP (CyclotomicSubring (p * q) ⧸ I) q :=
      ⟨fun x ↦ by
        rw [← eQuot.map_eq_zero_iff, map_natCast,
          CharP.cast_eq_zero_iff (GaloisField q p.totient) q]⟩
    rw [ringChar.eq (CyclotomicSubring (p * q) ⧸ I) q]
  let F : Matrix (Fin p) (Fin p) (CyclotomicSubring (p * q)) :=
    fourierMatrix p (cyclotomicZetaLeft p q)
  have hζ_quot : IsPrimitiveRoot (Ideal.Quotient.mk I (cyclotomicZetaLeft p q)) p :=
    isPrimitiveRoot_quotient_zetaLeft hp hq hpq
      (Ideal.subset_span (Set.mem_singleton _))
  have hζ_gf : IsPrimitiveRoot (eQuot (Ideal.Quotient.mk I (cyclotomicZetaLeft p q))) p :=
    hζ_quot.map_of_injective eQuot.injective
  have hF_nonsing : IsPrincipallyNonsingular (F.map (Ideal.Quotient.mk I)) := by
    intro J h0
    rw [← submatrixOrdered_det_self] at h0
    have h0_gf : (submatrixOrdered
        (fourierMatrix p (eQuot (Ideal.Quotient.mk I (cyclotomicZetaLeft p q))))
        J J rfl).det = 0 := by
      have hmap_det :
          eQuot.toRingHom (submatrixOrdered (F.map (Ideal.Quotient.mk I)) J J rfl).det =
            eQuot.toRingHom 0 :=
        congrArg eQuot.toRingHom h0
      rw [map_submatrixOrdered_det eQuot.toRingHom, map_zero] at hmap_det
      have hmat :
          ((F.map (Ideal.Quotient.mk I)).map eQuot.toRingHom) =
            fourierMatrix p (eQuot (Ideal.Quotient.mk I (cyclotomicZetaLeft p q))) := by
        ext j k
        simp [F, fourierMatrix_apply]
      rwa [hmat] at hmap_det
    exact zhang_chebotarev_field hp hq hq_gt hζ_gf J J rfl h0_gf
  have hF_val : F.map (Subalgebra.val (CyclotomicSubring (p * q))) = complexFourierMatrix p := by
    ext j k
    simp [F, fourierMatrix_apply, complexFourierMatrix_apply]
  rw [← hF_val]
  exact isPrincipallyNonsingular_kronecker_fourierMatrix F hI_prime hchar hF_nonsing

/-- For distinct odd primes `p, q` satisfying the hypotheses of Corollary 1,
`complexFourierMatrix (p * q)` is principally non-singular upon row and column permutations. -/
theorem isPrincipallyNonsingularUponPerm_complexFourierMatrix_mul_primes
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hgen : orderOf (q : ZMod p) = p.totient)
    (hq_gt : zhangThreshold p < q) :
    ∃ ρ τ : (Fin p × Fin q) ≃ Fin (p * q),
      IsPrincipallyNonsingular ((complexFourierMatrix (p * q)).submatrix ρ τ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm
  obtain ⟨ρ, τ, hmat⟩ := fourierMatrix_kronecker_perm_fourierMatrix_of_coprime
    (R := ℂ) hcop (isPrimitiveRoot_stdRootOfUnity (p * q)).pow_eq_one
  have hleft : fourierMatrix p ((stdRootOfUnity (p * q)) ^ q) = complexFourierMatrix p := by
    ext j k
    simp [fourierMatrix_apply, complexFourierMatrix_apply, stdRootOfUnity_mul_pow_right]
  have hright : fourierMatrix q ((stdRootOfUnity (p * q)) ^ p) = complexFourierMatrix q := by
    ext j k
    simp [fourierMatrix_apply, complexFourierMatrix_apply, stdRootOfUnity_mul_pow_left]
  rw [hleft, hright] at hmat
  exact ⟨ρ, τ, hmat ▸ isPrincipallyNonsingular_complexFourierMatrix_prime_kronecker
    hp hq hq_odd hpq hgen hq_gt⟩

/-- **Non-vacuity of Corollary 1**:
For every odd prime `p` and every bound `N : ℕ`, there exists an odd prime `q > N` (`q ≠ p`)
generating $(\mathbb Z/p\mathbb Z)^\times$. In particular, taking `N = zhangThreshold p` yields
infinitely many primes `q` satisfying all hypotheses of Corollary 1. -/
theorem exists_odd_prime_gt_and_orderOf_eq_totient
    {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ orderOf (q : ZMod p) = p.totient := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p.totient := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units,
      Nat.totient_prime hp]
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := p) g.isUnit (max N (max 2 p))
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hq_gt, hq_prime, ?_, ?_, ?_⟩
  · have h2 : 2 < q := lt_of_le_of_lt (le_trans (le_max_left 2 p) (le_max_right N _)) hq_gt
    omega
  · have hp_lt : p < q := lt_of_le_of_lt (le_trans (le_max_right 2 p) (le_max_right N _)) hq_gt
    omega
  · have hq_unit : (ZMod.unitOfCoprime q (hq_prime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hp.pos
          (lt_of_le_of_lt (le_trans (le_max_right 2 p) (le_max_right N _)) hq_gt)))) = g := by
      ext
      simpa using hq_mod
    have hord_unit : orderOf (q : ZMod p) = orderOf g := by
      rw [← hq_unit, ← orderOf_units]
      rfl
    exact hord_unit.trans hg_ord

end CorollaryPQ

end Papers.arxiv_2505_01189
