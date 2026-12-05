module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SumFree
public import PaperLib.RingTheory.Invariant.Dickson

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Moore Determinant and Dickson Invariant Criteria for Zero-Sum Subspaces

This module formalizes the Moore determinant polynomials $\Delta$, $\Delta_i$, the Dickson quotient
polynomials $F_k$ and $F_{k, l}$, and Theorem 2.4 from Xiang-dong Hou and Shujun Zhao,
*"On a Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function"*
(`arXiv:2504.21805`):

1. **Moore determinant polynomials and Dickson quotients (`mooreDelta`, `mooreDeltaSkip`,
   `dicksonQuotient`, `fkPoly`, `fklPoly`)**: defines $\Delta(X_0, \dots, X_{k-1})$,
   $\Delta_i(X_0, \dots, X_{k-1})$, $F_k = \Delta_1 / \Delta$, and the partially specialized
   polynomials $F_{k, l}(X_0, \dots, X_{k-1}) = F_{k+l}(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$,
   establishing the universal factorization $\Delta_i = \Delta \cdot (\Delta_i / \Delta)$ in
   $\mathbb{F}_2[X_0, \dots, X_{k-1}]$ as well as permutation and scalar-extension identities.
2. **Dickson quotient zero-sum criterion (Theorem 2.4)**: proves that a $k$-dimensional
   $\mathbb{F}_2$-subspace $E$ of a finite characteristic-$2$ field $K$ with basis
   $u_0, \dots, u_{k-1}$ is a zero-sum subspace if and only if $F_k(u_0, \dots, u_{k-1}) = 0$,
   together with its partially specialized form $F_{k, l}(y) = 0$.

## Main declarations

* `Papers.arxiv_2504_21805.mooreDelta`, `Papers.arxiv_2504_21805.mooreDeltaSkip`,
  `Papers.arxiv_2504_21805.dicksonQuotient`, `Papers.arxiv_2504_21805.fkPoly`,
  `Papers.arxiv_2504_21805.specAlgHom`, `Papers.arxiv_2504_21805.fklPoly`,
  `Papers.arxiv_2504_21805.deltaSpec`, `Papers.arxiv_2504_21805.deltaSkipSpec`.
* `Papers.arxiv_2504_21805.mooreDeltaSkip_eq_mul_dicksonQuotient`,
  `Papers.arxiv_2504_21805.mooreDeltaSkip_one_eq`,
  `Papers.arxiv_2504_21805.deltaSkipSpec_one_eq`.
* `Papers.arxiv_2504_21805.theorem_2_4`,
  `Papers.arxiv_2504_21805.theorem_2_4_of_linearIndependent`,
  `Papers.arxiv_2504_21805.eval_fklPoly_eq_zero_iff`.

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 2, eqs. `\eqref{2.3}`–`\eqref{2.5}` & Theorem 2.4:
    `mooreDelta`, `mooreDeltaSkip`, `dicksonQuotient`, `fkPoly`,
    `mooreDeltaSkip_eq_mul_dicksonQuotient`, `mooreDeltaSkip_one_eq`, `theorem_2_4`,
    `theorem_2_4_of_linearIndependent`.
  * Section 3, eq. `\eqref{3.2}`: `specAlgHom`, `fklPoly`, `deltaSpec`, `deltaSkipSpec`,
    `deltaSkipSpec_one_eq`, `eval_fklPoly_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2504_21805

/-! ### 1. Moore Determinants, Dickson Quotients, and Specializations -/

section MooreAndDicksonDefs

/-- The binary Moore determinant polynomial
$\Delta(X_0, \dots, X_{k-1}) \in \mathbb{F}_2[X_0, \dots, X_{k-1}]$. -/
noncomputable def mooreDelta (k : ℕ) : MvPolynomial (Fin k) (ZMod 2) :=
  MvPolynomial.mooreDetPoly (ZMod 2) k

theorem mooreDelta_def (k : ℕ) :
    mooreDelta k = MvPolynomial.mooreDetPoly (ZMod 2) k := by
  rfl

theorem mooreDelta_ne_zero (k : ℕ) : mooreDelta k ≠ 0 :=
  MvPolynomial.mooreDetPoly_ne_zero (ZMod 2) k

/-- The $i$-skipped Moore determinant polynomial
$\Delta_i(X_0, \dots, X_{k-1}) \in \mathbb{F}_2[X_0, \dots, X_{k-1}]$ for $0 \le i \le k$,
obtained by deleting the $2^i$-th power row from the $(k + 1) \times k$ Frobenius Moore matrix. -/
noncomputable def mooreDeltaSkip (k : ℕ) (i : Fin (k + 1)) : MvPolynomial (Fin k) (ZMod 2) :=
  (Matrix.of fun (r j : Fin k) ↦
    (X j : MvPolynomial (Fin k) (ZMod 2)) ^ (2 ^ (i.succAbove r : ℕ))).det

theorem mooreDeltaSkip_def (k : ℕ) (i : Fin (k + 1)) :
    mooreDeltaSkip k i =
      (Matrix.of fun (r j : Fin k) ↦
        (X j : MvPolynomial (Fin k) (ZMod 2)) ^ (2 ^ (i.succAbove r : ℕ))).det := by
  rfl

/-- Exact polynomial quotient $\Delta_i / \Delta \in \mathbb{F}_2[X_0, \dots, X_{k-1}]$ for
$0 \le i \le k$: equals the $i$-th Dickson invariant for $i < k$ and $1$ for $i = k$. -/
noncomputable def dicksonQuotient (k : ℕ) (i : Fin (k + 1)) : MvPolynomial (Fin k) (ZMod 2) :=
  if h : (i : ℕ) < k then MvPolynomial.dicksonInvariant (ZMod 2) k ⟨i, h⟩ else 1

theorem dicksonQuotient_def (k : ℕ) (i : Fin (k + 1)) :
    dicksonQuotient k i =
      if h : (i : ℕ) < k then MvPolynomial.dicksonInvariant (ZMod 2) k ⟨i, h⟩ else 1 := by
  rfl

/-- The polynomial $F_k(X_0, \dots, X_{k-1}) = \Delta_1 / \Delta$ in
$\mathbb{F}_2[X_0, \dots, X_{k-1}]$ for $k \ge 1$ ($F_1 = 1$, and $F_k = c_{\mathbb{F}_2, k, 1}$
for $k \ge 2$). -/
noncomputable def fkPoly (k : ℕ) (hk : 1 ≤ k) : MvPolynomial (Fin k) (ZMod 2) :=
  dicksonQuotient k ⟨1, Nat.succ_le_succ hk⟩

theorem fkPoly_def (k : ℕ) (hk : 1 ≤ k) :
    fkPoly k hk = dicksonQuotient k ⟨1, Nat.succ_le_succ hk⟩ := by
  rfl

theorem fkPoly_eq_dicksonInvariant {k : ℕ} (hk : 2 ≤ k) :
    fkPoly k (by omega) = MvPolynomial.dicksonInvariant (ZMod 2) k ⟨1, hk⟩ := by
  rw [fkPoly, dicksonQuotient, dite_eq_left (by omega : 1 < k)]

theorem fkPoly_one : fkPoly 1 le_rfl = 1 := by
  simp [fkPoly, dicksonQuotient]

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma units_int_cast_charTwo {R : Type*} [Ring R] [CharP R 2] (u : ℤˣ) :
    (u : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [CharTwo.neg_eq]

/-- Permuting variables leaves `mooreDelta` invariant over $\mathbb{F}_2$. -/
theorem rename_mooreDelta {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    rename σ (mooreDelta k) = mooreDelta k := by
  rw [mooreDelta_def, MvPolynomial.mooreDetPoly_def, Matrix.frobeniusMooreDet_def,
    ← AlgHom.coe_toRingHom (rename σ), RingHom.map_det]
  have hmat :
      (rename σ).toRingHom.mapMatrix
          (Matrix.frobeniusMooreMatrix (Fintype.card (ZMod 2))
            (X : Fin k → MvPolynomial (Fin k) (ZMod 2))) =
        (Matrix.frobeniusMooreMatrix (Fintype.card (ZMod 2))
          (X : Fin k → MvPolynomial (Fin k) (ZMod 2))).submatrix id σ := by
    ext r c
    simp [Matrix.frobeniusMooreMatrix_apply]
  change ((rename σ).toRingHom.mapMatrix _).det = _
  rw [hmat, Matrix.det_permute', units_int_cast_charTwo, one_mul]

/-- Permuting variables leaves `mooreDeltaSkip` invariant over $\mathbb{F}_2$. -/
theorem rename_mooreDeltaSkip {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    rename σ (mooreDeltaSkip k i) = mooreDeltaSkip k i := by
  rw [mooreDeltaSkip_def, ← AlgHom.coe_toRingHom (rename σ), RingHom.map_det]
  have hmat :
      (rename σ).toRingHom.mapMatrix
          (Matrix.of fun (r j : Fin k) ↦
            (X j : MvPolynomial (Fin k) (ZMod 2)) ^ (2 ^ (i.succAbove r : ℕ))) =
        (Matrix.of fun (r j : Fin k) ↦
          (X j : MvPolynomial (Fin k) (ZMod 2)) ^ (2 ^ (i.succAbove r : ℕ))).submatrix id σ := by
    ext r c
    simp
  change ((rename σ).toRingHom.mapMatrix _).det = _
  rw [hmat, Matrix.det_permute', units_int_cast_charTwo, one_mul]

private noncomputable def finLastEquiv (k : ℕ) :
    MvPolynomial (Fin (k + 1)) (ZMod 2) ≃ₐ[ZMod 2]
      Polynomial (MvPolynomial (Fin k) (ZMod 2)) :=
  (renameEquiv (ZMod 2) finSuccEquivLast).trans (optionEquivLeft (ZMod 2) (Fin k))

private lemma finLastEquiv_X_castSucc (k : ℕ) (j : Fin k) :
    finLastEquiv k (X j.castSucc) = Polynomial.C (X j) := by
  simp [finLastEquiv]

private lemma finLastEquiv_X_last (k : ℕ) :
    finLastEquiv k (X (Fin.last k)) = Polynomial.X := by
  simp [finLastEquiv]

/-- Universal divisibility identity $\Delta_i = \Delta \cdot (\Delta_i / \Delta)$ in
$\mathbb{F}_2[X_0, \dots, X_{k-1}]$ for all $k \in \mathbb{N}$ and $i : \mathrm{Fin}(k + 1)$. -/
theorem mooreDeltaSkip_eq_mul_dicksonQuotient (k : ℕ) (i : Fin (k + 1)) :
    mooreDeltaSkip k i = mooreDelta k * dicksonQuotient k i := by
  have hlap :
      finLastEquiv k (mooreDelta (k + 1)) =
        ∑ r : Fin (k + 1),
          Polynomial.C (mooreDeltaSkip k r) * Polynomial.X ^ (2 ^ (r : ℕ)) := by
    rw [mooreDelta_def, MvPolynomial.mooreDetPoly_def, Matrix.frobeniusMooreDet_def]
    have hdet := Matrix.det_succ_column
      (Matrix.frobeniusMooreMatrix (Fintype.card (ZMod 2))
        (X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (ZMod 2))) (Fin.last k)
    rw [hdet, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_mul, Matrix.frobeniusMooreMatrix_apply, map_pow, map_pow,
      finLastEquiv_X_last, ZMod.card]
    have hsign : (finLastEquiv k (-1)) ^ (r + Fin.last k : ℕ) = 1 := by
      rw [map_neg, map_one, CharTwo.neg_eq, one_pow]
    have hsub :
        finLastEquiv k
            (((Matrix.frobeniusMooreMatrix 2
              (X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (ZMod 2))).submatrix
              r.succAbove (Fin.last k).succAbove).det) =
          Polynomial.C (mooreDeltaSkip k r) := by
      refine (RingHom.map_det (finLastEquiv k).toRingEquiv.toRingHom _).trans
        ((congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)).trans
          (RingHom.map_det (Polynomial.C : MvPolynomial (Fin k) (ZMod 2) →+* _) _).symm)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.frobeniusMooreMatrix_apply, Fin.succAbove_last]
      change finLastEquiv k (X b.castSucc ^ (2 ^ (r.succAbove a : ℕ))) =
        Polynomial.C (X b ^ (2 ^ (r.succAbove a : ℕ)))
      rw [map_pow, finLastEquiv_X_castSucc, Polynomial.C_pow]
    rw [hsign, one_mul, hsub, mul_comm]
  have hprod :
      finLastEquiv k (mooreDelta (k + 1)) =
        Polynomial.C (mooreDelta k) * MvPolynomial.dicksonSubspacePoly (ZMod 2) k := by
    rw [mooreDelta_def, MvPolynomial.mooreDetPoly_succ_eq (F := ZMod 2) k, map_mul, map_prod,
      MvPolynomial.dicksonSubspacePoly_def]
    congr 1
    · have hren : (finLastEquiv k).toAlgHom.comp (rename Fin.castSucc) =
          IsScalarTower.toAlgHom (ZMod 2) (MvPolynomial (Fin k) (ZMod 2)) _ := by
        apply algHom_ext
        intro j
        simp [finLastEquiv_X_castSucc, Polynomial.algebraMap_eq]
      exact DFunLike.congr_fun hren (MvPolynomial.mooreDetPoly (ZMod 2) k)
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [map_add, finLastEquiv_X_last, map_sum, sub_eq_add_neg, CharTwo.neg_eq]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, finLastEquiv_X_castSucc, Polynomial.smul_C]
  have hexp :
      MvPolynomial.dicksonSubspacePoly (ZMod 2) k =
        Polynomial.X ^ (2 ^ k) +
          ∑ j : Fin k,
            Polynomial.C (MvPolynomial.dicksonInvariant (ZMod 2) k j) *
              Polynomial.X ^ (2 ^ (j : ℕ)) := by
    have hd := MvPolynomial.dicksonSubspacePoly_eq_X_pow_add_sum (ZMod 2) k
    rw [ZMod.card] at hd
    refine hd.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CharTwo.neg_eq, one_pow, one_mul]
  have heq := hlap.symm.trans (hprod.trans (congrArg (Polynomial.C (mooreDelta k) * ·) hexp))
  have hcoeff := congrArg (fun P : Polynomial (MvPolynomial (Fin k) (ZMod 2)) ↦
    P.coeff (2 ^ (i : ℕ))) heq
  have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ m) :=
    Nat.pow_right_injective (by decide : 1 < 2)
  have hlhs :
      (∑ r : Fin (k + 1),
          Polynomial.C (mooreDeltaSkip k r) * Polynomial.X ^ (2 ^ (r : ℕ))).coeff
        (2 ^ (i : ℕ)) = mooreDeltaSkip k i := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro r _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ hne (Fin.ext (hinj h.symm))), mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [hlhs, _root_.mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Finset.mul_sum, Polynomial.finsetSum_coeff] at hcoeff
  by_cases hi : (i : ℕ) < k
  · have hne_k : 2 ^ (i : ℕ) ≠ 2 ^ k := fun h ↦ hi.ne (hinj h)
    rw [ite_eq_right hne_k, mul_zero, zero_add] at hcoeff
    let i₀ : Fin k := ⟨i, hi⟩
    have hrhs :
        (∑ j : Fin k,
            (Polynomial.C (mooreDelta k) *
              (Polynomial.C (MvPolynomial.dicksonInvariant (ZMod 2) k j) *
                Polynomial.X ^ (2 ^ (j : ℕ)))).coeff (2 ^ (i : ℕ))) =
          mooreDelta k * MvPolynomial.dicksonInvariant (ZMod 2) k i₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_self, mul_one]
      · intro j _ hne
        rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (fun h ↦ hne (Fin.ext (hinj h.symm))), mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    rw [hrhs] at hcoeff
    simpa [dicksonQuotient, hi, i₀] using hcoeff
  · have hik : (i : ℕ) = k := by omega
    rw [ite_eq_left (congrArg (2 ^ ·) hik), mul_one] at hcoeff
    have hrhs :
        (∑ j : Fin k,
            (Polynomial.C (mooreDelta k) *
              (Polynomial.C (MvPolynomial.dicksonInvariant (ZMod 2) k j) *
                Polynomial.X ^ (2 ^ (j : ℕ)))).coeff (2 ^ (i : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ (j.is_lt.trans_eq hik.symm).ne' (hinj h)), mul_zero]
    rw [hrhs, add_zero] at hcoeff
    simpa [dicksonQuotient, hi] using hcoeff

/-- Key factorization $\Delta_1 = \Delta \cdot F_k$ for $k \ge 1$. -/
theorem mooreDeltaSkip_one_eq (k : ℕ) (hk : 1 ≤ k) :
    mooreDeltaSkip k ⟨1, Nat.succ_le_succ hk⟩ = mooreDelta k * fkPoly k hk :=
  mooreDeltaSkip_eq_mul_dicksonQuotient k ⟨1, Nat.succ_le_succ hk⟩

/-- Permuting variables leaves `dicksonQuotient` invariant over $\mathbb{F}_2$. -/
theorem rename_dicksonQuotient {k : ℕ} (i : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    rename σ (dicksonQuotient k i) = dicksonQuotient k i := by
  have h1 : rename σ (mooreDeltaSkip k i) = rename σ (mooreDelta k * dicksonQuotient k i) :=
    congrArg (rename σ) (mooreDeltaSkip_eq_mul_dicksonQuotient k i)
  rw [rename_mooreDeltaSkip, map_mul, rename_mooreDelta,
    mooreDeltaSkip_eq_mul_dicksonQuotient k i] at h1
  exact (mul_left_cancel₀ (mooreDelta_ne_zero k) h1).symm

/-- Permuting variables leaves `fkPoly` invariant over $\mathbb{F}_2$. -/
theorem rename_fkPoly {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k)) :
    rename σ (fkPoly k hk) = fkPoly k hk :=
  rename_dicksonQuotient ⟨1, Nat.succ_le_succ hk⟩ σ

/-- Specialization $\mathbb{F}_2$-algebra homomorphism sending $X_0, \dots, X_{k-1} \mapsto
X_0, \dots, X_{k-1}$ and $X_k, \dots, X_{k+l-1} \mapsto u_0, \dots, u_{l-1} \in K$. -/
noncomputable def specAlgHom {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) :
    MvPolynomial (Fin (k + l)) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin k) K :=
  MvPolynomial.aeval
    (fun m : Fin (k + l) ↦
      Fin.addCases (fun j : Fin k ↦ (X j : MvPolynomial (Fin k) K)) (fun r : Fin l ↦ C (u r)) m)

theorem specAlgHom_def {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) :
    specAlgHom k l u =
      MvPolynomial.aeval
        (fun m : Fin (k + l) ↦
          Fin.addCases (fun j : Fin k ↦ (X j : MvPolynomial (Fin k) K))
            (fun r : Fin l ↦ C (u r)) m) := by
  rfl

@[simp]
theorem specAlgHom_X_castAdd {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) (j : Fin k) :
    specAlgHom k l u (X (Fin.castAdd l j)) = X j := by
  simp [specAlgHom]

@[simp]
theorem specAlgHom_X_natAdd {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) (r : Fin l) :
    specAlgHom k l u (X (Fin.natAdd k r)) = C (u r) := by
  simp [specAlgHom]

theorem eval_specAlgHom {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) (y : Fin k → K)
    (P : MvPolynomial (Fin (k + l)) (ZMod 2)) :
    eval y (specAlgHom k l u P) = aeval (Fin.append y u) P := by
  have hcomp : (eval y).comp (specAlgHom k l u).toRingHom =
      (aeval (Fin.append y u)).toRingHom := by
    apply ringHom_ext
    · intro c
      rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp
    · intro m
      refine Fin.addCases (fun j ↦ by simp) (fun r ↦ by simp) m
  exact DFunLike.congr_fun hcomp P

theorem map_specAlgHom {K L : Type*} [CommRing K] [Algebra (ZMod 2) K]
    [CommRing L] [Algebra (ZMod 2) L] (φ : K →+* L)
    (k l : ℕ) (u : Fin l → K) (P : MvPolynomial (Fin (k + l)) (ZMod 2)) :
    (specAlgHom k l u P).map φ = specAlgHom k l (φ ∘ u) P := by
  have hcomp : (MvPolynomial.map φ).comp (specAlgHom k l u).toRingHom =
      (specAlgHom k l (φ ∘ u)).toRingHom := by
    apply ringHom_ext
    · intro c
      rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp
    · intro m
      refine Fin.addCases (fun j ↦ by simp) (fun r ↦ by simp) m
  exact DFunLike.congr_fun hcomp P

/-- The specialized Dickson quotient polynomial
$F_{k, l}(X_0, \dots, X_{k-1}) = F_{k+l}(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1})$. -/
noncomputable def fklPoly {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (hk : 1 ≤ k) (u : Fin l → K) : MvPolynomial (Fin k) K :=
  specAlgHom k l u (fkPoly (k + l) (by omega))

theorem fklPoly_def {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (hk : 1 ≤ k) (u : Fin l → K) :
    fklPoly k l hk u = specAlgHom k l u (fkPoly (k + l) (by omega)) := by
  rfl

/-- The specialized Moore determinant polynomial
$\Delta(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1}) \in K[X_0, \dots, X_{k-1}]$. -/
noncomputable def deltaSpec {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) : MvPolynomial (Fin k) K :=
  specAlgHom k l u (mooreDelta (k + l))

theorem deltaSpec_def {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) :
    deltaSpec k l u = specAlgHom k l u (mooreDelta (k + l)) := by
  rfl

/-- The specialized $i$-skipped Moore determinant polynomial
$\Delta_i(X_0, \dots, X_{k-1}, u_0, \dots, u_{l-1}) \in K[X_0, \dots, X_{k-1}]$. -/
noncomputable def deltaSkipSpec {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) : MvPolynomial (Fin k) K :=
  specAlgHom k l u (mooreDeltaSkip (k + l) i)

theorem deltaSkipSpec_def {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) :
    deltaSkipSpec k l i u = specAlgHom k l u (mooreDeltaSkip (k + l) i) := by
  rfl

theorem map_fklPoly {K L : Type*} [CommRing K] [Algebra (ZMod 2) K]
    [CommRing L] [Algebra (ZMod 2) L] (φ : K →+* L)
    (k l : ℕ) (hk : 1 ≤ k) (u : Fin l → K) :
    (fklPoly k l hk u).map φ = fklPoly k l hk (φ ∘ u) := by
  rw [fklPoly_def, fklPoly_def, map_specAlgHom]

theorem map_deltaSpec {K L : Type*} [CommRing K] [Algebra (ZMod 2) K]
    [CommRing L] [Algebra (ZMod 2) L] (φ : K →+* L)
    (k l : ℕ) (u : Fin l → K) :
    (deltaSpec k l u).map φ = deltaSpec k l (φ ∘ u) := by
  rw [deltaSpec_def, deltaSpec_def, map_specAlgHom]

theorem map_deltaSkipSpec {K L : Type*} [CommRing K] [Algebra (ZMod 2) K]
    [CommRing L] [Algebra (ZMod 2) L] (φ : K →+* L)
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) :
    (deltaSkipSpec k l i u).map φ = deltaSkipSpec k l i (φ ∘ u) := by
  rw [deltaSkipSpec_def, deltaSkipSpec_def, map_specAlgHom]

/-- Specialized factorization $\Delta_1(\dots, u) = \Delta(\dots, u) \cdot F_{k, l}$. -/
theorem deltaSkipSpec_one_eq {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (hk : 1 ≤ k) (u : Fin l → K) :
    deltaSkipSpec k l ⟨1, Nat.succ_le_succ (by omega)⟩ u =
      deltaSpec k l u * fklPoly k l hk u := by
  rw [deltaSkipSpec_def, deltaSpec_def, fklPoly_def, ← map_mul, mooreDeltaSkip_one_eq (k + l)]

private noncomputable def permExtend (k l : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + l)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin l))).trans finSumFinEquiv)

private lemma rename_specAlgHom {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) (σ : Equiv.Perm (Fin k))
    (P : MvPolynomial (Fin (k + l)) (ZMod 2)) :
    rename σ (specAlgHom k l u P) = specAlgHom k l u (rename (permExtend k l σ) P) := by
  have hcomm : (rename σ).toRingHom.comp (specAlgHom k l u).toRingHom =
      (specAlgHom k l u).toRingHom.comp (rename (permExtend k l σ)).toRingHom := by
    apply ringHom_ext
    · intro c
      rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp
    · intro m
      refine Fin.addCases (fun j ↦ by simp [permExtend]) (fun r ↦ by simp [permExtend]) m
  exact DFunLike.congr_fun hcomm P

theorem rename_deltaSpec {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (u : Fin l → K) (σ : Equiv.Perm (Fin k)) :
    rename σ (deltaSpec k l u) = deltaSpec k l u := by
  rw [deltaSpec_def, rename_specAlgHom, rename_mooreDelta]

theorem rename_deltaSkipSpec {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (i : Fin (k + l + 1)) (u : Fin l → K) (σ : Equiv.Perm (Fin k)) :
    rename σ (deltaSkipSpec k l i u) = deltaSkipSpec k l i u := by
  rw [deltaSkipSpec_def, rename_specAlgHom, rename_mooreDeltaSkip]

theorem rename_fklPoly {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (k l : ℕ) (hk : 1 ≤ k) (u : Fin l → K) (σ : Equiv.Perm (Fin k)) :
    rename σ (fklPoly k l hk u) = fklPoly k l hk u := by
  rw [fklPoly_def, rename_specAlgHom, rename_fkPoly]

end MooreAndDicksonDefs

/-! ### 2. Dickson Quotient Zero-Sum Criterion (Theorem 2.4) -/

section Theorem24

private lemma coeff_one_prod_one_add_mul_X {K : Type*} [CommRing K]
    (S : Finset K) (f : K → K) :
    (∏ x ∈ S, (Polynomial.C 1 + Polynomial.C (f x) * Polynomial.X)).coeff 1 = ∑ x ∈ S, f x ∧
      (∏ x ∈ S, (Polynomial.C 1 + Polynomial.C (f x) * Polynomial.X)).eval 0 = 1 := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.eval_mul, ih.2, mul_one]
    have ha0 : (Polynomial.C 1 + Polynomial.C (f a) * Polynomial.X).eval 0 = 1 := by simp
    refine ⟨?_, ha0⟩
    set Q : Polynomial K := ∏ x ∈ s, (Polynomial.C 1 + Polynomial.C (f x) * Polynomial.X)
    have hs0 : Q.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ih.2]
    have hmul : (Polynomial.C (1 : K) + Polynomial.C (f a) * Polynomial.X) * Q =
        Q + Polynomial.C (f a) * (Polynomial.X * Q) := by
      rw [map_one]
      ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      ih.1, hs0, mul_one, add_comm]

private lemma coeff_two_subspacePolynomial {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (E : Submodule (ZMod 2) K) :
    ∃ c₀ : K, c₀ ≠ 0 ∧
      E.subspacePolynomial.coeff 2 =
        c₀ * ∑ x ∈ (Set.toFinite {x : K | x ∈ E ∧ x ≠ 0}).toFinset, x⁻¹ := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype E := Fintype.ofFinite E
  let S_E : Finset K := (Set.toFinite (E : Set K)).toFinset
  let S₀ : Finset K := (Set.toFinite {x : K | x ∈ E ∧ x ≠ 0}).toFinset
  refine ⟨∏ x ∈ S₀, x, Finset.prod_ne_zero_iff.mpr fun x hx ↦ ((Set.Finite.mem_toFinset _).mp hx).2,
    ?_⟩
  have hP_prod : E.subspacePolynomial = ∏ x ∈ S_E, (Polynomial.X - Polynomial.C x) := by
    rw [Submodule.subspacePolynomial_eq_prod]
    exact Finset.prod_bij (fun (x : E) _ ↦ (x : K))
      (fun x _ ↦ (Set.Finite.mem_toFinset _).mpr x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Set.Finite.mem_toFinset _).mp hy⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hS_split : insert (0 : K) S₀ = S_E := by
    ext x
    simp only [Finset.mem_insert, S₀, S_E, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      SetLike.mem_coe]
    by_cases hx0 : x = 0
    · subst hx0; simp [E.zero_mem]
    · simp [hx0]
  have h0_not : (0 : K) ∉ S₀ := by simp [S₀]
  have hP_X : E.subspacePolynomial =
      Polynomial.X * ∏ x ∈ S₀, (Polynomial.X - Polynomial.C x) := by
    rw [hP_prod, ← hS_split, Finset.prod_insert h0_not, map_zero, sub_zero]
  have hfactor : ∀ x ∈ S₀,
      (Polynomial.X - Polynomial.C x : Polynomial K) =
        Polynomial.C x * (Polynomial.C 1 + Polynomial.C x⁻¹ * Polynomial.X) := fun x hx ↦ by
    have hx0 : x ≠ 0 := ((Set.Finite.mem_toFinset _).mp hx).2
    rw [mul_add, ← Polynomial.C_mul, mul_one, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hx0, map_one, one_mul, add_comm, sub_eq_add_neg, CharTwo.neg_eq]
  have hQ_eq : (∏ x ∈ S₀, (Polynomial.X - Polynomial.C x : Polynomial K)) =
      Polynomial.C (∏ x ∈ S₀, x) *
        ∏ x ∈ S₀, (Polynomial.C 1 + Polynomial.C x⁻¹ * Polynomial.X) := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, map_prod]
  rw [hP_X, hQ_eq, mul_comm Polynomial.X _, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
    (coeff_one_prod_one_add_mul_X S₀ (fun x : K ↦ x⁻¹)).1]

/-- **Theorem 2.4** (Carlet 2025, Proposition 8; Carlet–Hou §4):
a $k$-dimensional $\mathbb{F}_2$-subspace $E$ of a finite characteristic-$2$ field $K$ is a
zero-sum subspace if and only if $F_k(u_0, \dots, u_{k-1}) = 0$, where $u_0, \dots, u_{k-1}$ is any
basis of $E$. -/
theorem theorem_2_4 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) (E : Submodule (ZMod 2) K)
    (b : Module.Basis (Fin k) (ZMod 2) E) :
    FiniteField.IsZeroSumSubspace E ↔
      MvPolynomial.aeval (fun j : Fin k ↦ (b j : K)) (fkPoly k hk) = 0 := by
  classical
  have : CharP K 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) K)) 2
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype E := Fintype.ofFinite E
  let u : Fin k → K := fun j ↦ (b j : K)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hdim : Module.finrank (ZMod 2) E = 1 := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [fkPoly_one, map_one]
    simp only [one_ne_zero, iff_false]
    exact FiniteField.not_isZeroSumSubspace_of_finrank_eq_one hdim
  · let φ : MvPolynomial (Fin k) (ZMod 2) →+* K := (MvPolynomial.aeval u).toRingHom
    have hsub_map : (MvPolynomial.dicksonSubspacePoly (ZMod 2) k).map φ =
        E.subspacePolynomial := by
      rw [MvPolynomial.dicksonSubspacePoly_def, Submodule.subspacePolynomial_eq_prod,
        Polynomial.map_prod]
      let eE : (Fin k → ZMod 2) ≃ E := b.equivFun.toEquiv.symm
      refine Fintype.prod_equiv eE _ _ fun v ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      refine (map_sum φ _ _).trans ?_
      dsimp only [eE]
      change ∑ x, φ (v x • X x) = (b.equivFun.symm v : K)
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
      simp [φ, u]
    have hcoeff2 : E.subspacePolynomial.coeff 2 = MvPolynomial.aeval u (fkPoly k hk) := by
      rw [← hsub_map, Polynomial.coeff_map, fkPoly_eq_dicksonInvariant hk2]
      have hd := congrArg (fun P : Polynomial (MvPolynomial (Fin k) (ZMod 2)) ↦ P.coeff 2)
        (MvPolynomial.dicksonSubspacePoly_eq_X_pow_add_sum (ZMod 2) k)
      rw [ZMod.card, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ by
          have hlt : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hk2
          omega),
        zero_add, Polynomial.finsetSum_coeff] at hd
      have hsum2 :
          (∑ i : Fin k,
              (Polynomial.C ((-1 : MvPolynomial (Fin k) (ZMod 2)) ^ (k - (i : ℕ)) *
                MvPolynomial.dicksonInvariant (ZMod 2) k i) *
                Polynomial.X ^ (2 ^ (i : ℕ))).coeff 2) =
            MvPolynomial.dicksonInvariant (ZMod 2) k ⟨1, hk2⟩ := by
        rw [Finset.sum_eq_single ⟨1, hk2⟩]
        · rw [Polynomial.coeff_C_mul, CharTwo.neg_eq, one_pow, one_mul]
          simp
        · intro i _ hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (fun h ↦ hne (Fin.ext ((Nat.pow_right_injective (by decide : 1 < 2))
              (h.symm.trans (by decide : 2 ^ 1 = 2))))),
            mul_zero]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      rw [hsum2] at hd
      rw [hd]
      rfl
    obtain ⟨c₀, hc₀, hsub_c2⟩ := coeff_two_subspacePolynomial E
    rw [FiniteField.isZeroSumSubspace_iff_sum_ne_zero, ← hcoeff2, hsub_c2]
    exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hc₀⟩

/-- Basis-tuple form of Theorem 2.4. -/
theorem theorem_2_4_of_linearIndependent {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) {u : Fin k → K} (hu : LinearIndependent (ZMod 2) u) :
    FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u)) ↔
      MvPolynomial.aeval u (fkPoly k hk) = 0 := by
  let b : Module.Basis (Fin k) (ZMod 2) (Submodule.span (ZMod 2) (Set.range u)) :=
    Module.Basis.span hu
  have hb : (fun j : Fin k ↦ (b j : K)) = u :=
    funext fun j ↦ congrArg Subtype.val (Module.Basis.span_apply hu j)
  have hth := theorem_2_4 hk (Submodule.span (ZMod 2) (Set.range u)) b
  rwa [hb] at hth

/-- Evaluation of $F_{k, l}$ at $y \in K^k$ vanishes if and only if $(y, u)$ spans a zero-sum
subspace (when $(y, u)$ is $\mathbb{F}_2$-linearly independent). -/
theorem eval_fklPoly_eq_zero_iff {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k l : ℕ} (hk : 1 ≤ k) {u : Fin l → K} {y : Fin k → K}
    (hyu : LinearIndependent (ZMod 2) (Fin.append y u)) :
    eval y (fklPoly k l hk u) = 0 ↔
      FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range (Fin.append y u))) := by
  rw [fklPoly, eval_specAlgHom, ← theorem_2_4_of_linearIndependent (by omega) hyu]

end Theorem24

end Papers.arxiv_2504_21805
