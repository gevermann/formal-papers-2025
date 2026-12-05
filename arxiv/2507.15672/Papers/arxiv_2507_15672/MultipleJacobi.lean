module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.HermitePade
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2507_15672.PowerSeriesPade

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multiple Hadamard Determinant, Theorem 2, and Quite Perfect Systems

Formalization of Section 1.2 (Subsection "Generalization of Jacobi's theorem") of Starovoitov,
Kruglikov, and Osnach (`arXiv:2507.15672`), proved under standard Lean axioms.

## Main declarations

* `multipleHadamardBlock`, `multipleHadamardMatrix`, `hermiteLexEquiv`, `multipleHadamardDet`:
  lexicographically stacked block Hadamard determinant $H_{n,\vec{m}}(f)$ and its sign bridge
  to `PowerSeries.hermiteHadamardDet`.
* `hermite_jacobi_exists_and_eq_pade`, `hermiteJacobi_zero_mVec`: Theorem 2 (multiple analogue of
  Jacobi's theorem) and the $\vec{m} = 0$ case.
* `IsQuitePerfect`, `hermiteHadamardDet_ne_zero_of_isQuitePerfect`,
  `isHermiteJacobiApprox_of_isQuitePerfect`: Definition 4 and Corollary 1.
-/

public section

open scoped Matrix Polynomial PowerSeries BigOperators

namespace Papers.arxiv_2507_15672

section MultipleJacobi

variable {R : Type*} [CommRing R]

private lemma unit_mul_ne_zero_iff' (u : Rˣ) (a : R) : (u : R) * a ≠ 0 ↔ a ≠ 0 :=
  not_congr ⟨fun h ↦ by
    simpa [← mul_assoc] using congrArg (fun x ↦ ((u⁻¹ : Rˣ) : R) * x) h, fun h ↦ by simp [h]⟩

private lemma rat_powerSeries_eq_of_smul' {K : Type*} [Field K] {P₀ Q₀ P Q : K[X]} {c : K}
    (hc : c ≠ 0) (hQ₀ : Q₀.eval 0 ≠ 0) (hQ_eq : Q = c • Q₀) (hP_eq : P = c • P₀) :
    (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = (P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹ := by
  have hc0 : PowerSeries.constantCoeff (Q₀ : K⟦X⟧) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hcQ : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, hQ_eq, Polynomial.eval_smul, smul_eq_mul]
    exact mul_ne_zero hc hQ₀
  have hPcoe : (P : K⟦X⟧) = PowerSeries.C c * (P₀ : K⟦X⟧) := by
    rw [hP_eq, Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C]
  have hQcoe : (Q : K⟦X⟧) = PowerSeries.C c * (Q₀ : K⟦X⟧) := by
    rw [hQ_eq, Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C]
  calc
    (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = ((PowerSeries.C c * (P₀ : K⟦X⟧)) * (Q : K⟦X⟧)⁻¹) *
        ((Q₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹) := by
        rw [hPcoe, PowerSeries.mul_inv_cancel _ hc0, mul_one]
    _ = ((P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹) *
          ((PowerSeries.C c * (Q₀ : K⟦X⟧)) * (Q : K⟦X⟧)⁻¹) := by ring
    _ = (P₀ : K⟦X⟧) * (Q₀ : K⟦X⟧)⁻¹ := by
        rw [← hQcoe, PowerSeries.mul_inv_cancel _ hcQ, mul_one]

/-- The $j$-th block $H^j$ of $H_{n,\vec{m}}(f)$: an $m_j \times m$ matrix with `(r, c)`-entry
`intCoeff (f j) (n - m_j + 1 + r + c)`. -/
noncomputable def multipleHadamardBlock {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : Matrix (Fin (mVec j)) (Fin (PowerSeries.multiIndexOrder mVec)) R :=
  Matrix.of fun r c ↦
    PowerSeries.intCoeff (f j) ((n : ℤ) - (mVec j : ℤ) + 1 + (r.1 : ℤ) + (c.1 : ℤ))

theorem multipleHadamardBlock_def {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    multipleHadamardBlock f n mVec j = Matrix.of fun r c ↦
      PowerSeries.intCoeff (f j) ((n : ℤ) - (mVec j : ℤ) + 1 + (r.1 : ℤ) + (c.1 : ℤ)) := by rfl

@[simp, grind =]
theorem multipleHadamardBlock_apply {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (r : Fin (mVec j)) (c : Fin (PowerSeries.multiIndexOrder mVec)) :
    multipleHadamardBlock f n mVec j r c =
      PowerSeries.intCoeff (f j) ((n : ℤ) - (mVec j : ℤ) + 1 + (r.1 : ℤ) + (c.1 : ℤ)) := by rfl

/-- The stacked block matrix $H_{n,\vec{m}}(f)$ indexed by `PowerSeries.HermiteRowIndex mVec`
(so blocks with `mVec j = 0` contribute zero rows) and `Fin (PowerSeries.multiIndexOrder mVec)`.
-/
noncomputable def multipleHadamardMatrix {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) :
    Matrix (PowerSeries.HermiteRowIndex mVec) (Fin (PowerSeries.multiIndexOrder mVec)) R :=
  Matrix.of fun i c ↦ multipleHadamardBlock f n mVec i.1 i.2 c

theorem multipleHadamardMatrix_def {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    multipleHadamardMatrix f n mVec =
      Matrix.of fun (i : PowerSeries.HermiteRowIndex mVec) c ↦
        multipleHadamardBlock f n mVec i.1 i.2 c := by rfl

@[simp, grind =]
theorem multipleHadamardMatrix_apply {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ)
    (i : PowerSeries.HermiteRowIndex mVec) (c : Fin (PowerSeries.multiIndexOrder mVec)) :
    multipleHadamardMatrix f n mVec i c =
      PowerSeries.intCoeff (f i.1)
        ((n : ℤ) - (mVec i.1 : ℤ) + 1 + (i.2.1 : ℤ) + (c.1 : ℤ)) := by rfl

/-- Lexicographic equivalence `HermiteRowIndex mVec ≃ Fin (multiIndexOrder mVec)` stacking
blocks `0, 1, ..., k - 1` in order. -/
noncomputable def hermiteLexEquiv {k : ℕ} (mVec : Fin k → ℕ) :
    PowerSeries.HermiteRowIndex mVec ≃ Fin (PowerSeries.multiIndexOrder mVec) :=
  finSigmaFinEquiv.trans (finCongr (PowerSeries.multiIndexOrder_def mVec).symm)

theorem hermiteLexEquiv_def {k : ℕ} (mVec : Fin k → ℕ) :
    hermiteLexEquiv mVec =
      finSigmaFinEquiv.trans (finCongr (PowerSeries.multiIndexOrder_def mVec).symm) := by rfl

@[simp, grind =]
theorem hermiteLexEquiv_apply_val {k : ℕ} (mVec : Fin k → ℕ)
    (i : PowerSeries.HermiteRowIndex mVec) :
    (hermiteLexEquiv mVec i : ℕ) = (finSigmaFinEquiv i : ℕ) := by rw [hermiteLexEquiv_def]; rfl

/-- The multiple Hadamard determinant $H_{n,\vec{m}}(f)$, stacking blocks $H^1, \dots, H^k$
in lexicographic order. -/
noncomputable def multipleHadamardDet {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) : R :=
  ((multipleHadamardMatrix f n mVec).submatrix (hermiteLexEquiv mVec).symm id).det

theorem multipleHadamardDet_def {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ) (mVec : Fin k → ℕ) :
    multipleHadamardDet f n mVec =
      ((multipleHadamardMatrix f n mVec).submatrix (hermiteLexEquiv mVec).symm id).det := by rfl

/-- Bridge between `multipleHadamardDet` and `PowerSeries.hermiteHadamardDet`: they agree up to
the sign of the row permutation between `hermiteLexEquiv` and `PowerSeries.hermiteRowEquiv`. -/
theorem multipleHadamardDet_eq_sign_mul_hermiteHadamardDet {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) :
    let σ : Equiv.Perm (Fin (PowerSeries.multiIndexOrder mVec)) :=
      (PowerSeries.hermiteRowEquiv mVec).symm.trans (hermiteLexEquiv mVec)
    multipleHadamardDet f n mVec =
      ((Equiv.Perm.sign σ : ℤ) : R) * PowerSeries.hermiteHadamardDet f n mVec := by
  intro σ
  have hsub : ((multipleHadamardMatrix f n mVec).submatrix
      (hermiteLexEquiv mVec).symm id).submatrix σ id =
        PowerSeries.hermiteHadamardMatrix f n mVec := by
    ext i c
    have hσ : (hermiteLexEquiv mVec).symm (σ i) = (PowerSeries.hermiteRowEquiv mVec).symm i := by
      simp [σ]
    change multipleHadamardMatrix f n mVec ((hermiteLexEquiv mVec).symm (σ i)) c =
      PowerSeries.hermiteFMatrix f n mVec ((PowerSeries.hermiteRowEquiv mVec).symm i) c.castSucc
    rw [hσ, multipleHadamardMatrix_apply, PowerSeries.hermiteFMatrix_apply, Fin.val_castSucc]
  have hperm := Matrix.det_permute σ
    ((multipleHadamardMatrix f n mVec).submatrix (hermiteLexEquiv mVec).symm id)
  rw [hsub] at hperm
  have hsq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    multipleHadamardDet f n mVec = (((Equiv.Perm.sign σ : ℤ) : R) *
        ((Equiv.Perm.sign σ : ℤ) : R)) * ((multipleHadamardMatrix f n mVec).submatrix
          (hermiteLexEquiv mVec).symm id).det := by rw [multipleHadamardDet_def, hsq, one_mul]
    _ = ((Equiv.Perm.sign σ : ℤ) : R) * PowerSeries.hermiteHadamardDet f n mVec := by
        rw [mul_assoc, ← hperm]; rfl

/-- Over any commutative ring, `multipleHadamardDet f n mVec ≠ 0` iff
`PowerSeries.hermiteHadamardDet f n mVec ≠ 0`. -/
theorem multipleHadamardDet_ne_zero_iff {k : ℕ} (f : Fin k → R⟦X⟧) (n : ℕ)
    (mVec : Fin k → ℕ) :
    multipleHadamardDet f n mVec ≠ 0 ↔ PowerSeries.hermiteHadamardDet f n mVec ≠ 0 := by
  rw [multipleHadamardDet_eq_sign_mul_hermiteHadamardDet]
  exact unit_mul_ne_zero_iff' (Units.map (Int.castRingHom R).toMonoidHom
    (Equiv.Perm.sign ((PowerSeries.hermiteRowEquiv mVec).symm.trans (hermiteLexEquiv mVec)))) _

/-- For `k = 1`, `multipleHadamardDet` coincides with `jacobiHankelDet`. -/
theorem multipleHadamardDet_single (f : Fin 1 → R⟦X⟧) (n : ℕ) (mVec : Fin 1 → ℕ) :
    multipleHadamardDet f n mVec = jacobiHankelDet (f 0) n (mVec 0) := by
  have hm : PowerSeries.multiIndexOrder mVec = mVec 0 := by simp [PowerSeries.multiIndexOrder_def]
  let e : Fin (PowerSeries.multiIndexOrder mVec) ≃ Fin (mVec 0) := finCongr hm
  rw [multipleHadamardDet_def, jacobiHankelDet_def, ← Matrix.det_reindex_self e]
  congr 1; ext r c
  have hr : (hermiteLexEquiv mVec).symm (e.symm r) = ⟨0, r⟩ := by
    rw [Equiv.symm_apply_eq]; ext
    rw [hermiteLexEquiv_apply_val, finSigmaFinEquiv_one]; simp [e]
  change multipleHadamardMatrix f n mVec ((hermiteLexEquiv mVec).symm (e.symm r)) (e.symm c) =
    jacobiHankelMatrix (f 0) n (mVec 0) r c
  rw [hr]; simp [e]

/-- For `k ≥ 1` and `mVec = (m₁, 0, ..., 0)`, `multipleHadamardDet` coincides with
`jacobiHankelDet (f 0) n m₁`. -/
theorem multipleHadamardDet_single_zero {k : ℕ} (hk : 0 < k) (f : Fin k → R⟦X⟧) (n m₁ : ℕ) :
    multipleHadamardDet f n (fun j ↦ if j = ⟨0, hk⟩ then m₁ else 0) =
      jacobiHankelDet (f ⟨0, hk⟩) n m₁ := by
  let mVec : Fin k → ℕ := fun j ↦ if j = ⟨0, hk⟩ then m₁ else 0
  have hm : PowerSeries.multiIndexOrder mVec = m₁ := by simp [PowerSeries.multiIndexOrder_def, mVec]
  let e : Fin (PowerSeries.multiIndexOrder mVec) ≃ Fin m₁ := finCongr hm
  rw [multipleHadamardDet_def, jacobiHankelDet_def, ← Matrix.det_reindex_self e]
  congr 1; ext r c
  have hr : (hermiteLexEquiv mVec).symm (e.symm r) = ⟨⟨0, hk⟩, r⟩ := by
    rw [Equiv.symm_apply_eq]; ext
    rw [hermiteLexEquiv_apply_val, finSigmaFinEquiv_apply]; simp [e]
  change multipleHadamardMatrix f n mVec ((hermiteLexEquiv mVec).symm (e.symm r)) (e.symm c) =
    jacobiHankelMatrix (f ⟨0, hk⟩) n m₁ r c
  rw [hr]; simp [mVec, e]

/-- **Theorem 2 (Multiple analogue of Jacobi's theorem)**: when `hermiteHadamardDet f n mVec ≠ 0`
(equivalently `multipleHadamardDet f n mVec ≠ 0`), Hermite–Jacobi approximants exist via
`hermiteNumPoly`/`hermiteDenPoly` and coincide up to a nonzero scalar with every Hermite–Padé
approximant `(P, Q)`. -/
theorem hermite_jacobi_exists_and_eq_pade {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧)
    (n : ℕ) (mVec : Fin k → ℕ) (hdet : PowerSeries.hermiteHadamardDet f n mVec ≠ 0) :
    PowerSeries.IsHermiteJacobiApprox f n mVec
        (PowerSeries.hermiteNumPoly f n mVec) (PowerSeries.hermiteDenPoly f n mVec) ∧
      ∀ {P : Fin k → K[X]} {Q : K[X]}, PowerSeries.IsHermitePadeApprox f n mVec P Q →
        PowerSeries.IsHermiteJacobiApprox f n mVec P Q ∧ Q.eval 0 ≠ 0 ∧
          Q = (Q.eval 0 / PowerSeries.hermiteHadamardDet f n mVec) •
            PowerSeries.hermiteDenPoly f n mVec ∧
          (∀ j : Fin k, P j = (Q.eval 0 / PowerSeries.hermiteHadamardDet f n mVec) •
            PowerSeries.hermiteNumPoly f n mVec j) ∧
          ∀ j : Fin k, (P j : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ =
            (PowerSeries.hermiteNumPoly f n mVec j : K⟦X⟧) *
              (PowerSeries.hermiteDenPoly f n mVec : K⟦X⟧)⁻¹ := by
  refine ⟨PowerSeries.isHermiteJacobiApprox_hermiteNumPoly_hermiteDenPoly f n mVec
    (isUnit_iff_ne_zero.mpr hdet), fun {P Q} hPQ ↦ ?_⟩
  rcases PowerSeries.hermitePade_eq_smul_hermiteDen_and_num f n mVec hdet hPQ with
    ⟨hQ0, hQ_eq, hP_eq⟩
  have hc0 : Q.eval 0 / PowerSeries.hermiteHadamardDet f n mVec ≠ 0 := div_ne_zero hQ0 hdet
  have hD0 : (PowerSeries.hermiteDenPoly f n mVec).eval 0 ≠ 0 := by
    rw [PowerSeries.eval_zero_hermiteDenPoly]; exact hdet
  refine ⟨PowerSeries.isHermiteJacobiApprox_of_isHermitePadeApprox_of_det_ne_zero f n mVec
    hdet hPQ, hQ0, hQ_eq, hP_eq, fun j ↦ rat_powerSeries_eq_of_smul' hc0 hD0 hQ_eq (hP_eq j)⟩

/-- **Zero multi-index case (`\vec{m} = 0`)**: when `mVec = 0`, the Hermite–Jacobi
approximation has denominator `1` and numerators equal to the `n`-th partial sums of `f j`,
coinciding up to a nonzero scalar with every Hermite–Padé approximant. -/
theorem hermiteJacobi_zero_mVec {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧) (n : ℕ) :
    let P₀ : Fin k → K[X] := fun j ↦
      ∑ l ∈ Finset.range (n + 1), Polynomial.C ((f j).coeff l) * Polynomial.X ^ l
    PowerSeries.IsHermiteJacobiApprox f n 0 P₀ 1 ∧
      ∀ {P : Fin k → K[X]} {Q : K[X]}, PowerSeries.IsHermitePadeApprox f n 0 P Q →
        PowerSeries.IsHermiteJacobiApprox f n 0 P Q ∧ Q.eval 0 ≠ 0 ∧
          Q = Q.eval 0 • (1 : K[X]) ∧ (∀ j : Fin k, P j = Q.eval 0 • P₀ j) ∧
          ∀ j : Fin k, (P j : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ = (P₀ j : K⟦X⟧) := by
  intro P₀
  have hm0 : PowerSeries.multiIndexOrder (0 : Fin k → ℕ) = 0 := by
    simp [PowerSeries.multiIndexOrder_def]
  have hn0 : ∀ j : Fin k, PowerSeries.hermiteNumDeg n 0 j = n := fun j ↦ by
    simp [PowerSeries.hermiteNumDeg_def, hm0]
  have hP₀_deg : ∀ j : Fin k, (P₀ j).natDegree ≤ n := fun j ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l hl ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by rw [Finset.mem_range] at hl; omega))⟩
  have hP₀_coeff : ∀ j : Fin k, ∀ l ≤ n, (P₀ j).coeff l = (f j).coeff l := fun j l hl ↦ by
    dsimp [P₀]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single l]
    · simp
    · intro r _ hne; simp [Polynomial.lcoeff_apply, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnot
  have hHJ₀ : PowerSeries.IsHermiteJacobiApprox f n 0 P₀ 1 := by
    rw [PowerSeries.isHermiteJacobiApprox_iff_field, hm0]
    refine ⟨by simp, fun j ↦ by rw [hn0]; exact hP₀_deg j, by simp, fun j l hl ↦ ?_⟩
    rw [map_sub, Polynomial.coe_one, one_mul, Polynomial.coeff_coe, hP₀_coeff j l hl, sub_self]
  refine ⟨hHJ₀, fun {P Q} hPQ ↦ ?_⟩
  rw [PowerSeries.isHermitePadeApprox_iff, hm0] at hPQ
  rcases hPQ with ⟨hQne, hQdeg, hPdeg, hvan⟩
  have hQ_eq : Q = Polynomial.C (Q.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQdeg)
  have hQ0 : Q.eval 0 ≠ 0 := fun h0 ↦ hQne (by rw [hQ_eq, h0, Polynomial.C_0])
  have hP_eq : ∀ j : Fin k, P j = Q.eval 0 • P₀ j := fun j ↦ by
    ext l; by_cases hl : l ≤ n
    · have hv := hvan j l hl; rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at hv
      have hQcoe : (Q : K⟦X⟧) = PowerSeries.C (Q.eval 0) := by
        conv_lhs => rw [hQ_eq]
        rw [Polynomial.coe_C]
      rw [hQcoe, PowerSeries.coeff_C_mul] at hv
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← hv, hP₀_coeff j l hl]
    · have hlt : n < l := not_le.mp hl
      have hP_lt : (P j).natDegree < l := by
        have := hPdeg j; rw [hn0] at this; exact lt_of_le_of_lt this hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hP_lt, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP₀_deg j) hlt), mul_zero]
  have hQ_smul : Q = Q.eval 0 • (1 : K[X]) := by rw [Polynomial.smul_eq_C_mul, mul_one]; exact hQ_eq
  refine ⟨by rw [PowerSeries.isHermiteJacobiApprox_iff_field, hm0]; exact ⟨hQdeg, hPdeg, hQ0, hvan⟩,
    hQ0, hQ_smul, hP_eq, fun j ↦ ?_⟩
  simpa using rat_powerSeries_eq_of_smul' hQ0 (by simp : (1 : K[X]).eval 0 ≠ 0) hQ_smul (hP_eq j)

/-- **Definition 4**: a system `f : Fin k → K⟦X⟧` is *quite perfect* if for every
multi-index `(n, mVec)` and every Hermite–Padé solution `(P, Q)`, one has `deg Q = m`,
`deg (P j) = n_j`, and `IsCoprime Q (P j)` for all `j`. -/
def IsQuitePerfect {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧) : Prop :=
  ∀ (n : ℕ) (mVec : Fin k → ℕ) (P : Fin k → K[X]) (Q : K[X]),
    PowerSeries.IsHermitePadeApprox f n mVec P Q →
      Q.natDegree = PowerSeries.multiIndexOrder mVec ∧
        (∀ j : Fin k, (P j).natDegree = PowerSeries.hermiteNumDeg n mVec j) ∧
        ∀ j : Fin k, IsCoprime Q (P j)

theorem isQuitePerfect_def {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧) :
    IsQuitePerfect f =
      (∀ (n : ℕ) (mVec : Fin k → ℕ) (P : Fin k → K[X]) (Q : K[X]),
        PowerSeries.IsHermitePadeApprox f n mVec P Q →
          Q.natDegree = PowerSeries.multiIndexOrder mVec ∧
            (∀ j : Fin k, (P j).natDegree = PowerSeries.hermiteNumDeg n mVec j) ∧
            ∀ j : Fin k, IsCoprime Q (P j)) := by rfl

@[simp, grind =]
theorem isQuitePerfect_iff {K : Type*} [Field K] {k : ℕ} (f : Fin k → K⟦X⟧) :
    IsQuitePerfect f ↔
      ∀ (n : ℕ) (mVec : Fin k → ℕ) (P : Fin k → K[X]) (Q : K[X]),
        PowerSeries.IsHermitePadeApprox f n mVec P Q →
          Q.natDegree = PowerSeries.multiIndexOrder mVec ∧
            (∀ j : Fin k, (P j).natDegree = PowerSeries.hermiteNumDeg n mVec j) ∧
            ∀ j : Fin k, IsCoprime Q (P j) := by rfl

private lemma coe_finset_sum_poly {ι : Type*} {K : Type*} [Field K] (s : Finset ι)
    (g : ι → K[X]) : ((∑ i ∈ s, g i : K[X]) : K⟦X⟧) = ∑ i ∈ s, (g i : K⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma coe_X_pow_poly {K : Type*} [Field K] (d : ℕ) :
    ((Polynomial.X ^ d : K[X]) : K⟦X⟧) = PowerSeries.X ^ d := by
  induction d with
  | zero => simp [Polynomial.coe_one]
  | succ d ih => simp [pow_succ, Polynomial.coe_mul, ih, Polynomial.coe_X]

/-- If `f` is quite perfect, then `hermiteHadamardDet f n mVec ≠ 0` (and hence
`multipleHadamardDet f n mVec ≠ 0`) for every multi-index `(n, mVec)`. -/
theorem hermiteHadamardDet_ne_zero_of_isQuitePerfect {K : Type*} [Field K] {k : ℕ}
    {f : Fin k → K⟦X⟧} (hf : IsQuitePerfect f) (n : ℕ) (mVec : Fin k → ℕ) :
    PowerSeries.hermiteHadamardDet f n mVec ≠ 0 := by
  intro hdet
  set m := PowerSeries.multiIndexOrder mVec
  set H := PowerSeries.hermiteHadamardMatrix f n mVec
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    have h1 : H.det = 1 := by rw [← Matrix.det_reindex_self (finCongr hm_eq), Matrix.det_isEmpty]
    have hdet' : H.det = 0 := hdet
    rw [h1] at hdet'; exact one_ne_zero hdet'
  have hk_pos : 0 < k := by
    by_contra hk0; have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0; subst hk_eq
    have hm0' : m = 0 := by simp [m, PowerSeries.multiIndexOrder_def]
    exact hm_pos.ne' hm0'
  let j₀ : Fin k := ⟨0, hk_pos⟩
  obtain ⟨u, hu_ne, hHu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let Q : K[X] := ∑ c : Fin m, Polynomial.C (u c) * Polynomial.X ^ (m - c.1)
  let P : Fin k → K[X] := fun j ↦
    ∑ p ∈ Finset.range (PowerSeries.hermiteNumDeg n mVec j + 1),
      Polynomial.C (((Q : K⟦X⟧) * f j).coeff p) * Polynomial.X ^ p
  have hQ_coeff : ∀ d : ℕ, Q.coeff d = ∑ c : Fin m, if m - c.1 = d then u c else 0 := fun d ↦ by
    dsimp [Q]; rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m - c.1 = d
    · simp [h]
    · simp [h, Ne.symm h]
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hu_ne <| by
    ext c; have hcd := congrArg (fun p : K[X] ↦ p.coeff (m - c.1)) hQ0
    rw [hQ_coeff, Polynomial.coeff_zero, Finset.sum_eq_single c] at hcd
    · simpa using hcd
    · intro c' _ hne; have : m - c'.1 ≠ m - c.1 := fun heq ↦ hne (by
        ext; have hc := c.isLt; have hc' := c'.isLt; omega)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_deg : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun c _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (Nat.sub_le _ _))⟩
  have hP_deg : ∀ j : Fin k, (P j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j := fun j ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun p hp ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by rw [Finset.mem_range] at hp; omega))⟩
  have hQ_mul_coeff : ∀ (j : Fin k) (p : ℕ), ((Q : K⟦X⟧) * f j).coeff p =
      ∑ c : Fin m, u c * PowerSeries.intCoeff (f j) ((p : ℤ) - (m : ℤ) + (c.1 : ℤ)) := by
    intro j p
    have hQcoe : (Q : K⟦X⟧) * f j =
        ∑ c : Fin m, PowerSeries.C (u c) * (PowerSeries.X ^ (m - c.1) * f j) := by
      dsimp [Q]; rw [coe_finset_sum_poly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Polynomial.coe_mul, Polynomial.coe_C, coe_X_pow_poly, mul_assoc]
    rw [hQcoe, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    congr 1; have hc : c.1 ≤ m := Nat.le_of_lt c.isLt
    by_cases hpc : m - c.1 ≤ p
    · have hnonneg : 0 ≤ (p : ℤ) - (m : ℤ) + (c.1 : ℤ) := by omega
      have hidx : p - (m - c.1) = ((p : ℤ) - (m : ℤ) + (c.1 : ℤ)).toNat := by
        zify [hc, hpc]; rw [Int.toNat_of_nonneg hnonneg]; ring
      simp [hpc, PowerSeries.intCoeff_def, hnonneg, hidx]
    · have hneg : (p : ℤ) - (m : ℤ) + (c.1 : ℤ) < 0 := by omega
      simp [hpc, PowerSeries.intCoeff_of_neg _ hneg]
  have hPQ : PowerSeries.IsHermitePadeApprox f n mVec P Q := by
    refine ⟨hQ_ne, hQ_deg, hP_deg, fun j p hp ↦ ?_⟩
    rw [map_sub, Polynomial.coeff_coe]
    by_cases hpj : p ≤ PowerSeries.hermiteNumDeg n mVec j
    · have hPcoeff : (P j).coeff p = ((Q : K⟦X⟧) * f j).coeff p := by
        dsimp [P]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [Polynomial.lcoeff_apply, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hpj)) hnot
      rw [hPcoeff, sub_self]
    · have hlt : PowerSeries.hermiteNumDeg n mVec j < p := not_le.mp hpj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg j) hlt), sub_zero,
        hQ_mul_coeff]
      have hnj : PowerSeries.hermiteNumDeg n mVec j + mVec j = n + m := by
        rw [PowerSeries.hermiteNumDeg_def]
        exact Nat.sub_add_cancel ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans (Nat.le_add_left _ _))
      let r : Fin (mVec j) := ⟨p - PowerSeries.hermiteNumDeg n mVec j - 1, by omega⟩
      let i : Fin m := PowerSeries.hermiteRowEquiv mVec ⟨j, r⟩
      have hHi := congrFun hHu i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hHi
      rw [← hHi]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [mul_comm (u c)]; congr 1
      change PowerSeries.intCoeff (f j) ((p : ℤ) - (m : ℤ) + (c.1 : ℤ)) =
        PowerSeries.hermiteFMatrix f n mVec ((PowerSeries.hermiteRowEquiv mVec).symm i) c.castSucc
      rw [Equiv.symm_apply_apply, PowerSeries.hermiteFMatrix_apply]; congr 1
      rw [Fin.val_castSucc]
      have hnjZ : (PowerSeries.hermiteNumDeg n mVec j : ℤ) + (mVec j : ℤ) =
          (n : ℤ) + (m : ℤ) := by exact_mod_cast hnj
      have hrZ : (r.1 : ℤ) = (p : ℤ) - (PowerSeries.hermiteNumDeg n mVec j : ℤ) - 1 := by
        dsimp [r]; omega
      linarith
  have hQ0_zero : Q.coeff 0 = 0 := by
    rw [hQ_coeff, Finset.sum_eq_zero]; intro c _; simp [Nat.sub_ne_zero_of_lt c.isLt]
  have hP0_zero : (P j₀).coeff 0 = 0 := by
    dsimp [P]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single 0]
    · simp only [Polynomial.lcoeff_apply, pow_zero, mul_one, Polynomial.coeff_C, ite_true]
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        Polynomial.coeff_coe, hQ0_zero, zero_mul]
    · intro p _ hne; simp [Polynomial.lcoeff_apply, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  rcases (hf n mVec P Q hPQ).2.2 j₀ with ⟨a, b, hab⟩
  have hXdvd1 : (Polynomial.X : K[X]) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right (Polynomial.X_dvd_iff.mpr hQ0_zero) a)
      (dvd_mul_of_dvd_right (Polynomial.X_dvd_iff.mpr hP0_zero) b)
  exact Polynomial.not_isUnit_X (isUnit_of_dvd_one hXdvd1)

/-- **Corollary 1**: for every quite perfect system `f` and every multi-index `(n, mVec)`,
Hermite–Jacobi approximations exist and coincide with Hermite–Padé approximations. -/
theorem isHermiteJacobiApprox_of_isQuitePerfect {K : Type*} [Field K] {k : ℕ}
    {f : Fin k → K⟦X⟧} (hf : IsQuitePerfect f) (n : ℕ) (mVec : Fin k → ℕ) :
    multipleHadamardDet f n mVec ≠ 0 ∧
      PowerSeries.IsHermiteJacobiApprox f n mVec
        (PowerSeries.hermiteNumPoly f n mVec) (PowerSeries.hermiteDenPoly f n mVec) ∧
      ∀ {P : Fin k → K[X]} {Q : K[X]}, PowerSeries.IsHermitePadeApprox f n mVec P Q →
        PowerSeries.IsHermiteJacobiApprox f n mVec P Q ∧
          (∀ j : Fin k, (P j : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ =
            (PowerSeries.hermiteNumPoly f n mVec j : K⟦X⟧) *
              (PowerSeries.hermiteDenPoly f n mVec : K⟦X⟧)⁻¹) := by
  have hdet := hermiteHadamardDet_ne_zero_of_isQuitePerfect hf n mVec
  have hT2 := hermite_jacobi_exists_and_eq_pade f n mVec hdet
  exact ⟨(multipleHadamardDet_ne_zero_iff f n mVec).mpr hdet, hT2.1,
    fun hPQ ↦ ⟨(hT2.2 hPQ).1, (hT2.2 hPQ).2.2.2.2⟩⟩

end MultipleJacobi

end Papers.arxiv_2507_15672
