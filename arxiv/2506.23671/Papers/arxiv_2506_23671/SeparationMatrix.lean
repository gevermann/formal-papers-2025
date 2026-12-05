module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2506_23671.Polynomials

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation-of-Variables Matrix, Cauchy–Vandermonde Determinants, and Linear Independence

This module continues the formalization of Section 4 of Nigel Hitchin, *Remarks on the intersection
of two quadrics* (`arXiv:2506.23671`), proving the Cauchy–Vandermonde determinant formula,
nonsingularity of the augmented separation matrix, linear independence of the separation-of-
variables functionals `\ell_k` on `T^*_{[x]} X`, and concrete counterexamples for the two
compiled-source discrepancies in Section 4.

## Main declarations

- `cauchyVandermonde`, `det_cauchyVandermonde`, `cauchyVandermonde3`, `det_cauchyVandermonde3`:
  exact Cauchy–Vandermonde determinant formula over an arbitrary field.
- `paperMatrix`, `paperMatrix_mulVec_x`, `augmentedMatrix`, `det_augmentedMatrix`,
  `det_augmentedMatrix_in_terms_of_auxPoly`, `det_augmentedMatrix_ne_zero`: the `(n+2) \times (n+3)`
  matrix of Section 4, its square `(n+3) \times (n+3)` augmentation, and its exact determinant.
- `eigenLinearForm_eq_zero_imp_mem_conormal`, `eigenCotangentMap`, `eigenCotangentMap_bijective`,
  `eigenLinearForm_linearIndependent`, `eigenLinearForm_span_eq_top`: linear independence and dual
  basis property of the separation-of-variables functionals `\ell_k` on `T^*_{[x]} X`.
- `errata_trace_counterexample`, `errata_matrix_counterexample`: concrete witnesses over
  `\mathbb{C}` illustrating the sign/factor correction `\mathrm{tr}(\Phi(a_k)^2) = 2 \lambda_k^2`
  and the `(n+3) \times (n+3)` determinant formula with the leading-coefficient factor `c_0^{n+3}`.

## Source correspondence

- `laumon12.tex`, Section 4 (lines 162–178), including equations
  `\label{linear}` (line 164) and `\label{matrix}` (lines 167–176).
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators Matrix

section CauchyVandermonde

variable {K : Type*} [Field K]

private lemma eq_C_mul_prod_X_sub_C_of_natDegree_le {n : ℕ} {P : Polynomial K}
    (hdeg : P.natDegree ≤ n) {a : Fin n → K} (ha : Function.Injective a)
    (hroot : ∀ k : Fin n, P.eval (a k) = 0) :
    P = Polynomial.C (P.coeff n) * ∏ k : Fin n, (Polynomial.X - Polynomial.C (a k)) := by
  have hdvd : (∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))) ∣ P := by
    have hgen : ∀ s : Finset (Fin n),
        (∏ k ∈ s, (Polynomial.X - Polynomial.C (a k))) ∣ P := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk]
        have hlin : (Polynomial.X - Polynomial.C (a k)) ∣ P :=
          Polynomial.dvd_iff_isRoot.mpr (hroot k)
        have hcop : IsCoprime (Polynomial.X - Polynomial.C (a k))
            (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))) := by
          refine IsCoprime.prod_right fun j hj ↦ ?_
          have hne : a k ≠ a j := fun heq ↦ hk (ha heq ▸ hj)
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
            (sub_ne_zero.mpr hne))
        exact hcop.mul_dvd hlin ih
    exact hgen Finset.univ
  rcases hdvd with ⟨Q, hQ⟩
  set D : Polynomial K := ∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))
  have hDmon : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (a k)
  have hDdeg : D.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (a k)]
    simp
  by_cases hQ0 : Q = 0
  · rw [hQ0, mul_zero] at hQ
    simp [hQ]
  · have hQdeg : Q.natDegree = 0 := by
      have hmul : P.natDegree = D.natDegree + Q.natDegree := by
        rw [hQ, hDmon.natDegree_mul' hQ0]
      omega
    have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
    have hcoeff : P.coeff n = Q.coeff 0 := by
      rw [hQ, hQeq, mul_comm, Polynomial.coeff_C_mul, ← hDdeg, ← Polynomial.leadingCoeff,
        hDmon.leadingCoeff, mul_one, Polynomial.coeff_C_zero]
    rw [hcoeff]
    calc
      P = D * Q := hQ
      _ = Q * D := mul_comm D Q
      _ = Polynomial.C (Q.coeff 0) * D := by rw [← hQeq]

/-- A cyclic permutation of `Fin N` sending `m` to `m + k`, shifting `(m, m + k]` down by `1`,
and fixing all other indices. -/
private def cycleShift {N : ℕ} (m : ℕ) : ∀ k : ℕ, m + k < N → Equiv.Perm (Fin N)
  | 0, _ => 1
  | k + 1, hk =>
    Equiv.swap ⟨m + k, by omega⟩ ⟨m + k + 1, by omega⟩ * cycleShift m k (by omega)

private lemma cycleShift_sign {N : ℕ} (m : ℕ) :
    ∀ (k : ℕ) (hk : m + k < N), (Equiv.Perm.sign (cycleShift m k hk) : K) = (-1 : K) ^ k
  | 0, _ => by simp [cycleShift]
  | k + 1, hk => by
    have hne : (⟨m + k, by omega⟩ : Fin N) ≠ ⟨m + k + 1, by omega⟩ := by
      intro h; simp at h
    rw [cycleShift, map_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Int.cast_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, cycleShift_sign m k (by omega),
      pow_succ']

private lemma cycleShift_apply {N : ℕ} (m : ℕ) :
    ∀ (k : ℕ) (hk : m + k < N) (i : Fin N),
      (cycleShift m k hk i).1 =
        if i.1 < m then i.1
        else if i.1 = m then m + k
        else if i.1 ≤ m + k then i.1 - 1
        else i.1
  | 0, _, i => by
    simp only [cycleShift, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | k + 1, hk, i => by
    rw [cycleShift, Equiv.Perm.coe_mul, Function.comp_apply]
    have hih := cycleShift_apply m k (by omega) i
    set j : Fin N := cycleShift m k (by omega) i
    by_cases hlt : i.1 < m
    · have hj : j.1 = i.1 := by simpa [hlt] using hih
      have hne1 : j ≠ ⟨m + k, by omega⟩ := by intro h; rw [h] at hj; dsimp at hj; omega
      have hne2 : j ≠ ⟨m + k + 1, by omega⟩ := by intro h; rw [h] at hj; dsimp at hj; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hj]
      simp [hlt]
    · by_cases heq : i.1 = m
      · have hj : j = ⟨m + k, by omega⟩ := Fin.ext (by simpa [hlt, heq] using hih)
        rw [hj, Equiv.swap_apply_left]
        simp [heq, add_assoc]
      · by_cases hle : i.1 ≤ m + k
        · have hj : j.1 = i.1 - 1 := by simpa [hlt, heq, hle] using hih
          have hne1 : j ≠ ⟨m + k, by omega⟩ := by intro h; rw [h] at hj; dsimp at hj; omega
          have hne2 : j ≠ ⟨m + k + 1, by omega⟩ := by intro h; rw [h] at hj; dsimp at hj; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hj]
          have hle' : i.1 ≤ m + (k + 1) := by omega
          simp [hlt, heq, hle']
        · by_cases htop : i.1 = m + k + 1
          · have hjval : j.1 = m + k + 1 := by
              simp only [hlt, heq, hle, ↓reduceIte] at hih
              omega
            have hj : j = ⟨m + k + 1, by omega⟩ := Fin.ext hjval
            rw [hj, Equiv.swap_apply_right]
            have hle' : i.1 ≤ m + (k + 1) := by omega
            simp only [hlt, heq, hle', ↓reduceIte]
            omega
          · have hj : j.1 = i.1 := by simpa [hlt, heq, hle] using hih
            have hne1 : j ≠ ⟨m + k, by omega⟩ := by intro h; rw [h] at hj; dsimp at hj; omega
            have hne2 : j ≠ ⟨m + k + 1, by omega⟩ := by intro h; rw [h] at hj; dsimp at hj; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hj]
            have hgt : ¬ i.1 ≤ m + (k + 1) := by omega
            simp [hlt, heq, hgt]

/-- General `N \times N` Cauchy–Vandermonde matrix with `m` Cauchy rows `(a_i - \mu_j)^{-1}` and
`N - m` Vandermonde rows `\mu_j^0, \mu_j^1, \dots, \mu_j^{N - m - 1}`. -/
def cauchyVandermonde {N : ℕ} (m : ℕ) (a : Fin m → K) (μ : Fin N → K) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦
    if h : i.1 < m then (a ⟨i.1, h⟩ - μ j)⁻¹ else μ j ^ (i.1 - m)

lemma cauchyVandermonde_def {N : ℕ} (m : ℕ) (a : Fin m → K) (μ : Fin N → K) :
    cauchyVandermonde m a μ = Matrix.of fun i j ↦
      if h : i.1 < m then (a ⟨i.1, h⟩ - μ j)⁻¹ else μ j ^ (i.1 - m) := by rfl

private lemma det_updateRow_add_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (r : Fin N)
    {ι : Type*} (s : Finset ι) (c : ι → K) (v : ι → Fin N → K)
    (hv : ∀ t ∈ s, ∃ r' : Fin N, r' ≠ r ∧ v t = M r') :
    (M.updateRow r (M r + ∑ t ∈ s, c t • v t)).det = M.det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, add_left_comm (M r), Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul]
    obtain ⟨r', hr', hvt⟩ := hv t (Finset.mem_insert_self t s)
    have hzero : (M.updateRow r (v t)).det = 0 := by
      refine Matrix.det_zero_of_row_eq hr'.symm ?_
      rw [Matrix.updateRow_self, Matrix.updateRow_ne hr', hvt]
    rw [hzero, mul_zero, zero_add]
    exact ih fun u hu ↦ hv u (Finset.mem_insert_of_mem hu)

private lemma det_coeff_single_poly_row {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (r : Fin N)
    (row : Fin N → Polynomial K) (d : ℕ) :
    (Matrix.of fun i j ↦ if i = r then row j else Polynomial.C (M i j)).det.coeff d =
      (M.updateRow r (fun j ↦ (row j).coeff d)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Polynomial.lcoeff_apply (R := K), map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  congr 1
  set j₀ : Fin N := σ.symm r
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  have hσj0 : σ j₀ = r := σ.apply_symm_apply r
  simp only [Matrix.of_apply, hσj0, ↓reduceIte, Matrix.updateRow_self]
  have hprod : ∏ i ∈ Finset.univ.erase j₀,
      (if σ i = r then row i else Polynomial.C (M (σ i) i)) =
      Polynomial.C
        (∏ i ∈ Finset.univ.erase j₀, M.updateRow r (fun j ↦ (row j).coeff d) (σ i) i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : σ i ≠ r := fun h ↦ Finset.ne_of_mem_erase hi (σ.injective (h.trans hσj0.symm))
    rw [ite_eq_right hne, Matrix.updateRow_ne hne]
  rw [hprod, mul_comm, Polynomial.coeff_C_mul, mul_comm]

/-- Exact determinant of the general `N \times N` Cauchy–Vandermonde matrix over any field `K`. -/
theorem det_cauchyVandermonde {N : ℕ} (m : ℕ) (hm : m ≤ N) (a : Fin m → K) (μ : Fin N → K)
    (haμ : ∀ i j, a i ≠ μ j) :
    (cauchyVandermonde m a μ).det =
      (-1 : K) ^ (m * (N - m) + m * (m - 1) / 2) *
        ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
          (∏ l : Fin N, ∏ k ∈ Finset.Ioi l, (μ k - μ l))) /
        (∏ i : Fin m, ∏ j : Fin N, (a i - μ j)) := by
  induction m with
  | zero =>
    have hM : cauchyVandermonde 0 a μ = (Matrix.vandermonde μ)ᵀ := by
      ext i j
      simp [cauchyVandermonde_def, Matrix.vandermonde_apply]
    rw [hM, Matrix.det_transpose, Matrix.det_vandermonde]
    simp
  | succ m ih =>
    let a' : Fin m → K := fun i ↦ a i.castSucc
    let t : K := a (Fin.last m)
    have haμ' : ∀ i j, a' i ≠ μ j := fun i j ↦ haμ i.castSucc j
    by_cases hainj : Function.Injective a'
    · let rowP : Fin N → Polynomial K :=
        fun j ↦ ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ l))
      let r : Fin N := ⟨m, by omega⟩
      let Mbase : Matrix (Fin N) (Fin N) K := Matrix.of fun i j ↦
        if h : i.1 < m then (a' ⟨i.1, h⟩ - μ j)⁻¹
        else if i.1 = m then 0
        else μ j ^ (i.1 - (m + 1))
      let Mpoly : Matrix (Fin N) (Fin N) (Polynomial K) := Matrix.of fun i j ↦
        if i = r then rowP j else Polynomial.C (Mbase i j)
      set P : Polynomial K := Mpoly.det
      have hPcoeff : ∀ d : ℕ, P.coeff d =
          (Mbase.updateRow r (fun j ↦ (rowP j).coeff d)).det := fun d ↦
        det_coeff_single_poly_row Mbase r rowP d
      have hPdeg : P.natDegree ≤ m := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
        rw [hPcoeff d]
        by_cases hNd : N ≤ d
        · refine Matrix.det_eq_zero_of_row_eq_zero r fun j ↦ ?_
          rw [Matrix.updateRow_self]
          have hlt : (rowP j).natDegree < d := by
            rw [eraseProd_natDegree]; omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · set k : ℕ := N - 1 - d
          have hklt : k < N - 1 - m := by omega
          have hd_eq : d = N - 1 - k := by omega
          have hrow : (fun j ↦ (rowP j).coeff d) =
              (fun j ↦ μ j ^ k) +
                ∑ s ∈ Finset.range k,
                  (polePoly μ).coeff (N - k + s) • (fun j ↦ μ j ^ s) := by
            ext j
            rw [hd_eq, eraseProd_coeff_sub μ j k (by omega)]
            simp [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          let M0 : Matrix (Fin N) (Fin N) K := Mbase.updateRow r (fun j ↦ μ j ^ k)
          have hupd : Mbase.updateRow r (fun j ↦ (rowP j).coeff d) =
              M0.updateRow r (M0 r + ∑ s ∈ Finset.range k,
                (polePoly μ).coeff (N - k + s) • (fun j ↦ μ j ^ s)) := by
            rw [hrow]
            ext i j
            by_cases hir : i = r
            · subst hir; simp [M0]
            · simp [M0, hir]
          rw [hupd, det_updateRow_add_sum M0 r (Finset.range k) _ _ (by
            intro s hs
            have hslt : s < k := Finset.mem_range.mp hs
            refine ⟨⟨m + 1 + s, by omega⟩, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
            · ext j
              have hne : (⟨m + 1 + s, by omega⟩ : Fin N) ≠ r := by
                intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
              simp only [M0, Matrix.updateRow_ne hne, Mbase, Matrix.of_apply]
              have h1 : ¬ m + 1 + s < m := by omega
              have h2 : ¬ m + 1 + s = m := by omega
              have h3 : m + 1 + s - (m + 1) = s := by omega
              simp [h1, h2, h3])]
          have hkrow : (⟨m + 1 + k, by omega⟩ : Fin N) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
          refine Matrix.det_zero_of_row_eq hkrow.symm ?_
          ext j
          simp only [M0, Matrix.updateRow_self, Matrix.updateRow_ne hkrow, Mbase, Matrix.of_apply]
          have h1 : ¬ m + 1 + k < m := by omega
          have h2 : ¬ m + 1 + k = m := by omega
          have h3 : m + 1 + k - (m + 1) = k := by omega
          simp [h1, h2, h3]
      have hPm : P.coeff m =
          (-1 : K) ^ (N - 1 - m) * (cauchyVandermonde m a' μ).det := by
        rw [hPcoeff m]
        set k : ℕ := N - 1 - m
        have hm_eq : m = N - 1 - k := by omega
        have hrow : (fun j ↦ (rowP j).coeff m) =
            (fun j ↦ μ j ^ k) +
              ∑ s ∈ Finset.range k,
                (polePoly μ).coeff (N - k + s) • (fun j ↦ μ j ^ s) := by
          ext j
          rw [hm_eq, eraseProd_coeff_sub μ j k (by omega)]
          simp [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        let M0 : Matrix (Fin N) (Fin N) K := Mbase.updateRow r (fun j ↦ μ j ^ k)
        have hupd : Mbase.updateRow r (fun j ↦ (rowP j).coeff m) =
            M0.updateRow r (M0 r + ∑ s ∈ Finset.range k,
              (polePoly μ).coeff (N - k + s) • (fun j ↦ μ j ^ s)) := by
          rw [hrow]
          ext i j
          by_cases hir : i = r
          · subst hir; simp [M0]
          · simp [M0, hir]
        rw [hupd, det_updateRow_add_sum M0 r (Finset.range k) _ _ (by
          intro s hs
          have hslt : s < k := Finset.mem_range.mp hs
          refine ⟨⟨m + 1 + s, by omega⟩, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
          · ext j
            have hne : (⟨m + 1 + s, by omega⟩ : Fin N) ≠ r := by
              intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
            simp only [M0, Matrix.updateRow_ne hne, Mbase, Matrix.of_apply]
            have h1 : ¬ m + 1 + s < m := by omega
            have h2 : ¬ m + 1 + s = m := by omega
            have h3 : m + 1 + s - (m + 1) = s := by omega
            simp [h1, h2, h3])]
        have hsub : M0 = (cauchyVandermonde m a' μ).submatrix (cycleShift m k (by omega)) id := by
          ext i j
          simp only [Matrix.submatrix_apply, id_eq, cauchyVandermonde_def, Matrix.of_apply]
          have hcs := cycleShift_apply m k (by omega) i
          by_cases hlt : i.1 < m
          · have hne : i ≠ r := by intro h; rw [h] at hlt; dsimp [r] at hlt; omega
            have hcs' : (cycleShift m k (by omega) i).1 = i.1 := by simpa [hlt] using hcs
            simp only [M0, Matrix.updateRow_ne hne, Mbase, Matrix.of_apply, hlt, ↓reduceDIte]
            have hlt' : (cycleShift m k (by omega) i).1 < m := by omega
            simp only [hlt', ↓reduceDIte]
            congr 3
            exact Fin.ext hcs'.symm
          · by_cases heq : i.1 = m
            · have hir : i = r := Fin.ext heq
              have hcs' : (cycleShift m k (by omega) i).1 = m + k := by
                simpa [hlt, heq] using hcs
              have hnotlt : ¬ (cycleShift m k (by omega) i).1 < m := by omega
              rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt), hcs']
              simp only [M0, hir, Matrix.updateRow_self]
              have : m + k - m = k := by omega
              rw [this]
            · have hne : i ≠ r := by intro h; apply heq; exact congrArg Fin.val h
              have hle : i.1 ≤ m + k := by omega
              have hcs' : (cycleShift m k (by omega) i).1 = i.1 - 1 := by
                simpa [hlt, heq, hle] using hcs
              have hnotlt : ¬ (cycleShift m k (by omega) i).1 < m := by omega
              rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt), hcs']
              simp only [M0, Matrix.updateRow_ne hne, Mbase, Matrix.of_apply,
                dite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
                ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
              have : i.1 - 1 - m = i.1 - (m + 1) := by omega
              rw [this]
        rw [hsub, Matrix.det_permute, cycleShift_sign]
      have hPeval : ∀ z : K, (∀ j : Fin N, z ≠ μ j) →
          P.eval z = (∏ l : Fin N, (z - μ l)) *
            (Mbase.updateRow r (fun j ↦ (z - μ j)⁻¹)).det := by
        intro z hz
        have hmap : P.eval z =
            ((Polynomial.evalRingHom z).mapMatrix Mpoly).det := by
          rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
        rw [hmap]
        have hmat : (Polynomial.evalRingHom z).mapMatrix Mpoly =
            Mbase.updateRow r (fun j ↦ (∏ l : Fin N, (z - μ l)) * (z - μ j)⁻¹) := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
            Mpoly, Matrix.of_apply]
          by_cases hir : i = r
          · subst hir
            simp only [↓reduceIte, Matrix.updateRow_self, rowP, Polynomial.eval_prod,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
            have hzj : z - μ j ≠ 0 := sub_ne_zero.mpr (hz j)
            field_simp [hzj]
          · simp [hir]
        rw [hmat]
        have hsmul : Mbase.updateRow r (fun j ↦ (∏ l : Fin N, (z - μ l)) * (z - μ j)⁻¹) =
            (Mbase.updateRow r (fun j ↦ (z - μ j)⁻¹)).updateRow r
              ((∏ l : Fin N, (z - μ l)) • fun j ↦ (z - μ j)⁻¹) := by
          ext i j
          by_cases hir : i = r <;> simp [hir]
        rw [hsmul, Matrix.det_updateRow_smul]
        simp
      have hProot : ∀ i : Fin m, P.eval (a' i) = 0 := by
        intro i
        rw [hPeval (a' i) (haμ' i)]
        have hzero : (Mbase.updateRow r (fun j ↦ (a' i - μ j)⁻¹)).det = 0 := by
          have hne : (⟨i.1, by omega⟩ : Fin N) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
          refine Matrix.det_zero_of_row_eq hne ?_
          ext j
          simp only [Matrix.updateRow_ne hne, Matrix.updateRow_self, Mbase, Matrix.of_apply,
            i.isLt, ↓reduceDIte]
        rw [hzero, mul_zero]
      have hPform := eq_C_mul_prod_X_sub_C_of_natDegree_le hPdeg hainj hProot
      have hPt := congrArg (Polynomial.eval t) hPform
      rw [hPeval t (haμ (Fin.last m)), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod] at hPt
      have hMnext : Mbase.updateRow r (fun j ↦ (t - μ j)⁻¹) = cauchyVandermonde (m + 1) a μ := by
        ext i j
        simp only [cauchyVandermonde_def, Matrix.of_apply]
        by_cases hlt : i.1 < m
        · have hne : i ≠ r := by intro h; rw [h] at hlt; dsimp [r] at hlt; omega
          have hlt' : i.1 < m + 1 := by omega
          simp only [Matrix.updateRow_ne hne, Mbase, Matrix.of_apply, hlt, hlt', ↓reduceDIte, a']
          rfl
        · by_cases heq : i.1 = m
          · have hir : i = r := Fin.ext heq
            have hlt' : i.1 < m + 1 := by omega
            rw [dite_eq_left hlt']
            simp only [hir, Matrix.updateRow_self, t]
            rfl
          · have hne : i ≠ r := by intro h; apply heq; exact congrArg Fin.val h
            have hnotlt : ¬ i.1 < m + 1 := by omega
            simp only [Matrix.updateRow_ne hne, Mbase, Matrix.of_apply, hlt, hnotlt, ↓reduceDIte,
              heq, ↓reduceIte]
      rw [hMnext, hPm] at hPt
      have hprod_t : ∏ l : Fin N, (t - μ l) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ sub_ne_zero.mpr (haμ (Fin.last m) l)
      have hprod_a' : ∏ i : Fin m, ∏ j : Fin N, (a' i - μ j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (haμ' i j)
      have hdet_eq : (cauchyVandermonde (m + 1) a μ).det =
          (-1 : K) ^ (N - 1 - m) * (cauchyVandermonde m a' μ).det *
            (∏ i : Fin m, (t - a' i)) / (∏ l : Fin N, (t - μ l)) := by
        apply eq_div_of_mul_eq hprod_t
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_comm,
          mul_left_comm, mul_assoc] using hPt
      rw [hdet_eq, ih (by omega) a' haμ']
      have hprod_denom : (∏ i : Fin (m + 1), ∏ j : Fin N, (a i - μ j)) =
          (∏ i : Fin m, ∏ j : Fin N, (a' i - μ j)) * (∏ l : Fin N, (t - μ l)) := by
        rw [Fin.prod_univ_castSucc]
      have hprod_num : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) =
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a' j - a' i)) * (∏ i : Fin m, (t - a' i)) := by
        rw [Fin.prod_univ_castSucc]
        have hlast : Finset.Ioi (Fin.last m) = ∅ := by
          ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
          exact Fin.le_last j
        rw [hlast, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hioi : Finset.Ioi i.castSucc =
            insert (Fin.last m) ((Finset.Ioi i).map Fin.castSuccEmb) := by
          ext j
          simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · refine Fin.lastCases (fun _ ↦ Or.inl rfl)
              (fun k hk ↦ Or.inr ⟨k, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩) j
          · rintro (rfl | ⟨k, hk, rfl⟩)
            · exact Fin.castSucc_lt_last i
            · exact Fin.castSucc_lt_castSucc_iff.mpr hk
        have hnotmem : Fin.last m ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _ hk
          exact (Fin.castSucc_lt_last k).ne hk
        rw [hioi, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
        rfl
      have hexp : N - 1 - m + (m * (N - m) + m * (m - 1) / 2) =
          (m + 1) * (N - (m + 1)) + (m + 1) * m / 2 := by
        have hdiv : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
          cases m with
          | zero => simp
          | succ k =>
            have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
            simp [add_comm]
        rw [hdiv]
        have hN : N - m = (N - (m + 1)) + 1 := by omega
        have hN2 : N - 1 - m = N - (m + 1) := by omega
        rw [hN, hN2]
        ring
      rw [hprod_denom, hprod_num]
      have hpow : (-1 : K) ^ (N - 1 - m) * (-1 : K) ^ (m * (N - m) + m * (m - 1) / 2) =
          (-1 : K) ^ ((m + 1) * (N - (m + 1)) + (m + 1) * m / 2) := by
        rw [← pow_add, hexp]
      simp only [Nat.add_sub_cancel]
      field_simp [hprod_t, hprod_a']
      linear_combination (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a' j - a' i)) *
        (∏ l : Fin N, ∏ k ∈ Finset.Ioi l, (μ k - μ l)) *
        (∏ i : Fin m, (t - a' i)) * hpow
    · simp only [Function.Injective, not_forall] at hainj
      obtain ⟨i₁, i₂, heq, hne⟩ := hainj
      have hdet0 : (cauchyVandermonde (m + 1) a μ).det = 0 := by
        have hrne : (⟨i₁.1, by omega⟩ : Fin N) ≠ ⟨i₂.1, by omega⟩ := by
          intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h)
        refine Matrix.det_zero_of_row_eq hrne ?_
        ext j
        have h1 : i₁.1 < m + 1 := by omega
        have h2 : i₂.1 < m + 1 := by omega
        simp only [cauchyVandermonde_def, Matrix.of_apply, h1, h2, ↓reduceDIte]
        have heq' : a ⟨i₁.1, h1⟩ = a ⟨i₂.1, h2⟩ := heq
        rw [heq']
      have hprod0 : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) = 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine Finset.prod_eq_zero (Finset.mem_univ i₁.castSucc) ?_
          refine Finset.prod_eq_zero
            (Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr hlt)) ?_
          exact sub_eq_zero.mpr heq.symm
        · refine Finset.prod_eq_zero (Finset.mem_univ i₂.castSucc) ?_
          refine Finset.prod_eq_zero
            (Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt)) ?_
          exact sub_eq_zero.mpr heq
      rw [hdet0, hprod0, zero_mul, mul_zero, zero_div]

/-- The `(n + 3) \times (n + 3)` Cauchy–Vandermonde matrix with `n` Cauchy rows `(a_k - \mu_j)^{-1}`
and `3` Vandermonde rows `1, \mu_j, \mu_j^2`. -/
def cauchyVandermonde3 {n : ℕ} (μ : Fin (n + 3) → K) (a : Fin n → K) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) K :=
  cauchyVandermonde n a μ

lemma cauchyVandermonde3_def {n : ℕ} (μ : Fin (n + 3) → K) (a : Fin n → K) :
    cauchyVandermonde3 μ a = cauchyVandermonde n a μ := by rfl

/-- Exact determinant of `cauchyVandermonde3 μ a`. -/
theorem det_cauchyVandermonde3 {n : ℕ} (μ : Fin (n + 3) → K) (a : Fin n → K)
    (haμ : ∀ k j, a k ≠ μ j) :
    (cauchyVandermonde3 μ a).det =
      (-1 : K) ^ (n * (n + 1) / 2) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
          (∏ l : Fin (n + 3), ∏ k ∈ Finset.Ioi l, (μ k - μ l))) /
        (∏ k : Fin n, ∏ j : Fin (n + 3), (a k - μ j)) := by
  rw [cauchyVandermonde3_def, det_cauchyVandermonde n (by omega) a μ haμ]
  have hsign : (-1 : K) ^ (n * (n + 3 - n) + n * (n - 1) / 2) =
      (-1 : K) ^ (n * (n + 1) / 2) := by
    have h1 : n * (n + 3 - n) + n * (n - 1) / 2 = n * (n + 1) / 2 + 2 * n := by
      have hdiv : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
        cases n with
        | zero => simp
        | succ k =>
          have h2 : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          simp [add_comm]
      have h3 : n + 3 - n = 3 := by omega
      rw [h3, hdiv]
      ring
    rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign]

end CauchyVandermonde

section PaperMatrixAndLinearIndependence

variable {K : Type*} [Field K]

/-- The `(n + 2) \times (n + 3)` matrix of Section 4 (equation `\label{matrix}`), with `n` rows
`x_j (a_k - \mu_j)^{-1}` followed by rows `x_j` and `\mu_j x_j`. -/
def paperMatrix {n : ℕ} (μ x : Fin (n + 3) → K) (a : Fin n → K) :
    Matrix (Fin (n + 2)) (Fin (n + 3)) K :=
  Matrix.of fun i j ↦
    if h : i.1 < n then x j * (a ⟨i.1, h⟩ - μ j)⁻¹
    else if i.1 = n then x j
    else μ j * x j

lemma paperMatrix_def {n : ℕ} (μ x : Fin (n + 3) → K) (a : Fin n → K) :
    paperMatrix μ x a = Matrix.of fun i j ↦
      if h : i.1 < n then x j * (a ⟨i.1, h⟩ - μ j)⁻¹
      else if i.1 = n then x j
      else μ j * x j := by rfl

/-- On `Q \cap Q_1`, the vector `x` lies in the kernel of the `(n + 2) \times (n + 3)` matrix
`paperMatrix μ x a`. -/
theorem paperMatrix_mulVec_x {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hx : OnQuadricIntersection μ x) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    (paperMatrix μ x a).mulVec x = 0 := by
  obtain ⟨_, hq, hq1⟩ := (onQuadricIntersection_iff μ x).mp hx
  ext i
  simp only [Matrix.mulVec, dotProduct, paperMatrix_def, Matrix.of_apply, Pi.zero_apply]
  by_cases hlt : i.1 < n
  · simp only [dite_eq_left hlt]
    have hsum := sum_x_sq_div_eq_zero_of_auxPoly_eval (haμ ⟨i.1, hlt⟩) (hroot ⟨i.1, hlt⟩)
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · by_cases heq : i.1 = n
    · simp only [dite_eq_right hlt, ite_eq_left heq]
      rw [← hq]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dite_eq_right hlt, ite_eq_right heq]
      rw [← hq1]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The square `(n + 3) \times (n + 3)` augmentation of `paperMatrix μ x a`, appending the row
`\mu_j^2 x_j`. -/
def augmentedMatrix {n : ℕ} (μ x : Fin (n + 3) → K) (a : Fin n → K) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) K :=
  Matrix.of fun i j ↦
    if h : i.1 < n then x j * (a ⟨i.1, h⟩ - μ j)⁻¹
    else if i.1 = n then x j
    else if i.1 = n + 1 then μ j * x j
    else μ j ^ 2 * x j

lemma augmentedMatrix_def {n : ℕ} (μ x : Fin (n + 3) → K) (a : Fin n → K) :
    augmentedMatrix μ x a = Matrix.of fun i j ↦
      if h : i.1 < n then x j * (a ⟨i.1, h⟩ - μ j)⁻¹
      else if i.1 = n then x j
      else if i.1 = n + 1 then μ j * x j
      else μ j ^ 2 * x j := by rfl

private lemma augmentedMatrix_eq_cauchyVandermonde3_mul_diagonal {n : ℕ}
    (μ x : Fin (n + 3) → K) (a : Fin n → K) :
    augmentedMatrix μ x a = cauchyVandermonde3 μ a * Matrix.diagonal x := by
  ext i j
  simp only [augmentedMatrix_def, Matrix.mul_diagonal, cauchyVandermonde3_def,
    cauchyVandermonde_def, Matrix.of_apply]
  by_cases hlt : i.1 < n
  · rw [dite_eq_left hlt, dite_eq_left hlt, mul_comm]
  · by_cases heq0 : i.1 = n
    · rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left heq0, heq0, Nat.sub_self, pow_zero,
        one_mul]
    · by_cases heq1 : i.1 = n + 1
      · have hsub : i.1 - n = 1 := by omega
        rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_right heq0, ite_eq_left heq1, hsub,
          pow_one]
      · have hsub : i.1 - n = 2 := by omega
        rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_right heq0, ite_eq_right heq1, hsub]

/-- Exact determinant of `augmentedMatrix μ x a`. -/
theorem det_augmentedMatrix {n : ℕ} (μ x : Fin (n + 3) → K) (a : Fin n → K)
    (haμ : ∀ k j, a k ≠ μ j) :
    (augmentedMatrix μ x a).det =
      (-1 : K) ^ (n * (n + 1) / 2) *
        ((∏ j : Fin (n + 3), x j) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
          (∏ l : Fin (n + 3), ∏ k ∈ Finset.Ioi l, (μ k - μ l))) /
        (∏ k : Fin n, ∏ j : Fin (n + 3), (a k - μ j)) := by
  rw [augmentedMatrix_eq_cauchyVandermonde3_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal,
    det_cauchyVandermonde3 μ a haμ]
  ring

/-- Factorization of `auxPoly μ x` when `a : Fin n → K` enumerates `n` distinct roots. -/
theorem auxPoly_eq_C_mul_prod {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hx : OnQuadricIntersection μ x) (ha : Function.Injective a)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    auxPoly μ x = Polynomial.C (∑ i : Fin (n + 3), μ i ^ 2 * x i ^ 2) *
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (a k)) := by
  have hdeg : (auxPoly μ x).natDegree ≤ n := by
    simpa using auxPoly_natDegree_le hx
  have hcoeff : (auxPoly μ x).coeff n = ∑ i : Fin (n + 3), μ i ^ 2 * x i ^ 2 := by
    simpa using auxPoly_coeff_top (by omega : 3 ≤ n + 3) hx
  rw [← hcoeff]
  exact eq_C_mul_prod_X_sub_C_of_natDegree_le hdeg ha hroot

/-- When `auxPoly μ x` has `n` distinct roots on `Q \cap Q_1` with distinct `\mu`, its leading
coefficient `c_0 = \sum_i \mu_i^2 x_i^2` is nonzero. -/
theorem auxPoly_coeff_top_ne_zero {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) (ha : Function.Injective a)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    ∑ i : Fin (n + 3), μ i ^ 2 * x i ^ 2 ≠ 0 := by
  intro hc0
  have hne : auxPoly μ x ≠ 0 := auxPoly_ne_zero hμ ((onQuadricIntersection_iff μ x).mp hx).1
  have hfac := auxPoly_eq_C_mul_prod hx ha hroot
  rw [hc0, map_zero, zero_mul] at hfac
  exact hne hfac

/-- Determinant of `augmentedMatrix μ x a` expressed in terms of `p(\mu_j)` and the leading
coefficient `c_0 = \sum_i \mu_i^2 x_i^2` (repaired form of Section 4, line 175, supplying the
missing factor `c_0^{n+3}` and the `(n+3)`-rd row). -/
theorem det_augmentedMatrix_in_terms_of_auxPoly {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) (ha : Function.Injective a)
    (haμ : ∀ k j, a k ≠ μ j) (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    (augmentedMatrix μ x a).det =
      (-1 : K) ^ (n * (n + 1) / 2) *
        (∑ i : Fin (n + 3), μ i ^ 2 * x i ^ 2) ^ (n + 3) *
        (∏ j : Fin (n + 3), x j / (auxPoly μ x).eval (μ j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ l : Fin (n + 3), ∏ k ∈ Finset.Ioi l, (μ k - μ l)) := by
  set c₀ : K := ∑ i : Fin (n + 3), μ i ^ 2 * x i ^ 2
  have hc₀ : c₀ ≠ 0 := auxPoly_coeff_top_ne_zero hμ hx ha hroot
  have hfac := auxPoly_eq_C_mul_prod hx ha hroot
  have hpμ : ∏ j : Fin (n + 3), (auxPoly μ x).eval (μ j) =
      c₀ ^ (n + 3) * ∏ k : Fin n, ∏ j : Fin (n + 3), (a k - μ j) := by
    have h1 : ∀ j : Fin (n + 3),
        (auxPoly μ x).eval (μ j) = c₀ * ∏ k : Fin n, (μ j - a k) := by
      intro j
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, c₀]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_comm]
    have hneg : ∀ k : Fin n,
        ∏ j : Fin (n + 3), (μ j - a k) =
          (-1 : K) ^ (n + 3) * ∏ j : Fin (n + 3), (a k - μ j) := by
      intro k
      calc
        ∏ j : Fin (n + 3), (μ j - a k)
          = ∏ j : Fin (n + 3), (-1 : K) * (a k - μ j) :=
            Finset.prod_congr rfl fun j _ ↦ by ring
        _ = (-1 : K) ^ (n + 3) * ∏ j : Fin (n + 3), (a k - μ j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hneg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have heven : Even ((n + 3) * n) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 3) * k, by ring⟩
      · exact ⟨(k + 2) * (2 * k + 1), by ring⟩
    rw [heven.neg_one_pow, one_mul]
  have hdenom_ne : ∏ k : Fin n, ∏ j : Fin (n + 3), (a k - μ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (haμ k j)
  have hpμ_ne : ∏ j : Fin (n + 3), (auxPoly μ x).eval (μ j) ≠ 0 := by
    rw [hpμ]
    exact mul_ne_zero (pow_ne_zero _ hc₀) hdenom_ne
  rw [det_augmentedMatrix μ x a haμ, Finset.prod_div_distrib]
  field_simp [hdenom_ne, hpμ_ne]
  rw [hpμ]
  ring

/-- The square matrix `augmentedMatrix μ x a` is nonsingular when `\mu` and `a` are injective and
disjoint, and every coordinate `x_j` is nonzero. -/
theorem det_augmentedMatrix_ne_zero {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hμ : Function.Injective μ) (hxne : ∀ i : Fin (n + 3), x i ≠ 0)
    (ha : Function.Injective a) (haμ : ∀ k j, a k ≠ μ j) :
    (augmentedMatrix μ x a).det ≠ 0 := by
  rw [det_augmentedMatrix μ x a haμ]
  have h1 : (-1 : K) ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : ∏ j : Fin (n + 3), x j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxne j
  have h3 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (ha heq)
  have h4 : ∏ l : Fin (n + 3), ∏ k ∈ Finset.Ioi l, (μ k - μ l) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hk).ne' (hμ heq)
  have h5 : ∏ k : Fin n, ∏ j : Fin (n + 3), (a k - μ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      sub_ne_zero.mpr (haμ k j)
  exact div_ne_zero (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3) h4)) h5

/-- If all `n` linear forms `\ell_k(y)` vanish for `y \in T^*_{[x]} \mathbb{P}^{N-1}` at a point
`x \in Q \cap Q_1` with all `x_i \ne 0` and `n` distinct finite roots `a_k` of `p(z)` disjoint
from `\mu`, then `y` lies in the conormal subspace `\mathrm{span}\{x, \mu x\}`
(Section 4, lines 166–178). -/
theorem eigenLinearForm_eq_zero_imp_mem_conormal {n : ℕ} {μ x y : Fin (n + 3) → K}
    {a : Fin n → K} (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hxne : ∀ i : Fin (n + 3), x i ≠ 0) (ha : Function.Injective a) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0)
    (hy : y ∈ cotangentAmbient x) (h0 : ∀ k : Fin n, eigenLinearForm μ x (a k) y = 0) :
    y ∈ conormalSubspace μ x := by
  set c₀ : K := ∑ j : Fin (n + 3), μ j ^ 2 * x j ^ 2
  have hc₀ : c₀ ≠ 0 := auxPoly_coeff_top_ne_zero hμ hx ha hroot
  set c₁ : K := ∑ j : Fin (n + 3), μ j ^ 3 * x j ^ 2
  set b₁ : K := ∑ j : Fin (n + 3), μ j * x j * y j
  set b₂ : K := ∑ j : Fin (n + 3), μ j ^ 2 * x j * y j
  set s : K := b₁ / c₀
  set t : K := (b₂ - s * c₁) / c₀
  set w : Fin (n + 3) → K := t • x + s • muScale μ x
  have hw_mem : w ∈ conormalSubspace μ x := mem_conormalSubspace_iff.mpr ⟨t, s, rfl⟩
  have hmul : (augmentedMatrix μ x a).mulVec (y - w) = 0 := by
    obtain ⟨_, hq, hq1⟩ := (onQuadricIntersection_iff μ x).mp hx
    ext i
    simp only [Matrix.mulVec, dotProduct, augmentedMatrix_def, Matrix.of_apply, Pi.sub_apply,
      Pi.zero_apply]
    by_cases hlt : i.1 < n
    · simp only [dite_eq_left hlt]
      have hl : eigenLinearForm μ x (a ⟨i.1, hlt⟩) (y - w) = 0 := by
        have hinv := eigenLinearForm_conormal_invariant hx (haμ ⟨i.1, hlt⟩) (hroot ⟨i.1, hlt⟩)
          ((conormalSubspace μ x).neg_mem hw_mem) (y := y)
        rw [← sub_eq_add_neg] at hinv
        rw [hinv, h0 ⟨i.1, hlt⟩]
      rw [← hl, eigenLinearForm_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    · by_cases heq0 : i.1 = n
      · simp only [dite_eq_right hlt, ite_eq_left heq0]
        have hsub_mem : y - w ∈ cotangentAmbient x :=
          (cotangentAmbient x).sub_mem hy (conormalSubspace_le_cotangentAmbient hx hw_mem)
        simpa [Pi.sub_apply] using mem_cotangentAmbient_iff.mp hsub_mem
      · by_cases heq1 : i.1 = n + 1
        · simp only [dite_eq_right hlt, ite_eq_right heq0, ite_eq_left heq1]
          have hcalc : ∑ j : Fin (n + 3), μ j * x j * (y j - w j) =
              b₁ - t * (∑ j : Fin (n + 3), μ j * x j ^ 2) - s * c₀ := by
            simp only [b₁, c₀, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hcalc, hq1, mul_zero, sub_zero]
          dsimp [s]
          field_simp [hc₀]
          ring
        · simp only [dite_eq_right hlt, ite_eq_right heq0, ite_eq_right heq1]
          have hcalc : ∑ j : Fin (n + 3), μ j ^ 2 * x j * (y j - w j) =
              b₂ - t * c₀ - s * c₁ := by
            simp only [b₂, c₀, c₁, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hcalc]
          dsimp [t]
          field_simp [hc₀]
          ring
  have hunit : IsUnit (augmentedMatrix μ x a).det :=
    isUnit_iff_ne_zero.mpr (det_augmentedMatrix_ne_zero hμ hxne ha haμ)
  have hyw : y - w = 0 := by
    have h := congrArg (augmentedMatrix μ x a)⁻¹.mulVec hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h
  rw [sub_eq_zero.mp hyw]
  exact hw_mem

/-- The linear functional `y \mapsto \ell_a(y)` on `K^N`. -/
def eigenLinearMap {N : ℕ} (μ x : Fin N → K) (a : K) : (Fin N → K) →ₗ[K] K where
  toFun := eigenLinearForm μ x a
  map_add' := eigenLinearForm_add μ x a
  map_smul' c y := by simpa using eigenLinearForm_smul μ x a c y

@[simp]
lemma eigenLinearMap_apply {N : ℕ} (μ x : Fin N → K) (a : K) (y : Fin N → K) :
    eigenLinearMap μ x a y = eigenLinearForm μ x a y := by rfl

/-- The descended linear functional `\ell_a \in (T^*_{[x]} X)^*` on the cotangent space
`cotangentSpace μ x`. -/
def eigenCotangentFunctional {N : ℕ} {μ x : Fin N → K} {a : K}
    (hx : OnQuadricIntersection μ x) (ha : ∀ i : Fin N, a ≠ μ i)
    (hroot : (auxPoly μ x).eval a = 0) :
    Module.Dual K (cotangentSpace μ x) :=
  Submodule.liftQ ((conormalSubspace μ x).comap (cotangentAmbient x).subtype)
    ((eigenLinearMap μ x a).comp (cotangentAmbient x).subtype)
    (by
      intro ⟨w, hw⟩ hwmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker,
        LinearMap.comp_apply, eigenLinearMap_apply] at hwmem ⊢
      have h := eigenLinearForm_conormal_invariant hx ha hroot hwmem (y := 0)
      rw [zero_add] at h
      simpa [eigenLinearForm_def] using h)

@[simp]
lemma eigenCotangentFunctional_mk {N : ℕ} {μ x : Fin N → K} {a : K}
    (hx : OnQuadricIntersection μ x) (ha : ∀ i : Fin N, a ≠ μ i)
    (hroot : (auxPoly μ x).eval a = 0) (y : cotangentAmbient x) :
    eigenCotangentFunctional hx ha hroot (Submodule.Quotient.mk y) =
      eigenLinearForm μ x a y.1 := by rfl

/-- The linear map `T^*_{[x]} X \to K^n` evaluating all `n` separation-of-variables linear forms
`(\ell_1, \dots, \ell_n)`. -/
def eigenCotangentMap {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hx : OnQuadricIntersection μ x) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    cotangentSpace μ x →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun k ↦ eigenCotangentFunctional hx (haμ k) (hroot k)

/-- The map `T^*_{[x]} X \to K^n` given by `(\ell_1, \dots, \ell_n)` is a linear isomorphism
(Section 4, line 178). -/
theorem eigenCotangentMap_bijective {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hxne : ∀ i : Fin (n + 3), x i ≠ 0) (ha : Function.Injective a) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    Function.Bijective (eigenCotangentMap hx haμ hroot) := by
  have hinj : Function.Injective (eigenCotangentMap hx haμ hroot) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h0 : ∀ k : Fin n, eigenLinearForm μ x (a k) y = 0 := by
      intro k
      have hk := congr_fun (LinearMap.mem_ker.mp hv) k
      simpa [eigenCotangentMap] using hk
    have hmem := eigenLinearForm_eq_zero_imp_mem_conormal hμ hx hxne ha haμ hroot hy h0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
  have hfin : Module.finrank K (cotangentSpace μ x) = Module.finrank K (Fin n → K) := by
    rw [finrank_cotangentSpace hμ hx, Module.finrank_fin_fun]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- The `n` linear functionals `\ell_1, \dots, \ell_n` on `T^*_{[x]} X` are linearly independent
(Section 4, line 178). -/
theorem eigenLinearForm_linearIndependent {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hxne : ∀ i : Fin (n + 3), x i ≠ 0) (ha : Function.Injective a) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    LinearIndependent K (fun k : Fin n ↦ eigenCotangentFunctional hx (haμ k) (hroot k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k₀
  obtain ⟨v, hv⟩ := (eigenCotangentMap_bijective hμ hx hxne ha haμ hroot).2 (Pi.single k₀ 1)
  have hval := congrArg (fun f : Module.Dual K (cotangentSpace μ x) ↦ f v) hc
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at hval
  have hfk : ∀ k : Fin n, eigenCotangentFunctional hx (haμ k) (hroot k) v =
      Pi.single (M := fun _ ↦ K) k₀ 1 k := fun k ↦ by
    simpa [eigenCotangentMap] using congr_fun hv k
  simp_rw [hfk] at hval
  simpa [Pi.single_apply] using hval

/-- The `n` linear functionals `\ell_1, \dots, \ell_n` span the dual `(T^*_{[x]} X)^*`, hence form
a basis of `(T^*_{[x]} X)^*`. -/
theorem eigenLinearForm_span_eq_top {n : ℕ} {μ x : Fin (n + 3) → K} {a : Fin n → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hxne : ∀ i : Fin (n + 3), x i ≠ 0) (ha : Function.Injective a) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    Submodule.span K (Set.range (fun k : Fin n ↦ eigenCotangentFunctional hx (haμ k) (hroot k))) =
      ⊤ := by
  have hli := eigenLinearForm_linearIndependent hμ hx hxne ha haμ hroot
  have hcard : Module.finrank K
      (Submodule.span K
        (Set.range (fun k : Fin n ↦ eigenCotangentFunctional hx (haμ k) (hroot k)))) =
      Module.finrank K (Module.Dual K (cotangentSpace μ x)) := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, Subspace.dual_finrank_eq,
      finrank_cotangentSpace hμ hx]
    omega
  exact Submodule.eq_top_of_finrank_eq hcard

end PaperMatrixAndLinearIndependence

section ErrataCounterexamples

/-- Concrete witness over `\mathbb{C}` (`N = 4`, `\mu = (0, 1, 2, 3)`, `x = (1, i, i, 1)`,
`a = 3/2`, `y = (1, 0, 0, -1)`) showing that at a root `a` of `p(z)`,
`\mathrm{tr}(\Phi(a)^2) = 2 \ell_a(y)^2 \ne -\ell_a(y)^2` (contrasting with Section 4, line 162,
which wrote `\mathrm{tr}(\Phi^2) = -\lambda_k^2`). -/
theorem errata_trace_counterexample :
    let μ : Fin 4 → ℂ := ![0, 1, 2, 3]
    let x : Fin 4 → ℂ := ![1, Complex.I, Complex.I, 1]
    let y : Fin 4 → ℂ := ![1, 0, 0, -1]
    let a : ℂ := 3 / 2
    Function.Injective μ ∧
      OnQuadricIntersection μ x ∧
      y ∈ cotangentAmbient x ∧
      (∀ i : Fin 4, a ≠ μ i) ∧
      (auxPoly μ x).eval a = 0 ∧
      (higgsField μ x y a * higgsField μ x y a).trace = 2 * (eigenLinearForm μ x a y) ^ 2 ∧
      (higgsField μ x y a * higgsField μ x y a).trace ≠ -(eigenLinearForm μ x a y) ^ 2 := by
  intro μ x y a
  have hμ : Function.Injective μ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [μ] at h ⊢
  have hx : OnQuadricIntersection μ x := by
    rw [onQuadricIntersection_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp [x] at this
    · simp [x, Fin.sum_univ_four]
    · simp [μ, x, Fin.sum_univ_four]
      ring
  have hy : y ∈ cotangentAmbient x := by
    rw [mem_cotangentAmbient_iff]
    simp [x, y, Fin.sum_univ_four]
  have ha : ∀ i : Fin 4, a ≠ μ i := by
    intro i
    fin_cases i <;> simp [a, μ] <;> norm_num
  have hp : (auxPoly μ x).eval a = 0 := by
    rw [auxPoly_eval_eq_mul_sum μ x ha]
    have hsum : ∑ i : Fin 4, x i ^ 2 / (a - μ i) = 0 := by
      simp only [Fin.sum_univ_four, x, μ, a, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Complex.I_sq]
      norm_num
    rw [hsum, mul_zero]
  have htr : (higgsField μ x y a * higgsField μ x y a).trace =
      2 * (eigenLinearForm μ x a y) ^ 2 :=
    trace_higgsField_sq_at_root ha hp
  have hl : eigenLinearForm μ x a y = 4 / 3 := by
    simp only [eigenLinearForm_def, Fin.sum_univ_four, x, y, μ, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  refine ⟨hμ, hx, hy, ha, hp, htr, ?_⟩
  rw [htr, hl]
  norm_num

/-- Concrete witness over `\mathbb{C}` (`N = 4`, `n = 1`, `\mu = (0, 1, 2, 3)`, `x = (1, i, i, 1)`,
`a = (3/2)`) showing that the `(N - 1) \times N` matrix `paperMatrix μ x a` has nontrivial kernel
containing `x`, while the square augmentation `augmentedMatrix μ x a` has determinant `64 / 3`,
which differs from both `\pm (1 / 12)` produced by Section 4, line 175 by the missing factor
`c_0^4 = 4^4 = 256`. -/
theorem errata_matrix_counterexample :
    let μ : Fin 4 → ℂ := ![0, 1, 2, 3]
    let x : Fin 4 → ℂ := ![1, Complex.I, Complex.I, 1]
    let a : Fin 1 → ℂ := ![3 / 2]
    let paperFormula : ℂ :=
      (∏ i : Fin 4, x i / (auxPoly μ x).eval (μ i)) *
        (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j, (a j - a k)) *
        (∏ l : Fin 4, ∏ m ∈ Finset.Ioi l, (μ l - μ m))
    x ≠ 0 ∧
      (paperMatrix μ x a).mulVec x = 0 ∧
      (augmentedMatrix μ x a).det = 64 / 3 ∧
      paperFormula = -(1 / 12) ∧
      (augmentedMatrix μ x a).det ≠ paperFormula ∧
      (augmentedMatrix μ x a).det ≠ -paperFormula := by
  intro μ x a paperFormula
  have hμ : Function.Injective μ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [μ] at h ⊢
  have hx : OnQuadricIntersection μ x := by
    rw [onQuadricIntersection_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp [x] at this
    · simp [x, Fin.sum_univ_four]
    · simp [μ, x, Fin.sum_univ_four]
      ring
  have haμ : ∀ (k : Fin 1) (j : Fin 4), a k ≠ μ j := by
    intro k j
    fin_cases k; fin_cases j <;> simp [a, μ] <;> norm_num
  have hroot : ∀ k : Fin 1, (auxPoly μ x).eval (a k) = 0 := by
    intro k
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [auxPoly_eval_eq_mul_sum μ x (haμ 0)]
    have hsum : ∑ i : Fin 4, x i ^ 2 / (a 0 - μ i) = 0 := by
      simp only [Fin.sum_univ_four, x, μ, a, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Complex.I_sq]
      norm_num
    rw [hsum, mul_zero]
  have hker : (paperMatrix μ x a).mulVec x = 0 :=
    paperMatrix_mulVec_x hx haμ hroot
  have hdet : (augmentedMatrix μ x a).det = 64 / 3 := by
    rw [det_augmentedMatrix μ x a haμ]
    have h1 : (∏ j : Fin 4, x j) = -1 := by
      simp only [Fin.prod_univ_four, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      calc
        (1 : ℂ) * Complex.I * Complex.I * 1 = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    have h2 : (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, (a j - a i)) = 1 := by
      simp
    have h3 : (∏ l : Fin 4, ∏ k ∈ Finset.Ioi l, (μ k - μ l)) = 12 := by
      simp only [Fin.prod_univ_four, μ]
      have hio0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
      have hio1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
      have hio2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
      have hio3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
      rw [hio0, hio1, hio2, hio3]
      simp [Fin.isValue]
      norm_num
    have h4 : (∏ k : Fin 1, ∏ j : Fin 4, (a k - μ j)) = 9 / 16 := by
      simp only [Fin.prod_univ_one, Fin.prod_univ_four, a, μ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    rw [h1, h2, h3, h4]
    norm_num
  have hpf : paperFormula = -(1 / 12) := by
    dsimp [paperFormula]
    have hp0 : (auxPoly μ x).eval (μ 0) = -6 := by
      rw [auxPoly_eval_mu]
      have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      rw [he0]; simp [μ, x]; norm_num
    have hp1 : (auxPoly μ x).eval (μ 1) = -2 := by
      rw [auxPoly_eval_mu]
      have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
      rw [he1]; simp [μ, x]; norm_num
    have hp2 : (auxPoly μ x).eval (μ 2) = 2 := by
      rw [auxPoly_eval_mu]
      have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      rw [he2]; simp [μ, x]; norm_num
    have hp3 : (auxPoly μ x).eval (μ 3) = 6 := by
      rw [auxPoly_eval_mu]
      have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
      rw [he3]; simp [μ, x]; norm_num
    have hfrac : (∏ i : Fin 4, x i / (auxPoly μ x).eval (μ i)) = -(1 / 144) := by
      rw [Fin.prod_univ_four, hp0, hp1, hp2, hp3]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      calc
        (1 : ℂ) / -6 * (Complex.I / -2) * (Complex.I / 2) * (1 / 6)
          = (Complex.I * Complex.I) / 144 := by ring
        _ = -(1 / 144) := by rw [hI]; ring
    have h2 : (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j, (a j - a k)) = 1 := by
      simp
    have h3 : (∏ l : Fin 4, ∏ m ∈ Finset.Ioi l, (μ l - μ m)) = 12 := by
      simp only [Fin.prod_univ_four, μ]
      have hio0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
      have hio1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
      have hio2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
      have hio3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
      rw [hio0, hio1, hio2, hio3]
      simp [Fin.isValue]
      norm_num
    rw [hfrac, h2, h3]
    norm_num
  refine ⟨((onQuadricIntersection_iff μ x).mp hx).1, hker, hdet, hpf, ?_, ?_⟩
  · rw [hdet, hpf]; norm_num
  · rw [hdet, hpf]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2506_23671
