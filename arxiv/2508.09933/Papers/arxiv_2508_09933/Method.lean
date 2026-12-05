module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2508_09933.Defs

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Method: Eigenvalue Structure, Splitting Field, and Period Divisibility

Formalization of Section 2 (Method) and Subsection 3.2 (Extension to periodically driven many-body
systems) of *Quantum recurrences and the arithmetic of Floquet dynamics* (`arXiv:2508.09933v3`).

## Main declarations

* `isDiagonalizable_of_pow_eq_smul`, `IsQuasiPeriodicWith.isDiagonalizable`,
  `HasQuasiPeriod.isDiagonalizable`: diagonalizability of quasi-periodic complex matrices via
  squarefree splitting of `X ^ n - C τ`.
* `exists_eigenvalue_representation_of_isQuasiPeriodicWith`, `exists_eigenvalue_representation`:
  eigenvalue parameterization `λ i = ζ ^ k i * τ₀` and characteristic-polynomial root property.
* `lemma_one_gcd`, `lemma_one_bezout`: Lemma 2.1 (labeled `lemma:lemma 1`, parts (a) and (b)),
  showing `gcd(R, n) = 1` and integer weights `a i` with `∑ i, a i = 0` and
  `∑ i, a i * k i ≡ 1 [ZMOD n]`.
* `isPrimitiveRoot_eq_prod_eigval_zpow`, `isPrimitiveRoot_mem_splittingFieldOver`,
  `nthRoot_phase_mem_splittingFieldOver`, `splittingFieldOver_eq_adjoin_isPrimitiveRoot_root`:
  Eqs. (8)–(9) and the accompanying Section 2 derivation, showing `ζ ∈ L`, `τ₀ ∈ L`, and
  `L = K(ζ, τ₀)`.
* `totient_period_dvd_factorial_mul_finrank`, `totient_period_dvd_of_isAlgebraic_entries`:
  Theorem 2.2 (labeled `Theorem 1`, `n.totient ∣ d! * [K : ℚ]`).
* `isRootOfUnity_exp_neg_rat_mul_pi`, `isRootOfUnity_exp_neg_div_mul_pi`,
  `manyBody_period_dvd`: Subsection 3.2, extending Theorem 2.2 to stepwise-drive many-body
  Floquet unitaries `U = U₁ * U₂`.

## Source correspondence

* `main.tex` lines 160–261 (Section 2) and lines 307–320 (Subsection 3.2).
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2508_09933

/-! ### Diagonalizability and Eigenvalue Parameterization -/

section Eigenvalues

private lemma units_conj_pow {d : ℕ} (u : GL (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    (((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (u : Matrix (Fin d) (Fin d) ℂ)) ^ m =
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A ^ m *
        (u : Matrix (Fin d) (Fin d) ℂ) := by
  induction m with
  | zero => simp [Matrix.mul_assoc]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc]
    have hmul : (u : Matrix (Fin d) (Fin d) ℂ) *
        (((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * (A * (u : Matrix (Fin d) (Fin d) ℂ))) =
        A * (u : Matrix (Fin d) (Fin d) ℂ) := by
      simp [← Matrix.mul_assoc]
    rw [hmul]

private lemma units_inv_conj_pow {d : ℕ} (u : GL (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (m : ℕ) :
    ((u : Matrix (Fin d) (Fin d) ℂ) * A *
        ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) ^ m =
      (u : Matrix (Fin d) (Fin d) ℂ) * A ^ m *
        ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
  simpa using units_conj_pow u⁻¹ A m

private lemma eq_units_conj_of_conj_eq {d : ℕ} (u : GL (Fin d) ℂ)
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
      (u : Matrix (Fin d) (Fin d) ℂ) = B) :
    A = (u : Matrix (Fin d) (Fin d) ℂ) * B *
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← h]
  simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin d) (Fin d) ℂ)]

private lemma charpoly_eq_of_conj_diagonal {d : ℕ} (u : GL (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} {lam : Fin d → ℂ}
    (hdiag : ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U *
      (u : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal lam) :
    U.charpoly = ∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j)) := by
  have hchar : (Matrix.diagonal lam).charpoly = U.charpoly := by
    rw [← hdiag, Matrix.coe_units_inv u]
    exact Matrix.charpoly_units_conj' u U
  rw [← hchar, Matrix.charpoly_diagonal]

private lemma aeval_charpoly_eq_zero_of_conj_diagonal {d : ℕ} (u : GL (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} {lam : Fin d → ℂ}
    (hdiag : ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U *
      (u : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal lam) (i : Fin d) :
    Polynomial.aeval (lam i) U.charpoly = 0 := by
  rw [charpoly_eq_of_conj_diagonal u hdiag, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- If `U ^ n = τ • 1` over `ℂ` with `0 < n` and `τ ≠ 0`, then `U` is diagonalizable because
`X ^ n - C τ` is squarefree, splits over `ℂ`, and annihilates `U`. -/
theorem isDiagonalizable_of_pow_eq_smul {d n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : τ ≠ 0)
    {U : Matrix (Fin d) (Fin d) ℂ} (hpow : U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    U.IsDiagonalizable := by
  let p : ℂ[X] := Polynomial.X ^ n - Polynomial.C τ
  have hsep : p.Separable :=
    Polynomial.separable_X_pow_sub_C τ (Nat.cast_ne_zero.mpr hn.ne') hτ
  have hsp : p.Splits := IsAlgClosed.splits p
  have haev : Polynomial.aeval U p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, hpow, sub_self]
  exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp haev

/-- Every matrix satisfying `IsQuasiPeriodicWith U n τ` is diagonalizable over `ℂ`. -/
theorem IsQuasiPeriodicWith.isDiagonalizable {d n : ℕ} {τ : ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h : IsQuasiPeriodicWith U n τ) : U.IsDiagonalizable := by
  rw [isQuasiPeriodicWith_iff] at h
  rcases h with ⟨hn, hτ, hpow⟩
  have hτ_ne : τ ≠ 0 := by
    intro h0
    have hnorm : ‖τ‖ = 1 := mem_unitary_complex_iff_norm.mp hτ
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact isDiagonalizable_of_pow_eq_smul hn hτ_ne hpow

/-- Every matrix with minimal quasi-period `n` is diagonalizable over `ℂ`. -/
theorem HasQuasiPeriod.isDiagonalizable {d n : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h : HasQuasiPeriod U n) : U.IsDiagonalizable := by
  rw [hasQuasiPeriod_iff] at h
  rcases h.1 with ⟨_, hτ⟩
  exact hτ.isDiagonalizable

/-- If `IsQuasiPeriodicWith U n τ`, `IsPrimitiveRoot ζ n`, and `τ₀ ^ n = τ`, then `U` is
diagonalizable with eigenvalues `lam i = ζ ^ k i * τ₀` that are roots of `U.charpoly`. -/
theorem exists_eigenvalue_representation_of_isQuasiPeriodicWith {d n : ℕ}
    {U : Matrix (Fin d) (Fin d) ℂ} {τ τ₀ ζ : ℂ}
    (hU : IsQuasiPeriodicWith U n τ) (hζ : IsPrimitiveRoot ζ n) (hτ₀ : τ₀ ^ n = τ) :
    ∃ (u : GL (Fin d) ℂ) (lam : Fin d → ℂ) (k : Fin d → ℤ),
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U * (u : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal lam ∧
      (∀ i, lam i = ζ ^ k i * τ₀) ∧
      (∀ i, Polynomial.aeval (lam i) U.charpoly = 0) := by
  have hdiag_ex : U.IsDiagonalizable := hU.isDiagonalizable
  rw [Matrix.isDiagonalizable_iff] at hdiag_ex
  obtain ⟨u, lam, hdiag⟩ := hdiag_ex
  rw [isQuasiPeriodicWith_iff] at hU
  rcases hU with ⟨hn, hτu, hpow⟩
  have hτ_ne : τ ≠ 0 := by
    intro h0
    have hnorm : ‖τ‖ = 1 := mem_unitary_complex_iff_norm.mp hτu
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hτ₀_ne : τ₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hτ₀
    exact hτ_ne hτ₀.symm
  have hdiag_pow : (Matrix.diagonal lam) ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← hdiag, units_conj_pow, hpow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.inv_mul]
  have hlam_pow : ∀ i : Fin d, lam i ^ n = τ := fun i ↦ by
    have hentry := congr_fun₂ hdiag_pow i i
    simpa [Matrix.diagonal_pow] using hentry
  have : NeZero n := ⟨hn.ne'⟩
  have hdiv : ∀ i : Fin d, ∃ k₀ : ℕ, ζ ^ k₀ = lam i / τ₀ := fun i ↦ by
    have hpow1 : (lam i / τ₀) ^ n = 1 := by
      rw [div_pow, hlam_pow i, hτ₀, div_self hτ_ne]
    obtain ⟨k₀, _, hk₀⟩ := hζ.eq_pow_of_pow_eq_one hpow1
    exact ⟨k₀, hk₀⟩
  choose k₀ hk₀ using hdiv
  refine ⟨u, lam, fun i ↦ (k₀ i : ℤ), hdiag, fun i ↦ ?_,
    fun i ↦ aeval_charpoly_eq_zero_of_conj_diagonal u hdiag i⟩
  rw [zpow_natCast, hk₀ i, div_mul_cancel₀ _ hτ₀_ne]

/-- Eigenvalue representation under `HasQuasiPeriod U n` in positive dimension `0 < d` when
`U ^ n = τ • 1`, `IsPrimitiveRoot ζ n`, and `τ₀ ^ n = τ`. -/
theorem exists_eigenvalue_representation {d n : ℕ} (hd : 0 < d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hn : HasQuasiPeriod U n)
    {τ τ₀ ζ : ℂ} (hpow : U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hζ : IsPrimitiveRoot ζ n) (hτ₀ : τ₀ ^ n = τ) :
    ∃ (u : GL (Fin d) ℂ) (lam : Fin d → ℂ) (k : Fin d → ℤ),
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U * (u : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal lam ∧
      (∀ i, lam i = ζ ^ k i * τ₀) ∧
      (∀ i, Polynomial.aeval (lam i) U.charpoly = 0) := by
  have hqp := hn
  rw [hasQuasiPeriod_iff] at hqp
  rcases hqp.1 with ⟨τ', hτ'⟩
  have hτ'_eq : τ' = τ := by
    rw [isQuasiPeriodicWith_iff] at hτ'
    have hmat : τ' • (1 : Matrix (Fin d) (Fin d) ℂ) = τ • (1 : Matrix (Fin d) (Fin d) ℂ) :=
      hτ'.2.2.symm.trans hpow
    have hentry := congr_fun₂ hmat ⟨0, hd⟩ ⟨0, hd⟩
    simpa using hentry
  subst hτ'_eq
  exact exists_eigenvalue_representation_of_isQuasiPeriodicWith hτ' hζ hτ₀

end Eigenvalues

/-! ### Lemma 1: GCD and Bézout Relations on Eigenvalue Exponents -/

section LemmaOne

private lemma pow_eq_smul_and_unitary_of_conj_diagonal {d n : ℕ} (hd : 0 < d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hn : HasQuasiPeriod U n) {τ τ₀ ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hτ₀ : τ₀ ^ n = τ) {u : GL (Fin d) ℂ} {lam : Fin d → ℂ}
    {k : Fin d → ℤ}
    (hdiag : ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U *
      (u : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal lam)
    (hlam : ∀ i : Fin d, lam i = ζ ^ k i * τ₀) :
    τ ∈ unitary ℂ ∧ τ ≠ 0 ∧ τ₀ ≠ 0 ∧ ζ ≠ 0 ∧
      ∀ i : Fin d, lam i ∈ unitary ℂ := by
  have hn_pos : 0 < n := hn.pos
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn_pos.ne'
  have hlam_pow : ∀ i : Fin d, lam i ^ n = τ := fun i ↦ by
    rw [hlam i, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (k i) (n : ℤ), zpow_mul,
      zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul, hτ₀]
  have hdiag_pow : (Matrix.diagonal lam) ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_pow, hlam_pow i]
    · simp [Matrix.diagonal_pow, hij]
  have hU_eq : U = (u : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal lam *
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) :=
    eq_units_conj_of_conj_eq u hdiag
  have hUn : U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hU_eq, units_inv_conj_pow, hdiag_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.mul_inv]
  have hqp := hn
  rw [hasQuasiPeriod_iff] at hqp
  rcases hqp.1 with ⟨τ', hτ'⟩
  rw [isQuasiPeriodicWith_iff] at hτ'
  have hτ_eq : τ = τ' := by
    have hentry := congr_fun₂ (hUn.symm.trans hτ'.2.2) ⟨0, hd⟩ ⟨0, hd⟩
    simpa using hentry
  have hτu : τ ∈ unitary ℂ := hτ_eq ▸ hτ'.2.1
  have hτ_norm : ‖τ‖ = 1 := mem_unitary_complex_iff_norm.mp hτu
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hτ_norm
    exact zero_ne_one hτ_norm
  have hτ₀_ne : τ₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hn_pos.ne'] at hτ₀
    exact hτ_ne hτ₀.symm
  have hτ₀_norm : ‖τ₀‖ = 1 := by
    have hpow1 : ‖τ₀‖ ^ n = 1 := by
      rw [← norm_pow, hτ₀, hτ_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg τ₀) hn_pos.ne').mp hpow1
  have hζ_norm : ‖ζ‖ = 1 := hζ.norm'_eq_one hn_pos.ne'
  refine ⟨hτu, hτ_ne, hτ₀_ne, hζ_ne, fun i ↦ ?_⟩
  rw [mem_unitary_complex_iff_norm, hlam i, norm_mul, norm_zpow, hζ_norm, one_zpow, one_mul,
    hτ₀_norm]

/-- **Lemma 2.1(a)** (`\label{lemma:lemma 1}`): If `U` has minimal quasi-period `n` and eigenvalues
`lam i = ζ ^ k i * τ₀`, then `R := Finset.univ.gcd (fun i ↦ (k i - k last).natAbs)` is coprime
to `n`. -/
theorem lemma_one_gcd {d n : ℕ} (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hn : HasQuasiPeriod U n) {τ τ₀ ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hτ₀ : τ₀ ^ n = τ) {u : GL (Fin d) ℂ} {lam : Fin d → ℂ} {k : Fin d → ℤ}
    (hdiag : ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U *
      (u : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal lam)
    (hlam : ∀ i : Fin d, lam i = ζ ^ k i * τ₀) :
    Nat.Coprime
      (Finset.univ.gcd fun i : Fin d ↦
        (k i - k ⟨d - 1, Nat.sub_lt hd one_pos⟩).natAbs) n := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd one_pos⟩
  let R : ℕ := Finset.univ.gcd fun i : Fin d ↦ (k i - k last).natAbs
  let g : ℕ := Nat.gcd R n
  have hn_pos : 0 < n := hn.pos
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right R n
  have hg_dvd_R : g ∣ R := Nat.gcd_dvd_left R n
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_n hn_pos
  let m : ℕ := n / g
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hg_dvd_n) hg_pos
  have hm_le : m ≤ n := Nat.div_le_self n g
  have hgn : g * m = n := Nat.mul_div_cancel' hg_dvd_n
  obtain ⟨_, _, hτ₀_ne, hζ_ne, hlam_u⟩ :=
    pow_eq_smul_and_unitary_of_conj_diagonal hd hn hζ hτ₀ hdiag hlam
  have hlam_last_ne : lam last ≠ 0 := by
    rw [hlam last]
    exact mul_ne_zero (zpow_ne_zero _ hζ_ne) hτ₀_ne
  have hpow_eq : ∀ i : Fin d, lam i ^ m = lam last ^ m := fun i ↦ by
    have hR_dvd : (R : ℤ) ∣ k i - k last :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hg_dvd_diff : (g : ℤ) ∣ k i - k last := (Int.natCast_dvd_natCast.mpr hg_dvd_R).trans hR_dvd
    obtain ⟨q, hq⟩ := hg_dvd_diff
    have hratio : lam i / lam last = ζ ^ (k i - k last) := by
      rw [hlam i, hlam last, mul_div_mul_right _ _ hτ₀_ne, zpow_sub₀ hζ_ne]
    have hratio_pow : (lam i / lam last) ^ m = 1 := by
      rw [hratio, ← zpow_natCast, ← zpow_mul, hq]
      have hexp : (g : ℤ) * q * (m : ℤ) = (n : ℤ) * q := by
        calc (g : ℤ) * q * (m : ℤ) = ((g * m : ℕ) : ℤ) * q := by push_cast; ring
          _ = (n : ℤ) * q := by rw [hgn]
      rw [hexp, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hlam_last_ne)] at hratio_pow
    exact hratio_pow
  have hU_eq : U = (u : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal lam *
      ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) :=
    eq_units_conj_of_conj_eq u hdiag
  have hUm : U ^ m = (lam last ^ m) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hdiag_m : (Matrix.diagonal lam) ^ m =
        (lam last ^ m) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_pow, hpow_eq i]
      · simp [Matrix.diagonal_pow, hij]
    rw [hU_eq, units_inv_conj_pow, hdiag_m, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.mul_inv]
  have htau'_u : lam last ^ m ∈ unitary ℂ := Submonoid.pow_mem _ (hlam_u last) m
  have hqp_m : IsQuasiPeriodicWith U m (lam last ^ m) :=
    isQuasiPeriodicWith_iff.mpr ⟨hm_pos, htau'_u, hUm⟩
  have hnot_lt : ¬ m < n := fun hlt ↦
    (hasQuasiPeriod_iff.mp hn).2 m hm_pos hlt ⟨lam last ^ m, hqp_m⟩
  have hm_eq : m = n := le_antisymm hm_le (not_lt.mp hnot_lt)
  have hg_eq : g = 1 := by
    have h1 : g * n = 1 * n := by
      calc g * n = g * m := by rw [hm_eq]
        _ = n := hgn
        _ = 1 * n := (one_mul n).symm
    exact Nat.eq_of_mul_eq_mul_right hn_pos h1
  exact hg_eq

private lemma exists_linear_comb_finset_gcd {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ b : ι → ℤ, ((s.gcd (fun i ↦ (f i).natAbs) : ℕ) : ℤ) = ∑ i ∈ s, b i * f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | insert x s hxs ih =>
    obtain ⟨b', hb'⟩ := ih
    let g₀ : ℕ := s.gcd (fun i ↦ (f i).natAbs)
    have hgcd : (insert x s).gcd (fun i ↦ (f i).natAbs) = Int.gcd (f x) (g₀ : ℤ) := by
      rw [Finset.gcd_insert, Int.gcd_def, Int.natAbs_natCast]
      rfl
    have hbez := Int.gcd_eq_gcd_ab (f x) (g₀ : ℤ)
    let u : ℤ := Int.gcdA (f x) (g₀ : ℤ)
    let v : ℤ := Int.gcdB (f x) (g₀ : ℤ)
    refine ⟨fun i ↦ if i = x then u else v * b' i, ?_⟩
    rw [hgcd, hbez, Finset.sum_insert hxs]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsum : ∑ i ∈ s, (if i = x then u else v * b' i) * f i =
        v * ∑ i ∈ s, b' i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ x := fun h ↦ hxs (h ▸ hi)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_assoc]
    rw [hsum, ← hb']
    change f x * u + (g₀ : ℤ) * v = u * f x + v * (g₀ : ℤ)
    ring

/-- **Lemma 2.1(b)** (`\label{lemma:lemma 1}`): Under the hypotheses of Lemma 2.1(a), there exist
integers `a : Fin d → ℤ` with `∑ i, a i = 0` and `∑ i, a i * k i ≡ 1 [ZMOD n]`. -/
theorem lemma_one_bezout {d n : ℕ} (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ}
    (hn : HasQuasiPeriod U n) {τ τ₀ ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hτ₀ : τ₀ ^ n = τ) {u : GL (Fin d) ℂ} {lam : Fin d → ℂ} {k : Fin d → ℤ}
    (hdiag : ((u⁻¹ : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * U *
      (u : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal lam)
    (hlam : ∀ i : Fin d, lam i = ζ ^ k i * τ₀) :
    ∃ a : Fin d → ℤ, (∑ i : Fin d, a i = 0) ∧ (∑ i : Fin d, a i * k i ≡ 1 [ZMOD n]) := by
  classical
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd one_pos⟩
  let R : ℕ := Finset.univ.gcd fun i : Fin d ↦ (k i - k last).natAbs
  have hcop : Nat.Coprime R n := lemma_one_gcd hd hn hζ hτ₀ hdiag hlam
  obtain ⟨b₀, hb₀⟩ := exists_linear_comb_finset_gcd (Finset.univ : Finset (Fin d))
    (fun i ↦ k i - k last)
  let s : Finset (Fin d) := Finset.univ.erase last
  let b : Fin d → ℤ := fun i ↦ if i = last then -(∑ j ∈ s, b₀ j) else b₀ i
  have hb_sum : ∑ i : Fin d, b i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ last)]
    have hs : ∑ i ∈ s, b i = ∑ i ∈ s, b₀ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp only [b]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)
    have hlast : b last = -(∑ j ∈ s, b₀ j) := by
      dsimp only [b]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    change b last + ∑ i ∈ s, b i = 0
    rw [hlast, hs, neg_add_cancel]
  have hb_comb : ∑ i : Fin d, b i * k i = (R : ℤ) := by
    have hsplit : ∑ i : Fin d, b i * k i =
        ∑ i ∈ s, b₀ i * (k i - k last) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ b i * k i) (Finset.mem_univ last)]
      have hlast : b last * k last = -(∑ j ∈ s, b₀ j) * k last := by
        dsimp only [b]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hrest : ∑ i ∈ s, b i * k i = ∑ i ∈ s, b₀ i * k i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        dsimp only [b]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
      change b last * k last + ∑ i ∈ s, b i * k i = _
      rw [hlast, hrest, neg_mul, Finset.sum_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hfull : ∑ i : Fin d, b₀ i * (k i - k last) = ∑ i ∈ s, b₀ i * (k i - k last) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ b₀ i * (k i - k last))
        (Finset.mem_univ last), sub_self, mul_zero, zero_add]
    rw [hsplit, ← hfull, ← hb₀]
  have hgcd_int : Int.gcd (R : ℤ) (n : ℤ) = 1 := by
    simpa [Int.gcd_def] using hcop
  have hbez_Rn := Int.gcd_eq_gcd_ab (R : ℤ) (n : ℤ)
  rw [hgcd_int, Int.ofNat_one] at hbez_Rn
  let S : ℤ := Int.gcdA (R : ℤ) (n : ℤ)
  let T : ℤ := Int.gcdB (R : ℤ) (n : ℤ)
  refine ⟨fun i ↦ S * b i, ?_, ?_⟩
  · rw [← Finset.mul_sum, hb_sum, mul_zero]
  · have hmul : ∑ i : Fin d, S * b i * k i = S * (R : ℤ) := by
      calc ∑ i : Fin d, S * b i * k i = ∑ i : Fin d, S * (b i * k i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = S * ∑ i : Fin d, b i * k i := (Finset.mul_sum _ _ _).symm
        _ = S * (R : ℤ) := by rw [hb_comb]
    rw [hmul, Int.modEq_iff_dvd]
    refine ⟨T, ?_⟩
    linear_combination hbez_Rn

end LemmaOne

/-! ### Splitting Field Containment (`L = K(ζₙ, τ^{1/n})`) -/

section SplittingFieldContainment

/-- Eq. (8): `ζ = ∏ i, λ i ^ a i` whenever `λ i = ζ ^ k i * τ₀`, `∑ i, a i = 0`, and
`∑ i, a i * k i ≡ 1 [ZMOD n]`. -/
theorem isPrimitiveRoot_eq_prod_eigval_zpow {d n : ℕ} (hn : 0 < n) {τ₀ ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hτ₀ : τ₀ ≠ 0) {lam : Fin d → ℂ} {k a : Fin d → ℤ}
    (hlam : ∀ i : Fin d, lam i = ζ ^ k i * τ₀)
    (ha_sum : ∑ i : Fin d, a i = 0)
    (ha_mod : ∑ i : Fin d, a i * k i ≡ 1 [ZMOD n]) :
    ζ = ∏ i : Fin d, lam i ^ a i := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hprod : ∏ i : Fin d, lam i ^ a i =
      (∏ i : Fin d, ζ ^ (a i * k i)) * (∏ i : Fin d, τ₀ ^ a i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hlam i, mul_zpow, ← zpow_mul, mul_comm (k i) (a i)]
  have h1 : ∏ i : Fin d, ζ ^ (a i * k i) = ζ ^ (∑ i : Fin d, a i * k i) :=
    Finset.prod_zpow_eq_zpow_sum_of_isUnit Finset.univ (Ne.isUnit hζ_ne) (fun i ↦ a i * k i)
  have h2 : ∏ i : Fin d, τ₀ ^ a i = τ₀ ^ (∑ i : Fin d, a i) :=
    Finset.prod_zpow_eq_zpow_sum_of_isUnit Finset.univ (Ne.isUnit hτ₀) a
  rw [hprod, h1, h2, ha_sum, zpow_zero, mul_one]
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ha_mod.symm
  have hexp : ∑ i : Fin d, a i * k i = 1 + (n : ℤ) * q := by linear_combination hq
  rw [hexp, zpow_add₀ hζ_ne, zpow_one, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]

/-- Every eigenvalue of `U` lies in `splittingFieldOver K U hU`. -/
private lemma eigval_mem_splittingFieldOver {d : ℕ} (K : IntermediateField ℚ ℂ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : HasEntriesIn K U) {lam : Fin d → ℂ}
    (haev : ∀ i : Fin d, Polynomial.aeval (lam i) U.charpoly = 0) (i : Fin d) :
    lam i ∈ splittingFieldOver K U hU := by
  rw [splittingFieldOver_def]
  refine IntermediateField.subset_adjoin K ((charPolyOver K U hU).rootSet ℂ) ?_
  rw [Polynomial.mem_rootSet_of_ne (charPolyOver_ne_zero K U hU)]
  have hmap : Polynomial.aeval (lam i) (charPolyOver K U hU) =
      Polynomial.aeval (lam i) U.charpoly := by
    rw [← map_charPolyOver K U hU, Polynomial.aeval_map_algebraMap]
  rw [hmap]
  exact haev i

/-- Consequence of Eq. (8): Any primitive `n`-th root of unity `ζ` lies in the splitting field `L`
of `U`'s characteristic polynomial over `K` when `U` has minimal quasi-period `n` and `0 < d`. -/
theorem isPrimitiveRoot_mem_splittingFieldOver {d n : ℕ} (hd : 0 < d)
    (K : IntermediateField ℚ ℂ) {U : Matrix (Fin d) (Fin d) ℂ} (hU : HasEntriesIn K U)
    (hn : HasQuasiPeriod U n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ζ ∈ splittingFieldOver K U hU := by
  have hqp := hn
  rw [hasQuasiPeriod_iff] at hqp
  rcases hqp.1 with ⟨τ, hτ⟩
  obtain ⟨τ₀, hτ₀⟩ := IsAlgClosed.exists_pow_nat_eq τ hn.pos
  obtain ⟨u, lam, k, hdiag, hlam, haev⟩ :=
    exists_eigenvalue_representation_of_isQuasiPeriodicWith hτ hζ hτ₀
  obtain ⟨_, _, hτ₀_ne, _, _⟩ :=
    pow_eq_smul_and_unitary_of_conj_diagonal hd hn hζ hτ₀ hdiag hlam
  obtain ⟨a, ha_sum, ha_mod⟩ := lemma_one_bezout hd hn hζ hτ₀ hdiag hlam
  have hζ_eq : ζ = ∏ i : Fin d, lam i ^ a i :=
    isPrimitiveRoot_eq_prod_eigval_zpow hn.pos hζ hτ₀_ne hlam ha_sum ha_mod
  rw [hζ_eq]
  exact prod_mem fun i _ ↦ zpow_mem (eigval_mem_splittingFieldOver K hU haev i) (a i)

/-- Eq. (9): Any `n`-th root `τ₀` of the global phase `τ` (with `U ^ n = τ • 1`) equals
`lam last / ζ ^ k last` and lies in `splittingFieldOver K U hU`. -/
theorem nthRoot_phase_mem_splittingFieldOver {d n : ℕ} (hd : 0 < d)
    (K : IntermediateField ℚ ℂ) {U : Matrix (Fin d) (Fin d) ℂ} (hU : HasEntriesIn K U)
    (hn : HasQuasiPeriod U n) {τ τ₀ ζ : ℂ}
    (hpow : U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hζ : IsPrimitiveRoot ζ n) (hτ₀ : τ₀ ^ n = τ) :
    τ₀ ∈ splittingFieldOver K U hU := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt hd one_pos⟩
  obtain ⟨u, lam, k, _, hlam, haev⟩ :=
    exists_eigenvalue_representation hd hn hpow hζ hτ₀
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn.pos.ne'
  have hτ₀_eq : τ₀ = lam last / ζ ^ k last := by
    rw [hlam last, mul_div_cancel_left₀ _ (zpow_ne_zero _ hζ_ne)]
  rw [hτ₀_eq]
  exact (splittingFieldOver K U hU).div_mem
    (eigval_mem_splittingFieldOver K hU haev last)
    (zpow_mem (isPrimitiveRoot_mem_splittingFieldOver hd K hU hn hζ) (k last))

/-- Consequence of Eqs. (8)–(9): The splitting field `L = splittingFieldOver K U hU` equals
`K(ζₙ, τ^{1/n})`. -/
theorem splittingFieldOver_eq_adjoin_isPrimitiveRoot_root {d n : ℕ} (hd : 0 < d)
    (K : IntermediateField ℚ ℂ) {U : Matrix (Fin d) (Fin d) ℂ} (hU : HasEntriesIn K U)
    (hn : HasQuasiPeriod U n) {τ τ₀ ζ : ℂ}
    (hpow : U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hζ : IsPrimitiveRoot ζ n) (hτ₀ : τ₀ ^ n = τ) :
    splittingFieldOver K U hU = IntermediateField.adjoin K ({ζ, τ₀} : Set ℂ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, lam, k, hdiag, hlam, _⟩ :=
      exists_eigenvalue_representation hd hn hpow hζ hτ₀
    rw [splittingFieldOver_def, IntermediateField.adjoin_le_iff]
    intro μ hμ
    rw [Polynomial.mem_rootSet_of_ne (charPolyOver_ne_zero K U hU)] at hμ
    have hμ_eval : Polynomial.eval μ U.charpoly = 0 := by
      rw [← Polynomial.coe_aeval_eq_eval, ← map_charPolyOver K U hU,
        Polynomial.aeval_map_algebraMap]
      exact hμ
    rw [charpoly_eq_of_conj_diagonal u hdiag, Polynomial.eval_prod] at hμ_eval
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hμ_eval
    have hμ_eq : μ = lam i := sub_eq_zero.mp (by simpa using hi)
    rw [hμ_eq, hlam i]
    have hζ_mem : ζ ∈ IntermediateField.adjoin K ({ζ, τ₀} : Set ℂ) :=
      IntermediateField.subset_adjoin K {ζ, τ₀} (by simp)
    have hτ₀_mem : τ₀ ∈ IntermediateField.adjoin K ({ζ, τ₀} : Set ℂ) :=
      IntermediateField.subset_adjoin K {ζ, τ₀} (by simp)
    exact (IntermediateField.adjoin K ({ζ, τ₀} : Set ℂ)).mul_mem
      (zpow_mem hζ_mem (k i)) hτ₀_mem
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact isPrimitiveRoot_mem_splittingFieldOver hd K hU hn hζ
    · exact nthRoot_phase_mem_splittingFieldOver hd K hU hn hpow hζ hτ₀

end SplittingFieldContainment

/-! ### Theorem 1: Euler Totient Divisibility -/

section TheoremOne

private lemma finrank_restrictScalars_eq {K : IntermediateField ℚ ℂ}
    (L : IntermediateField K ℂ) :
    Module.finrank ℚ (L.restrictScalars ℚ) = Module.finrank ℚ L := by
  let e : (L.restrictScalars ℚ) ≃ₗ[ℚ] L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- **Theorem 2.2** (`\label{Theorem 1}`): If `U` is a `d × d` unitary matrix with entries in a
finite extension `K` of `ℚ`, and `U` has minimal quasi-period `n`, then
`n.totient ∣ d! * [K : ℚ]`. -/
theorem totient_period_dvd_factorial_mul_finrank {d : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU_unitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : HasEntriesIn K U) {n : ℕ}
    (hn : HasQuasiPeriod U n) :
    n.totient ∣ d.factorial * Module.finrank ℚ K := by
  by_cases hd0 : d = 0
  · subst hd0
    have hqp1 : IsQuasiPeriodicWith U 1 1 := by
      rw [isQuasiPeriodicWith_iff]
      refine ⟨one_pos, Submonoid.one_mem _, ?_⟩
      ext i
      exact Fin.elim0 i
    have hn_not_gt : ¬ 1 < n := fun hlt ↦
      (hasQuasiPeriod_iff.mp hn).2 1 one_pos hlt ⟨1, hqp1⟩
    have hn1 : n = 1 := le_antisymm (not_lt.mp hn_not_gt) hn.pos
    rw [hn1, Nat.totient_one]
    exact one_dvd _
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.pos.ne'
    have hζ_mem : ζ ∈ splittingFieldOver K U hU :=
      isPrimitiveRoot_mem_splittingFieldOver hd K hU hn hζ
    let L : IntermediateField K ℂ := splittingFieldOver K U hU
    let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
    have hle : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hζ_mem
    have : NeZero n := ⟨hn.pos.ne'⟩
    have : IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ
        (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) hζ).mpr rfl
    have hcyc_finrank :
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = n.totient :=
      IsCyclotomicExtension.Rat.finrank n ↥(IntermediateField.adjoin ℚ ({ζ} : Set ℂ))
    have hdvd_L' : n.totient ∣ Module.finrank ℚ L' := by
      rw [← hcyc_finrank]
      exact ⟨_, (IntermediateField.finrank_bot_mul_relfinrank hle).symm⟩
    have hdvd_L : n.totient ∣ Module.finrank ℚ L := by
      rwa [finrank_restrictScalars_eq L] at hdvd_L'
    have : Polynomial.IsSplittingField K L (charPolyOver K U hU) :=
      isSplittingField_splittingFieldOver K U hU
    have : FiniteDimensional K L :=
      Polynomial.IsSplittingField.finiteDimensional L (charPolyOver K U hU)
    have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
      Module.finrank_mul_finrank ℚ K L
    have hdvd_fact : Module.finrank K L ∣ d.factorial :=
      splittingFieldOver_finrank_dvd_factorial K U hU
    have hdvd_prod : Module.finrank ℚ L ∣ d.factorial * Module.finrank ℚ K := by
      rw [← htower, mul_comm (Module.finrank ℚ K) (Module.finrank K L)]
      exact Nat.mul_dvd_mul_right hdvd_fact (Module.finrank ℚ K)
    exact hdvd_L.trans hdvd_prod

/-- Theorem 2.2 instantiated on the entry field `K := ℚ({U i j})` when all entries of `U` are
algebraic over `ℚ` (`main.tex` lines 238–240). -/
theorem totient_period_dvd_of_isAlgebraic_entries {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU_unitary : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU_alg : ∀ i j, IsAlgebraic ℚ (U i j)) :
    let K : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ (Set.range (fun p : Fin d × Fin d ↦ U p.1 p.2))
    HasEntriesIn K U ∧
      FiniteDimensional ℚ K ∧
      ∀ {n : ℕ}, HasQuasiPeriod U n → n.totient ∣ d.factorial * Module.finrank ℚ K := by
  classical
  let S : Set ℂ := Set.range (fun p : Fin d × Fin d ↦ U p.1 p.2)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hS_fin : Finite S := Set.Finite.to_subtype (Set.finite_range _)
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro x ⟨p, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (hU_alg p.1 p.2)
  have hK_fin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS_int
  have hK_ent : HasEntriesIn K U := by
    rw [hasEntriesIn_iff]
    intro i j
    exact IntermediateField.subset_adjoin ℚ S ⟨(i, j), rfl⟩
  refine ⟨hK_ent, hK_fin, fun {_} hn ↦ ?_⟩
  exact totient_period_dvd_factorial_mul_finrank K hU_unitary hK_ent hn

end TheoremOne

/-! ### Subsection 3.2: Many-Body Stepwise-Drive Floquet Systems -/

section ManyBody

/-- For any rational `q : ℚ`, `exp (-i * q * π)` is a root of unity (of order dividing `2 * q.den`),
formalizing the assumption `κ_i = (p_i / q_i) * π` in Subsection 3.2. -/
theorem isRootOfUnity_exp_neg_rat_mul_pi (q : ℚ) :
    ∃ m : ℕ, 0 < m ∧ (Complex.exp ((-((q : ℝ) * Real.pi) : ℝ) * Complex.I)) ^ m = 1 := by
  refine ⟨2 * q.den, Nat.mul_pos two_pos q.pos, ?_⟩
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨-q.num, ?_⟩
  push_cast
  have hq : ((q : ℝ) : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
    exact_mod_cast Rat.mul_den_eq_num q
  linear_combination -((2 * Real.pi : ℂ) * Complex.I) * hq

/-- Explicit `p / q * π` form of `isRootOfUnity_exp_neg_rat_mul_pi`. -/
theorem isRootOfUnity_exp_neg_div_mul_pi (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ m : ℕ, 0 < m ∧
      (Complex.exp ((-(((p : ℝ) / q) * Real.pi) : ℝ) * Complex.I)) ^ m = 1 := by
  refine ⟨2 * q, Nat.mul_pos two_pos hq, ?_⟩
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨-p, ?_⟩
  push_cast
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp

private lemma diagonal_mem_unitaryGroup_of_rootOfUnity {d : ℕ} (diag₁ : Fin d → ℂ)
    (hdiag₁ : ∀ i, ∃ m : ℕ, 0 < m ∧ diag₁ i ^ m = 1) :
    Matrix.diagonal diag₁ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hstar : star (Matrix.diagonal diag₁) = Matrix.diagonal (star ∘ diag₁) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.star_apply]
    · simp [Matrix.star_apply, hab, eq_comm]
  rw [hstar, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    obtain ⟨m, hm_pos, hm_pow⟩ := hdiag₁ i
    have hnorm_pow : ‖diag₁ i‖ ^ m = 1 := by
      rw [← norm_pow, hm_pow, norm_one]
    have hnorm : ‖diag₁ i‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm_pos.ne').mp hnorm_pow
    have hmul : diag₁ i * starRingEnd ℂ (diag₁ i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    simp [hmul]
  · simp [hij]

/-- **Subsection 3.2** (Many-body stepwise-drive Floquet systems): If `U = U₁ * U₂` where `U₁` is
diagonal with root-of-unity eigenvalues and `U₂ ∈ SU(d)` has entries algebraic over `ℚ`, then `U` is
unitary, has entries in the finite extension `K = ℚ(diag₁, U₂)`, and any minimal quasi-period `n`
satisfies `n.totient ∣ d! * [K : ℚ]`. -/
theorem manyBody_period_dvd {d : ℕ} (diag₁ : Fin d → ℂ)
    (hdiag₁ : ∀ i, ∃ m : ℕ, 0 < m ∧ diag₁ i ^ m = 1)
    {U₂ : Matrix (Fin d) (Fin d) ℂ} (hU₂ : U₂ ∈ Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hU₂_alg : ∀ i j, IsAlgebraic ℚ (U₂ i j)) :
    let U : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal diag₁ * U₂
    let K : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ
        (Set.range diag₁ ∪ Set.range (fun p : Fin d × Fin d ↦ U₂ p.1 p.2))
    U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      HasEntriesIn K U ∧
      FiniteDimensional ℚ K ∧
      ∀ {n : ℕ}, HasQuasiPeriod U n → n.totient ∣ d.factorial * Module.finrank ℚ K := by
  classical
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal diag₁ * U₂
  let S : Set ℂ := Set.range diag₁ ∪ Set.range (fun p : Fin d × Fin d ↦ U₂ p.1 p.2)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hU₁_u : Matrix.diagonal diag₁ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    diagonal_mem_unitaryGroup_of_rootOfUnity diag₁ hdiag₁
  have hU₂_u : U₂ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup hU₂
  have hU_u : U ∈ Matrix.unitaryGroup (Fin d) ℂ := Submonoid.mul_mem _ hU₁_u hU₂_u
  have hS_fin : Finite S :=
    Set.Finite.to_subtype ((Set.finite_range diag₁).union (Set.finite_range _))
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x hx
    rcases hx with ⟨i, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨m, hm_pos, hm_pow⟩ := hdiag₁ i
      refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C _ hm_pos.ne', ?_⟩
      simp [hm_pow]
    · exact isAlgebraic_iff_isIntegral.mp (hU₂_alg p.1 p.2)
  have hK_fin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS_int
  have hK_ent : HasEntriesIn K U := by
    rw [hasEntriesIn_iff]
    intro i j
    have hdiag_mem : ∀ a b : Fin d, Matrix.diagonal diag₁ a b ∈ K := fun a b ↦ by
      by_cases hab : a = b
      · subst hab
        simpa using IntermediateField.subset_adjoin ℚ S (Or.inl ⟨a, rfl⟩)
      · simp [hab]
    have hU₂_mem : ∀ a b : Fin d, U₂ a b ∈ K := fun a b ↦
      IntermediateField.subset_adjoin ℚ S (Or.inr ⟨(a, b), rfl⟩)
    dsimp only [U]
    rw [Matrix.mul_apply]
    refine K.sum_mem fun k _ ↦ K.mul_mem (hdiag_mem i k) (hU₂_mem k j)
  refine ⟨hU_u, hK_ent, hK_fin, fun {_} hn ↦ ?_⟩
  exact totient_period_dvd_factorial_mul_finrank K hU_u hK_ent hn

end ManyBody

end Papers.arxiv_2508_09933

end
