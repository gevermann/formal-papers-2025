module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2504_03013.WordDefs
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Generating Function for $a(a+s)$ Occurrences in $k$-ary Words

This module formalizes Section 2 (Theorem 2.3, Corollary 2.4, the alternative generating function
and recurrences, and Corollary 2.5) of `main.tex`
(`arXiv:2504.03013`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial PowerSeries

/-! ## Auxiliary matrices $\mathbf{A}_k$ and $\mathbf{B}_{k;i}$ and Cramer's rule -/

/-- The $k \times k$ lower-triangular matrix $\mathbf{A}_k$ with diagonal entries $1$,
subdiagonal entries $z$ at offset $s$, and $0$ elsewhere. -/
def matA (R : Type*) [CommRing R] (k s : ℕ) (z : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if s ≤ i.1 ∧ j.1 + s = i.1 then z
    else 0

theorem matA_def (R : Type*) [CommRing R] (k s : ℕ) (z : R) :
    matA R k s z =
      Matrix.of fun i j ↦
        if i = j then 1
        else if s ≤ i.1 ∧ j.1 + s = i.1 then z
        else 0 :=
  (rfl)

@[simp]
theorem matA_apply (R : Type*) [CommRing R] (k s : ℕ) (z : R) (i j : Fin k) :
    matA R k s z i j =
      if i = j then 1
      else if s ≤ i.1 ∧ j.1 + s = i.1 then z
      else 0 :=
  (rfl)

/-- The matrix $\mathbf{B}_{k;i}$ obtained from $\mathbf{A}_k$ by replacing column $i$ with the
all-ones vector. -/
def matB (R : Type*) [CommRing R] (k s : ℕ) (i : Fin k) (z : R) : Matrix (Fin k) (Fin k) R :=
  (matA R k s z).updateCol i (fun _ ↦ 1)

theorem matB_def (R : Type*) [CommRing R] (k s : ℕ) (i : Fin k) (z : R) :
    matB R k s i z = (matA R k s z).updateCol i (fun _ ↦ 1) :=
  (rfl)

@[simp]
theorem matB_apply (R : Type*) [CommRing R] (k s : ℕ) (i : Fin k) (z : R) (r c : Fin k) :
    matB R k s i z r c = if c = i then 1 else matA R k s z r c := by
  rw [matB_def, Matrix.updateCol_apply]

theorem det_matA {R : Type*} [CommRing R] (k : ℕ) {s : ℕ} (hs : 1 ≤ s) (z : R) :
    (matA R k s z).det = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Matrix.det_succ_column (matA R (m + 1) s z) (Fin.last m)]
    rw [Finset.sum_eq_single (Fin.last m)]
    · have hsign : (-1 : R) ^ ((Fin.last m : Fin (m + 1)).1 + (Fin.last m : Fin (m + 1)).1) =
          1 := by
        rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : (matA R (m + 1) s z).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
          matA R m s z := by
        ext a b
        simp [Fin.succAbove_last, Fin.ext_iff]
      rw [hsign, matA_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsub, ih]
      ring
    · intro r _ hr
      have hlt : r.1 < m :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun heq ↦ hr (Fin.ext heq))
      have h0 : matA R (m + 1) s z r (Fin.last m) = 0 := by
        rw [matA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
          ite_eq_right_iff.mpr (fun h ↦ by simp only [Fin.val_last] at h; omega)]
      rw [h0]
      ring
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private theorem det_matB_castSucc {R : Type*} [CommRing R] {m s : ℕ} (hs : 1 ≤ s) (i : Fin m)
    (z : R) :
    (matB R (m + 1) s i.castSucc z).det = (matB R m s i z).det := by
  rw [Matrix.det_succ_column (matB R (m + 1) s i.castSucc z) (Fin.last m)]
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hsign : (-1 : R) ^ ((Fin.last m : Fin (m + 1)).1 + (Fin.last m : Fin (m + 1)).1) =
        1 := by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hlast_ne : Fin.last m ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    have hentry : matB R (m + 1) s i.castSucc z (Fin.last m) (Fin.last m) = 1 := by
      rw [matB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast_ne), matA_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsub : (matB R (m + 1) s i.castSucc z).submatrix (Fin.last m).succAbove
        (Fin.last m).succAbove = matB R m s i z := by
      ext a b
      simp [Fin.succAbove_last, Fin.ext_iff]
    rw [hsign, hentry, hsub]
    ring
  · intro r _ hr
    have hlast_ne : Fin.last m ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    have hlt : r.1 < m :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun heq ↦ hr (Fin.ext heq))
    have h0 : matB R (m + 1) s i.castSucc z r (Fin.last m) = 0 := by
      rw [matB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hlast_ne), matA_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
        ite_eq_right_iff.mpr (fun h ↦ by simp only [Fin.val_last] at h; omega)]
    rw [h0]
    ring
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Expanding repeatedly along the final column gives
$\det(\mathbf{B}_{k;i}) = \det(\mathbf{B}_{i;i})$. -/
theorem det_matB_eq_diag {R : Type*} [CommRing R] {k s : ℕ} (hs : 1 ≤ s) (i : Fin k) (z : R) :
    (matB R k s i z).det = (matB R (i.1 + 1) s (Fin.last i.1) z).det := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_cases h : i.1 = m
    · have hi : i = Fin.last m := Fin.ext h
      subst hi
      rfl
    · have hlt : i.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) h
      let i' : Fin m := ⟨i.1, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      rw [hi, det_matB_castSucc hs i' z]
      exact ih i'

/-- Recurrence `\eqref{th1e1}`: $b_{m+2} = b_{m+1} + (-1)^{m+1} c_{m+1}$. -/
theorem det_matB_succ_recurrence {R : Type*} [CommRing R] (m : ℕ) {s : ℕ} (hs : 1 ≤ s) (z : R) :
    (matB R (m + 2) s (Fin.last (m + 1)) z).det =
      (matB R (m + 1) s (Fin.last m) z).det + (-1 : R) ^ (m + 1) * (matC R (m + 1) s z).det := by
  rw [Matrix.det_succ_row_zero]
  have hzero_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsum :
      (∑ j : Fin (m + 2), (-1 : R) ^ (j : ℕ) *
        matB R (m + 2) s (Fin.last (m + 1)) z 0 j *
        ((matB R (m + 2) s (Fin.last (m + 1)) z).submatrix Fin.succ j.succAbove).det) =
      (-1 : R) ^ ((0 : Fin (m + 2)) : ℕ) *
        matB R (m + 2) s (Fin.last (m + 1)) z 0 0 *
        ((matB R (m + 2) s (Fin.last (m + 1)) z).submatrix Fin.succ
          (0 : Fin (m + 2)).succAbove).det +
      (-1 : R) ^ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) *
        matB R (m + 2) s (Fin.last (m + 1)) z 0 (Fin.last (m + 1)) *
        ((matB R (m + 2) s (Fin.last (m + 1)) z).submatrix Fin.succ
          (Fin.last (m + 1)).succAbove).det := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))))]
    · rw [Finset.sum_pair hzero_ne]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : matB R (m + 2) s (Fin.last (m + 1)) z 0 j = 0 := by
        rw [matB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj.2), matA_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj.1),
          ite_eq_right_iff.mpr (fun h ↦ by simp only [Fin.val_zero] at h; omega)]
      rw [h0, mul_zero, zero_mul]
  rw [hsum]
  have he0 : matB R (m + 2) s (Fin.last (m + 1)) z 0 0 = 1 := by
    rw [matB_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hzero_ne), matA_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hel : matB R (m + 2) s (Fin.last (m + 1)) z 0 (Fin.last (m + 1)) = 1 := by
    rw [matB_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hsub0 : (matB R (m + 2) s (Fin.last (m + 1)) z).submatrix Fin.succ
      (0 : Fin (m + 2)).succAbove = matB R (m + 1) s (Fin.last m) z := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, matB_apply, matA_apply, Fin.ext_iff,
      Fin.val_succ, Fin.val_last]
    by_cases hb : b.1 = m
    · simp [hb]
    · have hb1 : b.1 + 1 ≠ m + 1 := by omega
      simp only [hb, hb1, ↓reduceIte]
      by_cases hab : a.1 = b.1
      · simp [hab]
      · have hab1 : a.1 + 1 ≠ b.1 + 1 := by omega
        simp only [hab, hab1, ↓reduceIte]
        have hcond : (s ≤ a.1 + 1 ∧ b.1 + 1 + s = a.1 + 1) ↔ (s ≤ a.1 ∧ b.1 + s = a.1) := by omega
        exact ite_congr (propext hcond) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsubl : (matB R (m + 2) s (Fin.last (m + 1)) z).submatrix Fin.succ
      (Fin.last (m + 1)).succAbove = matC R (m + 1) s z := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, matB_apply, matA_apply, matC_apply,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    have hne : b.1 ≠ m + 1 := by omega
    simp only [hne, ↓reduceIte]
    have h1 : (a.1 + 1 = b.1) ↔ (b.1 = a.1 + 1) := eq_comm
    exact ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [he0, hel, hsub0, hsubl]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last, mul_one]

/-- Diagonal determinant formula in 0-indexed form:
$\det(\mathbf{B}_{m+1;m+1}) = \sum_{j=0}^{\lfloor m/s \rfloor} (-z)^j$. -/
theorem det_matB_last {R : Type*} [CommRing R] {s : ℕ} (hs : 1 ≤ s) (m : ℕ) (z : R) :
    (matB R (m + 1) s (Fin.last m) z).det = ∑ j ∈ Finset.range (m / s + 1), (-z) ^ j := by
  induction m with
  | zero =>
    simp [Matrix.det_unique, Fin.default_eq_zero]
  | succ n ih =>
    rw [det_matB_succ_recurrence n hs z, ih, det_matC (Nat.succ_pos n) hs z]
    by_cases hmod : (n + 1) % s = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
      have hdvd : s ∣ n + 1 := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 1 ≤ (n + 1) / s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hs
      have hmul : (n + 1) / s * s = n + 1 := Nat.div_mul_cancel hdvd
      have hndiv : n / s + 1 = (n + 1) / s := by
        have hlt : n < s * ((n + 1) / s) := by rw [mul_comm]; omega
        have hge : ((n + 1) / s - 1) * s ≤ n := by
          have : ((n + 1) / s - 1) * s + s = (n + 1) / s * s := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
          omega
        have h1 : n / s < (n + 1) / s := Nat.div_lt_of_lt_mul hlt
        have h2 : (n + 1) / s - 1 ≤ n / s := (Nat.le_div_iff_mul_le hs).mpr hge
        omega
      have hsign : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1 - (n + 1) / s) =
          (-1 : R) ^ ((n + 1) / s) := by
        have hle : (n + 1) / s ≤ n + 1 := Nat.div_le_self (n + 1) s
        rw [← pow_add]
        have hexp : n + 1 + (n + 1 - (n + 1) / s) =
            2 * (n + 1 - (n + 1) / s) + (n + 1) / s := by omega
        rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [← mul_assoc, hsign, ← mul_pow, neg_one_mul, hndiv, Finset.sum_range_succ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), mul_zero, add_zero]
      have hndiv : n / s = (n + 1) / s := by
        have hdm := Nat.div_add_mod' n s
        have hmod_lt : n % s < s := Nat.mod_lt n hs
        have hne : n % s + 1 ≠ s := by
          intro heq
          apply hmod
          have : n + 1 = (n / s + 1) * s := by
            rw [Nat.add_mul, one_mul]
            omega
          rw [this, Nat.mul_mod_left]
        have hlt : n % s + 1 < s := by omega
        have h1 : n + 1 = (n % s + 1) + (n / s) * s := by omega
        rw [h1, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hlt, zero_add]
      rw [hndiv]

/-- Equation `\eqref{detB}`: $\det(\mathbf{B}_{ds+r;ds+r}) = \sum_{j=0}^d (-z)^j$ for
$1 \le r \le s$. -/
theorem det_matB_diag {R : Type*} [CommRing R] {s : ℕ} (d r : ℕ) (hs : 1 ≤ s)
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (z : R) :
    (matB R (d * s + r) s ⟨d * s + r - 1, by omega⟩ z).det =
      ∑ j ∈ Finset.range (d + 1), (-z) ^ j := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have heq : (⟨d * s + (r' + 1) - 1, by omega⟩ : Fin (d * s + (r' + 1))) =
      Fin.last (d * s + r') := by
    ext
    simp
  have hdiv : (d * s + r') / s = d := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (by omega), zero_add]
  rw [heq]
  exact (det_matB_last hs (d * s + r') z).trans (by rw [hdiv])

private theorem one_add_mul_geom_sum_neg {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (1 + z) * ∑ j ∈ Finset.range n, (-z) ^ j = 1 - (-z) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Closed form of `\eqref{detB}`: $(1 + z) \det(\mathbf{B}_{ds+r;ds+r}) = 1 - (-z)^{d+1}$. -/
theorem one_add_mul_det_matB_diag {R : Type*} [CommRing R] {s : ℕ} (d r : ℕ) (hs : 1 ≤ s)
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (z : R) :
    (1 + z) * (matB R (d * s + r) s ⟨d * s + r - 1, by omega⟩ z).det = 1 - (-z) ^ (d + 1) := by
  rw [det_matB_diag d r hs hr1 hrs z, one_add_mul_geom_sum_neg]

private theorem coeff_X_mul_eq {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

/-- Generating function equation $A_i(x) = x A(x)$ for $1 \le i \le s$ (0-indexed `i.1 < s`). -/
theorem wordAscEndGenFun_eq_X_mul_of_lt {R : Type*} [CommSemiring R] {k s : ℕ}
    {i : Fin k} (hi : i.1 < s) (q : R) :
    wordAscEndGenFun R k s i q = PowerSeries.X * wordAscGenFun R k s q := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_wordAscEndGenFun, coeff_X_mul_eq, coeff_wordAscGenFun]
    cases m with
    | zero => simp
    | succ r => exact wordAscEndPoly_succ_lt (Nat.succ_pos r) hi q

/-- Generating function equation $A_i(x) + (1 - q) x A_{i-s}(x) = x A(x)$ for `s ≤ i.1`. -/
theorem wordAscEndGenFun_add_mul_eq_X_mul_of_ge {R : Type*} [CommRing R] {k s : ℕ}
    {i : Fin k} (hi : s ≤ i.1) (q : R) :
    wordAscEndGenFun R k s i q +
      PowerSeries.C (1 - q) * PowerSeries.X *
        wordAscEndGenFun R k s ⟨i.1 - s, by omega⟩ q =
      PowerSeries.X * wordAscGenFun R k s q := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, map_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_X, mul_zero, zero_mul, add_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_wordAscEndGenFun, wordAscEndPoly_zero]
  | succ m =>
    rw [map_add, coeff_wordAscEndGenFun, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq,
      coeff_wordAscEndGenFun, coeff_X_mul_eq, coeff_wordAscGenFun]
    cases m with
    | zero => simp
    | succ r =>
      rw [wordAscEndPoly_succ_ge (Nat.succ_pos r) hi q]
      ring

/-- Matrix linear system $\mathbf{A}_k \cdot (A_i(x))_i = (x A(x))_i$. -/
theorem matA_mulVec_wordAscEndGenFun {R : Type*} [CommRing R] {k s : ℕ}
    (hs1 : 1 ≤ s) (q : R) (i : Fin k) :
    ∑ j : Fin k, matA R⟦X⟧ k s (PowerSeries.C (1 - q) * PowerSeries.X) i j *
        wordAscEndGenFun R k s j q =
      PowerSeries.X * wordAscGenFun R k s q := by
  by_cases hi : i.1 < s
  · rw [Finset.sum_eq_single i]
    · rw [matA_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
      exact wordAscEndGenFun_eq_X_mul_of_lt hi q
    · intro j _ hji
      rw [matA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji),
        ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · have hge : s ≤ i.1 := Nat.le_of_not_lt hi
    let j₀ : Fin k := ⟨i.1 - s, by omega⟩
    have hne : i ≠ j₀ := by
      intro h
      have := congrArg Fin.val h
      simp only [j₀] at this
      omega
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j₀} : Finset (Fin k)))]
    · rw [Finset.sum_pair hne]
      have h1 : matA R⟦X⟧ k s (PowerSeries.C (1 - q) * PowerSeries.X) i i = 1 := by
        rw [matA_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have h2 : matA R⟦X⟧ k s (PowerSeries.C (1 - q) * PowerSeries.X) i j₀ =
          PowerSeries.C (1 - q) * PowerSeries.X := by
        rw [matA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hge, by simp only [j₀]; omega⟩ h)]
      rw [h1, one_mul, h2]
      exact wordAscEndGenFun_add_mul_eq_X_mul_of_ge hge q
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hjne : j.1 + s ≠ i.1 := by
        intro heq
        apply hj.2
        ext
        simp only [j₀]
        omega
      rw [matA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hjne), zero_mul]

/-- Equation `\eqref{eqt0}` via Cramer's rule:
$A_i(x) = x A(x) \det(\mathbf{B}_{i;i})$. -/
theorem wordAscEndGenFun_eq_X_mul_det_matB {R : Type*} [CommRing R] {k s : ℕ}
    (hs1 : 1 ≤ s) (i : Fin k) (q : R) :
    wordAscEndGenFun R k s i q =
      PowerSeries.X * wordAscGenFun R k s q *
        (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) (PowerSeries.C (1 - q) * PowerSeries.X)).det := by
  let z : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  let M : Matrix (Fin k) (Fin k) R⟦X⟧ := matA R⟦X⟧ k s z
  let v : Fin k → R⟦X⟧ := fun j ↦ wordAscEndGenFun R k s j q
  let c : R⟦X⟧ := PowerSeries.X * wordAscGenFun R k s q
  have hMv : M.mulVec v = fun _ ↦ c := by
    funext r
    exact matA_mulVec_wordAscEndGenFun hs1 q r
  have hcramer : M.cramer (fun _ ↦ c) = v := by
    calc
      M.cramer (fun _ ↦ c) = M.adjugate.mulVec (M.mulVec v) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, hMv]
      _ = (M.adjugate * M).mulVec v := Matrix.mulVec_mulVec v M.adjugate M
      _ = (M.det • (1 : Matrix (Fin k) (Fin k) R⟦X⟧)).mulVec v := by
        rw [Matrix.adjugate_mul]
      _ = v := by
        rw [det_matA k hs1 z, one_smul, Matrix.one_mulVec]
  have hi := congrFun hcramer i
  rw [Matrix.cramer_apply] at hi
  have hcol : M.updateCol i (fun _ ↦ c) = M.updateCol i (c • fun _ ↦ (1 : R⟦X⟧)) := by
    congr 1
    funext r
    simp
  rw [hcol, Matrix.det_updateCol_smul] at hi
  change v i = c * (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det
  rw [← hi, ← matB_def, det_matB_eq_diag hs1 i z]

/-! ## Theorem 2.3: Explicit formula for $A(x)$ -/

/-- The denominator of $A(x)$ in Theorem 2.3 (`\eqref{th1e0}`). -/
noncomputable def wordAscDenom (R : Type*) [CommRing R] (k s : ℕ) (q : R) : R⟦X⟧ :=
  let k' : ℕ := (k - 1) % s + 1
  let k'' : ℕ := (k - 1) / s
  1 - PowerSeries.C ((k : R) - 2 + 2 * q) * PowerSeries.X -
    PowerSeries.C (((k : R) + (s : R) - 1 + q) * (1 - q)) * PowerSeries.X ^ 2 +
    (PowerSeries.C (k' : R) * (1 + PowerSeries.C (1 - q) * PowerSeries.X) -
      PowerSeries.C (s : R)) * PowerSeries.X *
      (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)

theorem wordAscDenom_def (R : Type*) [CommRing R] (k s : ℕ) (q : R) :
    wordAscDenom R k s q =
      let k' : ℕ := (k - 1) % s + 1
      let k'' : ℕ := (k - 1) / s
      1 - PowerSeries.C ((k : R) - 2 + 2 * q) * PowerSeries.X -
        PowerSeries.C (((k : R) + (s : R) - 1 + q) * (1 - q)) * PowerSeries.X ^ 2 +
        (PowerSeries.C (k' : R) * (1 + PowerSeries.C (1 - q) * PowerSeries.X) -
          PowerSeries.C (s : R)) * PowerSeries.X *
          (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1) :=
  (rfl)

private theorem divMod_eq_of_decomp {k s k' k'' : ℕ} (hs : 1 ≤ s) (hk'1 : 1 ≤ k')
    (hk's : k' ≤ s) (hk : k = k' + s * k'') :
    (k - 1) % s + 1 = k' ∧ (k - 1) / s = k'' := by
  have h1 : k - 1 = (k' - 1) + s * k'' := by omega
  have hlt : k' - 1 < s := by omega
  constructor
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    omega
  · rw [h1, mul_comm s k'', Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hlt, zero_add]

theorem wordAscDenom_eq_of_decomp {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : R) :
    wordAscDenom R k s q =
      1 - PowerSeries.C ((k : R) - 2 + 2 * q) * PowerSeries.X -
        PowerSeries.C (((k : R) + (s : R) - 1 + q) * (1 - q)) * PowerSeries.X ^ 2 +
        (PowerSeries.C (k' : R) * (1 + PowerSeries.C (1 - q) * PowerSeries.X) -
          PowerSeries.C (s : R)) * PowerSeries.X *
          (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1) := by
  obtain ⟨h1, h2⟩ := divMod_eq_of_decomp hs hk'1 hk's hk
  rw [wordAscDenom_def]
  dsimp only
  rw [h1, h2]

@[simp]
theorem constantCoeff_wordAscDenom (R : Type*) [CommRing R] (k s : ℕ) (q : R) :
    PowerSeries.constantCoeff (wordAscDenom R k s q) = 1 := by
  rw [wordAscDenom_def]
  dsimp only
  simp

private theorem one_sub_C_mul_X_mul_pow_mk {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun n ↦ a ^ n) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      coeff_X_mul_eq, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), pow_succ']
    ring

private theorem sum_fin_div_decomp {R : Type*} [AddCommMonoid R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk's : k' ≤ s) (hk : k = k' + s * k'') (f : ℕ → R) :
    ∑ i : Fin k, f (i.1 / s) = s • (∑ d ∈ Finset.range k'', f d) + k' • f k'' := by
  subst hk
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i / s)) (k' + s * k''), add_comm k' (s * k''),
    Finset.sum_range_add]
  congr 1
  · induction k'' with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, smul_add]
      congr 1
      calc
        ∑ x ∈ Finset.range s, f ((s * m + x) / s)
            = ∑ _x ∈ Finset.range s, f m := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Finset.mem_range] at hx
              rw [add_comm, mul_comm s m, Nat.add_mul_div_right _ _ hs,
                Nat.div_eq_of_lt hx, zero_add]
        _ = s • f m := by simp
  · calc
      ∑ x ∈ Finset.range k', f ((s * k'' + x) / s)
          = ∑ _x ∈ Finset.range k', f k'' := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [Finset.mem_range] at hx
            rw [add_comm, mul_comm s k'', Nat.add_mul_div_right _ _ hs,
              Nat.div_eq_of_lt (lt_of_lt_of_le hx hk's), zero_add]
      _ = k' • f k'' := by simp

private theorem one_add_mul_sum_one_sub_neg_pow {R : Type*} [CommRing R] (z : R) (k s k' k'' : ℕ)
    (hk : k = k' + s * k'') :
    (1 + z) * ((s : R) * (∑ d ∈ Finset.range k'', (1 - (-z) ^ (d + 1))) +
        (k' : R) * (1 - (-z) ^ (k'' + 1))) =
      (k : R) + ((k : R) + (s : R)) * z -
        ((k' : R) * (1 + z) - (s : R)) * (-z) ^ (k'' + 1) := by
  have hkR : (k : R) = (k' : R) + (s : R) * (k'' : R) := by
    have h : (k : R) = ((k' + s * k'' : ℕ) : R) := congrArg Nat.cast hk
    simpa [Nat.cast_add, Nat.cast_mul] using h
  have hgeom : (1 + z) * ∑ d ∈ Finset.range k'', (-z) ^ (d + 1) = (-z) * (1 - (-z) ^ k'') := by
    have hpow : ∑ d ∈ Finset.range k'', (-z) ^ (d + 1) =
        (-z) * ∑ d ∈ Finset.range k'', (-z) ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ pow_succ' (-z) d
    rw [hpow, ← mul_assoc, mul_comm (1 + z) (-z), mul_assoc, one_add_mul_geom_sum_neg]
  have hsum : ∑ d ∈ Finset.range k'', (1 - (-z) ^ (d + 1)) =
      (k'' : R) - ∑ d ∈ Finset.range k'', (-z) ^ (d + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum, mul_add, ← mul_assoc, mul_comm (1 + z) (s : R), mul_assoc, mul_sub, hgeom, hkR,
    pow_succ' (-z) k'']
  ring

/-- Theorem 2.3 (`\label{th1}`, `\eqref{th1e0}`), polynomial-factor form over any commutative ring:
$$\mathrm{wordAscDenom}(R, k, s, q) \cdot A(x) = (1 + (1 - q) x)^2.$$ -/
theorem wordAscDenom_mul_wordAscGenFun {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : R) :
    wordAscDenom R k s q * wordAscGenFun R k s q =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 := by
  rw [wordAscDenom_eq_of_decomp hs hk'1 hk's hk q]
  cases k'' with
  | zero =>
    have hkeq : k = k' := by omega
    have hle : k ≤ s := by omega
    have hA : wordAscGenFun R k s q = PowerSeries.mk (fun n ↦ (k : R) ^ n) := by
      ext n
      rw [coeff_wordAscGenFun, PowerSeries.coeff_mk, wordAscPoly_eq_pow_of_le R hle n q]
    have hden :
        1 - PowerSeries.C ((k : R) - 2 + 2 * q) * PowerSeries.X -
          PowerSeries.C (((k : R) + (s : R) - 1 + q) * (1 - q)) * PowerSeries.X ^ 2 +
          (PowerSeries.C (k' : R) * (1 + PowerSeries.C (1 - q) * PowerSeries.X) -
            PowerSeries.C (s : R)) * PowerSeries.X *
            (PowerSeries.C (q - 1) * PowerSeries.X) ^ (0 + 1) =
        (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C (k : R) * PowerSeries.X) := by
      subst hkeq
      simp only [zero_add, pow_one, map_sub, map_add, map_mul, map_ofNat, map_one]
      ring
    rw [hden, hA, mul_assoc, one_sub_C_mul_X_mul_pow_mk, mul_one]
  | succ m =>
    let z : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
    have hnegz : -z = PowerSeries.C (q - 1) * PowerSeries.X := by
      dsimp only [z]
      rw [map_sub, map_sub, map_one]
      ring
    have hA_eq : wordAscGenFun R k s q =
        1 + PowerSeries.X * wordAscGenFun R k s q *
          ∑ i : Fin k, (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det := by
      conv_lhs => rw [wordAscGenFun_eq_one_add_sum]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact wordAscEndGenFun_eq_X_mul_det_matB hs i q
    have hsum_det : (1 + z) ^ 2 *
        ∑ i : Fin k, (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det =
        (k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
          ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1) := by
      calc
        (1 + z) ^ 2 * ∑ i : Fin k, (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det
            = (1 + z) * ∑ i : Fin k,
                ((1 + z) * (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det) := by
              rw [sq, mul_assoc, Finset.mul_sum]
        _ = (1 + z) * ∑ i : Fin k, (1 - (-z) ^ (i.1 / s + 1)) := by
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [det_matB_last hs i.1 z, one_add_mul_geom_sum_neg]
        _ = (1 + z) * ((s : R⟦X⟧) * (∑ d ∈ Finset.range (m + 1), (1 - (-z) ^ (d + 1))) +
              (k' : R⟦X⟧) * (1 - (-z) ^ (m + 1 + 1))) := by
              rw [sum_fin_div_decomp hs hk's hk (fun d ↦ 1 - (-z) ^ (d + 1)),
                nsmul_eq_mul, nsmul_eq_mul]
        _ = (k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
              ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1) :=
              one_add_mul_sum_one_sub_neg_pow z k s k' (m + 1) hk
    have hmul : (1 + z) ^ 2 * wordAscGenFun R k s q =
        (1 + z) ^ 2 + PowerSeries.X * wordAscGenFun R k s q *
          ((k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
            ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1)) := by
      conv_lhs => rw [hA_eq]
      rw [mul_add, mul_one]
      congr 1
      calc
        (1 + z) ^ 2 * (PowerSeries.X * wordAscGenFun R k s q *
            ∑ i : Fin k, (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det)
            = PowerSeries.X * wordAscGenFun R k s q *
                ((1 + z) ^ 2 * ∑ i : Fin k, (matB R⟦X⟧ (i.1 + 1) s (Fin.last i.1) z).det) := by
              ring
        _ = _ := by rw [hsum_det]
    have hden_eq :
        1 - PowerSeries.C ((k : R) - 2 + 2 * q) * PowerSeries.X -
          PowerSeries.C (((k : R) + (s : R) - 1 + q) * (1 - q)) * PowerSeries.X ^ 2 +
          (PowerSeries.C (k' : R) * (1 + PowerSeries.C (1 - q) * PowerSeries.X) -
            PowerSeries.C (s : R)) * PowerSeries.X *
            (PowerSeries.C (q - 1) * PowerSeries.X) ^ (m + 1 + 1) =
        (1 + z) ^ 2 - PowerSeries.X *
          ((k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
            ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1)) := by
      rw [← hnegz]
      dsimp only [z]
      simp only [map_sub, map_add, map_mul, map_ofNat, map_one, map_natCast]
      ring
    rw [hden_eq, sub_mul]
    calc
      (1 + z) ^ 2 * wordAscGenFun R k s q -
          PowerSeries.X * ((k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
            ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1)) *
            wordAscGenFun R k s q
          = ((1 + z) ^ 2 + PowerSeries.X * wordAscGenFun R k s q *
              ((k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
                ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1))) -
            PowerSeries.X * ((k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
              ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (m + 1 + 1)) *
              wordAscGenFun R k s q := by rw [hmul]
      _ = (1 + z) ^ 2 := by ring

/-- Theorem 2.3 (`\label{th1}`, `\eqref{th1e0}`), inverse form over a field $K$. -/
theorem wordAscGenFun_eq_mul_inv {K : Type*} [Field K] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : K) :
    wordAscGenFun K k s q =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 * (wordAscDenom K k s q)⁻¹ := by
  have hunit : PowerSeries.constantCoeff (wordAscDenom K k s q) ≠ 0 := by
    rw [constantCoeff_wordAscDenom]
    exact one_ne_zero
  calc
    wordAscGenFun K k s q
        = (wordAscDenom K k s q)⁻¹ * (wordAscDenom K k s q * wordAscGenFun K k s q) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hunit, one_mul]
    _ = (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 * (wordAscDenom K k s q)⁻¹ := by
          rw [wordAscDenom_mul_wordAscGenFun hs hk'1 hk's hk q, mul_comm]

/-- Specialization $q = 1$: $(1 - k x) A(x)\mid_{q=1} = 1$. -/
theorem one_sub_mul_wordAscGenFun_one (R : Type*) [CommRing R] (k s : ℕ) :
    (1 - PowerSeries.C (k : R) * PowerSeries.X) * wordAscGenFun R k s 1 = 1 := by
  have h1 : wordAscGenFun R k s 1 = PowerSeries.mk (fun n ↦ (k : R) ^ n) := by
    ext n
    rw [coeff_wordAscGenFun, PowerSeries.coeff_mk, wordAscPoly_def]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (Fintype.card (Fin n → Fin k) : R) = (k : R) ^ n
    simp
  rw [h1, one_sub_C_mul_X_mul_pow_mk]

/-! ## Corollary 2.4 and alternative generating function and recurrences -/

theorem wordAscDenom_zero_eq {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') :
    wordAscDenom R k s 0 =
      1 - PowerSeries.C ((k : R) - 2) * PowerSeries.X -
        PowerSeries.C ((k : R) + (s : R) - 1) * PowerSeries.X ^ 2 -
        (PowerSeries.C ((k' : R) - (s : R)) + PowerSeries.C (k' : R) * PowerSeries.X) *
          (-PowerSeries.X) ^ (k'' + 2) := by
  rw [wordAscDenom_eq_of_decomp hs hk'1 hk's hk 0]
  have hpow : PowerSeries.X * (PowerSeries.C ((0 : R) - 1) * PowerSeries.X) ^ (k'' + 1) =
      -(-PowerSeries.X) ^ (k'' + 2) := by
    rw [zero_sub, map_neg, map_one, neg_one_mul, pow_succ' (-PowerSeries.X) (k'' + 1)]
    ring
  rw [mul_assoc, hpow]
  simp only [mul_zero, add_zero, sub_zero, mul_one, map_one, one_mul, map_sub]
  ring

/-- Corollary 2.4 (`\label{cor1}`, `\eqref{cor1e1}`), product form at $q = 0$. -/
theorem wordAscDenom_zero_mul_wordAscGenFun {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') :
    (1 - PowerSeries.C ((k : R) - 2) * PowerSeries.X -
      PowerSeries.C ((k : R) + (s : R) - 1) * PowerSeries.X ^ 2 -
      (PowerSeries.C ((k' : R) - (s : R)) + PowerSeries.C (k' : R) * PowerSeries.X) *
        (-PowerSeries.X) ^ (k'' + 2)) * wordAscGenFun R k s 0 =
      (1 + PowerSeries.X) ^ 2 := by
  rw [← wordAscDenom_zero_eq hs hk'1 hk's hk]
  simpa using wordAscDenom_mul_wordAscGenFun hs hk'1 hk's hk (0 : R)

/-- Corollary 2.4 (`\label{cor1}`, `\eqref{cor1e1}`), inverse form over a field $K$. -/
theorem wordAscGenFun_zero_eq_mul_inv {K : Type*} [Field K] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') :
    wordAscGenFun K k s 0 =
      (1 + PowerSeries.X) ^ 2 *
        (1 - PowerSeries.C ((k : K) - 2) * PowerSeries.X -
          PowerSeries.C ((k : K) + (s : K) - 1) * PowerSeries.X ^ 2 -
          (PowerSeries.C ((k' : K) - (s : K)) + PowerSeries.C (k' : K) * PowerSeries.X) *
            (-PowerSeries.X) ^ (k'' + 2))⁻¹ := by
  rw [← wordAscDenom_zero_eq hs hk'1 hk's hk]
  simpa using wordAscGenFun_eq_mul_inv (K := K) hs hk'1 hk's hk (0 : K)

private theorem coeff_X_pow_mul_eq {R : Type*} [CommSemiring R] (m n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) =
      if m ≤ n then PowerSeries.coeff (n - m) f else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp
    | succ t =>
      rw [pow_succ', mul_assoc, coeff_X_mul_eq, ih t]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem coeff_C_mul_X_pow_mul {R : Type*} [CommSemiring R] (c : R) (m n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ m * f) =
      if m ≤ n then c * PowerSeries.coeff (n - m) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs <;> simp

/-- Corollary 2.4: four-term recurrence for $a_n(0)$ when $n \ge k'' + 3$. -/
theorem wordAscPoly_zero_recurrence {R : Type*} [CommRing R] {k s k' k'' n : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'')
    (hn : k'' + 3 ≤ n) :
    wordAscPoly R k s n 0 =
      ((k : R) - 2) * wordAscPoly R k s (n - 1) 0 +
        ((k : R) + (s : R) - 1) * wordAscPoly R k s (n - 2) 0 +
        (-1 : R) ^ k'' * ((k' : R) - (s : R)) * wordAscPoly R k s (n - k'' - 2) 0 +
        (-1 : R) ^ k'' * (k' : R) * wordAscPoly R k s (n - k'' - 3) 0 := by
  have hgf := wordAscDenom_zero_mul_wordAscGenFun (R := R) hs hk'1 hk's hk
  have hexp :
      1 - PowerSeries.C ((k : R) - 2) * PowerSeries.X -
        PowerSeries.C ((k : R) + (s : R) - 1) * PowerSeries.X ^ 2 -
        (PowerSeries.C ((k' : R) - (s : R)) + PowerSeries.C (k' : R) * PowerSeries.X) *
          (-PowerSeries.X) ^ (k'' + 2) =
      1 - PowerSeries.C ((k : R) - 2) * PowerSeries.X ^ 1 -
        PowerSeries.C ((k : R) + (s : R) - 1) * PowerSeries.X ^ 2 -
        PowerSeries.C ((-1 : R) ^ k'' * ((k' : R) - (s : R))) * PowerSeries.X ^ (k'' + 2) -
        PowerSeries.C ((-1 : R) ^ k'' * (k' : R)) * PowerSeries.X ^ (k'' + 3) := by
    have hneg : (-PowerSeries.X : R⟦X⟧) ^ (k'' + 2) =
        PowerSeries.C ((-1 : R) ^ k'') * PowerSeries.X ^ (k'' + 2) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_add, neg_one_sq, mul_one,
        show (-1 : R⟦X⟧) = PowerSeries.C (-1 : R) by simp, ← map_pow]
    rw [hneg, pow_one, map_mul, map_mul, pow_succ' (PowerSeries.X : R⟦X⟧) (k'' + 2)]
    ring
  rw [hexp] at hgf
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  have hrhs : PowerSeries.coeff n ((1 + PowerSeries.X : R⟦X⟧) ^ 2) = 0 := by
    have hsq : (1 + PowerSeries.X : R⟦X⟧) ^ 2 =
        1 + PowerSeries.C (2 : R) * PowerSeries.X ^ 1 + PowerSeries.X ^ 2 := by
      rw [pow_one, map_ofNat]
      ring
    rw [hsq, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp [h0, h1, h2]
  rw [hrhs, sub_mul, sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub, map_sub,
    coeff_wordAscGenFun, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul,
    coeff_C_mul_X_pow_mul] at hcoeff
  have hle1 : 1 ≤ n := by omega
  have hle2 : 2 ≤ n := by omega
  have hle3 : k'' + 2 ≤ n := by omega
  simp only [hle1, hle2, hle3, hn, ↓reduceIte, coeff_wordAscGenFun, Nat.sub_add_eq] at hcoeff
  linear_combination hcoeff

/-- The series $s_{k''} = \sum_{i=0}^{k''} (q - 1)^i (k - i s) x^{i+1}$ from `\eqref{th1alteq}`. -/
noncomputable def wordAscAltSeries (R : Type*) [CommRing R] (k s : ℕ) (q : R) : R⟦X⟧ :=
  let k'' : ℕ := (k - 1) / s
  ∑ i ∈ Finset.range (k'' + 1),
    PowerSeries.C ((q - 1) ^ i * ((k : R) - (i : R) * (s : R))) * PowerSeries.X ^ (i + 1)

theorem wordAscAltSeries_def (R : Type*) [CommRing R] (k s : ℕ) (q : R) :
    wordAscAltSeries R k s q =
      let k'' : ℕ := (k - 1) / s
      ∑ i ∈ Finset.range (k'' + 1),
        PowerSeries.C ((q - 1) ^ i * ((k : R) - (i : R) * (s : R))) * PowerSeries.X ^ (i + 1) :=
  (rfl)

theorem wordAscAltSeries_eq_of_decomp {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : R) :
    wordAscAltSeries R k s q =
      ∑ i ∈ Finset.range (k'' + 1),
        PowerSeries.C ((q - 1) ^ i * ((k : R) - (i : R) * (s : R))) * PowerSeries.X ^ (i + 1) := by
  obtain ⟨_, h2⟩ := divMod_eq_of_decomp hs hk'1 hk's hk
  rw [wordAscAltSeries_def]
  dsimp only
  rw [h2]

private theorem one_add_mul_linear_sum {R : Type*} [CommRing R] (z : R) (k s k' k'' : ℕ)
    (hk : k = k' + s * k'') :
    (1 + z) * (∑ i ∈ Finset.range (k'' + 1), ((k : R) - (i : R) * (s : R)) * (-z) ^ i) =
      (k : R) - (s : R) * (∑ i ∈ Finset.range k'', (-z) ^ (i + 1)) -
        (k' : R) * (-z) ^ (k'' + 1) := by
  have hkR : (k : R) - (k'' : R) * (s : R) = (k' : R) := by
    have h : (k : R) = ((k' + s * k'' : ℕ) : R) := congrArg Nat.cast hk
    rw [h]
    push_cast
    ring
  have h1 : (1 + z) * ∑ i ∈ Finset.range (k'' + 1), ((k : R) - (i : R) * (s : R)) * (-z) ^ i =
      (∑ i ∈ Finset.range (k'' + 1), ((k : R) - (i : R) * (s : R)) * (-z) ^ i) -
      (∑ i ∈ Finset.range (k'' + 1), ((k : R) - (i : R) * (s : R)) * (-z) ^ (i + 1)) := by
    rw [show (1 + z) = 1 - (-z) by ring, sub_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
    ring
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ (fun i ↦ ((k : R) - (i : R) * (s : R)) *
    (-z) ^ (i + 1))]
  simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, hkR]
  have hdiff :
      (∑ i ∈ Finset.range k'', ((k : R) - ((i + 1 : ℕ) : R) * (s : R)) * (-z) ^ (i + 1)) -
      (∑ i ∈ Finset.range k'', ((k : R) - (i : R) * (s : R)) * (-z) ^ (i + 1)) =
      -(s : R) * ∑ i ∈ Finset.range k'', (-z) ^ (i + 1) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  linear_combination hdiff

/-- Factorization of the denominator in Theorem 2.3 by $(1 + (1 - q) x)^2$. -/
theorem wordAscDenom_eq_mul_one_sub_wordAscAltSeries {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : R) :
    wordAscDenom R k s q =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 * (1 - wordAscAltSeries R k s q) := by
  rw [wordAscDenom_eq_of_decomp hs hk'1 hk's hk q,
    wordAscAltSeries_eq_of_decomp hs hk'1 hk's hk q]
  let z : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  have hnegz : -z = PowerSeries.C (q - 1) * PowerSeries.X := by
    dsimp only [z]
    rw [map_sub, map_sub, map_one]
    ring
  have halt :
      (∑ i ∈ Finset.range (k'' + 1),
        PowerSeries.C ((q - 1) ^ i * ((k : R) - (i : R) * (s : R))) * PowerSeries.X ^ (i + 1)) =
      PowerSeries.X * ∑ i ∈ Finset.range (k'' + 1),
        ((k : R⟦X⟧) - (i : R⟦X⟧) * (s : R⟦X⟧)) * (-z) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hnegz, mul_pow, ← map_pow, pow_succ', map_mul, map_sub, map_mul, map_natCast, map_natCast,
      map_natCast]
    ring
  rw [halt]
  have hlin := one_add_mul_linear_sum z k s k' k'' hk
  have hgeom : (1 + z) * ∑ i ∈ Finset.range k'', (-z) ^ (i + 1) = (-z) * (1 - (-z) ^ k'') := by
    have hpow : ∑ i ∈ Finset.range k'', (-z) ^ (i + 1) =
        (-z) * ∑ i ∈ Finset.range k'', (-z) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ pow_succ' (-z) i
    rw [hpow, ← mul_assoc, mul_comm (1 + z) (-z), mul_assoc, one_add_mul_geom_sum_neg]
  have hsq :
      (1 + z) ^ 2 * ∑ i ∈ Finset.range (k'' + 1),
        ((k : R⟦X⟧) - (i : R⟦X⟧) * (s : R⟦X⟧)) * (-z) ^ i =
      (k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
        ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (k'' + 1) := by
    rw [sq, mul_assoc, hlin, mul_sub, mul_sub, ← mul_assoc, mul_comm (1 + z) (s : R⟦X⟧),
      mul_assoc, hgeom, pow_succ' (-z) k'']
    ring
  have hrhs :
      (1 + z) ^ 2 * (1 - PowerSeries.X * ∑ i ∈ Finset.range (k'' + 1),
        ((k : R⟦X⟧) - (i : R⟦X⟧) * (s : R⟦X⟧)) * (-z) ^ i) =
      (1 + z) ^ 2 - PowerSeries.X *
        ((k : R⟦X⟧) + ((k : R⟦X⟧) + (s : R⟦X⟧)) * z -
          ((k' : R⟦X⟧) * (1 + z) - (s : R⟦X⟧)) * (-z) ^ (k'' + 1)) := by
    rw [mul_sub, mul_one, ← hsq]
    ring
  change _ = (1 + z) ^ 2 * (1 - PowerSeries.X * ∑ i ∈ Finset.range (k'' + 1),
    ((k : R⟦X⟧) - (i : R⟦X⟧) * (s : R⟦X⟧)) * (-z) ^ i)
  rw [hrhs, ← hnegz]
  dsimp only [z]
  simp only [map_sub, map_add, map_mul, map_ofNat, map_one, map_natCast]
  ring

/-- Alternative generating function `\eqref{th1alteq}`, product form:
$(1 - s_{k''}) A(x) = 1$. -/
theorem one_sub_wordAscAltSeries_mul_wordAscGenFun {R : Type*} [CommRing R] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : R) :
    (1 - wordAscAltSeries R k s q) * wordAscGenFun R k s q = 1 := by
  have h := wordAscDenom_mul_wordAscGenFun hs hk'1 hk's hk q
  rw [wordAscDenom_eq_mul_one_sub_wordAscAltSeries hs hk'1 hk's hk q, mul_assoc] at h
  let u : R⟦X⟧ := PowerSeries.mk (fun n ↦ (q - 1) ^ n)
  have hu : u * (1 + PowerSeries.C (1 - q) * PowerSeries.X) = 1 := by
    rw [mul_comm, show (1 + PowerSeries.C (1 - q) * PowerSeries.X : R⟦X⟧) =
      1 - PowerSeries.C (q - 1) * PowerSeries.X by simp [map_sub]; ring]
    exact one_sub_C_mul_X_mul_pow_mk (q - 1)
  have hu2 : u ^ 2 * (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 = 1 := by
    rw [← mul_pow, hu, one_pow]
  calc
    (1 - wordAscAltSeries R k s q) * wordAscGenFun R k s q
        = u ^ 2 * ((1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ 2 *
            ((1 - wordAscAltSeries R k s q) * wordAscGenFun R k s q)) := by
          rw [← mul_assoc, hu2, one_mul]
    _ = 1 := by rw [h, hu2]

/-- Alternative generating function `\eqref{th1alteq}`, inverse form over a field $K$:
$A(x) = (1 - s_{k''})^{-1}$. -/
theorem wordAscGenFun_eq_inv_one_sub_wordAscAltSeries {K : Type*} [Field K] {k s k' k'' : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'') (q : K) :
    wordAscGenFun K k s q = (1 - wordAscAltSeries K k s q)⁻¹ := by
  have hconst : PowerSeries.constantCoeff (1 - wordAscAltSeries K k s q) ≠ 0 := by
    rw [wordAscAltSeries_eq_of_decomp hs hk'1 hk's hk q, map_sub, map_one, map_sum]
    have h0 : ∑ x ∈ Finset.range (k'' + 1),
        PowerSeries.constantCoeff
          (PowerSeries.C ((q - 1) ^ x * ((k : K) - (x : K) * (s : K))) *
            PowerSeries.X ^ (x + 1)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [pow_succ']
    rw [h0, sub_zero]
    exact one_ne_zero
  calc
    wordAscGenFun K k s q
        = (1 - wordAscAltSeries K k s q)⁻¹ *
            ((1 - wordAscAltSeries K k s q) * wordAscGenFun K k s q) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hconst, one_mul]
    _ = (1 - wordAscAltSeries K k s q)⁻¹ := by
          rw [one_sub_wordAscAltSeries_mul_wordAscGenFun hs hk'1 hk's hk q, mul_one]

/-- Alternative recurrence `\eqref{analtrec}` for $a_n(q)$ when $n \ge k'' + 1$. -/
theorem wordAscPoly_alt_recurrence {R : Type*} [CommRing R] {k s k' k'' n : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'')
    (hn : k'' + 1 ≤ n) (q : R) :
    wordAscPoly R k s n q =
      ∑ i ∈ Finset.range (k'' + 1),
        (q - 1) ^ i * ((k : R) - (i : R) * (s : R)) * wordAscPoly R k s (n - i - 1) q := by
  have hgf := one_sub_wordAscAltSeries_mul_wordAscGenFun (R := R) hs hk'1 hk's hk q
  rw [wordAscAltSeries_eq_of_decomp hs hk'1 hk's hk q, sub_mul, one_mul, Finset.sum_mul] at hgf
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [map_sub, map_sum, coeff_wordAscGenFun, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (by omega)] at hcoeff
  have hsum :
      (∑ i ∈ Finset.range (k'' + 1),
        PowerSeries.coeff n (PowerSeries.C ((q - 1) ^ i * ((k : R) - (i : R) * (s : R))) *
          PowerSeries.X ^ (i + 1) * wordAscGenFun R k s q)) =
      ∑ i ∈ Finset.range (k'' + 1),
        (q - 1) ^ i * ((k : R) - (i : R) * (s : R)) * wordAscPoly R k s (n - i - 1) q := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [coeff_C_mul_X_pow_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      coeff_wordAscGenFun, Nat.sub_add_eq]
  rw [hsum] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Alternative recurrence `\eqref{analtrecq=0}` for $a_n(0)$ when $n \ge k'' + 1$. -/
theorem wordAscPoly_zero_alt_recurrence {R : Type*} [CommRing R] {k s k' k'' n : ℕ}
    (hs : 1 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'')
    (hn : k'' + 1 ≤ n) :
    wordAscPoly R k s n 0 =
      ∑ i ∈ Finset.range (k'' + 1),
        (-1 : R) ^ i * ((k : R) - (i : R) * (s : R)) * wordAscPoly R k s (n - i - 1) 0 := by
  simpa using wordAscPoly_alt_recurrence (R := R) hs hk'1 hk's hk hn 0

/-! ## Derivative at $q = 1$ and Corollary 2.5 -/

/-- Total number of occurrences of $a(a+s)$ across all $k$-ary words of length $n$. -/
def totalAscDiff (k s n : ℕ) : ℕ :=
  ∑ w : Word k n, ascDiffCount s w

theorem totalAscDiff_def (k s n : ℕ) :
    totalAscDiff k s n = ∑ w : Word k n, ascDiffCount s w :=
  (rfl)

@[simp]
theorem totalAscDiff_zero (k s : ℕ) : totalAscDiff k s 0 = 0 := by
  simp [totalAscDiff_def]

@[simp]
theorem totalAscDiff_one (k s : ℕ) : totalAscDiff k s 1 = 0 := by
  simp [totalAscDiff_def]

theorem totalAscDiff_eq_zero_of_le {k s : ℕ} (hk : k ≤ s) (n : ℕ) :
    totalAscDiff k s n = 0 := by
  rw [totalAscDiff_def]
  exact Finset.sum_eq_zero fun w _ ↦ ascDiffCount_eq_zero_of_le hk w

/-- The $q$-derivative of $a_n(q)$ evaluated at $q = 1$ equals `totalAscDiff k s n`. -/
theorem eval_one_derivative_wordAscPoly (R : Type*) [CommRing R] (k s n : ℕ) :
    Polynomial.eval (1 : R) (Polynomial.derivative (wordAscPoly R[X] k s n Polynomial.X)) =
      (totalAscDiff k s n : R) := by
  rw [wordAscPoly_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum, totalAscDiff_def,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

private noncomputable def evalOne {R : Type*} [CommRing R] : (R[X])⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom (1 : R))

private noncomputable def evalDerivOne {R : Type*} [CommRing R] (F : (R[X])⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.eval 1 (Polynomial.derivative (PowerSeries.coeff n F))

private theorem evalDerivOne_add {R : Type*} [CommRing R] (F G : (R[X])⟦X⟧) :
    evalDerivOne (F + G) = evalDerivOne F + evalDerivOne G := by
  ext n
  simp [evalDerivOne]

private theorem evalDerivOne_sub {R : Type*} [CommRing R] (F G : (R[X])⟦X⟧) :
    evalDerivOne (F - G) = evalDerivOne F - evalDerivOne G := by
  ext n
  simp [evalDerivOne]

private theorem evalDerivOne_mul {R : Type*} [CommRing R] (F G : (R[X])⟦X⟧) :
    evalDerivOne (F * G) = evalDerivOne F * evalOne G + evalOne F * evalDerivOne G := by
  ext n
  simp only [evalDerivOne, evalOne, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, map_sum, Polynomial.derivative_mul, ← Polynomial.coe_evalRingHom,
    map_mul, Finset.sum_add_distrib]

private theorem evalDerivOne_one {R : Type*} [CommRing R] :
    evalDerivOne (1 : (R[X])⟦X⟧) = 0 := by
  ext n
  rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
  split_ifs <;> simp

private theorem evalDerivOne_X {R : Type*} [CommRing R] :
    evalDerivOne (PowerSeries.X : (R[X])⟦X⟧) = 0 := by
  ext n
  rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

private theorem evalDerivOne_C {R : Type*} [CommRing R] (p : R[X]) :
    evalDerivOne (PowerSeries.C p) =
      PowerSeries.C (Polynomial.eval 1 (Polynomial.derivative p)) := by
  ext n
  cases n with
  | zero => simp [evalDerivOne]
  | succ m =>
    rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    simp

private theorem evalDerivOne_pow {R : Type*} [CommRing R] (F : (R[X])⟦X⟧) (m : ℕ) :
    evalDerivOne (F ^ m) = (m : R⟦X⟧) * evalOne F ^ (m - 1) * evalDerivOne F := by
  induction m with
  | zero =>
    rw [pow_zero, evalDerivOne_one, Nat.cast_zero, zero_mul, zero_mul]
  | succ r ih =>
    rw [pow_succ, evalDerivOne_mul, ih, map_pow]
    cases r with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (evalOne F) t]
      ring

private theorem evalOne_wordAscGenFun {R : Type*} [CommRing R] (k s : ℕ) :
    evalOne (wordAscGenFun R[X] k s Polynomial.X) = wordAscGenFun R k s 1 := by
  ext n
  rw [evalOne, PowerSeries.coeff_map, coeff_wordAscGenFun, coeff_wordAscGenFun,
    wordAscPoly_def, wordAscPoly_def, map_sum]
  simp

private theorem evalDerivOne_wordAscGenFun {R : Type*} [CommRing R] (k s : ℕ) :
    evalDerivOne (wordAscGenFun R[X] k s Polynomial.X) =
      PowerSeries.mk (fun n ↦ (totalAscDiff k s n : R)) := by
  ext n
  rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_wordAscGenFun,
    eval_one_derivative_wordAscPoly]

/-- Power-series derivative identity at $q = 1$ (Section 2, before Corollary 2.5):
$(1 - k x)^2 \sum_{n \ge 0} \mathrm{totalAscDiff}(k, s, n) x^n =
  \begin{cases} 0 & \text{if } k \le s, \\ (k - s) x^2 & \text{if } k > s. \end{cases}$ -/
theorem one_sub_mul_sq_mul_totalAscDiffGenFun (R : Type*) [CommRing R] (k : ℕ) {s : ℕ}
    (hs : 1 ≤ s) :
    (1 - PowerSeries.C (k : R) * PowerSeries.X) ^ 2 *
      PowerSeries.mk (fun n ↦ (totalAscDiff k s n : R)) =
      if k ≤ s then 0 else PowerSeries.C ((k : R) - (s : R)) * PowerSeries.X ^ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hle : 0 ≤ s := Nat.zero_le s
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    have hmk : PowerSeries.mk (fun n ↦ (totalAscDiff 0 s n : R)) = 0 := by
      ext n
      rw [PowerSeries.coeff_mk, totalAscDiff_eq_zero_of_le hle n, Nat.cast_zero, map_zero]
    rw [hmk, mul_zero]
  · let k' : ℕ := (k - 1) % s + 1
    let k'' : ℕ := (k - 1) / s
    have hk'1 : 1 ≤ k' := Nat.succ_pos _
    have hk's : k' ≤ s := Nat.succ_le_of_lt (Nat.mod_lt _ hs)
    have hk : k = k' + s * k'' := by
      have hdm : s * k'' + (k - 1) % s = k - 1 := Nat.div_add_mod (k - 1) s
      omega
    have hD_A := wordAscDenom_mul_wordAscGenFun (R := R[X]) hs hk'1 hk's hk Polynomial.X
    have hderiv := congrArg evalDerivOne hD_A
    rw [evalDerivOne_mul, evalOne_wordAscGenFun, evalDerivOne_wordAscGenFun] at hderiv
    have heval_D : evalOne (wordAscDenom R[X] k s Polynomial.X) =
        1 - PowerSeries.C (k : R) * PowerSeries.X := by
      rw [wordAscDenom_eq_of_decomp hs hk'1 hk's hk Polynomial.X]
      simp [evalOne, pow_succ']
    have hderiv_N : evalDerivOne ((1 + PowerSeries.C (1 - Polynomial.X) *
        PowerSeries.X : (R[X])⟦X⟧) ^ 2) = -PowerSeries.C (2 : R) * PowerSeries.X := by
      rw [evalDerivOne_pow, evalDerivOne_add, evalDerivOne_one, zero_add, evalDerivOne_mul,
        evalDerivOne_C, evalDerivOne_X, mul_zero, add_zero]
      simp [evalOne, map_ofNat]
    have hderiv_tail :
        evalDerivOne ((PowerSeries.C (k' : R[X]) *
            (1 + PowerSeries.C (1 - Polynomial.X) * PowerSeries.X) -
            PowerSeries.C (s : R[X])) * PowerSeries.X *
          (PowerSeries.C (Polynomial.X - 1) * PowerSeries.X) ^ (k'' + 1)) =
        if k ≤ s then PowerSeries.C ((k : R) - (s : R)) * PowerSeries.X ^ 2 else 0 := by
      rw [evalDerivOne_mul, evalDerivOne_pow]
      have hval0 : evalOne (PowerSeries.C (Polynomial.X - 1) *
          PowerSeries.X : (R[X])⟦X⟧) = 0 := by
        simp [evalOne]
      have hder0 : evalDerivOne (PowerSeries.C (Polynomial.X - 1) *
          PowerSeries.X : (R[X])⟦X⟧) = PowerSeries.X := by
        rw [evalDerivOne_mul, evalDerivOne_C, evalDerivOne_X, mul_zero, add_zero]
        simp [evalOne]
      rw [map_pow, hval0, zero_pow (Nat.succ_ne_zero k''), mul_zero, zero_add, hder0]
      cases hk'' : k'' with
      | zero =>
        rw [hk'', mul_zero, add_zero] at hk
        have hle : k ≤ s := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hk]
        simp [evalOne, sq, map_sub]
        ring
      | succ t =>
        rw [hk''] at hk
        have hnotle : ¬ k ≤ s := by nlinarith
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotle)]
        simp [zero_pow (Nat.succ_ne_zero t)]
    have hderiv_D : evalDerivOne (wordAscDenom R[X] k s Polynomial.X) =
        -PowerSeries.C (2 : R) * PowerSeries.X +
          PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2 +
          if k ≤ s then PowerSeries.C ((k : R) - (s : R)) * PowerSeries.X ^ 2 else 0 := by
      rw [wordAscDenom_eq_of_decomp hs hk'1 hk's hk Polynomial.X, evalDerivOne_add,
        evalDerivOne_sub, evalDerivOne_sub, evalDerivOne_one, hderiv_tail, evalDerivOne_mul,
        evalDerivOne_C, evalDerivOne_X, mul_zero, add_zero, evalDerivOne_mul, evalDerivOne_C,
        evalDerivOne_pow, evalDerivOne_X, mul_zero, mul_zero, add_zero]
      have hd1 : Polynomial.eval (1 : R)
          (Polynomial.derivative ((k : R[X]) - 2 + 2 * Polynomial.X)) = 2 := by
        simp [Polynomial.derivative_mul]
      have hd2 : Polynomial.eval (1 : R)
          (Polynomial.derivative (((k : R[X]) + (s : R[X]) - 1 + Polynomial.X) *
            (1 - Polynomial.X))) = -((k : R) + (s : R)) := by
        rw [Polynomial.derivative_mul]
        simp
        ring
      rw [hd1, hd2]
      simp only [evalOne, map_pow, PowerSeries.map_X, map_neg, map_add]
      ring
    rw [heval_D, hderiv_N, hderiv_D] at hderiv
    have hA1 := one_sub_mul_wordAscGenFun_one R k s
    split_ifs at hderiv ⊢
    · have hcomb :
          (1 - PowerSeries.C (k : R) * PowerSeries.X) ^ 2 *
            PowerSeries.mk (fun n ↦ (totalAscDiff k s n : R)) =
          (1 - PowerSeries.C (k : R) * PowerSeries.X) * (-PowerSeries.C (2 : R) * PowerSeries.X) -
            (-PowerSeries.C (2 : R) * PowerSeries.X +
              PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2 +
              PowerSeries.C ((k : R) - (s : R)) * PowerSeries.X ^ 2) := by
        linear_combination
          (1 - PowerSeries.C (k : R) * PowerSeries.X) * hderiv -
            (-PowerSeries.C (2 : R) * PowerSeries.X +
              PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2 +
              PowerSeries.C ((k : R) - (s : R)) * PowerSeries.X ^ 2) * hA1
      rw [hcomb]
      simp only [map_sub, map_add, map_ofNat]
      ring
    · have hcomb :
          (1 - PowerSeries.C (k : R) * PowerSeries.X) ^ 2 *
            PowerSeries.mk (fun n ↦ (totalAscDiff k s n : R)) =
          (1 - PowerSeries.C (k : R) * PowerSeries.X) * (-PowerSeries.C (2 : R) * PowerSeries.X) -
            (-PowerSeries.C (2 : R) * PowerSeries.X +
              PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2 + 0) := by
        linear_combination
          (1 - PowerSeries.C (k : R) * PowerSeries.X) * hderiv -
            (-PowerSeries.C (2 : R) * PowerSeries.X +
              PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2 + 0) * hA1
      rw [hcomb]
      simp only [map_sub, map_add, map_ofNat]
      ring

/-- Corollary 2.5: for $n \ge 1$, $s \ge 1$, and $k \ge s + 1$, the total number
of occurrences of $a(a+s)$ across all $k$-ary words of length $n$ is
$(k - s)(n - 1) k^{n - 2}$. -/
theorem totalAscDiff_eq {k s n : ℕ} (hn : 1 ≤ n) (hk : s + 1 ≤ k) (hs : 1 ≤ s) :
    totalAscDiff k s n = (k - s) * (n - 1) * k ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let F : ℤ⟦X⟧ := PowerSeries.mk fun t ↦ (totalAscDiff k s t : ℤ)
  let G : ℤ⟦X⟧ := PowerSeries.mk fun t ↦ (((k - s) * (t - 1) * k ^ (t - 2) : ℕ) : ℤ)
  have hF : (1 - PowerSeries.C (k : ℤ) * PowerSeries.X) ^ 2 * F =
      PowerSeries.C ((k : ℤ) - (s : ℤ)) * PowerSeries.X ^ 2 := by
    have h := one_sub_mul_sq_mul_totalAscDiffGenFun ℤ k hs
    rw [ite_eq_right_iff.mpr (by omega)] at h
    exact h
  have hG : (1 - PowerSeries.C (k : ℤ) * PowerSeries.X) ^ 2 * G =
      PowerSeries.C ((k : ℤ) - (s : ℤ)) * PowerSeries.X ^ 2 := by
    have hsq : (1 - PowerSeries.C (k : ℤ) * PowerSeries.X : ℤ⟦X⟧) ^ 2 =
        1 - PowerSeries.C (2 * (k : ℤ)) * PowerSeries.X ^ 1 +
          PowerSeries.C ((k : ℤ) ^ 2) * PowerSeries.X ^ 2 := by
      simp only [pow_one, map_mul, map_ofNat, map_pow]
      ring
    rw [hsq, add_mul, sub_mul, one_mul]
    ext r
    rw [map_add, map_sub, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    match r with
    | 0 => simp [G]
    | 1 => simp [G]
    | 2 =>
      simp only [G, PowerSeries.coeff_mk, Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self,
        Nat.reduceSub, pow_zero, mul_one, mul_zero, Nat.cast_zero,
        Nat.cast_sub (by omega : s ≤ k)]
      ring
    | t + 3 =>
      have hne : t + 3 ≠ 2 := by omega
      have hle1 : 1 ≤ t + 3 := by omega
      have hle2 : 2 ≤ t + 3 := by omega
      simp only [G, PowerSeries.coeff_mk, hle1, hle2, hne, ↓reduceIte, mul_zero,
        show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega]
      cases t with
      | zero =>
        simp only [zero_add, Nat.reduceSub, pow_one, pow_zero, mul_one, mul_zero,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
        ring
      | succ u =>
        simp only [show u + 1 + 2 = u + 3 by omega, show u + 1 + 1 = u + 2 by omega,
          show u + 3 - 1 = u + 2 by omega, show u + 3 - 2 = u + 1 by omega,
          show u + 2 - 1 = u + 1 by omega, show u + 2 - 2 = u by omega,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, pow_succ]
        ring
  let U : ℤ⟦X⟧ := PowerSeries.mk fun t ↦ (k : ℤ) ^ t
  have hU : U * (1 - PowerSeries.C (k : ℤ) * PowerSeries.X) = 1 := by
    rw [mul_comm]
    exact one_sub_C_mul_X_mul_pow_mk (k : ℤ)
  have hFG : F = G := by
    calc
      F = U ^ 2 * ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X) ^ 2 * F) := by
            rw [← mul_assoc, ← mul_pow, hU, one_pow, one_mul]
      _ = U ^ 2 * ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X) ^ 2 * G) := by rw [hF, hG]
      _ = G := by rw [← mul_assoc, ← mul_pow, hU, one_pow, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hFG
  simp only [F, G, PowerSeries.coeff_mk] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Corollary 2.5 over a field $K$ with integer exponent $n - 2$:
for $n \ge 1$, $s \ge 1$, and $k \ge s + 1$,
$\mathrm{totalAscDiff}(k, s, n) = k^{n-2} (k - s) (n - 1)$. -/
theorem totalAscDiff_eq_field {K : Type*} [Field K] {k s n : ℕ}
    (hn : 1 ≤ n) (hk : s + 1 ≤ k) (hs : 1 ≤ s) :
    (totalAscDiff k s n : K) =
      (k : K) ^ ((n : ℤ) - 2) * ((k : K) - (s : K)) * ((n : K) - 1) := by
  rw [totalAscDiff_eq hn hk hs]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      have hexp : ((r + 1 + 1 : ℕ) : ℤ) - 2 = (r : ℤ) := by omega
      rw [hexp, zpow_natCast]
      simp only [show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 + 1 - 2 = r by omega,
        Nat.cast_mul, Nat.cast_sub (by omega : s ≤ k), Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring

end Papers.arxiv_2504_03013
