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

public import Papers.arxiv_2504_03013.WordDefs
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
public import PaperLib.Algebra.LinearRecurrence.Lucas

/-!
# Generating Function for $|w_{i+1} - w_i| = s$ in the Large-$k$ Regime ($k \ge 2s + 1$)

This module formalizes Section 5.2 of `main.tex`
(`arXiv:2504.03013`), treating $k = d s + r$ with $d \ge 2$ and $1 \le r \le s$:

1. Reciprocal second-kind Chebyshev sequence `recipChebU`, its constant term and unit inverse
   `recipChebUInv` in `R⟦X⟧`, and its field identity with `Polynomial.Chebyshev.U`.
2. Explicit tridiagonal matrix `tridiagB` and its LU decomposition
   `tridiagL * tridiagU = tridiagB` in `R⟦X⟧`.
3. The Chebyshev alternating-sum identity `chebyshevU_alternating_sum` and its homogenized form
   `one_add_two_mul_mul_recipAltSum`, together with the explicit forward/backward solutions
   `tridiagZ` and `tridiagV`.
4. Theorem 5.2 (`\label{th2}` at line 550), both as the formal power series identity in `R⟦X⟧`
   (and inverse form in `K⟦X⟧`) using `seriesH` and as the literal rational-function identity
   `seriesHRat_eq_chebyshevH` over a field `K`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped PowerSeries Matrix

/-! ## Reciprocal Chebyshev sequences and LU decomposition -/

/-- Reciprocal Chebyshev sequence $R_n(y) = y^n U_n(1 / (2y))$ defined via
`LinearRecurrence.lucasU 1 (y ^ 2) (n + 1)`. -/
def recipChebU (R : Type*) [CommRing R] (n : ℕ) (y : R) : R :=
  LinearRecurrence.lucasU 1 (y ^ 2) (n + 1)

theorem recipChebU_def (R : Type*) [CommRing R] (n : ℕ) (y : R) :
    recipChebU R n y = LinearRecurrence.lucasU 1 (y ^ 2) (n + 1) :=
  (rfl)

@[simp]
theorem recipChebU_zero (R : Type*) [CommRing R] (y : R) : recipChebU R 0 y = 1 := by
  simp [recipChebU_def]

@[simp]
theorem recipChebU_one (R : Type*) [CommRing R] (y : R) : recipChebU R 1 y = 1 := by
  simp [recipChebU_def]

theorem recipChebU_add_two (R : Type*) [CommRing R] (n : ℕ) (y : R) :
    recipChebU R (n + 2) y = recipChebU R (n + 1) y - y ^ 2 * recipChebU R n y := by
  simp only [recipChebU_def, LinearRecurrence.lucasU_add_two, one_mul]

/-- Field identity $R_n(y) = y^n U_n(1 / (2y))$ for $y \ne 0$ when $2 \ne 0$. -/
theorem recipChebU_eq_pow_eval_U {K : Type*} [Field K] [NeZero (2 : K)] {y : K}
    (hy : y ≠ 0) (n : ℕ) :
    recipChebU K n y = y ^ n * (Polynomial.Chebyshev.U K n).eval (1 / (2 * y)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [recipChebU_one, pow_one, Nat.cast_one, Polynomial.Chebyshev.U_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    field_simp [hy, NeZero.ne (2 : K)]
  | more k ih0 ih1 =>
    have hU : Polynomial.Chebyshev.U K (k + 2 : ℕ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U K (k + 1 : ℕ) -
          Polynomial.Chebyshev.U K (k : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two K (k : ℤ)
      norm_cast at h ⊢
    rw [recipChebU_add_two, ih0, ih1, hU, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have h2y : 2 * (1 / (2 * y)) * y = 1 := by field_simp [hy, NeZero.ne (2 : K)]
    calc
      y ^ (k + 1) * (Polynomial.Chebyshev.U K (k + 1)).eval (1 / (2 * y)) -
          y ^ 2 * (y ^ k * (Polynomial.Chebyshev.U K k).eval (1 / (2 * y)))
          = y ^ (k + 1) * (2 * (1 / (2 * y)) * y) *
              (Polynomial.Chebyshev.U K (k + 1)).eval (1 / (2 * y)) -
            y ^ (k + 2) * (Polynomial.Chebyshev.U K k).eval (1 / (2 * y)) := by
          rw [h2y]; ring
      _ = y ^ (k + 2) * (2 * (1 / (2 * y)) *
              (Polynomial.Chebyshev.U K (k + 1)).eval (1 / (2 * y)) -
            (Polynomial.Chebyshev.U K k).eval (1 / (2 * y))) := by
          rw [pow_succ']; ring

theorem constantCoeff_recipChebU (R : Type*) [CommRing R] (n : ℕ) (q : R) :
    PowerSeries.constantCoeff
      (recipChebU R⟦X⟧ n (PowerSeries.C (1 - q) * PowerSeries.X)) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [recipChebU_add_two, map_sub, map_mul, map_pow, ih0, ih1]
    simp

theorem isUnit_recipChebU (R : Type*) [CommRing R] (n : ℕ) (q : R) :
    IsUnit (recipChebU R⟦X⟧ n (PowerSeries.C (1 - q) * PowerSeries.X)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_recipChebU]; exact isUnit_one)

/-- Unit inverse of `recipChebU R⟦X⟧ n (C (1 - q) * X)` in `R⟦X⟧`. -/
noncomputable def recipChebUInv (R : Type*) [CommRing R] (n : ℕ) (q : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (recipChebU R⟦X⟧ n (PowerSeries.C (1 - q) * PowerSeries.X)) 1

theorem recipChebUInv_def (R : Type*) [CommRing R] (n : ℕ) (q : R) :
    recipChebUInv R n q =
      PowerSeries.invOfUnit (recipChebU R⟦X⟧ n (PowerSeries.C (1 - q) * PowerSeries.X)) 1 :=
  (rfl)

theorem recipChebU_mul_recipChebUInv (R : Type*) [CommRing R] (n : ℕ) (q : R) :
    recipChebU R⟦X⟧ n (PowerSeries.C (1 - q) * PowerSeries.X) * recipChebUInv R n q = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (constantCoeff_recipChebU R n q)

theorem recipChebUInv_mul_recipChebU (R : Type*) [CommRing R] (n : ℕ) (q : R) :
    recipChebUInv R n q * recipChebU R⟦X⟧ n (PowerSeries.C (1 - q) * PowerSeries.X) = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (constantCoeff_recipChebU R n q)

/-- $(d + 1) \times (d + 1)$ symmetric tridiagonal matrix $\mathbf{B}$ with `1` on the
diagonal and `y` on the sub- and superdiagonals. -/
def tridiagB (R : Type*) [CommRing R] (d : ℕ) (y : R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0

theorem tridiagB_def (R : Type*) [CommRing R] (d : ℕ) (y : R) :
    tridiagB R d y = Matrix.of fun i j ↦
      if i.1 = j.1 then 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0 :=
  (rfl)

@[simp]
theorem tridiagB_apply (R : Type*) [CommRing R] (d : ℕ) (y : R) (i j : Fin (d + 1)) :
    tridiagB R d y i j =
      if i.1 = j.1 then 1 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0 :=
  (rfl)

/-- Lower unitriangular factor $\mathbf{L}$ of `tridiagB` over `R⟦X⟧`. -/
noncomputable def tridiagL (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R⟦X⟧ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1
    else if j.1 + 1 = i.1 then
      PowerSeries.C (1 - q) * PowerSeries.X *
        recipChebU R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
        recipChebUInv R i.1 q
    else 0

theorem tridiagL_def (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    tridiagL R d q = Matrix.of fun i j ↦
      if i.1 = j.1 then 1
      else if j.1 + 1 = i.1 then
        PowerSeries.C (1 - q) * PowerSeries.X *
          recipChebU R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
          recipChebUInv R i.1 q
      else 0 :=
  (rfl)

@[simp]
theorem tridiagL_apply (R : Type*) [CommRing R] (d : ℕ) (q : R) (i j : Fin (d + 1)) :
    tridiagL R d q i j =
      if i.1 = j.1 then 1
      else if j.1 + 1 = i.1 then
        PowerSeries.C (1 - q) * PowerSeries.X *
          recipChebU R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
          recipChebUInv R i.1 q
      else 0 :=
  (rfl)

/-- Upper bidiagonal factor $\mathbf{U}$ of `tridiagB` over `R⟦X⟧`. -/
noncomputable def tridiagU (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R⟦X⟧ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then
      recipChebU R⟦X⟧ (i.1 + 1) (PowerSeries.C (1 - q) * PowerSeries.X) *
        recipChebUInv R i.1 q
    else if i.1 + 1 = j.1 then PowerSeries.C (1 - q) * PowerSeries.X
    else 0

theorem tridiagU_def (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    tridiagU R d q = Matrix.of fun i j ↦
      if i.1 = j.1 then
        recipChebU R⟦X⟧ (i.1 + 1) (PowerSeries.C (1 - q) * PowerSeries.X) *
          recipChebUInv R i.1 q
      else if i.1 + 1 = j.1 then PowerSeries.C (1 - q) * PowerSeries.X
      else 0 :=
  (rfl)

@[simp]
theorem tridiagU_apply (R : Type*) [CommRing R] (d : ℕ) (q : R) (i j : Fin (d + 1)) :
    tridiagU R d q i j =
      if i.1 = j.1 then
        recipChebU R⟦X⟧ (i.1 + 1) (PowerSeries.C (1 - q) * PowerSeries.X) *
          recipChebUInv R i.1 q
      else if i.1 + 1 = j.1 then PowerSeries.C (1 - q) * PowerSeries.X
      else 0 :=
  (rfl)

private lemma sum_eq_add_of_ne {α M : Type*} [Fintype α] [AddCommMonoid M]
    {f : α → M} {a b : α} (hab : a ≠ b) (hzero : ∀ m, m ≠ a → m ≠ b → f m = 0) :
    ∑ m : α, f m = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun m hm ↦ hzero m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      (Finset.mem_erase.mp hm).1, add_zero]

/-- Explicit LU factorization `tridiagL * tridiagU = tridiagB` over `R⟦X⟧`. -/
theorem tridiagL_mul_tridiagU (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    tridiagL R d q * tridiagU R d q =
      tridiagB R⟦X⟧ d (PowerSeries.C (1 - q) * PowerSeries.X) := by
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, tridiagB_apply]
  rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
  · rw [ite_eq_right_iff.mpr (by omega)]
    by_cases hij1 : i.1 + 1 = j.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hij1) h)]
      rw [Finset.sum_eq_single i]
      · rw [tridiagL_apply, tridiagU_apply]
        split_ifs <;> first | omega | rw [one_mul]
      · intro m _ hm
        have hmval : m.1 ≠ i.1 := fun heq ↦ hm (Fin.ext heq)
        simp only [tridiagL_apply, tridiagU_apply]
        split_ifs <;> first | omega | simp
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · rw [ite_eq_right_iff.mpr (by omega)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [tridiagL_apply, tridiagU_apply]
      split_ifs <;> first | omega | simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rw [Finset.sum_eq_single i]
      · rw [tridiagL_apply, tridiagU_apply]
        split_ifs <;> try omega
        rw [one_mul, hi0, zero_add, recipChebU_one,
          ← recipChebU_zero R⟦X⟧ (PowerSeries.C (1 - q) * PowerSeries.X)]
        exact recipChebU_mul_recipChebUInv R 0 q
      · intro m _ hm
        have hmval : m.1 ≠ i.1 := fun heq ↦ hm (Fin.ext heq)
        simp only [tridiagL_apply, tridiagU_apply]
        split_ifs <;> first | omega | simp
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · let i0 : Fin (d + 1) := ⟨i.1 - 1, by omega⟩
      have hne : i0 ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega
      rw [sum_eq_add_of_ne hne (fun m hm0 hm1 ↦ by
        have hmv0 : m.1 ≠ i0.1 := fun h ↦ hm0 (Fin.ext h)
        have hmv1 : m.1 ≠ i.1 := fun h ↦ hm1 (Fin.ext h)
        dsimp [i0] at hmv0
        simp only [tridiagL_apply, tridiagU_apply]
        split_ifs <;> first | omega | simp)]
      have hne0 : i.1 ≠ i0.1 := by dsimp [i0]; omega
      have hadd0 : i0.1 + 1 = i.1 := by dsimp [i0]; omega
      have hne0j : i0.1 ≠ j.1 := by dsimp [i0]; omega
      have hadd0j : i0.1 + 1 = j.1 := by dsimp [i0]; omega
      have hL0 : tridiagL R d q i i0 =
          y * recipChebU R⟦X⟧ (i.1 - 1) y * recipChebUInv R i.1 q := by
        rw [tridiagL_apply]
        split_ifs <;> first | omega | dsimp [i0]
      have hU0 : tridiagU R d q i0 j = y := by
        rw [tridiagU_apply]
        split_ifs <;> first | omega | rfl
      have hLi : tridiagL R d q i i = 1 := by simp [tridiagL_apply]
      have hUi : tridiagU R d q i j = recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q := by
        rw [tridiagU_apply]
        split_ifs; rfl
      rw [hL0, hU0, hLi, hUi, one_mul]
      have hrec : recipChebU R⟦X⟧ (i.1 + 1) y =
          recipChebU R⟦X⟧ i.1 y - y ^ 2 * recipChebU R⟦X⟧ (i.1 - 1) y := by
        obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
        rw [hi', Nat.succ_eq_add_one, Nat.add_sub_cancel]
        exact recipChebU_add_two R⟦X⟧ i' y
      calc
        y * recipChebU R⟦X⟧ (i.1 - 1) y * recipChebUInv R i.1 q * y +
            recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q
            = (y ^ 2 * recipChebU R⟦X⟧ (i.1 - 1) y + recipChebU R⟦X⟧ (i.1 + 1) y) *
                recipChebUInv R i.1 q := by ring
        _ = recipChebU R⟦X⟧ i.1 y * recipChebUInv R i.1 q := by rw [hrec]; ring_nf
        _ = 1 := recipChebU_mul_recipChebUInv R i.1 q
  · rw [ite_eq_right_iff.mpr (by omega)]
    by_cases hji1 : j.1 + 1 = i.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hji1) h)]
      rw [Finset.sum_eq_single j]
      · rw [tridiagL_apply, tridiagU_apply]
        split_ifs <;> try omega
        calc
          y * recipChebU R⟦X⟧ j.1 y * recipChebUInv R i.1 q *
              (recipChebU R⟦X⟧ (j.1 + 1) y * recipChebUInv R j.1 q)
              = y * (recipChebU R⟦X⟧ j.1 y * recipChebUInv R j.1 q) *
                  (recipChebU R⟦X⟧ i.1 y * recipChebUInv R i.1 q) := by
                rw [hji1]; ring
          _ = y := by
                rw [recipChebU_mul_recipChebUInv, recipChebU_mul_recipChebUInv, mul_one, mul_one]
      · intro m _ hm
        have hmval : m.1 ≠ j.1 := fun heq ↦ hm (Fin.ext heq)
        simp only [tridiagL_apply, tridiagU_apply]
        split_ifs <;> first | omega | simp
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · rw [ite_eq_right_iff.mpr (by omega)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [tridiagL_apply, tridiagU_apply]
      split_ifs <;> first | omega | simp

/-! ## Chebyshev alternating sum and forward/backward systems -/

/-- Homogenized alternating sum $\sum_{m=0}^n (-1)^m y^m R_{n-m}(y)$. -/
def recipAltSum (S : Type*) [CommRing S] (n : ℕ) (y : S) : S :=
  ∑ m ∈ Finset.range (n + 1), (-1 : S) ^ m * y ^ m * recipChebU S (n - m) y

theorem recipAltSum_def (S : Type*) [CommRing S] (n : ℕ) (y : S) :
    recipAltSum S n y =
      ∑ m ∈ Finset.range (n + 1), (-1 : S) ^ m * y ^ m * recipChebU S (n - m) y :=
  (rfl)

@[simp]
theorem recipAltSum_zero (S : Type*) [CommRing S] (y : S) : recipAltSum S 0 y = 1 := by
  simp [recipAltSum_def]

theorem recipAltSum_succ (S : Type*) [CommRing S] (n : ℕ) (y : S) :
    recipAltSum S (n + 1) y = recipChebU S (n + 1) y - y * recipAltSum S n y := by
  rw [recipAltSum_def, Finset.sum_range_succ', Nat.sub_zero, pow_zero, pow_zero, one_mul, one_mul,
    recipAltSum_def, Finset.mul_sum]
  have htail : ∑ m ∈ Finset.range (n + 1),
      (-1 : S) ^ (m + 1) * y ^ (m + 1) * recipChebU S (n + 1 - (m + 1)) y =
      -∑ m ∈ Finset.range (n + 1), y * ((-1 : S) ^ m * y ^ m * recipChebU S (n - m) y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
    ring
  rw [htail]
  ring

/-- Polynomial Chebyshev alternating-sum identity (`main.tex` line 605):
$2(1 + X)\sum_{j=0}^n (-1)^j U_j = (-1)^n (U_{n+1} + U_n) + 1$. -/
theorem chebyshevU_alternating_sum (R : Type*) [CommRing R] (n : ℕ) :
    2 * (1 + Polynomial.X) *
        ∑ j ∈ Finset.range (n + 1), (-1 : R) ^ j • Polynomial.Chebyshev.U R j =
      (-1 : R) ^ n • (Polynomial.Chebyshev.U R (n + 1) + Polynomial.Chebyshev.U R n) + 1 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hU : Polynomial.Chebyshev.U R ((n + 1 : ℕ) + 1 : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U R (n + 1 : ℕ) -
          Polynomial.Chebyshev.U R (n : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two R (n : ℤ)
      norm_cast at h ⊢
    simp only [Nat.cast_add, Nat.cast_one] at hU ⊢
    rw [hU]
    simp only [pow_succ, Polynomial.smul_eq_C_mul, Polynomial.C_mul, Polynomial.C_pow,
      Polynomial.C_neg, Polynomial.C_1]
    ring

/-- Homogenized alternating-sum identity:
$(1 + 2y) S_n(y) = R_{n+1}(y) + y R_n(y) + (-1)^n y^{n+1}$. -/
theorem one_add_two_mul_mul_recipAltSum (S : Type*) [CommRing S] (n : ℕ) (y : S) :
    (1 + 2 * y) * recipAltSum S n y =
      recipChebU S (n + 1) y + y * recipChebU S n y + (-1 : S) ^ n * y ^ (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [recipAltSum_succ, mul_sub,
      show (1 + 2 * y) * (y * recipAltSum S n y) = y * ((1 + 2 * y) * recipAltSum S n y) by ring,
      ih, recipChebU_add_two S n y, pow_succ (-1 : S), pow_succ y]
    ring

/-- Explicit forward solution $z$ of `tridiagL *ᵥ z = fun _ ↦ b_rhs`. -/
noncomputable def tridiagZ (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧) :
    Fin (d + 1) → R⟦X⟧ :=
  fun j ↦ b_rhs * recipAltSum R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
    recipChebUInv R j.1 q

theorem tridiagZ_def (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧) :
    tridiagZ R d q b_rhs = fun j ↦
      b_rhs * recipAltSum R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
        recipChebUInv R j.1 q :=
  (rfl)

@[simp]
theorem tridiagZ_apply (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧)
    (j : Fin (d + 1)) :
    tridiagZ R d q b_rhs j =
      b_rhs * recipAltSum R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
        recipChebUInv R j.1 q :=
  (rfl)

/-- Explicit backward solution $v$ of `tridiagU *ᵥ v = tridiagZ`. -/
noncomputable def tridiagV (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧) :
    Fin (d + 1) → R⟦X⟧ :=
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  fun j ↦
    b_rhs * recipChebU R⟦X⟧ j.1 y *
      ∑ ℓ ∈ Finset.Icc j.1 d,
        (-1 : R⟦X⟧) ^ (ℓ - j.1) * y ^ (ℓ - j.1) * recipAltSum R⟦X⟧ ℓ y *
          recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q

theorem tridiagV_def (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧) :
    tridiagV R d q b_rhs = fun j ↦
      b_rhs * recipChebU R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
        ∑ ℓ ∈ Finset.Icc j.1 d,
          (-1 : R⟦X⟧) ^ (ℓ - j.1) * (PowerSeries.C (1 - q) * PowerSeries.X) ^ (ℓ - j.1) *
            recipAltSum R⟦X⟧ ℓ (PowerSeries.C (1 - q) * PowerSeries.X) *
            recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q :=
  (rfl)

@[simp]
theorem tridiagV_apply (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧)
    (j : Fin (d + 1)) :
    tridiagV R d q b_rhs j =
      b_rhs * recipChebU R⟦X⟧ j.1 (PowerSeries.C (1 - q) * PowerSeries.X) *
        ∑ ℓ ∈ Finset.Icc j.1 d,
          (-1 : R⟦X⟧) ^ (ℓ - j.1) * (PowerSeries.C (1 - q) * PowerSeries.X) ^ (ℓ - j.1) *
            recipAltSum R⟦X⟧ ℓ (PowerSeries.C (1 - q) * PowerSeries.X) *
            recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q :=
  (rfl)

theorem tridiagL_mulVec_tridiagZ (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧) :
    (tridiagL R d q) *ᵥ (tridiagZ R d q b_rhs) = fun _ ↦ b_rhs := by
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  funext i
  rw [Matrix.mulVec, dotProduct]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [Finset.sum_eq_single i]
    · simp only [tridiagL_apply, tridiagZ_apply, hi0, ↓reduceIte, one_mul, recipAltSum_zero,
        mul_one]
      have hinv : recipChebUInv R 0 q = 1 := by
        simpa [recipChebU_zero] using recipChebU_mul_recipChebUInv R 0 q
      rw [hinv, mul_one]
    · intro m _ hm
      have hmv : m.1 ≠ i.1 := fun h ↦ hm (Fin.ext h)
      simp only [tridiagL_apply]
      split_ifs <;> first | omega | simp
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · let i0 : Fin (d + 1) := ⟨i.1 - 1, by omega⟩
    have hne : i0 ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega
    rw [sum_eq_add_of_ne hne (fun m hm0 hm1 ↦ by
      have hmv0 : m.1 ≠ i0.1 := fun h ↦ hm0 (Fin.ext h)
      have hmv1 : m.1 ≠ i.1 := fun h ↦ hm1 (Fin.ext h)
      dsimp [i0] at hmv0
      simp only [tridiagL_apply]
      split_ifs <;> first | omega | simp)]
    have hL0 : tridiagL R d q i i0 =
        y * recipChebU R⟦X⟧ (i.1 - 1) y * recipChebUInv R i.1 q := by
      have hi0val : i0.1 = i.1 - 1 := rfl
      rw [tridiagL_apply]
      split_ifs <;> first | omega | dsimp [i0]
    have hLi : tridiagL R d q i i = 1 := by simp [tridiagL_apply]
    rw [hL0, hLi, one_mul, tridiagZ_apply, tridiagZ_apply]
    dsimp [i0]
    obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    rw [hi', Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hstep : y * recipAltSum R⟦X⟧ i' y + recipAltSum R⟦X⟧ (i' + 1) y =
        recipChebU R⟦X⟧ (i' + 1) y := by
      rw [recipAltSum_succ]
      ring
    calc
      y * recipChebU R⟦X⟧ i' y * recipChebUInv R (i' + 1) q *
            (b_rhs * recipAltSum R⟦X⟧ i' y * recipChebUInv R i' q) +
          b_rhs * recipAltSum R⟦X⟧ (i' + 1) y * recipChebUInv R (i' + 1) q
          = b_rhs * (y * (recipChebU R⟦X⟧ i' y * recipChebUInv R i' q) *
              recipAltSum R⟦X⟧ i' y + recipAltSum R⟦X⟧ (i' + 1) y) *
              recipChebUInv R (i' + 1) q := by ring
      _ = b_rhs * (recipChebU R⟦X⟧ (i' + 1) y * recipChebUInv R (i' + 1) q) := by
          rw [recipChebU_mul_recipChebUInv, mul_one, hstep]; ring
      _ = b_rhs := by rw [recipChebU_mul_recipChebUInv, mul_one]

theorem tridiagU_mulVec_tridiagV (R : Type*) [CommRing R] (d : ℕ) (q : R) (b_rhs : R⟦X⟧) :
    (tridiagU R d q) *ᵥ (tridiagV R d q b_rhs) = tridiagZ R d q b_rhs := by
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  funext i
  rw [Matrix.mulVec, dotProduct, tridiagZ_apply]
  by_cases hid : i.1 = d
  · rw [Finset.sum_eq_single i]
    · simp only [tridiagU_apply, tridiagV_apply, ↓reduceIte, hid, Finset.Icc_self,
        Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, one_mul]
      calc
        recipChebU R⟦X⟧ (d + 1) y * recipChebUInv R d q *
            (b_rhs * recipChebU R⟦X⟧ d y *
              (recipAltSum R⟦X⟧ d y * recipChebUInv R (d + 1) q * recipChebUInv R d q))
            = b_rhs * (recipChebU R⟦X⟧ d y * recipChebUInv R d q) *
                (recipChebU R⟦X⟧ (d + 1) y * recipChebUInv R (d + 1) q) *
                recipAltSum R⟦X⟧ d y * recipChebUInv R d q := by ring
        _ = b_rhs * recipAltSum R⟦X⟧ d y * recipChebUInv R d q := by
            rw [recipChebU_mul_recipChebUInv, recipChebU_mul_recipChebUInv, mul_one, mul_one]
    · intro m _ hm
      have hmv : m.1 ≠ i.1 := fun h ↦ hm (Fin.ext h)
      simp only [tridiagU_apply]
      split_ifs <;> first | omega | simp
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · have hilt : i.1 < d := by omega
    let i1 : Fin (d + 1) := ⟨i.1 + 1, by omega⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    rw [sum_eq_add_of_ne hne (fun m hm0 hm1 ↦ by
      have hmv0 : m.1 ≠ i.1 := fun h ↦ hm0 (Fin.ext h)
      have hmv1 : m.1 ≠ i1.1 := fun h ↦ hm1 (Fin.ext h)
      dsimp [i1] at hmv1
      simp only [tridiagU_apply]
      split_ifs <;> first | omega | simp)]
    have hUi : tridiagU R d q i i = recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q := by
      simp [tridiagU_apply, y]
    have hU1 : tridiagU R d q i i1 = y := by
      have hi1val : i1.1 = i.1 + 1 := rfl
      rw [tridiagU_apply]; split_ifs <;> first | omega | rfl
    rw [hUi, hU1, tridiagV_apply, tridiagV_apply]
    dsimp [i1]
    have hIcc : Finset.Icc i.1 d = insert i.1 (Finset.Icc (i.1 + 1) d) := by
      ext ℓ
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i.1 ∉ Finset.Icc (i.1 + 1) d := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul]
    have hhead : recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
        (b_rhs * recipChebU R⟦X⟧ i.1 y *
          (recipAltSum R⟦X⟧ i.1 y * recipChebUInv R (i.1 + 1) q * recipChebUInv R i.1 q)) =
        b_rhs * recipAltSum R⟦X⟧ i.1 y * recipChebUInv R i.1 q := by
      calc
        recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
            (b_rhs * recipChebU R⟦X⟧ i.1 y *
              (recipAltSum R⟦X⟧ i.1 y * recipChebUInv R (i.1 + 1) q * recipChebUInv R i.1 q))
            = b_rhs * (recipChebU R⟦X⟧ i.1 y * recipChebUInv R i.1 q) *
                (recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R (i.1 + 1) q) *
                recipAltSum R⟦X⟧ i.1 y * recipChebUInv R i.1 q := by ring
        _ = b_rhs * recipAltSum R⟦X⟧ i.1 y * recipChebUInv R i.1 q := by
            rw [recipChebU_mul_recipChebUInv, recipChebU_mul_recipChebUInv, mul_one, mul_one]
    have hcancel : recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
        (b_rhs * recipChebU R⟦X⟧ i.1 y *
          ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - i.1) * y ^ (ℓ - i.1) *
            recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) +
        y * (b_rhs * recipChebU R⟦X⟧ (i.1 + 1) y *
          ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - (i.1 + 1)) * y ^ (ℓ - (i.1 + 1)) *
            recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) = 0 := by
      have hfactor : recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
          (b_rhs * recipChebU R⟦X⟧ i.1 y *
            ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - i.1) * y ^ (ℓ - i.1) *
              recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) =
          b_rhs * recipChebU R⟦X⟧ (i.1 + 1) y *
            ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - i.1) * y ^ (ℓ - i.1) *
              recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q := by
        calc
          _ = b_rhs * recipChebU R⟦X⟧ (i.1 + 1) y *
                (recipChebU R⟦X⟧ i.1 y * recipChebUInv R i.1 q) *
                ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - i.1) * y ^ (ℓ - i.1) *
                  recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q := by
                ring
          _ = _ := by rw [recipChebU_mul_recipChebUInv, mul_one]
      rw [hfactor, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hle : i.1 + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hsub : ℓ - i.1 = (ℓ - (i.1 + 1)) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      ring
    calc
      recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
          (b_rhs * recipChebU R⟦X⟧ i.1 y *
            (recipAltSum R⟦X⟧ i.1 y * recipChebUInv R (i.1 + 1) q * recipChebUInv R i.1 q +
              ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - i.1) * y ^ (ℓ - i.1) *
                recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q)) +
          y * (b_rhs * recipChebU R⟦X⟧ (i.1 + 1) y *
            ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - (i.1 + 1)) * y ^ (ℓ - (i.1 + 1)) *
              recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q)
          = recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
              (b_rhs * recipChebU R⟦X⟧ i.1 y *
                (recipAltSum R⟦X⟧ i.1 y * recipChebUInv R (i.1 + 1) q * recipChebUInv R i.1 q)) +
            (recipChebU R⟦X⟧ (i.1 + 1) y * recipChebUInv R i.1 q *
              (b_rhs * recipChebU R⟦X⟧ i.1 y *
                ∑ ℓ ∈ Finset.Icc (i.1 + 1) d, (-1 : R⟦X⟧) ^ (ℓ - i.1) * y ^ (ℓ - i.1) *
                  recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) +
              y * (b_rhs * recipChebU R⟦X⟧ (i.1 + 1) y *
                ∑ ℓ ∈ Finset.Icc (i.1 + 1) d,
                  (-1 : R⟦X⟧) ^ (ℓ - (i.1 + 1)) * y ^ (ℓ - (i.1 + 1)) *
                  recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q)) := by
            ring
      _ = b_rhs * recipAltSum R⟦X⟧ i.1 y * recipChebUInv R i.1 q := by
          rw [hhead, hcancel, add_zero]

/-- Uniqueness of solutions to `tridiagB *ᵥ w = fun _ ↦ b_rhs` in `R⟦X⟧`. -/
theorem eq_tridiagV_of_tridiagB_mulVec_eq {R : Type*} [CommRing R] {d : ℕ} {q : R}
    {b_rhs : R⟦X⟧} {w : Fin (d + 1) → R⟦X⟧}
    (hw : tridiagB R⟦X⟧ d (PowerSeries.C (1 - q) * PowerSeries.X) *ᵥ w = fun _ ↦ b_rhs) :
    w = tridiagV R d q b_rhs := by
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  let u : Fin (d + 1) → R⟦X⟧ := tridiagU R d q *ᵥ w
  have hLu : tridiagL R d q *ᵥ u = tridiagL R d q *ᵥ tridiagZ R d q b_rhs := by
    rw [show u = tridiagU R d q *ᵥ w from rfl, Matrix.mulVec_mulVec, tridiagL_mul_tridiagU,
      hw, tridiagL_mulVec_tridiagZ]
  have hu : ∀ j : ℕ, ∀ hj : j < d + 1, u ⟨j, hj⟩ = tridiagZ R d q b_rhs ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 := congrFun hLu ⟨0, hj⟩
      have hsum : ∀ x : Fin (d + 1) → R⟦X⟧,
          (tridiagL R d q *ᵥ x) ⟨0, hj⟩ = x ⟨0, hj⟩ := fun x ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hj⟩]
        · simp [tridiagL_apply]
        · intro m _ hm
          have hmv : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
          have h0val : (⟨0, hj⟩ : Fin (d + 1)).1 = 0 := rfl
          rw [tridiagL_apply]
          split_ifs <;> first | contradiction | omega | simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simpa only [hsum] using h0
    | succ j ih =>
      intro hj
      have h1 := congrFun hLu ⟨j + 1, hj⟩
      let j0 : Fin (d + 1) := ⟨j, by omega⟩
      let j1 : Fin (d + 1) := ⟨j + 1, hj⟩
      have hne : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
      have hsum : ∀ x : Fin (d + 1) → R⟦X⟧,
          (tridiagL R d q *ᵥ x) j1 =
            y * recipChebU R⟦X⟧ j y * recipChebUInv R (j + 1) q * x j0 + x j1 := fun x ↦ by
        have hj0val : j0.1 = j := rfl
        have hj1val : j1.1 = j + 1 := rfl
        rw [Matrix.mulVec, dotProduct, sum_eq_add_of_ne hne (fun m hm0 hm1 ↦ by
          have hmv0 : m.1 ≠ j0.1 := fun h ↦ hm0 (Fin.ext h)
          have hmv1 : m.1 ≠ j1.1 := fun h ↦ hm1 (Fin.ext h)
          rw [tridiagL_apply]
          split_ifs <;> first | omega | simp)]
        simp [j0, j1, tridiagL_apply, y]
      rw [hsum u, hsum (tridiagZ R d q b_rhs), ih (by omega)] at h1
      exact add_left_cancel h1
  have hUw : tridiagU R d q *ᵥ w = tridiagU R d q *ᵥ tridiagV R d q b_rhs := by
    funext ⟨j, hj⟩
    rw [show (tridiagU R d q *ᵥ w) ⟨j, hj⟩ = u ⟨j, hj⟩ from rfl, hu j hj,
      tridiagU_mulVec_tridiagV]
  have hback : ∀ t : ℕ, t ≤ d →
      w ⟨d - t, by omega⟩ = tridiagV R d q b_rhs ⟨d - t, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      let jd : Fin (d + 1) := ⟨d - 0, by omega⟩
      have h0 := congrFun hUw jd
      have hsum : ∀ x : Fin (d + 1) → R⟦X⟧,
          (tridiagU R d q *ᵥ x) jd =
            recipChebU R⟦X⟧ (d + 1) y * recipChebUInv R d q * x jd := fun x ↦ by
        have hjdval : jd.1 = d := Nat.sub_zero d
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single jd]
        · simp [jd, tridiagU_apply, y]
        · intro m _ hm
          have hmv : m.1 ≠ jd.1 := fun h ↦ hm (Fin.ext h)
          have hmlt := m.isLt
          rw [tridiagU_apply]
          split_ifs <;> first | omega | simp
        · intro hm; exact absurd (Finset.mem_univ jd) hm
      rw [hsum w, hsum (tridiagV R d q b_rhs)] at h0
      have hmul := congrArg (recipChebU R⟦X⟧ d y * recipChebUInv R (d + 1) q * ·) h0
      have hid : recipChebU R⟦X⟧ d y * recipChebUInv R (d + 1) q *
          (recipChebU R⟦X⟧ (d + 1) y * recipChebUInv R d q) = 1 := by
        calc
          _ = (recipChebU R⟦X⟧ d y * recipChebUInv R d q) *
                (recipChebU R⟦X⟧ (d + 1) y * recipChebUInv R (d + 1) q) := by ring
          _ = 1 := by rw [recipChebU_mul_recipChebUInv, recipChebU_mul_recipChebUInv, mul_one]
      simpa only [← mul_assoc, hid, one_mul] using hmul
    | succ t ih =>
      intro ht
      let j : Fin (d + 1) := ⟨d - (t + 1), by omega⟩
      let j1 : Fin (d + 1) := ⟨d - t, by omega⟩
      have hne : j ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j, j1] at this; omega
      have h1 := congrFun hUw j
      have hsum : ∀ x : Fin (d + 1) → R⟦X⟧,
          (tridiagU R d q *ᵥ x) j =
            recipChebU R⟦X⟧ (j.1 + 1) y * recipChebUInv R j.1 q * x j + y * x j1 := fun x ↦ by
        have hjval : j.1 = d - (t + 1) := rfl
        have hj1val : j1.1 = d - t := rfl
        rw [Matrix.mulVec, dotProduct, sum_eq_add_of_ne hne (fun m hm0 hm1 ↦ by
          have hmv0 : m.1 ≠ j.1 := fun h ↦ hm0 (Fin.ext h)
          have hmv1 : m.1 ≠ j1.1 := fun h ↦ hm1 (Fin.ext h)
          rw [tridiagU_apply]
          split_ifs <;> first | omega | simp)]
        rw [tridiagU_apply, tridiagU_apply]
        split_ifs <;> try omega
        rfl
      rw [hsum w, hsum (tridiagV R d q b_rhs), ih (by omega)] at h1
      have hcancel := add_right_cancel h1
      have hmul := congrArg (recipChebU R⟦X⟧ j.1 y * recipChebUInv R (j.1 + 1) q * ·) hcancel
      have hid : recipChebU R⟦X⟧ j.1 y * recipChebUInv R (j.1 + 1) q *
          (recipChebU R⟦X⟧ (j.1 + 1) y * recipChebUInv R j.1 q) = 1 := by
        calc
          _ = (recipChebU R⟦X⟧ j.1 y * recipChebUInv R j.1 q) *
                (recipChebU R⟦X⟧ (j.1 + 1) y * recipChebUInv R (j.1 + 1) q) := by ring
          _ = 1 := by rw [recipChebU_mul_recipChebUInv, recipChebU_mul_recipChebUInv, mul_one]
      simpa only [← mul_assoc, hid, one_mul] using hmul
  funext ⟨j, hj⟩
  have heq := hback (d - j) (Nat.sub_le d j)
  have hidx : (⟨d - (d - j), by omega⟩ : Fin (d + 1)) = ⟨j, hj⟩ := by
    ext; dsimp; omega
  rw [hidx] at heq
  exact heq

/-! ## The series $H_d(x)$ and Theorem 5.2 -/

/-- Formal power series $H_d(x)$ as a cleared-denominator unit-fraction sum in `R⟦X⟧`. -/
noncomputable def seriesH (R : Type*) [CommRing R] (d : ℕ) (q : R) : R⟦X⟧ :=
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  ∑ ℓ ∈ Finset.range (d + 1),
    PowerSeries.X *
      (recipChebU R⟦X⟧ (ℓ + 1) y + y * recipChebU R⟦X⟧ ℓ y + (-1 : R⟦X⟧) ^ ℓ * y ^ (ℓ + 1)) ^ 2 *
      PowerSeries.invOfUnit
        ((1 + 2 * y) ^ 2 * recipChebU R⟦X⟧ (ℓ + 1) y * recipChebU R⟦X⟧ ℓ y) 1

theorem seriesH_def (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    seriesH R d q =
      ∑ ℓ ∈ Finset.range (d + 1),
        PowerSeries.X *
          (recipChebU R⟦X⟧ (ℓ + 1) (PowerSeries.C (1 - q) * PowerSeries.X) +
            PowerSeries.C (1 - q) * PowerSeries.X *
              recipChebU R⟦X⟧ ℓ (PowerSeries.C (1 - q) * PowerSeries.X) +
            (-1 : R⟦X⟧) ^ ℓ * (PowerSeries.C (1 - q) * PowerSeries.X) ^ (ℓ + 1)) ^ 2 *
          PowerSeries.invOfUnit
            ((1 + 2 * (PowerSeries.C (1 - q) * PowerSeries.X)) ^ 2 *
              recipChebU R⟦X⟧ (ℓ + 1) (PowerSeries.C (1 - q) * PowerSeries.X) *
              recipChebU R⟦X⟧ ℓ (PowerSeries.C (1 - q) * PowerSeries.X)) 1 :=
  (rfl)

theorem constantCoeff_seriesHDen (R : Type*) [CommRing R] (ℓ : ℕ) (q : R) :
    PowerSeries.constantCoeff
      ((1 + 2 * (PowerSeries.C (1 - q) * PowerSeries.X)) ^ 2 *
        recipChebU R⟦X⟧ (ℓ + 1) (PowerSeries.C (1 - q) * PowerSeries.X) *
        recipChebU R⟦X⟧ ℓ (PowerSeries.C (1 - q) * PowerSeries.X)) = 1 := by
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, add_zero, one_pow, constantCoeff_recipChebU, mul_one]

@[simp]
theorem constantCoeff_seriesH (R : Type*) [CommRing R] (d : ℕ) (q : R) :
    PowerSeries.constantCoeff (seriesH R d q) = 0 := by
  rw [seriesH_def, map_sum]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  simp only [map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma sum_range_sum_Icc_eq {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → ℕ → M) :
    ∑ j ∈ Finset.range (d + 1), ∑ ℓ ∈ Finset.Icc j d, f j ℓ =
      ∑ ℓ ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (ℓ + 1), f j ℓ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Finset.Icc_self, Finset.sum_singleton]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range (d + 1), ∑ ℓ ∈ Finset.Icc j (d + 1), f j ℓ =
        ∑ j ∈ Finset.range (d + 1), ((∑ ℓ ∈ Finset.Icc j d, f j ℓ) + f j (d + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d + 1 := by have := Finset.mem_range.mp hj; omega
      exact Finset.sum_Icc_succ_top hjd _
    rw [hsplit, Finset.sum_add_distrib, ih, add_assoc,
      ← Finset.sum_range_succ (fun j ↦ f j (d + 1))]

/-- Sum of the vector entries `tridiagV R d q (X * B)` equals `B * seriesH R d q`. -/
theorem sum_tridiagV_eq_mul_seriesH (R : Type*) [CommRing R] (d : ℕ) (q : R) (B : R⟦X⟧) :
    ∑ j : Fin (d + 1), tridiagV R d q (PowerSeries.X * B) j = B * seriesH R d q := by
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  let g : ℕ → R⟦X⟧ := fun j ↦
    PowerSeries.X * B * recipChebU R⟦X⟧ j y *
      ∑ ℓ ∈ Finset.Icc j d, (-1 : R⟦X⟧) ^ (ℓ - j) * y ^ (ℓ - j) *
        recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q
  have hfin : (∑ j : Fin (d + 1), tridiagV R d q (PowerSeries.X * B) j) =
      ∑ j ∈ Finset.range (d + 1), g j := by
    rw [← Fin.sum_univ_eq_sum_range g (d + 1)]
    rfl
  rw [hfin]
  have hpush : (∑ j ∈ Finset.range (d + 1), g j) =
      ∑ j ∈ Finset.range (d + 1), ∑ ℓ ∈ Finset.Icc j d,
        PowerSeries.X * B * ((-1 : R⟦X⟧) ^ (ℓ - j) * y ^ (ℓ - j) * recipChebU R⟦X⟧ j y) *
          recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [hpush, sum_range_sum_Icc_eq, seriesH_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hreflect : (∑ j ∈ Finset.range (ℓ + 1),
      (-1 : R⟦X⟧) ^ (ℓ - j) * y ^ (ℓ - j) * recipChebU R⟦X⟧ j y) = recipAltSum R⟦X⟧ ℓ y := by
    rw [recipAltSum_def]
    have href := Finset.sum_range_reflect
      (fun m ↦ (-1 : R⟦X⟧) ^ m * y ^ m * recipChebU R⟦X⟧ (ℓ - m) y) (ℓ + 1)
    rw [← href]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, show ℓ - (ℓ - j) = j by omega]
  have hfactor : (∑ j ∈ Finset.range (ℓ + 1),
      PowerSeries.X * B * ((-1 : R⟦X⟧) ^ (ℓ - j) * y ^ (ℓ - j) * recipChebU R⟦X⟧ j y) *
        recipAltSum R⟦X⟧ ℓ y * recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) =
      B * (PowerSeries.X * recipAltSum R⟦X⟧ ℓ y ^ 2 *
        recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) := by
    calc
      _ = ∑ j ∈ Finset.range (ℓ + 1),
            ((-1 : R⟦X⟧) ^ (ℓ - j) * y ^ (ℓ - j) * recipChebU R⟦X⟧ j y) *
              (PowerSeries.X * B * recipAltSum R⟦X⟧ ℓ y *
                recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = recipAltSum R⟦X⟧ ℓ y * (PowerSeries.X * B * recipAltSum R⟦X⟧ ℓ y *
            recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) := by
            rw [← Finset.sum_mul, hreflect]
      _ = B * (PowerSeries.X * recipAltSum R⟦X⟧ ℓ y ^ 2 *
            recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q) := by ring
  rw [hfactor]
  congr 1
  let D : R⟦X⟧ := (1 + 2 * y) ^ 2 * recipChebU R⟦X⟧ (ℓ + 1) y * recipChebU R⟦X⟧ ℓ y
  have hDc : PowerSeries.constantCoeff D = ((1 : Rˣ) : R) := constantCoeff_seriesHDen R ℓ q
  have hmulD : PowerSeries.X * recipAltSum R⟦X⟧ ℓ y ^ 2 *
        recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q * D =
      PowerSeries.X * (recipChebU R⟦X⟧ (ℓ + 1) y + y * recipChebU R⟦X⟧ ℓ y +
          (-1 : R⟦X⟧) ^ ℓ * y ^ (ℓ + 1)) ^ 2 := by
    have halt := one_add_two_mul_mul_recipAltSum R⟦X⟧ ℓ y
    calc
      PowerSeries.X * recipAltSum R⟦X⟧ ℓ y ^ 2 *
            recipChebUInv R (ℓ + 1) q * recipChebUInv R ℓ q * D
          = PowerSeries.X * ((1 + 2 * y) * recipAltSum R⟦X⟧ ℓ y) ^ 2 *
              (recipChebU R⟦X⟧ (ℓ + 1) y * recipChebUInv R (ℓ + 1) q) *
              (recipChebU R⟦X⟧ ℓ y * recipChebUInv R ℓ q) := by
            dsimp [D]; ring
      _ = PowerSeries.X * (recipChebU R⟦X⟧ (ℓ + 1) y + y * recipChebU R⟦X⟧ ℓ y +
            (-1 : R⟦X⟧) ^ ℓ * y ^ (ℓ + 1)) ^ 2 := by
            rw [halt, recipChebU_mul_recipChebUInv, recipChebU_mul_recipChebUInv,
              mul_one, mul_one]
  have hinv := congrArg (· * PowerSeries.invOfUnit D 1) hmulD
  rw [mul_assoc, PowerSeries.mul_invOfUnit D 1 hDc, mul_one] at hinv
  exact hinv

/-! ## End-letter generating function system for $k = ds + r$ and Theorem 5.2 -/

/-- Generating function equation for $B_i(x)$ when $k \ge 2s + 1$ and $i < s$. -/
theorem wordAbsEndGenFun_ge_two_mul_lo {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk : 2 * s + 1 ≤ k) {i : Fin k} (hi : i.1 < s) (q : R) :
    wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q +
        PowerSeries.C (q - 1) * PowerSeries.X *
          wordAbsEndGenFun R k s ⟨i.1 + s, by omega⟩ q := by
  ext m
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_wordAbsEndGenFun, map_add, PowerSeries.coeff_succ_X_mul, coeff_wordAbsGenFun,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_wordAbsEndGenFun]
    cases n with
    | zero => simp
    | succ r => exact wordAbsEndPoly_succ_ge_two_mul_lo hs hk (Nat.succ_pos r) hi q

/-- Generating function equation for $B_i(x)$ when $k \ge 2s + 1$ and $s \le i$, $i + s < k$. -/
theorem wordAbsEndGenFun_ge_two_mul_mid {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) {i : Fin k} (hi1 : s ≤ i.1) (hi2 : i.1 + s < k) (q : R) :
    wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q +
        PowerSeries.C (q - 1) * PowerSeries.X *
          (wordAbsEndGenFun R k s ⟨i.1 - s, by omega⟩ q +
            wordAbsEndGenFun R k s ⟨i.1 + s, hi2⟩ q) := by
  ext m
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_wordAbsEndGenFun, map_add, PowerSeries.coeff_succ_X_mul, coeff_wordAbsGenFun,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add,
      coeff_wordAbsEndGenFun, coeff_wordAbsEndGenFun]
    cases n with
    | zero => simp
    | succ r => exact wordAbsEndPoly_succ_ge_two_mul_mid hs (Nat.succ_pos r) hi1 hi2 q

/-- Generating function equation for $B_i(x)$ when $k \ge 2s + 1$ and $k \le i + s$. -/
theorem wordAbsEndGenFun_ge_two_mul_hi {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk : 2 * s + 1 ≤ k) {i : Fin k} (hi : k ≤ i.1 + s) (q : R) :
    wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q +
        PowerSeries.C (q - 1) * PowerSeries.X *
          wordAbsEndGenFun R k s ⟨i.1 - s, by omega⟩ q := by
  ext m
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_wordAbsEndGenFun, map_add, PowerSeries.coeff_succ_X_mul, coeff_wordAbsGenFun,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_wordAbsEndGenFun]
    cases n with
    | zero => simp
    | succ r => exact wordAbsEndPoly_succ_ge_two_mul_hi hs hk (Nat.succ_pos r) hi q

private lemma sum_eq_add_three_of_ne {α M : Type*} [Fintype α] [AddCommMonoid M]
    {f : α → M} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hzero : ∀ m, m ≠ a → m ≠ b → m ≠ c → f m = 0) :
    ∑ m : α, f m = f a + f b + f c := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
      ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
    Finset.sum_eq_zero fun m hm ↦ by
      have hm1 := Finset.mem_erase.mp hm
      have hm2 := Finset.mem_erase.mp hm1.2
      have hm3 := Finset.mem_erase.mp hm2.2
      exact hzero m hm3.1 hm2.1 hm1.1,
    add_zero, ← add_assoc]

private theorem wordAbsEndGenFun_slice_eq_tridiagV {R : Type*} [CommRing R] {k s m : ℕ}
    (hs : 1 ≤ s) (hk : 2 * s + 1 ≤ k) (hm : 1 ≤ m) (i : Fin s)
    (hfit : ∀ j : Fin (m + 1), j.1 * s + i.1 < k) (hend : k ≤ m * s + i.1 + s) (q : R) :
    (fun j : Fin (m + 1) ↦ wordAbsEndGenFun R k s ⟨j.1 * s + i.1, hfit j⟩ q) =
      tridiagV R m q (PowerSeries.X * wordAbsGenFun R k s q) := by
  let y : R⟦X⟧ := PowerSeries.C (1 - q) * PowerSeries.X
  let w : Fin (m + 1) → R⟦X⟧ := fun j ↦ wordAbsEndGenFun R k s ⟨j.1 * s + i.1, hfit j⟩ q
  have hneg : PowerSeries.C (q - 1) * PowerSeries.X = -y := by
    rw [show q - 1 = -(1 - q) by ring, map_neg, neg_mul]
  have hsys : tridiagB R⟦X⟧ m y *ᵥ w = fun _ ↦ PowerSeries.X * wordAbsGenFun R k s q := by
    funext j
    rw [Matrix.mulVec, dotProduct]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · let j1 : Fin (m + 1) := ⟨1, by omega⟩
      have hne : j ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
      rw [sum_eq_add_of_ne hne (fun l hl0 hl1 ↦ by
        have hlv0 : l.1 ≠ j.1 := fun h ↦ hl0 (Fin.ext h)
        have hlv1 : l.1 ≠ j1.1 := fun h ↦ hl1 (Fin.ext h)
        dsimp [j1] at hlv1
        simp only [tridiagB_apply]
        split_ifs <;> first | omega | simp)]
      have hB0 : tridiagB R⟦X⟧ m y j j = 1 := by
        rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
      have hB1 : tridiagB R⟦X⟧ m y j j1 = y := by
        have hj1val : j1.1 = 1 := rfl
        rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
      rw [hB0, hB1, one_mul]
      have hgf := wordAbsEndGenFun_ge_two_mul_lo hs hk (i := ⟨j.1 * s + i.1, hfit j⟩)
        (by dsimp; rw [hj0, zero_mul, zero_add]; exact i.isLt) q
      have hidx : (⟨j.1 * s + i.1 + s, by
            have h := hfit j1
            dsimp [j1] at h
            rw [hj0, zero_mul, zero_add]
            rw [one_mul] at h
            omega⟩ : Fin k) = ⟨j1.1 * s + i.1, hfit j1⟩ := by
        ext; dsimp [j1]; rw [hj0, zero_mul, zero_add, one_mul, add_comm]
      rw [hidx, hneg] at hgf
      change w j + y * w j1 = PowerSeries.X * wordAbsGenFun R k s q
      change w j = PowerSeries.X * wordAbsGenFun R k s q + -y * w j1 at hgf
      rw [hgf]
      ring
    · by_cases hjm : j.1 = m
      · let j0 : Fin (m + 1) := ⟨m - 1, by omega⟩
        have hne : j0 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega
        rw [sum_eq_add_of_ne hne (fun l hl0 hl1 ↦ by
          have hlv0 : l.1 ≠ j0.1 := fun h ↦ hl0 (Fin.ext h)
          have hlv1 : l.1 ≠ j.1 := fun h ↦ hl1 (Fin.ext h)
          dsimp [j0] at hlv0
          simp only [tridiagB_apply]
          split_ifs <;> first | omega | simp)]
        have hj0val : j0.1 = m - 1 := rfl
        have hB0 : tridiagB R⟦X⟧ m y j j0 = y := by
          rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
        have hBm : tridiagB R⟦X⟧ m y j j = 1 := by
          rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
        rw [hB0, hBm, one_mul]
        have hgf := wordAbsEndGenFun_ge_two_mul_hi hs hk (i := ⟨j.1 * s + i.1, hfit j⟩)
          (by dsimp; rw [hjm]; exact hend) q
        have hidx : (⟨j.1 * s + i.1 - s, by have := hfit j; omega⟩ : Fin k) =
            ⟨j0.1 * s + i.1, hfit j0⟩ := by
          ext; dsimp [j0]
          have hsub : m * s = (m - 1) * s + s := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
          rw [hjm, hsub]
          omega
        rw [hidx, hneg] at hgf
        change y * w j0 + w j = PowerSeries.X * wordAbsGenFun R k s q
        change w j = PowerSeries.X * wordAbsGenFun R k s q + -y * w j0 at hgf
        rw [hgf]
        ring
      · have hjlt : j.1 < m := by omega
        let j0 : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
        let j1 : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
        have h0j : j0 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega
        have h01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
        have hj1 : j ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
        rw [sum_eq_add_three_of_ne h0j h01 hj1 (fun l hl0 hl1 hl2 ↦ by
          have hlv0 : l.1 ≠ j0.1 := fun h ↦ hl0 (Fin.ext h)
          have hlv1 : l.1 ≠ j.1 := fun h ↦ hl1 (Fin.ext h)
          have hlv2 : l.1 ≠ j1.1 := fun h ↦ hl2 (Fin.ext h)
          dsimp [j0, j1] at hlv0 hlv2
          simp only [tridiagB_apply]
          split_ifs <;> first | omega | simp)]
        have hj0val : j0.1 = j.1 - 1 := rfl
        have hj1val : j1.1 = j.1 + 1 := rfl
        have hB0 : tridiagB R⟦X⟧ m y j j0 = y := by
          rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
        have hBj : tridiagB R⟦X⟧ m y j j = 1 := by
          rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
        have hB1 : tridiagB R⟦X⟧ m y j j1 = y := by
          rw [tridiagB_apply]; split_ifs <;> first | omega | rfl
        rw [hB0, hBj, hB1, one_mul]
        have hsj : s ≤ j.1 * s + i.1 := by nlinarith
        have hnext : j.1 * s + i.1 + s < k := by
          have h := hfit j1
          dsimp [j1] at h
          rw [Nat.add_mul, one_mul] at h
          omega
        have hgf := wordAbsEndGenFun_ge_two_mul_mid hs (i := ⟨j.1 * s + i.1, hfit j⟩)
          hsj hnext q
        have hidx0 : (⟨j.1 * s + i.1 - s, by omega⟩ : Fin k) = ⟨j0.1 * s + i.1, hfit j0⟩ := by
          ext; dsimp [j0]
          have hsub : j.1 * s = (j.1 - 1) * s + s := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
          rw [hsub]; omega
        have hidx1 : (⟨j.1 * s + i.1 + s, hnext⟩ : Fin k) = ⟨j1.1 * s + i.1, hfit j1⟩ := by
          ext; dsimp [j1]; rw [Nat.add_mul, one_mul]; omega
        rw [hidx0, hidx1, hneg] at hgf
        change y * w j0 + w j + y * w j1 = PowerSeries.X * wordAbsGenFun R k s q
        change w j = PowerSeries.X * wordAbsGenFun R k s q + -y * (w j0 + w j1) at hgf
        rw [hgf]
        ring
  exact eq_tridiagV_of_tridiagB_mulVec_eq hsys

private theorem sum_slice_eq_mul_seriesH {R : Type*} [CommRing R] {k s m : ℕ}
    (hs : 1 ≤ s) (hk : 2 * s + 1 ≤ k) (hm : 1 ≤ m) (i : Fin s)
    (hfit : ∀ j : Fin (m + 1), j.1 * s + i.1 < k) (hend : k ≤ m * s + i.1 + s) (q : R) :
    (∑ j : Fin (m + 1), wordAbsEndGenFun R k s ⟨j.1 * s + i.1, hfit j⟩ q) =
      wordAbsGenFun R k s q * seriesH R m q := by
  have hw := wordAbsEndGenFun_slice_eq_tridiagV hs hk hm i hfit hend q
  change (∑ j : Fin (m + 1),
    (fun j : Fin (m + 1) ↦ wordAbsEndGenFun R k s ⟨j.1 * s + i.1, hfit j⟩ q) j) =
      wordAbsGenFun R k s q * seriesH R m q
  rw [hw]
  exact sum_tridiagV_eq_mul_seriesH R m q (wordAbsGenFun R k s q)

private def finResidueEquiv (k s d r : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hk : k = d * s + r) :
    Fin k ≃ Σ i : Fin s, Fin (if i.1 < r then d + 1 else d) where
  toFun p :=
    ⟨⟨p.1 % s, Nat.mod_lt p.1 (by omega)⟩, ⟨p.1 / s, by
      have hdiv : p.1 / s * s + p.1 % s = p.1 := Nat.div_add_mod' p.1 s
      have hp : p.1 < d * s + r := hk ▸ p.isLt
      dsimp
      split_ifs with h
      · have hmul : (d + 1) * s = d * s + s := by rw [Nat.add_mul, one_mul]
        have hlt : p.1 / s * s < (d + 1) * s := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      · have hlt : p.1 / s * s < d * s := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt⟩⟩
  invFun p :=
    ⟨p.2.1 * s + p.1.1, by
      rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      dsimp at hj ⊢
      split_ifs at hj with h
      · have : j ≤ d := Nat.lt_succ_iff.mp hj
        nlinarith
      · have : j + 1 ≤ d := hj
        nlinarith⟩
  left_inv p := by ext; exact Nat.div_add_mod' p.1 s
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hf : (⟨(j * s + i) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨i, hi⟩ := by
      ext; simp [Nat.mod_eq_of_lt hi]
    refine Sigma.ext hf ((Fin.heq_ext_iff (by simp [Nat.mod_eq_of_lt hi])).mpr ?_)
    dsimp
    rw [Nat.add_comm (j * s) i, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi,
      zero_add]

/-- **Theorem 5.2** (`\label{th2}` at line 550, formal power series form in `R⟦X⟧`):
for $k = d s + r$ with $d \ge 2$ and $1 \le r \le s$,
$(1 - r H_d(x) - (s - r) H_{d-1}(x)) B(x) = 1$ in `R⟦X⟧`. -/
theorem wordAbsGenFun_ge_two_mul_mul_eq {R : Type*} [CommRing R] {k s d r : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s) (hk : k = d * s + r) (q : R) :
    (1 - (r : R) • seriesH R d q - (s - r : R) • seriesH R (d - 1) q) *
        wordAbsGenFun R k s q = 1 := by
  have hs : 1 ≤ s := by omega
  have hk2 : 2 * s + 1 ≤ k := by nlinarith
  let B : R⟦X⟧ := wordAbsGenFun R k s q
  have hsum : B = 1 + ∑ i : Fin s,
      ∑ j : Fin (if i.1 < r then d + 1 else d),
        wordAbsEndGenFun R k s ((finResidueEquiv k s d r hr hrs hk).symm ⟨i, j⟩) q := by
    conv_lhs => rw [show B = wordAbsGenFun R k s q from rfl, wordAbsGenFun_eq_one_add_sum]
    congr 1
    rw [Fintype.sum_equiv (finResidueEquiv k s d r hr hrs hk) _
      (fun p ↦ wordAbsEndGenFun R k s ((finResidueEquiv k s d r hr hrs hk).symm p) q)
      (fun p ↦ by rw [(finResidueEquiv k s d r hr hrs hk).symm_apply_apply p]), Fintype.sum_sigma]
  have hslice : ∀ i : Fin s,
      (∑ j : Fin (if i.1 < r then d + 1 else d),
        wordAbsEndGenFun R k s ((finResidueEquiv k s d r hr hrs hk).symm ⟨i, j⟩) q) =
      if i.1 < r then B * seriesH R d q else B * seriesH R (d - 1) q := by
    intro i
    split_ifs with hir
    · have hfit : ∀ j : Fin (d + 1), j.1 * s + i.1 < k := fun j ↦ by
        have := j.isLt; nlinarith
      have hcongr : (∑ j : Fin (if i.1 < r then d + 1 else d),
            wordAbsEndGenFun R k s ((finResidueEquiv k s d r hr hrs hk).symm ⟨i, j⟩) q) =
          ∑ j : Fin (d + 1), wordAbsEndGenFun R k s ⟨j.1 * s + i.1, hfit j⟩ q := by
        refine Fintype.sum_equiv
          (Fin.castOrderIso (ite_eq_left_iff.mpr fun h ↦ absurd hir h)).toEquiv
          _ _ (fun j ↦ ?_)
        congr 1
      rw [hcongr]
      exact sum_slice_eq_mul_seriesH hs hk2 (by omega) i hfit (by nlinarith) q
    · have hd1 : (d - 1) + 1 = d := by omega
      have hfit : ∀ j : Fin ((d - 1) + 1), j.1 * s + i.1 < k := fun j ↦ by
        have := j.isLt; have := i.isLt; nlinarith
      have hcongr : (∑ j : Fin (if i.1 < r then d + 1 else d),
            wordAbsEndGenFun R k s ((finResidueEquiv k s d r hr hrs hk).symm ⟨i, j⟩) q) =
          ∑ j : Fin ((d - 1) + 1), wordAbsEndGenFun R k s ⟨j.1 * s + i.1, hfit j⟩ q := by
        refine Fintype.sum_equiv
          (Fin.castOrderIso ((ite_eq_right_iff.mpr fun h ↦ absurd h hir).trans hd1.symm)).toEquiv
          _ _ (fun j ↦ ?_)
        congr 1
      rw [hcongr]
      refine sum_slice_eq_mul_seriesH hs hk2 (by omega) i hfit ?_ q
      have hsub : (d - 1) * s + s = d * s := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
  simp_rw [hslice] at hsum
  have hcard1 : (Finset.univ.filter fun i : Fin s ↦ i.1 < r).card = r := by
    have hb : Finset.univ.filter (fun i : Fin s ↦ i.1 < r) =
        Finset.image (Fin.castLE hrs) Finset.univ := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hlt ↦ ⟨⟨i, hlt⟩, rfl⟩, fun ⟨⟨a, ha⟩, heq⟩ ↦ heq ▸ ha⟩
    rw [hb, Finset.card_image_of_injective _ (Fin.castLE_injective hrs), Finset.card_fin]
  have hcard2 : (Finset.univ.filter fun i : Fin s ↦ ¬i.1 < r).card = s - r := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s))) (fun i : Fin s ↦ i.1 < r)
    rw [hcard1, Finset.card_fin] at hc
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s))
    (fun i : Fin s ↦ i.1 < r)] at hsum
  have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < r),
      if i.1 < r then B * seriesH R d q else B * seriesH R (d - 1) q) =
      ((r : R⟦X⟧)) * (B * seriesH R d q) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      Finset.sum_const, hcard1, nsmul_eq_mul]
  have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ ¬i.1 < r),
      if i.1 < r then B * seriesH R d q else B * seriesH R (d - 1) q) =
      ((s - r : ℕ) : R⟦X⟧) * (B * seriesH R (d - 1) q) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      Finset.sum_const, hcard2, nsmul_eq_mul]
  rw [hs1, hs2] at hsum
  have hsmul1 : (r : R) • seriesH R d q = (r : R⟦X⟧) * seriesH R d q := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast]
  have hsmul2 : (s - r : R) • seriesH R (d - 1) q =
      ((s - r : ℕ) : R⟦X⟧) * seriesH R (d - 1) q := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, map_sub, map_natCast, map_natCast,
      Nat.cast_sub hrs]
  rw [hsmul1, hsmul2]
  dsimp only [B] at hsum
  linear_combination hsum

/-- **Theorem 5.2** (`\label{th2}` at line 550, field inverse form in `K⟦X⟧`):
$B(x) = (1 - r H_d(x) - (s - r) H_{d-1}(x))^{-1}$ in `K⟦X⟧`. -/
theorem wordAbsGenFun_ge_two_mul_eq_inv {K : Type*} [Field K] {k s d r : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s) (hk : k = d * s + r) (q : K) :
    wordAbsGenFun K k s q =
      (1 - (r : K) • seriesH K d q - (s - r : K) • seriesH K (d - 1) q)⁻¹ := by
  have hc : PowerSeries.constantCoeff
      (1 - (r : K) • seriesH K d q - (s - r : K) • seriesH K (d - 1) q) ≠ 0 := by
    simp [Algebra.smul_def]
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, mul_comm]
  exact wordAbsGenFun_ge_two_mul_mul_eq hd hr hrs hk q

/-- Rational-function counterpart of `seriesH` evaluated at `x : K` with parameter `q : K`. -/
def seriesHRat (K : Type*) [Field K] (d : ℕ) (x q : K) : K :=
  let y : K := x * (1 - q)
  ∑ ℓ ∈ Finset.range (d + 1),
    x * (recipChebU K (ℓ + 1) y + y * recipChebU K ℓ y + (-1 : K) ^ ℓ * y ^ (ℓ + 1)) ^ 2 /
      ((1 + 2 * y) ^ 2 * recipChebU K (ℓ + 1) y * recipChebU K ℓ y)

theorem seriesHRat_def (K : Type*) [Field K] (d : ℕ) (x q : K) :
    seriesHRat K d x q =
      ∑ ℓ ∈ Finset.range (d + 1),
        x * (recipChebU K (ℓ + 1) (x * (1 - q)) +
            x * (1 - q) * recipChebU K ℓ (x * (1 - q)) +
            (-1 : K) ^ ℓ * (x * (1 - q)) ^ (ℓ + 1)) ^ 2 /
          ((1 + 2 * (x * (1 - q))) ^ 2 * recipChebU K (ℓ + 1) (x * (1 - q)) *
            recipChebU K ℓ (x * (1 - q))) :=
  (rfl)

/-- **Theorem 5.2** (literal Chebyshev rational-function formula for `H_d(x)` over a field `K`):
whenever `1 - q ≠ 0`, `x ≠ 0`, `1 + 2 * x * (1 - q) ≠ 0`, and `U_ℓ(1 / (2 * x * (1 - q))) ≠ 0`
for all `ℓ ≤ d + 1`, `seriesHRat K d x q` literally equals the paper's `H_d(x)` expression
written with `Polynomial.Chebyshev.U`. -/
theorem seriesHRat_eq_chebyshevH {K : Type*} [Field K] [NeZero (2 : K)]
    (d : ℕ) {x q : K} (hq : 1 - q ≠ 0) (hx : x ≠ 0)
    (h2y : 1 + 2 * x * (1 - q) ≠ 0)
    (hU : ∀ ℓ ≤ d + 1, (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * x * (1 - q))) ≠ 0) :
    seriesHRat K d x q =
      ∑ ℓ ∈ Finset.range (d + 1),
        x ^ 2 * (1 - q) *
          ((Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * x * (1 - q))) +
            (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * x * (1 - q))) + (-1 : K) ^ ℓ) ^ 2 /
          ((1 + 2 * x * (1 - q)) ^ 2 *
            (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * x * (1 - q))) *
            (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * x * (1 - q)))) := by
  rw [seriesHRat_def]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓd : ℓ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  let y : K := x * (1 - q)
  have hy : y ≠ 0 := mul_ne_zero hx hq
  have h2y_eq : 2 * x * (1 - q) = 2 * y := by dsimp [y]; ring
  simp_rw [h2y_eq]
  have hU0 : (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)) ≠ 0 := by
    simpa [h2y_eq] using hU ℓ (by omega)
  have hU1 : (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) ≠ 0 := by
    simpa [h2y_eq] using hU (ℓ + 1) (by omega)
  have hR0 : recipChebU K ℓ y = y ^ ℓ * (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)) :=
    recipChebU_eq_pow_eval_U hy ℓ
  have hR1 : recipChebU K (ℓ + 1) y =
      y ^ (ℓ + 1) * (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) :=
    recipChebU_eq_pow_eval_U hy (ℓ + 1)
  have h2y' : 1 + 2 * y ≠ 0 := by simpa [y, mul_assoc] using h2y
  have hpow : y ^ ℓ ≠ 0 := pow_ne_zero ℓ hy
  have hnum : recipChebU K (ℓ + 1) y + y * recipChebU K ℓ y + (-1 : K) ^ ℓ * y ^ (ℓ + 1) =
      y ^ (ℓ + 1) * ((Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) +
        (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)) + (-1 : K) ^ ℓ) := by
    rw [hR0, hR1, pow_succ]
    ring
  change x * (recipChebU K (ℓ + 1) y + y * recipChebU K ℓ y + (-1 : K) ^ ℓ * y ^ (ℓ + 1)) ^ 2 /
      ((1 + 2 * y) ^ 2 * recipChebU K (ℓ + 1) y * recipChebU K ℓ y) =
    x ^ 2 * (1 - q) *
      ((Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) +
        (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)) + (-1 : K) ^ ℓ) ^ 2 /
      ((1 + 2 * y) ^ 2 * (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) *
        (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)))
  rw [hnum, hR0, hR1]
  field_simp [hy, h2y', hU0, hU1, hpow]
  rw [pow_succ]
  dsimp [y]
  ring

/-- Explicit tridiagonal backward solution (`main.tex` lines 585–589) for the residue slices
$0 \le i < r$ and $0 \le j \le d$ when $k = d s + r$, $d \ge 2$, $1 \le r \le s$. -/
theorem wordAbsEndGenFun_slice_le_eq_tridiagV {R : Type*} [CommRing R] {k s d r : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s) (hk : k = d * s + r)
    (i : Fin s) (hir : i.1 < r) (j : Fin (d + 1)) (q : R) :
    wordAbsEndGenFun R k s ⟨j.1 * s + i.1, by have := j.isLt; nlinarith⟩ q =
      tridiagV R d q (PowerSeries.X * wordAbsGenFun R k s q) j := by
  have hs : 1 ≤ s := by omega
  have hk2 : 2 * s + 1 ≤ k := by nlinarith
  have hfit : ∀ t : Fin (d + 1), t.1 * s + i.1 < k := fun t ↦ by
    have := t.isLt
    nlinarith
  exact congrFun
    (wordAbsEndGenFun_slice_eq_tridiagV hs hk2 (by omega : 1 ≤ d) i hfit (by nlinarith) q) j

/-- Explicit tridiagonal backward solution (`main.tex` line 589) for the shorter residue slices
$r \le i < s$ and $0 \le j \le d - 1$ when $k = d s + r$, $d \ge 2$, $1 \le r \le s$. -/
theorem wordAbsEndGenFun_slice_gt_eq_tridiagV {R : Type*} [CommRing R] {k s d r : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hrs : r ≤ s) (hk : k = d * s + r)
    (i : Fin s) (hir : r ≤ i.1) (j : Fin d) (q : R) :
    wordAbsEndGenFun R k s ⟨j.1 * s + i.1, by have := j.isLt; have := i.isLt; nlinarith⟩ q =
      tridiagV R (d - 1) q (PowerSeries.X * wordAbsGenFun R k s q) ⟨j.1, by omega⟩ := by
  have hs : 1 ≤ s := by omega
  have hk2 : 2 * s + 1 ≤ k := by nlinarith
  have hd1 : d - 1 + 1 = d := by omega
  have hfit : ∀ t : Fin (d - 1 + 1), t.1 * s + i.1 < k := fun t ↦ by
    have := t.isLt
    have := i.isLt
    nlinarith
  have hend : k ≤ (d - 1) * s + i.1 + s := by
    have hsub : (d - 1) * s + s = d * s := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  exact congrFun
    (wordAbsEndGenFun_slice_eq_tridiagV hs hk2 (by omega : 1 ≤ d - 1) i hfit hend q)
    ⟨j.1, by omega⟩

/-- Rational-function counterpart of `tridiagV` with right-hand side `x * B` evaluated at
`x : K` and parameter `q : K`. -/
def tridiagVRat (K : Type*) [Field K] (d : ℕ) (x q B : K) (j : Fin (d + 1)) : K :=
  let y : K := x * (1 - q)
  x * B * recipChebU K j.1 y *
    ∑ ℓ ∈ Finset.Icc j.1 d,
      (-1 : K) ^ (ℓ - j.1) * y ^ (ℓ - j.1) * recipAltSum K ℓ y /
        (recipChebU K (ℓ + 1) y * recipChebU K ℓ y)

theorem tridiagVRat_def (K : Type*) [Field K] (d : ℕ) (x q B : K) (j : Fin (d + 1)) :
    tridiagVRat K d x q B j =
      x * B * recipChebU K j.1 (x * (1 - q)) *
        ∑ ℓ ∈ Finset.Icc j.1 d,
          (-1 : K) ^ (ℓ - j.1) * (x * (1 - q)) ^ (ℓ - j.1) *
            recipAltSum K ℓ (x * (1 - q)) /
            (recipChebU K (ℓ + 1) (x * (1 - q)) * recipChebU K ℓ (x * (1 - q))) :=
  (rfl)

/-- Literal Chebyshev formula for `tridiagVRat` (`main.tex` lines 585–588) over a field `K`. -/
theorem tridiagVRat_eq_chebyshevV {K : Type*} [Field K] [NeZero (2 : K)]
    (d : ℕ) {x q : K} (hq : 1 - q ≠ 0) (hx : x ≠ 0)
    (hU : ∀ ℓ ≤ d + 1, (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * x * (1 - q))) ≠ 0)
    (B : K) (j : Fin (d + 1)) :
    tridiagVRat K d x q B j =
      B * (Polynomial.Chebyshev.U K j.1).eval (1 / (2 * x * (1 - q))) *
        ∑ ℓ ∈ Finset.Icc j.1 d,
          ∑ k ∈ Finset.range (ℓ + 1),
            (-1 : K) ^ (ℓ + k - j.1) *
              (Polynomial.Chebyshev.U K (ℓ - k)).eval (1 / (2 * x * (1 - q))) /
              ((1 - q) *
                (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * x * (1 - q))) *
                (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * x * (1 - q)))) := by
  rw [tridiagVRat_def]
  let y : K := x * (1 - q)
  have hy : y ≠ 0 := mul_ne_zero hx hq
  have h2y_eq : 2 * x * (1 - q) = 2 * y := by dsimp [y]; ring
  simp_rw [h2y_eq]
  change x * B * recipChebU K j.1 y *
      ∑ ℓ ∈ Finset.Icc j.1 d,
        (-1 : K) ^ (ℓ - j.1) * y ^ (ℓ - j.1) * recipAltSum K ℓ y /
          (recipChebU K (ℓ + 1) y * recipChebU K ℓ y) = _
  have hRj : recipChebU K j.1 y = y ^ j.1 * (Polynomial.Chebyshev.U K j.1).eval (1 / (2 * y)) :=
    recipChebU_eq_pow_eval_U hy j.1
  rw [hRj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hjℓ : j.1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hℓd : ℓ ≤ d := (Finset.mem_Icc.mp hℓ).2
  have hUℓ : (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)) ≠ 0 := by
    simpa [h2y_eq] using hU ℓ (by omega)
  have hUℓ1 : (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) ≠ 0 := by
    simpa [h2y_eq] using hU (ℓ + 1) (by omega)
  have hRℓ : recipChebU K ℓ y = y ^ ℓ * (Polynomial.Chebyshev.U K ℓ).eval (1 / (2 * y)) :=
    recipChebU_eq_pow_eval_U hy ℓ
  have hRℓ1 : recipChebU K (ℓ + 1) y =
      y ^ (ℓ + 1) * (Polynomial.Chebyshev.U K (ℓ + 1)).eval (1 / (2 * y)) :=
    recipChebU_eq_pow_eval_U hy (ℓ + 1)
  rw [recipAltSum_def]
  conv_lhs =>
    rw [Finset.mul_sum, mul_div_assoc', div_eq_mul_inv,
      mul_comm (x * B * (y ^ j.1 * (Polynomial.Chebyshev.U K j.1).eval (1 / (2 * y)))),
      mul_assoc, Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hlk_cast : ((ℓ - k : ℕ) : ℤ) = (ℓ : ℤ) - (k : ℤ) := by
    rw [Int.ofNat_sub hkℓ]
  have hRlk : recipChebU K (ℓ - k) y =
      y ^ (ℓ - k) * (Polynomial.Chebyshev.U K ((ℓ - k : ℕ) : ℤ)).eval (1 / (2 * y)) :=
    recipChebU_eq_pow_eval_U hy (ℓ - k)
  rw [← hlk_cast, ← div_eq_mul_inv, hRℓ, hRℓ1, hRlk]
  have hsign : (-1 : K) ^ (ℓ - j.1) * (-1 : K) ^ k = (-1 : K) ^ (ℓ + k - j.1) := by
    rw [← pow_add, show ℓ - j.1 + k = ℓ + k - j.1 by omega]
  have hpow : y ^ j.1 * y ^ (ℓ - j.1) * y ^ k * y ^ (ℓ - k) = y ^ (2 * ℓ) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hyℓ : y ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ hy
  have hyℓ0 : y ^ ℓ ≠ 0 := pow_ne_zero _ hy
  field_simp [hq, hx, hy, hUℓ, hUℓ1, hyℓ, hyℓ0]
  calc
    (-1 : K) ^ (ℓ - j.1) * y ^ (ℓ - j.1) * (-1 : K) ^ k * y ^ k * y ^ (ℓ - k) *
        (Polynomial.Chebyshev.U K ((ℓ - k : ℕ) : ℤ)).eval (1 / (2 * y)) *
        x * B * y ^ j.1 * (Polynomial.Chebyshev.U K j.1).eval (1 / (2 * y)) * (1 - q)
        = (Polynomial.Chebyshev.U K ((ℓ - k : ℕ) : ℤ)).eval (1 / (2 * y)) * B *
            (Polynomial.Chebyshev.U K j.1).eval (1 / (2 * y)) *
            ((y ^ j.1 * y ^ (ℓ - j.1) * y ^ k * y ^ (ℓ - k)) * (x * (1 - q))) *
            ((-1 : K) ^ (ℓ - j.1) * (-1 : K) ^ k) := by ring
    _ = (Polynomial.Chebyshev.U K ((ℓ - k : ℕ) : ℤ)).eval (1 / (2 * y)) * B *
          (Polynomial.Chebyshev.U K j.1).eval (1 / (2 * y)) *
          y ^ (ℓ + 1) * y ^ ℓ * (-1 : K) ^ (ℓ + k - j.1) := by
        rw [hsign, hpow, show x * (1 - q) = y from rfl, ← pow_succ,
          show 2 * ℓ + 1 = (ℓ + 1) + ℓ by omega, pow_add]
        ring

end Papers.arxiv_2504_03013
