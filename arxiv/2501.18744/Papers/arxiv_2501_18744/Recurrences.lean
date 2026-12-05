module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18744.PowerSeriesProduct

import TauCeti.RingTheory.PowerSeries.Log

/-!
# Divisor Sums, Logarithmic Möbius Inversion, and Andrews–Bressoud Recurrences

This module formalizes the weighted divisor sums, logarithmic Möbius inversion, Andrews' forward
coefficient recurrence, and Bressoud's reverse recurrence for formal $q$-factorizations
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
over commutative $\mathbb{Q}$-algebras $A$.

## Main declarations

- `Papers.arxiv_2501_18744.divisorWeightedSum`,
  `Papers.arxiv_2501_18744.qLogSeries_eq_logOf_qProdSeries_iff`,
  `Papers.arxiv_2501_18744.moebius_inversion_eq_mul_exponent`: weighted divisor sums
  $\sum_{d \mid j} d a_d$, the logarithmic coefficient relation $n b(n) = \sum_{d \mid n} d a_d$,
  and Möbius inversion $n a_n = \sum_{d \mid n} \mu(n/d)\, d\, b(d)$.
- `Papers.arxiv_2501_18744.andrews_recurrence`,
  `Papers.arxiv_2501_18744.qFactorSeries_eq_qProdSeries_iff_andrews`: Andrews' recurrence for
  $r(n)$ in terms of $a_d$.
- `Papers.arxiv_2501_18744.bressoudD`, `Papers.arxiv_2501_18744.bressoud_recurrence`,
  `Papers.arxiv_2501_18744.qFactorSeries_eq_qProdSeries_iff_bressoud`: Bressoud's recursive
  intermediate sequence $D_m$ and recurrence expressing $n a_n$ in terms of $r$.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`:
- Eq. `\eqref{rgivena}` (1.2): `andrews_recurrence`, `qFactorSeries_eq_qProdSeries_iff_andrews`.
- Eq. `\eqref{agivenr}` (1.3): `bressoudD`, `bressoud_recurrence`,
  `qFactorSeries_eq_qProdSeries_iff_bressoud`.
- Eq. `\eqref{seriesBproductA}` (4.1), (4.2), and `\eqref{AfromB}` (4.3):
  `logOf_qProdSeries`, `coeff_logOf_qProdSeries`, `qLogSeries_eq_logOf_qProdSeries_iff`,
  `moebius_inversion_eq_mul_exponent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators PowerSeries

/-! ### Section 1: Weighted divisor sums, logarithms, and Möbius inversion -/

section DivisorSumsAndMoebius

/-- Weighted divisor sum $\sum_{d \mid j} d \cdot a_d$; `a 0` is never inspected. -/
def divisorWeightedSum {A : Type*} [Semiring A] (a : ℕ → A) (j : ℕ) : A :=
  ∑ d ∈ j.divisors, (d : A) * a d

/-- Definition lemma for `divisorWeightedSum`. -/
theorem divisorWeightedSum_def {A : Type*} [Semiring A] (a : ℕ → A) (j : ℕ) :
    divisorWeightedSum a j = ∑ d ∈ j.divisors, (d : A) * a d := rfl

/-- `divisorWeightedSum a 0 = 0`. -/
@[simp, grind =]
theorem divisorWeightedSum_zero {A : Type*} [Semiring A] (a : ℕ → A) :
    divisorWeightedSum a 0 = 0 := by
  rw [divisorWeightedSum_def, Nat.divisors_zero, Finset.sum_empty]

/-- `divisorWeightedSum a 1 = a 1`. -/
@[simp, grind =]
theorem divisorWeightedSum_one {A : Type*} [Semiring A] (a : ℕ → A) :
    divisorWeightedSum a 1 = a 1 := by
  rw [divisorWeightedSum_def, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_mul]

/-- `divisorWeightedSum` depends only on the values of `a` at positive divisors of `j`. -/
theorem divisorWeightedSum_congr {A : Type*} [Semiring A] {a₁ a₂ : ℕ → A} {j : ℕ}
    (h : ∀ d, 1 ≤ d → d ∣ j → a₁ d = a₂ d) :
    divisorWeightedSum a₁ j = divisorWeightedSum a₂ j :=
  Finset.sum_congr rfl fun d hd ↦ by
    rw [h d (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)]

/-- Base change commutes with `divisorWeightedSum`. -/
@[simp]
theorem map_divisorWeightedSum {A B : Type*} [Semiring A] [Semiring B]
    (φ : A →+* B) (a : ℕ → A) (j : ℕ) :
    φ (divisorWeightedSum a j) = divisorWeightedSum (fun n ↦ φ (a n)) j := by
  simp [divisorWeightedSum_def]

/-- Pure arithmetic Möbius inversion between $n\, b(n) = \sum_{d \mid n} d\, a_d$ and
$n\, a_n = \sum_{d \mid n} \mu(n/d)\, d\, b(d)$ for $n \ge 1$. -/
theorem divisorWeightedSum_eq_iff_moebius {A : Type*} [Ring A] (a b : ℕ → A) :
    (∀ n : ℕ, 1 ≤ n → (n : A) * b n = divisorWeightedSum a n) ↔
      ∀ n : ℕ, 1 ≤ n → (n : A) * a n = ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : A) * ((d : A) * b d) := by
  let f : ℕ → A := fun d ↦ (d : A) * a d
  let g : ℕ → A := fun d ↦ (d : A) * b d
  have h1 : (∀ n : ℕ, 1 ≤ n → (n : A) * b n = divisorWeightedSum a n) ↔
      (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) :=
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ by rw [eq_comm, divisorWeightedSum_def]
  have h2 : (∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.fst : A) * g x.snd = f n) ↔
      (∀ n : ℕ, 1 ≤ n → (n : A) * a n = ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : A) * ((d : A) * b d)) :=
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ by
      rw [eq_comm, Nat.sum_divisorsAntidiagonal'
        (fun x y ↦ (ArithmeticFunction.moebius x : A) * g y)]
  exact h1.trans ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).trans h2)

section LogAndMoebiusQA

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Formal logarithm of `qProdSeries a`: $\log(\mathrm{PExp}(\sum_{n \ge 1} a_n X^n)) =
\mathcal{D}(\sum_{n \ge 1} a_n X^n)$. -/
theorem logOf_qProdSeries (a : ℕ → A) :
    logOf (qProdSeries a) = divisorTransform (qLogSeries a) := by
  rw [qProdSeries_def, plethysticExp_def, logOf_subst_exp (constantCoeff_divisorTransform _)]

/-- Coefficient formula for the formal logarithm of `qProdSeries a`:
$[X^n]\log(\prod_{m \ge 1} (1 - X^m)^{-a_m}) = \frac{1}{n} \sum_{d \mid n} d a_d$ for $n \ge 1$. -/
theorem coeff_logOf_qProdSeries (a : ℕ → A) (n : ℕ) :
    coeff n (logOf (qProdSeries a)) =
      if n = 0 then 0 else algebraMap ℚ A (1 / (n : ℚ)) * divisorWeightedSum a n := by
  rw [logOf_qProdSeries, coeff_divisorTransform]
  split_ifs with hn
  · rfl
  · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← Nat.sum_div_divisors, divisorWeightedSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos
    have hmul_q : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    rw [Nat.div_div_self hd_dvd hn, coeff_qLogSeries, ite_eq_right hd_pos.ne', ← mul_assoc]
    congr 1
    rw [← map_natCast (algebraMap ℚ A) d, ← map_mul]
    congr 1
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hnd0 : ((n / d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnd_pos.ne'
    field_simp
    exact hmul_q.symm

/-- Cleared-denominator coefficient formula $n \cdot [X^n]\log(\prod_{m \ge 1} (1 - X^m)^{-a_m})
= \sum_{d \mid n} d a_d$ for all $n \in \mathbb{N}$. -/
theorem mul_coeff_logOf_qProdSeries (a : ℕ → A) (n : ℕ) :
    (n : A) * coeff n (logOf (qProdSeries a)) = divisorWeightedSum a n := by
  rw [coeff_logOf_qProdSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, ← mul_assoc, ← map_natCast (algebraMap ℚ A) n, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn), map_one, one_mul]

/-- Logarithmic exponent relation: $\sum_{n \ge 1} b(n) X^n = \log(\prod_{n \ge 1}
(1 - X^n)^{-a_n})$ if and only if $n b(n) = \sum_{d \mid n} d a_d$ for all $n \ge 1$. -/
theorem qLogSeries_eq_logOf_qProdSeries_iff (a b : ℕ → A) :
    qLogSeries b = logOf (qProdSeries a) ↔
      ∀ n : ℕ, 1 ≤ n → (n : A) * b n = divisorWeightedSum a n := by
  constructor
  · intro h n hn
    have hcoeff := congrArg (coeff n) h
    rw [coeff_qLogSeries, ite_eq_right (Nat.pos_iff_ne_zero.mp hn)] at hcoeff
    rw [hcoeff, mul_coeff_logOf_qProdSeries]
  · intro h; ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [constantCoeff_logOf (constantCoeff_qProdSeries a)]
    · rw [coeff_qLogSeries, ite_eq_right hn]
      have hmul : (n : A) * b n = (n : A) * coeff n (logOf (qProdSeries a)) := by
        rw [mul_coeff_logOf_qProdSeries]; exact h n (Nat.pos_of_ne_zero hn)
      have hinv := congrArg (fun x ↦ algebraMap ℚ A (1 / (n : ℚ)) * x) hmul
      change algebraMap ℚ A (1 / (n : ℚ)) * ((n : A) * b n) =
        algebraMap ℚ A (1 / (n : ℚ)) * ((n : A) * coeff n (logOf (qProdSeries a))) at hinv
      rwa [← mul_assoc, ← mul_assoc, ← map_natCast (algebraMap ℚ A) n, ← map_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), map_one, one_mul, one_mul] at hinv

/-- Möbius inversion formula: if $\sum_{n \ge 1} b(n) X^n = \log(\prod_{n \ge 1}
(1 - X^n)^{-a_n})$, then $n a_n = \sum_{d \mid n} \mu(n/d)\, d\, b(d)$ for all $n \ge 1$. -/
theorem moebius_inversion_eq_mul_exponent {a b : ℕ → A}
    (h : qLogSeries b = logOf (qProdSeries a)) :
    ∀ n : ℕ, 1 ≤ n → (n : A) * a n = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : A) * ((d : A) * b d) :=
  (divisorWeightedSum_eq_iff_moebius a b).mp ((qLogSeries_eq_logOf_qProdSeries_iff a b).mp h)

/-- Equivalence form of Möbius inversion for the logarithm of a formal $q$-product. -/
theorem qLogSeries_eq_logOf_qProdSeries_iff_moebius (a b : ℕ → A) :
    qLogSeries b = logOf (qProdSeries a) ↔
      ∀ n : ℕ, 1 ≤ n → (n : A) * a n = ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : A) * ((d : A) * b d) :=
  (qLogSeries_eq_logOf_qProdSeries_iff a b).trans (divisorWeightedSum_eq_iff_moebius a b)

end LogAndMoebiusQA

end DivisorSumsAndMoebius

/-! ### Section 2: Andrews and Bressoud recurrences -/

section AndrewsAndBressoud

private lemma coeff_X_mul_derivative {A : Type*} [CommSemiring A] (g : A⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX g) = (n : A) * coeff n g := by
  rcases n with _ | m
  · simp [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

section Andrews

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Characterization of `qFactorSeries r = qProdSeries a` via Andrews' recurrence
$n r(n) = \sum_{j=1}^n r(n - j) \sum_{d \mid j} d a_d$ (with `coeff 0 (qFactorSeries r) = 1`). -/
theorem qFactorSeries_eq_qProdSeries_iff_andrews (r a : ℕ → A) :
    qFactorSeries r = qProdSeries a ↔
      ∀ n : ℕ, (n : A) * r n = ∑ j ∈ Finset.Icc 1 n,
        coeff (n - j) (qFactorSeries r) * divisorWeightedSum a j := by
  let F : A⟦X⟧ := qFactorSeries r
  let G : A⟦X⟧ := qProdSeries a
  have hF1 : constantCoeff F = 1 := constantCoeff_qFactorSeries r
  have hG1 : constantCoeff G = 1 := constantCoeff_qProdSeries a
  have hF_X : ∀ n : ℕ, coeff n (X * d⁄dX F) = (n : A) * r n := fun n ↦ by
    rw [coeff_X_mul_derivative]; rcases n with _ | m <;> simp [F]
  have hconv : ∀ n : ℕ, coeff n ((X * d⁄dX (logOf G)) * F) = ∑ j ∈ Finset.Icc 1 n,
      coeff (n - j) F * divisorWeightedSum a j := fun n ↦ by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rcases n with _ | m
    · simp [coeff_X_mul_derivative]
    · rw [Finset.sum_range_succ']
      simp only [coeff_X_mul_derivative, Nat.cast_zero, zero_mul, add_zero, tsub_zero]
      have himg : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image Nat.succ := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image (by intro x _ y _ h; omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [G]
      rw [mul_coeff_logOf_qProdSeries, mul_comm]
  constructor
  · intro h n
    have hFG : F = G := h
    have hld : (X * d⁄dX (logOf G)) * F = X * d⁄dX F := by
      have hmul := logDeriv_mul F hF1
      rw [logDeriv_def] at hmul
      calc (X * d⁄dX (logOf G)) * F = X * (d⁄dX (logOf F) * F) := by rw [hFG]; ring
        _ = X * d⁄dX F := by rw [hmul]
    have hc := congrArg (coeff n) hld
    rwa [hconv n, hF_X n, eq_comm] at hc
  · intro h
    have hX : X * d⁄dX F = (X * d⁄dX (logOf G)) * F := by
      ext n; rw [hF_X n, hconv n]; exact h n
    have hderiv_mul : d⁄dX F = d⁄dX (logOf G) * F := by
      ext n; have hc := congrArg (coeff (n + 1)) hX
      rwa [mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul] at hc
    have hlogderiv : d⁄dX (logOf F) = d⁄dX (logOf G) := by
      rw [← logDeriv_def, ← logDeriv_def]
      apply (isUnit_qFactorSeries r).mul_right_cancel
      rw [logDeriv_mul F hF1, hderiv_mul, logDeriv_def]
    have : HasUniqueDiv A := .of_module_rat A
    exact (logOf_inj hF1 hG1).mp (derivative.ext hlogderiv
      (by rw [constantCoeff_logOf hF1, constantCoeff_logOf hG1]))

/-- **Andrews' recurrence**: if $1 + \sum_{n=1}^\infty r(n) X^n = \prod_{n=1}^\infty
(1 - X^n)^{-a_n}$, then $n r(n) = \sum_{j=1}^n [X^{n-j}]F(X) \sum_{d \mid j} d a_d$. -/
theorem andrews_recurrence {r a : ℕ → A} (h : qFactorSeries r = qProdSeries a) (n : ℕ) :
    (n : A) * r n = ∑ j ∈ Finset.Icc 1 n,
      coeff (n - j) (qFactorSeries r) * divisorWeightedSum a j :=
  (qFactorSeries_eq_qProdSeries_iff_andrews r a).mp h n

/-- Variant of Andrews' recurrence when the series is written as `mk r = qProdSeries a`
(which forces `r 0 = 1`). -/
theorem andrews_recurrence_of_mk {r a : ℕ → A} (h : mk r = qProdSeries a) (n : ℕ) :
    (n : A) * r n = ∑ j ∈ Finset.Icc 1 n, r (n - j) * divisorWeightedSum a j := by
  have hr0 : r 0 = 1 := by
    have h0 := congrArg (coeff 0) h
    simpa [coeff_zero_eq_constantCoeff_apply] using h0
  have hmk : mk r = qFactorSeries r := by
    ext k; rcases k with _ | k <;> simp [hr0]
  exact (andrews_recurrence (hmk ▸ h) n).trans
    (Finset.sum_congr rfl fun j _ ↦ by rw [← hmk, coeff_mk])

end Andrews

section Bressoud

/-- Bressoud's intermediate sequence $D_m$ defined by well-founded recursion on $m \in \mathbb{N}$:
$D_0 = 0$ and $D_m = m r(m) - \sum_{j=1}^{m-1} D_j r(m - j)$ for $m \ge 1$ (`r 0` is never read). -/
def bressoudD {A : Type*} [Ring A] (r : ℕ → A) : ℕ → A
  | 0 => 0
  | m + 1 => ((m + 1 : ℕ) : A) * r (m + 1) -
      ∑ j ∈ (Finset.Ico 1 (m + 1)).attach, bressoudD r j.1 * r (m + 1 - j.1)
decreasing_by exact (Finset.mem_Ico.mp j.2).2

/-- Base value `bressoudD r 0 = 0`. -/
@[simp, grind =]
theorem bressoudD_zero {A : Type*} [Ring A] (r : ℕ → A) : bressoudD r 0 = 0 := by rw [bressoudD]

/-- Recurrence equation for `bressoudD` for every $m \ge 1$. -/
theorem bressoudD_eq {A : Type*} [Ring A] (r : ℕ → A) {m : ℕ} (hm : 1 ≤ m) :
    bressoudD r m = (m : A) * r m - ∑ j ∈ Finset.Ico 1 m, bressoudD r j * r (m - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [bressoudD, Finset.sum_attach (Finset.Ico 1 (k + 1))
    (fun j ↦ bressoudD r j * r (k + 1 - j))]

/-- Value `bressoudD r 1 = r 1`. -/
@[simp, grind =]
theorem bressoudD_one {A : Type*} [Ring A] (r : ℕ → A) : bressoudD r 1 = r 1 := by
  rw [bressoudD_eq r le_rfl]; simp

/-- `bressoudD r m` depends only on `r k` for $1 \le k \le m$ (never reading `r 0`). -/
theorem bressoudD_congr {A : Type*} [Ring A] {r₁ r₂ : ℕ → A} {m : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ m → r₁ k = r₂ k) :
    bressoudD r₁ m = bressoudD r₂ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [bressoudD_eq r₁ hm1, bressoudD_eq r₂ hm1, h m hm1 le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [ih j hj.2 (fun k hk1 hk2 ↦ h k hk1 (hk2.trans hj.2.le)),
        h (m - j) (by omega) (by omega)]

/-- Generating-series identity `(mk (bressoudD r)) * qFactorSeries r =
X * d⁄dX (qFactorSeries r)`. -/
theorem mk_bressoudD_mul_qFactorSeries {A : Type*} [CommRing A] (r : ℕ → A) :
    mk (bressoudD r) * qFactorSeries r = X * d⁄dX (qFactorSeries r) := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_X_mul_derivative]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [coeff_mk, bressoudD_zero, zero_mul, tsub_self,
      coeff_qFactorSeries, ite_true, mul_one, Nat.succ_ne_zero, ite_false]
    have hsub : ∑ j ∈ Finset.range m,
        bressoudD r (j + 1) * (if m + 1 - (j + 1) = 0 then 1 else r (m + 1 - (j + 1))) =
        ∑ j ∈ Finset.Ico 1 (m + 1), bressoudD r j * r (m + 1 - j) := by
      have himg : Finset.Ico 1 (m + 1) = (Finset.range m).image Nat.succ := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image (by intro x _ y _ h; omega)]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega)]
    rw [hsub, bressoudD_eq r (Nat.succ_pos m)]; push_cast; ring

section BressoudQA

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Exact identification of `bressoudD r n` as $n \cdot [X^n]\log(1 + \sum_{k \ge 1} r(k) X^k)$. -/
theorem bressoudD_eq_mul_coeff_logOf_qFactorSeries (r : ℕ → A) (n : ℕ) :
    bressoudD r n = (n : A) * coeff n (logOf (qFactorSeries r)) := by
  have h1 : (X * d⁄dX (logOf (qFactorSeries r))) * qFactorSeries r =
      X * d⁄dX (qFactorSeries r) := by
    rw [mul_assoc, ← logDeriv_def, logDeriv_mul _ (constantCoeff_qFactorSeries r)]
  have heq : mk (bressoudD r) = X * d⁄dX (logOf (qFactorSeries r)) :=
    (isUnit_qFactorSeries r).mul_right_cancel ((mk_bressoudD_mul_qFactorSeries r).trans h1.symm)
  simpa [coeff_X_mul_derivative] using congrArg (coeff n) heq

/-- If $1 + \sum_{n=1}^\infty r(n) X^n = \prod_{n=1}^\infty (1 - X^n)^{-a_n}$, then Bressoud's
intermediate sequence equals the weighted divisor sum: $D_n = \sum_{d \mid n} d a_d$. -/
theorem bressoudD_eq_divisorWeightedSum {r a : ℕ → A} (h : qFactorSeries r = qProdSeries a)
    (n : ℕ) :
    bressoudD r n = divisorWeightedSum a n := by
  rw [bressoudD_eq_mul_coeff_logOf_qFactorSeries, h, mul_coeff_logOf_qProdSeries]

/-- **Bressoud's recurrence**: if $1 + \sum_{n=1}^\infty r(n) X^n = \prod_{n=1}^\infty
(1 - X^n)^{-a_n}$, then $n a_n = D_n - \sum_{d \mid n,\, d < n} d a_d$ for all $n \ge 1$. -/
theorem bressoud_recurrence {r a : ℕ → A} (h : qFactorSeries r = qProdSeries a)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : A) * a n = bressoudD r n - ∑ d ∈ n.properDivisors, (d : A) * a d := by
  have hdiv : divisorWeightedSum a n =
      (n : A) * a n + ∑ d ∈ n.properDivisors, (d : A) * a d := by
    rw [divisorWeightedSum_def, ← Nat.cons_self_properDivisors (Nat.pos_iff_ne_zero.mp hn),
      Finset.sum_cons]
  rw [bressoudD_eq_divisorWeightedSum h n, hdiv, add_sub_cancel_right]

/-- Characterization of `qFactorSeries r = qProdSeries a` via Bressoud's recurrence. -/
theorem qFactorSeries_eq_qProdSeries_iff_bressoud (r a : ℕ → A) :
    qFactorSeries r = qProdSeries a ↔
      ∀ n : ℕ, 1 ≤ n → (n : A) * a n = bressoudD r n -
        ∑ d ∈ n.properDivisors, (d : A) * a d := by
  refine ⟨fun h _ hn ↦ bressoud_recurrence h hn, fun h ↦ ?_⟩
  have hlogderiv : d⁄dX (logOf (qFactorSeries r)) = d⁄dX (logOf (qProdSeries a)) := by
    ext n; rw [coeff_derivative, coeff_derivative]
    have hD : bressoudD r (n + 1) = divisorWeightedSum a (n + 1) := by
      rw [divisorWeightedSum_def, ← Nat.cons_self_properDivisors (Nat.succ_ne_zero n),
        Finset.sum_cons, h (n + 1) (Nat.succ_pos n)]
      ring
    have hF := bressoudD_eq_mul_coeff_logOf_qFactorSeries r (n + 1)
    rw [hD, ← mul_coeff_logOf_qProdSeries a (n + 1)] at hF
    push_cast at hF ⊢; linear_combination -hF
  have : HasUniqueDiv A := .of_module_rat A
  exact (logOf_inj (constantCoeff_qFactorSeries r) (constantCoeff_qProdSeries a)).mp
    (derivative.ext hlogderiv (by rw [constantCoeff_logOf (constantCoeff_qFactorSeries r),
      constantCoeff_logOf (constantCoeff_qProdSeries a)]))

end BressoudQA

end Bressoud

end AndrewsAndBressoud

end Papers.arxiv_2501_18744
