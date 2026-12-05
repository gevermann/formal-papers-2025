module

/- Source paper attribution (adapted work): Bakir Farhi, "$q$-analogues of sums of consecutive
powers of natural numbers and extended Carlitz $q$-Bernoulli numbers and polynomials",
arXiv:2501.02499v1 (v1, submitted 2025-01-05), https://arxiv.org/abs/2501.02499.
Copyright © 2025 Bakir Farhi. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
(Section 5 disclaimer of warranties). This Lean 4 module is an AI-generated formalization adapted
from the source preprint; no endorsement by the author is implied. -/

public import Papers.arxiv_2501_02499.QPolynomial

/-!
# $q$-Power Sums and Extended Carlitz $q$-Bernoulli Numbers and Polynomials

This module develops closed-form evaluations of $q$-power sums $S_{n, r}(N) = \sum_{k=0}^{N-1}
q^{r k} [k]_q^n$ in terms of Carlitz-type $q$-polynomial sequences, symbolic recurrences for
Carlitz-type sequences with rational polynomial weights $P(k) / [k + r]_q$, and the extended
Carlitz $q$-Bernoulli polynomials $\beta_n^{(r)}(X)$ and numbers $\beta_n^{(r)}$. In `\label{t3}`,
setting $b_k = 0$ for $k < d$ avoids the $0 / 0$ quotient $(k)_d / [k + r - d]_q$ at $k = 0$ when
$r = d \ge 1$ while matching $T_0 = 0$ in the paper's proof; in `\label{t5}`, the $r = 0$ base
case follows directly from `\label{c2}`.

## Main declarations

- `Papers.arxiv_2501_02499.qPowerSum`: the $q$-power sum $\sum_{k=0}^{N-1} q^{r k} [k]_q^n$.
- `Papers.arxiv_2501_02499.qPowerSum_eq_carlitzSeq`,
  `Papers.arxiv_2501_02499.carlitzSeq_falling_eq_shift`,
  `Papers.arxiv_2501_02499.qPowerSum_eq_carlitzSeq_falling`: closed-form Carlitz-type
  $q$-polynomial evaluations of $q$-power sums.
- `Papers.arxiv_2501_02499.carlitz_symbolic_recurrence`,
  `Papers.arxiv_2501_02499.carlitz_symbolic_recurrence_pos`,
  `Papers.arxiv_2501_02499.not_carlitz_symbolic_recurrence_zero_const`: symbolic recurrence for
  Carlitz-type sequences associated to $P(k) / [k + r]_q$, together with the boundary
  counterexample at $r = 0, P = 1$.
- `Papers.arxiv_2501_02499.carlitzCoeff`, `Papers.arxiv_2501_02499.carlitzEtaPoly`,
  `Papers.arxiv_2501_02499.carlitzEta`, `Papers.arxiv_2501_02499.carlitzBetaPoly`,
  `Papers.arxiv_2501_02499.carlitzBeta`: Carlitz's $\eta_n(X), \eta_n$ and $\beta_n(X), \beta_n$.
- `Papers.arxiv_2501_02499.extCarlitzBetaPoly`, `Papers.arxiv_2501_02499.extCarlitzBeta`:
  extended Carlitz $q$-Bernoulli polynomials $\beta_n^{(r)}(X)$ and numbers $\beta_n^{(r)}$ of
  order $r \in \mathbb{N}$.
- `Papers.arxiv_2501_02499.isCarlitzTypeWith_extCarlitzBetaPoly`,
  `Papers.arxiv_2501_02499.extCarlitzBetaPoly_eq_carlitzSeq`,
  `Papers.arxiv_2501_02499.extCarlitzBeta_eq_sum`,
  `Papers.arxiv_2501_02499.extCarlitzBetaPoly_eq_sum_extCarlitzBeta`,
  `Papers.arxiv_2501_02499.extCarlitzBeta_symbolic`: explicit, Appell-type, and symbolic formulas
  for $\beta_n^{(r)}(X)$ and $\beta_n^{(r)}$.
- `Papers.arxiv_2501_02499.qPowerSum_eq_carlitzEtaPoly`,
  `Papers.arxiv_2501_02499.qPowerSum_eq_carlitzBetaPoly`,
  `Papers.arxiv_2501_02499.qPowerSum_eq_extCarlitzBetaPoly`,
  `Papers.arxiv_2501_02499.qPowerSum_eq_extCarlitzBetaPoly_of_abs_lt_one`: evaluations of
  $q$-power sums via Carlitz and extended Carlitz $q$-Bernoulli polynomials on
  $(0, \infty) \setminus \{1\}$ and $(-1, 1)$.

## Source correspondence

- `main.tex` (`arXiv:2501.02499v1`):
  - Section 1 (`\label{sec1}`): `\label{eq4}` (`carlitzEta_zero`, `carlitzEta_one`,
    `carlitzEta_symbolic`), `\label{eq5}` (`carlitzBeta_zero`, `carlitzBeta_symbolic`),
    `\label{eq6}` (`carlitzBeta_eq`), `\label{eq9}` (`extCarlitzBetaPoly_eq_sum_extCarlitzBeta`).
  - Section 2.1 (`\label{subsec1}`): `\label{expls1}` / `\label{eq15}`–`\label{eq19}`
    (`carlitzCoeff`, `carlitzEtaPoly`, `carlitzEta`, `carlitzBetaPoly`, `carlitzBeta`),
    `\label{t2}` (`qPowerSum_eq_carlitzSeq`), `\label{t3}` (`carlitzSeq_falling_eq_shift`,
    `qPowerSum_eq_carlitzSeq_falling`), `\label{t4}` (`carlitz_symbolic_recurrence`,
    `carlitz_symbolic_recurrence_pos`, `not_carlitz_symbolic_recurrence_zero_const`),
    `\label{eq25}` (`carlitzBetaPoly_eq`, `eval_carlitzBetaPoly_rpow`),
    `\label{c2}` (`qPowerSum_eq_carlitzEtaPoly`), `\label{c3}` (`qPowerSum_eq_carlitzBetaPoly`).
  - Section 2.2.1 (`\label{subsec2}`): `\label{defi1}` / `\label{eq20}`–`\label{eq24}`
    (`extCarlitzBetaPoly`, `extCarlitzBeta`, `extCarlitzBetaPoly_zero`,
    `extCarlitzBetaPoly_succ`, `extCarlitzBeta_zero`, `extCarlitzBeta_succ`,
    `extCarlitzBetaPoly_one`, `extCarlitzBeta_one`),
    `\label{p2}` / `\label{eq26}`–`\label{eq30}` (`isCarlitzTypeWith_extCarlitzBetaPoly`,
    `extCarlitzBetaPoly_eq_carlitzSeq`, `eval_extCarlitzBetaPoly_rpow`,
    `eval_extCarlitzBetaPoly_pow_nat`, `extCarlitzBeta_eq_sum`,
    `extCarlitzBetaPoly_eq_sum_extCarlitzBeta`, `eval_extCarlitzBetaPoly_rpow_eq_sum`,
    `eval_extCarlitzBetaPoly_pow_nat_eq_sum`, `extCarlitzBeta_symbolic`),
    `\label{t5}` (`qPowerSum_eq_extCarlitzBetaPoly`,
    `qPowerSum_eq_extCarlitzBetaPoly_of_abs_lt_one`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02499

open QAnalogue

section PowerSums

/-- The $q$-power sum $S_{n, r}(N) = \sum_{k=0}^{N-1} q^{r k} [k]_q^n$. -/
noncomputable def qPowerSum (q : ℝ) (n r N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, q ^ (r * k) * (qInt q k) ^ n

/-- Definitional unfolding of `QAnalogue.qPowerSum`. -/
theorem qPowerSum_def (q : ℝ) (n r N : ℕ) :
    qPowerSum q n r N = ∑ k ∈ Finset.range N, q ^ (r * k) * (qInt q k) ^ n := rfl

@[simp, grind =] theorem qPowerSum_zero_right (q : ℝ) (n r : ℕ) :
    qPowerSum q n r 0 = 0 := by simp [qPowerSum_def]

/-- Right-step recurrence for `QAnalogue.qPowerSum`. -/
theorem qPowerSum_succ_right (q : ℝ) (n r N : ℕ) :
    qPowerSum q n r (N + 1) = qPowerSum q n r N + q ^ (r * N) * (qInt q N) ^ n := by
  rw [qPowerSum_def, Finset.sum_range_succ, qPowerSum_def]

private theorem qPowerSum_eq_carlitzSeq_aux {q : ℝ} (hq1 : q ≠ 1)
    (hqm : ∀ m : ℕ, 0 < m → qInt q m ≠ 0) {r : ℕ} (hr : 1 ≤ r) (n N : ℕ) :
    qPowerSum q n r N =
      q ^ (r * N) * (carlitzSeq q (fun k ↦ (q - 1)⁻¹ * (qInt q (k + r))⁻¹) n).eval (q ^ N) -
        (carlitzSeq q (fun k ↦ (q - 1)⁻¹ * (qInt q (k + r))⁻¹) n).eval 1 := by
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  let a : ℕ → ℝ := fun k ↦ (q - 1)⁻¹ * (qInt q (k + r))⁻¹
  have hpow : ∀ k : ℕ, (qInt q k) ^ n = ((q - 1) ^ n)⁻¹ * (q ^ k - 1) ^ n := fun k ↦ by
    rw [← qInt_mul_sub_one q k, mul_pow, mul_comm (qInt q k ^ n), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hq), one_mul]
  have hsum_k : qPowerSum q n r N =
      ((q - 1) ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * ∑ k ∈ Finset.range N, (q ^ (i + r)) ^ k := by
    rw [qPowerSum_def]
    calc
      ∑ k ∈ Finset.range N, q ^ (r * k) * (qInt q k) ^ n
        = ∑ k ∈ Finset.range N, ((q - 1) ^ n)⁻¹ * (q ^ (r * k) *
            ∑ i ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * (q ^ k) ^ i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hpow k, sub_eq_add_neg (q ^ k) 1, add_pow]
          have hbin : ∑ x ∈ Finset.range (n + 1),
                (q ^ k) ^ x * (-1 : ℝ) ^ (n - x) * (n.choose x : ℝ) =
              ∑ i ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * (q ^ k) ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hbin]; ring
      _ = ((q - 1) ^ n)⁻¹ * ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * (q ^ (i + r)) ^ k := by
          rw [← Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← pow_mul, ← pow_mul, add_mul, mul_comm i k, mul_comm r k, pow_add]; ring
      _ = ((q - 1) ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range N,
            (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * (q ^ (i + r)) ^ k := by
          rw [Finset.sum_comm]
      _ = ((q - 1) ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * ∑ k ∈ Finset.range N, (q ^ (i + r)) ^ k := by
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Finset.mul_sum]
  have hgeom : ∀ i : ℕ, ∑ k ∈ Finset.range N, (q ^ (i + r)) ^ k =
      a i * (q ^ (r * N) * q ^ (i * N) - 1) := fun i ↦ by
    have hir_pos : 0 < i + r := by omega
    have hir_ne : qInt q (i + r) ≠ 0 := hqm (i + r) hir_pos
    have hden : q ^ (i + r) - 1 ≠ 0 := by
      rw [← qInt_mul_sub_one q (i + r)]; exact mul_ne_zero hir_ne hq
    have hmul : (∑ k ∈ Finset.range N, (q ^ (i + r)) ^ k) * (q ^ (i + r) - 1) =
        q ^ (r * N) * q ^ (i * N) - 1 := by
      rw [← qInt_def, qInt_mul_sub_one (q ^ (i + r)) N, ← pow_mul, add_mul, pow_add, mul_comm i N,
        mul_comm r N]; ring
    have hfac : q ^ (i + r) - 1 = qInt q (i + r) * (q - 1) := (qInt_mul_sub_one q (i + r)).symm
    apply mul_right_cancel₀ hden
    rw [hmul, mul_assoc, hfac]
    dsimp only [a]
    field_simp [hq, hir_ne]
  have hrhs : q ^ (r * N) * (carlitzSeq q a n).eval (q ^ N) - (carlitzSeq q a n).eval 1 =
      ((q - 1) ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) * a i * (q ^ (r * N) * q ^ (i * N) - 1) := by
    rw [eval_carlitzSeq_pow_nat, eval_carlitzSeq_one, mul_left_comm (q ^ (r * N)), ← mul_sub]
    refine congrArg _ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_k, hrhs]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [hgeom i]; ring)

/-- Evaluation of the $q$-power sum $S_{n, r}(N)$ in terms of the Carlitz-type $q$-polynomial
sequence associated to $k \mapsto (q - 1)^{-1} [k + r]_q^{-1}$ for $q > 0$, $q \neq 1$, and
$r \ge 1$. -/
theorem qPowerSum_eq_carlitzSeq {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (n N : ℕ) :
    let S := carlitzSeq q (fun k ↦ (q - 1)⁻¹ * (qInt q (k + r))⁻¹)
    qPowerSum q n r N = q ^ (r * N) * (S n).eval (q ^ N) - (S n).eval 1 :=
  qPowerSum_eq_carlitzSeq_aux hq1 (fun _ hm ↦ (qInt_pos_of_pos hq hm).ne') hr n N

private lemma choose_mul_descFactorial_eq (k d j : ℕ) (hdj : d ≤ j) :
    (k.descFactorial d : ℝ) * ((k - d).choose (j - d) : ℝ) =
      (j.descFactorial d : ℝ) * (k.choose j : ℝ) := by
  have h1 : k.choose d * d.factorial = k.descFactorial d := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : j.choose d * d.factorial = j.descFactorial d := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h3 : k.choose j * j.choose d = k.choose d * (k - d).choose (j - d) :=
    Nat.choose_mul (n := k) hdj
  have hnat : k.descFactorial d * (k - d).choose (j - d) = j.descFactorial d * k.choose j := by
    calc
      k.descFactorial d * (k - d).choose (j - d)
        = d.factorial * (k.choose d * (k - d).choose (j - d)) := by rw [← h1]; ring
      _ = d.factorial * (k.choose j * j.choose d) := by rw [h3]
      _ = j.descFactorial d * k.choose j := by rw [← h2]; ring
  exact_mod_cast hnat

/-- Shift factorization linking the Carlitz-type sequence associated to
$b_k = (q - 1)^{d - 1} (k)_d / [k + r - d]_q$ (and $0$ for $k < d$) to the sequence from
$k \mapsto (q - 1)^{-1} [k + r]_q^{-1}$ for $q \neq 1$. -/
theorem carlitzSeq_falling_eq_shift {q : ℝ} (hq1 : q ≠ 1) (r d k : ℕ) :
    let b : ℕ → ℝ := fun j ↦
      if j < d then 0
      else (q - 1) ^ ((d : ℤ) - 1) * (Nat.descFactorial j d : ℝ) / qInt q (j + r - d)
    let S := carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹)
    carlitzSeq q b k =
      if k < d then 0
      else Polynomial.C (Nat.descFactorial k d : ℝ) * Polynomial.X ^ d * S (k - d) := by
  intro b S
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  by_cases hkd : k < d
  · simp only [hkd, ↓reduceIte, carlitzSeq_def]
    have hzero : ∀ j ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * b j) * Polynomial.X ^ j = 0 := by
      intro j hj
      have hjd : j < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkd
      simp [b, hjd]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · have hdk : d ≤ k := Nat.le_of_not_gt hkd
    simp only [hkd, ↓reduceIte, carlitzSeq_def]
    dsimp only [S]
    rw [carlitzSeq_def]
    have hsplit : ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * b j) * Polynomial.X ^ j =
        ∑ i ∈ Finset.range (k - d + 1),
          Polynomial.C ((-1 : ℝ) ^ (k - (i + d)) * (k.choose (i + d) : ℝ) * b (i + d)) *
            Polynomial.X ^ (i + d) := by
      have hkd1 : k + 1 = d + (k - d + 1) := by omega
      rw [hkd1, Finset.sum_range_add]
      have hlow : ∑ j ∈ Finset.range d,
          Polynomial.C ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * b j) * Polynomial.X ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [b, Finset.mem_range.mp hj]
      rw [hlow, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_comm d i]
    have hpow : ((q - 1) ^ k)⁻¹ * (q - 1) ^ ((d : ℤ) - 1) =
        ((q - 1) ^ (k - d))⁻¹ * (q - 1)⁻¹ := by
      rw [← zpow_natCast (q - 1) k, ← zpow_neg, ← zpow_natCast (q - 1) (k - d), ← zpow_neg,
        ← zpow_neg_one, ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1; omega
    have hrhs : Polynomial.C (Nat.descFactorial k d : ℝ) * Polynomial.X ^ d *
          (Polynomial.C (((q - 1) ^ (k - d))⁻¹) * ∑ i ∈ Finset.range (k - d + 1),
            Polynomial.C ((-1 : ℝ) ^ (k - d - i) * ((k - d).choose i : ℝ) *
              ((q - 1)⁻¹ * (qInt q (i + r))⁻¹)) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range (k - d + 1),
          Polynomial.C ((Nat.descFactorial k d : ℝ) * ((q - 1) ^ (k - d))⁻¹ *
            ((-1 : ℝ) ^ (k - d - i) * ((k - d).choose i : ℝ) *
              ((q - 1)⁻¹ * (qInt q (i + r))⁻¹))) * (Polynomial.X ^ d * Polynomial.X ^ i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul]; ring
    rw [hsplit, Finset.mul_sum, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ i + d < d := by omega
    have hsub : i + d + r - d = i + r := by omega
    have hdj : d ≤ i + d := Nat.le_add_left d i
    have hkdi : k - (i + d) = k - d - i := by omega
    have hch := choose_mul_descFactorial_eq k d (i + d) hdj
    rw [Nat.add_sub_cancel] at hch
    dsimp only [b]
    simp only [hnot, ↓reduceIte, hsub]
    rw [hkdi, pow_add, mul_comm (Polynomial.X ^ i) (Polynomial.X ^ d),
      show Polynomial.C (((q - 1) ^ k)⁻¹) *
          (Polynomial.C ((-1 : ℝ) ^ (k - d - i) * (k.choose (i + d) : ℝ) *
            ((q - 1) ^ ((d : ℤ) - 1) * (Nat.descFactorial (i + d) d : ℝ) / qInt q (i + r))) *
            (Polynomial.X ^ d * Polynomial.X ^ i)) =
        Polynomial.C (((q - 1) ^ k)⁻¹ * (q - 1) ^ ((d : ℤ) - 1) *
            ((-1 : ℝ) ^ (k - d - i) * ((Nat.descFactorial (i + d) d : ℝ) *
              (k.choose (i + d) : ℝ)) * (qInt q (i + r))⁻¹)) *
          (Polynomial.X ^ d * Polynomial.X ^ i) by
        simp only [map_mul, div_eq_mul_inv]; ring,
      ← hch, hpow]
    simp only [map_mul]
    ring

private theorem qPowerSum_eq_carlitzSeq_falling_aux {q : ℝ} (hq1 : q ≠ 1)
    (hqm : ∀ m : ℕ, 0 < m → qInt q m ≠ 0) {r d : ℕ} (hr : 1 ≤ r) (hd : d ≤ r)
    {n : ℕ} (hn : d ≤ n) (N : ℕ) :
    let b : ℕ → ℝ := fun k ↦
      if k < d then 0
      else (q - 1) ^ ((d : ℤ) - 1) * (Nat.descFactorial k d : ℝ) / qInt q (k + r - d)
    qPowerSum q (n - d) r N =
      (q ^ ((r - d) * N) * (carlitzSeq q b n).eval (q ^ N) - (carlitzSeq q b n).eval 1) /
        (Nat.descFactorial n d : ℝ) := by
  intro b
  have hshift := carlitzSeq_falling_eq_shift hq1 r d n
  dsimp only at hshift
  have hnot : ¬ n < d := by omega
  simp only [hnot, ↓reduceIte] at hshift
  have hpow : q ^ ((r - d) * N) * (q ^ N) ^ d = q ^ (r * N) := by
    rw [← pow_mul, ← pow_add, show (r - d) * N + N * d = r * N by
      rw [mul_comm N d, ← add_mul, Nat.sub_add_cancel hd]]
  have hdesc : (Nat.descFactorial n d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  rw [qPowerSum_eq_carlitzSeq_aux hq1 hqm hr (n - d) N, hshift, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  calc
    q ^ (r * N) * (carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹) (n - d)).eval (q ^ N) -
        (carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹) (n - d)).eval 1
      = (Nat.descFactorial n d : ℝ) * (q ^ ((r - d) * N) * (q ^ N) ^ d *
            (carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹) (n - d)).eval (q ^ N)) /
          (Nat.descFactorial n d : ℝ) -
        (Nat.descFactorial n d : ℝ) *
            (carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹) (n - d)).eval 1 /
          (Nat.descFactorial n d : ℝ) := by
        rw [hpow, mul_div_cancel_left₀ _ hdesc, mul_div_cancel_left₀ _ hdesc]
    _ = (q ^ ((r - d) * N) * ((Nat.descFactorial n d : ℝ) * (q ^ N) ^ d *
            (carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹) (n - d)).eval (q ^ N)) -
          (Nat.descFactorial n d : ℝ) *
            (carlitzSeq q (fun j ↦ (q - 1)⁻¹ * (qInt q (j + r))⁻¹) (n - d)).eval 1) /
        (Nat.descFactorial n d : ℝ) := by
      rw [← sub_div]; ring

/-- Evaluation of the $q$-power sum $S_{n - d, r}(N)$ in terms of the Carlitz-type
$q$-polynomial sequence associated to $(q - 1)^{d - 1} (k)_d / [k + r - d]_q$ (and $0$ for
$k < d$) for $q > 0$, $q \neq 1$, $r \ge 1$, $d \le r$, and $d \le n$. -/
theorem qPowerSum_eq_carlitzSeq_falling {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r d : ℕ}
    (hr : 1 ≤ r) (hd : d ≤ r) {n : ℕ} (hn : d ≤ n) (N : ℕ) :
    let b : ℕ → ℝ := fun k ↦
      if k < d then 0
      else (q - 1) ^ ((d : ℤ) - 1) * (Nat.descFactorial k d : ℝ) / qInt q (k + r - d)
    qPowerSum q (n - d) r N =
      (q ^ ((r - d) * N) * (carlitzSeq q b n).eval (q ^ N) - (carlitzSeq q b n).eval 1) /
        (Nat.descFactorial n d : ℝ) :=
  qPowerSum_eq_carlitzSeq_falling_aux hq1 (fun _ hm ↦ (qInt_pos_of_pos hq hm).ne') hr hd hn N

private theorem carlitz_symbolic_recurrence_aux {q : ℝ} (hq1 : q ≠ 1)
    (hqm : ∀ m : ℕ, 0 < m → qInt q m ≠ 0) {r : ℕ} {P : Polynomial ℝ}
    (hrP : 0 < r ∨ P.eval 0 = 0) {a : ℕ → ℝ}
    (ha : ∀ k, (0 < k ∨ 0 < r) → a k = P.eval (k : ℝ) / qInt q (k + r))
    {T : ℕ → Polynomial ℝ} (hT : IsCarlitzTypeWith q T a) {n : ℕ} (hn : P.natDegree < n) :
    q ^ r * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * (T k).eval 1 =
      (T n).eval 1 := by
  have hdiff : q ^ r * (T n).eval q - (T n).eval 1 = 0 := by
    have hev_q := eval_carlitzSeq_pow_nat q a n 1
    simp only [pow_one, mul_one] at hev_q
    rw [hT n, hev_q, eval_carlitzSeq_one, mul_left_comm (q ^ r), ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        q ^ r * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k * q ^ k) -
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k =
        (q - 1) * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * P.eval (k : ℝ)) := fun k _ ↦ by
      have hfac : q ^ r * ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k * q ^ k) -
            (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * a k =
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * (a k * (q ^ (k + r) - 1)) := by
        rw [pow_add]; ring
      rw [hfac, ← qInt_mul_sub_one q (k + r)]
      by_cases hkr : 0 < k ∨ 0 < r
      · have hne : qInt q (k + r) ≠ 0 := hqm (k + r) (by omega)
        rw [ha k hkr]
        field_simp [hne]
      · have hk0 : k = 0 := by omega
        have hr0 : r = 0 := by omega
        have hP0 : P.eval 0 = 0 := hrP.resolve_left (by omega)
        subst hk0; subst hr0
        simp [hP0]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_neg_one_pow_choose_poly_eval_eq_zero hn, mul_zero, mul_zero]
  have hev : (T n).eval q =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * (T k).eval 1 := by
    have h1 := IsCarlitzType.eval_pow_nat hq1 ⟨a, hT⟩ n 1
    simp only [pow_one, mul_one, qInt_one_right, one_pow] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hev]
  exact sub_eq_zero.mp hdiff

/-- Symbolic recurrence $q^r (q t + 1)^n = t^n$ for all $n > \deg P$ when $T$ is a Carlitz-type
$q$-polynomial sequence ($q > 0$, $q \neq 1$) whose associated sequence satisfies
$a_k = P(k) / [k + r]_q$ away from $(k, r) = (0, 0)$, under the sharp condition $r > 0 \lor P(0) =
0$. -/
theorem carlitz_symbolic_recurrence {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (r : ℕ) (P : Polynomial ℝ)
    (hrP : 0 < r ∨ P.eval 0 = 0) (a : ℕ → ℝ)
    (ha : ∀ k, (0 < k ∨ 0 < r) → a k = P.eval (k : ℝ) / qInt q (k + r))
    (T : ℕ → Polynomial ℝ) (hT : IsCarlitzTypeWith q T a) {n : ℕ} (hn : P.natDegree < n) :
    q ^ r * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * (T k).eval 1 =
      (T n).eval 1 :=
  carlitz_symbolic_recurrence_aux hq1 (fun _ hm ↦ (qInt_pos_of_pos hq hm).ne') hrP ha hT hn

/-- Symbolic recurrence $q^r (q t + 1)^n = t^n$ for all $n > \deg P$ when $r > 0$, $q > 0$,
$q \neq 1$, and $T$ is the Carlitz-type $q$-polynomial sequence associated to $P(k) / [k + r]_q$. -/
theorem carlitz_symbolic_recurrence_pos {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ} (hr : 0 < r)
    (P : Polynomial ℝ) (a : ℕ → ℝ) (ha : ∀ k, a k = P.eval (k : ℝ) / qInt q (k + r))
    (T : ℕ → Polynomial ℝ) (hT : IsCarlitzTypeWith q T a) {n : ℕ} (hn : P.natDegree < n) :
    q ^ r * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * (T k).eval 1 =
      (T n).eval 1 :=
  carlitz_symbolic_recurrence hq hq1 r P (Or.inl hr) a (fun k _ ↦ ha k) T hT hn

/-- Symbolic recurrence $q^{r - d} (q t + 1)^k = t^k$ for all $k > d$ on the Carlitz-type sequence
associated to $b_j = (q - 1)^{d - 1} (j)_d / [j + r - d]_q$ (and $0$ for $j < d$), when $q > 0$,
$q \neq 1$, $1 \le r$, and $d \le r$. -/
theorem carlitzSeq_falling_symbolic {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r d : ℕ}
    (hr : 1 ≤ r) (hd : d ≤ r) {k : ℕ} (hk : d < k) :
    let b : ℕ → ℝ := fun j ↦
      if j < d then 0
      else (q - 1) ^ ((d : ℤ) - 1) * (Nat.descFactorial j d : ℝ) / qInt q (j + r - d)
    let T := carlitzSeq q b
    q ^ (r - d) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * q ^ j * (T j).eval 1 =
      (T k).eval 1 := by
  intro b T
  let P : Polynomial ℝ := Polynomial.C ((q - 1) ^ ((d : ℤ) - 1)) * descPochhammer ℝ d
  have hdeg : P.natDegree < k :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rwa [descPochhammer_natDegree])
  have hrP : 0 < r - d ∨ P.eval 0 = 0 := by
    by_cases hdr : d < r
    · exact Or.inl (Nat.sub_pos_of_lt hdr)
    · have hd_pos : 0 < d := by omega
      refine Or.inr ?_
      dsimp only [P]
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← Nat.cast_zero,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hd_pos,
        Nat.cast_zero, mul_zero]
  have hb : ∀ j, (0 < j ∨ 0 < r - d) → b j = P.eval (j : ℝ) / qInt q (j + (r - d)) :=
    fun j _ ↦ by
      dsimp only [b, P]
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        show j + (r - d) = j + r - d by omega]
      split_ifs with hjd
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjd, Nat.cast_zero, mul_zero, zero_div]
      · rfl
  exact carlitz_symbolic_recurrence hq hq1 (r - d) P hrP b hb T (isCarlitzTypeWith_carlitzSeq q b)
    hdeg

/-- Counterexample showing that at $r = 0$ and $P = 1$ (so $P(0) \neq 0$), the symbolic recurrence
$q^r (q t + 1)^n = t^n$ fails at $q = 2, n = 1$ for every choice of the $k = 0$ coefficient
$a_0 \in \mathbb{R}$. -/
theorem not_carlitz_symbolic_recurrence_zero_const (a₀ : ℝ) :
    let a : ℕ → ℝ := fun k ↦ if k = 0 then a₀ else (1 : Polynomial ℝ).eval (k : ℝ) / qInt 2 k
    let T := carlitzSeq 2 a
    (2 : ℝ) ^ 0 * ∑ k ∈ Finset.range 2, ((1 : ℕ).choose k : ℝ) * (2 : ℝ) ^ k * (T k).eval 1 ≠
      (T 1).eval 1 := by
  intro a T heq
  have ha0 : a 0 = a₀ := rfl
  have ha1 : a 1 = 1 := by simp [a]
  have hT0 : (T 0).eval 1 = a₀ := by simp [T, ha0]
  have hT1 : (T 1).eval 1 = -a₀ + 1 := by
    rw [show T 1 = carlitzSeq 2 a 1 from rfl, eval_carlitzSeq_one, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [ha0, ha1]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, hT0, hT1] at heq
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_one, one_mul] at heq
  linarith

end PowerSums

section CarlitzBernoulli

/-- Associated sequence $a_k = k / [k]_q$ for Carlitz's $\eta$-polynomials, with the convention
$a_0 = 1$. -/
noncomputable def carlitzCoeff (q : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (k : ℝ) / qInt q k

/-- Definitional unfolding of `QAnalogue.carlitzCoeff`. -/
theorem carlitzCoeff_def (q : ℝ) (k : ℕ) :
    carlitzCoeff q k = if k = 0 then 1 else (k : ℝ) / qInt q k := rfl

@[simp, grind =] theorem carlitzCoeff_zero (q : ℝ) : carlitzCoeff q 0 = 1 := by
  simp [carlitzCoeff_def]

/-- Evaluation `1 / [1]_q = 1` for `QAnalogue.carlitzCoeff` at `k = 1`. -/
@[grind =] theorem carlitzCoeff_one (q : ℝ) : carlitzCoeff q 1 = 1 := by
  simp [carlitzCoeff_def]

/-- Formula $k / [k]_q$ for `QAnalogue.carlitzCoeff` when $k > 0$. -/
theorem carlitzCoeff_of_pos (q : ℝ) {k : ℕ} (hk : 0 < k) :
    carlitzCoeff q k = (k : ℝ) / qInt q k := by
  simp [carlitzCoeff_def, hk.ne']

/-- Successor formula for `QAnalogue.carlitzCoeff`. -/
@[simp, grind =] theorem carlitzCoeff_succ (q : ℝ) (k : ℕ) :
    carlitzCoeff q (k + 1) = ((k + 1 : ℕ) : ℝ) / qInt q (k + 1) :=
  carlitzCoeff_of_pos q (Nat.succ_pos k)

/-- The Carlitz $q$-polynomial $\eta_n(X)$ (expressed in the variable $X = q^x$), defined as the
Carlitz-type sequence associated to `QAnalogue.carlitzCoeff q`. -/
noncomputable def carlitzEtaPoly (q : ℝ) (n : ℕ) : Polynomial ℝ :=
  carlitzSeq q (carlitzCoeff q) n

/-- Definitional unfolding of `QAnalogue.carlitzEtaPoly`. -/
theorem carlitzEtaPoly_def (q : ℝ) (n : ℕ) :
    carlitzEtaPoly q n = carlitzSeq q (carlitzCoeff q) n := rfl

/-- `QAnalogue.carlitzEtaPoly q` is Carlitz-type with associated sequence `QAnalogue.carlitzCoeff
q`. -/
theorem isCarlitzTypeWith_carlitzEtaPoly (q : ℝ) :
    IsCarlitzTypeWith q (carlitzEtaPoly q) (carlitzCoeff q) :=
  isCarlitzTypeWith_carlitzSeq q (carlitzCoeff q)

@[simp, grind =] theorem carlitzEtaPoly_zero (q : ℝ) : carlitzEtaPoly q 0 = 1 := by
  simp [carlitzEtaPoly_def]

/-- The Carlitz $q$-Bernoulli-type number $\eta_n := \eta_n(1)$ (corresponding to $x = 0$). -/
noncomputable def carlitzEta (q : ℝ) (n : ℕ) : ℝ :=
  (carlitzEtaPoly q n).eval 1

/-- Definitional unfolding of `QAnalogue.carlitzEta`. -/
theorem carlitzEta_def (q : ℝ) (n : ℕ) : carlitzEta q n = (carlitzEtaPoly q n).eval 1 := rfl

/-- Initial value $\eta_0 = 1$ of Carlitz's $\eta$-sequence. -/
@[simp, grind =] theorem carlitzEta_zero (q : ℝ) : carlitzEta q 0 = 1 := by
  simp [carlitzEta_def]

/-- Initial value $\eta_1 = 0$ of Carlitz's $\eta$-sequence. -/
@[simp, grind =] theorem carlitzEta_one (q : ℝ) : carlitzEta q 1 = 0 := by
  rw [carlitzEta_def, carlitzEtaPoly_def, eval_carlitzSeq_one, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

/-- Explicit binomial sum for `QAnalogue.carlitzEta q n`. -/
theorem carlitzEta_eq_sum (q : ℝ) (n : ℕ) :
    carlitzEta q n = ((q - 1) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * carlitzCoeff q k := by
  rw [carlitzEta_def, carlitzEtaPoly_def, eval_carlitzSeq_one]

/-- The Carlitz $q$-Bernoulli polynomial $\beta_n(X)$ (expressed in $X = q^x$), defined as the
Carlitz-type sequence associated to $k \mapsto (k + 1) / [k + 1]_q$. -/
noncomputable def carlitzBetaPoly (q : ℝ) (n : ℕ) : Polynomial ℝ :=
  carlitzSeq q (fun k ↦ carlitzCoeff q (k + 1)) n

/-- Definitional unfolding of `QAnalogue.carlitzBetaPoly`. -/
theorem carlitzBetaPoly_def (q : ℝ) (n : ℕ) :
    carlitzBetaPoly q n = carlitzSeq q (fun k ↦ carlitzCoeff q (k + 1)) n := rfl

/-- `QAnalogue.carlitzBetaPoly q` is Carlitz-type with associated sequence
$k \mapsto (k + 1) / [k + 1]_q$. -/
theorem isCarlitzTypeWith_carlitzBetaPoly (q : ℝ) :
    IsCarlitzTypeWith q (carlitzBetaPoly q) (fun k ↦ carlitzCoeff q (k + 1)) :=
  isCarlitzTypeWith_carlitzSeq q (fun k ↦ carlitzCoeff q (k + 1))

@[simp, grind =] theorem carlitzBetaPoly_zero (q : ℝ) : carlitzBetaPoly q 0 = 1 := by
  simp [carlitzBetaPoly_def]

/-- The Carlitz $q$-Bernoulli number $\beta_n := \beta_n(1)$ (corresponding to $x = 0$). -/
noncomputable def carlitzBeta (q : ℝ) (n : ℕ) : ℝ :=
  (carlitzBetaPoly q n).eval 1

/-- Definitional unfolding of `QAnalogue.carlitzBeta`. -/
theorem carlitzBeta_def (q : ℝ) (n : ℕ) : carlitzBeta q n = (carlitzBetaPoly q n).eval 1 := rfl

/-- Initial value $\beta_0 = 1$ of Carlitz's $q$-Bernoulli numbers. -/
@[simp, grind =] theorem carlitzBeta_zero (q : ℝ) : carlitzBeta q 0 = 1 := by
  simp [carlitzBeta_def]

/-- Explicit evaluation $\beta_1 = -(1 + q)^{-1}$ for $q \neq 1, -1$. -/
theorem carlitzBeta_one {q : ℝ} (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    carlitzBeta q 1 = -(1 + q)⁻¹ := by
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h1q : 1 + q ≠ 0 := by intro h; exact hqm1 (by linarith)
  have h2 : qInt q 2 = 1 + q := by rw [qInt_succ', qInt_one_right, mul_one]
  have h1 : qInt q 1 = 1 := qInt_one_right q
  rw [carlitzBeta_def, carlitzBetaPoly_def, eval_carlitzSeq_one, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.zero_add, Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, Nat.choose_self, one_mul, carlitzCoeff_succ, h1, h2]
  field_simp [hq, h1q]
  ring

/-- Explicit binomial sum for `QAnalogue.carlitzBeta q n`. -/
theorem carlitzBeta_eq_sum (q : ℝ) (n : ℕ) :
    carlitzBeta q n = ((q - 1) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * carlitzCoeff q (k + 1) := by
  rw [carlitzBeta_def, carlitzBetaPoly_def, eval_carlitzSeq_one]

/-- The extended Carlitz $q$-Bernoulli polynomials $\beta_n^{(r)}(X)$ of order $r$ (in $X = q^x$),
defined recursively by $\beta_n^{(0)} = \eta_n$ and
$\beta_n^{(r + 1)}(X) = (\beta_n^{(r)}(X) + (q - 1) \beta_{n + 1}^{(r)}(X)) / X$. -/
noncomputable def extCarlitzBetaPoly (q : ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, n => carlitzEtaPoly q n
  | r + 1, n =>
    (extCarlitzBetaPoly q r n + Polynomial.C (q - 1) * extCarlitzBetaPoly q r (n + 1)).divX

/-- Definitional unfolding of `QAnalogue.extCarlitzBetaPoly`. -/
theorem extCarlitzBetaPoly_def (q : ℝ) (r n : ℕ) :
    extCarlitzBetaPoly q r n =
      match r with
      | 0 => carlitzEtaPoly q n
      | r + 1 =>
        (extCarlitzBetaPoly q r n +
          Polynomial.C (q - 1) * extCarlitzBetaPoly q r (n + 1)).divX := by
  cases r <;> rfl

/-- Order-$0$ base case $\beta_n^{(0)}(X) = \eta_n(X)$ for extended Carlitz $q$-Bernoulli
polynomials. -/
@[simp, grind =] theorem extCarlitzBetaPoly_zero (q : ℝ) (n : ℕ) :
    extCarlitzBetaPoly q 0 n = carlitzEtaPoly q n := rfl

/-- Recursive step $\beta_n^{(r + 1)}(X) = \mathrm{divX}(\beta_n^{(r)}(X) + (q - 1)
\beta_{n + 1}^{(r)}(X))$ for extended Carlitz $q$-Bernoulli polynomials. -/
@[simp, grind =] theorem extCarlitzBetaPoly_succ (q : ℝ) (r n : ℕ) :
    extCarlitzBetaPoly q (r + 1) n =
      (extCarlitzBetaPoly q r n +
        Polynomial.C (q - 1) * extCarlitzBetaPoly q r (n + 1)).divX := rfl

/-- The extended Carlitz $q$-Bernoulli numbers $\beta_n^{(r)} := \beta_n^{(r)}(1)$ (corresponding
to $x = 0$) of order $r$. -/
noncomputable def extCarlitzBeta (q : ℝ) (r n : ℕ) : ℝ :=
  (extCarlitzBetaPoly q r n).eval 1

/-- Definitional unfolding of `QAnalogue.extCarlitzBeta`. -/
theorem extCarlitzBeta_def (q : ℝ) (r n : ℕ) :
    extCarlitzBeta q r n = (extCarlitzBetaPoly q r n).eval 1 := rfl

/-- Order-$0$ base case $\beta_n^{(0)} = \eta_n$ for extended Carlitz $q$-Bernoulli numbers. -/
@[simp, grind =] theorem extCarlitzBeta_zero (q : ℝ) (n : ℕ) :
    extCarlitzBeta q 0 n = carlitzEta q n := rfl

/-- For every order $r \in \mathbb{N}$ and $q \neq 1$, $\beta_n^{(r)}(X)$ is a Carlitz-type
$q$-polynomial sequence with associated sequence $k \mapsto \mathrm{carlitzCoeff}\ q\ (k + r)$. -/
theorem isCarlitzTypeWith_extCarlitzBetaPoly {q : ℝ} (hq1 : q ≠ 1) (r : ℕ) :
    IsCarlitzTypeWith q (extCarlitzBetaPoly q r) (fun k ↦ carlitzCoeff q (k + r)) := by
  induction r with
  | zero => simpa using isCarlitzTypeWith_carlitzEtaPoly q
  | succ r ih =>
    have hdiv := ih.divX_add_mul_succ hq1
    simpa [extCarlitzBetaPoly_succ, Nat.add_assoc, Nat.add_comm 1 r] using hdiv

/-- Recurrence $\beta_n^{(r + 1)} = \beta_n^{(r)} + (q - 1) \beta_{n + 1}^{(r)}$ for
$q \neq 1$. -/
@[simp, grind =] theorem extCarlitzBeta_succ {q : ℝ} (hq1 : q ≠ 1) (r n : ℕ) :
    extCarlitzBeta q (r + 1) n =
      extCarlitzBeta q r n + (q - 1) * extCarlitzBeta q r (n + 1) := by
  rw [extCarlitzBeta_def, extCarlitzBetaPoly_succ,
    (isCarlitzTypeWith_extCarlitzBetaPoly hq1 r).eval_divX_add_mul_succ_one hq1,
    extCarlitzBeta_def, extCarlitzBeta_def]

/-- Order-$1$ extended Carlitz $q$-Bernoulli polynomials coincide with `QAnalogue.carlitzBetaPoly`
for $q \neq 1$. -/
theorem extCarlitzBetaPoly_one {q : ℝ} (hq1 : q ≠ 1) (n : ℕ) :
    extCarlitzBetaPoly q 1 n = carlitzBetaPoly q n := by
  rw [isCarlitzTypeWith_extCarlitzBetaPoly hq1 1 n, isCarlitzTypeWith_carlitzBetaPoly q n]

/-- Order-$1$ extended Carlitz $q$-Bernoulli numbers coincide with `QAnalogue.carlitzBeta` for
$q \neq 1$. -/
theorem extCarlitzBeta_one {q : ℝ} (hq1 : q ≠ 1) (n : ℕ) :
    extCarlitzBeta q 1 n = carlitzBeta q n := by
  rw [extCarlitzBeta_def, extCarlitzBetaPoly_one hq1 n, carlitzBeta_def]

/-- Relation $\beta_n(X) = X^{-1} (\eta_n(X) + (q - 1) \eta_{n + 1}(X))$ as polynomials for
$q \neq 1$. -/
theorem carlitzBetaPoly_eq {q : ℝ} (hq1 : q ≠ 1) (n : ℕ) :
    carlitzBetaPoly q n =
      (carlitzEtaPoly q n + Polynomial.C (q - 1) * carlitzEtaPoly q (n + 1)).divX :=
  (extCarlitzBetaPoly_one hq1 n).symm.trans (extCarlitzBetaPoly_succ q 0 n)

/-- Pointwise relation $\beta_n(q^x) = q^{-x} (\eta_n(q^x) + (q - 1) \eta_{n + 1}(q^x))$ for
$q > 0$, $q \neq 1$. -/
theorem eval_carlitzBetaPoly_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (x : ℝ) :
    (carlitzBetaPoly q n).eval (q ^ x) =
      q ^ (-x) * ((carlitzEtaPoly q n).eval (q ^ x) +
        (q - 1) * (carlitzEtaPoly q (n + 1)).eval (q ^ x)) := by
  rw [← extCarlitzBetaPoly_one hq1 n, extCarlitzBetaPoly_succ]
  exact (isCarlitzTypeWith_extCarlitzBetaPoly hq1 0).eval_divX_add_mul_succ_rpow hq hq1 n x

/-- Identity $\beta_n = \eta_n + (q - 1) \eta_{n + 1}$ for $q \neq 1$. -/
theorem carlitzBeta_eq {q : ℝ} (hq1 : q ≠ 1) (n : ℕ) :
    carlitzBeta q n = carlitzEta q n + (q - 1) * carlitzEta q (n + 1) := by
  rw [← extCarlitzBeta_one hq1 n, extCarlitzBeta_succ hq1 0 n, extCarlitzBeta_zero,
    extCarlitzBeta_zero]

/-- Explicit Carlitz-type polynomial representation of $\beta_n^{(r)}(X)$ for $q \neq 1$. -/
theorem extCarlitzBetaPoly_eq_carlitzSeq {q : ℝ} (hq1 : q ≠ 1) (r n : ℕ) :
    extCarlitzBetaPoly q r n = carlitzSeq q (fun k ↦ carlitzCoeff q (k + r)) n :=
  isCarlitzTypeWith_extCarlitzBetaPoly hq1 r n

/-- Degree-$0$ extended Carlitz $q$-Bernoulli polynomial
$\beta_0^{(r)}(X) = \mathrm{carlitzCoeff}\ q\ r$ for $q \neq 1$. -/
theorem extCarlitzBetaPoly_zero_right {q : ℝ} (hq1 : q ≠ 1) (r : ℕ) :
    extCarlitzBetaPoly q r 0 = Polynomial.C (carlitzCoeff q r) := by
  rw [extCarlitzBetaPoly_eq_carlitzSeq hq1 r 0, carlitzSeq_zero, zero_add]

/-- Degree-$0$ extended Carlitz $q$-Bernoulli number
$\beta_0^{(r)} = \mathrm{carlitzCoeff}\ q\ r$ for $q \neq 1$. -/
theorem extCarlitzBeta_zero_right {q : ℝ} (hq1 : q ≠ 1) (r : ℕ) :
    extCarlitzBeta q r 0 = carlitzCoeff q r := by
  rw [extCarlitzBeta_def, extCarlitzBetaPoly_zero_right hq1 r, Polynomial.eval_C]

/-- Pointwise formula for $\beta_n^{(r)}(q^x)$ for $q > 0$, $q \neq 1$. -/
theorem eval_extCarlitzBetaPoly_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (r n : ℕ) (x : ℝ) :
    (extCarlitzBetaPoly q r n).eval (q ^ x) = ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * carlitzCoeff q (k + r) * q ^ ((k : ℝ) * x) := by
  rw [extCarlitzBetaPoly_eq_carlitzSeq hq1 r n, eval_carlitzSeq_rpow hq]

/-- Pointwise formula for $\beta_n^{(r)}(q^N)$ ($N \in \mathbb{N}$) for $q \neq 1$. -/
theorem eval_extCarlitzBetaPoly_pow_nat {q : ℝ} (hq1 : q ≠ 1) (r n N : ℕ) :
    (extCarlitzBetaPoly q r n).eval (q ^ N) = ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * carlitzCoeff q (k + r) * q ^ (k * N) := by
  rw [extCarlitzBetaPoly_eq_carlitzSeq hq1 r n, eval_carlitzSeq_pow_nat]

/-- Explicit binomial sum formula for $\beta_n^{(r)}$ when $q \neq 1$. -/
theorem extCarlitzBeta_eq_sum {q : ℝ} (hq1 : q ≠ 1) (r n : ℕ) :
    extCarlitzBeta q r n = ((q - 1) ^ n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * carlitzCoeff q (k + r) := by
  rw [extCarlitzBeta_def, extCarlitzBetaPoly_eq_carlitzSeq hq1 r n, eval_carlitzSeq_one]

/-- Appell-type polynomial expansion $\beta_n^{(r)}(X) =
\sum_{k=0}^n \binom{n}{k} \beta_k^{(r)} X^k [X]_q^{n - k}$ for $q \neq 1$. -/
theorem extCarlitzBetaPoly_eq_sum_extCarlitzBeta {q : ℝ} (hq1 : q ≠ 1) (r n : ℕ) :
    extCarlitzBetaPoly q r n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : ℝ) * extCarlitzBeta q r k) *
        Polynomial.X ^ k * (qBracketPoly q) ^ (n - k) := by
  have h := (isCarlitzType_iff hq1 (extCarlitzBetaPoly q r)).mp
    ⟨_, isCarlitzTypeWith_extCarlitzBetaPoly hq1 r⟩ n
  simpa only [extCarlitzBeta_def] using h

/-- Pointwise Appell-type expansion $\beta_n^{(r)}(q^x) =
\sum_{k=0}^n \binom{n}{k} \beta_k^{(r)} q^{k x} [x]_q^{n - k}$ for $q > 0$, $q \neq 1$. -/
theorem eval_extCarlitzBetaPoly_rpow_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (r n : ℕ) (x : ℝ) :
    (extCarlitzBetaPoly q r n).eval (q ^ x) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * extCarlitzBeta q r k * q ^ ((k : ℝ) * x) * (Real.qBracket q x) ^ (n - k) :=
  IsCarlitzType.eval_rpow hq hq1 ⟨_, isCarlitzTypeWith_extCarlitzBetaPoly hq1 r⟩ n x

/-- Pointwise Appell-type expansion $\beta_n^{(r)}(q^N) =
\sum_{k=0}^n \binom{n}{k} \beta_k^{(r)} q^{k N} [N]_q^{n - k}$ for $q \neq 1$ and
$N \in \mathbb{N}$. -/
theorem eval_extCarlitzBetaPoly_pow_nat_eq_sum {q : ℝ} (hq1 : q ≠ 1) (r n N : ℕ) :
    (extCarlitzBetaPoly q r n).eval (q ^ N) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * extCarlitzBeta q r k * q ^ (k * N) * (qInt q N) ^ (n - k) :=
  IsCarlitzType.eval_pow_nat hq1 ⟨_, isCarlitzTypeWith_extCarlitzBetaPoly hq1 r⟩ n N

/-- Pointwise evaluation of the recursive step for $\beta_n^{(r + 1)}(q^x)$ when $q > 0$,
$q \neq 1$. -/
theorem extCarlitzBetaPoly_eval_succ_rpow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (r n : ℕ) (x : ℝ) :
    (extCarlitzBetaPoly q (r + 1) n).eval (q ^ x) =
      q ^ (-x) * ((extCarlitzBetaPoly q r n).eval (q ^ x) +
        (q - 1) * (extCarlitzBetaPoly q r (n + 1)).eval (q ^ x)) := by
  rw [extCarlitzBetaPoly_succ]
  exact (isCarlitzTypeWith_extCarlitzBetaPoly hq1 r).eval_divX_add_mul_succ_rpow hq hq1 n x

/-- Symbolic recurrence $q^r (q \beta^{(r)} + 1)^n = (\beta^{(r)})^n$ for all $n \ge 2$ when
$q > 0$, $q \neq 1$. -/
theorem extCarlitzBeta_symbolic {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (r : ℕ) {n : ℕ}
    (hn : 2 ≤ n) :
    q ^ r * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * extCarlitzBeta q r k =
      extCarlitzBeta q r n := by
  let P : Polynomial ℝ := Polynomial.X + Polynomial.C (r : ℝ)
  have hdeg : P.natDegree < n := by
    have hp : P.natDegree ≤ 1 := by
      simpa [P] using Polynomial.natDegree_add_le Polynomial.X (Polynomial.C (r : ℝ))
    omega
  have hrP : 0 < r ∨ P.eval 0 = 0 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Or.inr (by simp [P])
    · exact Or.inl hr
  have ha : ∀ k, (0 < k ∨ 0 < r) →
      carlitzCoeff q (k + r) = P.eval (k : ℝ) / qInt q (k + r) := fun k hk ↦ by
    rw [carlitzCoeff_of_pos q (by omega)]
    simp [P]
  exact carlitz_symbolic_recurrence hq hq1 r P hrP (fun k ↦ carlitzCoeff q (k + r)) ha
    (extCarlitzBetaPoly q r) (isCarlitzTypeWith_extCarlitzBetaPoly hq1 r) hdeg

/-- Carlitz symbolic recurrence $(q \eta + 1)^n = \eta^n$ for all $n \ge 2$ when $q > 0$,
$q \neq 1$. -/
theorem carlitzEta_symbolic {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * carlitzEta q k = carlitzEta q n := by
  simpa using extCarlitzBeta_symbolic hq hq1 0 hn

/-- Carlitz symbolic recurrence $q (q \beta + 1)^n - \beta^n = \delta_{n, 1}$ for all $n \ge 1$
when $q > 0$, $q \neq 1$. -/
theorem carlitzBeta_symbolic {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    q * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * carlitzBeta q k -
      carlitzBeta q n = if n = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [↓reduceIte, Finset.sum_range_succ, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, pow_zero, pow_one, one_mul, carlitzBeta_zero,
      carlitzBeta_one hq1 (by linarith)]
    have h1q : 1 + q ≠ 0 := by linarith
    field_simp [h1q]; ring
  · have hsym := extCarlitzBeta_symbolic hq hq1 1 hn2
    simp only [pow_one, extCarlitzBeta_one hq1] at hsym
    simp [show n ≠ 1 by omega, sub_eq_zero.mpr hsym]

private theorem carlitzSeq_eval_sub_eval_one_congr (q : ℝ) {a b : ℕ → ℝ}
    (hab : ∀ k : ℕ, 1 ≤ k → a k = b k) (n : ℕ) (x : ℝ) :
    (carlitzSeq q a n).eval x - (carlitzSeq q a n).eval 1 =
      (carlitzSeq q b n).eval x - (carlitzSeq q b n).eval 1 := by
  have hev : ∀ (c : ℕ → ℝ),
      (carlitzSeq q c n).eval x - (carlitzSeq q c n).eval 1 =
        ((q - 1) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * c k * (x ^ k - 1) := fun c ↦ by
    rw [carlitzSeq_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, ← mul_sub,
      ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    ring
  rw [hev a, hev b]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  cases k with
  | zero => simp
  | succ k => rw [hab (k + 1) (Nat.succ_pos k)]

private theorem qPowerSum_eq_carlitzEtaPoly_aux {q : ℝ} (hq1 : q ≠ 1)
    (hqm : ∀ m : ℕ, 0 < m → qInt q m ≠ 0) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    qPowerSum q (n - 1) 1 N = ((carlitzEtaPoly q n).eval (q ^ N) - carlitzEta q n) / (n : ℝ) := by
  let b : ℕ → ℝ := fun k ↦ if k < 1 then 0 else (k : ℝ) / qInt q (k + 1 - 1)
  have hcongr : ∀ k : ℕ, 1 ≤ k → b k = carlitzCoeff q k := fun k hk ↦ by
    have hk0 : ¬ k < 1 := by omega
    dsimp only [b]
    simp only [hk0, ↓reduceIte, Nat.add_sub_cancel, carlitzCoeff_of_pos q hk]
  have h3 := qPowerSum_eq_carlitzSeq_falling_aux hq1 hqm (r := 1) (d := 1) le_rfl le_rfl hn N
  dsimp only at h3
  have hb_eq : (fun k : ℕ ↦ if k < 1 then 0 else
      (q - 1) ^ (((1 : ℕ) : ℤ) - 1) * (Nat.descFactorial k 1 : ℝ) / qInt q (k + 1 - 1)) = b :=
    funext fun k ↦ by dsimp only [b]; simp
  rw [hb_eq, Nat.sub_self, zero_mul, pow_zero, one_mul, Nat.descFactorial_one] at h3
  rw [h3, carlitzEta_def, carlitzEtaPoly_def,
    carlitzSeq_eval_sub_eval_one_congr q hcongr n (q ^ N)]

/-- Evaluation of $S_{n - 1, 1}(N)$ via Carlitz's $\eta$-polynomials for $q > 0$, $q \neq 1$, and
$n \ge 1$. -/
theorem qPowerSum_eq_carlitzEtaPoly {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 1 ≤ n)
    (N : ℕ) :
    qPowerSum q (n - 1) 1 N = ((carlitzEtaPoly q n).eval (q ^ N) - carlitzEta q n) / (n : ℝ) :=
  qPowerSum_eq_carlitzEtaPoly_aux hq1 (fun _ hm ↦ (qInt_pos_of_pos hq hm).ne') hn N

private theorem qPowerSum_eq_extCarlitzBetaPoly_aux {q : ℝ} (hq1 : q ≠ 1)
    (hqm : ∀ m : ℕ, 0 < m → qInt q m ≠ 0) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (n : ℝ) * qPowerSum q (n - 1) (r + 1) N + (q - 1) * (r : ℝ) * qPowerSum q n r N =
      q ^ (r * N) * (extCarlitzBetaPoly q r n).eval (q ^ N) - extCarlitzBeta q r n := by
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases r with
  | zero =>
    rw [zero_add, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_mul, pow_zero, one_mul,
      extCarlitzBetaPoly_zero, extCarlitzBeta_zero, qPowerSum_eq_carlitzEtaPoly_aux hq1 hqm hn N,
      mul_div_cancel₀ _ hn0]
  | succ r =>
    have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
    have hT := qPowerSum_eq_carlitzSeq_falling_aux hq1 hqm (r := r + 1) (d := 0) hr1
      (Nat.zero_le _) (Nat.zero_le n) N
    have hS := qPowerSum_eq_carlitzSeq_falling_aux hq1 hqm (r := r + 2) (d := 1)
      (by omega) (by omega) hn N
    dsimp only at hT hS
    let a : ℕ → ℝ := fun k ↦ (q - 1) ^ (-1 : ℤ) / qInt q (k + (r + 1))
    let b : ℕ → ℝ := fun k ↦ if k < 1 then 0 else (k : ℝ) / qInt q (k + (r + 1))
    have ha_eq : (fun k : ℕ ↦ if k < 0 then 0 else
        (q - 1) ^ (((0 : ℕ) : ℤ) - 1) * (Nat.descFactorial k 0 : ℝ) / qInt q (k + (r + 1) - 0)) =
      a := funext fun k ↦ by dsimp only [a]; simp
    have hb_eq : (fun k : ℕ ↦ if k < 1 then 0 else
        (q - 1) ^ (((1 : ℕ) : ℤ) - 1) * (Nat.descFactorial k 1 : ℝ) / qInt q (k + (r + 2) - 1)) =
      b := funext fun k ↦ by
      dsimp only [b]
      have hsub : k + (r + 2) - 1 = k + (r + 1) := by omega
      simp [hsub]
    rw [ha_eq, Nat.sub_zero, Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, div_one] at hT
    rw [hb_eq, show r + 2 - 1 = r + 1 by omega, Nat.descFactorial_one] at hS
    let U : ℕ → Polynomial ℝ := fun k ↦
      carlitzSeq q b k + Polynomial.C ((q - 1) * ((r + 1 : ℕ) : ℝ)) * carlitzSeq q a k
    have hU : IsCarlitzTypeWith q U (fun k ↦ b k + (q - 1) * ((r + 1 : ℕ) : ℝ) * a k) :=
      (isCarlitzTypeWith_carlitzSeq q b).add ((isCarlitzTypeWith_carlitzSeq q a).smul _)
    have hcoeff : ∀ k : ℕ,
        b k + (q - 1) * ((r + 1 : ℕ) : ℝ) * a k = carlitzCoeff q (k + (r + 1)) := fun k ↦ by
      have hne : qInt q (k + (r + 1)) ≠ 0 := hqm (k + (r + 1)) (by omega)
      rw [carlitzCoeff_of_pos q (by omega)]
      cases k with
      | zero =>
        dsimp only [a, b]
        simp only [Nat.lt_one_iff, ↓reduceIte, zpow_neg_one, zero_add]
        field_simp [hq, hne]
      | succ k =>
        have hnot : ¬ k + 1 < 1 := by omega
        dsimp only [a, b]
        simp only [hnot, ↓reduceIte, zpow_neg_one]
        field_simp [hq, hne]; push_cast; ring
    have hU_eq : U n = extCarlitzBetaPoly q (r + 1) n := by
      rw [hU n, extCarlitzBetaPoly_eq_carlitzSeq hq1 (r + 1) n]
      exact congrArg (fun f ↦ carlitzSeq q f n) (funext hcoeff)
    change (n : ℝ) * qPowerSum q (n - 1) (r + 2) N +
        (q - 1) * ((r + 1 : ℕ) : ℝ) * qPowerSum q n (r + 1) N = _
    rw [hS, mul_div_cancel₀ _ hn0, hT, ← hU_eq, extCarlitzBeta_def, ← hU_eq]
    dsimp only [U]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring

/-- Evaluation of $n S_{n - 1, r + 1}(N) + (q - 1) r S_{n, r}(N)$ in terms of the extended Carlitz
$q$-Bernoulli polynomials $\beta_n^{(r)}(X)$ for $q > 0$, $q \neq 1$, and $n \ge 1$. -/
theorem qPowerSum_eq_extCarlitzBetaPoly {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (N : ℕ) :
    (n : ℝ) * qPowerSum q (n - 1) (r + 1) N + (q - 1) * (r : ℝ) * qPowerSum q n r N =
      q ^ (r * N) * (extCarlitzBetaPoly q r n).eval (q ^ N) - extCarlitzBeta q r n :=
  qPowerSum_eq_extCarlitzBetaPoly_aux hq1 (fun _ hm ↦ (qInt_pos_of_pos hq hm).ne') r hn N

/-- Evaluation of $n S_{n - 1, r + 1}(N) + (q - 1) r S_{n, r}(N)$ in terms of the extended Carlitz
$q$-Bernoulli polynomials $\beta_n^{(r)}(X)$ for $|q| < 1$ and $n \ge 1$. -/
theorem qPowerSum_eq_extCarlitzBetaPoly_of_abs_lt_one {q : ℝ} (hq : |q| < 1) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (N : ℕ) :
    (n : ℝ) * qPowerSum q (n - 1) (r + 1) N + (q - 1) * (r : ℝ) * qPowerSum q n r N =
      q ^ (r * N) * (extCarlitzBetaPoly q r n).eval (q ^ N) - extCarlitzBeta q r n :=
  qPowerSum_eq_extCarlitzBetaPoly_aux (abs_lt.mp hq).2.ne
    (fun _ hm ↦ (qInt_pos_of_abs_lt_one hq hm).ne') r hn N

/-- Evaluation of $n S_{n - 1, 2}(N) + (q - 1) S_{n, 1}(N)$ in terms of Carlitz's
$q$-Bernoulli polynomials $\beta_n(X)$ for $q > 0$, $q \neq 1$, and $n \ge 1$. -/
theorem qPowerSum_eq_carlitzBetaPoly {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 1 ≤ n)
    (N : ℕ) :
    (n : ℝ) * qPowerSum q (n - 1) 2 N + (q - 1) * qPowerSum q n 1 N =
      q ^ N * (carlitzBetaPoly q n).eval (q ^ N) - carlitzBeta q n := by
  have h := qPowerSum_eq_extCarlitzBetaPoly hq hq1 1 hn N
  rw [extCarlitzBetaPoly_one hq1, extCarlitzBeta_one hq1, Nat.cast_one, mul_one, one_mul] at h
  exact h

end CarlitzBernoulli

section Witnesses

/-- Concrete evaluation $\beta_1 = -1 / 3$ at $q = 2$. -/
theorem carlitzBeta_two_one : carlitzBeta (2 : ℝ) 1 = -(1 / 3) := by
  rw [carlitzBeta_one (by norm_num) (by norm_num)]; norm_num

/-- Concrete evaluation $\beta_2 = 2 / 21$ at $q = 2$. -/
theorem carlitzBeta_two_two : carlitzBeta (2 : ℝ) 2 = 2 / 21 := by
  have hsym := carlitzBeta_symbolic (q := (2 : ℝ)) (by norm_num) (by norm_num) (n := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsym
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, one_mul, carlitzBeta_zero, carlitzBeta_two_one,
    show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hsym
  linarith

/-- Concrete evaluation $\beta_1^{(2)} = -5 / 21$ at $q = 2$. -/
theorem extCarlitzBeta_two_two_one : extCarlitzBeta (2 : ℝ) 2 1 = -(5 / 21) := by
  rw [extCarlitzBeta_succ (by norm_num), extCarlitzBeta_one (by norm_num),
    extCarlitzBeta_one (by norm_num), carlitzBeta_two_one, carlitzBeta_two_two]
  norm_num

/-- Non-degenerate intended-domain verification of the $q$-power sum identity at $q = 2$,
$r = 2$, $n = 2$, $N = 3$. -/
theorem qPowerSum_extCarlitzBetaPoly_witness :
    qPowerSum (2 : ℝ) 1 3 3 = 200 ∧
      qPowerSum (2 : ℝ) 2 2 3 = 148 ∧
      (2 : ℝ) ^ (2 * 3) * (extCarlitzBetaPoly (2 : ℝ) 2 2).eval ((2 : ℝ) ^ 3) -
        extCarlitzBeta (2 : ℝ) 2 2 = 696 := by
  have h1 : qPowerSum (2 : ℝ) 1 3 3 = 200 := by
    rw [qPowerSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [qInt_def, Finset.sum_range_succ]; norm_num
  have h2 : qPowerSum (2 : ℝ) 2 2 3 = 148 := by
    rw [qPowerSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [qInt_def, Finset.sum_range_succ]; norm_num
  have h3 := qPowerSum_eq_extCarlitzBetaPoly (q := (2 : ℝ)) (by norm_num) (by norm_num) 2
    (n := 2) (by decide) 3
  rw [h1, h2] at h3
  have h3' : (2 : ℝ) ^ (2 * 3) * (extCarlitzBetaPoly (2 : ℝ) 2 2).eval ((2 : ℝ) ^ 3) -
      extCarlitzBeta (2 : ℝ) 2 2 = 696 := by
    rw [← h3]; norm_num
  exact ⟨h1, h2, h3'⟩

end Witnesses

end Papers.arxiv_2501_02499
