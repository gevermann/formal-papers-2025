module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PaperLib.Analysis.QCalculus.QExponential

/-!
# Analytic $u$-Deformed $q$-Exponentials and Iterated Jackson $q$-Derivatives

This module formalizes Section 1 of Ronald Orozco López, *Deformed Bivariate $q$-Appell
Polynomials* (`arXiv:2505.22500v1`):

1. **Combinatorial $\binom{n}{2}$ Identities**: addition and subtraction formulas for
   $\binom{n + k}{2}$ and $\binom{n - k}{2}$.
2. **Analytic $u$-Deformed $q$-Exponential (`deformedQExp`)**: the series
   $\mathrm{e}_q(z, u) = \sum_{n=0}^\infty u^{\binom{n}{2}} \frac{z^n}{[n]_q!}$, its specializations
   at $u = 0$ ($1 + z$), $u = 1$ ($e_q(z)$), and $u = q$ ($E_q(z)$), Exton's $q$-exponential
   $\mathcal{E}_q(z) = \mathrm{e}_q(z, q^{1/2})$, the Rogers--Ramanujan function $\mathcal{R}_q(z)$,
   and absolute convergence bounds (including entire convergence for $\lVert u \rVert < 1$).
3. **Jackson $q$-Derivatives and $q$-Leibniz Rule**: chain rules for `QCalculus.qDeriv`, both the
   evaluated-derivative and composite-argument forms of the iterated Jackson $q$-Leibniz rule, and
   first and $k$-th iterated Jackson $q$-derivatives
   $D_{q, z}^k \mathrm{e}_q(x z, u) = u^{\binom{k}{2}} x^k \mathrm{e}_q(u^k x z, u)$.

## Main declarations

* `Papers.«arxiv-2505.22500».choose_add_two`,
  `Papers.«arxiv-2505.22500».choose_two_add_choose_two_sub`,
  `Papers.«arxiv-2505.22500».choose_sub_two`.
* `Papers.«arxiv-2505.22500».deformedQExp`, `Papers.«arxiv-2505.22500».extonQExp`,
  `Papers.«arxiv-2505.22500».deformedQExp_exton`, `Papers.«arxiv-2505.22500».rogersRamanujanFun`,
  `Papers.«arxiv-2505.22500».summable_norm_deformedQExp_term`,
  `Papers.«arxiv-2505.22500».summable_deformedQExp_term`,
  `Papers.«arxiv-2505.22500».summable_deformedQExp_term_of_norm_le_q`,
  `Papers.«arxiv-2505.22500».summable_deformedQExp_term_of_norm_lt_one`,
  `Papers.«arxiv-2505.22500».summable_extonQExp_term`.
* `Papers.«arxiv-2505.22500».qDeriv_const_mul_all`,
  `Papers.«arxiv-2505.22500».iterated_qDeriv_mul`,
  `Papers.«arxiv-2505.22500».iterated_qDeriv_leibniz`,
  `Papers.«arxiv-2505.22500».qDeriv_deformedQExp_mul`,
  `Papers.«arxiv-2505.22500».iterated_qDeriv_deformedQExp_mul`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 1):
  - Eq. (`\label{eqn_dqexp}`) and specializations (lines 71--93): `deformedQExp`,
    `deformedQExp_zero_param`, `deformedQExp_one_param`, `deformedQExp_self_param`,
    `extonQExp`, `deformedQExp_exton`, `summable_extonQExp_term`, `rogersRamanujanFun`,
    `deformedQExp_rogersRamanujan`.
  - Eq. (`\label{eqn_leibniz}`) (lines 94--100): `iterated_qDeriv_mul`, `iterated_qDeriv_leibniz`.
  - Binomial identities (lines 144--148): `choose_add_two`, `choose_sub_two`,
    `choose_two_add_choose_two_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

/-! ### Combinatorial identities for $\binom{n}{2}$ -/

/-- Addition identity $\binom{n + k}{2} = \binom{n}{2} + \binom{k}{2} + n k$. -/
theorem choose_add_two (n k : ℕ) :
    (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (n + k) 1, Nat.choose_succ_succ' k 1, ih]
    simp only [Nat.choose_one_right]
    ring

/-- Complementary binomial identity $\binom{k}{2} + \binom{n - k}{2} + k (n - k) = \binom{n}{2}$
for $k \le n$. -/
theorem choose_two_add_choose_two_sub {n k : ℕ} (hkn : k ≤ n) :
    k.choose 2 + (n - k).choose 2 + k * (n - k) = n.choose 2 := by
  have h := choose_add_two k (n - k)
  rw [Nat.add_sub_cancel' hkn] at h
  exact h.symm

private lemma two_mul_choose_two_int (k : ℕ) :
    2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    push_cast
    linarith

/-- Subtraction identity $\binom{n - k}{2} = \binom{n}{2} + \binom{k}{2} + k (1 - n)$ in
$\mathbb{Z}$ for $k \le n$. -/
theorem choose_sub_two {n k : ℕ} (hkn : k ≤ n) :
    ((n - k).choose 2 : ℤ) = (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  have h1 := choose_two_add_choose_two_sub hkn
  have h2z := two_mul_choose_two_int k
  have h1z : (k.choose 2 : ℤ) + ((n - k).choose 2 : ℤ) + (k : ℤ) * ((n : ℤ) - (k : ℤ)) =
      (n.choose 2 : ℤ) := by
    zify [hkn] at h1
    exact h1
  linarith

/-! ### Analytic $u$-deformed $q$-exponential function $\mathrm{e}_q(z, u)$ -/

section DeformedQExp

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $u$-deformed $q$-exponential function
$\mathrm{e}_q(z, u) = \sum_{n=0}^\infty u^{\binom{n}{2}} \frac{z^n}{[n]_q!}$. At $u = 0$, the terms
for $n \ge 2$ vanish since $\binom{n}{2} \ge 1$, yielding $\mathrm{e}_q(z, 0) = 1 + z$. -/
noncomputable def deformedQExp (q z u : 𝕜) : 𝕜 :=
  ∑' n : ℕ, u ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n

/-- Defining infinite-series unfolding of `deformedQExp`. -/
theorem deformedQExp_def (q z u : 𝕜) :
    deformedQExp q z u = ∑' n : ℕ, u ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n := rfl

/-- At $z = 0$, $\mathrm{e}_q(0, u) = 1$. -/
@[simp, grind =]
theorem deformedQExp_zero_arg (q u : 𝕜) : deformedQExp q 0 u = 1 := by
  rw [deformedQExp_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero, zero_div]

/-- At $u = 0$, $\mathrm{e}_q(z, 0) = 1 + z$. -/
@[simp, grind =]
theorem deformedQExp_zero_param (q z : 𝕜) : deformedQExp q z 0 = 1 + z := by
  rw [deformedQExp_def, tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by decide)]
    simp
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : 0 < n.choose 2 := Nat.choose_pos (by omega)
    rw [zero_pow hpos.ne', zero_mul, zero_div]

/-- At $u = 1$, $\mathrm{e}_q(z, 1) = e_q(z)$ (`QCalculus.littleQExp q z`). -/
@[simp, grind =]
theorem deformedQExp_one_param (q z : 𝕜) : deformedQExp q z 1 = QCalculus.littleQExp q z := by
  rw [deformedQExp_def, QCalculus.littleQExp_def]
  exact tsum_congr fun n ↦ by rw [one_pow, one_mul]

/-- At $u = q$, $\mathrm{e}_q(z, q) = E_q(z)$ (`QCalculus.bigQExp q z`). -/
@[simp, grind =]
theorem deformedQExp_self_param (q z : 𝕜) : deformedQExp q z q = QCalculus.bigQExp q z := rfl

/-- The Rogers--Ramanujan function
$\mathcal{R}_q(z) = \sum_{n=0}^\infty q^{n^2} \frac{z^n}{[n]_q!}$. -/
noncomputable def rogersRamanujanFun (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n ^ 2) * z ^ n / QAnalogue.qFactorial q n

/-- Unfolding formula for `rogersRamanujanFun`. -/
theorem rogersRamanujanFun_def (q z : 𝕜) :
    rogersRamanujanFun q z = ∑' n : ℕ, q ^ (n ^ 2) * z ^ n / QAnalogue.qFactorial q n := rfl

/-- Specialization $\mathrm{e}_q(q z, q^2) = \mathcal{R}_q(z)$. -/
theorem deformedQExp_rogersRamanujan (q z : 𝕜) :
    deformedQExp q (q * z) (q ^ 2) = rogersRamanujanFun q z := by
  rw [deformedQExp_def, rogersRamanujanFun_def]
  refine tsum_congr fun n ↦ ?_
  have hexp : 2 * n.choose 2 + n = n ^ 2 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
      linarith [ih]
  rw [mul_pow q z n, ← pow_mul, ← mul_assoc, ← pow_add, hexp]

section Summability

variable [CompleteSpace 𝕜]

/-- Absolute summability of the series for `deformedQExp q z u` when $\lVert q \rVert < 1$,
$\lVert u \rVert \le 1$, and $\lVert (1 - q) z \rVert < 1$. -/
theorem summable_norm_deformedQExp_term {q z u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hz : ‖(1 - q) * z‖ < 1) :
    Summable fun n : ℕ ↦ ‖u ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (QCalculus.summable_norm_littleQExp_term hq hz)
  rw [norm_div, norm_mul, norm_pow, norm_div]
  have hu_pow : ‖u‖ ^ n.choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  calc
    ‖u‖ ^ n.choose 2 * ‖z ^ n‖ / ‖QAnalogue.qFactorial q n‖
        ≤ 1 * ‖z ^ n‖ / ‖QAnalogue.qFactorial q n‖ := by gcongr
    _ = ‖z ^ n‖ / ‖QAnalogue.qFactorial q n‖ := by rw [one_mul]

/-- Summability of `deformedQExp q z u` when $\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and
$\lVert (1 - q) z \rVert < 1$. -/
theorem summable_deformedQExp_term {q z u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hz : ‖(1 - q) * z‖ < 1) :
    Summable fun n : ℕ ↦ u ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n :=
  (summable_norm_deformedQExp_term hq hu hz).of_norm

/-- Summability of `deformedQExp q z u` for all $z \in \mathbb{k}$ when $\lVert q \rVert < 1$ and
$\lVert u \rVert \le \lVert q \rVert$. -/
theorem summable_deformedQExp_term_of_norm_le_q {q u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ ‖q‖)
    (z : 𝕜) :
    Summable fun n : ℕ ↦ u ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (QCalculus.summable_norm_bigQExp_term hq z)).of_norm
  simp only [norm_div, norm_mul, norm_pow]
  have hu_pow : ‖u‖ ^ n.choose 2 ≤ ‖q‖ ^ n.choose 2 :=
    pow_le_pow_left₀ (norm_nonneg u) hu _
  gcongr

omit [CompleteSpace 𝕜] in
private lemma pow_div_le_norm_qFactorial {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ((1 - ‖q‖) / ‖1 - q‖) ^ n ≤ ‖QAnalogue.qFactorial q n‖ := by
  have h1q_pos : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq)
  induction n with
  | zero => simp
  | succ m ih =>
    rw [QAnalogue.qFactorial_succ, norm_mul, pow_succ]
    have hstep : (1 - ‖q‖) / ‖1 - q‖ ≤ ‖QAnalogue.qInt q (m + 1)‖ := by
      rw [div_le_iff₀ h1q_pos, mul_comm, ← norm_mul, QAnalogue.one_sub_mul_qInt]
      have htri : (1 : ℝ) ≤ ‖1 - q ^ (m + 1)‖ + ‖q ^ (m + 1)‖ := by
        simpa using norm_add_le (1 - q ^ (m + 1)) (q ^ (m + 1))
      have hpow : ‖q ^ (m + 1)‖ ≤ ‖q‖ := by
        rw [norm_pow]
        simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos m)
      linarith
    have hpos : 0 ≤ (1 - ‖q‖) / ‖1 - q‖ := div_nonneg (by linarith) h1q_pos.le
    exact mul_le_mul ih hstep hpos (norm_nonneg _)

/-- Entire summability of `deformedQExp q z u` for all $z \in \mathbb{k}$ whenever
$\lVert q \rVert < 1$ and $\lVert u \rVert < 1$. -/
theorem summable_deformedQExp_term_of_norm_lt_one {q u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1)
    (z : 𝕜) :
    Summable fun n : ℕ ↦ u ^ (n.choose 2) * z ^ n / QAnalogue.qFactorial q n := by
  by_cases hu0 : u = 0
  · subst hu0
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : 0 < n.choose 2 := Nat.choose_pos (by omega)
    rw [zero_pow hpos.ne', zero_mul, zero_div]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have h1q_pos : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hq; exact lt_irrefl 1 hq)
    have hq_sub : 0 < 1 - ‖q‖ := by linarith
    have hd_pos : 0 < (1 - ‖q‖) / ‖1 - q‖ := div_pos hq_sub h1q_pos
    let C : ℝ := (‖z‖ + 1) / ((1 - ‖q‖) / ‖1 - q‖)
    have hC_pos : 0 < C := div_pos (by linarith [norm_nonneg z]) hd_pos
    let b : ℕ → ℝ := fun n ↦ ‖u‖ ^ n.choose 2 * C ^ n
    have hb_pos : ∀ n, 0 < b n := fun n ↦ by positivity
    have hb_sum : Summable b := by
      refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
        (Filter.Eventually.of_forall fun n ↦ (hb_pos n).ne') ?_
      have hrat : (fun n : ℕ ↦ ‖b (n + 1)‖ / ‖b n‖) = fun n : ℕ ↦ C * ‖u‖ ^ n := by
        funext n
        rw [Real.norm_of_nonneg (hb_pos _).le, Real.norm_of_nonneg (hb_pos _).le]
        dsimp only [b]
        have hch : (n + 1).choose 2 = n.choose 2 + n := by
          rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
        rw [hch, pow_add, pow_succ]
        have hbn : ‖u‖ ^ n.choose 2 ≠ 0 := (pow_pos hu_pos _).ne'
        have hCn : C ^ n ≠ 0 := (pow_pos hC_pos _).ne'
        field_simp [hbn, hCn]
      rw [hrat, show (0 : ℝ) = C * 0 by ring]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hu_pos.le hu).const_mul C
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hb_sum).of_norm
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    dsimp only [b, C]
    rw [div_pow]
    have hqf_le := pow_div_le_norm_qFactorial hq n
    have hqf_pos : 0 < ((1 - ‖q‖) / ‖1 - q‖) ^ n := pow_pos hd_pos n
    have hzn : ‖z‖ ^ n ≤ (‖z‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg z) (by linarith) n
    calc
      ‖u‖ ^ n.choose 2 * ‖z‖ ^ n / ‖QAnalogue.qFactorial q n‖
          ≤ ‖u‖ ^ n.choose 2 * (‖z‖ + 1) ^ n / ((1 - ‖q‖) / ‖1 - q‖) ^ n := by
            gcongr
      _ = ‖u‖ ^ n.choose 2 * ((‖z‖ + 1) ^ n / ((1 - ‖q‖) / ‖1 - q‖) ^ n) := mul_div_assoc _ _ _

end Summability

end DeformedQExp

/-! ### Exton's $q$-exponential function over $\mathbb{C}$ -/

section ExtonQExp

/-- Exton's $q$-exponential function
$\mathcal{E}_q(z) = \sum_{n=0}^\infty q^{\frac{1}{2}\binom{n}{2}} \frac{z^n}{[n]_q!}$ over
$\mathbb{C}$. -/
noncomputable def extonQExp (q z : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ ((1 / 2 : ℂ) * (n.choose 2 : ℂ)) * z ^ n / QAnalogue.qFactorial q n

/-- Unfolding formula for `extonQExp`. -/
theorem extonQExp_def (q z : ℂ) :
    extonQExp q z =
      ∑' n : ℕ, q ^ ((1 / 2 : ℂ) * (n.choose 2 : ℂ)) * z ^ n / QAnalogue.qFactorial q n := rfl

private lemma cpow_half_pow_choose_two (q : ℂ) (n : ℕ) :
    (q ^ (1 / 2 : ℂ)) ^ n.choose 2 = q ^ ((1 / 2 : ℂ) * (n.choose 2 : ℂ)) := by
  by_cases hq : q = 0
  · subst hq
    rcases n with _ | _ | m
    · simp
    · simp
    · have hpos : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
      have hne : (1 / 2 : ℂ) * ((m + 2).choose 2 : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hpos.ne')
      rw [Complex.zero_cpow (by norm_num), zero_pow hpos.ne', Complex.zero_cpow hne]
  · rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hq, ← Complex.exp_nat_mul]
    congr 1
    ring

/-- Specialization $\mathrm{e}_q(z, \sqrt{q}) = \mathcal{E}_q(z)$ over $\mathbb{C}$ using the
principal square root $q^{1/2}$. -/
theorem deformedQExp_exton (q z : ℂ) :
    deformedQExp q z (q ^ (1 / 2 : ℂ)) = extonQExp q z := by
  rw [deformedQExp_def, extonQExp_def]
  exact tsum_congr fun n ↦ by rw [cpow_half_pow_choose_two]

/-- Entire summability of the series for `extonQExp q z` for $\lVert q \rVert < 1$ and all
$z \in \mathbb{C}$. -/
theorem summable_extonQExp_term {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦
      q ^ ((1 / 2 : ℂ) * (n.choose 2 : ℂ)) * z ^ n / QAnalogue.qFactorial q n := by
  have hu : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
    by_cases hq0 : q = 0
    · subst hq0; rw [Complex.zero_cpow (by norm_num), norm_zero]; exact zero_lt_one
    · rw [Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp]
      have hre : (Complex.log q * (1 / 2 : ℂ)).re = Real.log ‖q‖ / 2 := by
        rw [Complex.mul_re, Complex.log_re]
        norm_num
        ring
      rw [hre, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hq0) hq) two_pos
  exact (summable_deformedQExp_term_of_norm_lt_one hq hu z).congr fun n ↦ by
    rw [cpow_half_pow_choose_two]

end ExtonQExp

/-! ### Jackson $q$-derivatives and $q$-Leibniz rule -/

section AnalyticQDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Unrestricted scalar linearity of `QCalculus.qDeriv` at every point $x \in \mathbb{k}$
(including $x = 0$). -/
theorem qDeriv_const_mul_all (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ c * f t) x = c * QCalculus.qDeriv q f x := by
  by_cases hx : x = 0
  · subst hx
    rw [QCalculus.qDeriv_zero, QCalculus.qDeriv_zero, deriv_const_mul_field]
  · exact QCalculus.qDeriv_const_mul q c f hx

/-- Chain rule for `QCalculus.qDeriv` away from zero:
$D_q(t \mapsto f(a t))(x) = a (D_q f)(a x)$ for $x \ne 0$. -/
theorem qDeriv_comp_mul_left (q a : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ f (a * t)) x = a * QCalculus.qDeriv q f (a * x) := by
  by_cases ha : a = 0
  · subst ha
    simp [QCalculus.qDeriv_const]
  · by_cases hq1 : q = 1
    · subst hq1
      simp [QCalculus.qDeriv_of_ne_zero hx, QCalculus.qDeriv_of_ne_zero (mul_ne_zero ha hx)]
    · rw [QCalculus.qDeriv_of_ne_zero hx, QCalculus.qDeriv_of_ne_zero (mul_ne_zero ha hx),
        show a * (q * x) = q * (a * x) by ring]
      field_simp [hx, ha, sub_ne_zero.mpr (Ne.symm hq1)]

/-- Iterated chain rule for `QCalculus.qDeriv` away from zero:
$D_q^m(t \mapsto f(a t))(x) = a^m (D_q^m f)(a x)$ when $q^j x \ne 0$ for $j < m$. -/
theorem iterated_qDeriv_comp_mul_left (q a : 𝕜) (f : 𝕜 → 𝕜) (m : ℕ)
    {x : 𝕜} (hx : ∀ j < m, q ^ j * x ≠ 0) :
    (fun g : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q g)^[m] (fun t ↦ f (a * t)) x =
      a ^ m * (fun g : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q g)^[m] f (a * x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hx0 : x ≠ 0 := by simpa using hx 0 (Nat.zero_lt_succ m)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases hq0 : q = 0
    · subst hq0
      rcases m with _ | m'
      · simpa using qDeriv_comp_mul_left 0 a f hx0
      · exfalso
        exact hx 1 (Nat.succ_lt_succ (Nat.zero_lt_succ m')) (by simp)
    · have ih_pt : ∀ y : 𝕜, y ≠ 0 →
          (fun g : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q g)^[m] (fun t ↦ f (a * t)) y =
            a ^ m * (fun g : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q g)^[m] f (a * y) :=
        fun y hy ↦ ih fun j _ ↦ mul_ne_zero (pow_ne_zero j hq0) hy
      rw [QCalculus.qDeriv_of_ne_zero hx0, ih_pt x hx0,
        ih_pt (q * x) (mul_ne_zero hq0 hx0)]
      by_cases ha : a = 0
      · subst ha
        rcases m with _ | m' <;> simp
      · rw [QCalculus.qDeriv_of_ne_zero (mul_ne_zero ha hx0),
          show a * (q * x) = q * (a * x) by ring, pow_succ]
        by_cases hq1 : q = 1
        · subst hq1; simp
        · field_simp [hx0, ha, sub_ne_zero.mpr (Ne.symm hq1)]

/-- Evaluated-derivative Jackson $q$-Leibniz rule away from zero:
$D_q^n(f \cdot g)(x) = \sum_{k=0}^n \binom{n}{k}_q (D_q^k f)(x) (D_q^{n-k} g)(q^k x)$ for
$q \ne 0$ and $x \ne 0$. -/
theorem iterated_qDeriv_mul {q : 𝕜} (hq0 : q ≠ 0) (f g : 𝕜 → 𝕜) (n : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    (fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k *
          (fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h)^[k] f x *
          (fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h)^[n - k] g (q ^ k * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let D := fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h
    have hqx : q * x ≠ 0 := mul_ne_zero hq0 hx
    have hDq : D (D^[n] (fun t ↦ f t * g t)) x =
        D (fun t ↦ ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * D^[k] f t * D^[n - k] g (q ^ k * t)) x := by
      dsimp only [D]
      rw [QCalculus.qDeriv_of_ne_zero (f := D^[n] (fun t ↦ f t * g t)) hx,
        QCalculus.qDeriv_of_ne_zero hx, ih hx, ih hqx]
    change D (D^[n] (fun t ↦ f t * g t)) x = _
    rw [hDq]
    dsimp only [D]
    rw [QCalculus.qDeriv_fun_sum _ q _ hx]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        D (fun t ↦ QAnalogue.qBinom q n k * D^[k] f t * D^[n - k] g (q ^ k * t)) x =
          QAnalogue.qBinom q n k *
            (D^[k + 1] f x * D^[n - k] g (q ^ (k + 1) * x) +
              q ^ k * D^[k] f x * D^[n - k + 1] g (q ^ k * x)) := by
      intro k _
      have hmul : (fun t ↦ QAnalogue.qBinom q n k * D^[k] f t * D^[n - k] g (q ^ k * t)) =
          fun t ↦ QAnalogue.qBinom q n k * (D^[k] f t * D^[n - k] g (q ^ k * t)) := by
        funext t; ring
      dsimp only [D]
      rw [hmul, QCalculus.qDeriv_const_mul q _ _ hx,
        QCalculus.qDeriv_mul' q (D^[k] f) (fun t ↦ D^[n - k] g (q ^ k * t)) hx,
        qDeriv_comp_mul_left q (q ^ k) (D^[n - k] g) hx]
      have hf1 : QCalculus.qDeriv q (D^[k] f) x = D^[k + 1] f x :=
        congrFun (Function.iterate_succ_apply' D k f).symm x
      have hg1 : QCalculus.qDeriv q (D^[n - k] g) (q ^ k * x) = D^[n - k + 1] g (q ^ k * x) :=
        congrFun (Function.iterate_succ_apply' D (n - k) g).symm (q ^ k * x)
      rw [hf1, hg1, show q ^ k * (q * x) = q ^ (k + 1) * x by rw [pow_succ]; ring]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k *
            (D^[k + 1] f x * D^[n - k] g (q ^ (k + 1) * x) +
              q ^ k * D^[k] f x * D^[n - k + 1] g (q ^ k * x))) =
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * D^[k + 1] f x * D^[n - k] g (q ^ (k + 1) * x)) +
        ∑ k ∈ Finset.range (n + 1),
          q ^ k * QAnalogue.qBinom q n k * D^[k] f x * D^[n - k + 1] g (q ^ k * x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    change _ = ∑ j ∈ Finset.range (n + 1 + 1),
      QAnalogue.qBinom q (n + 1) j * D^[j] f x * D^[n + 1 - j] g (q ^ j * x)
    rw [Finset.sum_range_succ
      (fun j ↦ QAnalogue.qBinom q (n + 1) j * D^[j] f x * D^[n + 1 - j] g (q ^ j * x)) (n + 1)]
    rw [Finset.sum_range_succ'
      (fun j ↦ QAnalogue.qBinom q (n + 1) j * D^[j] f x * D^[n + 1 - j] g (q ^ j * x)) n]
    rw [Finset.sum_range_succ (fun k ↦
      QAnalogue.qBinom q n k * D^[k + 1] f x * D^[n - k] g (q ^ (k + 1) * x)) n]
    rw [Finset.sum_range_succ' (fun k ↦
      q ^ k * QAnalogue.qBinom q n k * D^[k] f x * D^[n - k + 1] g (q ^ k * x)) n]
    simp only [QAnalogue.qBinom_self, one_mul, Nat.sub_self, pow_zero, QAnalogue.qBinom_zero_right,
      Nat.sub_zero]
    have hmid :
        (∑ k ∈ Finset.range n,
          QAnalogue.qBinom q n k * D^[k + 1] f x * D^[n - k] g (q ^ (k + 1) * x)) +
        (∑ k ∈ Finset.range n,
          q ^ (k + 1) * QAnalogue.qBinom q n (k + 1) * D^[k + 1] f x *
            D^[n - (k + 1) + 1] g (q ^ (k + 1) * x)) =
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q (n + 1) (k + 1) * D^[k + 1] f x *
            D^[n + 1 - (k + 1)] g (q ^ (k + 1) * x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub1 : n - (k + 1) + 1 = n - k := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub1, hsub2, QAnalogue.qBinom_succ_succ]
      ring
    linear_combination hmid

/-- Composite-argument Jackson $q$-Leibniz rule:
$D_q^n(f \cdot g)(x) = \sum_{k=0}^n q^{k(k-n)} \binom{n}{k}_q (D_q^k f)(x)
D_q^{n-k}(t \mapsto g(q^k t))(x)$ for $q \ne 0$ and $x \ne 0$. -/
theorem iterated_qDeriv_leibniz {q : 𝕜} (hq0 : q ≠ 0) (f g : 𝕜 → 𝕜) (n : ℕ) {x : 𝕜}
    (hx : x ≠ 0) :
    (fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k *
          (fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h)^[k] f x *
          (fun h : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q h)^[n - k] (fun t ↦ g (q ^ k * t)) x := by
  rw [iterated_qDeriv_mul hq0 f g n hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterated_qDeriv_comp_mul_left q (q ^ k) g (n - k)
    (fun j _ ↦ mul_ne_zero (pow_ne_zero j hq0) hx), ← pow_mul]
  have hcancel : (q ^ (k * (n - k)))⁻¹ * q ^ (k * (n - k)) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ hq0)
  calc
    QAnalogue.qBinom q n k * (fun h ↦ QCalculus.qDeriv q h)^[k] f x *
        (fun h ↦ QCalculus.qDeriv q h)^[n - k] g (q ^ k * x)
        = ((q ^ (k * (n - k)))⁻¹ * q ^ (k * (n - k))) *
            (QAnalogue.qBinom q n k * (fun h ↦ QCalculus.qDeriv q h)^[k] f x *
              (fun h ↦ QCalculus.qDeriv q h)^[n - k] g (q ^ k * x)) := by
          rw [hcancel, one_mul]
    _ = (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k *
          (fun h ↦ QCalculus.qDeriv q h)^[k] f x *
          (q ^ (k * (n - k)) * (fun h ↦ QCalculus.qDeriv q h)^[n - k] g (q ^ k * x)) := by
        ring

section CompleteAnalytic

variable [CompleteSpace 𝕜]

private lemma hasDerivAt_deformedQExp_mul_zero {q x u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) :
    HasDerivAt (fun z : 𝕜 ↦ deformedQExp q (x * z) u) x 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  by_cases hx0 : x = 0
  · subst hx0
    simpa [deformedQExp_zero_arg] using hasDerivAt_const (0 : 𝕜) (1 : 𝕜)
  · obtain ⟨w, hw⟩ := NormedField.exists_one_lt_norm 𝕜
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    let z₀ : 𝕜 := ((1 - q) * x * w)⁻¹
    have hz0_ne : z₀ ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero h1q hx0) hw_ne)
    let R : ℝ := ‖z₀‖
    have hR : 0 < R := norm_pos_iff.mpr hz0_ne
    have hz0_lt : ‖(1 - q) * (x * z₀)‖ < 1 := by
      have heq : (1 - q) * (x * z₀) = w⁻¹ := by
        dsimp only [z₀]
        field_simp [h1q, hx0, hw_ne]
      rw [heq, norm_inv]
      exact inv_lt_one_of_one_lt₀ hw
    let c : ℕ → 𝕜 := fun n ↦ u ^ (n.choose 2) * x ^ n / QAnalogue.qFactorial q n
    have hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n := by
      refine (summable_norm_deformedQExp_term hq hu hz0_lt).congr fun n ↦ ?_
      dsimp only [c, R]
      rw [mul_pow x z₀ n, ← mul_assoc, norm_div, norm_mul, norm_pow, norm_div,
        div_mul_eq_mul_div]
    have hs_shift : Summable fun m : ℕ ↦ ‖c (m + 2)‖ * R ^ m := by
      refine (((summable_nat_add_iff 2).mpr hs).div_const (R ^ 2)).congr fun m ↦ ?_
      rw [pow_add R m 2, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
    let M : ℝ := ∑' m : ℕ, ‖c (m + 2)‖ * R ^ m
    have hM : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
    have hf0 : deformedQExp q (x * 0) u = 1 := by simp
    have hc1 : c 1 = x := by simp [c]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (lt_min hR (by positivity : 0 < ε / (M + 1)))]
      with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzR : ‖z‖ ≤ R := (hz.trans_le (min_le_left _ _)).le
    have hzε : M * ‖z‖ ≤ ε := by
      have hlt := (lt_div_iff₀ (show (0 : ℝ) < M + 1 by linarith)).mp
        (hz.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg z]
    have hsz_norm : Summable fun n : ℕ ↦ ‖c n * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR n) (norm_nonneg _)
    have hsz : Summable fun n : ℕ ↦ c n * z ^ n := hsz_norm.of_norm
    have hsz1 : Summable fun n : ℕ ↦ c (n + 1) * z ^ (n + 1) := (summable_nat_add_iff 1).mpr hsz
    have htail_norm : Summable fun m : ℕ ↦ ‖c (m + 2) * z ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hs_shift
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR m) (norm_nonneg _)
    have hfz : deformedQExp q (x * z) u = ∑' n : ℕ, c n * z ^ n := by
      rw [deformedQExp_def]
      refine tsum_congr fun n ↦ ?_
      dsimp only [c]
      rw [mul_pow x z n, ← mul_assoc, div_mul_eq_mul_div]
    simp only [zero_add, smul_eq_mul, hf0, hfz]
    rw [hsz.tsum_eq_zero_add, hsz1.tsum_eq_zero_add]
    have hc0 : c 0 = 1 := by simp [c]
    simp only [pow_zero, mul_one, zero_add, pow_one, hc0, hc1]
    have hsub : 1 + (x * z + ∑' m : ℕ, c (m + 2) * z ^ (m + 2)) - 1 - z * x =
        z ^ 2 * ∑' m : ℕ, c (m + 2) * z ^ m := by
      rw [← tsum_mul_left]
      have hcongr : (∑' m : ℕ, c (m + 2) * z ^ (m + 2)) =
          ∑' m : ℕ, z ^ 2 * (c (m + 2) * z ^ m) :=
        tsum_congr fun m ↦ by rw [pow_add z m 2]; ring
      rw [hcongr]; ring
    rw [hsub, norm_mul, norm_pow]
    calc
      ‖z‖ ^ 2 * ‖∑' m : ℕ, c (m + 2) * z ^ m‖
          ≤ ‖z‖ ^ 2 * ∑' m : ℕ, ‖c (m + 2) * z ^ m‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm) (sq_nonneg ‖z‖)
      _ ≤ ‖z‖ ^ 2 * M := by
            refine mul_le_mul_of_nonneg_left (htail_norm.tsum_le_tsum (fun m ↦ ?_) hs_shift)
              (sq_nonneg ‖z‖)
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR m)
              (norm_nonneg _)
      _ = (M * ‖z‖) * ‖z‖ := by ring
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hzε (norm_nonneg z)

/-- Jackson $q$-derivative identity $D_{q, z} \mathrm{e}_q(x z, u) = x \mathrm{e}_q(u x z, u)$
for $\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and $\lVert (1 - q) x z \rVert < 1$ (valid at
$z = 0$ as well as $z \ne 0$). -/
theorem qDeriv_deformedQExp_mul {q x z u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hxz : ‖(1 - q) * (x * z)‖ < 1) :
    QCalculus.qDeriv q (fun t ↦ deformedQExp q (x * t) u) z =
      x * deformedQExp q (u * x * z) u := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [QCalculus.qDeriv_zero, (hasDerivAt_deformedQExp_mul_zero hq hu).deriv,
      mul_zero, deformedQExp_zero_arg, mul_one]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hqxz : ‖(1 - q) * (x * (q * z))‖ < 1 := by
      rw [show (1 - q) * (x * (q * z)) = q * ((1 - q) * (x * z)) by ring, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt hxz
    have hs1 := summable_deformedQExp_term hq hu hxz
    have hs2 := summable_deformedQExp_term hq hu hqxz
    rw [QCalculus.qDeriv_of_ne_zero (f := fun t ↦ deformedQExp q (x * t) u) hz0,
      deformedQExp_def, deformedQExp_def, ← hs1.tsum_sub hs2, div_eq_mul_inv,
      ← tsum_mul_right, deformedQExp_def, ← tsum_mul_left]
    have hshift :
        (∑' n : ℕ,
          (u ^ (n.choose 2) * (x * z) ^ n / QAnalogue.qFactorial q n -
            u ^ (n.choose 2) * (x * (q * z)) ^ n / QAnalogue.qFactorial q n) *
            ((1 - q) * z)⁻¹) =
        ∑' m : ℕ,
          (u ^ ((m + 1).choose 2) * (x * z) ^ (m + 1) / QAnalogue.qFactorial q (m + 1) -
            u ^ ((m + 1).choose 2) * (x * (q * z)) ^ (m + 1) / QAnalogue.qFactorial q (m + 1)) *
            ((1 - q) * z)⁻¹ := by
      have hs_diff : Summable fun n : ℕ ↦
          (u ^ (n.choose 2) * (x * z) ^ n / QAnalogue.qFactorial q n -
            u ^ (n.choose 2) * (x * (q * z)) ^ n / QAnalogue.qFactorial q n) *
            ((1 - q) * z)⁻¹ :=
        (hs1.sub hs2).mul_right _
      rw [hs_diff.tsum_eq_zero_add]
      simp
    rw [hshift]
    refine tsum_congr fun m ↦ ?_
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    have hqint_ne : QAnalogue.qInt q (m + 1) ≠ 0 :=
      QCalculus.qInt_ne_zero_of_norm_lt_one hq (Nat.succ_ne_zero m)
    have hqfac_ne : QAnalogue.qFactorial q m ≠ 0 :=
      QCalculus.qFactorial_ne_zero_of_norm_lt_one hq m
    have h1q_mul : (1 - q) * QAnalogue.qInt q (m + 1) = 1 - q ^ (m + 1) :=
      QAnalogue.one_sub_mul_qInt q (m + 1)
    rw [QAnalogue.qFactorial_succ, hch, pow_add u (m.choose 2) m]
    have hnum :
        u ^ m.choose 2 * u ^ m * (x * z) ^ (m + 1) /
            (QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1)) -
          u ^ m.choose 2 * u ^ m * (x * (q * z)) ^ (m + 1) /
            (QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1)) =
        (u ^ m.choose 2 * u ^ m * (x * z) ^ (m + 1) * (1 - q ^ (m + 1))) /
          (QAnalogue.qFactorial q m * QAnalogue.qInt q (m + 1)) := by
      rw [show x * (q * z) = q * (x * z) by ring, mul_pow q (x * z) (m + 1)]
      ring
    rw [hnum, ← h1q_mul]
    have hpow_xz : (x * z) ^ (m + 1) = x * (x * z) ^ m * z := by rw [pow_succ]; ring
    have hpow_uxz : (u * x * z) ^ m = u ^ m * (x * z) ^ m := by
      rw [show u * x * z = u * (x * z) by ring, mul_pow]
    rw [hpow_xz, hpow_uxz]
    field_simp [hz0, h1q, hqint_ne, hqfac_ne]

/-- Iterated Jackson $q$-derivative identity
$D_{q, z}^k \mathrm{e}_q(x z, u) = u^{\binom{k}{2}} x^k \mathrm{e}_q(u^k x z, u)$ for
$\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and $\lVert (1 - q) x z \rVert < 1$. -/
theorem iterated_qDeriv_deformedQExp_mul {q x z u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (k : ℕ) (hxz : ‖(1 - q) * (x * z)‖ < 1) :
    (fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k] (fun t ↦ deformedQExp q (x * t) u) z =
      u ^ (k.choose 2) * x ^ k * deformedQExp q (u ^ k * x * z) u := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hscale : ∀ w : 𝕜, ‖(1 - q) * (x * w)‖ < 1 →
        ‖(1 - q) * ((u ^ k * x) * w)‖ < 1 := by
      intro w hw
      rw [show (1 - q) * ((u ^ k * x) * w) = u ^ k * ((1 - q) * (x * w)) by ring, norm_mul,
        norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg u) hu)).trans_lt hw
    have hstep :
        QCalculus.qDeriv q (fun w ↦
          u ^ k.choose 2 * x ^ k * deformedQExp q ((u ^ k * x) * w) u) z =
        u ^ (k + 1).choose 2 * x ^ (k + 1) * deformedQExp q (u ^ (k + 1) * x * z) u := by
      rw [qDeriv_const_mul_all, qDeriv_deformedQExp_mul hq hu (hscale z hxz)]
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      rw [hch, pow_add u (k.choose 2) k, pow_succ x k, pow_succ' u k]
      ring_nf
    by_cases hz0 : z = 0
    · subst hz0
      have hopen : IsOpen {w : 𝕜 | ‖(1 - q) * (x * w)‖ < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      have h0mem : (0 : 𝕜) ∈ {w : 𝕜 | ‖(1 - q) * (x * w)‖ < 1} := by simp
      have hev : ((fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k]
          (fun t ↦ deformedQExp q (x * t) u)) =ᶠ[nhds 0]
          fun w ↦ u ^ k.choose 2 * x ^ k * deformedQExp q ((u ^ k * x) * w) u := by
        filter_upwards [hopen.mem_nhds h0mem] with w hw
        simpa [mul_assoc] using ih hw
      rw [QCalculus.qDeriv_zero, hev.deriv_eq, ← QCalculus.qDeriv_zero q]
      exact hstep
    · have hqxz : ‖(1 - q) * (x * (q * z))‖ < 1 := by
        rw [show (1 - q) * (x * (q * z)) = q * ((1 - q) * (x * z)) by ring, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt hxz
      have hDq : QCalculus.qDeriv q
          ((fun f : 𝕜 → 𝕜 ↦ QCalculus.qDeriv q f)^[k] (fun t ↦ deformedQExp q (x * t) u)) z =
          QCalculus.qDeriv q
            (fun w ↦ u ^ k.choose 2 * x ^ k * deformedQExp q ((u ^ k * x) * w) u) z := by
        rw [QCalculus.qDeriv_of_ne_zero hz0, QCalculus.qDeriv_of_ne_zero hz0,
          ih hxz, ih hqxz]
      rw [hDq, hstep]

end CompleteAnalytic

end AnalyticQDeriv

end Papers.arxiv_2505_22500
