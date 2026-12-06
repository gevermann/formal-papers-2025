module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Radcliffe, "Elementary Bounds on
   Digital Sums of Powers, Factorials, and LCMs", arXiv:2511.15850,
   https://arxiv.org/abs/2511.15850. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CarmichaelNumber.DigitSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.LcmUpto

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-$b$ Digital Sums, Nonzero Digit Counts, and Prefix LCMs

This module formalizes the foundational definitions and elementary properties of Section 2 and
Section 5 of David G. Radcliffe, *Elementary Bounds on Digital Sums of Powers, Factorials, and
LCMs* (`arXiv:2511.15850`, 2026), built directly on the canonical carriers `Nat.digitSum`
(`PaperLib.NumberTheory.CarmichaelNumber.DigitSum`) and `Nat.lcmUpto`
(`Mathlib.NumberTheory.Chebyshev` / `TauCeti.NumberTheory.LcmUpto`):
- the base-$b$ nonzero digit count $c_b(N)$ (`nonzeroDigitCount`), built directly on `Nat.digits`;
- the two-sided comparison $c_b(N) \le s_b(N) \le (b - 1) c_b(N)$ for $b \ge 2$;
- subadditivity $s_b(M + N) \le s_b(M) + s_b(N)$ and $c_b(M + N) \le c_b(M) + c_b(N)$;
- block-splitting and base-$b^r$ digit-sum inequalities used in the Balog–Dartyge lemma;
- the ordered most-significant-first sparse base-$b$ digit decomposition used in Stewart's
  theorem.

## Main declarations

- `Papers.arxiv_2511_15850.nonzeroDigitCount`:
  base-$b$ nonzero digit count $c_b(N)$.
- `Papers.arxiv_2511_15850.nonzeroDigitCount_le_digitSum`,
  `Papers.arxiv_2511_15850.digitSum_le_mul_nonzeroDigitCount`:
  equivalence of $c_b(N)$ and $s_b(N)$ up to a factor of $b - 1$.
- `Papers.arxiv_2511_15850.digitSum_add_le`,
  `Papers.arxiv_2511_15850.nonzeroDigitCount_add_le`:
  subadditivity of $s_b$ and $c_b$ for $b \ge 2$.
- `Papers.arxiv_2511_15850.digitSum_base_pow_digits_sum`:
  subadditivity across base-$b^r$ digit blocks.
- `Papers.arxiv_2511_15850.exists_ordered_nonzero_digits`:
  ordered nonzero base-$b$ digit representation from most-significant to least-significant position.

## Source correspondence

- `sections/02-notation-and-terminology.tex`:
  `Nat.digitSum`, `nonzeroDigitCount`, `nonzeroDigitCount_le_digitSum`,
  `digitSum_le_mul_nonzeroDigitCount`, `digitSum_add_le`, `nonzeroDigitCount_add_le`.
- `sections/05-digital-sums-of-factorials-and-lcms.tex`:
  `digitSum_base_pow_digits_sum`, `Nat.lcmUpto`, `Nat.dvd_lcmUpto`.
- `sections/06-stewarts-theorem.tex`:
  `exists_ordered_nonzero_digits`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_15850

/-! ### Base-$b$ Nonzero Digit Count and Digital Sum Properties -/

/-- The number $c_b(n)$ of nonzero digits in the base-$b$ expansion of $n$. -/
def nonzeroDigitCount (b n : ℕ) : ℕ :=
  (Nat.digits b n).countP (· ≠ 0)

/-- Definitional expansion of `nonzeroDigitCount`. -/
theorem nonzeroDigitCount_def (b n : ℕ) :
    nonzeroDigitCount b n = (Nat.digits b n).countP (· ≠ 0) :=
  rfl

/-- The number of nonzero base-$b$ digits of `0` is `0`. -/
@[simp, grind =]
theorem nonzeroDigitCount_zero (b : ℕ) : nonzeroDigitCount b 0 = 0 := by
  simp [nonzeroDigitCount_def]

/-- For $b \ge 2$ and $1 \le n < b$, $c_b(n) = 1$. -/
theorem nonzeroDigitCount_of_lt {b n : ℕ} (hn1 : 1 ≤ n) (hnb : n < b) :
    nonzeroDigitCount b n = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp [nonzeroDigitCount_def, Nat.digits_of_lt b n hn0 hnb, hn0]

/-- In any base $b$, $c_b(n) = 0$ if and only if $n = 0$. -/
theorem nonzeroDigitCount_eq_zero_iff {b n : ℕ} : nonzeroDigitCount b n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  have hnil : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hz := List.countP_eq_zero.mp h _ (List.getLast_mem hnil)
  simp [Nat.getLast_digit_ne_zero b hn] at hz

/-- Every positive integer has at least one nonzero base-$b$ digit. -/
theorem one_le_nonzeroDigitCount {b n : ℕ} (hn : 1 ≤ n) : 1 ≤ nonzeroDigitCount b n := by
  by_contra! h0
  have hn0 : n = 0 := (nonzeroDigitCount_eq_zero_iff (b := b)).mp (by omega)
  omega

private lemma list_mem_le_sum : ∀ {x : ℕ} {L : List ℕ}, x ∈ L → x ≤ L.sum
  | _, [], h => nomatch h
  | x, d :: L, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · have := list_mem_le_sum hx
      simp only [List.sum_cons]
      omega

/-- For any base $b$, $s_b(n) = 0$ if and only if $n = 0$. -/
theorem digitSum_eq_zero_iff {b n : ℕ} : Nat.digitSum b n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  have hnil : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hmem := List.getLast_mem hnil
  have hle : (Nat.digits b n).getLast hnil ≤ (Nat.digits b n).sum :=
    list_mem_le_sum hmem
  have hpos : 0 < (Nat.digits b n).getLast hnil :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b hn)
  rw [← Nat.digitSum_def] at hle
  omega

private lemma list_countP_ne_zero_le_sum : ∀ L : List ℕ, L.countP (· ≠ 0) ≤ L.sum
  | [] => by simp
  | d :: L => by
    have ih := list_countP_ne_zero_le_sum L
    rw [List.sum_cons]
    by_cases hd : d = 0
    · subst hd
      rw [List.countP_cons_of_neg (by decide)]
      omega
    · rw [List.countP_cons_of_pos (by simpa)]
      omega

/-- For every base $b$ and integer $n$, $c_b(n) \le s_b(n)$. -/
theorem nonzeroDigitCount_le_digitSum (b n : ℕ) : nonzeroDigitCount b n ≤ Nat.digitSum b n :=
  list_countP_ne_zero_le_sum (Nat.digits b n)

private lemma list_sum_le_mul_countP_ne_zero {M : ℕ} :
    ∀ {L : List ℕ}, (∀ d ∈ L, d ≤ M) → L.sum ≤ M * L.countP (· ≠ 0)
  | [], _ => by simp
  | d :: L, hL => by
    have hd : d ≤ M := hL d List.mem_cons_self
    have ih := list_sum_le_mul_countP_ne_zero fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [List.sum_cons]
    by_cases hd0 : d = 0
    · subst hd0
      rw [List.countP_cons_of_neg (by decide)]
      omega
    · rw [List.countP_cons_of_pos (by simpa), Nat.mul_add, Nat.mul_one]
      omega

/-- For $b \ge 2$ and every integer $n$, $s_b(n) \le (b - 1) c_b(n)$. -/
theorem digitSum_le_mul_nonzeroDigitCount {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Nat.digitSum b n ≤ (b - 1) * nonzeroDigitCount b n := by
  refine list_sum_le_mul_countP_ne_zero fun d hd ↦ ?_
  have hlt : d < b := Nat.digits_lt_base (by omega) hd
  omega

/-! ### Block-Splitting and Subadditivity -/

/-- Block-splitting additivity for $s_b$: if $b \ge 2$ and $r < b^k$, then
$s_b(r + b^k q) = s_b(r) + s_b(q)$. -/
theorem digitSum_add_mul_pow {b r q k : ℕ} (hb : 2 ≤ b) (hr : r < b ^ k) :
    Nat.digitSum b (r + b ^ k * q) = Nat.digitSum b r + Nat.digitSum b q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [Nat.digitSum_def, Nat.digitSum_def, Nat.digitSum_def,
      ← Nat.add_sub_of_le ((Nat.digits_length_le_iff (by omega) r).mpr hr),
      ← Nat.digits_append_zeroes_append_digits (by omega) (Nat.pos_of_ne_zero hq)]
    simp

/-- Block-splitting additivity for $c_b$: if $b \ge 2$ and $r < b^k$, then
$c_b(r + b^k q) = c_b(r) + c_b(q)$. -/
theorem nonzeroDigitCount_add_mul_pow {b r q k : ℕ} (hb : 2 ≤ b) (hr : r < b ^ k) :
    nonzeroDigitCount b (r + b ^ k * q) = nonzeroDigitCount b r + nonzeroDigitCount b q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [nonzeroDigitCount_def, nonzeroDigitCount_def, nonzeroDigitCount_def,
      ← Nat.add_sub_of_le ((Nat.digits_length_le_iff (by omega) r).mpr hr),
      ← Nat.digits_append_zeroes_append_digits (by omega) (Nat.pos_of_ne_zero hq),
      List.countP_append, List.countP_append, List.countP_replicate]
    simp

/-- Right-multiplying by $b^m$ ($b \ge 2$) preserves $s_b(n)$. -/
theorem digitSum_mul_pow {b n m : ℕ} (hb : 2 ≤ b) :
    Nat.digitSum b (n * b ^ m) = Nat.digitSum b n := by
  have h := digitSum_add_mul_pow (r := 0) (q := n) (k := m) hb (pow_pos (by omega) m)
  simpa [mul_comm] using h

/-- Right-multiplying by $b^m$ ($b \ge 2$) preserves $c_b(n)$. -/
theorem nonzeroDigitCount_mul_pow {b n m : ℕ} (hb : 2 ≤ b) :
    nonzeroDigitCount b (n * b ^ m) = nonzeroDigitCount b n := by
  have h := nonzeroDigitCount_add_mul_pow (r := 0) (q := n) (k := m) hb (pow_pos (by omega) m)
  simpa [mul_comm] using h

/-- For $b \ge 2$, $c_b(b^m) = 1$. -/
theorem nonzeroDigitCount_pow {b m : ℕ} (hb : 2 ≤ b) : nonzeroDigitCount b (b ^ m) = 1 := by
  have h := nonzeroDigitCount_mul_pow (n := 1) (m := m) hb
  simpa [nonzeroDigitCount_of_lt le_rfl (by omega : 1 < b)] using h

/-- For $b \ge 2$, $s_b(b^r - 1) = (b - 1) r$. -/
theorem digitSum_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (r : ℕ) :
    Nat.digitSum b (b ^ r - 1) = (b - 1) * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow_pos : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
    have hmul_pos : 1 ≤ b * b ^ r := Nat.mul_pos (by omega) hpow_pos
    have hsplit : b ^ (r + 1) - 1 = (b - 1) + b * (b ^ r - 1) := by
      rw [pow_succ']
      zify [hpow_pos, (by omega : 1 ≤ b), hmul_pos]
      ring
    have h1 : Nat.digitSum b ((b - 1) + b ^ 1 * (b ^ r - 1)) =
        Nat.digitSum b (b - 1) + Nat.digitSum b (b ^ r - 1) :=
      digitSum_add_mul_pow hb (by simpa using (by omega : b - 1 < b))
    rw [hsplit, show b * (b ^ r - 1) = b ^ 1 * (b ^ r - 1) by ring, h1,
      Nat.digitSum_of_lt hb (by omega : b - 1 < b), ih]
    ring

/-- Subadditivity of the base-$b$ digital sum: $s_b(m + n) \le s_b(m) + s_b(n)$ for $b \ge 2$. -/
theorem digitSum_add_le {b m n : ℕ} (hb : 2 ≤ b) :
    Nat.digitSum b (m + n) ≤ Nat.digitSum b m + Nat.digitSum b n := by
  suffices h : ∀ s m n : ℕ, m + n = s →
      Nat.digitSum b (m + n) ≤ Nat.digitSum b m + Nat.digitSum b n from
    h (m + n) m n rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hsum_s
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hb_pos : 0 < b := by omega
        have hm_eq : m % b + b * (m / b) = m := Nat.mod_add_div m b
        have hn_eq : n % b + b * (n / b) = n := Nat.mod_add_div n b
        have hm_div_lt : m / b < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb
        have hn_div_lt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb
        have hm_sum : Nat.digitSum b m = m % b + Nat.digitSum b (m / b) := by
          have h := digitSum_add_mul_pow (q := m / b) (k := 1) hb
            (by simpa using Nat.mod_lt m hb_pos)
          simpa [hm_eq, Nat.digitSum_of_lt hb (Nat.mod_lt m hb_pos)] using h
        have hn_sum : Nat.digitSum b n = n % b + Nat.digitSum b (n / b) := by
          have h := digitSum_add_mul_pow (q := n / b) (k := 1) hb
            (by simpa using Nat.mod_lt n hb_pos)
          simpa [hn_eq, Nat.digitSum_of_lt hb (Nat.mod_lt n hb_pos)] using h
        have h_rec : Nat.digitSum b (m / b + n / b) ≤
            Nat.digitSum b (m / b) + Nat.digitSum b (n / b) :=
          ih (m / b + n / b) (by omega) (m / b) (n / b) rfl
        have hmul_eq : b * (m / b + n / b) = b * (m / b) + b * (n / b) := Nat.mul_add _ _ _
        by_cases hcarry : m % b + n % b < b
        · have hdecomp : (m % b + n % b) + b * (m / b + n / b) = m + n := by omega
          have hsum : Nat.digitSum b (m + n) =
              (m % b + n % b) + Nat.digitSum b (m / b + n / b) := by
            have h := digitSum_add_mul_pow (q := m / b + n / b) (k := 1) hb
              (by simpa using hcarry)
            simpa [hdecomp, Nat.digitSum_of_lt hb hcarry] using h
          omega
        · have hm_lt := Nat.mod_lt m hb_pos
          have hn_lt := Nat.mod_lt n hb_pos
          have hrem : m % b + n % b - b < b := by omega
          have hmul_eq1 : b * (m / b + n / b + 1) = b * (m / b) + b * (n / b) + b := by ring
          have hdecomp : (m % b + n % b - b) + b * (m / b + n / b + 1) = m + n := by omega
          have hsum : Nat.digitSum b (m + n) =
              (m % b + n % b - b) + Nat.digitSum b (m / b + n / b + 1) := by
            have h := digitSum_add_mul_pow (q := m / b + n / b + 1) (k := 1) hb
              (by simpa using hrem)
            simpa [hdecomp, Nat.digitSum_of_lt hb hrem] using h
          have h_one : Nat.digitSum b (m / b + n / b + 1) ≤
              Nat.digitSum b (m / b + n / b) + 1 := by
            have h1 := ih (m / b + n / b + 1) (by omega) (m / b + n / b) 1 rfl
            simpa [Nat.digitSum_of_lt hb (by omega : 1 < b)] using h1
          omega

/-- Subadditivity of the nonzero base-$b$ digit count:
$c_b(m + n) \le c_b(m) + c_b(n)$ for $b \ge 2$. -/
theorem nonzeroDigitCount_add_le {b m n : ℕ} (hb : 2 ≤ b) :
    nonzeroDigitCount b (m + n) ≤ nonzeroDigitCount b m + nonzeroDigitCount b n := by
  suffices h : ∀ s m n : ℕ, m + n = s →
      nonzeroDigitCount b (m + n) ≤ nonzeroDigitCount b m + nonzeroDigitCount b n from
    h (m + n) m n rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hsum_s
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hb_pos : 0 < b := by omega
        have hm_eq : m % b + b * (m / b) = m := Nat.mod_add_div m b
        have hn_eq : n % b + b * (n / b) = n := Nat.mod_add_div n b
        have hm_div_lt : m / b < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb
        have hn_div_lt : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb
        have hm_cnt : nonzeroDigitCount b m =
            nonzeroDigitCount b (m % b) + nonzeroDigitCount b (m / b) := by
          have h := nonzeroDigitCount_add_mul_pow (q := m / b) (k := 1) hb
            (by simpa using Nat.mod_lt m hb_pos)
          simpa [hm_eq] using h
        have hn_cnt : nonzeroDigitCount b n =
            nonzeroDigitCount b (n % b) + nonzeroDigitCount b (n / b) := by
          have h := nonzeroDigitCount_add_mul_pow (q := n / b) (k := 1) hb
            (by simpa using Nat.mod_lt n hb_pos)
          simpa [hn_eq] using h
        have h_rec : nonzeroDigitCount b (m / b + n / b) ≤
            nonzeroDigitCount b (m / b) + nonzeroDigitCount b (n / b) :=
          ih (m / b + n / b) (by omega) (m / b) (n / b) rfl
        have hmul_eq : b * (m / b + n / b) = b * (m / b) + b * (n / b) := Nat.mul_add _ _ _
        by_cases hcarry : m % b + n % b < b
        · have hdecomp : (m % b + n % b) + b * (m / b + n / b) = m + n := by omega
          have hcnt : nonzeroDigitCount b (m + n) =
              nonzeroDigitCount b (m % b + n % b) + nonzeroDigitCount b (m / b + n / b) := by
            have h := nonzeroDigitCount_add_mul_pow (q := m / b + n / b) (k := 1) hb
              (by simpa using hcarry)
            simpa [hdecomp] using h
          have hrem_cnt : nonzeroDigitCount b (m % b + n % b) ≤
              nonzeroDigitCount b (m % b) + nonzeroDigitCount b (n % b) := by
            rcases eq_or_ne (m % b) 0 with h0 | h0
            · simp [h0]
            · rcases eq_or_ne (n % b) 0 with h1 | h1
              · simp [h1]
              · rw [nonzeroDigitCount_of_lt (by omega) hcarry,
                  nonzeroDigitCount_of_lt (Nat.pos_of_ne_zero h0) (Nat.mod_lt m hb_pos),
                  nonzeroDigitCount_of_lt (Nat.pos_of_ne_zero h1) (Nat.mod_lt n hb_pos)]
                omega
          omega
        · have hm_lt := Nat.mod_lt m hb_pos
          have hn_lt := Nat.mod_lt n hb_pos
          have hrem : m % b + n % b - b < b := by omega
          have hmul_eq1 : b * (m / b + n / b + 1) = b * (m / b) + b * (n / b) + b := by ring
          have hdecomp : (m % b + n % b - b) + b * (m / b + n / b + 1) = m + n := by omega
          have hcnt : nonzeroDigitCount b (m + n) =
              nonzeroDigitCount b (m % b + n % b - b) +
                nonzeroDigitCount b (m / b + n / b + 1) := by
            have h := nonzeroDigitCount_add_mul_pow (q := m / b + n / b + 1) (k := 1) hb
              (by simpa using hrem)
            simpa [hdecomp] using h
          have h_one : nonzeroDigitCount b (m / b + n / b + 1) ≤
              nonzeroDigitCount b (m / b + n / b) + 1 := by
            have h1 := ih (m / b + n / b + 1) (by omega) (m / b + n / b) 1 rfl
            simpa [nonzeroDigitCount_of_lt le_rfl (by omega : 1 < b)] using h1
          have hrem_le : nonzeroDigitCount b (m % b + n % b - b) ≤ 1 := by
            rcases eq_or_ne (m % b + n % b - b) 0 with h0 | h0
            · simp [h0]
            · rw [nonzeroDigitCount_of_lt (Nat.pos_of_ne_zero h0) hrem]
          have hpos_m : 1 ≤ nonzeroDigitCount b (m % b) :=
            one_le_nonzeroDigitCount (by omega)
          have hpos_n : 1 ≤ nonzeroDigitCount b (n % b) :=
            one_le_nonzeroDigitCount (by omega)
          omega

/-- Summing the base-$b^r$ digits of $m$ does not increase $s_b(m)$ (for $b \ge 2$, $r \ge 1$). -/
theorem digitSum_base_pow_digits_sum {b r m : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) :
    Nat.digitSum b (Nat.digits (b ^ r) m).sum ≤ Nat.digitSum b m := by
  have hbr : 2 ≤ b ^ r := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases lt_or_ge m (b ^ r) with hlt | hle
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp [Nat.digits_of_lt (b ^ r) m hm0 hlt]
    · have hbr_pos : 0 < b ^ r := by omega
      have hq_pos : 1 ≤ m / b ^ r := Nat.div_pos hle hbr_pos
      have hm_eq : m % b ^ r + b ^ r * (m / b ^ r) = m := Nat.mod_add_div m (b ^ r)
      have hdigits : Nat.digits (b ^ r) m = (m % b ^ r) :: Nat.digits (b ^ r) (m / b ^ r) := by
        have h := Nat.digits_add (b ^ r) (by omega : 1 < b ^ r) (m % b ^ r) (m / b ^ r)
          (Nat.mod_lt m hbr_pos) (Or.inr (by omega))
        simpa [hm_eq] using h
      rw [hdigits, List.sum_cons]
      have hsub : Nat.digitSum b (m % b ^ r + (Nat.digits (b ^ r) (m / b ^ r)).sum) ≤
          Nat.digitSum b (m % b ^ r) + Nat.digitSum b (Nat.digits (b ^ r) (m / b ^ r)).sum :=
        digitSum_add_le hb
      have hrec := ih (m / b ^ r) (Nat.div_lt_self (by omega) hbr)
      have hsplit : Nat.digitSum b m = Nat.digitSum b (m % b ^ r) + Nat.digitSum b (m / b ^ r) := by
        have h := digitSum_add_mul_pow (q := m / b ^ r) (k := r) hb (Nat.mod_lt m hbr_pos)
        simpa [hm_eq] using h
      omega

/-! ### Ordered Most-Significant-First Nonzero Base-$b$ Digits -/

/-- For $b \ge 2$ and $N \ge 1$, letting $m = (\mathrm{digits}_b\, N).\mathrm{length}$ and
$k = c_b(N)$, there exist nonzero digits $d_0, \ldots, d_{k-1} \in \{1, \ldots, b-1\}$ and strictly
increasing positions $1 = m_0 < m_1 < \cdots < m_{k-1} \le m$ (numbered from most-significant to
least-significant) such that $N = \sum_{j=0}^{k-1} d_j b^{m - m_j}$. -/
theorem exists_ordered_nonzero_digits {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) :
    let m := (Nat.digits b N).length
    let k := nonzeroDigitCount b N
    ∃ (hk : 1 ≤ k) (d pos : Fin k → ℕ),
      (∀ j, 1 ≤ d j ∧ d j < b) ∧
      pos ⟨0, hk⟩ = 1 ∧
      StrictMono pos ∧
      (∀ j, 1 ≤ pos j ∧ pos j ≤ m) ∧
      N = ∑ j : Fin k, d j * b ^ (m - pos j) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases lt_or_ge N b with hNb | hbN
    · have hN0 : N ≠ 0 := by omega
      have hdigits : Nat.digits b N = [N] := Nat.digits_of_lt b N hN0 hNb
      have hk1 : nonzeroDigitCount b N = 1 := nonzeroDigitCount_of_lt hN hNb
      generalize nonzeroDigitCount b N = k at hk1 ⊢
      subst hk1
      refine ⟨le_rfl, fun _ ↦ N, fun _ ↦ 1, fun _ ↦ ⟨hN, hNb⟩, rfl,
        fun i j hij ↦ absurd hij (by omega), fun _ ↦ ⟨le_rfl, ?_⟩, ?_⟩
      · simp [hdigits]
      · simp [hdigits]
    · have hb_pos : 0 < b := by omega
      have hq_pos : 1 ≤ N / b := Nat.div_pos hbN hb_pos
      have hq_lt : N / b < N := Nat.div_lt_self hN hb
      have hr_lt : N % b < b := Nat.mod_lt N hb_pos
      have hdecomp : N % b + b * (N / b) = N := Nat.mod_add_div N b
      have hdigits : Nat.digits b N = (N % b) :: Nat.digits b (N / b) := by
        have h := Nat.digits_add b (by omega : 1 < b) (N % b) (N / b) hr_lt
          (Or.inr (by omega))
        simpa [hdecomp] using h
      have hm_eq : (Nat.digits b N).length = (Nat.digits b (N / b)).length + 1 := by
        simp [hdigits]
      have ih_q := ih (N / b) hq_lt hq_pos
      generalize hk'_def : nonzeroDigitCount b (N / b) = k' at ih_q
      obtain ⟨hk', d', pos', hd', hpos0', hmono', hbounds', hsum'⟩ := ih_q
      set m' := (Nat.digits b (N / b)).length
      have hbq_sum : b * (N / b) = ∑ j : Fin k', d' j * b ^ ((m' + 1) - pos' j) := by
        rw [hsum', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hle : pos' j ≤ m' := (hbounds' j).2
        have hexp : m' + 1 - pos' j = (m' - pos' j) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rcases eq_or_ne (N % b) 0 with hr0 | hr_ne
      · have hk_eq : nonzeroDigitCount b N = k' := by
          rw [nonzeroDigitCount_def, hdigits, List.countP_cons, hr0]
          simpa [nonzeroDigitCount_def] using hk'_def
        generalize nonzeroDigitCount b N = k at hk_eq ⊢
        subst hk_eq
        refine ⟨hk', d', pos', hd', hpos0', hmono',
          fun j ↦ ⟨(hbounds' j).1, (hbounds' j).2.trans (by omega)⟩, ?_⟩
        rw [hm_eq, ← hdecomp, hr0, zero_add, hbq_sum]
      · have hk_eq : nonzeroDigitCount b N = k' + 1 := by
          rw [nonzeroDigitCount_def, hdigits, List.countP_cons]
          simp only [ne_eq, hr_ne, not_false_eq_true, decide_true, ↓reduceIte]
          rw [← nonzeroDigitCount_def, hk'_def]
        generalize nonzeroDigitCount b N = k at hk_eq ⊢
        subst hk_eq
        have hk_pos : 1 ≤ k' + 1 := by omega
        let d : Fin (k' + 1) → ℕ := Fin.snoc d' (N % b)
        let pos : Fin (k' + 1) → ℕ := Fin.snoc pos' (m' + 1)
        refine ⟨hk_pos, d, pos, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [d] using ⟨Nat.pos_of_ne_zero hr_ne, hr_lt⟩
          · simpa [d] using hd' i
        · have h0 : (⟨0, hk_pos⟩ : Fin (k' + 1)) = (⟨0, hk'⟩ : Fin k').castSucc := rfl
          rw [h0]
          simp only [pos, Fin.snoc_castSucc]
          exact hpos0'
        · intro i j hij
          revert i hij
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · refine Fin.lastCases (fun hlt ↦ absurd hlt (lt_irrefl _)) (fun i' _ ↦ ?_)
            simp only [pos, Fin.snoc_castSucc, Fin.snoc_last]
            have := (hbounds' i').2
            omega
          · refine Fin.lastCases (fun hlt ↦ absurd hlt (by simp [Fin.lt_def]))
              (fun i' hlt ↦ ?_)
            simp only [pos, Fin.snoc_castSucc]
            exact hmono' (Fin.castSucc_lt_castSucc_iff.mp hlt)
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [pos, hm_eq]
          · simp only [pos, Fin.snoc_castSucc, hm_eq]
            exact ⟨(hbounds' i).1, (hbounds' i).2.trans (by omega)⟩
        · rw [hm_eq, Fin.sum_univ_castSucc]
          simp only [d, pos, Fin.snoc_castSucc, Fin.snoc_last, Nat.sub_self, pow_zero, mul_one]
          rw [← hbq_sum, add_comm]
          exact hdecomp.symm

end Papers.arxiv_2511_15850
