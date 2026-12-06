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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_15850.Digits

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Logarithmic Lower Bounds for Digital Sums of Factorials and Prefix LCMs

This module formalizes Section 5 of David G. Radcliffe, *Elementary Bounds on Digital Sums of
Powers, Factorials, and LCMs* (`arXiv:2511.15850`, 2026), proving logarithmic lower bounds on
the base-$b$ digital sums $s_b(n!)$ and $s_b(\Lambda_n)$, where
$\Lambda_n = \mathrm{lcm}(1, \ldots, n)$, via divisibility by integers of the form $b^r - 1$.

## Main declarations

- `Papers.arxiv_2511_15850.balog_dartyge_lemma`:
  the Stolarsky–Balog–Dartyge divisibility bound: if $m, r \ge 1$, $b \ge 2$, and
  $(b^r - 1) \mid m$, then $s_b(m) \ge (b - 1) r$.
- `Papers.arxiv_2511_15850.factorial_digit_sum_ge_of_pow_sub_one_le`:
  if $b \ge 2$, $r \ge 1$, and $n \ge b^r - 1$, then $s_b(n!) \ge (b - 1) r$.
- `Papers.arxiv_2511_15850.lcm_range_digit_sum_ge_of_pow_sub_one_le`:
  if $b \ge 2$, $r \ge 1$, and $n \ge b^r - 1$, then $s_b(\Lambda_n) \ge (b - 1) r$.
- `Papers.arxiv_2511_15850.factorial_digit_sum_log_bound`:
  existence of $C > 0$ depending only on $b \ge 2$ such that $s_b(n!) > C \log n$ for all
  $n \ge b - 1$.
- `Papers.arxiv_2511_15850.lcm_range_digit_sum_log_bound`:
  existence of $C > 0$ depending only on $b \ge 2$ such that $s_b(\Lambda_n) > C \log n$ for all
  $n \ge b - 1$.

## Source correspondence

- `sections/05-digital-sums-of-factorials-and-lcms.tex`,
  Lemma `\label{lem:balog}`: `balog_dartyge_lemma`.
- `sections/05-digital-sums-of-factorials-and-lcms.tex`,
  displayed bounds following Lemma `\label{lem:balog}`:
  `factorial_digit_sum_ge_of_pow_sub_one_le`, `lcm_range_digit_sum_ge_of_pow_sub_one_le`,
  `factorial_digit_sum_log_bound`, `lcm_range_digit_sum_log_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_15850

private lemma list_mem_le_sum : ∀ {x : ℕ} {L : List ℕ}, x ∈ L → x ≤ L.sum
  | _, [], h => nomatch h
  | x, d :: L, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · have := list_mem_le_sum hx
      simp only [List.sum_cons]
      omega

private lemma digits_sum_le_self {B : ℕ} (hB : 2 ≤ B) (k : ℕ) : (Nat.digits B k).sum ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases lt_or_ge k B with hlt | hle
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · simp [Nat.digits_of_lt B k hk0 hlt]
    · have hB_pos : 0 < B := by omega
      have hq_pos : 1 ≤ k / B := Nat.div_pos hle hB_pos
      have hq_lt : k / B < k := Nat.div_lt_self (by omega) hB
      have hk_eq : k % B + B * (k / B) = k := Nat.mod_add_div k B
      have hdigits : Nat.digits B k = (k % B) :: Nat.digits B (k / B) := by
        have h := Nat.digits_add B (by omega : 1 < B) (k % B) (k / B)
          (Nat.mod_lt k hB_pos) (Or.inr (by omega))
        simpa [hk_eq] using h
      have ih_q := ih (k / B) hq_lt
      have hmul : k / B ≤ B * (k / B) := Nat.le_mul_of_pos_left (k / B) hB_pos
      rw [hdigits, List.sum_cons]
      omega

private lemma digits_sum_lt_of_le {B m : ℕ} (hB : 2 ≤ B) (hm : B ≤ m) :
    (Nat.digits B m).sum < m := by
  have hB_pos : 0 < B := by omega
  have hq_pos : 1 ≤ m / B := Nat.div_pos hm hB_pos
  have hq_lt : m / B < m := Nat.div_lt_self (by omega) hB
  have hm_eq : m % B + B * (m / B) = m := Nat.mod_add_div m B
  have hdigits : Nat.digits B m = (m % B) :: Nat.digits B (m / B) := by
    have h := Nat.digits_add B (by omega : 1 < B) (m % B) (m / B)
      (Nat.mod_lt m hB_pos) (Or.inr (by omega))
    simpa [hm_eq] using h
  have ih_q := digits_sum_le_self hB (m / B)
  have hmul : m / B < B * (m / B) := by
    calc m / B = 1 * (m / B) := (one_mul _).symm
      _ < B * (m / B) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [hdigits, List.sum_cons]
  omega

private lemma digits_sum_modEq_self (d k : ℕ) : (Nat.digits (d + 1) k).sum ≡ k [MOD d] := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases lt_or_ge k (d + 1) with hlt | hle
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp [Nat.ModEq.refl]
        · simp [Nat.digits_of_lt (d + 1) k hk0 hlt, Nat.ModEq.refl]
      · have hB : 2 ≤ d + 1 := by omega
        have hB_pos : 0 < d + 1 := by omega
        have hq_pos : 1 ≤ k / (d + 1) := Nat.div_pos hle hB_pos
        have hq_lt : k / (d + 1) < k := Nat.div_lt_self (by omega) hB
        have hk_eq : k % (d + 1) + (d + 1) * (k / (d + 1)) = k := Nat.mod_add_div k (d + 1)
        have hdigits : Nat.digits (d + 1) k =
            (k % (d + 1)) :: Nat.digits (d + 1) (k / (d + 1)) := by
          have h := Nat.digits_add (d + 1) (by omega : 1 < d + 1) (k % (d + 1)) (k / (d + 1))
            (Nat.mod_lt k hB_pos) (Or.inr (by omega))
          simpa [hk_eq] using h
        rw [hdigits, List.sum_cons]
        have h1 : k % (d + 1) + (Nat.digits (d + 1) (k / (d + 1))).sum ≡
            k % (d + 1) + k / (d + 1) [MOD d] :=
          (ih (k / (d + 1)) hq_lt).add_left (k % (d + 1))
        have h2 : k % (d + 1) + k / (d + 1) ≡ k [MOD d] := by
          calc k % (d + 1) + k / (d + 1)
              ≡ (k % (d + 1) + k / (d + 1)) + d * (k / (d + 1)) [MOD d] :=
                (Nat.add_mul_mod_self_left _ _ _).symm
            _ = k % (d + 1) + (d + 1) * (k / (d + 1)) := by ring
            _ = k := hk_eq
        exact h1.trans h2

/-- **Stolarsky–Balog–Dartyge lemma** (Lemma `\label{lem:balog}`): for integers $m, r \ge 1$ and
$b \ge 2$, if $(b^r - 1) \mid m$, then $s_b(m) \ge (b - 1) r$. -/
theorem balog_dartyge_lemma {m r b : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hb : 2 ≤ b)
    (hdvd : b ^ r - 1 ∣ m) : (b - 1) * r ≤ Nat.digitSum b m := by
  have hbr2 : 2 ≤ b ^ r := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases lt_or_ge m (b ^ r) with hlt | hle
    · have hle_m : b ^ r - 1 ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hm_eq : m = b ^ r - 1 := by omega
      rw [hm_eq, digitSum_pow_sub_one hb r]
    · let g := (Nat.digits (b ^ r) m).sum
      have hm0 : m ≠ 0 := by omega
      have hnil : Nat.digits (b ^ r) m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
      have hlast_le : (Nat.digits (b ^ r) m).getLast hnil ≤ g :=
        list_mem_le_sum (List.getLast_mem hnil)
      have hlast_pos : 0 < (Nat.digits (b ^ r) m).getLast hnil :=
        Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero (b ^ r) hm0)
      have hg_pos : 1 ≤ g := by omega
      have hg_lt : g < m := digits_sum_lt_of_le hbr2 hle
      have hbr_eq : (b ^ r - 1) + 1 = b ^ r := Nat.sub_add_cancel (by omega)
      have hdvd_g : b ^ r - 1 ∣ g := by
        have hmod := digits_sum_modEq_self (b ^ r - 1) m
        rw [hbr_eq] at hmod
        exact (hmod.dvd_iff (dvd_refl _)).mpr hdvd
      have ih_g := ih g hg_lt hg_pos hdvd_g
      have hmono : Nat.digitSum b g ≤ Nat.digitSum b m := digitSum_base_pow_digits_sum hb hr
      omega

/-- If $b \ge 2$, $r \ge 1$, and $n \ge b^r - 1$, then $s_b(n!) \ge (b - 1) r$. -/
theorem factorial_digit_sum_ge_of_pow_sub_one_le {b r n : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hn : b ^ r - 1 ≤ n) : (b - 1) * r ≤ Nat.digitSum b n.factorial := by
  have hbr2 : 2 ≤ b ^ r := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
  exact balog_dartyge_lemma (Nat.factorial_pos n) hr hb
    (Nat.dvd_factorial (by omega) hn)

private lemma lcmUpto_pos (n : ℕ) : 0 < Nat.lcmUpto n :=
  Nat.pos_of_ne_zero (Nat.dvd_lcmUpto_iff_ordProj_le.mp dvd_rfl).1

/-- If $b \ge 2$, $r \ge 1$, and $n \ge b^r - 1$, then $s_b(\Lambda_n) \ge (b - 1) r$. -/
theorem lcm_range_digit_sum_ge_of_pow_sub_one_le {b r n : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hn : b ^ r - 1 ≤ n) : (b - 1) * r ≤ Nat.digitSum b (Nat.lcmUpto n) := by
  have hbr2 : 2 ≤ b ^ r := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
  exact balog_dartyge_lemma (lcmUpto_pos n) hr hb
    (Nat.dvd_lcmUpto (by omega) hn)

private lemma log_bound_of_pow_sub_one_le {b : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ)
    (hf : ∀ r n : ℕ, 1 ≤ r → b ^ r - 1 ≤ n → (b - 1) * r ≤ f n) :
    ∃ C > 0, ∀ n : ℕ, b - 1 ≤ n → C * Real.log n < (f n : ℝ) := by
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  refine ⟨((b : ℝ) - 1) / (2 * Real.log (b : ℝ)), div_pos hb1_pos (by positivity), ?_⟩
  intro n hn
  set r := Nat.log b (n + 1)
  have hr : 1 ≤ r :=
    Nat.le_log_of_pow_le (by omega : 1 < b) (by simpa using (by omega : b ≤ n + 1))
  have hbr_le : b ^ r - 1 ≤ n := by
    have hpow : b ^ r ≤ n + 1 := Nat.pow_log_le_self b (by omega)
    omega
  have hnat : (b - 1) * r ≤ f n := hf r n hr hbr_le
  have hcast : ((b : ℝ) - 1) * (r : ℝ) ≤ (f n : ℝ) := by
    have h1 : (((b - 1) * r : ℕ) : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h1
    exact h1
  have hn_lt_pow : n < b ^ (2 * r) := by
    have hlt1 : n + 1 < b ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < b) (n + 1)
    have hpow_le : b ^ (r + 1) ≤ b ^ (2 * r) :=
      Nat.pow_le_pow_right (by omega : 1 ≤ b) (by omega : r + 1 ≤ 2 * r)
    omega
  have hlog_lt : Real.log (n : ℝ) < 2 * (r : ℝ) * Real.log (b : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast (by omega : 0 < n)
    have hreal_lt : (n : ℝ) < (b : ℝ) ^ (2 * r) := by exact_mod_cast hn_lt_pow
    have h1 := Real.log_lt_log hn_pos hreal_lt
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  have hdiv_lt : Real.log (n : ℝ) / (2 * Real.log (b : ℝ)) < (r : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hmul_lt : ((b : ℝ) - 1) / (2 * Real.log (b : ℝ)) * Real.log (n : ℝ) <
      ((b : ℝ) - 1) * (r : ℝ) := by
    calc ((b : ℝ) - 1) / (2 * Real.log (b : ℝ)) * Real.log (n : ℝ)
        = ((b : ℝ) - 1) * (Real.log (n : ℝ) / (2 * Real.log (b : ℝ))) := by ring
      _ < ((b : ℝ) - 1) * (r : ℝ) := mul_lt_mul_of_pos_left hdiv_lt hb1_pos
  linarith

/-- For every base $b \ge 2$, there exists a constant $C > 0$ depending only on $b$ such that
$s_b(n!) > C \log n$ for all integers $n \ge b - 1$. -/
theorem factorial_digit_sum_log_bound {b : ℕ} (hb : 2 ≤ b) :
    ∃ C > 0, ∀ n : ℕ, b - 1 ≤ n → C * Real.log n < (Nat.digitSum b n.factorial : ℝ) :=
  log_bound_of_pow_sub_one_le hb (fun n ↦ Nat.digitSum b n.factorial)
    (fun _ _ hr hn ↦ factorial_digit_sum_ge_of_pow_sub_one_le hb hr hn)

/-- For every base $b \ge 2$, there exists a constant $C > 0$ depending only on $b$ such that
$s_b(\Lambda_n) > C \log n$ for all integers $n \ge b - 1$. -/
theorem lcm_range_digit_sum_log_bound {b : ℕ} (hb : 2 ≤ b) :
    ∃ C > 0, ∀ n : ℕ, b - 1 ≤ n → C * Real.log n < (Nat.digitSum b (Nat.lcmUpto n) : ℝ) :=
  log_bound_of_pow_sub_one_le hb (fun n ↦ Nat.digitSum b (Nat.lcmUpto n))
    (fun _ _ hr hn ↦ lcm_range_digit_sum_ge_of_pow_sub_one_le hb hr hn)

end Papers.arxiv_2511_15850
