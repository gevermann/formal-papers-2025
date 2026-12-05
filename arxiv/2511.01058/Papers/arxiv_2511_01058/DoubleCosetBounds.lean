module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01058.DoubleCosetCount

/-!
# Asymptotic Bounds on Sylow Double Coset Counts

This module establishes the non-asymptotic upper and lower bounds on `doubleCosetCount p k a`
(`f(a; k)`) and `totalDoubleCosetCount` (`Z`) from Section 2.2 and Appendix A of Howes
(`arXiv:2511.01058v1`):

* Alternating-sum leading-term upper bound `doubleCosetCount_le` (`lemma:first-bound`).
* Maximal-size double-coset bounds `doubleCosetCount_top_bounds` (`thrm:most-large`),
  `sylow_doubleCosetCount_top_bounds`, and positivity `doubleCosetCount_top_pos` (`5 ≤ p`).
* Uniform off-top upper bounds `doubleCosetCount_le_of_lt` (`lem:second-bound`) and ratio bound
  `doubleCosetCount_div_top_le` (`lem:third-bound`) for `11 ≤ p`, `k < p`, `k ≤ a < 2 * k`.
* Concentration of total double cosets at maximal size `doubleCosetCount_top_div_total_bounds`
  (`prop:most-large`) and `sylow_doubleCosetCount_top_div_total_bounds`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `doubleCosetCount_le`, `doubleCosetCount_top_bounds`, `sylow_doubleCosetCount_top_bounds`,
  `doubleCosetCount_top_pos`, `doubleCosetCount_le_of_lt`, `doubleCosetCount_div_top_le`,
  `doubleCosetCount_top_div_total_bounds`, `sylow_doubleCosetCount_top_div_total_bounds`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{thrm:most-large}`: `doubleCosetCount_top_bounds`, `sylow_doubleCosetCount_top_bounds`.
* `\label{prop:most-large}`: `doubleCosetCount_top_div_total_bounds`,
  `sylow_doubleCosetCount_top_div_total_bounds`.
* `\label{lemma:first-bound}`: `doubleCosetCount_le`.
* `\label{lem:second-bound}`: `doubleCosetCount_le_of_lt`.
* `\label{lem:third-bound}`: `doubleCosetCount_div_top_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 3. Asymptotic upper and lower bounds on `f(a; k)` -/

section SizeBounds

variable (p k : ℕ)

private lemma int_alternating_range_bounds (m : ℕ) (a : ℕ → ℤ)
    (hnn : ∀ i < m, 0 ≤ a i) (hant : ∀ i, i + 1 < m → a (i + 1) ≤ a i) :
    0 ≤ ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * a i ∧
      ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * a i ≤ if m = 0 then 0 else a 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun i ↦ a (i + 1)) (fun i hi ↦ hnn (i + 1) (by omega))
      (fun i hi ↦ hant (i + 1) (by omega))
    have hsplit : ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * a i =
        a 0 - ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * a (i + 1) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, sub_eq_add_neg, add_comm]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases m with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      exact ⟨hnn 0 (by omega), le_rfl⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih'
      have h01 : a 1 ≤ a 0 := hant 0 (by omega)
      exact ⟨by linarith [ih'.2], by linarith [ih'.1]⟩

private lemma factorial_mul_prod_Ico {a b : ℕ} (hab : a ≤ b) :
    Nat.factorial a * ∏ x ∈ Finset.Ico (a + 1) (b + 1), x = Nat.factorial b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.prod_Ico_succ_top (by omega : a + 1 ≤ b + 1), ← mul_assoc, ih (by omega),
        Nat.factorial_succ, mul_comm]

private lemma prod_Ico_shift_ge {s len : ℕ} :
    Nat.factorial len ≤ ∏ x ∈ Finset.Ico (s + 1) (s + len + 1), x := by
  have heq : ∏ x ∈ Finset.Ico (s + 1) (s + len + 1), x =
      ∏ i ∈ Finset.range len, (s + 1 + i) := by
    refine Finset.prod_bij (fun x _ ↦ x - (s + 1)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_range]
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨s + 1 + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      rw [Finset.mem_Ico] at hx
      omega
  rw [heq]
  calc Nat.factorial len
      = ∏ i ∈ Finset.range len, (i + 1) := by
          clear heq s
          induction len with
          | zero => simp
          | succ n ih => rw [Finset.prod_range_succ, ← ih, mul_comm, ← Nat.factorial_succ]
    _ ≤ ∏ i ∈ Finset.range len, (s + 1 + i) :=
        Finset.prod_le_prod fun i _ ↦ by omega

private lemma choose_succ_mul_eq {n m : ℕ} (hm : m < n) :
    (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
  have ha := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n)
  have hb := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ n)
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (n - (m + 1))))
  calc (m + 1) * n.choose (m + 1) * (m.factorial * (n - (m + 1)).factorial)
      = n.choose (m + 1) * ((m + 1) * m.factorial) * (n - (m + 1)).factorial := by ring
    _ = n.choose (m + 1) * (m + 1).factorial * (n - (m + 1)).factorial := by
          rw [← Nat.factorial_succ]
    _ = n.factorial := hb
    _ = n.choose m * m.factorial * (n - m).factorial := ha.symm
    _ = n.choose m * m.factorial * ((n - m) * (n - (m + 1)).factorial) := by
          rw [show n - m = (n - (m + 1)) + 1 by omega, Nat.factorial_succ]
    _ = (n - m) * n.choose m * (m.factorial * (n - (m + 1)).factorial) := by ring

private lemma numCosetsTerm_succ_le [hp : Fact p.Prime] (a j : ℕ)
    (hj1 : 2 * k - a ≤ j) (hj2 : j < k) :
    numCosetsTerm p k a (j + 1) ≤ numCosetsTerm p k a j := by
  set r := 2 * k - a
  have hp2 : 2 ≤ p := hp.out.two_le
  have h1 : (j + 1) * Nat.factorial j = Nat.factorial (j + 1) := (Nat.factorial_succ j).symm
  have h2 : (j + 1) * k.choose (j + 1) = (k - j) * k.choose j :=
    choose_succ_mul_eq hj2
  have h3 : (j + 1 - r) * (j + 1).choose r = (j + 1) * j.choose r := by
    have ha := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ j)
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ j + 1)
    have hpos : 0 < Nat.factorial r * Nat.factorial (j - r) :=
      Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (j - r))
    have h' : (j + 1).choose r * (j + 1 - r) = (j + 1) * j.choose r := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (j + 1).choose r * (j + 1 - r) * (Nat.factorial r * Nat.factorial (j - r))
          = (j + 1).choose r * Nat.factorial r *
              ((j + 1 - r) * Nat.factorial (j - r)) := by ring
        _ = (j + 1).choose r * Nat.factorial r * Nat.factorial (j + 1 - r) := by
              rw [show j + 1 - r = (j - r) + 1 by omega, Nat.factorial_succ]
        _ = Nat.factorial (j + 1) := hb
        _ = (j + 1) * Nat.factorial j := Nat.factorial_succ j
        _ = (j + 1) * (j.choose r * Nat.factorial r * Nat.factorial (j - r)) := by rw [ha]
        _ = (j + 1) * j.choose r * (Nat.factorial r * Nat.factorial (j - r)) := by ring
    linarith
  have hden_pos : 0 < j + 1 - r := by omega
  have hfac : Nat.factorial ((k - (j + 1)) * p) *
      ∏ x ∈ Finset.Ico ((k - (j + 1)) * p + 1) ((k - j) * p + 1), x =
      Nat.factorial ((k - j) * p) := by
    refine factorial_mul_prod_Ico ?_
    exact Nat.mul_le_mul_right p (Nat.sub_le_sub_left (Nat.le_succ j) k)
  have hprod_split : ∏ x ∈ Finset.Ico ((k - (j + 1)) * p + 1) ((k - j) * p + 1), x =
      ((k - j) * p) * ∏ x ∈ Finset.Ico ((k - (j + 1)) * p + 1) ((k - j) * p), x := by
    have hle : (k - (j + 1)) * p + 1 ≤ (k - j) * p := by
      have : (k - j) * p = (k - (j + 1)) * p + p := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.add_mul, one_mul]
      omega
    rw [Finset.prod_Ico_succ_top hle, mul_comm]
  have hprod2_ge : (k - j) * (p - 1) ≤
      ((k - j) * p - 1) * (Nat.factorial (p - 2)) := by
    have h1' : (k - j) * (p - 1) ≤ (k - j) * p - 1 := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : 1 ≤ k - j := by omega
      omega
    exact h1'.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have hico_ge : ((k - j) * p - 1) * Nat.factorial (p - 2) ≤
      ∏ x ∈ Finset.Ico ((k - (j + 1)) * p + 1) ((k - j) * p), x := by
    have hkjp : (k - j) * p = (k - (j + 1)) * p + p := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.add_mul, one_mul]
    have hlt2 : (k - (j + 1)) * p + 1 ≤ (k - j) * p - 1 := by omega
    have hlen : (k - j) * p - 1 = (k - (j + 1)) * p + (p - 2) + 1 := by omega
    conv_rhs => rw [show (k - j) * p = ((k - j) * p - 1) + 1 by omega]
    rw [Finset.prod_Ico_succ_top hlt2]
    conv_rhs => rw [mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    rw [hlen]
    exact prod_Ico_shift_ge
  have hstep : (k - j) * p * ((k - j) * (p - 1)) ≤
      ∏ x ∈ Finset.Ico ((k - (j + 1)) * p + 1) ((k - j) * p + 1), x := by
    rw [hprod_split]
    exact Nat.mul_le_mul_left _ (hprod2_ge.trans hico_ge)
  have hlhs_eq : (j + 1 - r) * numCosetsTerm p k a (j + 1) =
      Nat.factorial ((k - (j + 1)) * p) * Nat.factorial j * (k.choose j) ^ 2 *
        (p * (p - 1)) ^ j * j.choose r * ((k - j) ^ 2 * p * (p - 1)) := by
    rw [numCosetsTerm_def]
    calc (j + 1 - r) * (Nat.factorial ((k - (j + 1)) * p) * Nat.factorial (j + 1) *
          (k.choose (j + 1)) ^ 2 * (p * (p - 1)) ^ (j + 1) * (j + 1).choose r)
        = Nat.factorial ((k - (j + 1)) * p) * (Nat.factorial (j + 1)) *
            ((j + 1 - r) * (j + 1).choose r) * (k.choose (j + 1)) ^ 2 *
            ((p * (p - 1)) ^ j * (p * (p - 1))) := by rw [pow_succ]; ring
      _ = Nat.factorial ((k - (j + 1)) * p) * ((j + 1) * Nat.factorial j) *
            ((j + 1) * j.choose r) * (k.choose (j + 1)) ^ 2 *
            ((p * (p - 1)) ^ j * (p * (p - 1))) := by rw [h1, h3]
      _ = Nat.factorial ((k - (j + 1)) * p) * Nat.factorial j *
            ((j + 1) * k.choose (j + 1)) ^ 2 * (p * (p - 1)) ^ j * j.choose r *
            (p * (p - 1)) := by ring
      _ = Nat.factorial ((k - (j + 1)) * p) * Nat.factorial j * ((k - j) * k.choose j) ^ 2 *
            (p * (p - 1)) ^ j * j.choose r * (p * (p - 1)) := by rw [h2]
      _ = Nat.factorial ((k - (j + 1)) * p) * Nat.factorial j * (k.choose j) ^ 2 *
            (p * (p - 1)) ^ j * j.choose r * ((k - j) ^ 2 * p * (p - 1)) := by ring
  have hrhs_eq : numCosetsTerm p k a j =
      Nat.factorial ((k - (j + 1)) * p) * Nat.factorial j * (k.choose j) ^ 2 *
        (p * (p - 1)) ^ j * j.choose r *
        ∏ x ∈ Finset.Ico ((k - (j + 1)) * p + 1) ((k - j) * p + 1), x := by
    rw [numCosetsTerm_def, ← hfac]
    ring
  have hcmp : (j + 1 - r) * numCosetsTerm p k a (j + 1) ≤ numCosetsTerm p k a j := by
    rw [hlhs_eq, hrhs_eq]
    refine Nat.mul_le_mul_left _ ?_
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hstep
  exact (Nat.le_mul_of_pos_left _ hden_pos).trans hcmp

/-- Leading-term alternating-sum upper bound on `f(a; k)`: for all prime `p` and `k, a`,
`f(a; k) ≤ ((a - k) * p)! * (2 * k - a)! * \binom{k}{2k - a}^2 * (p * (p - 1))^(2k - a) / p^a`.
-/
theorem doubleCosetCount_le [hp : Fact p.Prime] (a : ℕ) :
    (doubleCosetCount p k a : ℝ) ≤
      (1 / (p : ℝ) ^ a) *
        (Nat.factorial ((a - k) * p) * Nat.factorial (2 * k - a) *
          (k.choose (2 * k - a)) ^ 2 * (p * (p - 1)) ^ (2 * k - a) : ℕ) := by
  by_cases ha : k ≤ a ∧ a ≤ 2 * k
  · obtain ⟨ha1, ha2⟩ := ha
    set r := 2 * k - a
    have hm : k - r = a - k := by omega
    have hz : (p ^ a : ℤ) * (doubleCosetCount p k a : ℤ) =
        ∑ i ∈ Finset.range (k - r + 1),
          (-1 : ℤ) ^ i * (numCosetsTerm p k a (r + i) : ℤ) := by
      rw [pow_mul_doubleCosetCount_eq_sum p k ha1 ha2]
      refine Finset.sum_bij (fun j _ ↦ j - r) ?_ ?_ ?_ (fun j hj ↦ ?_)
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨r + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hj
        have hrr : r + (j - r) = j := by omega
        rw [hrr]
    have hbound := int_alternating_range_bounds (k - r + 1)
      (fun i ↦ (numCosetsTerm p k a (r + i) : ℤ))
      (fun _ _ ↦ Int.natCast_nonneg _)
      (fun i hi ↦ by
        exact_mod_cast numCosetsTerm_succ_le p k a (r + i) (by omega) (by omega))
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero] at hbound
    have hle_nat : p ^ a * doubleCosetCount p k a ≤ numCosetsTerm p k a r := by
      exact_mod_cast (hz ▸ hbound.2 : (p ^ a : ℤ) * (doubleCosetCount p k a : ℤ) ≤
        (numCosetsTerm p k a r : ℤ))
    have hcast : ((p ^ a * doubleCosetCount p k a : ℕ) : ℝ) ≤
        ((numCosetsTerm p k a r : ℕ) : ℝ) := by exact_mod_cast hle_nat
    rw [numCosetsTerm_def, hm, Nat.choose_self, mul_one] at hcast
    have hp0 : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hp.out.pos) a
    rw [Nat.cast_mul, Nat.cast_pow] at hcast
    calc (doubleCosetCount p k a : ℝ)
        = (1 / (p : ℝ) ^ a) * ((p : ℝ) ^ a * (doubleCosetCount p k a : ℝ)) := by
            field_simp [hp0.ne']
      _ ≤ (1 / (p : ℝ) ^ a) *
            ((Nat.factorial ((a - k) * p) * Nat.factorial r *
              (k.choose r) ^ 2 * (p * (p - 1)) ^ r : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcast (by positivity)
  · rw [doubleCosetCount_eq_zero_of_not_mem_Icc p k ha, Nat.cast_zero]
    positivity

/-- Bounds on the number `f(2 * k; k)` of maximal-size double cosets: for prime `p`,
`((k * p)! / p ^ (2 * k)) * (1 - 1 / (p - 2)!) ≤ f(2 * k; k) ≤ (k * p)! / p ^ (2 * k)`. -/
theorem doubleCosetCount_top_bounds [hp : Fact p.Prime] :
    ((Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k)) * (1 - 1 / (Nat.factorial (p - 2) : ℝ)) ≤
        (doubleCosetCount p k (2 * k) : ℝ) ∧
      (doubleCosetCount p k (2 * k) : ℝ) ≤
        (Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) ^ (2 * k) := pow_pos (Nat.cast_pos.mpr hp.out.pos) (2 * k)
  have hup : (doubleCosetCount p k (2 * k) : ℝ) ≤
      (Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k) := by
    have h := doubleCosetCount_le p k (2 * k)
    rw [show 2 * k - k = k by omega, Nat.sub_self, Nat.factorial_zero, Nat.choose_zero_right,
      pow_zero, one_pow, mul_one, mul_one, mul_one, one_div_mul_eq_div] at h
    exact h
  refine ⟨?_, hup⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hz := pow_mul_doubleCosetCount_eq_sum p 0 (a := 0) le_rfl le_rfl
    simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, numCosetsTerm_def, Nat.zero_mul, Nat.factorial_zero, Nat.choose_self,
      mul_one, one_pow, Nat.cast_one] at hz
    have h1 : (doubleCosetCount p 0 0 : ℝ) = 1 := by exact_mod_cast hz
    rw [h1]
    simp only [zero_mul, Nat.factorial_zero, Nat.cast_one, mul_zero, pow_zero, div_one, one_mul,
      sub_le_self_iff]
    positivity
  · have hsum : (p ^ (2 * k) : ℤ) * (doubleCosetCount p k (2 * k) : ℤ) =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (numCosetsTerm p k (2 * k) i : ℤ) := by
      have hz := pow_mul_doubleCosetCount_eq_sum p k (a := 2 * k) (by omega) le_rfl
      rw [Nat.sub_self] at hz
      have hIcc : Finset.Icc 0 k = Finset.range (k + 1) := by
        ext x
        simp
      rwa [hIcc] at hz
    have hsplit : ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * (numCosetsTerm p k (2 * k) i : ℤ) =
        (numCosetsTerm p k (2 * k) 0 : ℤ) -
          ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (numCosetsTerm p k (2 * k) (i + 1) : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, sub_eq_add_neg, add_comm]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    have hbd := int_alternating_range_bounds k
      (fun i ↦ (numCosetsTerm p k (2 * k) (i + 1) : ℤ))
      (fun _ _ ↦ Int.natCast_nonneg _)
      (fun i hi ↦ by
        exact_mod_cast numCosetsTerm_succ_le p k (2 * k) (i + 1)
          (by omega : 2 * k - 2 * k ≤ i + 1) (by omega))
    have hk_ne : k ≠ 0 := hkpos.ne'
    simp only [hk_ne, ↓reduceIte, zero_add] at hbd
    have hlow_int : (numCosetsTerm p k (2 * k) 0 : ℤ) - (numCosetsTerm p k (2 * k) 1 : ℤ) ≤
        (p ^ (2 * k) : ℤ) * (doubleCosetCount p k (2 * k) : ℤ) := by
      rw [hsum, hsplit]
      linarith [hbd.2]
    have h0_eq : numCosetsTerm p k (2 * k) 0 = Nat.factorial (k * p) := by
      simp [numCosetsTerm_def]
    have h1_eq : numCosetsTerm p k (2 * k) 1 =
        Nat.factorial ((k - 1) * p) * k ^ 2 * (p * (p - 1)) := by
      simp [numCosetsTerm_def]
    have hfac_cmp : numCosetsTerm p k (2 * k) 1 * Nat.factorial (p - 2) ≤
        numCosetsTerm p k (2 * k) 0 := by
      rw [h0_eq, h1_eq]
      have hfac := factorial_mul_prod_Ico (a := (k - 1) * p) (b := k * p)
        (Nat.mul_le_mul_right p (Nat.sub_le k 1))
      rw [← hfac]
      have hkp_eq : k * p = (k - 1) * p + p := by
        conv_lhs => rw [show k = k - 1 + 1 by omega, Nat.add_mul, one_mul]
      have hsplit1 : ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p + 1), x =
          (k * p) * ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p), x := by
        rw [Finset.prod_Ico_succ_top (by omega), mul_comm]
      have hsplit2 : ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p), x =
          (k * p - 1) * ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p - 1), x := by
        conv_lhs => rw [show k * p = (k * p - 1) + 1 by omega]
        rw [Finset.prod_Ico_succ_top (by omega), mul_comm]
      have hlen : k * p - 1 = (k - 1) * p + (p - 2) + 1 := by omega
      have hk_p : k * (p - 1) ≤ k * p - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have htail : Nat.factorial (p - 2) ≤
          ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p - 1), x := by
        rw [hlen]
        exact prod_Ico_shift_ge
      calc Nat.factorial ((k - 1) * p) * k ^ 2 * (p * (p - 1)) * Nat.factorial (p - 2)
          = Nat.factorial ((k - 1) * p) * ((k * p) * ((k * (p - 1)) * Nat.factorial (p - 2))) := by
              ring
        _ ≤ Nat.factorial ((k - 1) * p) * ((k * p) * ((k * p - 1) *
              ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p - 1), x)) := by
              gcongr
        _ = Nat.factorial ((k - 1) * p) *
              ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p + 1), x := by
              rw [hsplit1, hsplit2]
    have hlow_real : (Nat.factorial (k * p) : ℝ) -
        (Nat.factorial (k * p) : ℝ) / (Nat.factorial (p - 2) : ℝ) ≤
        (p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ) := by
      have hfpos : (0 : ℝ) < (Nat.factorial (p - 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h1r : (numCosetsTerm p k (2 * k) 1 : ℝ) ≤
          (Nat.factorial (k * p) : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
        rw [le_div_iff₀ hfpos]
        exact_mod_cast (h0_eq ▸ hfac_cmp)
      have hr : (numCosetsTerm p k (2 * k) 0 : ℝ) - (numCosetsTerm p k (2 * k) 1 : ℝ) ≤
          (p : ℝ) ^ (2 * k) * (doubleCosetCount p k (2 * k) : ℝ) := by exact_mod_cast hlow_int
      rw [h0_eq] at hr
      linarith
    have hsub_eq : (Nat.factorial (k * p) : ℝ) * (1 - 1 / (Nat.factorial (p - 2) : ℝ)) =
        (Nat.factorial (k * p) : ℝ) -
          (Nat.factorial (k * p) : ℝ) / (Nat.factorial (p - 2) : ℝ) := by ring
    rw [div_mul_eq_mul_div, hsub_eq, div_le_iff₀ hp0, mul_comm _ ((p : ℝ) ^ (2 * k))]
    exact hlow_real

/-- Sylow-invariant version of the maximal-size double-coset bounds for any `P : Sylow p S_{pk}`
when `k < p`. -/
theorem sylow_doubleCosetCount_top_bounds [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    ((Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k)) * (1 - 1 / (Nat.factorial (p - 2) : ℝ)) ≤
        (doubleCosetCountFor p k (P : Subgroup _) (2 * k) : ℝ) ∧
      (doubleCosetCountFor p k (P : Subgroup _) (2 * k) : ℝ) ≤
        (Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k) := by
  rw [doubleCosetCountFor_sylow_eq p k hk P]
  exact doubleCosetCount_top_bounds p k

/-- For prime `p ≥ 5`, there exists at least one maximal-size double coset:
`0 < doubleCosetCount p k (2 * k)`. -/
theorem doubleCosetCount_top_pos [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    0 < doubleCosetCount p k (2 * k) := by
  have hlow := (doubleCosetCount_top_bounds p k).1
  have hfac : 6 ≤ Nat.factorial (p - 2) := by
    calc 6 = Nat.factorial 3 := by decide
      _ ≤ Nat.factorial (p - 2) := Nat.factorial_le (by omega)
  have hnum : (0 : ℝ) < 1 - 1 / (Nat.factorial (p - 2) : ℝ) := by
    have : (6 : ℝ) ≤ (Nat.factorial (p - 2) : ℝ) := by exact_mod_cast hfac
    have : 1 / (Nat.factorial (p - 2) : ℝ) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hkp : (0 : ℝ) < (Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr hp.out.pos) _)
  exact_mod_cast lt_of_lt_of_le (mul_pos hkp hnum) hlow

private lemma two_pow_two_le_factorial_sub_two {p : ℕ} (hp11 : 11 ≤ p) :
    p ^ 2 ≤ Nat.factorial (p - 2) := by
  induction p, hp11 using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ p hp ih =>
    have hstep : Nat.factorial (p + 1 - 2) = (p - 1) * Nat.factorial (p - 2) := by
      rw [show p + 1 - 2 = (p - 2) + 1 by omega, Nat.factorial_succ,
        show p - 2 + 1 = p - 1 by omega]
    rw [hstep]
    have hmul : (p + 1) ^ 2 ≤ (p - 1) * p ^ 2 := by
      zify [show 1 ≤ p by omega]
      nlinarith
    exact hmul.trans (Nat.mul_le_mul_left (p - 1) ih)

/-- Uniform upper bound on non-maximal double-coset counts: for prime `p ≥ 11`, `k < p`, and
`k ≤ a < 2 * k`, `f(a; k) ≤ ((k - 1) * p)! * k ^ 2 * (p - 1) / p ^ (2 * k - 2)`. -/
theorem doubleCosetCount_le_of_lt [hp : Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    {a : ℕ} (ha1 : k ≤ a) (ha2 : a < 2 * k) :
    (doubleCosetCount p k a : ℝ) ≤
      (1 / (p : ℝ) ^ (2 * k - 2)) *
        ((Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) : ℕ) : ℝ) := by
  let L : ℕ → ℝ := fun m ↦
    (1 / (p : ℝ) ^ m) * ((Nat.factorial ((m - k) * p) * Nat.factorial (2 * k - m) *
      (k.choose (2 * k - m)) ^ 2 * (p * (p - 1)) ^ (2 * k - m) : ℕ) : ℝ)
  have hmono : ∀ m, k ≤ m → m + 1 < 2 * k → L m ≤ L (m + 1) := by
    intro m hm1 hm2
    have hmk_eq : (m + 1 - k) * p = (m - k) * p + p := by
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.add_mul, one_mul]
    have hfac_lt : (m - k) * p < (m + 1 - k) * p := by
      rw [hmk_eq]
      exact Nat.lt_add_of_pos_right hp.out.pos
    have hfac_eq := factorial_mul_prod_Ico hfac_lt.le
    have hprod_split : ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p + 1), x =
        ((m + 1 - k) * p) *
          ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p), x := by
      rw [Finset.prod_Ico_succ_top hfac_lt, mul_comm]
    have hlen : (m + 1 - k) * p = (m - k) * p + (p - 1) + 1 := by omega
    have hprod_ge : (m + 1 - k) * p * Nat.factorial (p - 1) ≤
        ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p + 1), x := by
      rw [hprod_split]
      refine Nat.mul_le_mul_left _ ?_
      rw [hlen]
      exact prod_Ico_shift_ge
    set r := 2 * k - m
    have hr_ge : 2 ≤ r := by omega
    have hrm1 : 2 * k - (m + 1) = r - 1 := by omega
    have hr_eq : Nat.factorial r = r * Nat.factorial (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ]
      rw [show r - 1 + 1 = r by omega]
    have hch : r * k.choose r = (m + 1 - k) * k.choose (r - 1) := by
      have h1 := choose_succ_mul_eq (by omega : r - 1 < k)
      rw [show r - 1 + 1 = r by omega, show k - (r - 1) = m + 1 - k by omega] at h1
      exact h1
    have hp2_le : p ^ 2 ≤ Nat.factorial (p - 2) := two_pow_two_le_factorial_sub_two hp11
    have hsub_le : (m + 1 - k) ^ 2 * p ^ 2 * (p - 1) ≤
        r * ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p + 1), x := by
      have hm_le_p : m + 1 - k ≤ p := by omega
      have hr1 : 1 ≤ r := by omega
      have hfac_p1 : (p - 1) * Nat.factorial (p - 2) = Nat.factorial (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ]
      calc (m + 1 - k) ^ 2 * p ^ 2 * (p - 1)
          = (m + 1 - k) * p * ((m + 1 - k) * p * (p - 1)) := by ring
        _ ≤ (m + 1 - k) * p * (p * p * (p - 1)) := by gcongr
        _ = (m + 1 - k) * p * (p ^ 2 * (p - 1)) := by ring
        _ ≤ (m + 1 - k) * p * (Nat.factorial (p - 2) * (p - 1)) := by gcongr
        _ = (m + 1 - k) * p * Nat.factorial (p - 1) := by
            rw [mul_comm (Nat.factorial (p - 2)), hfac_p1]
        _ ≤ r * ((m + 1 - k) * p * Nat.factorial (p - 1)) := Nat.le_mul_of_pos_left _ hr1
        _ ≤ r * ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p + 1), x :=
            Nat.mul_le_mul_left r hprod_ge
    have hbig_nat :
        Nat.factorial ((m - k) * p) * Nat.factorial r * (k.choose r) ^ 2 * (p * (p - 1)) ^ r *
          r * p ^ (m + 1) ≤
        Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
          (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) * r * p ^ m := by
      have h_pow_r : (p * (p - 1)) ^ r = (p * (p - 1)) ^ (r - 1) * (p * (p - 1)) := by
        rw [← pow_succ, show r - 1 + 1 = r by omega]
      calc Nat.factorial ((m - k) * p) * Nat.factorial r * (k.choose r) ^ 2 *
            (p * (p - 1)) ^ r * r * p ^ (m + 1)
          = Nat.factorial ((m - k) * p) * (r * Nat.factorial (r - 1)) * (k.choose r) ^ 2 *
              ((p * (p - 1)) ^ (r - 1) * (p * (p - 1))) * r * (p ^ m * p) := by
              rw [hr_eq, h_pow_r, pow_succ p m]
        _ = Nat.factorial ((m - k) * p) * Nat.factorial (r - 1) * (r * k.choose r) ^ 2 *
              (p * (p - 1)) ^ (r - 1) * (p ^ 2 * (p - 1)) * p ^ m := by ring
        _ = Nat.factorial ((m - k) * p) * Nat.factorial (r - 1) *
              ((m + 1 - k) * k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) *
              (p ^ 2 * (p - 1)) * p ^ m := by rw [hch]
        _ = Nat.factorial ((m - k) * p) * Nat.factorial (r - 1) * (k.choose (r - 1)) ^ 2 *
              (p * (p - 1)) ^ (r - 1) * ((m + 1 - k) ^ 2 * p ^ 2 * (p - 1)) * p ^ m := by ring
        _ ≤ Nat.factorial ((m - k) * p) * Nat.factorial (r - 1) * (k.choose (r - 1)) ^ 2 *
              (p * (p - 1)) ^ (r - 1) *
              (r * ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p + 1), x) * p ^ m := by
              gcongr
        _ = (Nat.factorial ((m - k) * p) *
              ∏ x ∈ Finset.Ico ((m - k) * p + 1) ((m + 1 - k) * p + 1), x) *
              Nat.factorial (r - 1) * (k.choose (r - 1)) ^ 2 *
              (p * (p - 1)) ^ (r - 1) * r * p ^ m := by ring
        _ = Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
              (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) * r * p ^ m := by rw [hfac_eq]
    have hbig_real :
        ((Nat.factorial ((m - k) * p) * Nat.factorial r * (k.choose r) ^ 2 *
          (p * (p - 1)) ^ r : ℕ) : ℝ) * (r : ℝ) * (p : ℝ) ^ (m + 1) ≤
        ((Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
          (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) : ℕ) : ℝ) * (r : ℝ) *
          (p : ℝ) ^ m := by
      exact_mod_cast hbig_nat
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp.out.pos) m
    have hpm1_pos : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.mpr hp.out.pos) (m + 1)
    dsimp only [L]
    rw [hrm1]
    have hmul_le :
        (r : ℝ) * (p : ℝ) ^ (m + 1) *
          ((1 / (p : ℝ) ^ m) * ((Nat.factorial ((m - k) * p) * Nat.factorial r *
            (k.choose r) ^ 2 * (p * (p - 1)) ^ r : ℕ) : ℝ)) ≤
        (r : ℝ) * (p : ℝ) ^ (m + 1) *
          ((1 / (p : ℝ) ^ (m + 1)) * ((Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
            (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) : ℕ) : ℝ)) := by
      have hL : (r : ℝ) * (p : ℝ) ^ (m + 1) *
          ((1 / (p : ℝ) ^ m) * ((Nat.factorial ((m - k) * p) * Nat.factorial r *
            (k.choose r) ^ 2 * (p * (p - 1)) ^ r : ℕ) : ℝ)) =
          ((Nat.factorial ((m - k) * p) * Nat.factorial r * (k.choose r) ^ 2 *
            (p * (p - 1)) ^ r : ℕ) : ℝ) * (r : ℝ) * (p : ℝ) := by
        rw [pow_succ]
        field_simp [hpm_pos.ne']
      have hR : (r : ℝ) * (p : ℝ) ^ (m + 1) *
          ((1 / (p : ℝ) ^ (m + 1)) * ((Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
            (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) : ℕ) : ℝ)) =
          ((Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
            (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) : ℕ) : ℝ) * (r : ℝ) := by
        field_simp [hpm1_pos.ne']
      rw [hL, hR]
      rw [pow_succ (p : ℝ) m] at hbig_real
      have hdiv : ((Nat.factorial ((m - k) * p) * Nat.factorial r * (k.choose r) ^ 2 *
            (p * (p - 1)) ^ r : ℕ) : ℝ) * (r : ℝ) * (p : ℝ) * (p : ℝ) ^ m ≤
          ((Nat.factorial ((m + 1 - k) * p) * Nat.factorial (r - 1) *
            (k.choose (r - 1)) ^ 2 * (p * (p - 1)) ^ (r - 1) : ℕ) : ℝ) * (r : ℝ) *
            (p : ℝ) ^ m := by linarith
      exact le_of_mul_le_mul_right hdiv hpm_pos
    exact le_of_mul_le_mul_left hmul_le (mul_pos hr_pos hpm1_pos)
  have hchain : ∀ m, k ≤ m → m ≤ 2 * k - 1 → L m ≤ L (2 * k - 1) := by
    intro m hm1 hm2
    have hdiff : ∀ d, m + d ≤ 2 * k - 1 → L m ≤ L (m + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        exact (ih (by omega)).trans (hmono (m + d) (by omega) (by omega))
    have h := hdiff (2 * k - 1 - m) (by omega)
    rwa [Nat.add_sub_cancel' hm2] at h
  have hLa : (doubleCosetCount p k a : ℝ) ≤ L a := doubleCosetCount_le p k a
  have htop := hchain a ha1 (by omega)
  have hval : L (2 * k - 1) =
      (1 / (p : ℝ) ^ (2 * k - 2)) * ((Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) : ℕ) : ℝ) := by
    dsimp only [L]
    have h1 : 2 * k - 1 - k = k - 1 := by omega
    have h2 : 2 * k - (2 * k - 1) = 1 := by omega
    have h2k1 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [h1, h2, Nat.factorial_one, Nat.choose_one_right, pow_one, h2k1, pow_succ]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    push_cast
    field_simp [hp0]
  exact hLa.trans (htop.trans_eq hval)

/-- Uniform ratio bound between non-maximal and maximal double-coset counts: for prime `p ≥ 11`,
`k < p`, and `k ≤ a < 2 * k`, `f(a; k) / f(2 * k; k) ≤ 2 * p ^ 3 / (p - 1)!`. -/
theorem doubleCosetCount_div_top_le [hp : Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    {a : ℕ} (ha1 : k ≤ a) (ha2 : a < 2 * k) :
    (doubleCosetCount p k a : ℝ) / (doubleCosetCount p k (2 * k) : ℝ) ≤
      (2 * (p : ℝ) ^ 3) / (Nat.factorial (p - 1) : ℝ) := by
  have hkpos : 0 < k := by omega
  have hp5 : 5 ≤ p := by omega
  have htop_pos : (0 : ℝ) < (doubleCosetCount p k (2 * k) : ℝ) := by
    exact_mod_cast doubleCosetCount_top_pos p k hp5
  have h1 : (doubleCosetCount p k a : ℝ) ≤
      (1 / (p : ℝ) ^ (2 * k - 2)) * ((Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) : ℕ) : ℝ) :=
    doubleCosetCount_le_of_lt p k hp11 hk ha1 ha2
  have htop_bd := (doubleCosetCount_top_bounds p k).1
  have hfac_sub : (2 : ℝ) ≤ (Nat.factorial (p - 2) : ℝ) := by
    have : 2 ≤ Nat.factorial (p - 2) := by
      calc 2 = Nat.factorial 2 := by norm_num
        _ ≤ Nat.factorial (p - 2) := Nat.factorial_le (by omega)
    exact_mod_cast this
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (Nat.factorial (p - 2) : ℝ) := by
    have : 1 / (Nat.factorial (p - 2) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hfac_sub
    linarith
  have htop_half :
      (Nat.factorial (k * p) : ℝ) / (2 * (p : ℝ) ^ (2 * k)) ≤
        (doubleCosetCount p k (2 * k) : ℝ) := by
    calc (Nat.factorial (k * p) : ℝ) / (2 * (p : ℝ) ^ (2 * k))
        = ((Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k)) * (1 / 2) := by ring
      _ ≤ ((Nat.factorial (k * p) : ℝ) / (p : ℝ) ^ (2 * k)) *
            (1 - 1 / (Nat.factorial (p - 2) : ℝ)) := by
            gcongr
      _ ≤ (doubleCosetCount p k (2 * k) : ℝ) := htop_bd
  have hfac_prod : Nat.factorial ((k - 1) * p) *
      ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p + 1), x = Nat.factorial (k * p) :=
    factorial_mul_prod_Ico (Nat.mul_le_mul_right p (Nat.sub_le k 1))
  have hkp_eq : k * p = (k - 1) * p + p := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, Nat.add_mul, one_mul]
  have hsplit : ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p + 1), x =
      (k * p) * ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p), x := by
    rw [Finset.prod_Ico_succ_top (by omega), mul_comm]
  have htail : Nat.factorial (p - 1) ≤ ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p), x := by
    have hlen : k * p = (k - 1) * p + (p - 1) + 1 := by omega
    rw [hlen]
    exact prod_Ico_shift_ge
  have hnat_bound :
      Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) * p ^ 2 * Nat.factorial (p - 1) ≤
        p ^ 3 * Nat.factorial (k * p) := by
    calc Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) * p ^ 2 * Nat.factorial (p - 1)
        = Nat.factorial ((k - 1) * p) * ((k * p) * Nat.factorial (p - 1)) *
            (p * k * (p - 1)) := by ring
      _ ≤ Nat.factorial ((k - 1) * p) *
            ((k * p) * ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p), x) *
            (p * p * p) := by
            gcongr
            exact Nat.sub_le p 1
      _ = (Nat.factorial ((k - 1) * p) *
            ∏ x ∈ Finset.Ico ((k - 1) * p + 1) (k * p + 1), x) * p ^ 3 := by
            rw [hsplit]; ring
      _ = p ^ 3 * Nat.factorial (k * p) := by rw [hfac_prod, mul_comm]
  have hnat_real :
      ((Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) : ℕ) : ℝ) * (p : ℝ) ^ 2 *
          (Nat.factorial (p - 1) : ℝ) ≤
        (p : ℝ) ^ 3 * (Nat.factorial (k * p) : ℝ) := by exact_mod_cast hnat_bound
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hfac_p1_pos : (0 : ℝ) < (Nat.factorial (p - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp2k_eq : (p : ℝ) ^ (2 * k) = (p : ℝ) ^ (2 * k - 2) * (p : ℝ) ^ 2 := by
    rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
  rw [div_le_div_iff₀ htop_pos hfac_p1_pos]
  calc (doubleCosetCount p k a : ℝ) * (Nat.factorial (p - 1) : ℝ)
      ≤ ((1 / (p : ℝ) ^ (2 * k - 2)) *
            ((Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) : ℕ) : ℝ)) *
          (Nat.factorial (p - 1) : ℝ) := mul_le_mul_of_nonneg_right h1 hfac_p1_pos.le
    _ = (((Nat.factorial ((k - 1) * p) * k ^ 2 * (p - 1) : ℕ) : ℝ) * (p : ℝ) ^ 2 *
          (Nat.factorial (p - 1) : ℝ)) / (p : ℝ) ^ (2 * k) := by
          rw [hp2k_eq]
          field_simp [hp_pos.ne']
    _ ≤ ((p : ℝ) ^ 3 * (Nat.factorial (k * p) : ℝ)) / (p : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_right hnat_real (by positivity)
    _ = 2 * (p : ℝ) ^ 3 * ((Nat.factorial (k * p) : ℝ) / (2 * (p : ℝ) ^ (2 * k))) := by ring
    _ ≤ 2 * (p : ℝ) ^ 3 * (doubleCosetCount p k (2 * k) : ℝ) :=
          mul_le_mul_of_nonneg_left htop_half (by positivity)

/-- Concentration of double cosets at maximal size: for prime `p ≥ 11` and `k < p`, with
`Z = totalDoubleCosetCount p k (sylowBlockSubgroup p k)`,
`Z * (1 - 2 * p ^ 4 / (p - 1)!) ≤ f(2 * k; k) ≤ Z`. -/
theorem doubleCosetCount_top_div_total_bounds [hp : Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p) :
    let Z := totalDoubleCosetCount p k (sylowBlockSubgroup p k)
    (Z : ℝ) * (1 - 2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ)) ≤
        (doubleCosetCount p k (2 * k) : ℝ) ∧
      (doubleCosetCount p k (2 * k) : ℝ) ≤ (Z : ℝ) := by
  dsimp only
  set Z := totalDoubleCosetCount p k (sylowBlockSubgroup p k)
  have hZ : Z = ∑ a ∈ Finset.Icc k (2 * k), doubleCosetCount p k a :=
    totalDoubleCosetCount_eq_sum_Icc p k
  have h2k_mem : 2 * k ∈ Finset.Icc k (2 * k) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hle_Z : doubleCosetCount p k (2 * k) ≤ Z := by
    rw [hZ]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h2k_mem
  refine ⟨?_, by exact_mod_cast hle_Z⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hz := pow_mul_doubleCosetCount_eq_sum p 0 (a := 0) le_rfl le_rfl
    simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, numCosetsTerm_def, Nat.zero_mul, Nat.factorial_zero, Nat.choose_self,
      mul_one, one_pow, Nat.cast_one] at hz
    have h0 : doubleCosetCount p 0 0 = 1 := by exact_mod_cast hz
    rw [hZ]
    simp only [mul_zero, Finset.Icc_self, Finset.sum_singleton, h0, Nat.cast_one, one_mul]
    exact sub_le_self _ (by positivity)
  · have hsplit : Finset.Icc k (2 * k) = insert (2 * k) (Finset.Ico k (2 * k)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot : 2 * k ∉ Finset.Ico k (2 * k) := by simp
    have hZ_split : (Z : ℝ) =
        (doubleCosetCount p k (2 * k) : ℝ) +
          ∑ a ∈ Finset.Ico k (2 * k), (doubleCosetCount p k a : ℝ) := by
      rw [hZ, hsplit, Finset.sum_insert hnot]
      push_cast; rfl
    have hp5 : 5 ≤ p := by omega
    have htop_pos : (0 : ℝ) < (doubleCosetCount p k (2 * k) : ℝ) := by
      exact_mod_cast doubleCosetCount_top_pos p k hp5
    have hterm : ∀ a ∈ Finset.Ico k (2 * k),
        (doubleCosetCount p k a : ℝ) ≤
          (2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) * (doubleCosetCount p k (2 * k) : ℝ) := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      exact (div_le_iff₀ htop_pos).mp (doubleCosetCount_div_top_le p k hp11 hk ha.1 ha.2)
    have hsum_le :
        ∑ a ∈ Finset.Ico k (2 * k), (doubleCosetCount p k a : ℝ) ≤
          (k : ℝ) * ((2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) *
            (doubleCosetCount p k (2 * k) : ℝ)) := by
      calc ∑ a ∈ Finset.Ico k (2 * k), (doubleCosetCount p k a : ℝ)
          ≤ ∑ _a ∈ Finset.Ico k (2 * k),
              (2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) *
                (doubleCosetCount p k (2 * k) : ℝ) := Finset.sum_le_sum hterm
        _ = (Finset.Ico k (2 * k)).card •
              ((2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) *
                (doubleCosetCount p k (2 * k) : ℝ)) := Finset.sum_const _
        _ = (k : ℝ) * ((2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) *
              (doubleCosetCount p k (2 * k) : ℝ)) := by
              rw [nsmul_eq_mul, Nat.card_Ico, show 2 * k - k = k by omega]
    have hkp : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk.le
    have hf_le_Z : (doubleCosetCount p k (2 * k) : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hle_Z
    have htail :
        (k : ℝ) * ((2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) *
          (doubleCosetCount p k (2 * k) : ℝ)) ≤
          (Z : ℝ) * (2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ)) := by
      calc (k : ℝ) * ((2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) *
            (doubleCosetCount p k (2 * k) : ℝ))
          ≤ (p : ℝ) * ((2 * (p : ℝ) ^ 3 / (Nat.factorial (p - 1) : ℝ)) * (Z : ℝ)) := by gcongr
        _ = (Z : ℝ) * (2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ)) := by ring
    linarith

/-- Sylow-invariant version of `doubleCosetCount_top_div_total_bounds` for any `P : Sylow p S_{pk}`
when `p ≥ 11` and `k < p`. -/
theorem sylow_doubleCosetCount_top_div_total_bounds [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    let Z := totalDoubleCosetCount p k (P : Subgroup _)
    (Z : ℝ) * (1 - 2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ)) ≤
        (doubleCosetCountFor p k (P : Subgroup _) (2 * k) : ℝ) ∧
      (doubleCosetCountFor p k (P : Subgroup _) (2 * k) : ℝ) ≤ (Z : ℝ) := by
  dsimp only
  rw [totalDoubleCosetCount_sylow_eq p k hk P, doubleCosetCountFor_sylow_eq p k hk P]
  exact doubleCosetCount_top_div_total_bounds p k hp11 hk

end SizeBounds

end Papers.arxiv_2511_01058
