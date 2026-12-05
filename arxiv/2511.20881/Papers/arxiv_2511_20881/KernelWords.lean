module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Ernest Bognini, Hamdi Ammar, "A new
   factorization of the generalized period-doubling sequences through kernel words and gaps
   sequences", arXiv:2511.20881 (v1), https://arxiv.org/abs/2511.20881. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20881.Palindromes

/-!
# Kernel Numbers, Kernel Words, and the Binary Kernel-Word Factorization

Kernel numbers, kernel words, exact occurrence laws, non-infix and injectivity properties, and the
unique binary kernel-word factorization of `genPeriodDoublingSeq 2` from K. Ernest Bognini and
Hamdi Ammar, *A new factorization of the generalized period-doubling sequences through kernel words
and gaps sequences* (`arXiv:2511.20881v1`), Section 4.1 (`\label{subsec4.1}`, lines 406–469) and
Section 4.2.1 (`\label{subsubsec4.2.1}`, lines 473–485).

## Main declarations

- `kernelNum`, `kernelNum_step`, `mul_kernelNum_sub_one`: order-`k` kernel numbers, `1`-step
  recurrence, positivity, monotonicity, dyadic bound, and closed form.
- `kernelWord`, `kernelWordLiteralParity`, `length_kernelWord`, `palindrome_kernelWord`,
  `isFactorOfInf_kernelWord`: kernel words of `genPeriodDoublingSeq k` and parity comparison.
- `kernelFirstOcc`, `kernelSecondOcc`, `mem_occSet_kernelWord_iff`, `infSlice_kernelFirstOcc`,
  `nthOccurrence_kernelWord_one`, `nthOccurrence_kernelWord_two`, `not_isInfix_kernelWord_succ`,
  `kernelWord_injective_on`, `example1_three_kernelWords_and_nums`: exact occurrences and `k = 3`.
- `infWordProd_kernelWord_two`, `factorGap_kernelWord_two_one`,
  `le_of_infSlice_kernelFirstOcc_eq_kernelWord`,
  `eq_succ_of_strictMono_infWordProd_kernelWord_two`: unique binary kernel-word factorization.

## Source correspondence

- `\label{subsec4.1}`, `\label{19}` (Section 4.1, Definitions 2–3 and
  Example 1, lines 406–469): `kernelNum`, `kernelNum_zero`, `kernelNum_of_le`, `kernelNum_rec`,
  `kernelNum_step`, `mul_kernelNum_sub_one`, `kernelWord`, `kernelWordLiteralParity`,
  `kernelWord_two_eq_kernelWordLiteralParity`, `length_kernelWordLiteralParity_four_seven_ne`,
  `length_kernelWordLiteralParity_three_nine_ne`, `length_kernelWord`, `palindrome_kernelWord`,
  `isFactorOfInf_kernelWord`, `example1_three_kernelWords_and_nums`.
- `\label{subsubsec4.2.1}` (Section 4.2.1, Proposition 2, lines 473–485):
  `not_isInfix_kernelWord_succ`, `kernelFirstOcc_two_succ`, `flatMap_kernelWord_two_eq_infPrefix`,
  `infWordProd_kernelWord_two`, `factorGap_kernelWord_two_one`,
  `le_of_infSlice_kernelFirstOcc_eq_kernelWord`, `eq_succ_of_strictMono_infWordProd_kernelWord_two`.

## Formalization Notes

- In `\label{19}` (Section 4.1, Definition 3, lines 432–438 of `arXiv:2511.20881v1`), the recursive
  clause for $i > k + 2$ writes $0^{-1} s_k(R_{i-1})$ if $i$ is even and $s_k(R_{i-1})0$ otherwise.
  For $k = 2$ this matches $i \not\equiv 1 \pmod k$ vs $i \equiv 1 \pmod k$
  (`kernelWord_two_eq_kernelWordLiteralParity`), whereas for $k \ge 3$ matching $|R_i| = r_i$
  against Definition 2, Definition 8, Theorem 5, Lemma 3, Proposition 3, and Example 3 requires
  branching on
  $i \equiv 1 \pmod k$ vs $i \not\equiv 1 \pmod k$ (`kernelWord`, `length_kernelWord`), witnessed by
  `length_kernelWordLiteralParity_four_seven_ne` and `length_kernelWordLiteralParity_three_nine_ne`.
-/

public section

namespace Papers.arxiv_2511_20881

open List InfiniteWord TauCeti

/-! ### 1. Kernel Numbers and Their Order-`k` and `1`-Step Recurrences -/

private lemma succ_mod_eq_one_iff_dvd {k n : ℕ} (hk : 2 ≤ k) : (n + 1) % k = 1 ↔ k ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  have := Nat.mod_lt n (by omega : 0 < k)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]⟩
  by_cases hlt : n % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [show n % k + 1 = k by omega, Nat.mod_self] at h; omega
private lemma not_dvd_succ_of_dvd {k n : ℕ} (hk : 2 ≤ k) (hdvd : k ∣ n) : ¬ k ∣ (n + 1) :=
  fun hdvd1 ↦ by have := Nat.le_of_dvd Nat.one_pos (by simpa using Nat.dvd_sub hdvd1 hdvd); omega
private lemma pred_mod_of_dvd {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hdvd : k ∣ n) :
    (n - 1) % k = k - 1 := by
  obtain ⟨q, rfl⟩ := hdvd; rcases q with _ | q; · omega
  rw [Nat.mul_succ, show k * q + k - 1 = (k - 1) + k * q by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
private lemma mod_eq_pred_mod_add_one_of_not_dvd {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hndvd : ¬ k ∣ n) : n % k = (n - 1) % k + 1 := by
  have hmod_ne : n % k ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hndvd
  have h1 : n % k = ((n - 1) % k + 1) % k := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  have := Nat.mod_lt (n - 1) (by omega : 0 < k)
  by_cases hlt : (n - 1) % k + 1 < k
  · rwa [Nat.mod_eq_of_lt hlt] at h1
  · exfalso; exact hmod_ne (by rw [h1, show (n - 1) % k + 1 = k by omega, Nat.mod_self])

/-- The `i`-th kernel number `r_i` of order `k` (`kernelNum 0 i = 0`). -/
def kernelNum (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if k = 0 then 0 else if i + 1 ≤ k then 1
    else ((Finset.Ico 1 k).attach.sum fun j ↦ kernelNum k (i + 1 - j.1)) +
      2 * kernelNum k (i + 1 - k) - (k - 2)
termination_by i => i
decreasing_by all_goals (try have := Finset.mem_Ico.mp j.2); omega

lemma kernelNum_def (k i : ℕ) :
    kernelNum k i = if i = 0 then 0 else if k = 0 then 0 else if i ≤ k then 1
      else (∑ j ∈ Finset.Ico 1 k, kernelNum k (i - j)) + 2 * kernelNum k (i - k) - (k - 2) := by
  rcases i with _ | n; · simp [kernelNum]
  rw [kernelNum]; simp only [Nat.succ_ne_zero, ↓reduceIte]
  split_ifs <;> first | rfl | rw [(Finset.Ico 1 k).sum_attach (fun j ↦ kernelNum k (n + 1 - j))]

/-- The `0`-th kernel number vanishes: `kernelNum k 0 = 0`. -/
@[simp] theorem kernelNum_zero (k : ℕ) : kernelNum k 0 = 0 := by rw [kernelNum_def]; simp

/-- Initial values `kernelNum k i = 1` for `1 ≤ i ≤ k`. -/
theorem kernelNum_of_le {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : kernelNum k i = 1 := by
  rw [kernelNum_def]; simp [show i ≠ 0 by omega, show k ≠ 0 by omega, hik]

/-- Order-`k` linear recurrence for `kernelNum k i` when `k < i`. -/
theorem kernelNum_rec {k i : ℕ} (hi : k < i) :
    kernelNum k i =
      (∑ j ∈ Finset.Ico 1 k, kernelNum k (i - j)) + 2 * kernelNum k (i - k) - (k - 2) := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp [kernelNum_def]
  rw [kernelNum_def]; simp [show i ≠ 0 by omega, hk0, show ¬ i ≤ k by omega]

private def kernelNumAux (k : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 1
  | n + 2 =>
    if (n + 2) % k = 1 then 2 * kernelNumAux k (n + 1) + 1 else 2 * kernelNumAux k (n + 1) - 1
private lemma kernelNumAux_pos {k i : ℕ} (hi : 1 ≤ i) : 1 ≤ kernelNumAux k i := by
  induction i with | zero => omega | succ n ih =>
    rcases n with _ | n; · exact le_rfl
    have := ih (Nat.succ_pos n); simp only [kernelNumAux]; split_ifs <;> omega
private lemma kernelNumAux_of_le {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : kernelNumAux k i = 1 := by
  induction i with | zero => omega | succ n ih =>
    rcases n with _ | n; · rfl
    have hmod : (n + 2) % k ≠ 1 := by
      rcases eq_or_lt_of_le hik with rfl | hlt
      · rw [Nat.mod_self]; decide
      · rw [Nat.mod_eq_of_lt hlt]; omega
    simp [kernelNumAux, hmod, ih (Nat.succ_pos n) (by omega)]
private lemma sum_sign_mod_eq_one {k i : ℕ} (hk : 2 ≤ k) (hi : k + 1 ≤ i) :
    (∑ t ∈ Finset.range k, (if (i - t) % k = 1 then (1 : ℤ) else -1)) = 2 - (k : ℤ) := by
  let f : ℕ → ℤ := fun m ↦ if m % k = 1 then 1 else -1
  change (∑ t ∈ Finset.range k, f (i - t)) = 2 - (k : ℤ)
  induction i, hi using Nat.le_induction with
  | base =>
    rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
    have hf0 : f (k - 1 + 1 + 1 - 0) = 1 := by
      simp [f, show k - 1 + 1 = k by omega, (succ_mod_eq_one_iff_dvd hk).mpr dvd_rfl]
    have hft : ∀ t ∈ Finset.range (k - 1), f (k - 1 + 1 + 1 - (t + 1)) = -1 := fun t ht ↦ by
      rw [Finset.mem_range] at ht; rcases eq_or_ne t 0 with rfl | ht0
      · simp [f, show k - 1 + 1 = k by omega]
      · dsimp only [f]
        rw [show k - 1 + 1 + 1 - (t + 1) = k - t by omega, Nat.mod_eq_of_lt (by omega)]
        exact ite_eq_right_iff.mpr fun _ ↦ by omega
    rw [Finset.sum_congr rfl hft, hf0]; simp; omega
  | succ m hm ih =>
    have h1 : ∑ t ∈ Finset.range k, f (m + 1 - t) =
        (∑ t ∈ Finset.range (k - 1), f (m - t)) + f (m + 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']; simp
    have h2 : ∑ t ∈ Finset.range k, f (m - t) =
        (∑ t ∈ Finset.range (k - 1), f (m - t)) + f (m - (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    have : f (m + 1) = f (m - (k - 1)) := by
      simp only [f, show m + 1 = (m - (k - 1)) + k by omega, Nat.add_mod_right]
    omega
private lemma kernelNumAux_rec {k i : ℕ} (hk : 2 ≤ k) (hi : k < i) :
    kernelNumAux k i =
      (∑ j ∈ Finset.Ico 1 k, kernelNumAux k (i - j)) + 2 * kernelNumAux k (i - k) - (k - 2) := by
  let a : ℕ → ℤ := fun m ↦ (kernelNumAux k m : ℤ)
  let δ : ℕ → ℤ := fun m ↦ if m % k = 1 then 1 else -1
  have hstep : ∀ t ∈ Finset.range k, a (i - t) - a (i - (t + 1)) = a (i - (t + 1)) + δ (i - t) := by
    intro t ht; rw [Finset.mem_range] at ht
    obtain ⟨n, hn⟩ : ∃ n, i - t = n + 2 := ⟨i - t - 2, by omega⟩
    have := kernelNumAux_pos (k := k) (Nat.add_one_pos n)
    simp only [a, δ, hn, show i - (t + 1) = n + 1 by omega, kernelNumAux]; split_ifs <;> omega
  have htel : ∑ t ∈ Finset.range k, (a (i - t) - a (i - (t + 1))) = a i - a (i - k) := by
    simpa using Finset.sum_range_sub' (fun t ↦ a (i - t)) k
  have hsum_eq : a i - a (i - k) =
      (∑ t ∈ Finset.range k, a (i - (t + 1))) + ∑ t ∈ Finset.range k, δ (i - t) := by
    rw [← htel, Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hsplit : ∑ t ∈ Finset.range k, a (i - (t + 1)) =
      (∑ j ∈ Finset.Ico 1 k, a (i - j)) + a (i - k) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    rw [show i - (k - 1 + 1) = i - k by omega, Finset.sum_Ico_eq_sum_range]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [Nat.add_comm 1 t]
  rw [hsplit, sum_sign_mod_eq_one hk hi, show (∑ j ∈ Finset.Ico 1 k, a (i - j)) =
      ((∑ j ∈ Finset.Ico 1 k, kernelNumAux k (i - j) : ℕ) : ℤ) by simp [a]] at hsum_eq
  simp only [a] at hsum_eq; omega
private lemma kernelNum_eq_kernelNumAux {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    kernelNum k i = kernelNumAux k i := by
  induction i using Nat.strong_induction_on with | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi0; · simp [kernelNumAux]
    rcases le_or_gt i k with hik | hki
    · rw [kernelNum_of_le (by omega) hik, kernelNumAux_of_le (by omega) hik]
    · rw [kernelNum_rec hki, kernelNumAux_rec hk hki, ih (i - k) (by omega),
        Finset.sum_congr rfl fun j hj ↦ ih (i - j) (by rw [Finset.mem_Ico] at hj; omega)]

/-- First-order recurrence for `kernelNum k i` (`2 ≤ k`, `2 ≤ i`). -/
theorem kernelNum_step {k i : ℕ} (hk : 2 ≤ k) (hi : 2 ≤ i) :
    kernelNum k i =
      if i % k = 1 then 2 * kernelNum k (i - 1) + 1 else 2 * kernelNum k (i - 1) - 1 := by
  rw [kernelNum_eq_kernelNumAux hk i, kernelNum_eq_kernelNumAux hk (i - 1)]
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

/-- Positivity `1 ≤ kernelNum k i` for `2 ≤ k` and `1 ≤ i`. -/
theorem kernelNum_pos {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) : 1 ≤ kernelNum k i := by
  rw [kernelNum_eq_kernelNumAux hk i]; exact kernelNumAux_pos hi

/-- For `2 ≤ k`, `kernelNum k (k + 1) = 3`. -/
theorem kernelNum_add_one (k : ℕ) (hk : 2 ≤ k) : kernelNum k (k + 1) = 3 := by
  rw [kernelNum_step hk (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ((succ_mod_eq_one_iff_dvd hk).mpr dvd_rfl) h,
    Nat.add_sub_cancel, kernelNum_of_le (by omega) le_rfl]

/-- For `2 ≤ k`, `kernelNum k (k + 2) = 5`. -/
theorem kernelNum_add_two (k : ℕ) (hk : 2 ≤ k) : kernelNum k (k + 2) = 5 := by
  have hmod : (k + 2) % k ≠ 1 := mt (succ_mod_eq_one_iff_dvd hk).mp (not_dvd_succ_of_dvd hk dvd_rfl)
  rw [kernelNum_step hk (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hmod,
    show k + 2 - 1 = k + 1 by omega, kernelNum_add_one k hk]

/-- For `2 ≤ k` and `k + 1 ≤ i`, `3 ≤ kernelNum k i`. -/
theorem three_le_kernelNum {k i : ℕ} (hk : 2 ≤ k) (hi : k + 1 ≤ i) : 3 ≤ kernelNum k i := by
  induction i, hi using Nat.le_induction with
  | base => exact (kernelNum_add_one k hk).ge
  | succ m hm ih =>
    rw [kernelNum_step (i := m + 1) hk (by omega), Nat.add_sub_cancel]; split_ifs <;> omega

/-- Strict monotonicity of `kernelNum k` on `{i | k ≤ i}` for `2 ≤ k`. -/
theorem strictMonoOn_kernelNum {k : ℕ} (hk : 2 ≤ k) : StrictMonoOn (kernelNum k) (Set.Ici k) := by
  intro i (hi : k ≤ i) j hj hij; have hij' : i + 1 ≤ j := hij; clear hj hij
  induction j, hij' using Nat.le_induction with
  | base =>
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [kernelNum_of_le (by omega) le_rfl, kernelNum_add_one k hk]; omega
    · have := three_le_kernelNum hk hgt
      rw [kernelNum_step (i := i + 1) hk (by omega), Nat.add_sub_cancel]; split_ifs <;> omega
  | succ m hm ih =>
    have := three_le_kernelNum hk (by omega : k + 1 ≤ m)
    rw [kernelNum_step (i := m + 1) hk (by omega), Nat.add_sub_cancel]; split_ifs <;> omega

/-- Dyadic upper bound `kernelNum k m ≤ 2 ^ (m - k + 1) - 1` for `2 ≤ k` and `k ≤ m`. -/
theorem kernelNum_le_two_pow_sub_one {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) :
    kernelNum k m ≤ 2 ^ (m - k + 1) - 1 := by
  induction m, hm using Nat.le_induction with
  | base => rw [kernelNum_of_le (by omega) le_rfl, Nat.sub_self]; decide
  | succ n hn ih =>
    rw [kernelNum_step (i := n + 1) hk (by omega), Nat.add_sub_cancel,
      show n + 1 - k + 1 = (n - k + 1) + 1 by omega, pow_succ']
    have := @Nat.one_le_two_pow (n - k + 1); split_ifs <;> omega

/-- Closed-form identity `(2 ^ k - 1) * (kernelNum k n - 1) = 2 ^ n - 2 ^ (((n - 1) % k) + 1)`. -/
theorem mul_kernelNum_sub_one {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (2 ^ k - 1) * (kernelNum k n - 1) = 2 ^ n - 2 ^ (((n - 1) % k) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => rw [kernelNum_of_le le_rfl (by omega)]; simp
  | succ m hm ih =>
    have := kernelNum_pos hk hm
    have := Nat.pow_le_pow_right (n := 2) (i := 1) (j := k) (by decide) (by omega)
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show (m - 1) % k + 1 ≤ m by have := Nat.mod_le (m - 1) k; omega)
    rw [kernelNum_step (i := m + 1) hk (by omega), Nat.add_sub_cancel]
    by_cases hdvd : k ∣ m
    · have hcond : (m + 1) % k = 1 := (succ_mod_eq_one_iff_dvd hk).mpr hdvd
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_dvd hm hdvd)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        show 2 * kernelNum k m + 1 - 1 = 2 * (kernelNum k m - 1) + 2 by omega,
        Nat.mul_add, Nat.mul_left_comm, ih, pred_mod_of_dvd hk hm hdvd,
        show k - 1 + 1 = k by omega, Nat.dvd_iff_mod_eq_zero.mp hdvd, pow_succ' 2 m]; omega
    · have hcond : (m + 1) % k ≠ 1 := mt (succ_mod_eq_one_iff_dvd hk).mp hdvd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        show 2 * kernelNum k m - 1 - 1 = 2 * (kernelNum k m - 1) by omega,
        Nat.mul_left_comm, ih, mod_eq_pred_mod_add_one_of_not_dvd hk hm hdvd,
        pow_succ' 2 m, pow_succ' 2 ((m - 1) % k + 1)]; omega

/-! ### 2. Kernel Words, Length/Palindrome/Factor Laws, and Parity Comparison -/

/-- The `i`-th kernel word `R_i` of `genPeriodDoublingSeq k`. -/
def kernelWord (k : ℕ) [NeZero k] : ℕ → List (Fin k)
  | 0 => []
  | n + 1 =>
    if n + 1 ≤ k then [pdLetter k n]
    else if (n + 1) % k = 1 then genPeriodDoublingSubst k (kernelWord k n) ++ [0]
    else (genPeriodDoublingSubst k (kernelWord k n)).tail

lemma kernelWord_def (k : ℕ) [NeZero k] (i : ℕ) :
    kernelWord k i = match i with
      | 0 => []
      | n + 1 => if n + 1 ≤ k then [pdLetter k n]
        else if (n + 1) % k = 1 then genPeriodDoublingSubst k (kernelWord k n) ++ [0]
        else (genPeriodDoublingSubst k (kernelWord k n)).tail := by cases i <;> rfl

/-- The `0`-th kernel word is the empty word `[]`. -/
@[simp] theorem kernelWord_zero (k : ℕ) [NeZero k] : kernelWord k 0 = [] := by rfl

/-- For `1 ≤ i ≤ k`, `kernelWord k i` is `[pdLetter k (i - 1)]`. -/
theorem kernelWord_of_le {k i : ℕ} [NeZero k] (hi1 : 1 ≤ i) (hik : i ≤ k) :
    kernelWord k i = [pdLetter k (i - 1)] := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; simp [kernelWord, hik]

/-- Substitution step for `kernelWord k i` when `k < i`. -/
theorem kernelWord_of_gt {k i : ℕ} [NeZero k] (hi : k < i) :
    kernelWord k i = if i % k = 1 then genPeriodDoublingSubst k (kernelWord k (i - 1)) ++ [0]
      else (genPeriodDoublingSubst k (kernelWord k (i - 1))).tail := by
  have := (NeZero.pos k).trans_le hi.le; obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simp [kernelWord, show ¬ n + 1 ≤ k by omega]

/-- For `2 ≤ k`, `kernelWord k (k + 1) = [0, 0, 0]`. -/
theorem kernelWord_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    kernelWord k (k + 1) = [0, 0, 0] := by
  have hmod : (k + 1) % k = 1 := (succ_mod_eq_one_iff_dvd hk).mpr dvd_rfl
  rw [kernelWord_of_gt (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hmod h,
    Nat.add_sub_cancel, kernelWord_of_le (by omega) le_rfl, genPeriodDoublingSubst_singleton,
    (genPeriodDoublingExchange_eq_zero_iff _).mpr rfl]; rfl

/-- For `2 ≤ k`, `kernelWord k (k + 2) = [pdLetter k 1, 0, pdLetter k 1, 0, pdLetter k 1]`. -/
theorem kernelWord_add_two {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    kernelWord k (k + 2) = [pdLetter k 1, 0, pdLetter k 1, 0, pdLetter k 1] := by
  have hmod : (k + 2) % k ≠ 1 := mt (succ_mod_eq_one_iff_dvd hk).mp (not_dvd_succ_of_dvd hk dvd_rfl)
  have hex0 : genPeriodDoublingExchange (0 : Fin k) = pdLetter k 1 := by
    rw [← pdLetter_zero k, genPeriodDoublingExchange_pdLetter]
  rw [kernelWord_of_gt (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hmod,
    show k + 2 - 1 = k + 1 by omega, kernelWord_add_one hk]; simp [hex0]

/-- Variant of the kernel-word recursion branching on binary parity (`Even i`) for `i > k + 2`. -/
def kernelWordLiteralParity (k : ℕ) [NeZero k] : ℕ → List (Fin k)
  | 0 => []
  | n + 1 =>
    if n + 1 ≤ k then [pdLetter k n] else if n + 1 = k + 1 then [0, 0, 0]
    else if n + 1 = k + 2 then [pdLetter k 1, 0, pdLetter k 1, 0, pdLetter k 1]
    else if Even (n + 1) then (genPeriodDoublingSubst k (kernelWordLiteralParity k n)).tail
    else genPeriodDoublingSubst k (kernelWordLiteralParity k n) ++ [0]

lemma kernelWordLiteralParity_def (k : ℕ) [NeZero k] (i : ℕ) :
    kernelWordLiteralParity k i = match i with
      | 0 => []
      | n + 1 => if n + 1 ≤ k then [pdLetter k n] else if n + 1 = k + 1 then [0, 0, 0]
        else if n + 1 = k + 2 then [pdLetter k 1, 0, pdLetter k 1, 0, pdLetter k 1]
        else if Even (n + 1) then (genPeriodDoublingSubst k (kernelWordLiteralParity k n)).tail
        else genPeriodDoublingSubst k (kernelWordLiteralParity k n) ++ [0] := by cases i <;> rfl

/-- For `k = 2`, `kernelWord 2 i` agrees with `kernelWordLiteralParity 2 i` for every `i : ℕ`. -/
theorem kernelWord_two_eq_kernelWordLiteralParity (i : ℕ) :
    kernelWord 2 i = kernelWordLiteralParity 2 i := by
  induction i with | zero => rfl | succ n ih =>
    rcases (by omega : n + 1 ≤ 2 ∨ n + 1 = 3 ∨ n + 1 = 4 ∨ 4 < n + 1) with hle | h3 | h4 | hgt
    · simp [kernelWord, kernelWordLiteralParity, hle]
    · rw [h3]; exact kernelWord_add_one (by decide)
    · rw [h4]; exact kernelWord_add_two (by decide)
    · rw [kernelWord_of_gt (by omega : 2 < n + 1), Nat.add_sub_cancel, ih]
      conv_rhs => rw [kernelWordLiteralParity_def]
      dsimp only; simp only [show ¬ n + 1 ≤ 2 by omega, show n + 1 ≠ 3 by omega,
        show n + 1 ≠ 4 by omega, ↓reduceIte]
      rcases Nat.even_or_odd (n + 1) with heven | hodd
      · simp [heven, show (n + 1) % 2 ≠ 1 by rw [Nat.even_iff] at heven; omega]
      · simp [Nat.not_even_iff_odd.mpr hodd, Nat.odd_iff.mp hodd]

/-- For `k = 4` and `i = 7`, `(kernelWordLiteralParity 4 7).length = 11 ≠ 9 = kernelNum 4 7`. -/
theorem length_kernelWordLiteralParity_four_seven_ne :
    (kernelWordLiteralParity 4 7).length ≠ kernelNum 4 7 := by
  have : (kernelWordLiteralParity 4 7).length = 11 := by
    simp [kernelWordLiteralParity, show ¬ Even 7 by decide]
  have : kernelNum 4 7 = 9 := by rw [kernelNum_eq_kernelNumAux (by decide)]; decide
  omega

/-- For `k = 3` and `i = 9`, `(kernelWordLiteralParity 3 9).length = 75 ≠ 73 = kernelNum 3 9`. -/
theorem length_kernelWordLiteralParity_three_nine_ne :
    (kernelWordLiteralParity 3 9).length ≠ kernelNum 3 9 := by
  have : (kernelWordLiteralParity 3 9).length = 75 := by
    simp [kernelWordLiteralParity, show Even 6 by decide, show ¬ Even 7 by decide,
      show Even 8 by decide, show ¬ Even 9 by decide]
  have : kernelNum 3 9 = 73 := by rw [kernelNum_eq_kernelNumAux (by decide)]; decide
  omega

/-- For `2 ≤ k`, the length of `kernelWord k i` equals `kernelNum k i` for all `i : ℕ`. -/
@[simp] theorem length_kernelWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : ℕ) :
    (kernelWord k i).length = kernelNum k i := by
  induction i with | zero => simp | succ n ih =>
    rcases le_or_gt (n + 1) k with hle | hgt
    · rw [kernelWord_of_le (Nat.succ_pos n) hle, List.length_singleton,
        kernelNum_of_le (Nat.succ_pos n) hle]
    · rw [kernelWord_of_gt hgt, kernelNum_step (i := n + 1) hk (by omega), Nat.add_sub_cancel]
      split_ifs <;> simp [ih]

/-- For `2 ≤ k` and `1 ≤ i`, `kernelWord k i` is nonempty. -/
theorem kernelWord_ne_nil {k : ℕ} [NeZero k] (hk : 2 ≤ k) {i : ℕ} (hi : 1 ≤ i) :
    kernelWord k i ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_kernelWord hk i]; exact kernelNum_pos hk hi)

private lemma palindrome_and_isFactorOfInf_kernelWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : ℕ) :
    (kernelWord k i).Palindrome ∧ List.IsFactorOfInf (kernelWord k i) (genPeriodDoublingSeq k) := by
  induction i with
  | zero => exact ⟨List.Palindrome.nil, List.isFactorOfInf_nil _⟩
  | succ n ih =>
    rcases le_or_gt (n + 1) k with hle | hgt
    · rw [kernelWord_of_le (Nat.succ_pos n) hle]
      exact ⟨List.Palindrome.singleton _, isFactorOfInf_singleton_genPeriodDoublingSeq k _⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt2
      · rw [← heq, kernelWord_add_one hk]
        exact ⟨by rw [List.Palindrome.iff_reverse_eq]; rfl, isFactorOfInf_replicate_three_zero k⟩
      · have hlen : 2 < (kernelWord k n).length := by
          rw [length_kernelWord hk n]
          exact Nat.lt_of_lt_of_le (by decide) (three_le_kernelNum hk (by omega))
        rw [kernelWord_of_gt hgt, Nat.add_sub_cancel]; split_ifs
        · exact ⟨(palindrome_genPeriodDoublingSubst_append_zero_iff k _).mpr ih.1,
            (isFactorOfInf_genPeriodDoublingSubst_append_zero_iff k _).mpr ih.2⟩
        · exact ⟨(palindrome_tail_genPeriodDoublingSubst_iff k _).mpr ih.1,
            (isFactorOfInf_tail_genPeriodDoublingSubst_iff_of_two_lt hlen).mpr ih.2⟩

/-- Every kernel word `kernelWord k i` (`2 ≤ k`) is a palindrome. -/
theorem palindrome_kernelWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : ℕ) :
    (kernelWord k i).Palindrome := (palindrome_and_isFactorOfInf_kernelWord hk i).1

/-- Every kernel word `kernelWord k i` (`2 ≤ k`) occurs as a factor of `genPeriodDoublingSeq k`. -/
theorem isFactorOfInf_kernelWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : ℕ) :
    List.IsFactorOfInf (kernelWord k i) (genPeriodDoublingSeq k) :=
  (palindrome_and_isFactorOfInf_kernelWord hk i).2

/-! ### 3. Exact First and Second Occurrences, Non-Infix Law, and Example `k = 3` -/

/-- `0`-based index of the first occurrence of `kernelWord k i` in `genPeriodDoublingSeq k`. -/
def kernelFirstOcc (k : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 0
  | n + 2 =>
    if (n + 2) % k = 1 then 2 * kernelFirstOcc k (n + 1) else 2 * kernelFirstOcc k (n + 1) + 1
lemma kernelFirstOcc_def (k i : ℕ) :
    kernelFirstOcc k i = match i with
      | 0 => 0 | 1 => 0
      | n + 2 => if (n + 2) % k = 1 then 2 * kernelFirstOcc k (n + 1)
        else 2 * kernelFirstOcc k (n + 1) + 1 := by
  cases i with | zero => rfl | succ m => cases m <;> rfl
@[simp] lemma kernelFirstOcc_zero (k : ℕ) : kernelFirstOcc k 0 = 0 := by rfl
@[simp] lemma kernelFirstOcc_one (k : ℕ) : kernelFirstOcc k 1 = 0 := by rfl
lemma kernelFirstOcc_step {k i : ℕ} (hi : 2 ≤ i) :
    kernelFirstOcc k i =
      if i % k = 1 then 2 * kernelFirstOcc k (i - 1) else 2 * kernelFirstOcc k (i - 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; rfl

/-- Dyadic identity `r_n + 2 o_n = 2 ^ n - 1` for `2 ≤ k` and `1 ≤ n`. -/
theorem kernelNum_add_two_mul_kernelFirstOcc {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelNum k n + 2 * kernelFirstOcc k n = 2 ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [kernelNum_of_le le_rfl (by omega), kernelFirstOcc_one]; decide
  | succ m hm ih =>
    have := kernelNum_pos hk hm; have := @Nat.one_le_two_pow m
    rw [kernelNum_step (i := m + 1) hk (by omega), kernelFirstOcc_step (i := m + 1) (by omega),
      Nat.add_sub_cancel, pow_succ']; split_ifs <;> omega

/-- For `2 ≤ k` and `1 ≤ i ≤ k`, `kernelFirstOcc k i = 2 ^ (i - 1) - 1`. -/
theorem kernelFirstOcc_of_le {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    kernelFirstOcc k i = 2 ^ (i - 1) - 1 := by
  have hid := kernelNum_add_two_mul_kernelFirstOcc hk hi1
  have hpow_eq : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  rw [kernelNum_of_le hi1 hik, hpow_eq] at hid; have := @Nat.one_le_two_pow (i - 1); omega

private lemma kernelFirstOcc_add_kernelNum_le_succ {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelFirstOcc k n + kernelNum k n ≤ kernelFirstOcc k (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [kernelFirstOcc_one, kernelNum_of_le le_rfl (by omega),
      kernelFirstOcc_of_le hk (by omega) hk]; decide
  | succ m hm ih =>
    have := kernelNum_pos hk hm
    rw [kernelFirstOcc_step (i := m + 1) (by omega), kernelNum_step (i := m + 1) hk (by omega),
      kernelFirstOcc_step (i := m + 2) (by omega), Nat.add_sub_cancel,
      show m + 2 - 1 = m + 1 by omega]
    by_cases hmod1 : (m + 1) % k = 1
    · have hmod2 : (m + 2) % k ≠ 1 := mt (succ_mod_eq_one_iff_dvd hk).mp
        (not_dvd_succ_of_dvd hk ((succ_mod_eq_one_iff_dvd hk).mp hmod1))
      simp only [hmod1, hmod2, ↓reduceIte]; omega
    · simp only [hmod1, ↓reduceIte]; split_ifs <;> omega

/-- Strict monotonicity of `kernelFirstOcc k` on `{i | 1 ≤ i}` for `2 ≤ k`. -/
theorem kernelFirstOcc_strictMono {k : ℕ} (hk : 2 ≤ k) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    kernelFirstOcc k i < kernelFirstOcc k j := by
  have hij' : i + 1 ≤ j := hij
  induction j, hij' using Nat.le_induction with
  | base =>
    have := kernelFirstOcc_add_kernelNum_le_succ hk hi; have := kernelNum_pos hk hi; omega
  | succ m hm ih =>
    have := ih (by omega); have := kernelFirstOcc_add_kernelNum_le_succ hk (by omega : 1 ≤ m)
    have := kernelNum_pos hk (by omega : 1 ≤ m); omega

/-- Block-boundary identity `kernelFirstOcc k (n + 1) + c_n = 2 ^ n` for `2 ≤ k` and `1 ≤ n`. -/
theorem kernelFirstOcc_succ_add_eq_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelFirstOcc k (n + 1) + (if k ∣ n then kernelNum k n + 1 else kernelNum k n) = 2 ^ n := by
  have hid := kernelNum_add_two_mul_kernelFirstOcc hk hn; have := @Nat.one_le_two_pow n
  rw [kernelFirstOcc_step (i := n + 1) (by omega), Nat.add_sub_cancel]
  by_cases hdvd : k ∣ n
  · simp only [(succ_mod_eq_one_iff_dvd hk).mpr hdvd, hdvd, ↓reduceIte]; omega
  · simp only [mt (succ_mod_eq_one_iff_dvd hk).mp hdvd, hdvd, ↓reduceIte]; omega

/-- Exact parity and halving recurrence for the occurrence set of `kernelWord k i` (`k + 1 ≤ i`). -/
theorem mem_occSet_kernelWord_iff {k i j : ℕ} [NeZero k] (hk : 2 ≤ k) (hi : k + 1 ≤ i) :
    j ∈ occSet (genPeriodDoublingSeq k) (kernelWord k i) ↔
      (if i % k = 1 then Even j else Odd j) ∧
        j / 2 ∈ occSet (genPeriodDoublingSeq k) (kernelWord k (i - 1)) := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · have hcond : (k + 1) % k = 1 := (succ_mod_eq_one_iff_dvd hk).mpr dvd_rfl
    rw [kernelWord_add_one hk, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
      Nat.add_sub_cancel, kernelWord_of_le (by omega) le_rfl]
    exact mem_occSet_replicate_three_zero_iff hk
  · have hlen : 2 < (kernelWord k (i - 1)).length := by
      rw [length_kernelWord hk (i - 1)]
      exact Nat.lt_of_lt_of_le (by decide) (three_le_kernelNum hk (by omega))
    rw [kernelWord_of_gt (by omega : k < i)]; split_ifs
    · exact mem_occSet_genPeriodDoublingSubst_append_zero_iff hk hlen.le
    · exact mem_occSet_tail_genPeriodDoublingSubst_iff hk hlen

/-- `0`-based index of the second occurrence of `kernelWord k i` in `genPeriodDoublingSeq k`. -/
def kernelSecondOcc (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ k then 3 * 2 ^ n - 1
    else if (n + 1) % k = 1 then 2 * kernelSecondOcc k n else 2 * kernelSecondOcc k n + 1
lemma kernelSecondOcc_def (k i : ℕ) :
    kernelSecondOcc k i = match i with
      | 0 => 0
      | n + 1 => if n + 1 ≤ k then 3 * 2 ^ n - 1
        else if (n + 1) % k = 1 then 2 * kernelSecondOcc k n
        else 2 * kernelSecondOcc k n + 1 := by cases i <;> rfl
@[simp] lemma kernelSecondOcc_zero (k : ℕ) : kernelSecondOcc k 0 = 0 := by rfl
lemma kernelSecondOcc_of_le {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    kernelSecondOcc k i = 3 * 2 ^ (i - 1) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; simp [kernelSecondOcc, hik]
lemma kernelSecondOcc_of_gt {k i : ℕ} (hi : k < i) :
    kernelSecondOcc k i =
      if i % k = 1 then 2 * kernelSecondOcc k (i - 1) else 2 * kernelSecondOcc k (i - 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simp [kernelSecondOcc, show ¬ n + 1 ≤ k by omega]
private lemma kernelSecondOcc_eq_add_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelSecondOcc k n = kernelFirstOcc k n + 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [kernelSecondOcc_of_le le_rfl (by omega), kernelFirstOcc_one]; decide
  | succ m hm ih =>
    rcases le_or_gt (m + 1) k with hle | hgt
    · rw [kernelSecondOcc_of_le (Nat.succ_pos m) hle, kernelFirstOcc_of_le hk (Nat.succ_pos m) hle,
        show m + 1 - 1 = m from rfl, pow_succ']; have := @Nat.one_le_two_pow m; omega
    · rw [kernelSecondOcc_of_gt hgt, kernelFirstOcc_step (i := m + 1) (by omega),
        Nat.add_sub_cancel, ih, pow_succ']; split_ifs <;> omega
private lemma genPeriodDoublingSeq_three_mul_two_pow_sub_one (k : ℕ) [NeZero k] (m : ℕ) :
    genPeriodDoublingSeq k (3 * 2 ^ m - 1) = pdLetter k m := by
  induction m with | zero => simpa using genPeriodDoublingSeq_two_mul k 1 | succ m ih =>
    have := @Nat.one_le_two_pow m
    rw [pow_succ', show 3 * (2 * 2 ^ m) - 1 = 2 * (3 * 2 ^ m - 1) + 1 by omega,
      genPeriodDoublingSeq_two_mul_add_one, ih, genPeriodDoublingExchange_pdLetter]
private lemma genPeriodDoublingSeq_ne_pdLetter_of_lt_three_mul {k m j : ℕ} [NeZero k]
    (hk : 2 ≤ k) (hm : m < k) (hj_ne : j ≠ 2 ^ m - 1) (hj_lt : j < 3 * 2 ^ m - 1) :
    genPeriodDoublingSeq k j ≠ pdLetter k m := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 1 := by omega
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, genPeriodDoublingSeq_two_mul_add_one,
      genPeriodDoublingSeq_zero, ← pdLetter_zero k, genPeriodDoublingExchange_pdLetter,
      Nat.zero_add, pdLetter_zero]
    exact pdLetter_ne_zero_of_pos_of_lt Nat.one_pos hk
  | succ m ih =>
    intro heq; have hne0 := pdLetter_ne_zero_of_pos_of_lt (Nat.succ_pos m) hm
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · rw [genPeriodDoublingSeq_two_mul] at heq; exact hne0 heq.symm
    · rw [genPeriodDoublingSeq_two_mul_add_one, ← genPeriodDoublingExchange_pdLetter] at heq
      have := @Nat.one_le_two_pow m; rw [pow_succ'] at hj_ne hj_lt
      exact ih (by omega) (by omega) (by omega) (genPeriodDoublingExchange_injective heq)
private lemma kernelWord_first_second_occ_props {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelFirstOcc k n ∈ occSet (genPeriodDoublingSeq k) (kernelWord k n) ∧
      (∀ j < kernelFirstOcc k n, j ∉ occSet (genPeriodDoublingSeq k) (kernelWord k n)) ∧
      kernelFirstOcc k n < kernelSecondOcc k n ∧
      kernelSecondOcc k n ∈ occSet (genPeriodDoublingSeq k) (kernelWord k n) ∧
      (∀ j, kernelFirstOcc k n < j → j < kernelSecondOcc k n →
        j ∉ occSet (genPeriodDoublingSeq k) (kernelWord k n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [kernelWord_of_le le_rfl (by omega), kernelFirstOcc_one,
      kernelSecondOcc_of_le le_rfl (by omega)]
    simp only [mem_occSet_iff, List.length_singleton, List.infSlice_one, List.singleton_inj]
    exact ⟨genPeriodDoublingSeq_two_pow_sub_one k 0, fun _ hj ↦ by omega, by decide,
      genPeriodDoublingSeq_three_mul_two_pow_sub_one k 0,
      fun _ hj1 hj2 ↦ genPeriodDoublingSeq_ne_pdLetter_of_lt_three_mul hk (by omega) (by omega) hj2⟩
  | succ m hm ih =>
    rcases le_or_gt (m + 1) k with hle | hgt
    · rw [kernelWord_of_le (Nat.add_one_pos m) hle,
        kernelFirstOcc_of_le hk (Nat.add_one_pos m) hle,
        kernelSecondOcc_of_le (Nat.add_one_pos m) hle, Nat.add_sub_cancel]
      simp only [mem_occSet_iff, List.length_singleton, List.infSlice_one, List.singleton_inj]
      have := @Nat.one_le_two_pow m
      exact ⟨genPeriodDoublingSeq_two_pow_sub_one k m,
        fun _ _ ↦ genPeriodDoublingSeq_ne_pdLetter_of_lt_three_mul hk hle (by omega) (by omega),
        by omega, genPeriodDoublingSeq_three_mul_two_pow_sub_one k m,
        fun _ _ hj2 ↦ genPeriodDoublingSeq_ne_pdLetter_of_lt_three_mul hk hle (by omega) hj2⟩
    · rcases ih with ⟨hocc1, hmin1, hlt12, hocc2, hmin2⟩
      let step : ℕ → ℕ := fun q ↦ if (m + 1) % k = 1 then 2 * q else 2 * q + 1
      have hiff := fun j ↦ mem_occSet_kernelWord_iff (i := m + 1) (j := j) hk hgt
      have hstep_mem : ∀ q, q ∈ occSet (genPeriodDoublingSeq k) (kernelWord k m) →
          step q ∈ occSet (genPeriodDoublingSeq k) (kernelWord k (m + 1)) := fun q hq ↦ by
        rw [hiff]; dsimp only [step]; split_ifs
        · exact ⟨⟨q, by omega⟩, by rwa [Nat.add_sub_cancel, show 2 * q / 2 = q by omega]⟩
        · exact ⟨⟨q, rfl⟩, by rwa [Nat.add_sub_cancel, show (2 * q + 1) / 2 = q by omega]⟩
      have hstep_eq : ∀ j, (if (m + 1) % k = 1 then Even j else Odd j) → step (j / 2) = j := by
        intro j; dsimp only [step]; split_ifs <;> rintro ⟨q, rfl⟩ <;> omega
      rw [kernelFirstOcc_step (i := m + 1) (by omega), kernelSecondOcc_of_gt hgt,
        Nat.add_sub_cancel]
      change step (kernelFirstOcc k m) ∈ _ ∧ (∀ j < step (kernelFirstOcc k m), _) ∧
        step (kernelFirstOcc k m) < step (kernelSecondOcc k m) ∧
        step (kernelSecondOcc k m) ∈ _ ∧ _
      refine ⟨hstep_mem _ hocc1, fun j hj hj_occ ↦ ?_, by dsimp only [step]; split_ifs <;> omega,
        hstep_mem _ hocc2, fun j hj1 hj2 hj_occ ↦ ?_⟩
      · obtain ⟨hpar, hq⟩ := (hiff j).mp hj_occ; rw [Nat.add_sub_cancel] at hq
        have heq := hstep_eq j hpar
        exact hmin1 (j / 2) (by dsimp only [step] at heq hj; split_ifs at heq hj <;> omega) hq
      · obtain ⟨hpar, hq⟩ := (hiff j).mp hj_occ; rw [Nat.add_sub_cancel] at hq
        have heq := hstep_eq j hpar
        exact hmin2 (j / 2) (by dsimp only [step] at heq hj1; split_ifs at heq hj1 <;> omega)
          (by dsimp only [step] at heq hj2; split_ifs at heq hj2 <;> omega) hq

/-- Slice identity `infSlice (genPeriodDoublingSeq k) o_n r_n = kernelWord k n` for `1 ≤ n`. -/
theorem infSlice_kernelFirstOcc {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    List.infSlice (genPeriodDoublingSeq k) (kernelFirstOcc k n) (kernelNum k n) =
      kernelWord k n := by
  have h := (kernelWord_first_second_occ_props hk hn).1
  rwa [mem_occSet_iff, length_kernelWord hk n] at h

/-- First-occurrence formula `nthOccurrence (genPeriodDoublingSeq k) (kernelWord k n) 1 = o_n`. -/
theorem nthOccurrence_kernelWord_one {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    nthOccurrence (genPeriodDoublingSeq k) (kernelWord k n) 1 = kernelFirstOcc k n := by
  rcases kernelWord_first_second_occ_props hk hn with ⟨hocc1, hmin1, -⟩
  exact (nthOccurrence_one_eq_iff (isFactorOfInf_kernelWord hk n)).mpr
    ⟨mem_occSet_iff.mp hocc1, fun j hj h ↦ hmin1 j hj (mem_occSet_iff.mpr h)⟩

/-- Second-occurrence formula for `kernelWord k n` (`2 ≤ k`, `1 ≤ n`). -/
theorem nthOccurrence_kernelWord_two {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    nthOccurrence (genPeriodDoublingSeq k) (kernelWord k n) 2 = kernelSecondOcc k n := by
  rcases kernelWord_first_second_occ_props hk hn with ⟨_, _, hlt12, hocc2, hmin2⟩
  exact nthOccurrence_two_eq_of_minimal (isRecurrent_genPeriodDoublingSeq k)
    (isFactorOfInf_kernelWord hk n) (nthOccurrence_kernelWord_one hk hn) hlt12
    (mem_occSet_iff.mp hocc2) (fun j hj1 hj2 h ↦ hmin2 j hj1 hj2 (mem_occSet_iff.mpr h))

/-- Bound `o_{n+1} + r_{n+1} ≤ kernelSecondOcc k n` for `2 ≤ k` and `1 ≤ n`. -/
theorem kernelFirstOcc_succ_add_kernelNum_le_kernelSecondOcc {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelFirstOcc k (n + 1) + kernelNum k (n + 1) ≤ kernelSecondOcc k n := by
  have := kernelNum_add_two_mul_kernelFirstOcc hk hn
  have hid2 := kernelNum_add_two_mul_kernelFirstOcc hk (Nat.add_one_pos n)
  have := kernelFirstOcc_add_kernelNum_le_succ hk hn; have := kernelSecondOcc_eq_add_two_pow hk hn
  have := @Nat.one_le_two_pow n; rw [pow_succ'] at hid2; omega

/-- For `2 ≤ k` and `1 ≤ i`, `kernelWord k i` is not an infix of `kernelWord k (i + 1)`. -/
theorem not_isInfix_kernelWord_succ {k i : ℕ} [NeZero k] (hk : 2 ≤ k) (hi : 1 ≤ i) :
    ¬ (kernelWord k i <:+: kernelWord k (i + 1)) := by
  rintro ⟨s, t, hst⟩
  have hslice := hst ▸ infSlice_kernelFirstOcc hk (Nat.add_one_pos i)
  have hlen_sum : s.length + (kernelWord k i).length + t.length = kernelNum k (i + 1) := by
    simpa only [List.length_append, length_kernelWord hk (i + 1)] using congrArg List.length hst
  have hpos_i : 1 ≤ (kernelWord k i).length := by
    rw [length_kernelWord hk i]; exact kernelNum_pos hk hi
  have hocc_j : kernelFirstOcc k (i + 1) + s.length ∈
      occSet (genPeriodDoublingSeq k) (kernelWord k i) := by
    rw [mem_occSet_iff]
    simpa only [List.infSlice_drop, List.infSlice_take,
      Nat.min_eq_left (by omega : (kernelWord k i).length ≤ kernelNum k (i + 1) - s.length),
      List.append_assoc, List.drop_left, List.take_left] using
      congrArg (fun l ↦ (l.drop s.length).take (kernelWord k i).length) hslice
  have hj1 := (kernelFirstOcc_strictMono hk hi (Nat.lt_add_one i)).trans_le
    (Nat.le_add_right _ s.length)
  have hj2 := (by omega : kernelFirstOcc k (i + 1) + s.length <
    kernelFirstOcc k (i + 1) + kernelNum k (i + 1)).trans_le
    (kernelFirstOcc_succ_add_kernelNum_le_kernelSecondOcc hk hi)
  exact (kernelWord_first_second_occ_props hk hi).2.2.2.2 _ hj1 hj2 hocc_j

/-- Injectivity of `i ↦ kernelWord k i` on `{i | 1 ≤ i}` for `2 ≤ k`. -/
theorem kernelWord_injective_on {k i j : ℕ} [NeZero k] (hk : 2 ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : kernelWord k i = kernelWord k j) : i = j := by
  have hocc := congrArg (fun u ↦ nthOccurrence (genPeriodDoublingSeq k) u 1) h
  rw [nthOccurrence_kernelWord_one hk hi, nthOccurrence_kernelWord_one hk hj] at hocc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd hocc (kernelFirstOcc_strictMono hk hi hij).ne
  · rfl
  · exact absurd hocc.symm (kernelFirstOcc_strictMono hk hj hji).ne

/-- Explicit verification of `R_0, ..., R_7` and `r_0, ..., r_7` for `genPeriodDoublingSeq 3`. -/
theorem example1_three_kernelWords_and_nums :
    [0, 1, 2, 3, 4, 5, 6, 7].map (kernelWord 3) =
      [[], [0], [1], [2], [0, 0, 0], [1, 0, 1, 0, 1], [2, 0, 1, 0, 2, 0, 1, 0, 2],
        [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0]] ∧
      [0, 1, 2, 3, 4, 5, 6, 7].map (kernelNum 3) = [0, 1, 1, 1, 3, 5, 9, 19] := by
  simp +decide [kernelWord, pdLetter_def, genPeriodDoublingExchange_def,
    kernelNum_eq_kernelNumAux (by decide : 2 ≤ 3)]

/-! ### 4. Unique Factorization of `genPeriodDoublingSeq 2` into Kernel Words -/

/-- Adjacency `kernelFirstOcc 2 (n + 1) = kernelFirstOcc 2 n + kernelNum 2 n` (`1 ≤ n`). -/
theorem kernelFirstOcc_two_succ (n : ℕ) (hn : 1 ≤ n) :
    kernelFirstOcc 2 (n + 1) = kernelFirstOcc 2 n + kernelNum 2 n := by
  induction n, hn using Nat.le_induction with
  | base => rw [kernelNum_of_le le_rfl (by decide)]; decide
  | succ m hm ih =>
    have := kernelNum_pos (k := 2) (by decide) hm
    have h1 := kernelFirstOcc_step (k := 2) (i := m + 1) (by omega)
    have h2 := kernelNum_step (k := 2) (i := m + 1) (by decide) (by omega)
    rw [kernelFirstOcc_step (i := m + 2) (by omega), show m + 2 - 1 = m + 1 by omega, ih]
    rw [Nat.add_sub_cancel] at h1 h2; split_ifs at h1 h2 ⊢ <;> omega

private lemma kernelSecondOcc_two_eq {i : ℕ} (hi : 1 ≤ i) :
    kernelSecondOcc 2 i = kernelFirstOcc 2 (i + 1) + kernelNum 2 (i + 1) := by
  have := kernelNum_add_two_mul_kernelFirstOcc (k := 2) (by decide) hi
  have hid2 := kernelNum_add_two_mul_kernelFirstOcc (k := 2) (by decide) (Nat.add_one_pos i)
  have := kernelFirstOcc_two_succ i hi
  have := kernelSecondOcc_eq_add_two_pow (k := 2) (by decide) hi
  have := @Nat.one_le_two_pow i; rw [pow_succ'] at hid2; omega

/-- Finite prefix factorization `R_1 ++ ... ++ R_n = infPrefix (genPeriodDoublingSeq 2) o_{n+1}`. -/
theorem flatMap_kernelWord_two_eq_infPrefix (n : ℕ) :
    (List.range n).flatMap (fun i ↦ kernelWord 2 (i + 1)) =
      List.infPrefix (genPeriodDoublingSeq 2) (kernelFirstOcc 2 (n + 1)) := by
  induction n with | zero => simp | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      ← infSlice_kernelFirstOcc (by decide) (Nat.add_one_pos n), ← List.infPrefix_add,
      ← kernelFirstOcc_two_succ (n + 1) (Nat.add_one_pos n)]

/-- Infinite product factorization `∏_{i ≥ 1} R_i = genPeriodDoublingSeq 2`. -/
theorem infWordProd_kernelWord_two :
    infWordProd (fun i ↦ kernelWord 2 (i + 1))
      (fun i ↦ kernelWord_ne_nil (by decide) (Nat.succ_pos i)) = genPeriodDoublingSeq 2 :=
  infWordProd_eq_iff.mpr fun n ↦ by
    rw [flatMap_kernelWord_two_eq_infPrefix n, List.length_infPrefix]

/-- First factor gap `factorGap (genPeriodDoublingSeq 2) (kernelWord 2 i) 1 = sep R_{i+1}`. -/
theorem factorGap_kernelWord_two_one {i : ℕ} (hi : 1 ≤ i) :
    factorGap (genPeriodDoublingSeq 2) (kernelWord 2 i) 1 =
      WordGap.sep (kernelWord 2 (i + 1)) := by
  have h1 := nthOccurrence_kernelWord_one (k := 2) (by decide) hi
  have h2 := nthOccurrence_kernelWord_two (k := 2) (by decide) hi
  have hlen := length_kernelWord (k := 2) (by decide) i
  have hsucc := kernelFirstOcc_two_succ i hi; have hsec := kernelSecondOcc_two_eq hi
  have hle : nthOccurrence (genPeriodDoublingSeq 2) (kernelWord 2 i) 1 + (kernelWord 2 i).length ≤
      nthOccurrence (genPeriodDoublingSeq 2) (kernelWord 2 i) 2 := by omega
  rw [factorGap_eq_sep_of_le hle, h1, h2, hlen, ← hsucc, hsec, Nat.add_sub_cancel_left,
    infSlice_kernelFirstOcc (by decide) (Nat.add_one_pos i)]

/-- Step maximality: if `kernelWord k m` (`1 ≤ m`) occurs at `kernelFirstOcc k n`, then `m ≤ n`. -/
theorem le_of_infSlice_kernelFirstOcc_eq_kernelWord {k n m : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : List.infSlice (genPeriodDoublingSeq k) (kernelFirstOcc k n) (kernelNum k m) =
      kernelWord k m) : m ≤ n := by
  rw [← length_kernelWord hk m] at h
  have hle := nthOccurrence_one_le (isFactorOfInf_kernelWord hk m) h
  rw [nthOccurrence_kernelWord_one hk hm] at hle
  by_contra! hlt; exact (kernelFirstOcc_strictMono hk hn hlt).not_ge hle

/-- Uniqueness of the ascending binary kernel-word factorization of `genPeriodDoublingSeq 2`. -/
theorem eq_succ_of_strictMono_infWordProd_kernelWord_two {m : ℕ → ℕ} (hm_mono : StrictMono m)
    (hm_pos : 1 ≤ m 0)
    (hprod : infWordProd (fun j ↦ kernelWord 2 (m j))
      (fun j ↦ kernelWord_ne_nil (by decide) (hm_pos.trans (hm_mono.monotone (Nat.zero_le j)))) =
      genPeriodDoublingSeq 2) : ∀ j, m j = j + 1 := by
  have hm_ge : ∀ j, j + 1 ≤ m j := fun j ↦ by
    induction j with | zero => exact hm_pos | succ j ih => have := hm_mono (Nat.lt_add_one j); omega
  have hpref := infWordProd_eq_iff.mp hprod
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hrange : (List.range j).flatMap (fun i ↦ kernelWord 2 (m i)) =
        List.infPrefix (genPeriodDoublingSeq 2) (kernelFirstOcc 2 (j + 1)) := by
      rw [← flatMap_kernelWord_two_eq_infPrefix j]
      exact List.flatMap_congr fun i hi ↦ by rw [ih i (List.mem_range.mp hi)]
    have hj1 := hpref (j + 1)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hrange,
      List.length_append, List.length_infPrefix, length_kernelWord (by decide) (m j),
      List.infPrefix_add] at hj1
    exact le_antisymm (le_of_infSlice_kernelFirstOcc_eq_kernelWord (by decide) (Nat.add_one_pos j)
      ((Nat.add_one_pos j).trans_le (hm_ge j)) (List.append_cancel_left hj1).symm) (hm_ge j)

end Papers.arxiv_2511_20881
