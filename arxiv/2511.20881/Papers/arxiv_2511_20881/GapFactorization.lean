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

public import Papers.arxiv_2511_20881.KernelWords

/-!
# Gap Words, Kernel-Gap Factorization, and Length Laws for `genPeriodDoublingSeq`

Gap words `G_n`, lengths `g_n`, prefix splittings of `W_n`, `W_{n,1}`, and `R_n`, inductive
factorization of `G_n`, closed-form length laws, and `WordGap` realizations for K. Ernest Bognini
and Hamdi Ammar, *A new factorization of the generalized period-doubling sequences through kernel
words and gaps sequences* (`arXiv:2511.20881v1`), Section 4.2.2 (`\label{subsubsec4.2.2}`,
lines 511–853).

## Main declarations

- `gapWord`, `gapWordLiteral`, `gapLen`, `gapLen_step`, `kernelFirstOcc_succ_eq`,
  `infSlice_gapWord`, `gapWord_eq_infSlice_nthOccurrence`,
  `ascWordProd_kernelWord_append_gapWord_eq_infPrefix`, `infWordProd_kernelWord_append_gapWord`,
  `gapWordLiteral_one_ne`, `gapWordLiteral_three_examples_ne`, `example2_three_gaps`.
- `genPeriodDoublingWord_eq_ascWordProd_kernel_gap`,
  `genPeriodDoublingBlock_one_eq_drop_kernel_gap`, `toFreeGroup_genPeriodDoublingBlock_one_eq`,
  `genPeriodDoublingBlock_one_three_two_ne_literal`, `kernelPrefixTailLen_eq`,
  `kernelWord_eq_wordFactor1_append_genPeriodDoublingWord`,
  `kernelWord_eq_wordFactor1_append_word_append_wordFactor1`,
  `kernelWord_eq_wordFactor1_append_ascWordProd_kernel_gap`.
- `gapStarPrefix`, `gapWord_append_gapStarPrefix_eq`, `gapStarPrefix_isSuffix_block_two`,
  `not_gapStarPrefix_isSuffix_genPeriodDoublingWord`, `gapWord_eq_append_take_block_two`,
  `toFreeGroup_gapWord_eq`, `gapLen_eq_rec`, `gapLen_eq_two_pow_on_block`,
  `gapLen_eq_two_pow_on_first_block`, `two_mul_gapLen_add_three_mul_kernelNum`,
  `gapLen_three_six_ne_formula`, `gapLen_two_mul_lt_formula`, `example3_four_gaps_and_lengths`,
  `factorGap_singleton_zero_one`, `factorGap_pair_zero_one`,
  `factorGap_zero_one_two_periodDoubling`, `exists_adjacent_factorGap_zero`.

## Source correspondence & errata

- Section 4.2.2 (`\label{subsubsec4.2.2}`, lines 511–853 of `arXiv:2511.20881v1`): Definition 7,
  Remark 3, Example 2, Definition 8, Theorem 5, Lemma 3,
  Proposition 3, Theorem 6, Corollary 1, Proposition 4, Example 3, and `WordGap`
  realizations on `genPeriodDoublingSeq k`.
- Errata: (1) Definition 7 (lines 511–526) shifts the initial index (`p_n` vs `p_{n-1}`) and
  writes `G_n = s_k(G_{n-1})0` for all `n ≥ k + 1`, refuted by `gapWordLiteral_one_ne` and
  `gapWordLiteral_three_examples_ne`; Examples 2–3, Lemma 3, Theorem 6, and Corollary 1 require
  `k`-periodic branching (`gapWord`). Proposition 4 (lines 798–812) holds on each block
  `q * k + 1 ≤ n ≤ (q + 1) * k - 1`, failing at `n = 2 * k` (`gapLen_three_six_ne_formula`,
  `gapLen_two_mul_lt_formula`). (2) Definition 8 (lines 540–549) writes `\{R_n\}_{n ≥ 1}` while
  referencing `W_{n-k}`, which has negative index for `1 ≤ n < k`; the decomposition holds for
  `k ≤ n` (`kernelWord_eq_wordFactor1_append_genPeriodDoublingWord`). (3) Lemma 3 Eq. (3) (lines
  617–623) omits in the `otherwise` branch (`line 620`) the `k ∣ (n + 1)` subcase
  `R_{n+2}[1, r_{n+1} + 1]` (`genPeriodDoublingBlock_one_eq_drop_kernel_gap`,
  `genPeriodDoublingBlock_one_three_two_ne_literal`), whereas line 619 (`k ∣ n`) already has
  `k ∤ (n + 1)`. (4) Theorem 6 (line 716) states `∗` (`gapStarPrefix k n`) is a suffix of
  `s_k^{n-2}(0)`; it is a suffix of `s_k^{n-2}(2)` (`gapStarPrefix_isSuffix_block_two`,
  `not_gapStarPrefix_isSuffix_genPeriodDoublingWord`).
-/

public section

namespace Papers.arxiv_2511_20881

open List InfiniteWord TauCeti

/-! ### 1. Gap Words, Gap Lengths, and Kernel-Gap Factorization of `genPeriodDoublingSeq` -/

section GapWords

private lemma succ_mod_eq_one_iff_dvd {k n : ℕ} (hk : 2 ≤ k) : (n + 1) % k = 1 ↔ k ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  have := Nat.mod_lt n (by omega : 0 < k)
  by_cases hlt : n % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show n % k + 1 = k by omega, Nat.mod_self]; omega
private lemma not_dvd_of_mod_eq_one {k n : ℕ} (h : n % k = 1) : ¬ k ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]; omega
private lemma mod_eq_one_iff_dvd_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n % k = 1 ↔ k ∣ (n - 1) := by
  simpa [Nat.sub_add_cancel hn] using succ_mod_eq_one_iff_dvd hk (n := n - 1)

/-- The `n`-th gap word `G_n` between `kernelWord k n` and `kernelWord k (n + 1)` (`G_0 = []`). -/
def gapWord (k : ℕ) [NeZero k] : ℕ → List (Fin k)
  | 0 => []
  | n + 1 => if k ≤ 2 then []
    else if k ∣ (n + 1) then genPeriodDoublingSubst k (gapWord k n)
    else if (n + 1) % k = 1 then genPeriodDoublingMirrorSubst k (gapWord k n)
    else genPeriodDoublingSubst k (gapWord k n) ++ [0]
lemma gapWord_def (k : ℕ) [NeZero k] (n : ℕ) :
    gapWord k n = match n with
      | 0 => [] | m + 1 => if k ≤ 2 then []
        else if k ∣ (m + 1) then genPeriodDoublingSubst k (gapWord k m)
        else if (m + 1) % k = 1 then genPeriodDoublingMirrorSubst k (gapWord k m)
        else genPeriodDoublingSubst k (gapWord k m) ++ [0] := by cases n <;> rfl
/-- The `0`-th gap word is empty. -/
@[simp] theorem gapWord_zero (k : ℕ) [NeZero k] : gapWord k 0 = [] := by rfl
/-- The `1`-st gap word is empty for every `k ≥ 1`. -/
@[simp] theorem gapWord_one (k : ℕ) [NeZero k] : gapWord k 1 = [] := by
  rw [gapWord_def]; by_cases hk : k ≤ 2
  · simp [hk]
  · simp [hk, show ¬ k ∣ 1 from fun h ↦ by have := Nat.le_of_dvd Nat.one_pos h; omega,
      Nat.mod_eq_of_lt (by omega : 1 < k)]
/-- For `k = 2`, every gap word `gapWord 2 n` is empty. -/
@[simp] theorem gapWord_two (n : ℕ) : gapWord 2 n = [] := by cases n <;> simp [gapWord_def]
/-- Literal gap recurrence from Definition 7 (`lines 511–526`), using `p_n` for `n ≤ k - 2`,
`s_k`/`\tilde{s}_k` for `n ∈ {k - 1, k}`, and `s_k(G_{n-1})0` for all `n ≥ k + 1`. -/
def gapWordLiteral (k : ℕ) [NeZero k] : ℕ → List (Fin k)
  | 0 => []
  | m + 1 =>
    if m + 1 ≤ k - 2 then genPeriodDoublingPalPrefix k (m + 1)
    else if m + 1 ≤ k then
      if (m + 1) % k ≠ 0 then genPeriodDoublingSubst k (gapWordLiteral k m)
      else genPeriodDoublingMirrorSubst k (gapWordLiteral k m)
    else genPeriodDoublingSubst k (gapWordLiteral k m) ++ [0]
lemma gapWordLiteral_def (k : ℕ) [NeZero k] (n : ℕ) :
    gapWordLiteral k n = match n with
      | 0 => []
      | m + 1 =>
        if m + 1 ≤ k - 2 then genPeriodDoublingPalPrefix k (m + 1)
        else if m + 1 ≤ k then
          if (m + 1) % k ≠ 0 then genPeriodDoublingSubst k (gapWordLiteral k m)
          else genPeriodDoublingMirrorSubst k (gapWordLiteral k m)
        else genPeriodDoublingSubst k (gapWordLiteral k m) ++ [0] := by cases n <;> rfl
/-- Counterexample refuting Definition 7 for every `3 ≤ k` at `n = 1`: `gapWordLiteral k 1 = [0]`
has length `1`, disagreeing with `gapWord k 1 = []` and the true `P_k`-occurrence gap. -/
theorem gapWordLiteral_one_ne {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    gapWordLiteral k 1 = [0] ∧ gapWordLiteral k 1 ≠ gapWord k 1 ∧
      (gapWordLiteral k 1).length ≠ (gapWord k 1).length := by
  have h1 : gapWordLiteral k 1 = [0] := by
    rw [gapWordLiteral_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, genPeriodDoublingPalPrefix_succ,
      genPeriodDoublingPalPrefix_zero, pdLetter_zero, List.nil_append, List.singleton_append]
  refine ⟨h1, ?_, ?_⟩
  · intro heq; have hlen := congrArg List.length heq; rw [h1, gapWord_one] at hlen; simp at hlen
  · rw [h1, gapWord_one]; simp
/-- Explicit `k = 3` counterexamples refuting Definition 7 at `n = 1, 2, 3, 4, 6` against `gapWord`.
-/
theorem gapWordLiteral_three_examples_ne :
    gapWordLiteral 3 1 ≠ gapWord 3 1 ∧ gapWordLiteral 3 2 ≠ gapWord 3 2 ∧
      gapWordLiteral 3 3 ≠ gapWord 3 3 ∧ gapWordLiteral 3 4 ≠ gapWord 3 4 ∧
      (gapWordLiteral 3 6).length ≠ (gapWord 3 6).length := by
  simp +decide [gapWordLiteral, gapWord, genPeriodDoublingPalPrefix_succ,
    genPeriodDoublingPalPrefix_zero, pdLetter_zero, genPeriodDoublingExchange_def]
/-- Length `g_n = |G_n|` of the `n`-th gap word. -/
def gapLen (k : ℕ) [NeZero k] (n : ℕ) : ℕ := (gapWord k n).length
lemma gapLen_def (k : ℕ) [NeZero k] (n : ℕ) : gapLen k n = (gapWord k n).length := by rfl
/-- The `0`-th gap length is `0`. -/
@[simp] theorem gapLen_zero (k : ℕ) [NeZero k] : gapLen k 0 = 0 := by rfl
/-- The `1`-st gap length is `0`. -/
@[simp] theorem gapLen_one (k : ℕ) [NeZero k] : gapLen k 1 = 0 := by
  rw [gapLen_def, gapWord_one, List.length_nil]
/-- For `k = 2`, every gap length vanishes. -/
@[simp] theorem gapLen_two (n : ℕ) : gapLen 2 n = 0 := by
  rw [gapLen_def, gapWord_two, List.length_nil]
/-- For `3 ≤ k`, the second gap length equals `1`. -/
theorem gapLen_two_of_three_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) : gapLen k 2 = 1 := by
  rw [gapLen_def, gapWord_def]; dsimp only
  simp [show ¬ k ≤ 2 by omega,
    show ¬ k ∣ 2 from fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega,
    show 2 % k ≠ 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega]
/-- Initial palindromic regime `G_n = p_{n-1}` for `3 ≤ k` and `1 ≤ n ≤ k - 1`. -/
theorem gapWord_of_le_pred {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn1 : 1 ≤ n) (hnk : n ≤ k - 1) :
    gapWord k n = genPeriodDoublingPalPrefix k (n - 1) := by
  induction n, hn1 using Nat.le_induction with | base => simp | succ m hm ih =>
    have hndvd : ¬ k ∣ (m + 1) := fun h ↦ by have := Nat.le_of_dvd (Nat.succ_pos m) h; omega
    rw [gapWord_def]; dsimp only
    simp only [show ¬ k ≤ 2 by omega, hndvd,
      show (m + 1) % k ≠ 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega, ↓reduceIte]
    rw [ih (by omega), Nat.add_sub_cancel, ← genPeriodDoublingPalPrefix_succ_eq_subst_append_zero,
      show m - 1 + 1 = m by omega]
/-- At `n = k` (`3 ≤ k`), `G_k = s_k(G_{k-1})`. -/
theorem gapWord_self {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    gapWord k k = genPeriodDoublingSubst k (gapWord k (k - 1)) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [show gapWord k k = gapWord k (k - 1 + 1) from congrArg (gapWord k) hk_eq,
    gapWord_def]
  simp [show ¬ k ≤ 2 by omega, show k ∣ (k - 1 + 1) by rw [← hk_eq]]
/-- At `n = k + 1` (`3 ≤ k`), `G_{k+1} = \tilde{s}_k(G_k)`. -/
theorem gapWord_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    gapWord k (k + 1) = genPeriodDoublingMirrorSubst k (gapWord k k) := by
  have hndvd : ¬ k ∣ (k + 1) := fun h ↦ by
    have := Nat.le_of_dvd Nat.one_pos (by simpa using Nat.dvd_sub h dvd_rfl); omega
  rw [gapWord_def]
  simp [show ¬ k ≤ 2 by omega, hndvd, (succ_mod_eq_one_iff_dvd (by omega : 2 ≤ k)).mpr dvd_rfl]
/-- On `k + 2 ≤ n ≤ 2 * k - 1` (`3 ≤ k`), `G_n = s_k(G_{n-1})0`. -/
theorem gapWord_of_Ico_first_block {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hlo : k + 2 ≤ n)
    (hhi : n ≤ 2 * k - 1) :
    gapWord k n = genPeriodDoublingSubst k (gapWord k (n - 1)) ++ [0] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmod : (m + 1) % k = m + 1 - k := by
    conv_lhs => rw [show m + 1 = (m + 1 - k) + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hndvd : ¬ k ∣ (m + 1) := by rw [Nat.dvd_iff_mod_eq_zero, hmod]; omega
  rw [gapWord_def]; dsimp only; simp [show ¬ k ≤ 2 by omega, hndvd, show (m + 1) % k ≠ 1 by omega]
/-- First-order length recurrence for `gapLen k n` (`3 ≤ k`, `2 ≤ n`). -/
theorem gapLen_step {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n) :
    gapLen k n =
      if k ∣ n ∨ n % k = 1 then 2 * gapLen k (n - 1) else 2 * gapLen k (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gapLen_def, gapWord_def, Nat.add_sub_cancel]; dsimp only
  simp only [show ¬ k ≤ 2 by omega, ↓reduceIte]
  by_cases hdvd : k ∣ (m + 1) <;> by_cases hmod : (m + 1) % k = 1 <;>
    simp [hdvd, hmod, gapLen_def]

private lemma kernelFirstOcc_add_kernelNum_succ {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    kernelFirstOcc k (m + 1) + kernelNum k (m + 1) =
      if (m + 1) % k = 1 then 2 * (kernelFirstOcc k m + kernelNum k m) + 1
      else 2 * (kernelFirstOcc k m + kernelNum k m) := by
  have := kernelNum_pos hk hm
  have ho := kernelFirstOcc_step (k := k) (i := m + 1) (by omega)
  have hn := kernelNum_step hk (show 2 ≤ m + 1 by omega)
  rw [Nat.add_sub_cancel] at ho hn; split_ifs at ho hn ⊢ <;> omega

/-- Exact separation identity `o_{n+1} = o_n + r_n + g_n` for `2 ≤ k` and `1 ≤ n`. -/
theorem kernelFirstOcc_succ_eq {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelFirstOcc k (n + 1) = kernelFirstOcc k n + kernelNum k n + gapLen k n := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [gapLen_two, Nat.add_zero]; exact kernelFirstOcc_two_succ n hn
  · induction n, hn using Nat.le_induction with
    | base =>
      rw [kernelFirstOcc_one, kernelNum_of_le le_rfl (by omega), gapLen_one,
        kernelFirstOcc_of_le hk (by omega) (by omega)]; simp
    | succ m hm ih =>
      have hsum := kernelFirstOcc_add_kernelNum_succ hk hm
      have ho2 := kernelFirstOcc_step (k := k) (i := m + 2) (by omega)
      have hg1 := gapLen_step hk3 (show 2 ≤ m + 1 by omega)
      rw [Nat.add_sub_cancel] at hg1; rw [show m + 2 - 1 = m + 1 by omega] at ho2
      rw [show m + 1 + 1 = m + 2 by omega]
      have hsucc : (m + 2) % k = 1 ↔ k ∣ (m + 1) := succ_mod_eq_one_iff_dvd hk
      by_cases hdvd : k ∣ (m + 1)
      · have hm1 : (m + 1) % k ≠ 1 := fun h ↦ not_dvd_of_mod_eq_one h hdvd
        simp only [hsucc.mpr hdvd, hm1, hdvd, true_or, ↓reduceIte] at hsum ho2 hg1; omega
      · simp only [mt hsucc.mp hdvd, ↓reduceIte] at ho2
        by_cases hm1 : (m + 1) % k = 1 <;>
          simp only [hm1, hdvd, or_true, or_self, ↓reduceIte] at hsum hg1 <;> omega

private lemma infSlice_two_mul_succ_gap {k m : ℕ} [NeZero k]
    (ih : List.infSlice (genPeriodDoublingSeq k) (kernelFirstOcc k m + kernelNum k m)
      (gapLen k m) = gapWord k m) :
    List.infSlice (genPeriodDoublingSeq k) (2 * (kernelFirstOcc k m + kernelNum k m))
      (2 * gapLen k m + 1) = genPeriodDoublingSubst k (gapWord k m) ++ [0] := by
  rw [List.infSlice_succ, infSlice_two_mul_genPeriodDoublingSeq, ih,
    show 2 * (kernelFirstOcc k m + kernelNum k m) + 2 * gapLen k m =
      2 * (kernelFirstOcc k m + kernelNum k m + gapLen k m) by omega,
    genPeriodDoublingSeq_two_mul]

/-- Exact slice identity: the slice of `genPeriodDoublingSeq k` of length `gapLen k n` starting at
`kernelFirstOcc k n + kernelNum k n` equals `gapWord k n` (`2 ≤ k`, `1 ≤ n`). -/
theorem infSlice_gapWord {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    List.infSlice (genPeriodDoublingSeq k) (kernelFirstOcc k n + kernelNum k n) (gapLen k n) =
      gapWord k n := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [gapLen_two, gapWord_two, List.infSlice_zero_right]
  · induction n, hn using Nat.le_induction with
    | base => rw [gapLen_one, gapWord_one, List.infSlice_zero_right]
    | succ m hm ih =>
      have hsum := kernelFirstOcc_add_kernelNum_succ hk hm
      have hlen := gapLen_step hk3 (show 2 ≤ m + 1 by omega)
      rw [Nat.add_sub_cancel] at hlen; rw [gapWord_def]; dsimp only
      simp only [show ¬ k ≤ 2 by omega, ↓reduceIte]
      by_cases hdvd : k ∣ (m + 1)
      · have hm1 : (m + 1) % k ≠ 1 := fun h ↦ not_dvd_of_mod_eq_one h hdvd
        simp only [hm1, hdvd, true_or, ↓reduceIte] at hsum hlen
        rw [hsum, hlen, infSlice_two_mul_genPeriodDoublingSeq, ih]; simp [hdvd]
      · by_cases hm1 : (m + 1) % k = 1
        · simp only [hm1, or_true, ↓reduceIte] at hsum hlen
          have hadd := congrArg List.tail (infSlice_two_mul_succ_gap ih)
          rw [show 2 * gapLen k m + 1 = 1 + 2 * gapLen k m by omega, List.infSlice_add,
            List.infSlice_one, List.singleton_append, List.tail_cons,
            tail_genPeriodDoublingSubst_append_zero_eq_mirrorSubst] at hadd
          rw [hsum, hlen, hadd]; simp [hdvd, hm1]
        · simp only [hm1, hdvd, or_self, ↓reduceIte] at hsum hlen
          rw [hsum, hlen, infSlice_two_mul_succ_gap ih]; simp [hdvd, hm1]

/-- Gap word `gapWord k n` as the slice between the first occurrences of `R_n` and `R_{n+1}`. -/
theorem gapWord_eq_infSlice_nthOccurrence {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    gapWord k n = List.infSlice (genPeriodDoublingSeq k)
      (nthOccurrence (genPeriodDoublingSeq k) (kernelWord k n) 1 + (kernelWord k n).length)
      (nthOccurrence (genPeriodDoublingSeq k) (kernelWord k (n + 1)) 1 -
        (nthOccurrence (genPeriodDoublingSeq k) (kernelWord k n) 1 +
          (kernelWord k n).length)) := by
  rw [nthOccurrence_kernelWord_one hk hn, nthOccurrence_kernelWord_one hk (Nat.succ_pos n),
    length_kernelWord hk n, kernelFirstOcc_succ_eq hk hn, Nat.add_sub_cancel_left,
    infSlice_gapWord hk hn]

/-- Finite kernel-gap prefix factorization
`R_1 G_1 ... R_n G_n = infPrefix (genPeriodDoublingSeq k) (kernelFirstOcc k (n + 1))`. -/
theorem ascWordProd_kernelWord_append_gapWord_eq_infPrefix {k n : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) 1 n =
      List.infPrefix (genPeriodDoublingSeq k) (kernelFirstOcc k (n + 1)) := by
  induction n with | zero => simp | succ n ih =>
    rw [ascWordProd_succ_right _ (Nat.succ_le_succ (Nat.zero_le n)), ih, ← List.append_assoc,
      ← infSlice_kernelFirstOcc hk (Nat.add_one_pos n), List.append_assoc,
      ← infSlice_gapWord hk (Nat.add_one_pos n), ← List.infSlice_add, ← List.infPrefix_add,
      ← Nat.add_assoc, ← kernelFirstOcc_succ_eq hk (Nat.add_one_pos n)]

private lemma range_flatMap_eq_ascWordProd {α : Type*} (f : ℕ → List α) (n : ℕ) :
    (List.range n).flatMap (fun i ↦ f (i + 1)) = ascWordProd f 1 n := by
  induction n with | zero => simp | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      ascWordProd_succ_right _ (Nat.succ_le_succ (Nat.zero_le n))]

/-- Complete kernel-gap factorization `∏_{i ≥ 1} (R_i G_i) = genPeriodDoublingSeq k` for `2 ≤ k`. -/
theorem infWordProd_kernelWord_append_gapWord {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    infWordProd (fun i ↦ kernelWord k (i + 1) ++ gapWord k (i + 1))
      (fun i ↦ by simp [kernelWord_ne_nil hk (Nat.succ_pos i)]) = genPeriodDoublingSeq k :=
  infWordProd_eq_iff.mpr fun n ↦ by
    rw [range_flatMap_eq_ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) n,
      ascWordProd_kernelWord_append_gapWord_eq_infPrefix hk, List.length_infPrefix]

/-- Explicit verification of `G_1, ..., G_5` for `genPeriodDoublingSeq 3`. -/
theorem example2_three_gaps :
    [1, 2, 3, 4, 5].map (gapWord 3) =
      [[], [0], [0, 1], [1, 0, 2, 0], [0, 2, 0, 1, 0, 0, 0, 1, 0]] := by
  simp +decide [gapWord, genPeriodDoublingExchange_def]

end GapWords

/-! ### 2. Prefix-Splitting Laws of `W_n`, `W_{n,1}`, and `R_n` -/

section KernelWordDecompositions

private def kernelPrefixLen (k n : ℕ) : ℕ := if k ∣ n then kernelNum k n + 1 else kernelNum k n

private lemma kernelPrefixLen_le_kernelNum_succ {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kernelPrefixLen k n ≤ kernelNum k (n + 1) := by
  dsimp only [kernelPrefixLen]
  rcases le_or_gt (n + 1) k with hle | hgt
  · have hndvd : ¬ k ∣ n := fun h ↦ by have := Nat.le_of_dvd hn h; omega
    simp only [hndvd, ↓reduceIte]
    rw [kernelNum_of_le hn (by omega), kernelNum_of_le (Nat.succ_pos n) hle]
  · have := kernelNum_pos hk hn
    rw [kernelNum_step hk (show 2 ≤ n + 1 by omega), Nat.add_sub_cancel]
    by_cases hdvd : k ∣ n
    · simp only [hdvd, (succ_mod_eq_one_iff_dvd hk).mpr hdvd, ↓reduceIte]; omega
    · simp only [hdvd, mt (succ_mod_eq_one_iff_dvd hk).mp hdvd, ↓reduceIte]; omega

private lemma length_wordFactor1_kernelPrefixLen {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 1 ≤ n) :
    (wordFactor1 (kernelWord k (n + 1)) 1 (kernelPrefixLen k n)).length = kernelPrefixLen k n := by
  rw [wordFactor1_one_left, List.length_take_of_le]
  rw [length_kernelWord hk (n + 1)]; exact kernelPrefixLen_le_kernelNum_succ hk hn

/-- Kernel-gap prefix factorization `W_n = R_1 G_1 ... R_n G_n R_{n+1}[1, c_n]` (`2 ≤ k`,
`1 ≤ n`), where `c_n = r_n + 1` if `k ∣ n` and `r_n` otherwise. -/
theorem genPeriodDoublingWord_eq_ascWordProd_kernel_gap {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 1 ≤ n) :
    genPeriodDoublingWord k n =
      ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) 1 n ++
        (if k ∣ n then wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n + 1)
         else wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n)) := by
  have hite : (if k ∣ n then wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n + 1)
      else wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n)) =
      wordFactor1 (kernelWord k (n + 1)) 1 (kernelPrefixLen k n) := by
    dsimp only [kernelPrefixLen]; split_ifs <;> rfl
  rw [hite, genPeriodDoublingWord_eq_infPrefix, ← kernelFirstOcc_succ_add_eq_two_pow hk hn,
    List.infPrefix_add, ascWordProd_kernelWord_append_gapWord_eq_infPrefix hk, wordFactor1_one_left,
    ← infSlice_kernelFirstOcc hk (Nat.succ_pos n), List.infSlice_take,
    Nat.min_eq_left (kernelPrefixLen_le_kernelNum_succ hk hn)]; rfl

/-- Kernel-gap factorization of the block `W_{n,1}` in terms of `R_{n+1}`, `G_{n+1}`, and
`R_{n+2}` (`2 ≤ k`, `1 ≤ n`), with `r_{n+1} + 1` when `k ∣ (n + 1)`. -/
theorem genPeriodDoublingBlock_one_eq_drop_kernel_gap {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 1 ≤ n) :
    genPeriodDoublingBlock k n (pdLetter k 1) =
      (kernelWord k (n + 1)).drop (if k ∣ n then kernelNum k n + 1 else kernelNum k n) ++
        gapWord k (n + 1) ++
        wordFactor1 (kernelWord k (n + 2)) 1
          (if k ∣ (n + 1) then kernelNum k (n + 1) + 1 else kernelNum k (n + 1)) := by
  apply List.append_cancel_left (as := genPeriodDoublingWord k n)
  rw [← genPeriodDoublingWord_succ, genPeriodDoublingWord_eq_ascWordProd_kernel_gap hk (by omega),
    ascWordProd_succ_right _ (show 1 ≤ n + 1 by omega),
    genPeriodDoublingWord_eq_ascWordProd_kernel_gap hk hn, show n + 1 + 1 = n + 2 by omega]
  have htake : wordFactor1 (kernelWord k (n + 1)) 1 (kernelPrefixLen k n) ++
      (kernelWord k (n + 1)).drop (kernelPrefixLen k n) = kernelWord k (n + 1) := by
    rw [wordFactor1_one_left, List.take_append_drop]
  dsimp only [kernelPrefixLen] at htake
  simp only [List.append_assoc]; conv_lhs => rhs; rw [← htake]
  simp only [List.append_assoc]; split_ifs <;> rfl

/-- Free-group inverse factorization of `W_{n,1}` via `R_{n+1}[1, c_n]⁻¹`, `R_{n+1}`, `G_{n+1}`,
and `R_{n+2}[1, c_{n+1}]`. -/
theorem toFreeGroup_genPeriodDoublingBlock_one_eq {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 1 ≤ n) :
    FreeGroup.mk ((genPeriodDoublingBlock k n (pdLetter k 1)).map (·, true)) =
      (FreeGroup.mk ((wordFactor1 (kernelWord k (n + 1)) 1
        (if k ∣ n then kernelNum k n + 1 else kernelNum k n)).map (·, true)))⁻¹ *
        FreeGroup.mk ((kernelWord k (n + 1)).map (·, true)) *
        FreeGroup.mk ((gapWord k (n + 1)).map (·, true)) *
        FreeGroup.mk ((wordFactor1 (kernelWord k (n + 2)) 1
          (if k ∣ (n + 1) then kernelNum k (n + 1) + 1
           else kernelNum k (n + 1))).map (·, true)) := by
  let c := kernelPrefixLen k n
  have hdrop : (FreeGroup.mk ((wordFactor1 (kernelWord k (n + 1)) 1 c).map (·, true)))⁻¹ *
      FreeGroup.mk ((kernelWord k (n + 1)).map (·, true)) =
      FreeGroup.mk (((kernelWord k (n + 1)).drop c).map (·, true)) := by
    conv_lhs =>
      arg 2; rw [← List.take_append_drop c (kernelWord k (n + 1)), ← wordFactor1_one_left]
    rw [List.map_append, ← FreeGroup.mul_mk, inv_mul_cancel_left]
  rw [genPeriodDoublingBlock_one_eq_drop_kernel_gap hk hn, List.map_append, List.map_append,
    ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  dsimp only [c, kernelPrefixLen] at hdrop; rw [hdrop]

/-- Counterexample witnessing that omitting `+ 1` on `R_{n+2}` in the `W_{n,1}` factorization fails
when `k ∣ (n + 1)` (`k = 3`, `n = 2`). -/
theorem genPeriodDoublingBlock_one_three_two_ne_literal :
    genPeriodDoublingBlock 3 2 (pdLetter 3 1) ≠
      (kernelWord 3 3).drop (kernelNum 3 2) ++ gapWord 3 3 ++
        wordFactor1 (kernelWord 3 4) 1 (kernelNum 3 3) := by
  intro h; have hlen := congrArg List.length h
  rw [length_genPeriodDoublingBlock, List.length_append, List.length_append, List.length_drop,
    length_kernelWord (by decide) 3, kernelNum_of_le (by decide) (by decide : 2 ≤ 3),
    kernelNum_of_le (by decide) (by decide : 3 ≤ 3), wordFactor1_one_left, List.length_take,
    length_kernelWord (by decide) 4, kernelNum_add_one 3 (by decide)] at hlen
  have hgap : (gapWord 3 3).length = 2 := by
    simp +decide [gapWord, genPeriodDoublingExchange_def]
  omega

/-- Remaining-length identity `r_n - c_{n-1} = o_{n-k} + r_{n-k}` for `2 ≤ k` and `k + 1 ≤ n`. -/
theorem kernelPrefixTailLen_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (if n % k = 1 then kernelNum k (n - 1) else kernelNum k (n - 1) - 1) =
      kernelFirstOcc k (n - k) + kernelNum k (n - k) := by
  let f : ℕ → ℕ := fun m ↦ if m % k = 1 then kernelNum k (m - 1) else kernelNum k (m - 1) - 1
  let g : ℕ → ℕ := fun m ↦ kernelFirstOcc k (m - k) + kernelNum k (m - k)
  change f n = g n; induction n, hn using Nat.le_induction with
  | base =>
    dsimp only [f, g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((succ_mod_eq_one_iff_dvd hk).mpr dvd_rfl) h,
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, kernelNum_of_le (by omega) le_rfl,
      kernelNum_of_le le_rfl (by omega), kernelFirstOcc_one]
  | succ m hm ih =>
    have hf : f (m + 1) = if (m + 1) % k = 1 then 2 * f m + 1 else 2 * f m := by
      have := kernelNum_pos hk (show 1 ≤ m - 1 by omega)
      have hrm := kernelNum_step hk (show 2 ≤ m by omega); dsimp only [f]; rw [Nat.add_sub_cancel]
      by_cases h1 : (m + 1) % k = 1
      · have hm_mod : m % k ≠ 1 := by
          rw [Nat.dvd_iff_mod_eq_zero.mp ((succ_mod_eq_one_iff_dvd hk).mp h1)]; omega
        simp only [h1, hm_mod, ↓reduceIte] at hrm ⊢; omega
      · by_cases hm_mod : m % k = 1 <;> simp only [h1, hm_mod, ↓reduceIte] at hrm ⊢ <;> omega
    have hg : g (m + 1) = if (m + 1) % k = 1 then 2 * g m + 1 else 2 * g m := by
      have hmod : (m - k + 1) % k = (m + 1) % k := by
        conv_rhs => rw [show m + 1 = (m - k + 1) + k by omega, Nat.add_mod_right]
      dsimp only [g]; rw [show m + 1 - k = m - k + 1 by omega,
        kernelFirstOcc_add_kernelNum_succ hk (show 1 ≤ m - k by omega), hmod]
    rw [hf, hg, ih]

private lemma wordFactor1_genPeriodDoublingWord_tail {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : k + 1 ≤ n) :
    wordFactor1 (genPeriodDoublingWord k (n - k)) 1
        (if n % k = 1 then kernelNum k (n - 1) else kernelNum k (n - 1) - 1) =
      List.infPrefix (genPeriodDoublingSeq k) (kernelFirstOcc k (n - k) + kernelNum k (n - k)) := by
  have := kernelNum_add_two_mul_kernelFirstOcc hk (show 1 ≤ n - k by omega)
  have := @Nat.one_le_two_pow (n - k)
  rw [kernelPrefixTailLen_eq hk hn, wordFactor1_one_left, genPeriodDoublingWord_eq_infPrefix,
    List.infPrefix_take, Nat.min_eq_left (by omega)]

/-- Prefix-splitting of `kernelWord k n` into `R_n[1, c_{n-1}]` and a prefix of `W_{n-k}` for
`2 ≤ k` and `k ≤ n` (`W_{n-k}` is undefined for `1 ≤ n < k`). -/
theorem kernelWord_eq_wordFactor1_append_genPeriodDoublingWord {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : k ≤ n) :
    kernelWord k n =
      if n % k = 1 then
        wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1) + 1) ++
          wordFactor1 (genPeriodDoublingWord k (n - k)) 1 (kernelNum k (n - 1))
      else
        wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1)) ++
          wordFactor1 (genPeriodDoublingWord k (n - k)) 1 (kernelNum k (n - 1) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · have hmod : k % k ≠ 1 := by rw [Nat.mod_self]; decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, Nat.sub_self,
      kernelNum_of_le (by omega) (by omega), Nat.sub_self,
      wordFactor1_eq_nil_of_lt le_rfl Nat.zero_lt_one, List.append_nil, wordFactor1_one_left,
      List.take_of_length_le (by rw [length_kernelWord hk, kernelNum_of_le (by omega) le_rfl])]
  · let c := kernelPrefixLen k (n - 1)
    let d := if n % k = 1 then kernelNum k (n - 1) else kernelNum k (n - 1) - 1
    have hc : c = if n % k = 1 then kernelNum k (n - 1) + 1 else kernelNum k (n - 1) := by
      dsimp only [c, kernelPrefixLen]
      simp only [mod_eq_one_iff_dvd_pred hk (by omega : 1 ≤ n)]
    have hr_n : kernelNum k n = c + d := by
      have := kernelNum_pos hk (show 1 ≤ n - 1 by omega)
      have hs := kernelNum_step hk (show 2 ≤ n by omega); dsimp only [d]; rw [hc, hs]
      split_ifs <;> omega
    have hpow : kernelFirstOcc k n + c = 2 ^ (n - 1) := by
      simpa [c, kernelPrefixLen, show n - 1 + 1 = n by omega] using
        kernelFirstOcc_succ_add_eq_two_pow hk (show 1 ≤ n - 1 by omega)
    have := kernelPrefixTailLen_eq hk hn1
    have := kernelNum_add_two_mul_kernelFirstOcc hk (show 1 ≤ n - k by omega)
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n - k ≤ n - 1 by omega)
    have := @Nat.one_le_two_pow (n - k)
    have hdrop : (kernelWord k n).drop c = wordFactor1 (genPeriodDoublingWord k (n - k)) 1 d := by
      rw [← infSlice_kernelFirstOcc hk (by omega), hr_n, List.infSlice_drop,
        Nat.add_sub_cancel_left, hpow,
        infSlice_two_pow_genPeriodDoublingSeq_eq_infPrefix k (by omega : d ≤ 2 ^ (n - 1) - 1),
        wordFactor1_one_left, genPeriodDoublingWord_eq_infPrefix, List.infPrefix_take,
        Nat.min_eq_left (by omega)]
    conv_lhs => rw [← List.take_append_drop c (kernelWord k n), ← wordFactor1_one_left, hdrop, hc]
    split_ifs with h <;> simp only [d, h, ↓reduceIte]

/-- Decomposition of `R_n` into `R_n[1, c_{n-1}]`, `W_{n-(k+1)}`, and the tail of `R_{n-k}` for
`2 ≤ k` and `k + 1 ≤ n`. -/
theorem kernelWord_eq_wordFactor1_append_word_append_wordFactor1 {k n : ℕ} [NeZero k]
    (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    kernelWord k n =
      if n % k = 1 then
        wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1) + 1) ++
          genPeriodDoublingWord k (n - (k + 1)) ++
          wordFactor1 (kernelWord k (n - k)) (kernelNum k (n - (k + 1)) + 2) (kernelNum k (n - k))
      else
        wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1)) ++
          genPeriodDoublingWord k (n - (k + 1)) ++
          wordFactor1 (kernelWord k (n - k)) (kernelNum k (n - (k + 1)) + 1) (kernelNum k (n - k))
      := by
  have htail : List.infPrefix (genPeriodDoublingSeq k)
      (kernelFirstOcc k (n - k) + kernelNum k (n - k)) =
      genPeriodDoublingWord k (n - (k + 1)) ++
        wordFactor1 (kernelWord k (n - k))
          ((if n % k = 1 then kernelNum k (n - (k + 1)) + 1 else kernelNum k (n - (k + 1))) + 1)
          (kernelNum k (n - k)) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp only [Nat.add_sub_self_left, Nat.sub_self,
        (succ_mod_eq_one_iff_dvd hk).mpr dvd_rfl, ↓reduceIte, kernelFirstOcc_one,
        kernelNum_zero, Nat.zero_add, kernelNum_of_le le_rfl (by omega : 1 ≤ k)]
      rw [wordFactor1_eq_nil_of_lt (by decide) (by decide), List.append_nil,
        genPeriodDoublingWord_eq_infPrefix, pow_zero]
    · let m := n - (k + 1)
      have hm1 : 1 ≤ m := by omega
      have hnk : n - k = m + 1 := by omega
      have hk_dvd : k ∣ m ↔ n % k = 1 := by
        rw [← succ_mod_eq_one_iff_dvd hk, ← hnk]
        conv_rhs => rw [show n = (n - k) + k by omega, Nat.add_mod_right]
      have hpow_m : kernelFirstOcc k (m + 1) + kernelPrefixLen k m = 2 ^ m :=
        kernelFirstOcc_succ_add_eq_two_pow hk hm1
      have hle_m := kernelPrefixLen_le_kernelNum_succ hk hm1
      have hspl : kernelFirstOcc k (m + 1) + kernelNum k (m + 1) =
          2 ^ m + (kernelNum k (m + 1) - kernelPrefixLen k m) := by omega
      rw [hnk, hspl, List.infPrefix_add, ← genPeriodDoublingWord_eq_infPrefix, ← hpow_m,
        ← List.infSlice_drop, infSlice_kernelFirstOcc hk (by omega : 1 ≤ m + 1),
        drop_eq_wordFactor1 (by rw [length_kernelWord hk (m + 1)]; exact hle_m),
        length_kernelWord hk (m + 1)]
      dsimp only [kernelPrefixLen]; simp only [hk_dvd]; rfl
  have hpref := wordFactor1_genPeriodDoublingWord_tail hk hn
  conv_lhs => rw [kernelWord_eq_wordFactor1_append_genPeriodDoublingWord hk (by omega)]
  split_ifs at hpref htail ⊢ with h <;> rw [hpref, htail, List.append_assoc]

/-- Kernel-gap factorization of `R_n` (`2 ≤ k`, `k + 1 ≤ n`) into `R_n[1, c_{n-1}]`,
`R_1 G_1 ... R_{n-(k+1)} G_{n-(k+1)}`, and `R_{n-k}`. -/
theorem kernelWord_eq_wordFactor1_append_ascWordProd_kernel_gap {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : k + 1 ≤ n) :
    kernelWord k n =
      (if n % k = 1 then wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1) + 1)
       else wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1))) ++
        ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) 1 (n - (k + 1)) ++
        kernelWord k (n - k) := by
  have htail := wordFactor1_genPeriodDoublingWord_tail hk hn
  have hpref : List.infPrefix (genPeriodDoublingSeq k) (kernelFirstOcc k (n - k)) =
      ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) 1 (n - (k + 1)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega,
      ← ascWordProd_kernelWord_append_gapWord_eq_infPrefix hk]
  rw [List.infPrefix_add, hpref, infSlice_kernelFirstOcc hk (by omega)] at htail
  conv_lhs => rw [kernelWord_eq_wordFactor1_append_genPeriodDoublingWord hk (by omega)]
  split_ifs with h <;> simp only [h, ↓reduceIte] at htail <;> rw [htail, List.append_assoc]

end KernelWordDecompositions

/-! ### 3. Inductive Gap Word Factorization, Length Laws, and `WordGap` Non-Vacuity -/

section GapTheoremAndLengths

/-- Positive prefix word `∗⁻¹ = R_{n+1}[1, c_n]` whose formal inverse cancels the suffix of
`s_k^{n-2}(2)` in the recursive formula for `gapWord k n`. -/
def gapStarPrefix (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) :=
  if k ∣ n then wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n + 1)
  else wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n)

lemma gapStarPrefix_def (k : ℕ) [NeZero k] (n : ℕ) :
    gapStarPrefix k n =
      if k ∣ n then wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n + 1)
      else wordFactor1 (kernelWord k (n + 1)) 1 (kernelNum k n) := by rfl

/-- Length of `gapStarPrefix k n` (`2 ≤ k`, `1 ≤ n`). -/
@[simp] theorem length_gapStarPrefix {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (gapStarPrefix k n).length = if k ∣ n then kernelNum k n + 1 else kernelNum k n := by
  have hlen := length_wordFactor1_kernelPrefixLen hk hn
  rw [gapStarPrefix_def]; dsimp only [kernelPrefixLen] at hlen
  split_ifs with hdvd <;> simpa [hdvd] using hlen

private lemma descWordProd_kernel_gap_eq_ascWordProd {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hn : k + 1 ≤ n) :
    descWordProd (fun i ↦ kernelWord k (n - i) ++ gapWord k (n - i)) (k - 1) 2 =
      ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) (n - k + 1) (n - 2) := by
  have hmap : (List.Ico 2 (k - 1 + 1)).reverse.map (n - ·) = List.Ico (n - k + 1) (n - 2 + 1) := by
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ ↦ ?_
    simp only [List.Ico, List.length_map, List.length_reverse, List.length_range'] at ht₁ ht₂
    simp only [List.Ico, List.getElem_map, List.getElem_reverse, List.getElem_range',
      List.length_range']; omega
  rw [descWordProd_def, ascWordProd_def, ← hmap, List.flatMap_map]

/-- Positive-word identity `G_n ++ ∗⁻¹` equals the descending kernel-gap block product followed by
`R_{n-1}[1, c_{n-2}] ++ W_{n-2, 2}` for `3 ≤ k` and `k + 1 ≤ n`. -/
theorem gapWord_append_gapStarPrefix_eq {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    gapWord k n ++ gapStarPrefix k n =
      gapWord k (n - k) ++
        descWordProd (fun i ↦ kernelWord k (n - i) ++ gapWord k (n - i)) (k - 1) 2 ++
        (if (n - 1) % k = 1 then wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2) + 1)
         else wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2))) ++
        genPeriodDoublingBlock k (n - 2) (pdLetter k 2) := by
  have hk2 : 2 ≤ k := by omega
  have hw_expand : genPeriodDoublingWord k n =
      genPeriodDoublingWord k (n - 1) ++ genPeriodDoublingWord k (n - 2) ++
        genPeriodDoublingBlock k (n - 2) (pdLetter k 2) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, genPeriodDoublingWord_succ,
      show n - 1 = (n - 2) + 1 by omega, genPeriodDoublingBlock_succ,
      genPeriodDoublingExchange_pdLetter k 1]
    rw [show n - 2 + 1 = n - 1 by omega, ← List.append_assoc]
  have hw1 : genPeriodDoublingWord k (n - 1) =
      ascWordProd (fun j ↦ kernelWord k j ++ gapWord k j) 1 (n - 1) ++
        (if k ∣ (n - 1) then wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1) + 1)
         else wordFactor1 (kernelWord k n) 1 (kernelNum k (n - 1))) := by
    simpa only [show n - 1 + 1 = n by omega] using
      genPeriodDoublingWord_eq_ascWordProd_kernel_gap hk2 (show 1 ≤ n - 1 by omega)
  have hw2 := genPeriodDoublingWord_eq_ascWordProd_kernel_gap hk2 (show 1 ≤ n - 2 by omega)
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 = n - 1 - 1 by omega] at hw2
  simp only [← mod_eq_one_iff_dvd_pred hk2 (show 1 ≤ n - 1 by omega)] at hw2
  rw [show n - 1 - 1 = n - 2 by omega] at hw2
  have hsp1 := ascWordProd_append_consecutive (fun j ↦ kernelWord k j ++ gapWord k j)
    (lo := 1) (mid := n - k) (hi := n - 2) (by omega) (by omega)
  have hsp2 := ascWordProd_append_consecutive (fun j ↦ kernelWord k j ++ gapWord k j)
    (lo := 1) (mid := n - (k + 1)) (hi := n - k) (by omega) (by omega)
  rw [show n - (k + 1) + 1 = n - k by omega, ascWordProd_self] at hsp2
  rw [genPeriodDoublingWord_eq_ascWordProd_kernel_gap hk2 (show 1 ≤ n by omega),
    ← gapStarPrefix_def, show n = (n - 1) + 1 by omega, ascWordProd_succ_right _ (by omega),
    show n - 1 + 1 = n by omega, hw1, hw2, ← hsp1, ← hsp2,
    ← descWordProd_kernel_gap_eq_ascWordProd hk hn] at hw_expand
  simp only [List.append_assoc] at hw_expand
  have hw_step := List.append_cancel_left hw_expand
  have hr_comb := (kernelWord_eq_wordFactor1_append_ascWordProd_kernel_gap hk2 hn).symm
  simp only [mod_eq_one_iff_dvd_pred hk2 (show 1 ≤ n by omega)] at hr_comb
  rw [← List.append_assoc (if k ∣ n - 1 then _ else _),
    ← List.append_assoc _ (kernelWord k (n - k)), hr_comb] at hw_step
  simpa only [List.append_assoc] using List.append_cancel_left hw_step

/-- Length bound on `gapStarPrefix k n` by `genPeriodDoublingBlockNum k (n - 2) (pdLetter k 2)`. -/
theorem length_gapStarPrefix_le_blockNum {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    (gapStarPrefix k n).length ≤ genPeriodDoublingBlockNum k (n - 2) (pdLetter k 2) := by
  rw [length_gapStarPrefix (by omega) (by omega), genPeriodDoublingBlockNum_eq_two_pow]
  have := kernelNum_le_two_pow_sub_one (by omega : 2 ≤ k) (show k ≤ n by omega)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show n - k + 1 ≤ n - 2 by omega)
  have := @Nat.one_le_two_pow (n - k + 1); split_ifs <;> omega

private lemma suffix_and_prefix_of_append_eq {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : b.length ≤ d.length) :
    b <:+ d ∧ a = c ++ d.take (d.length - b.length) := by
  have hsuff : b <:+ d := by
    have h1 : b.reverse <+: (a ++ b).reverse := by
      rw [List.reverse_append]; exact List.prefix_append _ _
    have h2 : d.reverse <+: (c ++ d).reverse := by
      rw [List.reverse_append]; exact List.prefix_append _ _
    rw [h] at h1; rw [← List.reverse_reverse b, ← List.reverse_reverse d]
    exact List.reverse_suffix.mpr
      (by simpa using List.prefix_of_prefix_length_le h1 h2 (by simpa using hle))
  refine ⟨hsuff, ?_⟩; rcases hsuff with ⟨t, ht⟩
  have hlt : t.length = d.length - b.length := by
    have := congrArg List.length ht; simp only [List.length_append] at this; omega
  have hta : t = d.take (d.length - b.length) := by
    conv_rhs => rhs; rw [← ht]
    exact (List.take_left' hlt).symm
  rw [← ht, ← List.append_assoc] at h; exact List.append_cancel_right (by simpa only [hta] using h)

/-- Suffix property of `gapStarPrefix k n` in `s_k^{n-2}(2)` (`3 ≤ k`, `k + 1 ≤ n`). -/
theorem gapStarPrefix_isSuffix_block_two {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    gapStarPrefix k n <:+ genPeriodDoublingBlock k (n - 2) (pdLetter k 2) :=
  (suffix_and_prefix_of_append_eq (gapWord_append_gapStarPrefix_eq hk hn)
    (by simpa only [genPeriodDoublingBlockNum_eq_two_pow, length_genPeriodDoublingBlock] using
      length_gapStarPrefix_le_blockNum hk hn)).1

/-- `gapStarPrefix k n` is never a suffix of `s_k^{n-2}(0) = genPeriodDoublingWord k (n - 2)` for
`3 ≤ k` and `k + 1 ≤ n`. -/
theorem not_gapStarPrefix_isSuffix_genPeriodDoublingWord {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hn : k + 1 ≤ n) : ¬ (gapStarPrefix k n <:+ genPeriodDoublingWord k (n - 2)) := by
  intro hsuff_w
  have hne : gapStarPrefix k n ≠ [] := List.ne_nil_of_length_pos <| by
    rw [length_gapStarPrefix (by omega) (by omega)]
    have := kernelNum_pos (by omega : 2 ≤ k) (by omega : 1 ≤ n); split_ifs <;> omega
  have hlast_eq : ∀ {u s : List (Fin k)} {a : Fin k} (hu : u ≠ []),
      u <:+ s ++ [a] → u.getLast hu = a := fun hu ⟨p, hp⟩ ↦ by
    have hget := congrArg (·.getLast?) hp
    rwa [List.getLast?_append_of_ne_nil _ hu,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      List.getLast?_eq_getLast_of_ne_nil hu, Option.some.injEq] at hget
  have hsuff_b := gapStarPrefix_isSuffix_block_two hk hn
  rw [genPeriodDoublingBlock_eq_palPrefix_append, val_pdLetter,
    Nat.mod_eq_of_lt (by omega : 2 < k), Nat.add_comm 2 (n - 2),
    show n - 2 + 2 = n by omega] at hsuff_b
  rw [genPeriodDoublingWord_eq_palPrefix_append] at hsuff_w
  have hv := congrArg Fin.val ((hlast_eq hne hsuff_b).symm.trans (hlast_eq hne hsuff_w))
  rw [val_pdLetter, val_pdLetter] at hv
  have hv2 : ((n - 2) + 2) % k = (n - 2) % k := by simpa [show n - 2 + 2 = n by omega] using hv
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < k)] at hv2
  have := Nat.mod_lt (n - 2) (by omega : 0 < k)
  by_cases hlt : (n - 2) % k + 2 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
  · rw [show (n - 2) % k + 2 = ((n - 2) % k + 2 - k) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv2; omega

/-- Explicit `List` formula for `gapWord k n` via `take` on `s_k^{n-2}(2)` (`3 ≤ k`, `k + 1 ≤ n`).
-/
theorem gapWord_eq_append_take_block_two {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    gapWord k n =
      gapWord k (n - k) ++
        descWordProd (fun i ↦ kernelWord k (n - i) ++ gapWord k (n - i)) (k - 1) 2 ++
        (if (n - 1) % k = 1 then wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2) + 1)
         else wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2))) ++
        (genPeriodDoublingBlock k (n - 2) (pdLetter k 2)).take
          (genPeriodDoublingBlockNum k (n - 2) (pdLetter k 2) - (gapStarPrefix k n).length) := by
  simpa only [genPeriodDoublingBlockNum_eq_two_pow, length_genPeriodDoublingBlock] using
    (suffix_and_prefix_of_append_eq (gapWord_append_gapStarPrefix_eq hk hn)
      (by simpa only [genPeriodDoublingBlockNum_eq_two_pow, length_genPeriodDoublingBlock] using
        length_gapStarPrefix_le_blockNum hk hn)).2

/-- Free-group formula for `gapWord k n` using `(gapStarPrefix k n)⁻¹` (`3 ≤ k`, `k + 1 ≤ n`). -/
theorem toFreeGroup_gapWord_eq {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    FreeGroup.mk ((gapWord k n).map (·, true)) =
      FreeGroup.mk ((gapWord k (n - k)).map (·, true)) *
        FreeGroup.mk
          ((descWordProd (fun i ↦ kernelWord k (n - i) ++ gapWord k (n - i)) (k - 1) 2).map
            (·, true)) *
        FreeGroup.mk (((if (n - 1) % k = 1 then
            wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2) + 1)
          else wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2)))).map (·, true)) *
        FreeGroup.mk ((genPeriodDoublingBlock k (n - 2) (pdLetter k 2)).map (·, true)) *
        (FreeGroup.mk ((gapStarPrefix k n).map (·, true)))⁻¹ := by
  have heq := congrArg (fun l : List (Fin k) ↦ FreeGroup.mk (l.map (·, true)))
    (gapWord_append_gapStarPrefix_eq hk hn)
  simp only [List.map_append, ← FreeGroup.mul_mk] at heq; exact eq_mul_inv_of_mul_eq heq

/-- Recursive length formula for `gapLen k n` (`3 ≤ k`, `k + 1 ≤ n`). -/
theorem gapLen_eq_rec {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : k + 1 ≤ n) :
    gapLen k n =
      if (n - 1) % k = 1 then
        gapLen k (n - k) + (∑ i ∈ Finset.Ico 2 k, kernelNum k (n - i)) +
          (∑ i ∈ Finset.Ico 2 k, gapLen k (n - i)) + kernelNum k (n - 2) + 1 +
          genPeriodDoublingBlockNum k (n - 2) (pdLetter k 2) - (gapStarPrefix k n).length
      else
        gapLen k (n - k) + (∑ i ∈ Finset.Ico 2 k, kernelNum k (n - i)) +
          (∑ i ∈ Finset.Ico 2 k, gapLen k (n - i)) + kernelNum k (n - 2) +
          genPeriodDoublingBlockNum k (n - 2) (pdLetter k 2) - (gapStarPrefix k n).length := by
  have hk2 : 2 ≤ k := by omega
  have hlen := congrArg List.length (gapWord_append_gapStarPrefix_eq hk hn)
  have := length_gapStarPrefix_le_blockNum hk hn
  have hdesc : (descWordProd (fun i ↦ kernelWord k (n - i) ++ gapWord k (n - i)) (k - 1) 2).length =
      (∑ i ∈ Finset.Ico 2 k, kernelNum k (n - i)) + (∑ i ∈ Finset.Ico 2 k, gapLen k (n - i)) := by
    rw [length_descWordProd, show k - 1 + 1 = k by omega, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [List.length_append, length_kernelWord hk2 (n - i), gapLen_def]
  have hpref : (if (n - 1) % k = 1 then
      wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2) + 1)
      else wordFactor1 (kernelWord k (n - 1)) 1 (kernelNum k (n - 2))).length =
      if (n - 1) % k = 1 then kernelNum k (n - 2) + 1 else kernelNum k (n - 2) := by
    have hlen2 := length_wordFactor1_kernelPrefixLen hk2 (show 1 ≤ n - 2 by omega)
    dsimp only [kernelPrefixLen] at hlen2
    rw [show n - 2 + 1 = n - 1 by omega] at hlen2
    have hm_iff : (n - 1) % k = 1 ↔ k ∣ n - 2 := by
      simpa [show n - 2 + 1 = n - 1 by omega] using succ_mod_eq_one_iff_dvd hk2 (n := n - 2)
    by_cases hm : (n - 1) % k = 1 <;> simp only [hm, hm_iff.mp, ↓reduceIte] at hlen2 ⊢
    · exact hlen2
    · simp only [← hm_iff, hm, ↓reduceIte] at hlen2; exact hlen2
  simp only [List.length_append, ← gapLen_def, ← genPeriodDoublingBlockNum_def, hdesc,
    hpref] at hlen; split_ifs at hlen ⊢ <;> omega

/-- Blockwise closed form on each period-`k` block `q * k + 1 ≤ n ≤ (q + 1) * k - 1` (`3 ≤ k`). -/
theorem gapLen_eq_two_pow_on_block {k q n : ℕ} [NeZero k] (hk : 3 ≤ k) (hlo : q * k + 1 ≤ n)
    (hhi : n ≤ (q + 1) * k - 1) :
    gapLen k n = (gapLen k (q * k + 1) + 1) * 2 ^ (n - (q * k + 1)) - 1 := by
  induction n, hlo using Nat.le_induction with | base => simp | succ m hm ih =>
    have hstep := gapLen_step hk (show 2 ≤ m + 1 by omega)
    have hrem : (m + 1) % k = m + 1 - q * k := by
      conv_lhs => rw [show m + 1 = (m + 1 - q * k) + q * k by omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.one_mul] at hhi; omega)
    have hndvd : ¬ k ∣ (m + 1) := by rw [Nat.dvd_iff_mod_eq_zero, hrem]; omega
    simp only [hndvd, show (m + 1) % k ≠ 1 by omega, or_self, ↓reduceIte,
      Nat.add_sub_cancel] at hstep
    rw [hstep, ih (by omega), show m + 1 - (q * k + 1) = (m - (q * k + 1)) + 1 by omega,
      pow_succ', Nat.mul_left_comm]
    have hpos : 1 ≤ (gapLen k (q * k + 1) + 1) * 2 ^ (m - (q * k + 1)) :=
      Nat.mul_pos (Nat.succ_pos _) (@Nat.one_le_two_pow (m - (q * k + 1)))
    omega

/-- Closed-form gap length `g_n = (g_{k+1} + 1) * 2^{n - (k + 1)} - 1` on `k + 1 ≤ n ≤ 2 * k - 1`
for `3 ≤ k`. -/
theorem gapLen_eq_two_pow_on_first_block {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hlo : k + 1 ≤ n)
    (hhi : n ≤ 2 * k - 1) :
    gapLen k n = (gapLen k (k + 1) + 1) * 2 ^ (n - (k + 1)) - 1 := by
  simpa only [Nat.one_mul, show (1 + 1) * k = 2 * k by omega] using
    gapLen_eq_two_pow_on_block hk (q := 1) (by omega) hhi

/-- Exact global closed form `2 * g_n + 3 * r_n = 2^n - 1` (if `k ∣ n`) or `2^n + 1` (`2 ≤ k`). -/
theorem two_mul_gapLen_add_three_mul_kernelNum {k n : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    2 * gapLen k n + 3 * kernelNum k n = if k ∣ n then 2 ^ n - 1 else 2 ^ n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hndvd : ¬ k ∣ 1 := fun h ↦ by have := Nat.le_of_dvd Nat.one_pos h; omega
    rw [gapLen_one, kernelNum_of_le le_rfl (by omega)]; simp [hndvd]
  | succ m hm ih =>
    have hr := kernelNum_pos hk hm; have hpow := @Nat.one_le_two_pow m
    have hr_step := kernelNum_step hk (show 2 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at hr_step; rw [pow_succ']
    rcases eq_or_lt_of_le hk with rfl | hk3
    · rw [gapLen_two, Nat.mul_zero, Nat.zero_add] at ih ⊢
      by_cases hdvd : 2 ∣ m
      · have hcond : (m + 1) % 2 = 1 := (succ_mod_eq_one_iff_dvd (by decide)).mpr hdvd
        simp only [hdvd, not_dvd_of_mod_eq_one hcond, hcond, ↓reduceIte] at ih hr_step ⊢; omega
      · have hcond : (m + 1) % 2 ≠ 1 := mt (succ_mod_eq_one_iff_dvd (by decide)).mp hdvd
        simp only [hdvd, show 2 ∣ (m + 1) from Nat.dvd_iff_mod_eq_zero.mpr (by omega), hcond,
          ↓reduceIte] at ih hr_step ⊢; omega
    · have hg_step := gapLen_step hk3 (show 2 ≤ m + 1 by omega)
      rw [Nat.add_sub_cancel] at hg_step
      by_cases hdvd1 : k ∣ (m + 1)
      · have hndvd : ¬ k ∣ m := fun h ↦ by
          have := Nat.le_of_dvd Nat.one_pos (by simpa using Nat.dvd_sub hdvd1 h); omega
        have hcond : (m + 1) % k ≠ 1 := by rw [Nat.dvd_iff_mod_eq_zero.mp hdvd1]; decide
        simp only [hndvd, hdvd1, true_or, hcond, ↓reduceIte] at ih hg_step hr_step ⊢; omega
      · by_cases hcond : (m + 1) % k = 1
        · simp only [(succ_mod_eq_one_iff_dvd hk).mp hcond, hdvd1, hcond, or_true,
            ↓reduceIte] at ih hg_step hr_step ⊢; omega
        · simp only [mt (succ_mod_eq_one_iff_dvd hk).mpr hcond, hdvd1, hcond, or_self,
            ↓reduceIte] at ih hg_step hr_step ⊢; omega

/-- Concrete witness refuting `g_n = (g_{k+1} + 1) * 2^{n - (k + 1)} - 1` beyond `2 * k - 1`:
`gapLen 3 6 = 18 ≠ 19`. -/
theorem gapLen_three_six_ne_formula :
    gapLen 3 6 ≠ (gapLen 3 4 + 1) * 2 ^ (6 - 4) - 1 := by
  simp +decide [gapLen, gapWord, genPeriodDoublingExchange_def]

/-- Failure of `g_n = (g_{k+1} + 1) * 2^{n - (k + 1)} - 1` at `n = 2 * k` (`3 ≤ k`). -/
theorem gapLen_two_mul_lt_formula {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    gapLen k (2 * k) < (gapLen k (k + 1) + 1) * 2 ^ (2 * k - (k + 1)) - 1 := by
  have hstep := gapLen_step hk (show 2 ≤ 2 * k by omega)
  simp only [dvd_mul_left k 2, true_or, ↓reduceIte] at hstep
  have hprev := gapLen_eq_two_pow_on_first_block hk (show k + 1 ≤ 2 * k - 1 by omega) le_rfl
  rw [hstep, hprev, show 2 * k - 1 - (k + 1) = k - 2 by omega,
    show 2 * k - (k + 1) = (k - 2) + 1 by omega, pow_succ', Nat.mul_left_comm]
  have hpos : 1 ≤ (gapLen k (k + 1) + 1) * 2 ^ (k - 2) :=
    Nat.mul_pos (Nat.succ_pos _) (@Nat.one_le_two_pow (k - 2))
  omega

/-- Explicit verification of `g_1, ..., g_7` and `G_1, ..., G_7` for `k = 4`. -/
theorem example3_four_gaps_and_lengths :
    [1, 2, 3, 4, 5, 6, 7].map (gapLen 4) = [0, 1, 3, 6, 12, 25, 51] ∧
      [1, 2, 3, 4, 5, 6, 7].map (gapWord 4) =
        [[], [0], [0, 1, 0], [0, 1, 0, 2, 0, 1],
          [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0],
          [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0],
          [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 1, 0,
            1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0]] := by
  simp +decide [gapLen, gapWord, genPeriodDoublingExchange_def]

/-- Separated `WordGap` realization on `[0]` in `genPeriodDoublingSeq k` (`sep [pdLetter k 1]`). -/
theorem factorGap_singleton_zero_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    factorGap (genPeriodDoublingSeq k) [0] 1 = WordGap.sep [pdLetter k 1] := by
  have hr1 : kernelWord k 1 = [0] := by
    rw [kernelWord_of_le le_rfl (by omega), Nat.sub_self, pdLetter_zero]
  have h1 : nthOccurrence (genPeriodDoublingSeq k) [0] 1 = 0 := by
    rw [← hr1, nthOccurrence_kernelWord_one hk le_rfl, kernelFirstOcc_one]
  have h2 : nthOccurrence (genPeriodDoublingSeq k) [0] 2 = 2 := by
    rw [← hr1, nthOccurrence_kernelWord_two hk le_rfl, kernelSecondOcc_of_le le_rfl (by omega)]
    decide
  rw [factorGap_eq_sep_of_le (by rw [h1, h2, List.length_singleton]; decide), h1, h2,
    List.length_singleton, Nat.zero_add, show 2 - 1 = 1 from rfl, List.infSlice_one,
    show (1 : ℕ) = 2 * 0 + 1 from rfl, genPeriodDoublingSeq_two_mul_add_one,
    genPeriodDoublingSeq_zero, ← pdLetter_zero k, genPeriodDoublingExchange_pdLetter]

private lemma genPeriodDoublingSeq_two_pow_sub_two {k : ℕ} [NeZero k] (hk : 1 ≤ k) :
    genPeriodDoublingSeq k (2 ^ k - 2) = 0 := by
  rw [show 2 ^ k - 2 = 2 * (2 ^ (k - 1) - 1) by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have := @Nat.one_le_two_pow (k - 1); omega, genPeriodDoublingSeq_two_mul]

private lemma two_pow_le_of_infSlice_pair_zero {k t : ℕ} [NeZero k]
    (ht : List.infSlice (genPeriodDoublingSeq k) t 2 = [0, 0]) : 2 ^ k - 2 ≤ t := by
  have get0 : genPeriodDoublingSeq k t = 0 := by have := congrArg (·[0]?) ht; simpa using this
  have get1 : genPeriodDoublingSeq k (t + 1) = 0 := by have := congrArg (·[1]?) ht; simpa using this
  have hdvd_val : ∀ m, (m + 1) % 2 = 0 → genPeriodDoublingSeq k m = 0 → 2 ^ k ≤ m + 1 := by
    intro m hm hseq; rw [genPeriodDoublingSeq_eq_padicValNat, pdLetter_eq_zero_iff] at hseq
    have hpos : 0 < padicValNat 2 (m + 1) := by
      rw [show m + 1 = 2 * ((m + 1) / 2) by omega, Nat.padicValNat_def,
        multiplicity_base_mul one_lt_two (by omega), ← Nat.padicValNat_def]; omega
    exact Nat.le_of_dvd (Nat.succ_pos m) <| (Nat.pow_dvd_pow 2 (Nat.le_of_dvd hpos hseq)).trans
      (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (m + 1))
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · have := hdvd_val (2 * q + 1) (by omega) get1; omega
  · have := hdvd_val (2 * q + 1) (by omega) get0; omega

private lemma infSlice_pair_zero_eq {k j : ℕ} [NeZero k] (h0 : genPeriodDoublingSeq k j = 0)
    (h1 : genPeriodDoublingSeq k (j + 1) = 0) :
    List.infSlice (genPeriodDoublingSeq k) j 2 = [0, 0] := by
  change List.infSlice (genPeriodDoublingSeq k) j (1 + 1) = [0, 0]
  rw [List.infSlice_succ, List.infSlice_one, h0, h1]; rfl

/-- Overlapping `WordGap` realization on `[0, 0]` in `genPeriodDoublingSeq k` (`overlapInv [0]`).
-/
theorem factorGap_pair_zero_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    factorGap (genPeriodDoublingSeq k) [0, 0] 1 = WordGap.overlapInv [0] := by
  have hpow2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; omega
  have hp0 := genPeriodDoublingSeq_two_pow_sub_two (k := k) (by omega)
  have hp1 : genPeriodDoublingSeq k (2 ^ k - 1) = 0 := by
    rw [genPeriodDoublingSeq_two_pow_sub_one, pdLetter_eq_zero_iff]
  have hp2 : genPeriodDoublingSeq k (2 ^ k) = 0 := by
    rw [show 2 ^ k = 2 * 2 ^ (k - 1) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'], genPeriodDoublingSeq_two_mul]
  have hocc1 := infSlice_pair_zero_eq hp0
    (by simpa [show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega] using hp1)
  have hocc2 := infSlice_pair_zero_eq hp1
    (by simpa [show 2 ^ k - 1 + 1 = 2 ^ k by omega] using hp2)
  have h1 : nthOccurrence (genPeriodDoublingSeq k) [0, 0] 1 = 2 ^ k - 2 :=
    (nthOccurrence_one_eq_iff (isFactorOfInf_pair_zero k)).mpr
      ⟨hocc1, fun j hj h ↦ by have := two_pow_le_of_infSlice_pair_zero h; omega⟩
  have h2 : nthOccurrence (genPeriodDoublingSeq k) [0, 0] 2 = 2 ^ k - 1 :=
    nthOccurrence_two_eq_of_minimal (isRecurrent_genPeriodDoublingSeq k) (isFactorOfInf_pair_zero k)
      h1 (by omega) hocc2 (fun t ht1 ht2 _ ↦ by omega)
  have hlt : nthOccurrence (genPeriodDoublingSeq k) [0, 0] 2 <
      nthOccurrence (genPeriodDoublingSeq k) [0, 0] 1 + ([0, 0] : List (Fin k)).length := by
    rw [h1, h2]; change 2 ^ k - 1 < 2 ^ k - 2 + 2; omega
  rw [factorGap_eq_overlapInv_of_lt hlt, h1, h2, List.length_cons, List.length_singleton,
    show 2 ^ k - 2 + 2 - (2 ^ k - 1) = 1 by omega, List.infSlice_one, hp1]

/-- Adjacent `WordGap` realization: `factorGap (genPeriodDoublingSeq 2) [0, 1] 2 = sep []`. -/
theorem factorGap_zero_one_two_periodDoubling :
    factorGap (genPeriodDoublingSeq 2) [0, 1] 2 = WordGap.sep [] := by
  classical
  have h0 := genPeriodDoublingSeq_zero 2; have h2 := genPeriodDoublingSeq_two_mul 2 1
  have h4 := genPeriodDoublingSeq_two_mul 2 2; have h6 := genPeriodDoublingSeq_two_mul 2 3
  have h1 : genPeriodDoublingSeq 2 1 = 1 := by
    simpa [genPeriodDoublingExchange_def] using genPeriodDoublingSeq_two_mul_add_one 2 0
  have h3 : genPeriodDoublingSeq 2 3 = 0 := by
    simpa [h1, genPeriodDoublingExchange_def] using genPeriodDoublingSeq_two_mul_add_one 2 1
  have h5 : genPeriodDoublingSeq 2 5 = 1 := by
    simpa [h2, genPeriodDoublingExchange_def] using genPeriodDoublingSeq_two_mul_add_one 2 2
  have h7 : genPeriodDoublingSeq 2 7 = 1 := by
    simpa [h3, genPeriodDoublingExchange_def] using genPeriodDoublingSeq_two_mul_add_one 2 3
  let p : ℕ → Prop := fun i ↦ List.infSlice (genPeriodDoublingSeq 2) i 2 = [0, 1]
  have hp : p 0 ∧ ¬ p 1 ∧ ¬ p 2 ∧ ¬ p 3 ∧ p 4 ∧ ¬ p 5 ∧ p 6 := by
    simp [p, List.infSlice_succ, h0, h1, h2, h3, h4, h5, h6, h7]
  have hc4 : Nat.count p 4 = 1 := by simp [Nat.count_succ, hp]
  have hc6 : Nat.count p 6 = 2 := by simp [Nat.count_succ, hp]
  have hn2 : nthOccurrence (genPeriodDoublingSeq 2) [0, 1] 2 = 4 := by
    have h := Nat.nth_count hp.2.2.2.2.1; rw [hc4] at h; rw [nthOccurrence_def]; exact h
  have hn3 : nthOccurrence (genPeriodDoublingSeq 2) [0, 1] 3 = 6 := by
    have h := Nat.nth_count hp.2.2.2.2.2.2; rw [hc6] at h; rw [nthOccurrence_def]; exact h
  rw [factorGap_eq_sep_of_le (by rw [hn2, hn3]; decide), hn2, hn3]; simp

/-- Existence of an adjacent `WordGap` (`WordGap.sep []`) for `[0]` in `genPeriodDoublingSeq k`. -/
theorem exists_adjacent_factorGap_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ∃ p ≥ 1, factorGap (genPeriodDoublingSeq k) [0] p = WordGap.sep [] := by
  classical
  let pred : ℕ → Prop := fun i ↦ List.infSlice (genPeriodDoublingSeq k) i 1 = [0]
  have hpow4 : 4 ≤ 2 ^ k :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  let j := 2 ^ k - 2
  have hp0 : pred 0 := by simp [pred]
  have hpj : pred j := by
    simpa only [pred, List.infSlice_one, List.singleton_inj, j] using
      genPeriodDoublingSeq_two_pow_sub_two (by omega)
  have hpj1 : pred (j + 1) := by
    simp only [pred, List.infSlice_one, List.singleton_inj, j,
      show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega]
    rw [genPeriodDoublingSeq_two_pow_sub_one, pdLetter_eq_zero_iff]
  let m := Nat.count pred j
  have hm1 : 1 ≤ m := by
    simpa [show Nat.count pred 1 = 1 by simp [Nat.count_succ, hp0]] using
      Nat.count_monotone pred (by omega : 1 ≤ j)
  have hm_eq : nthOccurrence (genPeriodDoublingSeq k) [0] (m + 1) = j := by
    rw [nthOccurrence_def, Nat.add_sub_cancel]; exact Nat.nth_count hpj
  have hm1_eq : nthOccurrence (genPeriodDoublingSeq k) [0] (m + 2) = j + 1 := by
    have hcnt : Nat.count pred (j + 1) = m + 1 := Nat.count_succ_eq_succ_count_iff.mpr hpj
    rw [nthOccurrence_def, show m + 2 - 1 = m + 1 by omega, ← hcnt]; exact Nat.nth_count hpj1
  refine ⟨m + 1, by omega, ?_⟩
  rw [factorGap_eq_sep_of_le (by rw [hm_eq, hm1_eq, List.length_singleton]), hm_eq, hm1_eq,
    List.length_singleton, Nat.sub_self, List.infSlice_zero_right]

end GapTheoremAndLengths

end Papers.arxiv_2511_20881
