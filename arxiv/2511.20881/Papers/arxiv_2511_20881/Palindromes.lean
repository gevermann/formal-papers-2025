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

public import Papers.arxiv_2511_20881.Defs

/-!
# Palindromic Factors and Preimage Dichotomy of Generalized Period-Doubling Sequences

Zero-run bounds, exact factor-occurrence pullbacks, palindromic equivalences under substitution,
and the palindromic preimage dichotomy for `genPeriodDoublingSeq k` from K. Ernest Bognini and
Hamdi Ammar, *A new factorization of the generalized period-doubling sequences through kernel words
and gaps sequences* (`arXiv:2511.20881v1`), Section 3 (Theorem 1, lines 306–313, and Theorem 2
`\label{T}`, lines 334–339).

## Main declarations

- `isFactorOfInf_singleton_genPeriodDoublingSeq`, `isFactorOfInf_replicate_three_zero`,
  `isFactorOfInf_pair_zero`, `not_isFactorOfInf_replicate_four_zero`,
  `length_le_three_of_isFactorOfInf_replicate_zero`: elementary factors and sharp upper bound `3`
  on contiguous `0`-runs in `genPeriodDoublingSeq k` (`2 ≤ k`).
- `mem_occSet_replicate_three_zero_iff`, `mem_occSet_genPeriodDoublingSubst_append_zero_iff`,
  `mem_occSet_tail_genPeriodDoublingSubst_iff`: exact parity and halving characterizations of
  occurrence sets under `genPeriodDoublingSubst k`.
- `palindrome_genPeriodDoublingSubst_append_zero_iff`, `palindrome_tail_genPeriodDoublingSubst_iff`,
  `isFactorOfInf_genPeriodDoublingSubst_append_zero_iff`,
  `isFactorOfInf_tail_genPeriodDoublingSubst_iff_of_two_lt`,
  `palindromic_factor_genPeriodDoublingSubst_tfae_of_isFactorOfInf`,
  `palindromic_factor_genPeriodDoublingSubst_tfae`, `not_isFactorOfInf_pair_pred`: equivalences
  characterizing palindromic factors under `v ↦ s_k(v)0` and `v ↦ 0⁻¹ s_k(v)` and sharpness of
  `2 < v.length`.
- `eq_nil_or_pair_zero_of_even_length_palindrome_isFactorOfInf`,
  `odd_length_of_palindrome_isFactorOfInf`, `exists_palindromic_preimage_of_odd_leadingRun_zero`,
  `exists_palindromic_preimage_of_even_leadingRun_zero`, `palindromic_factor_preimage_dichotomy`,
  `ne_pair_zero_of_subst_preimage`: odd-length law and leading-`0`-run parity dichotomy for
  nonempty palindromic factors `v ≠ [0, 0]`, together with sharpness of `v ≠ [0, 0]`.

## Source correspondence

- Section 3, Theorem 1 (lines 306–313): `palindrome_genPeriodDoublingSubst_append_zero_iff`,
  `palindrome_tail_genPeriodDoublingSubst_iff`,
  `isFactorOfInf_genPeriodDoublingSubst_append_zero_iff`,
  `isFactorOfInf_tail_genPeriodDoublingSubst_iff_of_two_lt`,
  `palindromic_factor_genPeriodDoublingSubst_tfae_of_isFactorOfInf`,
  `palindromic_factor_genPeriodDoublingSubst_tfae`, `not_isFactorOfInf_pair_pred`.
- `\label{T}` (Section 3, Theorem 2, lines 334–339): `not_isFactorOfInf_replicate_four_zero`,
  `length_le_three_of_isFactorOfInf_replicate_zero`,
  `eq_nil_or_pair_zero_of_even_length_palindrome_isFactorOfInf`,
  `odd_length_of_palindrome_isFactorOfInf`, `exists_palindromic_preimage_of_odd_leadingRun_zero`,
  `exists_palindromic_preimage_of_even_leadingRun_zero`, `palindromic_factor_preimage_dichotomy`,
  `ne_pair_zero_of_subst_preimage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20881

open List InfiniteWord TauCeti

/-! ### 1. Zero-Run Bounds and Elementary Factors of `genPeriodDoublingSeq` -/

section ZeroRunsAndFactors

private lemma getElem_of_infSlice_eq {α : Type*} {w : ℕ → α} {i n : ℕ} {u : List α}
    (hi : List.infSlice w i n = u) {j : ℕ} (hj : j < u.length) : w (i + j) = u[j]'hj := by
  have hlen : j < n := by rw [← hi, List.length_infSlice] at hj; exact hj
  simpa only [List.getElem?_infSlice, hlen, ↓reduceIte, List.getElem?_eq_getElem hj,
    Option.some.injEq] using congrArg (·[j]?) hi

private lemma add_mod_two_eq_one_of_infSlice_ne_zero {k i n t : ℕ} [NeZero k] {u : List (Fin k)}
    (hi : List.infSlice (genPeriodDoublingSeq k) i n = u) {ht : t < u.length} (hne : u[t]'ht ≠ 0) :
    (i + t) % 2 = 1 := by
  have hit_ne : genPeriodDoublingSeq k (i + t) ≠ 0 := (getElem_of_infSlice_eq hi ht).symm ▸ hne
  by_contra hmod
  exact hit_ne ((show i + t = 2 * ((i + t) / 2) by omega) ▸ genPeriodDoublingSeq_two_mul k _)

/-- Every single-letter word `[a]` over `Fin k` occurs as a factor of `genPeriodDoublingSeq k`. -/
theorem isFactorOfInf_singleton_genPeriodDoublingSeq (k : ℕ) [NeZero k] (a : Fin k) :
    List.IsFactorOfInf [a] (genPeriodDoublingSeq k) :=
  ⟨2 ^ a.1 - 1, by
    rw [List.length_singleton, List.infSlice_one, genPeriodDoublingSeq_two_pow_sub_one,
      pdLetter_val]⟩

/-- The run `[0, 0, 0]` occurs as a factor of `genPeriodDoublingSeq k` for every `k ≥ 1`. -/
theorem isFactorOfInf_replicate_three_zero (k : ℕ) [NeZero k] :
    List.IsFactorOfInf [0, 0, 0] (genPeriodDoublingSeq k) := by
  let q := 2 ^ (k - 1) - 1
  have h1 : genPeriodDoublingSeq k (2 * q + 1) = 0 := by
    rw [genPeriodDoublingSeq_two_mul_add_one, genPeriodDoublingSeq_two_pow_sub_one,
      (genPeriodDoublingExchange_eq_zero_iff _).mpr rfl]
  refine ⟨2 * q, ?_⟩
  change List.infSlice (genPeriodDoublingSeq k) (2 * q) (1 + 1 + 1) = [0, 0, 0]
  rw [List.infSlice_succ, List.infSlice_succ, List.infSlice_one, genPeriodDoublingSeq_two_mul, h1,
    show 2 * q + (1 + 1) = 2 * (q + 1) by omega, genPeriodDoublingSeq_two_mul]; rfl

/-- The pair `[0, 0]` occurs as a factor of `genPeriodDoublingSeq k` for every `k ≥ 1`. -/
theorem isFactorOfInf_pair_zero (k : ℕ) [NeZero k] :
    List.IsFactorOfInf [0, 0] (genPeriodDoublingSeq k) :=
  List.IsFactorOfInf.of_infix ⟨[], [0], rfl⟩ (isFactorOfInf_replicate_three_zero k)

/-- For `2 ≤ k`, `[0, 0, 0, 0]` is not a factor of `genPeriodDoublingSeq k`. -/
theorem not_isFactorOfInf_replicate_four_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ List.IsFactorOfInf [0, 0, 0, 0] (genPeriodDoublingSeq k) := by
  rintro ⟨i, hi⟩
  have h0 : genPeriodDoublingSeq k (i + 0) = 0 := getElem_of_infSlice_eq hi (Nat.zero_lt_succ 3)
  have h1 : genPeriodDoublingSeq k (i + 1) = 0 :=
    getElem_of_infSlice_eq hi (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
  have h2 : genPeriodDoublingSeq k (i + 2) = 0 :=
    getElem_of_infSlice_eq hi (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
  have h3 : genPeriodDoublingSeq k (i + 3) = 0 :=
    getElem_of_infSlice_eq hi (Nat.lt_succ_self 3)
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℕ, genPeriodDoublingSeq k (2 * r + 1) = 0 ∧
      genPeriodDoublingSeq k (2 * (r + 1) + 1) = 0 := by
    rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
    · exact ⟨r, h1, by simpa [show 2 * r + 3 = 2 * (r + 1) + 1 by omega] using h3⟩
    · refine ⟨r, by simpa using h0, ?_⟩
      simpa [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega] using h2
  rw [genPeriodDoublingSeq_two_mul_add_one, genPeriodDoublingExchange_eq_zero_iff] at hr0 hr1
  have hne : pdLetter k (k - 1) ≠ 0 := pdLetter_ne_zero_of_pos_of_lt (by omega) (by omega)
  rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
  · rw [genPeriodDoublingSeq_two_mul] at hr0; exact hne hr0.symm
  · rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, genPeriodDoublingSeq_two_mul] at hr1
    exact hne hr1.symm

/-- For `2 ≤ k`, every factor of `genPeriodDoublingSeq k` of the form `List.replicate n 0` has
length `n ≤ 3`. -/
theorem length_le_three_of_isFactorOfInf_replicate_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) {n : ℕ}
    (h : List.IsFactorOfInf (List.replicate n 0) (genPeriodDoublingSeq k)) : n ≤ 3 := by
  by_contra! hgt
  refine not_isFactorOfInf_replicate_four_zero hk (List.IsFactorOfInf.of_infix ⟨[],
    List.replicate (n - 4) 0, ?_⟩ h)
  change List.replicate 4 (0 : Fin k) ++ List.replicate (n - 4) 0 = List.replicate n 0
  rw [← List.replicate_add, Nat.add_sub_cancel' (by omega : 4 ≤ n)]

private lemma exists_getElem_ne_zero_of_four_le_length {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {u : List (Fin k)} (hu_len : 4 ≤ u.length)
    (hu_fac : List.IsFactorOfInf u (genPeriodDoublingSeq k)) :
    ∃ t : ℕ, ∃ ht : t < u.length, u[t]'ht ≠ 0 := by
  by_contra! hall
  have hu_rep : u = List.replicate u.length 0 :=
    List.ext_getElem (by simp) fun t ht _ ↦ by simpa using hall t ht
  have := length_le_three_of_isFactorOfInf_replicate_zero hk (hu_rep ▸ hu_fac); omega

end ZeroRunsAndFactors

/-! ### 2. Exact Occurrence-Set Pullbacks Under `genPeriodDoublingSubst` -/

section OccurrenceSetPullbacks

@[grind =] lemma length_tail_genPeriodDoublingSubst (k : ℕ) [NeZero k] (v : List (Fin k)) :
    (genPeriodDoublingSubst k v).tail.length = 2 * v.length - 1 := by
  rw [List.length_tail, length_genPeriodDoublingSubst]

@[grind =] lemma getElem_tail_genPeriodDoublingSubst_two_mul (k : ℕ) [NeZero k]
    (v : List (Fin k)) (j : ℕ) (hj : j < v.length) :
    (genPeriodDoublingSubst k v).tail[2 * j]'(by
      rw [length_tail_genPeriodDoublingSubst]; omega) = genPeriodDoublingExchange v[j] := by
  rw [List.getElem_tail, getElem_genPeriodDoublingSubst_two_mul_add_one k v j hj]

@[grind =] lemma getElem_tail_genPeriodDoublingSubst_two_mul_add_one (k : ℕ) [NeZero k]
    (v : List (Fin k)) (j : ℕ) (hj : j + 1 < v.length) :
    (genPeriodDoublingSubst k v).tail[2 * j + 1]'(by
      rw [length_tail_genPeriodDoublingSubst]; omega) = 0 := by
  rw [List.getElem_tail]
  simpa only [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using
    getElem_genPeriodDoublingSubst_two_mul k v (j + 1) hj

/-- For `2 ≤ k`, `[0, 0, 0]` occurs at index `i` in `genPeriodDoublingSeq k` if and only if `i` is
even and `[pdLetter k (k - 1)]` occurs at index `i / 2`. -/
theorem mem_occSet_replicate_three_zero_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k) {i : ℕ} :
    i ∈ occSet (genPeriodDoublingSeq k) [0, 0, 0] ↔
      Even i ∧ i / 2 ∈ occSet (genPeriodDoublingSeq k) [pdLetter k (k - 1)] := by
  rw [mem_occSet_iff, mem_occSet_iff, List.length_singleton, List.infSlice_one, List.singleton_inj]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · refine ⟨⟨q, by omega⟩, ?_⟩
      have h1 : genPeriodDoublingSeq k (2 * q + 1) = 0 :=
        getElem_of_infSlice_eq hi (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
      rw [genPeriodDoublingSeq_two_mul_add_one, genPeriodDoublingExchange_eq_zero_iff] at h1
      simpa [Nat.mul_div_right q zero_lt_two] using h1
    · refine False.elim (not_isFactorOfInf_replicate_four_zero hk ⟨2 * q, ?_⟩)
      change List.infSlice (genPeriodDoublingSeq k) (2 * q)
        (1 + ([0, 0, 0] : List (Fin k)).length) = [0, 0, 0, 0]
      rw [List.infSlice_add, List.infSlice_one, genPeriodDoublingSeq_two_mul, hi]; rfl
  · rintro ⟨heven, hq⟩
    have hi_even : i = 2 * (i / 2) := by obtain ⟨q, rfl⟩ := heven; omega
    have h1 : genPeriodDoublingSeq k (2 * (i / 2) + 1) = 0 := by
      rw [genPeriodDoublingSeq_two_mul_add_one, hq,
        (genPeriodDoublingExchange_eq_zero_iff _).mpr rfl]
    rw [hi_even]
    change List.infSlice (genPeriodDoublingSeq k) (2 * (i / 2)) (1 + 1 + 1) = [0, 0, 0]
    rw [List.infSlice_succ, List.infSlice_succ, List.infSlice_one, genPeriodDoublingSeq_two_mul,
      h1, show 2 * (i / 2) + (1 + 1) = 2 * (i / 2 + 1) by omega, genPeriodDoublingSeq_two_mul]
    rfl

/-- For `2 ≤ k` and `2 ≤ v.length`, `genPeriodDoublingSubst k v ++ [0]` occurs at index `i` in
`genPeriodDoublingSeq k` if and only if `i` is even and `v` occurs at index `i / 2`. -/
theorem mem_occSet_genPeriodDoublingSubst_append_zero_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {v : List (Fin k)} (hlen : 2 ≤ v.length) {i : ℕ} :
    i ∈ occSet (genPeriodDoublingSeq k) (genPeriodDoublingSubst k v ++ [0]) ↔
      Even i ∧ i / 2 ∈ occSet (genPeriodDoublingSeq k) v := by
  rw [mem_occSet_iff, mem_occSet_iff]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · have hs_len : (genPeriodDoublingSubst k v ++ [0]).length = 2 * v.length + 1 := by
      simp [length_genPeriodDoublingSubst]
    obtain ⟨t, ht, hne0⟩ := exists_getElem_ne_zero_of_four_le_length hk (by omega) ⟨i, hi⟩
    have ht_odd : t % 2 = 1 := by
      by_contra hmod
      obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q := ⟨t / 2, by omega⟩
      apply hne0
      by_cases hlt : q < v.length
      · rw [List.getElem_append_left (by rw [length_genPeriodDoublingSubst]; omega)]
        exact getElem_genPeriodDoublingSubst_two_mul k v q hlt
      · obtain rfl : q = v.length := by omega
        simp [length_genPeriodDoublingSubst]
    have hit_odd := add_mod_two_eq_one_of_infSlice_ne_zero hi hne0
    have hi_even : i = 2 * (i / 2) := by omega
    refine ⟨⟨i / 2, by omega⟩, genPeriodDoublingSubst_injective k ?_⟩
    rw [← infSlice_two_mul_genPeriodDoublingSeq, ← hi_even]
    have htake := congrArg (List.take (2 * v.length)) hi
    rwa [List.infSlice_take, Nat.min_eq_left (by omega),
      List.take_left' (length_genPeriodDoublingSubst k v)] at htake
  · rintro ⟨heven, hj⟩
    have hi_even : i = 2 * (i / 2) := by obtain ⟨q, rfl⟩ := heven; omega
    rw [hi_even, List.length_append, List.length_singleton, length_genPeriodDoublingSubst,
      List.infSlice_succ, infSlice_two_mul_genPeriodDoublingSeq, hj,
      show 2 * (i / 2) + 2 * v.length = 2 * (i / 2 + v.length) by omega,
      genPeriodDoublingSeq_two_mul]

/-- For `2 ≤ k` and `2 < v.length`, `(genPeriodDoublingSubst k v).tail` occurs at index `i` in
`genPeriodDoublingSeq k` if and only if `i` is odd and `v` occurs at index `i / 2`. -/
theorem mem_occSet_tail_genPeriodDoublingSubst_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {v : List (Fin k)} (hlen : 2 < v.length) {i : ℕ} :
    i ∈ occSet (genPeriodDoublingSeq k) (genPeriodDoublingSubst k v).tail ↔
      Odd i ∧ i / 2 ∈ occSet (genPeriodDoublingSeq k) v := by
  have hv_ne : v ≠ [] := by intro h; simp [h] at hlen
  have hs_len := length_tail_genPeriodDoublingSubst k v
  rw [mem_occSet_iff, mem_occSet_iff]
  refine ⟨fun hi ↦ ?_, ?_⟩
  · obtain ⟨t, ht, hne0⟩ := exists_getElem_ne_zero_of_four_le_length hk (by omega) ⟨i, hi⟩
    have ht_even : t % 2 = 0 := by
      by_contra hmod
      obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q + 1 := ⟨t / 2, by omega⟩
      exact hne0 (getElem_tail_genPeriodDoublingSubst_two_mul_add_one k v q (by omega))
    have hit_odd := add_mod_two_eq_one_of_infSlice_ne_zero hi hne0
    have hi_odd : i = 2 * (i / 2) + 1 := by omega
    refine ⟨⟨i / 2, hi_odd⟩, genPeriodDoublingSubst_injective k ?_⟩
    rw [← infSlice_two_mul_genPeriodDoublingSeq,
      show 2 * v.length = 1 + (genPeriodDoublingSubst k v).tail.length by omega,
      List.infSlice_add, List.infSlice_one, genPeriodDoublingSeq_two_mul, ← hi_odd, hi,
      List.singleton_append, zero_cons_tail_genPeriodDoublingSubst hv_ne]
  · rintro ⟨hodd, hj⟩
    have hi_odd : i = 2 * (i / 2) + 1 := by obtain ⟨q, rfl⟩ := hodd; omega
    have hfull : List.infSlice (genPeriodDoublingSeq k) (2 * (i / 2)) (2 * v.length) =
        (0 : Fin k) :: (genPeriodDoublingSubst k v).tail := by
      rw [infSlice_two_mul_genPeriodDoublingSeq, hj, zero_cons_tail_genPeriodDoublingSubst hv_ne]
    rw [show 2 * v.length = 1 + (genPeriodDoublingSubst k v).tail.length by omega,
      List.infSlice_add, List.infSlice_one, genPeriodDoublingSeq_two_mul, ← hi_odd,
      List.singleton_append, List.cons.injEq] at hfull
    exact hfull.2

end OccurrenceSetPullbacks

/-! ### 3. Palindromic Equivalences Under `genPeriodDoublingSubst` -/

section SubstitutionPalindromes

private lemma palindrome_cons_append_singleton_iff {α : Type*} {a : α} {u : List α} :
    (a :: u ++ [a]).Palindrome ↔ u.Palindrome := by simp [List.Palindrome.iff_reverse_eq]

private lemma isFactorOfInf_genPeriodDoublingSeq_one (u : List (Fin 1)) :
    List.IsFactorOfInf u (genPeriodDoublingSeq 1) :=
  ⟨0, List.ext_getElem (by simp) fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- For any finite word `v : List (Fin k)`, `genPeriodDoublingSubst k v ++ [0]` is a palindrome if
and only if `v` is a palindrome. -/
@[simp] theorem palindrome_genPeriodDoublingSubst_append_zero_iff (k : ℕ) [NeZero k]
    (v : List (Fin k)) : (genPeriodDoublingSubst k v ++ [0]).Palindrome ↔ v.Palindrome := by
  rw [List.Palindrome.iff_reverse_eq, List.Palindrome.iff_reverse_eq, List.reverse_append,
    List.reverse_singleton, List.singleton_append, reverse_genPeriodDoublingSubst,
    zero_cons_genPeriodDoublingMirrorSubst, List.append_cancel_right_eq,
    (genPeriodDoublingSubst_injective k).eq_iff]

/-- For any finite word `v : List (Fin k)`, `(genPeriodDoublingSubst k v).tail` is a palindrome if
and only if `v` is a palindrome. -/
@[simp] theorem palindrome_tail_genPeriodDoublingSubst_iff (k : ℕ) [NeZero k] (v : List (Fin k)) :
    (genPeriodDoublingSubst k v).tail.Palindrome ↔ v.Palindrome := by
  rcases eq_or_ne v [] with rfl | hv
  · simp
  · rw [← palindrome_cons_append_singleton_iff (a := (0 : Fin k)),
      zero_cons_tail_genPeriodDoublingSubst hv, palindrome_genPeriodDoublingSubst_append_zero_iff]

/-- `genPeriodDoublingSubst k v ++ [0]` is a factor of `genPeriodDoublingSeq k` iff `v` is. -/
theorem isFactorOfInf_genPeriodDoublingSubst_append_zero_iff (k : ℕ) [NeZero k]
    (v : List (Fin k)) :
    List.IsFactorOfInf (genPeriodDoublingSubst k v ++ [0]) (genPeriodDoublingSeq k) ↔
      List.IsFactorOfInf v (genPeriodDoublingSeq k) := by
  refine ⟨fun hfac ↦ ?_, isFactorOfInf_genPeriodDoublingSubst_append_zero⟩
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by have := NeZero.pos k; omega
  · exact isFactorOfInf_genPeriodDoublingSeq_one v
  · rcases v with _ | ⟨a, _ | ⟨b, u⟩⟩
    · exact List.isFactorOfInf_nil _
    · exact isFactorOfInf_singleton_genPeriodDoublingSeq k a
    · rcases hfac with ⟨i, hi⟩
      have hlen : 2 ≤ (a :: b :: u).length := by simp
      exact ⟨i / 2, mem_occSet_iff.mp
        (((mem_occSet_genPeriodDoublingSubst_append_zero_iff hk2 hlen).mp
          (mem_occSet_iff.mpr hi)).2)⟩

/-- For `2 < v.length`, `(genPeriodDoublingSubst k v).tail` is a factor of `genPeriodDoublingSeq k`
iff `v` is. -/
theorem isFactorOfInf_tail_genPeriodDoublingSubst_iff_of_two_lt {k : ℕ} [NeZero k]
    {v : List (Fin k)} (hlen : 2 < v.length) :
    List.IsFactorOfInf (genPeriodDoublingSubst k v).tail (genPeriodDoublingSeq k) ↔
      List.IsFactorOfInf v (genPeriodDoublingSeq k) := by
  refine ⟨fun hfac ↦ ?_, isFactorOfInf_tail_genPeriodDoublingSubst⟩
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by have := NeZero.pos k; omega
  · exact isFactorOfInf_genPeriodDoublingSeq_one v
  · rcases hfac with ⟨i, hi⟩
    exact ⟨i / 2, mem_occSet_iff.mp
      (((mem_occSet_tail_genPeriodDoublingSubst_iff hk2 hlen).mp (mem_occSet_iff.mpr hi)).2)⟩

/-- For every factor `v` of `genPeriodDoublingSeq k`, `v`, `genPeriodDoublingSubst k v ++ [0]`, and
`(genPeriodDoublingSubst k v).tail` are simultaneously palindromic factors. -/
theorem palindromic_factor_genPeriodDoublingSubst_tfae_of_isFactorOfInf {k : ℕ} [NeZero k]
    {v : List (Fin k)} (hv : List.IsFactorOfInf v (genPeriodDoublingSeq k)) :
    [v.Palindrome ∧ List.IsFactorOfInf v (genPeriodDoublingSeq k),
      (genPeriodDoublingSubst k v ++ [0]).Palindrome ∧
        List.IsFactorOfInf (genPeriodDoublingSubst k v ++ [0]) (genPeriodDoublingSeq k),
      (genPeriodDoublingSubst k v).tail.Palindrome ∧
        List.IsFactorOfInf (genPeriodDoublingSubst k v).tail (genPeriodDoublingSeq k)].TFAE := by
  tfae_have 1 → 2 := fun ⟨hpal, hfac⟩ ↦
    ⟨(palindrome_genPeriodDoublingSubst_append_zero_iff k v).mpr hpal,
      isFactorOfInf_genPeriodDoublingSubst_append_zero hfac⟩
  tfae_have 2 → 3 := fun ⟨hpal, _⟩ ↦
    ⟨(palindrome_tail_genPeriodDoublingSubst_iff k v).mpr
      ((palindrome_genPeriodDoublingSubst_append_zero_iff k v).mp hpal),
      isFactorOfInf_tail_genPeriodDoublingSubst hv⟩
  tfae_have 3 → 1 := fun ⟨hpal, _⟩ ↦ ⟨(palindrome_tail_genPeriodDoublingSubst_iff k v).mp hpal, hv⟩
  tfae_finish

/-- For every finite word `v : List (Fin k)` with `2 < v.length`, `v`,
`genPeriodDoublingSubst k v ++ [0]`, and `(genPeriodDoublingSubst k v).tail` are simultaneously
palindromic factors of `genPeriodDoublingSeq k`. -/
theorem palindromic_factor_genPeriodDoublingSubst_tfae {k : ℕ} [NeZero k] {v : List (Fin k)}
    (hlen : 2 < v.length) :
    [v.Palindrome ∧ List.IsFactorOfInf v (genPeriodDoublingSeq k),
      (genPeriodDoublingSubst k v ++ [0]).Palindrome ∧
        List.IsFactorOfInf (genPeriodDoublingSubst k v ++ [0]) (genPeriodDoublingSeq k),
      (genPeriodDoublingSubst k v).tail.Palindrome ∧
        List.IsFactorOfInf (genPeriodDoublingSubst k v).tail (genPeriodDoublingSeq k)].TFAE := by
  tfae_have 1 → 2 := fun ⟨hpal, hfac⟩ ↦
    ⟨(palindrome_genPeriodDoublingSubst_append_zero_iff k v).mpr hpal,
      isFactorOfInf_genPeriodDoublingSubst_append_zero hfac⟩
  tfae_have 2 → 3 := fun ⟨hpal, hfac⟩ ↦
    ⟨(palindrome_tail_genPeriodDoublingSubst_iff k v).mpr
      ((palindrome_genPeriodDoublingSubst_append_zero_iff k v).mp hpal),
      isFactorOfInf_tail_genPeriodDoublingSubst
        ((isFactorOfInf_genPeriodDoublingSubst_append_zero_iff k v).mp hfac)⟩
  tfae_have 3 → 1 := fun ⟨hpal, hfac⟩ ↦
    ⟨(palindrome_tail_genPeriodDoublingSubst_iff k v).mp hpal,
      (isFactorOfInf_tail_genPeriodDoublingSubst_iff_of_two_lt hlen).mp hfac⟩
  tfae_finish

/-- Sharpness of `2 < v.length` for factor pullback along `(genPeriodDoublingSubst k ·).tail`: for
`2 ≤ k`, `v = [pdLetter k (k - 1), pdLetter k (k - 1)]` is not a factor of `genPeriodDoublingSeq k`,
whereas `(genPeriodDoublingSubst k v).tail = [0, 0, 0]` is a palindromic factor. -/
theorem not_isFactorOfInf_pair_pred {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ List.IsFactorOfInf [pdLetter k (k - 1), pdLetter k (k - 1)] (genPeriodDoublingSeq k) ∧
      (genPeriodDoublingSubst k [pdLetter k (k - 1), pdLetter k (k - 1)]).tail.Palindrome ∧
      List.IsFactorOfInf
        (genPeriodDoublingSubst k [pdLetter k (k - 1), pdLetter k (k - 1)]).tail
        (genPeriodDoublingSeq k) := by
  have hex : genPeriodDoublingExchange (pdLetter k (k - 1)) = 0 :=
    (genPeriodDoublingExchange_eq_zero_iff _).mpr rfl
  have htail : (genPeriodDoublingSubst k [pdLetter k (k - 1), pdLetter k (k - 1)]).tail =
      [0, 0, 0] := by simp [hex]
  refine ⟨?_, ?_, htail ▸ isFactorOfInf_replicate_three_zero k⟩
  · rintro ⟨i, hi⟩
    have h0 : genPeriodDoublingSeq k (i + 0) = pdLetter k (k - 1) :=
      getElem_of_infSlice_eq hi (Nat.zero_lt_succ 1)
    have h1 : genPeriodDoublingSeq k (i + 1) = pdLetter k (k - 1) :=
      getElem_of_infSlice_eq hi (Nat.lt_succ_self 1)
    have hne : pdLetter k (k - 1) ≠ 0 := pdLetter_ne_zero_of_pos_of_lt (by omega) (by omega)
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · rw [Nat.add_zero, genPeriodDoublingSeq_two_mul] at h0; exact hne h0.symm
    · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, genPeriodDoublingSeq_two_mul] at h1
      exact hne h1.symm
  · rw [palindrome_tail_genPeriodDoublingSubst_iff, List.Palindrome.iff_reverse_eq]; rfl

end SubstitutionPalindromes

/-! ### 4. Parity and Preimage Dichotomy of Palindromic Factors -/

section PalindromicPreimageDichotomy

private lemma eq_replicate_of_leadingRun_eq_length {α : Type*} [DecidableEq α] {a : α}
    {v : List α} (h : List.leadingRun a v = v.length) : v = List.replicate v.length a := by
  induction v with
  | nil => rfl
  | cons b u ih =>
    by_cases hba : b = a
    · subst hba; rw [List.leadingRun_cons_self, List.length_cons] at h
      rw [List.length_cons, List.replicate_succ, ← ih (by omega)]
    · rw [List.leadingRun_cons_of_ne hba, List.length_cons] at h; omega

private lemma getElem_leadingRun_ne {α : Type*} [DecidableEq α] (a : α) (v : List α)
    (h : List.leadingRun a v < v.length) : v[List.leadingRun a v]'h ≠ a := by
  induction v with
  | nil => simp at h
  | cons b u ih =>
    by_cases hba : b = a
    · subst hba
      have hu : List.leadingRun b u < u.length := by
        rw [List.leadingRun_cons_self, List.length_cons] at h; omega
      simpa only [List.leadingRun_cons_self, List.getElem_cons_succ] using ih hu
    · simpa only [List.leadingRun_cons_of_ne hba, List.getElem_cons_zero] using hba

/-- For `2 ≤ k`, every even-length palindromic factor of `genPeriodDoublingSeq k` is `[]` or
`[0, 0]`. -/
theorem eq_nil_or_pair_zero_of_even_length_palindrome_isFactorOfInf {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) {v : List (Fin k)} (heven : Even v.length) (hpal : v.Palindrome)
    (hfac : List.IsFactorOfInf v (genPeriodDoublingSeq k)) : v = [] ∨ v = [0, 0] := by
  have hv_mod : v.length % 2 = 0 := Nat.even_iff.mp heven
  rcases eq_or_ne v.length 0 with hlen0 | hlen_ne0
  · exact Or.inl (List.eq_nil_of_length_eq_zero hlen0)
  · right
    obtain ⟨i, hi⟩ := hfac
    have hrev : v.reverse = v := List.Palindrome.iff_reverse_eq.mp hpal
    have hall_zero : ∀ j (hj : j < v.length), v[j]'hj = 0 := fun j hj ↦ by
      let j' := v.length - 1 - j
      have hj' : j' < v.length := by omega
      have hsymm : v[j]'hj = v[j']'hj' := by
        have h := congrArg (·[j]?) hrev
        have hj_rev : j < v.reverse.length := by simpa using hj
        rw [List.getElem?_eq_getElem hj_rev, List.getElem_reverse,
          List.getElem?_eq_getElem hj, Option.some.injEq] at h
        exact h.symm
      rcases (by omega : (i + j) % 2 = 0 ∨ (i + j') % 2 = 0) with hpar | hpar
      · rw [← getElem_of_infSlice_eq hi hj, show i + j = 2 * ((i + j) / 2) by omega,
          genPeriodDoublingSeq_two_mul]
      · rw [hsymm, ← getElem_of_infSlice_eq hi hj', show i + j' = 2 * ((i + j') / 2) by omega,
          genPeriodDoublingSeq_two_mul]
    have hv_rep : v = List.replicate v.length 0 :=
      List.ext_getElem (by simp) fun j hj _ ↦ by simpa using hall_zero j hj
    have hfac' : List.IsFactorOfInf (List.replicate v.length 0) (genPeriodDoublingSeq k) :=
      ⟨i, hv_rep ▸ hi⟩
    have hle3 := length_le_three_of_isFactorOfInf_replicate_zero hk hfac'
    rw [hv_rep, show v.length = 2 by omega]; rfl

/-- For `2 ≤ k`, every nonempty palindromic factor `v ≠ [0, 0]` of `genPeriodDoublingSeq k` has odd
length. -/
theorem odd_length_of_palindrome_isFactorOfInf {k : ℕ} [NeZero k] (hk : 2 ≤ k) {v : List (Fin k)}
    (hne : v ≠ []) (hpal : v.Palindrome) (hfac : List.IsFactorOfInf v (genPeriodDoublingSeq k))
    (hne00 : v ≠ [0, 0]) : Odd v.length := by
  rcases Nat.even_or_odd v.length with heven | hodd
  · rcases eq_nil_or_pair_zero_of_even_length_palindrome_isFactorOfInf hk heven hpal hfac with
      rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne00
  · exact hodd

/-- For `2 ≤ k`, if a nonempty palindromic factor `v ≠ [0, 0]` of `genPeriodDoublingSeq k` begins
with an odd-length run of `0`s, then `v = genPeriodDoublingSubst k v' ++ [0]` for some palindromic
factor `v'` of `genPeriodDoublingSeq k`. -/
theorem exists_palindromic_preimage_of_odd_leadingRun_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {v : List (Fin k)} (hne : v ≠ []) (hpal : v.Palindrome)
    (hfac : List.IsFactorOfInf v (genPeriodDoublingSeq k)) (hne00 : v ≠ [0, 0])
    (hodd : Odd (List.leadingRun 0 v)) :
    ∃ v' : List (Fin k), v'.Palindrome ∧ List.IsFactorOfInf v' (genPeriodDoublingSeq k) ∧
      v = genPeriodDoublingSubst k v' ++ [0] := by
  obtain ⟨m, hlen⟩ := odd_length_of_palindrome_isFactorOfInf hk hne hpal hfac hne00
  rcases eq_or_lt_of_le (List.leadingRun_le_length 0 v) with hr_eq | hr_lt
  · have hv_rep : v = List.replicate v.length 0 := eq_replicate_of_leadingRun_eq_length hr_eq
    have hle3 := length_le_three_of_isFactorOfInf_replicate_zero hk (hv_rep ▸ hfac)
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact ⟨[], List.Palindrome.nil, List.isFactorOfInf_nil _, by rw [hv_rep, hlen]; simp⟩
    · refine ⟨[pdLetter k (k - 1)], List.Palindrome.singleton _,
        isFactorOfInf_singleton_genPeriodDoublingSeq k _, ?_⟩
      rw [hv_rep, hlen]; simp [(genPeriodDoublingExchange_eq_zero_iff _).mpr rfl]
  · rcases hfac with ⟨i, hi⟩
    have hit_odd := add_mod_two_eq_one_of_infSlice_ne_zero hi (getElem_leadingRun_ne 0 v hr_lt)
    have hr_mod : List.leadingRun 0 v % 2 = 1 := Nat.odd_iff.mp hodd
    have hi_even : i = 2 * (i / 2) := by omega
    let v' := List.infSlice (genPeriodDoublingSeq k) (i / 2) m
    have hv_eq : v = genPeriodDoublingSubst k v' ++ [0] := by
      rw [← hi, hlen, hi_even, List.infSlice_succ, infSlice_two_mul_genPeriodDoublingSeq,
        show 2 * (i / 2) + 2 * m = 2 * (i / 2 + m) by omega, genPeriodDoublingSeq_two_mul]
    exact ⟨v', (palindrome_genPeriodDoublingSubst_append_zero_iff k v').mp (hv_eq ▸ hpal),
      List.isFactorOfInf_infSlice _ (i / 2) m, hv_eq⟩

/-- For `2 ≤ k`, if a nonempty palindromic factor `v ≠ [0, 0]` of `genPeriodDoublingSeq k` begins
with an even-length run of `0`s, then `v = (genPeriodDoublingSubst k v').tail` (with `v' ≠ []` and
`genPeriodDoublingSubst k v' = 0 :: v`) for some palindromic factor `v'` of
`genPeriodDoublingSeq k`. -/
theorem exists_palindromic_preimage_of_even_leadingRun_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {v : List (Fin k)} (hne : v ≠ []) (hpal : v.Palindrome)
    (hfac : List.IsFactorOfInf v (genPeriodDoublingSeq k)) (hne00 : v ≠ [0, 0])
    (heven : Even (List.leadingRun 0 v)) :
    ∃ v' : List (Fin k), v'.Palindrome ∧ List.IsFactorOfInf v' (genPeriodDoublingSeq k) ∧
      v' ≠ [] ∧ v = (genPeriodDoublingSubst k v').tail ∧
      genPeriodDoublingSubst k v' = 0 :: v := by
  obtain ⟨m, hlen⟩ := odd_length_of_palindrome_isFactorOfInf hk hne hpal hfac hne00
  have hr_le := List.leadingRun_le_length 0 v
  have hr_mod : List.leadingRun 0 v % 2 = 0 := Nat.even_iff.mp heven
  have hr_lt : List.leadingRun 0 v < v.length := by omega
  rcases hfac with ⟨i, hi⟩
  have hit_odd := add_mod_two_eq_one_of_infSlice_ne_zero hi (getElem_leadingRun_ne 0 v hr_lt)
  have hi_odd : i = 2 * (i / 2) + 1 := by omega
  let v' := List.infSlice (genPeriodDoublingSeq k) (i / 2) (m + 1)
  have hv'_subst : genPeriodDoublingSubst k v' = 0 :: v := by
    rw [← infSlice_two_mul_genPeriodDoublingSeq, show 2 * (m + 1) = 1 + v.length by omega,
      List.infSlice_add, List.infSlice_one, genPeriodDoublingSeq_two_mul, ← hi_odd, hi,
      List.singleton_append]
  have hv_tail : v = (genPeriodDoublingSubst k v').tail := by
    simpa using (congrArg List.tail hv'_subst).symm
  exact ⟨v', (palindrome_tail_genPeriodDoublingSubst_iff k v').mp (hv_tail ▸ hpal),
    List.isFactorOfInf_infSlice _ (i / 2) (m + 1), by simp [v'], hv_tail, hv'_subst⟩

/-- Preimage dichotomy for nonempty palindromic factors `v ≠ [0, 0]` of `genPeriodDoublingSeq k`
(`2 ≤ k`) according to the parity of `List.leadingRun 0 v`. -/
theorem palindromic_factor_preimage_dichotomy {k : ℕ} [NeZero k] (hk : 2 ≤ k) {v : List (Fin k)}
    (hne : v ≠ []) (hpal : v.Palindrome) (hfac : List.IsFactorOfInf v (genPeriodDoublingSeq k))
    (hne00 : v ≠ [0, 0]) :
    (Odd (List.leadingRun 0 v) ∧ ∃ v' : List (Fin k), v'.Palindrome ∧
        List.IsFactorOfInf v' (genPeriodDoublingSeq k) ∧ v = genPeriodDoublingSubst k v' ++ [0]) ∨
      (Even (List.leadingRun 0 v) ∧ ∃ v' : List (Fin k), v'.Palindrome ∧
        List.IsFactorOfInf v' (genPeriodDoublingSeq k) ∧ v' ≠ [] ∧
        v = (genPeriodDoublingSubst k v').tail ∧ genPeriodDoublingSubst k v' = 0 :: v) := by
  rcases Nat.even_or_odd (List.leadingRun 0 v) with heven | hodd
  · exact Or.inr ⟨heven,
      exists_palindromic_preimage_of_even_leadingRun_zero hk hne hpal hfac hne00 heven⟩
  · exact Or.inl ⟨hodd,
      exists_palindromic_preimage_of_odd_leadingRun_zero hk hne hpal hfac hne00 hodd⟩

/-- Sharpness of `v ≠ [0, 0]` in the palindromic preimage dichotomy: `[0, 0]` has no preimage under
`v' ↦ s_k(v') ++ [0]` or `v' ↦ (s_k(v')).tail`. -/
theorem ne_pair_zero_of_subst_preimage (k : ℕ) [NeZero k] (v' : List (Fin k)) :
    genPeriodDoublingSubst k v' ++ [0] ≠ [0, 0] ∧ (genPeriodDoublingSubst k v').tail ≠ [0, 0] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlen := congrArg List.length h
    simp only [List.length_append, length_genPeriodDoublingSubst, List.length_cons,
      List.length_nil] at hlen; omega
  · have hlen := congrArg List.length h
    simp only [length_tail_genPeriodDoublingSubst, List.length_cons, List.length_nil] at hlen; omega

end PalindromicPreimageDichotomy

end Papers.arxiv_2511_20881
