module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.Defs

/-!
# Block Binary Representation Existence and Uniqueness

This module establishes the existence and uniqueness of valid run-length block binary
representations (`IsValidBlockRepr`) for positive integers in Chandran, Gajjala, and Meel
(`arXiv:2506.07268`, Section 1, Definition 1.2):

- `Papers.arxiv_2506_07268.blockCount_evalBlockRuns`: Any valid block binary representation
  evaluates to a positive integer whose block count equals the number of blocks.
- `Papers.arxiv_2506_07268.exists_validBlockRepr`: Every positive integer $k \ge 1$ admits a
  valid block binary representation `rs` with `evalBlockRuns rs = k`.
- `Papers.arxiv_2506_07268.validBlockRepr_unique`: Two valid block binary representations
  evaluating to the same natural number are identical.

## Source correspondence

- Section 1, Definition 1.2: `blockCount_evalBlockRuns`,
  `exists_validBlockRepr`, `validBlockRepr_unique`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

private lemma evalBlockRuns_mod_two_eq_zero_of_pos_zeros (r : BlockRun) (rs : List BlockRun)
    (hz : 1 ≤ r.zeros) : evalBlockRuns (r :: rs) % 2 = 0 := by
  simp only [evalBlockRuns_cons]
  have hpow1 : 2 ^ (r.ones + r.zeros) = 2 * 2 ^ (r.ones + (r.zeros - 1)) := by
    have : r.ones + r.zeros = (r.ones + (r.zeros - 1)) + 1 := by omega
    rw [this, pow_succ']
  have hpow2 : 2 ^ r.zeros = 2 * 2 ^ (r.zeros - 1) := by
    cases hz_eq : r.zeros with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [hpow1, hpow2]
  have hmul1 :
      evalBlockRuns rs * (2 * 2 ^ (r.ones + (r.zeros - 1))) =
        2 * (evalBlockRuns rs * 2 ^ (r.ones + (r.zeros - 1))) := by ring
  have hmul2 :
      (2 ^ r.ones - 1) * (2 * 2 ^ (r.zeros - 1)) =
        2 * ((2 ^ r.ones - 1) * 2 ^ (r.zeros - 1)) := by ring
  rw [hmul1, hmul2]
  omega

/-- Any valid block binary representation evaluates to a positive integer whose block count equals
the length of the block list. -/
theorem blockCount_evalBlockRuns {rs : List BlockRun} (h : IsValidBlockRepr rs) :
    1 ≤ evalBlockRuns rs ∧ blockCount (evalBlockRuns rs) = rs.length := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp only [isValidBlockRepr_singleton] at h
      simp only [evalBlockRuns_cons, evalBlockRuns_nil, zero_mul, zero_add, List.length_singleton]
      have hpos : 1 ≤ (2 ^ r.ones - 1) * 2 ^ r.zeros := by
        have h1 : 1 ≤ 2 ^ r.ones - 1 := by
          have : 2 ≤ 2 ^ r.ones := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h
          omega
        exact Nat.mul_pos h1 (Nat.two_pow_pos r.zeros)
      refine ⟨hpos, ?_⟩
      rw [mul_comm, blockCount_two_pow_mul, blockCount_two_pow_sub_one h]
    | cons r' rs =>
      rcases h with ⟨hones, hzeros, htail⟩
      obtain ⟨htail_pos, htail_bl⟩ := ih htail
      have heval_eq :
          evalBlockRuns (r :: r' :: rs) =
            evalBlockRuns (r' :: rs) * 2 ^ (r.ones + r.zeros) +
              (2 ^ r.ones - 1) * 2 ^ r.zeros := rfl
      rw [heval_eq]
      have hpos : 1 ≤ evalBlockRuns (r' :: rs) * 2 ^ (r.ones + r.zeros) +
          (2 ^ r.ones - 1) * 2 ^ r.zeros := by
        have hmul : 1 ≤ evalBlockRuns (r' :: rs) * 2 ^ (r.ones + r.zeros) :=
          Nat.mul_pos htail_pos (Nat.two_pow_pos (r.ones + r.zeros))
        omega
      have heven_tail : evalBlockRuns (r' :: rs) % 2 = 0 :=
        evalBlockRuns_mod_two_eq_zero_of_pos_zeros r' rs hzeros
      refine ⟨hpos, ?_⟩
      rw [blockCount_append_block _ _ _ hones heven_tail, htail_bl]
      rfl

/-- Every positive natural number $k \ge 1$ admits a valid block binary representation
`rs` with `evalBlockRuns rs = k`. -/
theorem exists_validBlockRepr {k : ℕ} (hk : 1 ≤ k) :
    ∃ rs : List BlockRun, IsValidBlockRepr rs ∧ evalBlockRuns rs = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases heven : k % 2 = 0
    · have hk2 : 1 ≤ k / 2 := by omega
      have hlt : k / 2 < k := by omega
      obtain ⟨rs, hrs, heval⟩ := ih (k / 2) hlt hk2
      cases rs with
      | nil => simp at hrs
      | cons r rs =>
        refine ⟨⟨r.ones, r.zeros + 1⟩ :: rs, ?_, ?_⟩
        · cases rs with
          | nil => simpa using hrs
          | cons r' rs' =>
            rcases hrs with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, h3⟩
        · simp only [evalBlockRuns_cons] at heval ⊢
          have hpow1 : 2 ^ (r.ones + (r.zeros + 1)) = 2 ^ (r.ones + r.zeros) * 2 := by
            rw [← add_assoc, pow_succ]
          have hpow2 : 2 ^ (r.zeros + 1) = 2 ^ r.zeros * 2 := by rw [pow_succ]
          rw [hpow1, hpow2]
          have hmul1 :
              evalBlockRuns rs * (2 ^ (r.ones + r.zeros) * 2) =
                2 * (evalBlockRuns rs * 2 ^ (r.ones + r.zeros)) := by ring
          have hmul2 :
              (2 ^ r.ones - 1) * (2 ^ r.zeros * 2) =
                2 * ((2 ^ r.ones - 1) * 2 ^ r.zeros) := by ring
          rw [hmul1, hmul2]
          omega
    · by_cases hdiv_even : (k / 2) % 2 = 0
      · by_cases hdiv_zero : k / 2 = 0
        · refine ⟨[⟨1, 0⟩], by simp, ?_⟩
          simp only [evalBlockRuns_cons, evalBlockRuns_nil]
          omega
        · have hk2 : 1 ≤ k / 2 := by omega
          have hlt : k / 2 < k := by omega
          obtain ⟨rs, hrs, heval⟩ := ih (k / 2) hlt hk2
          rcases rs with _ | ⟨r, rs'⟩
          · simp at hrs
          · have hz1 : 1 ≤ r.zeros := by
              by_contra hz
              have hz0 : r.zeros = 0 := by omega
              have heval_step : evalBlockRuns rs' * 2 ^ r.ones + (2 ^ r.ones - 1) = k / 2 := by
                simpa [evalBlockRuns_cons, hz0] using heval
              have h1 : 1 ≤ r.ones := by
                cases rs' with
                | nil => simpa using hrs
                | cons _ _ => exact hrs.1
              have h2pow : 2 ≤ 2 ^ r.ones := by
                simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
              have h2pow' : 2 ^ r.ones = 2 * 2 ^ (r.ones - 1) := by
                cases hr1 : r.ones with
                | zero => omega
                | succ m => simp [pow_succ']
              have hmul_even :
                  evalBlockRuns rs' * (2 * 2 ^ (r.ones - 1)) =
                    2 * (evalBlockRuns rs' * 2 ^ (r.ones - 1)) := by ring
              rw [h2pow', hmul_even] at heval_step
              omega
            refine ⟨⟨1, 0⟩ :: r :: rs', ⟨le_rfl, hz1, hrs⟩, ?_⟩
            change evalBlockRuns (r :: rs') * 2 ^ (1 + 0) + (2 ^ 1 - 1) * 2 ^ 0 = k
            rw [heval]
            simp only [add_zero, pow_one, pow_zero, mul_one]
            omega
      · have hk2 : 1 ≤ k / 2 := by omega
        have hlt : k / 2 < k := by omega
        obtain ⟨rs, hrs, heval⟩ := ih (k / 2) hlt hk2
        rcases rs with _ | ⟨r, rs'⟩
        · simp at hrs
        · have hz0 : r.zeros = 0 := by
            by_contra hz
            have hz1 : 1 ≤ r.zeros := by omega
            have heven_k2 : evalBlockRuns (r :: rs') % 2 = 0 :=
              evalBlockRuns_mod_two_eq_zero_of_pos_zeros r rs' hz1
            omega
          refine ⟨⟨r.ones + 1, 0⟩ :: rs', ?_, ?_⟩
          · cases rs' with
            | nil =>
              simp only [isValidBlockRepr_singleton] at hrs ⊢
              exact Nat.le_add_left 1 r.ones
            | cons r' rs'' =>
              rcases hrs with ⟨h1, h2, h3⟩
              exact ⟨Nat.le_add_left 1 r.ones, h2, h3⟩
          · have h1 : 1 ≤ r.ones := by
              cases rs' with
              | nil => simpa using hrs
              | cons _ _ => exact hrs.1
            have h2pow : 2 ≤ 2 ^ r.ones := by
              simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
            have heval' : evalBlockRuns rs' * 2 ^ r.ones + (2 ^ r.ones - 1) = k / 2 := by
              simpa [evalBlockRuns_cons, hz0] using heval
            have hmul :
                evalBlockRuns rs' * (2 * 2 ^ r.ones) =
                  2 * (evalBlockRuns rs' * 2 ^ r.ones) := by ring
            have hgoal :
                evalBlockRuns rs' * 2 ^ (r.ones + 1 + 0) +
                  (2 ^ (r.ones + 1) - 1) * 2 ^ 0 = k := by
              simp only [add_zero, pow_zero, mul_one, pow_succ, mul_comm (2 ^ r.ones) 2, hmul]
              omega
            exact hgoal

private lemma isValidBlockRepr_head_ones {o z : ℕ} {rs : List BlockRun}
    (h : IsValidBlockRepr (⟨o, z⟩ :: rs)) : 1 ≤ o := by
  cases rs with
  | nil => exact h
  | cons _ _ => exact h.1

private lemma isValidBlockRepr_with_zeros {o z : ℕ} (z' : ℕ) {rs : List BlockRun}
    (h : IsValidBlockRepr (⟨o, z⟩ :: rs)) : IsValidBlockRepr (⟨o, z'⟩ :: rs) := by
  cases rs with
  | nil => exact h
  | cons _ _ => exact ⟨h.1, h.2.1, h.2.2⟩

private lemma isValidBlockRepr_with_ones {o z : ℕ} (o' : ℕ) (ho' : 1 ≤ o')
    {rs : List BlockRun} (h : IsValidBlockRepr (⟨o, z⟩ :: rs)) :
    IsValidBlockRepr (⟨o', z⟩ :: rs) := by
  cases rs with
  | nil => exact ho'
  | cons _ _ => exact ⟨ho', h.2.1, h.2.2⟩

private lemma evalBlockRuns_pos_zeros (o z : ℕ) (rs : List BlockRun) (hz : 1 ≤ z) :
    evalBlockRuns (⟨o, z⟩ :: rs) = 2 * evalBlockRuns (⟨o, z - 1⟩ :: rs) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hz
  simp only [evalBlockRuns_cons, Nat.add_sub_cancel_left]
  have h1 : o + (1 + m) = (o + m) + 1 := by omega
  have h2 : 1 + m = m + 1 := by omega
  rw [h1, h2, pow_succ, pow_succ]
  ring

private lemma evalBlockRuns_zero_zeros_one (rs : List BlockRun) :
    evalBlockRuns (⟨1, 0⟩ :: rs) = 2 * evalBlockRuns rs + 1 := by
  simp only [evalBlockRuns_cons, add_zero, pow_one, pow_zero, mul_one]
  ring

private lemma evalBlockRuns_zero_zeros_succ (q : ℕ) (rs : List BlockRun) :
    evalBlockRuns (⟨q + 2, 0⟩ :: rs) = 2 * evalBlockRuns (⟨q + 1, 0⟩ :: rs) + 1 := by
  have hpos : 1 ≤ 2 ^ (q + 1) := Nat.one_le_two_pow
  have hpow : 2 ^ (q + 2) = 2 * 2 ^ (q + 1) := by rw [pow_succ']
  simp only [evalBlockRuns_cons, add_zero, pow_zero, mul_one, hpow,
    mul_left_comm (evalBlockRuns rs) 2]
  omega

private lemma evalBlockRuns_mod_two_eq_one_of_zero_zeros (r : BlockRun) (rs : List BlockRun)
    (h1 : 1 ≤ r.ones) (hz : r.zeros = 0) : evalBlockRuns (r :: rs) % 2 = 1 := by
  rcases r with ⟨o, z⟩
  dsimp at h1 hz
  subst hz
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases q with _ | q
  · rw [evalBlockRuns_zero_zeros_one]
    omega
  · have h : 1 + (q + 1) = q + 2 := by omega
    rw [h, evalBlockRuns_zero_zeros_succ]
    omega

private lemma evalBlockRuns_tail_mod_two_of_valid {r : BlockRun} {ts : List BlockRun}
    (h : IsValidBlockRepr (r :: ts)) : evalBlockRuns ts % 2 = 0 := by
  cases ts with
  | nil => simp
  | cons r' ts' => exact evalBlockRuns_mod_two_eq_zero_of_pos_zeros r' ts' h.2.1

/-- **Definition 1.2** (uniqueness): Two valid block binary representations evaluating to the
same natural number are identical. -/
theorem validBlockRepr_unique {rs₁ rs₂ : List BlockRun}
    (h₁ : IsValidBlockRepr rs₁) (h₂ : IsValidBlockRepr rs₂)
    (heq : evalBlockRuns rs₁ = evalBlockRuns rs₂) : rs₁ = rs₂ := by
  obtain ⟨k, hk⟩ : ∃ k, evalBlockRuns rs₁ = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing rs₁ rs₂ with
  | ind k ih =>
    rcases rs₁ with _ | ⟨⟨o₁, z₁⟩, ts₁⟩
    · simp at h₁
    rcases rs₂ with _ | ⟨⟨o₂, z₂⟩, ts₂⟩
    · simp at h₂
    have ho₁ : 1 ≤ o₁ := isValidBlockRepr_head_ones h₁
    have ho₂ : 1 ≤ o₂ := isValidBlockRepr_head_ones h₂
    by_cases hz₁ : 1 ≤ z₁
    · have hz₂ : 1 ≤ z₂ := by
        by_contra h
        have hz₂0 : z₂ = 0 := by omega
        have hm₁ := evalBlockRuns_mod_two_eq_zero_of_pos_zeros ⟨o₁, z₁⟩ ts₁ hz₁
        have hm₂ := evalBlockRuns_mod_two_eq_one_of_zero_zeros ⟨o₂, z₂⟩ ts₂ ho₂ hz₂0
        omega
      have he₁ := evalBlockRuns_pos_zeros o₁ z₁ ts₁ hz₁
      have he₂ := evalBlockRuns_pos_zeros o₂ z₂ ts₂ hz₂
      have hk_pos : 1 ≤ k := hk ▸ (blockCount_evalBlockRuns h₁).1
      have hts := ih (k / 2) (by omega)
        (isValidBlockRepr_with_zeros (z₁ - 1) h₁) (isValidBlockRepr_with_zeros (z₂ - 1) h₂)
        (by omega) (by omega)
      injection hts with hr htail
      injection hr with ho hz
      have hz_eq : z₁ = z₂ := by omega
      subst ho hz_eq htail
      rfl
    · have hz₁0 : z₁ = 0 := by omega
      have hz₂0 : z₂ = 0 := by
        by_contra h
        have hz₂ : 1 ≤ z₂ := by omega
        have hm₁ := evalBlockRuns_mod_two_eq_one_of_zero_zeros ⟨o₁, z₁⟩ ts₁ ho₁ hz₁0
        have hm₂ := evalBlockRuns_mod_two_eq_zero_of_pos_zeros ⟨o₂, z₂⟩ ts₂ hz₂
        omega
      subst hz₁0 hz₂0
      have htail₁ := evalBlockRuns_tail_mod_two_of_valid h₁
      have htail₂ := evalBlockRuns_tail_mod_two_of_valid h₂
      obtain ⟨q₁, rfl⟩ := Nat.exists_eq_add_of_le ho₁
      obtain ⟨q₂, rfl⟩ := Nat.exists_eq_add_of_le ho₂
      rcases q₁ with _ | q₁ <;> rcases q₂ with _ | q₂
      · rw [evalBlockRuns_zero_zeros_one] at hk heq
        rw [evalBlockRuns_zero_zeros_one] at heq
        cases ts₁ with
        | nil =>
          rw [evalBlockRuns_nil] at heq
          cases ts₂ with
          | nil => rfl
          | cons r₂' ts₂' =>
            have hpos₂ := (blockCount_evalBlockRuns h₂.2.2).1
            omega
        | cons r₁' ts₁' =>
          cases ts₂ with
          | nil =>
            rw [evalBlockRuns_nil] at heq
            have hpos₁ := (blockCount_evalBlockRuns h₁.2.2).1
            omega
          | cons r₂' ts₂' =>
            have hpos₁ := (blockCount_evalBlockRuns h₁.2.2).1
            have hts := ih (k / 2) (by omega) h₁.2.2 h₂.2.2 (by omega) (by omega)
            rw [hts]
      · rw [evalBlockRuns_zero_zeros_one] at heq
        have h12 : 1 + (q₂ + 1) = q₂ + 2 := by omega
        rw [h12, evalBlockRuns_zero_zeros_succ] at heq
        have hm_succ := evalBlockRuns_mod_two_eq_one_of_zero_zeros
          ⟨q₂ + 1, 0⟩ ts₂ (Nat.le_add_left 1 q₂) rfl
        omega
      · have h11 : 1 + (q₁ + 1) = q₁ + 2 := by omega
        rw [h11, evalBlockRuns_zero_zeros_succ] at heq
        rw [evalBlockRuns_zero_zeros_one] at heq
        have hm_succ := evalBlockRuns_mod_two_eq_one_of_zero_zeros
          ⟨q₁ + 1, 0⟩ ts₁ (Nat.le_add_left 1 q₁) rfl
        omega
      · have h11 : 1 + (q₁ + 1) = q₁ + 2 := by omega
        have h12 : 1 + (q₂ + 1) = q₂ + 2 := by omega
        rw [h11, evalBlockRuns_zero_zeros_succ] at hk heq
        rw [h12, evalBlockRuns_zero_zeros_succ] at heq
        have hv₁ := isValidBlockRepr_with_ones (q₁ + 1) (Nat.le_add_left 1 q₁) h₁
        have hv₂ := isValidBlockRepr_with_ones (q₂ + 1) (Nat.le_add_left 1 q₂) h₂
        have hpos₁ := (blockCount_evalBlockRuns hv₁).1
        have hts := ih (k / 2) (by omega) hv₁ hv₂ (by omega) (by omega)
        injection hts with hr htail
        injection hr with ho _
        have hq : q₁ = q₂ := by omega
        subst hq htail
        rfl

end Papers.arxiv_2506_07268
