module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Strong Birthday
   Problem Revisited", arXiv:2510.26056, https://arxiv.org/abs/2510.26056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26056.Basic

/-!
# Strong Birthday Problem: Counting and Probability Recurrences

Formalization of Sections 2.2, 2.3, and the counting/probability rows of Table 1 in Section 2.5
of Chijul B. Tripathy, *The Strong Birthday Problem Revisited*
(`StrongBirthday.tex`).

We define the counting recurrence `sbpCountRec j k n m` and
prove that for all `j k n m : ℕ` it equals the number of assignments `f : Fin n → Fin m` having
`j` days with at least two birthdays and `k` singleton days (`sbpCountRec_eq_card_filter`).
Summing over `k = 0` and `1 ≤ j ≤ n / 2` yields `\label{eqn:sbpfirstprincrec}`. We define both
rational (`sbpProbRecRat`) and real (`sbpProbRec`) direct probability recurrences, prove
`sbpProbRec j k n m = (sbpCountRec j k n m : ℝ) / (m : ℝ) ^ n.toNat` for `1 ≤ m` and `0 ≤ n`, and
deduce `\label{eqn:sbpProbRecurrence}`. Finally, we construct two-layer rolling-array bottom-up
DP tables on `(n / 2 + 1) × (n + 1)` grids, prove exact agreement with the recurrences and
`sbpProb`, verify Table 1 space and transition bounds, and check concrete values on
`(m, n) = (3, 4)` and `(2, 3)`.

## Main declarations

- Counting recurrence: `Papers.arxiv_2510_26056.sbpCountRec`,
  `Papers.arxiv_2510_26056.sbpCountRec_eq`,
  `Papers.arxiv_2510_26056.sbpCountRec_eq_zero_of_neg_left`,
  `Papers.arxiv_2510_26056.sbpCountRec_eq_zero_of_neg_mid`,
  `Papers.arxiv_2510_26056.sbpCountRec_eq_zero_of_lt_two_mul_add`,
  `Papers.arxiv_2510_26056.sbpCountRec_eq_zero_of_lt_add`,
  `Papers.arxiv_2510_26056.sbpCountRec_zero_zero_zero_of_nonneg`,
  `Papers.arxiv_2510_26056.sbpCountRec_step_of_pos`,
  `Papers.arxiv_2510_26056.sbpCountRec_nonneg`,
  `Papers.arxiv_2510_26056.sbpCountRec_eq_card_filter`,
  `Papers.arxiv_2510_26056.card_strongBirthday_eq_sum_sbpCountRec`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sum_sbpCountRec`.
- Probability recurrence: `Papers.arxiv_2510_26056.sbpProbRecRat`,
  `Papers.arxiv_2510_26056.sbpProbRec`, `Papers.arxiv_2510_26056.sbpProbRecRat_eq`,
  `Papers.arxiv_2510_26056.sbpProbRec_eq`, `Papers.arxiv_2510_26056.sbpProbRec_eq_ratCast`,
  `Papers.arxiv_2510_26056.sbpProbRecRat_eq_sbpCountRec_div`,
  `Papers.arxiv_2510_26056.sbpProbRec_eq_sbpCountRec_div`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sum_sbpProbRec`.
- Rolling-array DPs & Table 1: `Papers.arxiv_2510_26056.rollingGridInit`,
  `Papers.arxiv_2510_26056.rollingGridLoop`, `Papers.arxiv_2510_26056.sbpCountRollingStep`,
  `Papers.arxiv_2510_26056.sbpCountRollingTable`, `Papers.arxiv_2510_26056.sbpCountRollingDP`,
  `Papers.arxiv_2510_26056.sbpCountRollingDP_def`,
  `Papers.arxiv_2510_26056.sbpCountRollingDP_eq`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sbpCountRollingDP`,
  `Papers.arxiv_2510_26056.sbpProbGridStep`, `Papers.arxiv_2510_26056.sbpProbRatRollingStep`,
  `Papers.arxiv_2510_26056.sbpProbRatRollingTable`,
  `Papers.arxiv_2510_26056.sbpProbRatRollingDP`,
  `Papers.arxiv_2510_26056.sbpProbRatRollingDP_def`,
  `Papers.arxiv_2510_26056.sbpProbRatRollingDP_eq`,
  `Papers.arxiv_2510_26056.sbpProbRollingStep`, `Papers.arxiv_2510_26056.sbpProbRollingTable`,
  `Papers.arxiv_2510_26056.sbpProbRollingDP`, `Papers.arxiv_2510_26056.sbpProbRollingDP_def`,
  `Papers.arxiv_2510_26056.sbpProbRollingDP_eq`,
  `Papers.arxiv_2510_26056.sbpProbRollingDP_eq_ratCast`,
  `Papers.arxiv_2510_26056.sbpProb_eq_sbpProbRollingDP`,
  `Papers.arxiv_2510_26056.countingDP_memo_states_le`,
  `Papers.arxiv_2510_26056.countingDP_rolling_space_le`,
  `Papers.arxiv_2510_26056.countingDP_transitions_le`.
- Sanity checks: `Papers.arxiv_2510_26056.sbp_sanity_three_four`,
  `Papers.arxiv_2510_26056.sbp_sanity_two_three`.

## Source correspondence

- `StrongBirthday.tex`:
  - `\label{subsec:countingrecurrence}`, `\label{eqn:countingRecurrence}` (lines 230--258):
    `Papers.arxiv_2510_26056.sbpCountRec`, `Papers.arxiv_2510_26056.sbpCountRec_eq`,
    `Papers.arxiv_2510_26056.sbpCountRec_eq_card_filter`.
  - `\label{eqn:sbpfirstprincrec}` (lines 262--269):
    `Papers.arxiv_2510_26056.card_strongBirthday_eq_sum_sbpCountRec`,
    `Papers.arxiv_2510_26056.sbpProb_eq_sum_sbpCountRec`.
  - `\label{subsec:directProbabilityRecurrence}`, `\label{eqn:probabilityRecurrence}`
    (lines 275--296): `Papers.arxiv_2510_26056.sbpProbRecRat`,
    `Papers.arxiv_2510_26056.sbpProbRec`, `Papers.arxiv_2510_26056.sbpProbRec_eq`,
    `Papers.arxiv_2510_26056.sbpProbRec_eq_sbpCountRec_div`.
  - `\label{eqn:sbpProbRecurrence}` (lines 298--307):
    `Papers.arxiv_2510_26056.sbpProb_eq_sum_sbpProbRec`.
  - `\label{subsec:complexitySummary}`, `Table~\ref{tab:complexity}` (lines 272, 310, 412--438):
    `Papers.arxiv_2510_26056.sbpCountRollingStep`,
    `Papers.arxiv_2510_26056.sbpCountRollingDP`,
    `Papers.arxiv_2510_26056.sbpProbRollingStep`,
    `Papers.arxiv_2510_26056.sbpProbRollingDP`,
    `Papers.arxiv_2510_26056.countingDP_memo_states_le`,
    `Papers.arxiv_2510_26056.countingDP_rolling_space_le`,
    `Papers.arxiv_2510_26056.countingDP_transitions_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2510_26056

/-! ### Counting Recurrence -/

section CountingRecurrence

/-- Counting recurrence `T(j, k, n, m)` from `\label{eqn:countingRecurrence}`: number of ways to
distribute `n` labeled birthdays over `m` labeled days with `j` days having at least two
birthdays and `k` days having exactly one birthday. -/
def sbpCountRec (j k n m : ℤ) : ℤ :=
  if j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k then 0
  else if j = 0 ∧ k = 0 ∧ n = 0 then 1
  else j * sbpCountRec j k (n - 1) m +
    (k + 1) * sbpCountRec (j - 1) (k + 1) (n - 1) m +
    (m - j - k + 1) * sbpCountRec j (k - 1) (n - 1) m
termination_by n.toNat
decreasing_by all_goals (have : 1 ≤ n := by omega); omega

/-- Unfolding equation for `sbpCountRec` matching `\label{eqn:countingRecurrence}`. -/
theorem sbpCountRec_eq (j k n m : ℤ) : sbpCountRec j k n m =
      if j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k then 0
      else if j = 0 ∧ k = 0 ∧ n = 0 then 1
      else j * sbpCountRec j k (n - 1) m + (k + 1) * sbpCountRec (j - 1) (k + 1) (n - 1) m +
        (m - j - k + 1) * sbpCountRec j (k - 1) (n - 1) m := by rw [sbpCountRec]

@[simp] theorem sbpCountRec_eq_zero_of_neg_left {j : ℤ} (hj : j < 0) (k n m : ℤ) :
    sbpCountRec j k n m = 0 := by rw [sbpCountRec_eq, ite_eq_left (Or.inl hj)]

@[simp] theorem sbpCountRec_eq_zero_of_neg_mid (j : ℤ) {k : ℤ} (hk : k < 0) (n m : ℤ) :
    sbpCountRec j k n m = 0 := by rw [sbpCountRec_eq, ite_eq_left (Or.inr (Or.inl hk))]

@[simp] theorem sbpCountRec_eq_zero_of_lt_two_mul_add {j k n : ℤ} (hn : n < 2 * j + k) (m : ℤ) :
    sbpCountRec j k n m = 0 := by rw [sbpCountRec_eq, ite_eq_left (Or.inr (Or.inr (Or.inl hn)))]

@[simp] theorem sbpCountRec_eq_zero_of_lt_add {j k : ℤ} (n : ℤ) {m : ℤ} (hm : m < j + k) :
    sbpCountRec j k n m = 0 := by rw [sbpCountRec_eq, ite_eq_left (Or.inr (Or.inr (Or.inr hm)))]

/-- Base case `T(0, 0, 0, m) = 1` whenever `0 ≤ m`. -/
theorem sbpCountRec_zero_zero_zero_of_nonneg {m : ℤ} (hm : 0 ≤ m) : sbpCountRec 0 0 0 m = 1 := by
  rw [sbpCountRec_eq, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl, rfl⟩]

@[simp] theorem sbpCountRec_zero_zero_zero_nat (m : ℕ) : sbpCountRec 0 0 0 m = 1 :=
  sbpCountRec_zero_zero_zero_of_nonneg (Int.natCast_nonneg m)

/-- At `n = 0` with natural-number arguments `j, k, m`, `sbpCountRec j k 0 m = 1` iff
`j = 0 ∧ k = 0`. -/
theorem sbpCountRec_zero_of_nat (j k m : ℕ) :
    sbpCountRec j k 0 m = if j = 0 ∧ k = 0 then 1 else 0 := by
  by_cases hjk : j = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hjk; simp
  · rw [ite_eq_right hjk]; exact sbpCountRec_eq_zero_of_lt_two_mul_add (by omega) m

/-- Unconditional three-term recurrence step for `sbpCountRec` whenever `1 ≤ n`. -/
theorem sbpCountRec_step_of_pos {n : ℤ} (hn : 1 ≤ n) (j k m : ℤ) :
    sbpCountRec j k n m = j * sbpCountRec j k (n - 1) m +
      (k + 1) * sbpCountRec (j - 1) (k + 1) (n - 1) m +
      (m - j - k + 1) * sbpCountRec j (k - 1) (n - 1) m := by
  by_cases hj : j < 0
  · simp [hj, show j - 1 < 0 by omega]
  · by_cases hk : k < 0
    · simp only [sbpCountRec_eq_zero_of_neg_mid _ hk,
        sbpCountRec_eq_zero_of_neg_mid _ (by omega : k - 1 < 0), mul_zero, add_zero, zero_add]
      by_cases hk1 : k = -1 <;> [subst hk1; rw [sbpCountRec_eq_zero_of_neg_mid _ (by omega)]] <;>
        ring
    · by_cases hm : m < j + k
      · simp only [sbpCountRec_eq_zero_of_lt_add _ hm,
          sbpCountRec_eq_zero_of_lt_add _ (by omega : m < j - 1 + (k + 1)), mul_zero, zero_add]
        by_cases hm1 : m = j + k - 1
        · rw [show m - j - k + 1 = 0 by omega, zero_mul]
        · rw [sbpCountRec_eq_zero_of_lt_add _ (by omega : m < j + (k - 1)), mul_zero]
      · by_cases hcap : n < 2 * j + k
        · simp [hcap, show n - 1 < 2 * j + k by omega,
            show n - 1 < 2 * (j - 1) + (k + 1) by omega, show n - 1 < 2 * j + (k - 1) by omega]
        · rw [sbpCountRec_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Nonnegativity of `sbpCountRec j k n m` for all integers `j, k, n, m`. -/
theorem sbpCountRec_nonneg (j k n m : ℤ) : 0 ≤ sbpCountRec j k n m := by
  suffices h : ∀ t : ℕ, ∀ j k n m : ℤ, n.toNat = t → 0 ≤ sbpCountRec j k n m from
    h n.toNat j k n m rfl
  intro t; induction t with
  | zero =>
    intro j k n m hnt; by_cases hbad : j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k
    · rw [sbpCountRec_eq, ite_eq_left hbad]
    · obtain ⟨rfl, rfl, rfl⟩ : n = 0 ∧ j = 0 ∧ k = 0 := ⟨by omega, by omega, by omega⟩
      rw [sbpCountRec_zero_zero_zero_of_nonneg (by omega)]; omega
  | succ t ih =>
    intro j k n m hnt; by_cases hbad : j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k
    · rw [sbpCountRec_eq, ite_eq_left hbad]
    · have hs : (n - 1).toNat = t := by omega
      rw [sbpCountRec_step_of_pos (by omega : 1 ≤ n)]
      nlinarith [ih j k (n - 1) m hs, ih (j - 1) (k + 1) (n - 1) m hs,
        ih j (k - 1) (n - 1) m hs, show 0 ≤ j by omega, show 0 ≤ k + 1 by omega,
        show 0 ≤ m - j - k + 1 by omega]

end CountingRecurrence

/-! ### Combinatorial Proof of `sbpCountRec` and `\label{eqn:sbpfirstprincrec}` -/

section CombinatorialCounting

private def countConfigs (j k n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter fun f : Fin n → Fin m ↦ #(multiBirthdayDays f) = j ∧ #(singletonDays f) = k

private def appendDay (n m : ℕ) (g : Fin n → Fin m) (d : Fin m) : Fin (n + 1) → Fin m :=
  fun i ↦ if h : i.val < n then g ⟨i.val, h⟩ else d

private lemma appendDay_castSucc (n m : ℕ) (g : Fin n → Fin m) (d : Fin m) (i : Fin n) :
    appendDay n m g d i.castSucc = g i := by simp [appendDay, i.isLt]

private lemma appendDay_last (n m : ℕ) (g : Fin n → Fin m) (d : Fin m) :
    appendDay n m g d (Fin.last n) = d := by simp [appendDay]

private def snocEquiv (n m : ℕ) : (Fin (n + 1) → Fin m) ≃ (Fin n → Fin m) × Fin m where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last n))
  invFun gd := appendDay n m gd.1 gd.2
  left_inv f := by
    funext i; by_cases hi : i.val < n
    · exact appendDay_castSucc n m _ _ ⟨i.val, hi⟩
    · have hil : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      subst hil; exact appendDay_last n m _ _
  right_inv gd :=
    Prod.ext (funext fun i ↦ appendDay_castSucc n m gd.1 gd.2 i) (appendDay_last n m gd.1 gd.2)

private lemma birthdayCount_appendDay (n m : ℕ) (g : Fin n → Fin m) (d x : Fin m) :
    birthdayCount (appendDay n m g d) x = birthdayCount g x + if d = x then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases hi : i.val < n
    · exact Or.inr ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega))
  have hnot : Fin.last n ∉ Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h ↦ (Nat.ne_of_lt i.isLt) (by simpa using congrArg Fin.val h)
  rw [birthdayCount_def, Finset.card_filter, huniv, Finset.sum_insert hnot,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h),
    birthdayCount_def, Finset.card_filter, add_comm]
  simp_rw [appendDay_castSucc, appendDay_last]

private lemma appendDay_mem_multi {n m : ℕ} {g : Fin n → Fin m} {d : Fin m}
    (hd : d ∈ multiBirthdayDays g) :
    multiBirthdayDays (appendDay n m g d) = multiBirthdayDays g ∧
      singletonDays (appendDay n m g d) = singletonDays g := by
  rw [mem_multiBirthdayDays_iff] at hd
  constructor <;>
  · ext x; simp only [mem_multiBirthdayDays_iff, mem_singletonDays_iff, birthdayCount_appendDay]
    by_cases hdx : d = x
    · subst hdx; simp only [ite_true]; constructor <;> intro <;> omega
    · simp [hdx]

private lemma appendDay_mem_sing {n m : ℕ} {g : Fin n → Fin m} {d : Fin m}
    (hd : d ∈ singletonDays g) :
    #(multiBirthdayDays (appendDay n m g d)) = #(multiBirthdayDays g) + 1 ∧
      #(singletonDays (appendDay n m g d)) = #(singletonDays g) - 1 := by
  have h1 := mem_singletonDays_iff.mp hd
  have hm : multiBirthdayDays (appendDay n m g d) = insert d (multiBirthdayDays g) := by
    ext x; simp only [Finset.mem_insert, mem_multiBirthdayDays_iff, birthdayCount_appendDay]
    by_cases h : d = x <;> [subst h; skip] <;> simp [*, eq_comm]
  have hs : singletonDays (appendDay n m g d) = (singletonDays g).erase d := by
    ext x; simp only [Finset.mem_erase, mem_singletonDays_iff, birthdayCount_appendDay]
    by_cases h : d = x <;> [subst h; skip] <;> simp [*, eq_comm]
  rw [hm, hs, Finset.card_insert_of_notMem (by rw [mem_multiBirthdayDays_iff]; omega),
    Finset.card_erase_of_mem hd]; exact ⟨rfl, rfl⟩

private lemma appendDay_count_zero {n m : ℕ} {g : Fin n → Fin m} {d : Fin m}
    (hd : birthdayCount g d = 0) :
    #(multiBirthdayDays (appendDay n m g d)) = #(multiBirthdayDays g) ∧
      #(singletonDays (appendDay n m g d)) = #(singletonDays g) + 1 := by
  have hm : multiBirthdayDays (appendDay n m g d) = multiBirthdayDays g := by
    ext x; simp only [mem_multiBirthdayDays_iff, birthdayCount_appendDay]
    by_cases h : d = x <;> [subst h; skip] <;> simp [*]
  have hs : singletonDays (appendDay n m g d) = insert d (singletonDays g) := by
    ext x; simp only [Finset.mem_insert, mem_singletonDays_iff, birthdayCount_appendDay]
    by_cases h : d = x <;> [subst h; skip] <;> simp [*, eq_comm]
  rw [hm, hs, Finset.card_insert_of_notMem (by rw [mem_singletonDays_iff]; omega)]
  exact ⟨rfl, rfl⟩

private lemma sum_const_of_eq {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (Q : Prop) [Decidable Q] (hPQ : ∀ x ∈ s, P x ↔ Q) (c : ℕ) (hc : Q → #s = c) :
    (∑ x ∈ s, if P x then 1 else 0) = if Q then c else 0 := by
  have h1 : (∑ x ∈ s, if P x then 1 else 0) = ∑ _x ∈ s, if Q then 1 else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by by_cases hq : Q <;> simp [hPQ x hx, hq]
  rw [h1, Finset.sum_const, smul_eq_mul]; by_cases hq : Q <;> simp [hq, hc]

private lemma count_appendDay_for_fixed (j k n m : ℕ) (g : Fin n → Fin m) :
    (∑ d : Fin m, if #(multiBirthdayDays (appendDay n m g d)) = j ∧
        #(singletonDays (appendDay n m g d)) = k then 1 else 0) =
      (if g ∈ countConfigs j k n m then j else 0) +
        (if 1 ≤ j ∧ g ∈ countConfigs (j - 1) (k + 1) n m then k + 1 else 0) +
        (if 1 ≤ k ∧ g ∈ countConfigs j (k - 1) n m then m - j - (k - 1) else 0) := by
  let zD : Finset (Fin m) := Finset.univ.filter fun d : Fin m ↦ birthdayCount g d = 0
  let P : Fin m → Prop := fun d ↦
    #(multiBirthdayDays (appendDay n m g d)) = j ∧ #(singletonDays (appendDay n m g d)) = k
  have h12 := disjoint_multiBirthdayDays_singletonDays g
  have h13 : Disjoint (multiBirthdayDays g) zD := Finset.disjoint_left.mpr fun d a b ↦ by
    rw [mem_multiBirthdayDays_iff] at a; simp only [zD, Finset.mem_filter] at b; omega
  have h23 : Disjoint (singletonDays g) zD := Finset.disjoint_left.mpr fun d a b ↦ by
    rw [mem_singletonDays_iff] at a; simp only [zD, Finset.mem_filter] at b; omega
  have h123 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  have huniv : multiBirthdayDays g ∪ singletonDays g ∪ zD = (Finset.univ : Finset (Fin m)) := by
    ext d; simp only [Finset.mem_union, mem_multiBirthdayDays_iff, mem_singletonDays_iff, zD,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hc_u : #(multiBirthdayDays g) + #(singletonDays g) + #zD = m := by
    have hc := congrArg Finset.card huniv
    rwa [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
      Finset.card_univ, Fintype.card_fin] at hc
  change (∑ d : Fin m, if P d then 1 else 0) = _
  rw [← huniv, Finset.sum_union h123, Finset.sum_union h12,
    sum_const_of_eq (multiBirthdayDays g) P (g ∈ countConfigs j k n m)
      (fun d hd ↦ by obtain ⟨h1, h2⟩ := appendDay_mem_multi hd; simp [P, countConfigs, h1, h2])
      j (fun hg ↦ by simp only [countConfigs, Finset.mem_filter] at hg; exact hg.2.1),
    sum_const_of_eq (singletonDays g) P (1 ≤ j ∧ g ∈ countConfigs (j - 1) (k + 1) n m)
      (fun d hd ↦ by
        obtain ⟨h1, h2⟩ := appendDay_mem_sing hd; have := Finset.card_pos.mpr ⟨d, hd⟩
        simp only [P, h1, h2, countConfigs, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (k + 1) (fun hq ↦ by simp only [countConfigs, Finset.mem_filter] at hq; exact hq.2.2.2),
    sum_const_of_eq zD P (1 ≤ k ∧ g ∈ countConfigs j (k - 1) n m)
      (fun d hd ↦ by
        obtain ⟨h1, h2⟩ := appendDay_count_zero (Finset.mem_filter.mp hd).2
        simp only [P, h1, h2, countConfigs, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (m - j - (k - 1)) (fun hq ↦ by have := (Finset.mem_filter.mp hq.2).2; omega)]

private lemma card_countConfigs_succ (j k n m : ℕ) :
    (#(countConfigs j k (n + 1) m) : ℤ) = (j : ℤ) * (#(countConfigs j k n m) : ℤ) +
      (k + 1 : ℤ) * (if 1 ≤ j then (#(countConfigs (j - 1) (k + 1) n m) : ℤ) else 0) +
      ((m : ℤ) - j - k + 1) * (if 1 ≤ k then (#(countConfigs j (k - 1) n m) : ℤ) else 0) := by
  have hbij : #(countConfigs j k (n + 1) m) = #{gd : (Fin n → Fin m) × Fin m |
      #(multiBirthdayDays (appendDay n m gd.1 gd.2)) = j ∧
        #(singletonDays (appendDay n m gd.1 gd.2)) = k} := by
    refine Finset.card_bij (fun f _ ↦ snocEquiv n m f)
      ?_ (fun _ _ _ _ h ↦ (snocEquiv n m).injective h) ?_
    · intro f hf; simp only [countConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rwa [show appendDay n m (snocEquiv n m f).1 (snocEquiv n m f).2 = f from
        (snocEquiv n m).left_inv f]
    · rintro ⟨g, d⟩ hgd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgd
      exact ⟨appendDay n m g d, by simpa [countConfigs] using hgd, (snocEquiv n m).right_inv (g, d)⟩
  have hnat : #(countConfigs j k (n + 1) m) = j * #(countConfigs j k n m) +
      (if 1 ≤ j then (k + 1) * #(countConfigs (j - 1) (k + 1) n m) else 0) +
      (if 1 ≤ k then (m - j - (k - 1)) * #(countConfigs j (k - 1) n m) else 0) := by
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [count_appendDay_for_fixed j k n m]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcs : ∀ P : (Fin n → Fin m) → Prop, [DecidablePred P] → ∀ c : ℕ,
        (∑ g : Fin n → Fin m, if P g then c else 0) = c * #{g : Fin n → Fin m | P g} :=
      fun P _ c ↦ by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hcs _ j, hcs _ (k + 1), hcs _ (m - j - (k - 1)),
      show Finset.univ.filter (fun g ↦ g ∈ countConfigs j k n m) = countConfigs j k n m by
        ext g; simp]
    congr 1
    · congr 1; by_cases hj : 1 ≤ j <;> simp [hj]
    · by_cases hk : 1 ≤ k <;> simp [hk]
  have hnat_z := congrArg (Nat.cast : ℕ → ℤ) hnat; push_cast at hnat_z; rw [hnat_z]; congr 1
  · congr 1; by_cases hj : 1 ≤ j <;> simp [hj]
  · by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk]
      by_cases hemp : #(countConfigs j (k - 1) n m) = 0
      · simp [hemp]
      · obtain ⟨g, hg⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
        have := (Finset.mem_filter.mp hg).2
        have hle_m : #(multiBirthdayDays g) + #(singletonDays g) ≤ m := by
          rw [← Finset.card_union_of_disjoint (disjoint_multiBirthdayDays_singletonDays g)]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        rw [show ((m - j - (k - 1) : ℕ) : ℤ) = (m : ℤ) - j - k + 1 by omega]
    · simp [hk]

/-- Exact combinatorial identity: for all `j k n m : ℕ`, `sbpCountRec j k n m` equals the number
of assignments `f : Fin n → Fin m` with `j` multi-birthday days and `k` singleton days. -/
theorem sbpCountRec_eq_card_filter (j k n m : ℕ) :
    sbpCountRec j k n m =
      (#{f : Fin n → Fin m | #(multiBirthdayDays f) = j ∧ #(singletonDays f) = k} : ℤ) := by
  change sbpCountRec j k n m = (#(countConfigs j k n m) : ℤ)
  induction n generalizing j k with
  | zero =>
    rw [Nat.cast_zero, sbpCountRec_zero_of_nat]
    have hzero : ∀ f : Fin 0 → Fin m, #(multiBirthdayDays f) = 0 ∧ #(singletonDays f) = 0 := by
      intro f
      have h0 : ∀ d, birthdayCount f d = 0 := fun d ↦ (birthdayCount_eq_zero_iff f d).mpr (·.elim0)
      exact ⟨Finset.card_eq_zero.mpr (by ext d; simp [h0 d]),
        Finset.card_eq_zero.mpr (by ext d; simp [h0 d])⟩
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      have huniv : countConfigs 0 0 0 m = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        exact fun f ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero f⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, huniv, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, pow_zero]; rfl
    · have hemp : countConfigs j k 0 m = ∅ := by
        ext f; simp only [countConfigs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        exact fun h ↦ hjk ⟨(hzero f).1.symm.trans h.1 |>.symm, (hzero f).2.symm.trans h.2 |>.symm⟩
      rw [ite_eq_right hjk, hemp, Finset.card_empty]; rfl
  | succ n ih =>
    rw [sbpCountRec_step_of_pos (n := (n + 1 : ℕ)) (by omega),
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, card_countConfigs_succ, ih j k]; congr 1
    · congr 1
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, ih (j - 1) (k + 1)]
      · have hj0 : j = 0 := by omega
        subst hj0; simp
    · by_cases hk : 1 ≤ k
      · rw [ite_eq_left hk, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, ih j (k - 1)]
      · have hk0 : k = 0 := by omega
        subst hk0; simp

/-- Counting-recurrence formula (`\label{eqn:sbpfirstprincrec}`, numerator): for `1 ≤ n`, the
number of strong-birthday assignments `Fin n → Fin m` equals
`∑ j ∈ Finset.Icc 1 (n / 2), sbpCountRec j 0 n m`. -/
theorem card_strongBirthday_eq_sum_sbpCountRec {n m : ℕ} (hn : 1 ≤ n) :
    (#{f : Fin n → Fin m | ∀ d : Fin m, birthdayCount f d ≠ 1} : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / 2), sbpCountRec j 0 n m := by
  have hpart : (Finset.univ.filter fun f : Fin n → Fin m ↦ ∀ d : Fin m, birthdayCount f d ≠ 1) =
      (Finset.Icc 1 (n / 2)).biUnion fun j ↦ countConfigs j 0 n m := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, countConfigs]
    constructor
    · intro hf; refine ⟨#(multiBirthdayDays f), ⟨?_, ?_⟩, rfl, ?_⟩
      · have hsum : ∑ d : Fin m, birthdayCount f d = n := by simpa using sum_birthdayCount_eq_card f
        by_contra h0
        have hnone : ∀ d : Fin m, birthdayCount f d = 0 := fun d ↦ by
          have h1 : birthdayCount f d < 2 := by
            by_contra hc
            have := Finset.card_pos.mpr ⟨d, mem_multiBirthdayDays_iff (f := f).mpr (by omega)⟩
            omega
          have := hf d; omega
        have hs0 : ∑ d : Fin m, birthdayCount f d = 0 := Finset.sum_eq_zero fun d _ ↦ hnone d
        omega
      · have := two_mul_card_multiBirthdayDays_add_card_singletonDays_le f
        rw [Fintype.card_fin] at this; omega
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact fun d hd ↦ hf d (mem_singletonDays_iff.mp hd)
    · rintro ⟨j, _, _, hs0⟩ d hd
      have := Finset.card_pos.mpr ⟨d, mem_singletonDays_iff.mpr hd⟩; omega
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc 1 (n / 2) : Set ℕ) fun j ↦ countConfigs j 0 n m := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro f hf1 hf2; simp only [countConfigs, Finset.mem_filter] at hf1 hf2
    exact hne (hf1.2.1.symm.trans hf2.2.1)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (sbpCountRec_eq_card_filter j 0 n m).symm

/-- Counting-recurrence formula for `1 ≤ m` and `1 ≤ n`:
`sbpProb m n = (∑ j ∈ Finset.Icc 1 (n / 2), (sbpCountRec j 0 n m : ℝ)) / (m : ℝ) ^ n`. -/
theorem sbpProb_eq_sum_sbpCountRec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n = (∑ j ∈ Finset.Icc 1 (n / 2), (sbpCountRec j 0 n m : ℝ)) / (m : ℝ) ^ n := by
  rw [sbpProb_eq_card_div hm n]; congr 1
  simpa using congrArg (Int.cast : ℤ → ℝ) (card_strongBirthday_eq_sum_sbpCountRec (m := m) hn)

end CombinatorialCounting

/-! ### Direct Probability Recurrence -/

section ProbabilityRecurrence

/-- Rational direct probability recurrence `P(j, k, n, m)` from `\label{eqn:probabilityRecurrence}`
for exact computation over `ℚ`. -/
def sbpProbRecRat (j k n m : ℤ) : ℚ :=
  if j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k then 0
  else if j = 0 ∧ k = 0 ∧ n = 0 then 1
  else (j : ℚ) / (m : ℚ) * sbpProbRecRat j k (n - 1) m +
    ((k : ℚ) + 1) / (m : ℚ) * sbpProbRecRat (j - 1) (k + 1) (n - 1) m +
    ((m : ℚ) - j - k + 1) / (m : ℚ) * sbpProbRecRat j (k - 1) (n - 1) m
termination_by n.toNat
decreasing_by all_goals (have : 1 ≤ n := by omega); omega

/-- Unfolding equation for `sbpProbRecRat`. -/
theorem sbpProbRecRat_eq (j k n m : ℤ) :
    sbpProbRecRat j k n m =
      if j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k then 0
      else if j = 0 ∧ k = 0 ∧ n = 0 then 1
      else (j : ℚ) / (m : ℚ) * sbpProbRecRat j k (n - 1) m +
        ((k : ℚ) + 1) / (m : ℚ) * sbpProbRecRat (j - 1) (k + 1) (n - 1) m +
        ((m : ℚ) - j - k + 1) / (m : ℚ) * sbpProbRecRat j (k - 1) (n - 1) m := by
  rw [sbpProbRecRat]

@[simp] theorem sbpProbRecRat_eq_zero_of_neg_left {j : ℤ} (hj : j < 0) (k n m : ℤ) :
    sbpProbRecRat j k n m = 0 := by rw [sbpProbRecRat_eq, ite_eq_left (Or.inl hj)]

@[simp] theorem sbpProbRecRat_eq_zero_of_neg_mid (j : ℤ) {k : ℤ} (hk : k < 0) (n m : ℤ) :
    sbpProbRecRat j k n m = 0 := by rw [sbpProbRecRat_eq, ite_eq_left (Or.inr (Or.inl hk))]

@[simp] theorem sbpProbRecRat_eq_zero_of_lt_two_mul_add {j k n : ℤ} (hn : n < 2 * j + k) (m : ℤ) :
    sbpProbRecRat j k n m = 0 := by rw [sbpProbRecRat_eq, ite_eq_left (Or.inr (Or.inr (Or.inl hn)))]

@[simp] theorem sbpProbRecRat_eq_zero_of_lt_add {j k : ℤ} (n : ℤ) {m : ℤ} (hm : m < j + k) :
    sbpProbRecRat j k n m = 0 := by rw [sbpProbRecRat_eq, ite_eq_left (Or.inr (Or.inr (Or.inr hm)))]

/-- Unconditional three-term recurrence step for `sbpProbRecRat` whenever `1 ≤ n`. -/
theorem sbpProbRecRat_step_of_pos {n : ℤ} (hn : 1 ≤ n) (j k m : ℤ) :
    sbpProbRecRat j k n m = (j : ℚ) / (m : ℚ) * sbpProbRecRat j k (n - 1) m +
      ((k : ℚ) + 1) / (m : ℚ) * sbpProbRecRat (j - 1) (k + 1) (n - 1) m +
      ((m : ℚ) - j - k + 1) / (m : ℚ) * sbpProbRecRat j (k - 1) (n - 1) m := by
  by_cases hj : j < 0
  · simp [hj, show j - 1 < 0 by omega]
  · by_cases hk : k < 0
    · simp only [sbpProbRecRat_eq_zero_of_neg_mid _ hk,
        sbpProbRecRat_eq_zero_of_neg_mid _ (by omega : k - 1 < 0), mul_zero, add_zero, zero_add]
      by_cases hk1 : k = -1 <;> [subst hk1; rw [sbpProbRecRat_eq_zero_of_neg_mid _ (by omega)]] <;>
        ring
    · by_cases hm : m < j + k
      · simp only [sbpProbRecRat_eq_zero_of_lt_add _ hm,
          sbpProbRecRat_eq_zero_of_lt_add _ (by omega : m < j - 1 + (k + 1)), mul_zero, zero_add]
        by_cases hm1 : m = j + k - 1
        · rw [show (m : ℚ) - j - k + 1 = 0 by exact_mod_cast (by omega : m - j - k + 1 = 0),
            zero_div, zero_mul]
        · rw [sbpProbRecRat_eq_zero_of_lt_add _ (by omega : m < j + (k - 1)), mul_zero]
      · by_cases hcap : n < 2 * j + k
        · simp [hcap, show n - 1 < 2 * j + k by omega,
            show n - 1 < 2 * (j - 1) + (k + 1) by omega, show n - 1 < 2 * j + (k - 1) by omega]
        · rw [sbpProbRecRat_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Rational bridge identity: for `1 ≤ m` and `0 ≤ n`,
`sbpProbRecRat j k n m = (sbpCountRec j k n m : ℚ) / (m : ℚ) ^ n.toNat`. -/
theorem sbpProbRecRat_eq_sbpCountRec_div (j k n m : ℤ) (hm : 1 ≤ m) (hn : 0 ≤ n) :
    sbpProbRecRat j k n m = (sbpCountRec j k n m : ℚ) / (m : ℚ) ^ n.toNat := by
  suffices h : ∀ t : ℕ, ∀ j k : ℤ,
      sbpProbRecRat j k t m = (sbpCountRec j k t m : ℚ) / (m : ℚ) ^ t by
    have hEq := h n.toNat j k; rwa [Int.toNat_of_nonneg hn] at hEq
  intro t; have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  induction t with
  | zero =>
    intro j k; rw [Nat.cast_zero]
    by_cases hbad : j < 0 ∨ k < 0 ∨ (0 : ℤ) < 2 * j + k ∨ m < j + k
    · rw [sbpProbRecRat_eq, ite_eq_left hbad, sbpCountRec_eq, ite_eq_left hbad]; simp
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩
      rw [sbpProbRecRat_eq, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl, rfl⟩,
        sbpCountRec_zero_zero_zero_of_nonneg (by omega)]; simp
  | succ t ih =>
    intro j k; have hn1 : (1 : ℤ) ≤ (t + 1 : ℕ) := by omega
    rw [sbpProbRecRat_step_of_pos hn1, sbpCountRec_step_of_pos hn1,
      show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by omega, ih j k, ih (j - 1) (k + 1), ih j (k - 1)]
    push_cast; rw [pow_succ]; field_simp [hm0]

/-- Nonnegativity of `sbpProbRecRat j k n m` for all integers `j, k, n, m`. -/
theorem sbpProbRecRat_nonneg (j k n m : ℤ) : 0 ≤ sbpProbRecRat j k n m := by
  by_cases hm : 1 ≤ m
  · by_cases hn : 0 ≤ n
    · rw [sbpProbRecRat_eq_sbpCountRec_div j k n m hm hn]
      exact div_nonneg (Int.cast_nonneg_iff.mpr (sbpCountRec_nonneg j k n m))
        (pow_nonneg (by exact_mod_cast (by omega : 0 ≤ m)) _)
    · rw [sbpProbRecRat_eq]; split_ifs <;> [rfl; omega; omega]
  · by_cases hm0 : m < 0
    · by_cases hjk : j < 0 ∨ k < 0
      · rcases hjk with hj | hk <;> [simp [hj]; simp [hk]]
      · rw [sbpProbRecRat_eq_zero_of_lt_add n (by omega)]
    · obtain rfl : m = 0 := by omega
      rw [sbpProbRecRat_eq]; split_ifs <;> [rfl; norm_num; simp]

noncomputable section

/-- Real-valued direct probability recurrence `P(j, k, n, m)` from
`\label{eqn:probabilityRecurrence}`. -/
def sbpProbRec (j k n m : ℤ) : ℝ :=
  if j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k then 0
  else if j = 0 ∧ k = 0 ∧ n = 0 then 1
  else (j : ℝ) / (m : ℝ) * sbpProbRec j k (n - 1) m +
    ((k : ℝ) + 1) / (m : ℝ) * sbpProbRec (j - 1) (k + 1) (n - 1) m +
    ((m : ℝ) - j - k + 1) / (m : ℝ) * sbpProbRec j (k - 1) (n - 1) m
termination_by n.toNat
decreasing_by all_goals (have : 1 ≤ n := by omega); omega

/-- Unfolding equation for `sbpProbRec` matching `\label{eqn:probabilityRecurrence}`. -/
theorem sbpProbRec_eq (j k n m : ℤ) :
    sbpProbRec j k n m = if j < 0 ∨ k < 0 ∨ n < 2 * j + k ∨ m < j + k then 0
      else if j = 0 ∧ k = 0 ∧ n = 0 then 1
      else (j : ℝ) / (m : ℝ) * sbpProbRec j k (n - 1) m +
        ((k : ℝ) + 1) / (m : ℝ) * sbpProbRec (j - 1) (k + 1) (n - 1) m +
        ((m : ℝ) - j - k + 1) / (m : ℝ) * sbpProbRec j (k - 1) (n - 1) m := by rw [sbpProbRec]

/-- Exact cast compatibility between the real and rational direct probability recurrences. -/
theorem sbpProbRec_eq_ratCast (j k n m : ℤ) :
    sbpProbRec j k n m = (sbpProbRecRat j k n m : ℝ) := by
  suffices h : ∀ t : ℕ, ∀ j k n m : ℤ, n.toNat = t →
      sbpProbRec j k n m = (sbpProbRecRat j k n m : ℝ) from h n.toNat j k n m rfl
  intro t; induction t with
  | zero =>
    intro j k n m hnt; rw [sbpProbRec_eq, sbpProbRecRat_eq]; split_ifs <;> [simp; simp; omega]
  | succ t ih =>
    intro j k n m hnt; rw [sbpProbRec_eq, sbpProbRecRat_eq]; split_ifs <;> [simp; simp; skip]
    have hs : (n - 1).toNat = t := by omega
    rw [ih j k (n - 1) m hs, ih (j - 1) (k + 1) (n - 1) m hs, ih j (k - 1) (n - 1) m hs]
    push_cast; rfl

/-- Bridge identity connecting the direct probability and counting recurrences (line 305):
for `1 ≤ m` and `0 ≤ n`, `sbpProbRec j k n m = (sbpCountRec j k n m : ℝ) / (m : ℝ) ^ n.toNat`. -/
theorem sbpProbRec_eq_sbpCountRec_div (j k n m : ℤ) (hm : 1 ≤ m) (hn : 0 ≤ n) :
    sbpProbRec j k n m = (sbpCountRec j k n m : ℝ) / (m : ℝ) ^ n.toNat := by
  rw [sbpProbRec_eq_ratCast, sbpProbRecRat_eq_sbpCountRec_div j k n m hm hn]; push_cast; rfl

/-- Nonnegativity of `sbpProbRec j k n m` for all integers `j, k, n, m`. -/
theorem sbpProbRec_nonneg (j k n m : ℤ) : 0 ≤ sbpProbRec j k n m := by
  rw [sbpProbRec_eq_ratCast]; exact Rat.cast_nonneg.mpr (sbpProbRecRat_nonneg j k n m)

/-- Direct probability recurrence formula for `1 ≤ m` and
`1 ≤ n`: `sbpProb m n = ∑ j ∈ Finset.Icc 1 (n / 2), sbpProbRec j 0 n m`. -/
theorem sbpProb_eq_sum_sbpProbRec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n = ∑ j ∈ Finset.Icc 1 (n / 2), sbpProbRec j 0 n m := by
  rw [sbpProb_eq_sum_sbpCountRec hm hn, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← div_eq_mul_inv,
    sbpProbRec_eq_sbpCountRec_div j 0 n m (by exact_mod_cast hm) (Int.natCast_nonneg n),
    Int.toNat_natCast]; simp

end

end ProbabilityRecurrence

/-! ### Rolling-Array Bottom-Up Dynamic Programming and Table 1 Complexity Bounds -/

section RollingDP

/-- Initial `t = 0` grid of size `(n / 2 + 1) × (n + 1)` with `1` at `(0, 0)` and `0`
elsewhere. -/
def rollingGridInit (α : Type*) [Zero α] [One α] (n : ℕ) :
    Vector (Vector α (n + 1)) (n / 2 + 1) :=
  Vector.ofFn fun j ↦ Vector.ofFn fun k ↦ if j.val = 0 ∧ k.val = 0 then 1 else 0

/-- Generic two-layer rolling-array loop maintaining `(prev, curr)` over `(n / 2 + 1) × (n + 1)`
grids for `t` steps. -/
def rollingGridLoop {α : Type*} (n : ℕ)
    (step : Vector (Vector α (n + 1)) (n / 2 + 1) → Vector (Vector α (n + 1)) (n / 2 + 1)) :
    ℕ → Vector (Vector α (n + 1)) (n / 2 + 1) × Vector (Vector α (n + 1)) (n / 2 + 1) →
      Vector (Vector α (n + 1)) (n / 2 + 1) × Vector (Vector α (n + 1)) (n / 2 + 1)
  | 0, state => state
  | t + 1, (_, curr) => rollingGridLoop n step t (curr, step curr)

private lemma rollingGridLoop_succ {α : Type*} (n : ℕ)
    (step : Vector (Vector α (n + 1)) (n / 2 + 1) → Vector (Vector α (n + 1)) (n / 2 + 1))
    (t : ℕ) (p c : Vector (Vector α (n + 1)) (n / 2 + 1)) :
    (rollingGridLoop n step (t + 1) (p, c)).2 = step (rollingGridLoop n step t (p, c)).2 := by
  induction t generalizing p c with | zero => rfl | succ t ih => exact ih c (step c)

/-- Single bottom-up transition step of the counting DP on a grid of size
`(n / 2 + 1) × (n + 1)`. -/
def sbpCountRollingStep (n m : ℕ) (prev : Vector (Vector ℤ (n + 1)) (n / 2 + 1)) :
    Vector (Vector ℤ (n + 1)) (n / 2 + 1) :=
  Vector.ofFn fun j ↦ Vector.ofFn fun k ↦ if m < j.val + k.val then 0
    else (j.val : ℤ) * prev[j.val][k.val] +
      (if h2 : 0 < j.val ∧ k.val < n then (k.val + 1 : ℤ) * prev[j.val - 1][k.val + 1] else 0) +
      (if h3 : 0 < k.val then ((m : ℤ) - j.val - k.val + 1) * prev[j.val][k.val - 1] else 0)

/-- Layer `t` of the two-layer rolling-array counting DP for population bound `n` and `m` days. -/
def sbpCountRollingTable (n m t : ℕ) : Vector (Vector ℤ (n + 1)) (n / 2 + 1) :=
  (rollingGridLoop n (sbpCountRollingStep n m) t (rollingGridInit ℤ n, rollingGridInit ℤ n)).2

/-- Entry `(j, k)` at step `n` of the rolling-array bottom-up counting DP (`0` outside the
`(n / 2 + 1) × (n + 1)` state grid). -/
def sbpCountRollingDP (n m j k : ℕ) : ℤ :=
  if hj : j ≤ n / 2 then if hk : k ≤ n then (sbpCountRollingTable n m n)[j][k] else 0 else 0

/-- Definitional unfolding of `sbpCountRollingDP`. -/
theorem sbpCountRollingDP_def (n m j k : ℕ) : sbpCountRollingDP n m j k =
    if hj : j ≤ n / 2 then if hk : k ≤ n then (sbpCountRollingTable n m n)[j][k] else 0 else 0 :=
  rfl

private lemma sbpCountRollingStep_get {n m j k : ℕ} (hj : j ≤ n / 2) (hk : k ≤ n)
    (prev : Vector (Vector ℤ (n + 1)) (n / 2 + 1)) :
    (sbpCountRollingStep n m prev)[j][k] = if m < j + k then 0
      else (j : ℤ) * prev[j][k] +
        (if h2 : 0 < j ∧ k < n then (k + 1 : ℤ) * prev[j - 1][k + 1] else 0) +
        (if h3 : 0 < k then ((m : ℤ) - j - k + 1) * prev[j][k - 1] else 0) := by
  dsimp [sbpCountRollingStep]
  rw [Vector.getElem_ofFn (i := j) (by omega), Vector.getElem_ofFn (i := k) (by omega)]

/-- At every step `t ≤ n`, every entry `(j, k)` in the `(n / 2 + 1) × (n + 1)` rolling counting
table equals `sbpCountRec j k t m`. -/
theorem sbpCountRollingTable_get_eq {n m t j k : ℕ} (ht : t ≤ n) (hj : j ≤ n / 2) (hk : k ≤ n) :
    (sbpCountRollingTable n m t)[j][k] = sbpCountRec j k t m := by
  induction t generalizing j k with
  | zero =>
    dsimp [sbpCountRollingTable, rollingGridLoop, rollingGridInit]
    rw [Vector.getElem_ofFn (i := j) (by omega), Vector.getElem_ofFn (i := k) (by omega)]
    simpa using (sbpCountRec_zero_of_nat j k m).symm
  | succ t ih =>
    have ht0 : t ≤ n := by omega
    rw [sbpCountRollingTable, rollingGridLoop_succ]
    change (sbpCountRollingStep n m (sbpCountRollingTable n m t))[j][k] = _
    rw [sbpCountRollingStep_get hj hk,
      sbpCountRec_step_of_pos (n := (t + 1 : ℕ)) (by omega) j k m,
      show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by omega]
    by_cases hm : m < j + k
    · rw [ite_eq_left hm, sbpCountRec_eq_zero_of_lt_add (t : ℤ) (by omega : (m : ℤ) < j + k),
        sbpCountRec_eq_zero_of_lt_add (t : ℤ) (by omega : (m : ℤ) < (j : ℤ) - 1 + (k + 1))]
      by_cases hm1 : m + 1 = j + k
      · rw [show (m : ℤ) - j - k + 1 = 0 by omega]; ring
      · rw [sbpCountRec_eq_zero_of_lt_add (t : ℤ) (by omega : (m : ℤ) < j + ((k : ℤ) - 1))]; ring
    · rw [ite_eq_right hm, ih ht0 hj hk]; congr 1
      · congr 1; by_cases h2 : 0 < j ∧ k < n
        · rw [dite_eq_left h2, show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
            show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, ih ht0 (by omega) (by omega)]
        · rw [dite_eq_right h2]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · rw [show k = n by omega, sbpCountRec_eq_zero_of_lt_two_mul_add
              (by omega : (t : ℤ) < 2 * (j - 1) + ((n : ℤ) + 1)), mul_zero]
      · by_cases h3 : 0 < k
        · rw [dite_eq_left h3, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, ih ht0 hj (by omega)]
        · have hk0 : k = 0 := (by omega); subst hk0; simp

/-- Correctness of the rolling-array bottom-up counting DP at step `n` for all `j, k : ℕ`. -/
theorem sbpCountRollingDP_eq (n m j k : ℕ) : sbpCountRollingDP n m j k = sbpCountRec j k n m := by
  rw [sbpCountRollingDP_def]; split_ifs with hj hk
  · exact sbpCountRollingTable_get_eq le_rfl hj hk
  · exact (sbpCountRec_eq_zero_of_lt_two_mul_add (by omega) m).symm
  · exact (sbpCountRec_eq_zero_of_lt_two_mul_add (by omega) m).symm

/-- Rolling-array counting DP formula for `sbpProb m n` when `1 ≤ m` and `1 ≤ n`. -/
theorem sbpProb_eq_sbpCountRollingDP {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n = (∑ j ∈ Finset.Icc 1 (n / 2), (sbpCountRollingDP n m j 0 : ℝ)) / (m : ℝ) ^ n := by
  rw [sbpProb_eq_sum_sbpCountRec hm hn]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sbpCountRollingDP_eq]; rfl

/-- Generic single bottom-up transition step of the direct probability DP over any `Field α` on a
grid of size `(n / 2 + 1) × (n + 1)`. -/
def sbpProbGridStep {α : Type*} [Field α] (n m : ℕ)
    (prev : Vector (Vector α (n + 1)) (n / 2 + 1)) : Vector (Vector α (n + 1)) (n / 2 + 1) :=
  Vector.ofFn fun j ↦ Vector.ofFn fun k ↦ if m < j.val + k.val then 0
    else (j.val : α) / (m : α) * prev[j.val][k.val] +
      (if h2 : 0 < j.val ∧ k.val < n then
        ((k.val : α) + 1) / (m : α) * prev[j.val - 1][k.val + 1] else 0) +
      (if h3 : 0 < k.val then ((m : α) - j.val - k.val + 1) / (m : α) * prev[j.val][k.val - 1]
        else 0)

private lemma sbpProbGridStep_get {α : Type*} [Field α] {n m j k : ℕ} (hj : j ≤ n / 2)
    (hk : k ≤ n) (prev : Vector (Vector α (n + 1)) (n / 2 + 1)) :
    (sbpProbGridStep n m prev)[j][k] = if m < j + k then 0
      else (j : α) / (m : α) * prev[j][k] +
        (if h2 : 0 < j ∧ k < n then ((k : α) + 1) / (m : α) * prev[j - 1][k + 1] else 0) +
        (if h3 : 0 < k then ((m : α) - j - k + 1) / (m : α) * prev[j][k - 1] else 0) := by
  dsimp [sbpProbGridStep]
  rw [Vector.getElem_ofFn (i := j) (by omega), Vector.getElem_ofFn (i := k) (by omega)]

private lemma sbpProbGridTable_get_eq_div {α : Type*} [Field α] [CharZero α] {n m t j k : ℕ}
    (hm_pos : 1 ≤ m) (ht : t ≤ n) (hj : j ≤ n / 2) (hk : k ≤ n) :
    ((rollingGridLoop n (sbpProbGridStep (α := α) n m) t
        (rollingGridInit α n, rollingGridInit α n)).2)[j][k] =
      ((sbpCountRollingTable n m t)[j][k] : α) / (m : α) ^ t := by
  have hm0 : (m : α) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G : ℕ → Vector (Vector α (n + 1)) (n / 2 + 1) := fun s ↦
    (rollingGridLoop n (sbpProbGridStep (α := α) n m) s
      (rollingGridInit α n, rollingGridInit α n)).2
  change (G t)[j][k] = _
  induction t generalizing j k with
  | zero =>
    dsimp [G, rollingGridLoop, rollingGridInit, sbpCountRollingTable]
    rw [Vector.getElem_ofFn (i := j) (by omega), Vector.getElem_ofFn (i := k) (by omega),
      Vector.getElem_ofFn (i := j) (by omega), Vector.getElem_ofFn (i := k) (by omega)]
    split_ifs <;> simp
  | succ t ih =>
    have ht0 : t ≤ n := by omega
    have hstepA : G (t + 1) = sbpProbGridStep n m (G t) :=
      rollingGridLoop_succ n (sbpProbGridStep (α := α) n m) t _ _
    have hstepZ : sbpCountRollingTable n m (t + 1) =
        sbpCountRollingStep n m (sbpCountRollingTable n m t) := by
      rw [sbpCountRollingTable, sbpCountRollingTable, rollingGridLoop_succ]
    rw [hstepA, hstepZ, sbpProbGridStep_get hj hk, sbpCountRollingStep_get hj hk]
    by_cases hm : m < j + k
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm, ih ht0 hj hk, pow_succ]
      by_cases h2 : 0 < j ∧ k < n <;> by_cases h3 : 0 < k
      · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left h3, dite_eq_left h3,
          ih ht0 (by omega) (by omega), ih ht0 hj (by omega)]; push_cast; field_simp [hm0]
      · obtain rfl : k = 0 := by omega
        rw [dite_eq_left h2, dite_eq_left h2, ih ht0 (by omega) (by omega)]; simp; field_simp [hm0]
      · rw [dite_eq_right h2, dite_eq_right h2, dite_eq_left h3, dite_eq_left h3,
          ih ht0 hj (by omega)]; push_cast; field_simp [hm0]; ring
      · obtain rfl : k = 0 := by omega
        rw [dite_eq_right h2, dite_eq_right h2]; simp; field_simp [hm0]

private lemma sbpProbGridTable_zero_m {α : Type*} [Field α] {n t j k : ℕ}
    (hj : j ≤ n / 2) (hk : k ≤ n) :
    ((rollingGridLoop n (sbpProbGridStep (α := α) n 0) t
        (rollingGridInit α n, rollingGridInit α n)).2)[j][k] =
      (sbpProbRecRat j k t 0 : α) := by
  cases t with
  | zero =>
    dsimp [rollingGridLoop, rollingGridInit]
    rw [Vector.getElem_ofFn (i := j) (by omega), Vector.getElem_ofFn (i := k) (by omega),
      sbpProbRecRat_eq]
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk; simp
    · rw [ite_eq_right hjk, ite_eq_left (by omega)]; simp
  | succ s =>
    rw [rollingGridLoop_succ, sbpProbGridStep_get hj hk,
      sbpProbRecRat_step_of_pos (n := (s + 1 : ℕ)) (by omega)]; simp

/-- Single bottom-up transition step of the rational probability DP on a grid of size
`(n / 2 + 1) × (n + 1)`. -/
def sbpProbRatRollingStep (n m : ℕ) (prev : Vector (Vector ℚ (n + 1)) (n / 2 + 1)) :
    Vector (Vector ℚ (n + 1)) (n / 2 + 1) := sbpProbGridStep n m prev

/-- Layer `t` of the two-layer rolling-array rational probability DP. -/
def sbpProbRatRollingTable (n m t : ℕ) : Vector (Vector ℚ (n + 1)) (n / 2 + 1) :=
  (rollingGridLoop n (sbpProbRatRollingStep n m) t (rollingGridInit ℚ n, rollingGridInit ℚ n)).2

/-- Entry `(j, k)` at step `n` of the rolling-array bottom-up rational probability DP (`0` outside
the `(n / 2 + 1) × (n + 1)` state grid). -/
def sbpProbRatRollingDP (n m j k : ℕ) : ℚ :=
  if hj : j ≤ n / 2 then if hk : k ≤ n then (sbpProbRatRollingTable n m n)[j][k] else 0 else 0

/-- Definitional unfolding of `sbpProbRatRollingDP`. -/
theorem sbpProbRatRollingDP_def (n m j k : ℕ) : sbpProbRatRollingDP n m j k =
    if hj : j ≤ n / 2 then if hk : k ≤ n then (sbpProbRatRollingTable n m n)[j][k] else 0
    else 0 := rfl

/-- At every step `t ≤ n`, every entry `(j, k)` in the `(n / 2 + 1) × (n + 1)` rolling rational
probability table equals `sbpProbRecRat j k t m`. -/
theorem sbpProbRatRollingTable_get_eq {n m t j k : ℕ} (ht : t ≤ n) (hj : j ≤ n / 2)
    (hk : k ≤ n) : (sbpProbRatRollingTable n m t)[j][k] = sbpProbRecRat j k t m := by
  by_cases hm_pos : 1 ≤ m
  · have hdiv := sbpProbGridTable_get_eq_div (α := ℚ) hm_pos ht hj hk
    change (sbpProbRatRollingTable n m t)[j][k] = _ at hdiv
    rw [hdiv, sbpCountRollingTable_get_eq ht hj hk,
      sbpProbRecRat_eq_sbpCountRec_div j k t m (by exact_mod_cast hm_pos) (Int.natCast_nonneg t),
      Int.toNat_natCast]; push_cast; rfl
  · have hm0 : m = 0 := (by omega); subst hm0; exact sbpProbGridTable_zero_m (α := ℚ) hj hk

/-- Correctness of the rolling-array bottom-up rational probability DP at step `n`. -/
theorem sbpProbRatRollingDP_eq (n m j k : ℕ) :
    sbpProbRatRollingDP n m j k = sbpProbRecRat j k n m := by
  rw [sbpProbRatRollingDP_def]; split_ifs with hj hk
  · exact sbpProbRatRollingTable_get_eq le_rfl hj hk
  · exact (sbpProbRecRat_eq_zero_of_lt_two_mul_add (by omega) m).symm
  · exact (sbpProbRecRat_eq_zero_of_lt_two_mul_add (by omega) m).symm

noncomputable section

/-- Single bottom-up transition step of the real probability DP on a grid of size
`(n / 2 + 1) × (n + 1)`. -/
def sbpProbRollingStep (n m : ℕ) (prev : Vector (Vector ℝ (n + 1)) (n / 2 + 1)) :
    Vector (Vector ℝ (n + 1)) (n / 2 + 1) := sbpProbGridStep n m prev

/-- Layer `t` of the two-layer rolling-array real probability DP. -/
def sbpProbRollingTable (n m t : ℕ) : Vector (Vector ℝ (n + 1)) (n / 2 + 1) :=
  (rollingGridLoop n (sbpProbRollingStep n m) t (rollingGridInit ℝ n, rollingGridInit ℝ n)).2

/-- Entry `(j, k)` at step `n` of the rolling-array bottom-up real probability DP (`0` outside
the `(n / 2 + 1) × (n + 1)` state grid). -/
def sbpProbRollingDP (n m j k : ℕ) : ℝ :=
  if hj : j ≤ n / 2 then if hk : k ≤ n then (sbpProbRollingTable n m n)[j][k] else 0 else 0

/-- Definitional unfolding of `sbpProbRollingDP`. -/
theorem sbpProbRollingDP_def (n m j k : ℕ) : sbpProbRollingDP n m j k =
    if hj : j ≤ n / 2 then if hk : k ≤ n then (sbpProbRollingTable n m n)[j][k] else 0
    else 0 := rfl

/-- At every step `t ≤ n`, every entry `(j, k)` in the `(n / 2 + 1) × (n + 1)` rolling real
probability table equals `sbpProbRec j k t m`. -/
theorem sbpProbRollingTable_get_eq {n m t j k : ℕ} (ht : t ≤ n) (hj : j ≤ n / 2)
    (hk : k ≤ n) : (sbpProbRollingTable n m t)[j][k] = sbpProbRec j k t m := by
  by_cases hm_pos : 1 ≤ m
  · have hdiv := sbpProbGridTable_get_eq_div (α := ℝ) hm_pos ht hj hk
    change (sbpProbRollingTable n m t)[j][k] = _ at hdiv
    rw [hdiv, sbpCountRollingTable_get_eq ht hj hk,
      sbpProbRec_eq_sbpCountRec_div j k t m (by exact_mod_cast hm_pos) (Int.natCast_nonneg t),
      Int.toNat_natCast]; push_cast; rfl
  · have hm0 : m = 0 := (by omega); subst hm0; rw [sbpProbRec_eq_ratCast]
    exact sbpProbGridTable_zero_m (α := ℝ) hj hk

/-- Correctness of the rolling-array bottom-up real probability DP at step `n`. -/
theorem sbpProbRollingDP_eq (n m j k : ℕ) : sbpProbRollingDP n m j k = sbpProbRec j k n m := by
  rw [sbpProbRollingDP_def]; split_ifs with hj hk
  · exact sbpProbRollingTable_get_eq le_rfl hj hk
  · rw [sbpProbRec_eq_ratCast, sbpProbRecRat_eq_zero_of_lt_two_mul_add (by omega) m, Rat.cast_zero]
  · rw [sbpProbRec_eq_ratCast, sbpProbRecRat_eq_zero_of_lt_two_mul_add (by omega) m, Rat.cast_zero]

/-- Exact cast compatibility between `sbpProbRollingDP` and `sbpProbRatRollingDP`. -/
theorem sbpProbRollingDP_eq_ratCast (n m j k : ℕ) :
    sbpProbRollingDP n m j k = (sbpProbRatRollingDP n m j k : ℝ) := by
  rw [sbpProbRollingDP_eq, sbpProbRatRollingDP_eq, sbpProbRec_eq_ratCast]

/-- Rolling-array direct probability DP formula for `sbpProb m n` when `1 ≤ m` and `1 ≤ n`. -/
theorem sbpProb_eq_sbpProbRollingDP {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sbpProb m n = ∑ j ∈ Finset.Icc 1 (n / 2), sbpProbRollingDP n m j 0 := by
  rw [sbpProb_eq_sum_sbpProbRec hm hn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [sbpProbRollingDP_eq]; rfl

end

/-! ### Table 1 Complexity Bounds -/

/-- Memoized state-space bound from Table 1: the reachable state cube `(n + 1) × (n / 2 + 1) ×
(n + 1)` has at most `(n + 1) ^ 3` states (`O(n^3)`). -/
theorem countingDP_memo_states_le (n : ℕ) :
    (n + 1) * (n / 2 + 1) * (n + 1) ≤ (n + 1) ^ 3 := by
  have hh : n / 2 + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.div_le_self n 2) 1
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)).trans_eq (by ring)

/-- Rolling-array space bound from Table 1: storing two layers `(prev, curr)` of dimensions
`(n / 2 + 1) × (n + 1)` uses `2 * (n / 2 + 1) * (n + 1) ≤ 2 * (n + 1) ^ 2` entries (`O(n^2)`). -/
theorem countingDP_rolling_space_le (n : ℕ) :
    2 * (n / 2 + 1) * (n + 1) ≤ 2 * (n + 1) ^ 2 := by
  have hh : n / 2 + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.div_le_self n 2) 1
  have hle := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (n + 1) hh)
  linarith only [hle]

/-- Transition-count bound from Table 1: executing `n` rolling steps over a grid of size
`(n / 2 + 1) × (n + 1)` performs `n * (n / 2 + 1) * (n + 1) ≤ (n + 1) ^ 3` cell updates
(`O(n^3)`). -/
theorem countingDP_transitions_le (n : ℕ) :
    n * (n / 2 + 1) * (n + 1) ≤ (n + 1) ^ 3 := by
  have hh : n / 2 + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.div_le_self n 2) 1
  calc n * (n / 2 + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ n) hh)
    _ = (n + 1) ^ 3 := by ring

end RollingDP

/-! ### Concrete Verification Witnesses -/

section SanityChecks

/-- Concrete verification of `sbpCountRec`, `sbpProbRecRat`, `sbpProbRec`, the rolling-array
DPs, and `sbpProb` on `(m, n) = (3, 4)`. -/
theorem sbp_sanity_three_four :
    sbpCountRec 1 0 4 3 = 3 ∧ sbpCountRec 2 0 4 3 = 18 ∧
      sbpCountRec 1 1 4 3 = 24 ∧ sbpCountRec 1 2 4 3 = 36 ∧
      sbpCountRollingDP 4 3 1 0 = 3 ∧ sbpCountRollingDP 4 3 2 0 = 18 ∧
      sbpProbRecRat 1 0 4 3 = 1 / 27 ∧ sbpProbRecRat 2 0 4 3 = 2 / 9 ∧
      sbpProbRatRollingDP 4 3 1 0 = 1 / 27 ∧ sbpProbRatRollingDP 4 3 2 0 = 2 / 9 ∧
      sbpProbRec 1 0 4 3 = 1 / 27 ∧ sbpProbRec 2 0 4 3 = 2 / 9 ∧
      sbpProbRollingDP 4 3 1 0 = 1 / 27 ∧ sbpProbRollingDP 4 3 2 0 = 2 / 9 ∧
      sbpProb 3 4 = 7 / 27 := by
  have hd10 : sbpCountRollingDP 4 3 1 0 = 3 := by decide
  have hd20 : sbpCountRollingDP 4 3 2 0 = 18 := by decide
  have hc10 : sbpCountRec 1 0 4 3 = 3 := by simpa [sbpCountRollingDP_eq] using hd10
  have hc20 : sbpCountRec 2 0 4 3 = 18 := by simpa [sbpCountRollingDP_eq] using hd20
  have hq10 : sbpProbRecRat 1 0 4 3 = 1 / 27 := by
    rw [sbpProbRecRat_eq_sbpCountRec_div 1 0 4 3 (by decide) (by decide), hc10]; norm_num
  have hq20 : sbpProbRecRat 2 0 4 3 = 2 / 9 := by
    rw [sbpProbRecRat_eq_sbpCountRec_div 2 0 4 3 (by decide) (by decide), hc20]; norm_num
  have hdq10 : sbpProbRatRollingDP 4 3 1 0 = 1 / 27 := by simpa [sbpProbRatRollingDP_eq] using hq10
  have hdq20 : sbpProbRatRollingDP 4 3 2 0 = 2 / 9 := by simpa [sbpProbRatRollingDP_eq] using hq20
  have hp : sbpProb 3 4 = 7 / 27 := by
    rw [sbpProb_eq_sum_sbpCountRec (by decide) (by decide),
      show Finset.Icc 1 (4 / 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [hc10, hc20]
  exact ⟨hc10, hc20,
    by simpa [sbpCountRollingDP_eq] using (by decide : sbpCountRollingDP 4 3 1 1 = 24),
    by simpa [sbpCountRollingDP_eq] using (by decide : sbpCountRollingDP 4 3 1 2 = 36),
    hd10, hd20, hq10, hq20, hdq10, hdq20,
    by rw [sbpProbRec_eq_ratCast, hq10]; norm_num, by rw [sbpProbRec_eq_ratCast, hq20]; norm_num,
    by rw [sbpProbRollingDP_eq_ratCast, hdq10]; norm_num,
    by rw [sbpProbRollingDP_eq_ratCast, hdq20]; norm_num, hp⟩

/-- Concrete verification of `sbpCountRec`, `sbpProbRecRat`, `sbpProbRec`, the rolling-array
DPs, and `sbpProb` on `(m, n) = (2, 3)`. -/
theorem sbp_sanity_two_three :
    sbpCountRec 1 0 3 2 = 2 ∧ sbpCountRec 1 1 3 2 = 6 ∧
      sbpCountRollingDP 3 2 1 0 = 2 ∧ sbpCountRollingDP 3 2 1 1 = 6 ∧
      sbpProbRecRat 1 0 3 2 = 1 / 4 ∧ sbpProbRatRollingDP 3 2 1 0 = 1 / 4 ∧
      sbpProbRec 1 0 3 2 = 1 / 4 ∧ sbpProbRollingDP 3 2 1 0 = 1 / 4 ∧ sbpProb 2 3 = 1 / 4 := by
  have hd10 : sbpCountRollingDP 3 2 1 0 = 2 := by decide
  have hd11 : sbpCountRollingDP 3 2 1 1 = 6 := by decide
  have hc10 : sbpCountRec 1 0 3 2 = 2 := by simpa [sbpCountRollingDP_eq] using hd10
  have hq10 : sbpProbRecRat 1 0 3 2 = 1 / 4 := by
    rw [sbpProbRecRat_eq_sbpCountRec_div 1 0 3 2 (by decide) (by decide), hc10]; norm_num
  have hdq10 : sbpProbRatRollingDP 3 2 1 0 = 1 / 4 := by simpa [sbpProbRatRollingDP_eq] using hq10
  have hr10 : sbpProbRec 1 0 3 2 = 1 / 4 := by rw [sbpProbRec_eq_ratCast, hq10]; norm_num
  exact ⟨hc10, by simpa [sbpCountRollingDP_eq] using hd11, hd10, hd11, hq10, hdq10, hr10,
    by rw [sbpProbRollingDP_eq_ratCast, hdq10]; norm_num,
    by rw [sbpProb_eq_sum_sbpProbRec (by decide) (by decide),
      show Finset.Icc 1 (3 / 2) = {1} by decide, Finset.sum_singleton]; simpa using hr10⟩

end SanityChecks

end Papers.arxiv_2510_26056

end
