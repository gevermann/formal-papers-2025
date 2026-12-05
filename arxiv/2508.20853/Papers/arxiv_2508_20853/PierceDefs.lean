module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2508_20853.Defs

/-!
# Iterated Remainder Sets and Pierce Remainder Chains (`arXiv:2508.20853`)

Definitions, `@[simp]`/`@[grind =]` APIs, and benchmark evaluations for iterated remainder sets
$S_j(n)$ and Pierce expansion remainder chains $P(n, a)$, $P(n)$ from Sections 2 and 5 of
Omkar Baraskar and Ingrid Vukusic, *Bounds for sets of remainders* (`arXiv:2508.20853v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Iterated remainder sets and counts**:
  - `Papers.arxiv_2508_20853.iteratedRemainderSet`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_zero`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_succ`,
    `Papers.arxiv_2508_20853.mem_iteratedRemainderSet_zero_iff`,
    `Papers.arxiv_2508_20853.mem_iteratedRemainderSet_succ_iff`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_one_eq`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_eq_empty_iff`: iterated remainder sets
    $S_0(n) = \{1, \dots, \lfloor n/2 \rfloor\}$ and
    $S_{j+1}(n) = \{n \bmod k : k \in S_j(n) \setminus \{0\}\}$.
  - `Papers.arxiv_2508_20853.iteratedRemainderCount`,
    `Papers.arxiv_2508_20853.iteratedRemainderCount_def`,
    `Papers.arxiv_2508_20853.card_iteratedRemainderSet`,
    `Papers.arxiv_2508_20853.iteratedRemainderCount_zero`,
    `Papers.arxiv_2508_20853.iteratedRemainderCount_one_eq`,
    `Papers.arxiv_2508_20853.iteratedRemainderCount_eq_zero_iff`,
    `Papers.arxiv_2508_20853.iteratedRemainderCount_le`: cardinalities $s_j(n) = |S_j(n)|$.
- **Pierce remainder chains and lengths**:
  - `Papers.arxiv_2508_20853.pierceChain`,
    `Papers.arxiv_2508_20853.pierceChain_zero`,
    `Papers.arxiv_2508_20853.pierceChain_succ`,
    `Papers.arxiv_2508_20853.pierceChain_zero_start_succ`,
    `Papers.arxiv_2508_20853.pierceChain_ne_zero_start_succ`: Pierce remainder sequence
    $a_0 = a$, $a_{j+1} = n \bmod a_j$ while $a_j > 0$.
  - `Papers.arxiv_2508_20853.pierceLength`,
    `Papers.arxiv_2508_20853.pierceLength_zero_right`,
    `Papers.arxiv_2508_20853.pierceLength_of_ne_zero`,
    `Papers.arxiv_2508_20853.pierceLength_pos_of_pos`,
    `Papers.arxiv_2508_20853.pierceChain_eq_some_zero_iff`,
    `Papers.arxiv_2508_20853.pierceChain_pierceLength`,
    `Papers.arxiv_2508_20853.existsUnique_pierceChain_eq_some_zero`,
    `Papers.arxiv_2508_20853.exists_pos_pierceChain_of_lt_pierceLength`,
    `Papers.arxiv_2508_20853.lt_pierceLength_of_pierceChain_eq_some_pos`,
    `Papers.arxiv_2508_20853.le_pierceLength_of_pierceChain_eq_some`: stopping step $P(n, a)$.
  - `Papers.arxiv_2508_20853.maxPierceLength`,
    `Papers.arxiv_2508_20853.maxPierceLength_def`,
    `Papers.arxiv_2508_20853.pierceLength_le_maxPierceLength`,
    `Papers.arxiv_2508_20853.maxPierceLength_le_iff`,
    `Papers.arxiv_2508_20853.isGreatest_maxPierceLength`,
    `Papers.arxiv_2508_20853.maxPierceLength_eq_iff`,
    `Papers.arxiv_2508_20853.pierceLength_thirty_five_twenty_two`,
    `Papers.arxiv_2508_20853.maxPierceLength_thirty_five`: maximum Pierce length
    $P(n) = \max_{1 \le a \le n} P(n, a)$ and verified benchmark $P(35, 22) = P(35) = 7$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`):
- Section 2 (`lines 229–240`): `iteratedRemainderSet`, `iteratedRemainderCount`.
- Section 5 (`lines 826–844`): `iteratedRemainderSet`, `pierceChain`, `pierceLength`,
  `maxPierceLength`, `pierceLength_thirty_five_twenty_two`, `maxPierceLength_thirty_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20853

/-! ### Iterated remainder sets and counts -/

/-- The `j`-th iterated remainder set `S_j(n)` of `n`, with `S_0(n) = {1, ..., ⌊n/2⌋}` and
`S_{j+1}(n) = {n % k : k ∈ S_j(n) \ {0}}`. -/
def iteratedRemainderSet : ℕ → ℕ → Finset ℕ
  | 0, n => Finset.Icc 1 (n / 2)
  | j + 1, n => ((iteratedRemainderSet j n).erase 0).image (fun k ↦ n % k)

/-- Base case `j = 0` for `iteratedRemainderSet`. -/
@[simp]
theorem iteratedRemainderSet_zero (n : ℕ) :
    iteratedRemainderSet 0 n = Finset.Icc 1 (n / 2) := by
  rfl

/-- Inductive step `j + 1` for `iteratedRemainderSet`. -/
@[simp]
theorem iteratedRemainderSet_succ (j n : ℕ) :
    iteratedRemainderSet (j + 1) n =
      ((iteratedRemainderSet j n).erase 0).image (fun k ↦ n % k) := by
  rfl

/-- Membership characterization for `iteratedRemainderSet 0 n`. -/
@[simp↓, grind =]
theorem mem_iteratedRemainderSet_zero_iff {n r : ℕ} :
    r ∈ iteratedRemainderSet 0 n ↔ 1 ≤ r ∧ r ≤ n / 2 := by
  simp [iteratedRemainderSet_zero]

/-- Membership characterization for `iteratedRemainderSet (j + 1) n`. -/
@[simp↓, grind =]
theorem mem_iteratedRemainderSet_succ_iff {j n r : ℕ} :
    r ∈ iteratedRemainderSet (j + 1) n ↔
      ∃ k ∈ iteratedRemainderSet j n, k ≠ 0 ∧ n % k = r := by
  rw [iteratedRemainderSet_succ, Finset.mem_image]
  simp only [Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨k, ⟨hk0, hk⟩, rfl⟩
    exact ⟨k, hk, hk0, rfl⟩
  · rintro ⟨k, hk, hk0, rfl⟩
    exact ⟨k, ⟨hk0, hk⟩, rfl⟩

/-- The first iterated remainder set `iteratedRemainderSet 1 n` equals `remainderSet n`. -/
@[simp high]
theorem iteratedRemainderSet_one_eq (n : ℕ) : iteratedRemainderSet 1 n = remainderSet n := by
  ext r
  simp only [mem_iteratedRemainderSet_succ_iff, mem_iteratedRemainderSet_zero_iff,
    mem_remainderSet_iff]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, -, rfl⟩
    exact ⟨k, hk1, hk2, rfl⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k, ⟨hk1, hk2⟩, by omega, rfl⟩

/-- `iteratedRemainderSet (j + 1) n` is empty if and only if `iteratedRemainderSet j n` is
either empty or `{0}`. -/
theorem iteratedRemainderSet_eq_empty_iff {j n : ℕ} :
    iteratedRemainderSet (j + 1) n = ∅ ↔
      iteratedRemainderSet j n = ∅ ∨ iteratedRemainderSet j n = {0} := by
  rw [iteratedRemainderSet_succ, Finset.image_eq_empty]
  constructor
  · intro h
    by_cases h0 : 0 ∈ iteratedRemainderSet j n
    · right
      ext k
      simp only [Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hne
        have : k ∈ (iteratedRemainderSet j n).erase 0 := Finset.mem_erase.mpr ⟨hne, hk⟩
        rw [h] at this
        simp at this
      · rintro rfl
        exact h0
    · left
      ext k
      simp only [Finset.notMem_empty, iff_false]
      intro hk
      have hne : k ≠ 0 := fun hkz ↦ h0 (hkz ▸ hk)
      have : k ∈ (iteratedRemainderSet j n).erase 0 := Finset.mem_erase.mpr ⟨hne, hk⟩
      rw [h] at this
      simp at this
  · rintro (h | h) <;> simp [h]

/-- The cardinality `s_j(n)` of the `j`-th iterated remainder set `iteratedRemainderSet j n`. -/
def iteratedRemainderCount (j n : ℕ) : ℕ :=
  (iteratedRemainderSet j n).card

/-- Definitional unfolding lemma for `iteratedRemainderCount`. -/
theorem iteratedRemainderCount_def (j n : ℕ) :
    iteratedRemainderCount j n = (iteratedRemainderSet j n).card := by
  rfl

/-- Simplification lemma rewriting `(iteratedRemainderSet j n).card` to
`iteratedRemainderCount j n`. -/
@[simp]
theorem card_iteratedRemainderSet (j n : ℕ) :
    (iteratedRemainderSet j n).card = iteratedRemainderCount j n := by
  rfl

/-- At `j = 0`, `iteratedRemainderCount 0 n = n / 2`. -/
@[simp]
theorem iteratedRemainderCount_zero (n : ℕ) : iteratedRemainderCount 0 n = n / 2 := by
  simp [iteratedRemainderCount_def]

/-- At `j = 1`, `iteratedRemainderCount 1 n = remainderCount n`. -/
@[simp]
theorem iteratedRemainderCount_one_eq (n : ℕ) :
    iteratedRemainderCount 1 n = remainderCount n := by
  rw [iteratedRemainderCount_def, iteratedRemainderSet_one_eq, card_remainderSet]

/-- `iteratedRemainderCount j n = 0` if and only if `iteratedRemainderSet j n = ∅`. -/
theorem iteratedRemainderCount_eq_zero_iff {j n : ℕ} :
    iteratedRemainderCount j n = 0 ↔ iteratedRemainderSet j n = ∅ := by
  rw [iteratedRemainderCount_def, Finset.card_eq_zero]

private lemma iteratedRemainderSet_subset_Ico (j n : ℕ) :
    iteratedRemainderSet j n ⊆ Finset.Ico 0 n := by
  induction j with
  | zero =>
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_iteratedRemainderSet_zero_iff.mp hr
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le r, by omega⟩
  | succ j ih =>
    intro r hr
    obtain ⟨k, hk, hk0, rfl⟩ := mem_iteratedRemainderSet_succ_iff.mp hr
    have hk_lt : k < n := (Finset.mem_Ico.mp (ih hk)).2
    have hmod : n % k < k := Nat.mod_lt n (Nat.pos_of_ne_zero hk0)
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, lt_trans hmod hk_lt⟩

/-- Every iterated remainder count satisfies `iteratedRemainderCount j n ≤ n`. -/
theorem iteratedRemainderCount_le (j n : ℕ) : iteratedRemainderCount j n ≤ n := by
  calc
    iteratedRemainderCount j n = (iteratedRemainderSet j n).card := iteratedRemainderCount_def j n
    _ ≤ (Finset.Ico 0 n).card := Finset.card_le_card (iteratedRemainderSet_subset_Ico j n)
    _ = n := by simp

/-! ### Pierce remainder chains and lengths -/

/-- The Pierce remainder chain starting at `a_0 = a` and iterating `a_{j+1} = n % a_j` while
`a_j > 0`, returning `none` after `0` is reached. -/
def pierceChain (n a : ℕ) : ℕ → Option ℕ
  | 0 => some a
  | j + 1 =>
    match pierceChain n a j with
    | some k => if k = 0 then none else some (n % k)
    | none => none

/-- Initial term of `pierceChain`. -/
@[simp]
theorem pierceChain_zero (n a : ℕ) : pierceChain n a 0 = some a := by
  rfl

/-- Recurrence step for `pierceChain`. -/
theorem pierceChain_succ (n a j : ℕ) :
    pierceChain n a (j + 1) =
      match pierceChain n a j with
      | some k => if k = 0 then none else some (n % k)
      | none => none := by
  rfl

/-- Starting a Pierce chain at `0` yields `none` at every positive step. -/
@[simp]
theorem pierceChain_zero_start_succ (n j : ℕ) : pierceChain n 0 (j + 1) = none := by
  induction j with
  | zero => simp [pierceChain_succ]
  | succ j ih => rw [pierceChain_succ, ih]

/-- Shifting a Pierce chain from a nonzero start `a` by one step replaces `a` by `n % a`. -/
@[simp]
theorem pierceChain_ne_zero_start_succ {n a : ℕ} (ha : a ≠ 0) (j : ℕ) :
    pierceChain n a (j + 1) = pierceChain n (n % a) j := by
  induction j with
  | zero => simp [pierceChain_succ, ha]
  | succ j ih => rw [pierceChain_succ, ih, pierceChain_succ]

/-- The Pierce length `P(n, a)`, i.e. the number of steps from `a` until `0` is reached. -/
def pierceLength (n a : ℕ) : ℕ :=
  if h : a = 0 then 0 else 1 + pierceLength n (n % a)
termination_by a
decreasing_by
  exact Nat.mod_lt n (Nat.pos_of_ne_zero h)

/-- Base case `a = 0` for `pierceLength`. -/
@[simp]
theorem pierceLength_zero_right (n : ℕ) : pierceLength n 0 = 0 := by
  simp [pierceLength]

/-- Recurrence equation for `pierceLength` when `a ≠ 0`. -/
theorem pierceLength_of_ne_zero {n a : ℕ} (ha : a ≠ 0) :
    pierceLength n a = 1 + pierceLength n (n % a) := by
  rw [pierceLength]
  exact dite_eq_right fun h ↦ absurd h ha

/-- `pierceLength n a` is strictly positive whenever `0 < a`. -/
theorem pierceLength_pos_of_pos {n a : ℕ} (ha : 0 < a) : 0 < pierceLength n a := by
  rw [pierceLength_of_ne_zero (Nat.ne_of_gt ha)]
  omega

/-- For `1 ≤ a`, the Pierce chain starting at `a` reaches `some 0` at step `t` if and only if
`t = pierceLength n a`. -/
theorem pierceChain_eq_some_zero_iff {n a t : ℕ} (ha : 1 ≤ a) :
    pierceChain n a t = some 0 ↔ t = pierceLength n a := by
  induction t generalizing a with
  | zero =>
    have ha0 : a ≠ 0 := Nat.ne_of_gt ha
    have hpos : 0 < pierceLength n a := pierceLength_pos_of_pos ha
    simp [ha0, Nat.ne_of_lt hpos]
  | succ t ih =>
    have ha0 : a ≠ 0 := Nat.ne_of_gt ha
    rw [pierceChain_ne_zero_start_succ ha0, pierceLength_of_ne_zero ha0]
    by_cases hmod : n % a = 0
    · rw [hmod, pierceLength_zero_right]
      cases t with
      | zero => simp
      | succ t' => simp
    · have hm1 : 1 ≤ n % a := Nat.one_le_iff_ne_zero.mpr hmod
      rw [ih hm1]
      omega

/-- For `1 ≤ a`, the Pierce chain starting at `a` hits `some 0` at step `pierceLength n a`. -/
theorem pierceChain_pierceLength {n a : ℕ} (ha : 1 ≤ a) :
    pierceChain n a (pierceLength n a) = some 0 :=
  (pierceChain_eq_some_zero_iff ha).mpr rfl

/-- For `1 ≤ a`, there is a unique step `t` at which `pierceChain n a t = some 0`. -/
theorem existsUnique_pierceChain_eq_some_zero {n a : ℕ} (ha : 1 ≤ a) :
    ∃! t : ℕ, pierceChain n a t = some 0 :=
  ⟨pierceLength n a, pierceChain_pierceLength ha, fun _ ht ↦
    (pierceChain_eq_some_zero_iff ha).mp ht⟩

/-- Before `pierceLength n a`, every term of `pierceChain n a j` is `some k` with `k > 0`. -/
theorem exists_pos_pierceChain_of_lt_pierceLength {n a j : ℕ} (hj : j < pierceLength n a) :
    ∃ k > 0, pierceChain n a j = some k := by
  induction a using Nat.strong_induction_on generalizing j with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      simp at hj
    · rw [pierceLength_of_ne_zero ha] at hj
      cases j with
      | zero => exact ⟨a, Nat.pos_of_ne_zero ha, rfl⟩
      | succ j' =>
        have hlt : n % a < a := Nat.mod_lt n (Nat.pos_of_ne_zero ha)
        obtain ⟨k, hk, hchain⟩ := ih (n % a) hlt (j := j') (by omega)
        exact ⟨k, hk, by rw [pierceChain_ne_zero_start_succ ha]; exact hchain⟩

/-- If `pierceChain n a j = some k` with `0 < k`, then `j < pierceLength n a`. -/
theorem lt_pierceLength_of_pierceChain_eq_some_pos {n a j k : ℕ} (hk : 0 < k)
    (h : pierceChain n a j = some k) : j < pierceLength n a := by
  induction j generalizing a with
  | zero =>
    simp only [pierceChain_zero, Option.some.injEq] at h
    subst h
    exact pierceLength_pos_of_pos hk
  | succ j' ih =>
    by_cases ha : a = 0
    · subst ha
      simp at h
    · rw [pierceChain_ne_zero_start_succ ha] at h
      rw [pierceLength_of_ne_zero ha]
      have hlt : j' < pierceLength n (n % a) := ih h
      omega

/-- For `1 ≤ a`, if `pierceChain n a j = some r`, then `j ≤ pierceLength n a`. -/
theorem le_pierceLength_of_pierceChain_eq_some {n a j r : ℕ} (ha : 1 ≤ a)
    (h : pierceChain n a j = some r) : j ≤ pierceLength n a := by
  induction j generalizing a with
  | zero => exact Nat.zero_le _
  | succ j' ih =>
    have ha0 : a ≠ 0 := Nat.ne_of_gt ha
    rw [pierceChain_ne_zero_start_succ ha0] at h
    rw [pierceLength_of_ne_zero ha0]
    by_cases hm : n % a = 0
    · rw [hm] at h
      cases j' with
      | zero => omega
      | succ j'' => simp at h
    · have hle : j' ≤ pierceLength n (n % a) := ih (Nat.one_le_iff_ne_zero.mpr hm) h
      omega

/-- The maximum Pierce length `P(n) = max_{1 ≤ a ≤ n} P(n, a)`. -/
def maxPierceLength (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup (pierceLength n)

/-- Definitional unfolding lemma for `maxPierceLength`. -/
theorem maxPierceLength_def (n : ℕ) :
    maxPierceLength n = (Finset.Icc 1 n).sup (pierceLength n) := by
  rfl

/-- For `1 ≤ a ≤ n`, `pierceLength n a ≤ maxPierceLength n`. -/
theorem pierceLength_le_maxPierceLength {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    pierceLength n a ≤ maxPierceLength n :=
  Finset.le_sup (f := pierceLength n) (Finset.mem_Icc.mpr ⟨ha1, han⟩)

/-- `maxPierceLength n ≤ t` if and only if `pierceLength n a ≤ t` for all `1 ≤ a ≤ n`. -/
theorem maxPierceLength_le_iff {n t : ℕ} :
    maxPierceLength n ≤ t ↔ ∀ a, 1 ≤ a → a ≤ n → pierceLength n a ≤ t := by
  rw [maxPierceLength_def, Finset.sup_le_iff]
  simp

/-- For `1 ≤ n`, `maxPierceLength n` is the greatest value of `pierceLength n` on `Set.Icc 1 n`. -/
theorem isGreatest_maxPierceLength {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (pierceLength n '' Set.Icc 1 n) (maxPierceLength n) := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n) hne (pierceLength n)
  refine ⟨⟨a, Finset.mem_Icc.mp ha, hmax.symm⟩, ?_⟩
  rintro _ ⟨b, ⟨hb1, hbn⟩, rfl⟩
  exact pierceLength_le_maxPierceLength hb1 hbn

/-- For `1 ≤ n`, `maxPierceLength n = t` if and only if `t` bounds every `pierceLength n a`
(`1 ≤ a ≤ n`) and is attained by some `a`. -/
theorem maxPierceLength_eq_iff {n t : ℕ} (hn : 1 ≤ n) :
    maxPierceLength n = t ↔
      (∀ a, 1 ≤ a → a ≤ n → pierceLength n a ≤ t) ∧
        ∃ a, 1 ≤ a ∧ a ≤ n ∧ pierceLength n a = t := by
  constructor
  · rintro rfl
    have hG := isGreatest_maxPierceLength hn
    refine ⟨fun a ha1 han ↦ pierceLength_le_maxPierceLength ha1 han, ?_⟩
    obtain ⟨a, ⟨ha1, han⟩, haeq⟩ := hG.1
    exact ⟨a, ha1, han, haeq⟩
  · rintro ⟨hle, a, ha1, han, haeq⟩
    exact le_antisymm (maxPierceLength_le_iff.mpr hle)
      (haeq ▸ pierceLength_le_maxPierceLength ha1 han)

/-- Benchmark Pierce length `P(35, 22) = 7`. -/
theorem pierceLength_thirty_five_twenty_two : pierceLength 35 22 = 7 := by
  rw [pierceLength_of_ne_zero (by norm_num)]
  rw [pierceLength_of_ne_zero (by norm_num)]
  rw [pierceLength_of_ne_zero (by norm_num)]
  rw [pierceLength_of_ne_zero (by norm_num)]
  rw [pierceLength_of_ne_zero (by norm_num)]
  rw [pierceLength_of_ne_zero (by norm_num)]
  rw [pierceLength_of_ne_zero (by norm_num)]
  simp

private lemma pierceLength_le_of_pierceChain_getD_zero {n a t : ℕ}
    (h : (pierceChain n a t).getD 0 = 0) :
    pierceLength n a ≤ t := by
  by_contra hlt
  obtain ⟨k, hk, hchain⟩ := exists_pos_pierceChain_of_lt_pierceLength (Nat.lt_of_not_le hlt)
  rw [hchain] at h
  exact Nat.ne_of_gt hk h

/-- Benchmark maximum Pierce length `P(35) = 7`. -/
theorem maxPierceLength_thirty_five : maxPierceLength 35 = 7 := by
  have hbound :
      ∀ a ∈ Finset.Icc 1 35, (pierceChain 35 a 7).getD 0 = 0 := by
    decide
  refine (maxPierceLength_eq_iff (by norm_num)).mpr ⟨?_, 22, by norm_num, by norm_num,
    pierceLength_thirty_five_twenty_two⟩
  intro a ha1 han
  exact pierceLength_le_of_pierceChain_getD_zero (hbound a (Finset.mem_Icc.mpr ⟨ha1, han⟩))

end Papers.arxiv_2508_20853
