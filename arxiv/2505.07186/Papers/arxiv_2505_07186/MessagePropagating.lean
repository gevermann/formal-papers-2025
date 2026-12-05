module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Salzberg, Hiroki Sayama, "Reflexive
   Composition of Elementary State Machines, with an Application to the Reversal of Cellular
   Automata Rule 90", arXiv:2505.07186, https://arxiv.org/abs/2505.07186. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07186.StateReporting

import Mathlib.Data.Nat.Bitwise

/-!
# Message-Propagating FSMs: M44 (Billiard Ball Dynamics) and M61 (Substitution System)

Formalizes Section 3.3 (`main.tex:293-329`) and the footnote on
`M44` transposition (`main.tex:409`).

## Main results

- `m44_unrev_involutive`: the un-reversed scan map `latticeStepUnrev m44 i` is an involution on
  `Fin n → Bool` for every `n : ℕ` and every boundary input `i : Bool`.
- `m44_step_invert_via_rev`, `m44_step_bijective`, `m44_iterate_invert_via_rev`,
  `m44_trajectory_invert_via_rev`: `M44` is reversible and is inverted at any step simply by
  flipping the lattice of states (`main.tex:299`).
- `m52_not_reverse_m44`: the state-message transpose `M52 = transpose m44` is non-injective even
  on a 2-cell lattice and does not time-reverse `M44` (`main.tex:409` footnote).
- `m61_latticeMsg_eq_true_iff`, `m61_latticeOutput_eq_true_iff`: exact long-range message
  propagation formula for `M61`.
- `m61_centered_odd_trajectory`, `m61_centered_even_trajectory`, `m61_left_boundary_binary_counter`:
  from a single centered `1` on a `(2 * r + 1)`-cell lattice with null input boundaries, the left
  boundary of `M61` generates an exact LSB-first `r`-bit binary counter (substitution/odometer
  pattern) for all `0 ≤ m < 2^r` (`main.tex:318-328`, Fig. 9).
-/

public section

namespace Papers.arxiv_2505_07186

/-! ### 1. `M44`: Reversible Billiard-Ball Dynamics (Section 3.3.1) -/

/-- Applying `latticeStepUnrev m44 i` preserves every piped message along the lattice. -/
theorem m44_latticeMsg_unrev (i : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin (n + 1)) :
    latticeMsg m44 i (latticeStepUnrev m44 i q) k = latticeMsg m44 i q k := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [latticeMsg_succ, ih, latticeStepUnrev_eq_delta, m44_phi, m44_delta]
    cases q j <;> cases latticeMsg m44 i q j.castSucc <;> rfl

/-- Applying `latticeStepUnrev m44 i` preserves the row output `latticeOutput m44 i`. -/
theorem m44_output_unrev (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeOutput m44 i (latticeStepUnrev m44 i q) = latticeOutput m44 i q :=
  m44_latticeMsg_unrev i q (Fin.last n)

/-- Core involution theorem for `M44`: for every lattice size `n` and every input `i : Bool`, the
un-reversed transition map `latticeStepUnrev m44 i` is an involution (`f (f q) = q`). -/
theorem m44_unrev_involutive (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeStepUnrev m44 i (latticeStepUnrev m44 i q) = q := by
  funext k
  simp only [latticeStepUnrev_eq_delta, m44_latticeMsg_unrev, m44_delta]
  cases q k <;> cases latticeMsg m44 i q k.castSucc <;> rfl

/-- One-step reversal of `M44` by flipping the lattice (`main.tex:299`): reversing the state vector
after a step and applying `M44` again recovers the reversed initial configuration. -/
theorem m44_step_invert_via_rev (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeStepState m44 i (latticeStepState m44 i q ∘ Fin.rev) = q ∘ Fin.rev := by
  rw [latticeStepState_comp_rev]
  funext k
  simp only [latticeStepState_eq_unrev_rev, m44_unrev_involutive, Function.comp_apply]

/-- Conjugating `latticeStepState m44 i` by lattice reversal gives its exact two-sided inverse. -/
theorem m44_rev_step_rev_step (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    (latticeStepState m44 i (latticeStepState m44 i q ∘ Fin.rev)) ∘ Fin.rev = q := by
  rw [m44_step_invert_via_rev]
  funext k
  simp

/-- `M44` defines a bijection on the `n`-cell state space for every input `i : Bool`
(`main.tex:299`). -/
theorem m44_step_bijective (i : Bool) (n : ℕ) :
    Function.Bijective (latticeStepState m44 i (n := n)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ (latticeStepState m44 i (q ∘ Fin.rev)) ∘ Fin.rev, ?_, ?_⟩
  · intro q
    exact m44_rev_step_rev_step i q
  · intro q
    have h := m44_step_invert_via_rev i (q ∘ Fin.rev)
    have hcomp : (q ∘ Fin.rev) ∘ Fin.rev = q := by funext k; simp
    rw [hcomp] at h
    have h2 : latticeStepState m44 i (latticeStepState m44 i (q ∘ Fin.rev) ∘ Fin.rev) = q := by
      simpa [hcomp] using m44_step_invert_via_rev i (q ∘ Fin.rev)
    exact h2

/-- Multi-step trajectory reversal of `M44` (`main.tex:299`): under any input stream `inputs`,
flipping the lattice at any step `t` and feeding the reversed input stream
`s ↦ inputs (t - 1 - s)` retraces the entire trajectory in reverse (`state (t - k) ∘ Fin.rev` for
every `k ≤ t`). -/
theorem m44_trajectory_invert_via_rev {n : ℕ} (q₀ : Fin n → Bool) (inputs : ℕ → Bool)
    (t k : ℕ) (hk : k ≤ t) :
    trajectory m44 (trajectory m44 q₀ inputs t ∘ Fin.rev) (fun s ↦ inputs (t - 1 - s)) k =
      trajectory m44 q₀ inputs (t - k) ∘ Fin.rev := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk' : k ≤ t := Nat.le_of_succ_le hk
    have hsub : t - k = (t - (k + 1)) + 1 := by omega
    have hidx : t - 1 - k = t - (k + 1) := by omega
    rw [trajectory_succ, ih hk', hsub, hidx, trajectory_succ]
    exact m44_step_invert_via_rev (inputs (t - (k + 1)))
      (trajectory m44 q₀ inputs (t - (k + 1)))

/-- Constant-input trajectory reversal of `M44` (`main.tex:299`): under constant input `i` (in
particular null boundary input `i = false`), flipping the lattice at step `t` and evolving `t` more
steps recovers the flipped initial configuration `q₀ ∘ Fin.rev` (so flipping back recovers `q₀`). -/
theorem m44_iterate_invert_via_rev (i : Bool) {n : ℕ} (q₀ : Fin n → Bool) (t : ℕ) :
    (latticeStepState m44 i)^[t] (((latticeStepState m44 i)^[t] q₀) ∘ Fin.rev) ∘ Fin.rev = q₀ := by
  have htraj : ∀ (q : Fin n → Bool) (s : ℕ),
      trajectory m44 q (fun _ ↦ i) s = (latticeStepState m44 i)^[s] q := by
    intro q s
    induction s with
    | zero => rfl
    | succ s ih => rw [trajectory_succ, ih, Function.iterate_succ_apply']
  have h := m44_trajectory_invert_via_rev q₀ (fun _ ↦ i) t t le_rfl
  rw [Nat.sub_self, trajectory_zero, htraj, htraj] at h
  rw [h]
  funext k
  simp

/-- Non-reversibility under state-message transposition (`main.tex:409` footnote): unlike `M45` and
`M54`, the transpose `M52 = transpose m44` does not time-reverse `M44` — in fact `M52` is not even
injective on a 2-cell lattice under null input (both `(0, 0)` and `(0, 1)` map to `(0, 0)`). -/
theorem m52_not_reverse_m44 :
    transpose m44 = m52 ∧
    ¬ Function.Injective (latticeStepState m52 false (n := 2)) ∧
    latticeStepState m52 false (latticeStepState m44 false ![false, true]) ≠ ![false, true] := by
  refine ⟨transpose_m44_eq_m52, ?_, by decide⟩
  intro hinj
  have heq : latticeStepState m52 false ![false, false] =
      latticeStepState m52 false ![false, true] := by decide
  have hne : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by decide
  exact hne (hinj heq)

/-! ### 2. `M61`: Long-Range Propagation and Boundary Binary-Counter Dynamics (Section 3.3.2) -/

/-- Exact message-propagation formula for `M61`: message `k` is `true` iff the boundary input is
`true` or some cell strictly to the left of `k` holds `true`. -/
theorem m61_latticeMsg_eq_true_iff (i : Bool) {n : ℕ} (q : Fin n → Bool) (k : Fin (n + 1)) :
    latticeMsg m61 i q k = true ↔ i = true ∨ ∃ j : Fin n, j.val < k.val ∧ q j = true := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    rw [latticeMsg_succ, m61_phi, Bool.or_eq_true, ih]
    constructor
    · rintro (hq | hi | ⟨j', hj', hqj'⟩)
      · exact Or.inr ⟨j, by simp, hq⟩
      · exact Or.inl hi
      · exact Or.inr ⟨j', by simp at hj' ⊢; omega, hqj'⟩
    · rintro (hi | ⟨j', hj', hqj'⟩)
      · exact Or.inr (Or.inl hi)
      · by_cases hEq : j' = j
        · subst hEq
          exact Or.inl hqj'
        · refine Or.inr (Or.inr ⟨j', ?_, hqj'⟩)
          have hne : j'.val ≠ j.val := fun hv ↦ hEq (Fin.ext hv)
          simp at hj' ⊢
          omega

/-- Row output of `M61` is `true` iff the boundary input is `true` or some cell holds `true`. -/
theorem m61_latticeOutput_eq_true_iff (i : Bool) {n : ℕ} (q : Fin n → Bool) :
    latticeOutput m61 i q = true ↔ i = true ∨ ∃ j : Fin n, q j = true := by
  rw [latticeOutput_eq_last_msg, m61_latticeMsg_eq_true_iff]
  simp only [Fin.val_last]
  constructor
  · rintro (hi | ⟨j, _, hq⟩)
    · exact Or.inl hi
    · exact Or.inr ⟨j, hq⟩
  · rintro (hi | ⟨j, hq⟩)
    · exact Or.inl hi
    · exact Or.inr ⟨j, j.isLt, hq⟩

/-- Algebraic state configuration of `M61` at odd step `2 * m + 1` on a `(2 * r + 1)`-cell
lattice started from a centered `1` (visually `L(m) · [1] · ¬L(m)^rev`). -/
@[expose] def m61OddConfig (r m : ℕ) (k : Fin (2 * r + 1)) : Bool :=
  if k.val < r then
    !(Nat.testBit m k.val)
  else if k.val = r then
    true
  else
    Nat.testBit m (2 * r - k.val)

/-- Algebraic state configuration of `M61` at even step `2 * m + 2` on a `(2 * r + 1)`-cell
lattice started from a centered `1`. -/
@[expose] def m61EvenConfig (r m : ℕ) (k : Fin (2 * r + 1)) : Bool :=
  if k.val < r then
    !(Nat.testBit m k.val)
  else if k.val = r then
    false
  else
    Nat.testBit (m + 1) (2 * r - k.val)

private theorem exists_testBit_false_of_lt_two_pow_sub_one {r m : ℕ} (hm : m + 1 < 2 ^ r) :
    ∃ j < r, Nat.testBit m j = false := by
  by_contra h
  push Not at h
  have hall : ∀ j < r, Nat.testBit m j = true := by
    intro j hj
    cases hb : Nat.testBit m j
    · exact absurd hb (h j hj)
    · rfl
  have hge : ∀ r m, (∀ j < r, Nat.testBit m j = true) → 2 ^ r - 1 ≤ m := by
    intro r
    induction r with
    | zero => intro _ _; simp
    | succ r ih =>
      intro m hm_all
      have h0 : Nat.testBit m 0 = true := hm_all 0 (Nat.zero_lt_succ r)
      have hmod : m % 2 = 1 := by simpa [Nat.testBit_zero] using h0
      have hdiv : ∀ j < r, Nat.testBit (m / 2) j = true := by
        intro j hj
        have hsucc := hm_all (j + 1) (Nat.succ_lt_succ hj)
        rwa [Nat.testBit_succ] at hsucc
      have ih' := ih (m / 2) hdiv
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
  have hbound := hge r m hall
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega

private theorem testBit_succ_eq_xor_exists_false (m j : ℕ) :
    Nat.testBit (m + 1) j =
      xor (!(Nat.testBit m j)) (decide (∃ i < j, Nat.testBit m i = false)) := by
  induction j generalizing m with
  | zero =>
    simp only [Nat.testBit_zero, Nat.not_lt_zero, false_and, exists_false, decide_false,
      Bool.xor_false]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]
  | succ j ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    by_cases hm0 : m % 2 = 0
    · have h0 : Nat.testBit m 0 = false := by
        simp [Nat.testBit_zero, hm0]
      have hex : ∃ i < j + 1, Nat.testBit m i = false := ⟨0, Nat.zero_lt_succ j, h0⟩
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      rw [hdiv, decide_eq_true hex, Bool.xor_true, Bool.not_not]
    · have hm1 : m % 2 = 1 := by omega
      have h0 : Nat.testBit m 0 = true := by
        simp [Nat.testBit_zero, hm1]
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      have hiff : (∃ i < j + 1, Nat.testBit m i = false) ↔
          (∃ i < j, Nat.testBit (m / 2) i = false) := by
        constructor
        · rintro ⟨i, hi, hbit⟩
          cases i with
          | zero => rw [h0] at hbit; exact absurd hbit.symm Bool.false_ne_true
          | succ i =>
            exact ⟨i, Nat.lt_of_succ_lt_succ hi, by rwa [← Nat.testBit_succ]⟩
        · rintro ⟨i, hi, hbit⟩
          exact ⟨i + 1, Nat.succ_lt_succ hi, by rwa [Nat.testBit_succ]⟩
      rw [hdiv, ih (m / 2), decide_eq_decide.mpr hiff]

private theorem m61_step_prefix_eq {r m : ℕ} (hm : m + 1 < 2 ^ r)
    (q : Fin (2 * r + 1) → Bool)
    (hpref : ∀ k : Fin (2 * r + 1), k.val < r → q k = !(Nat.testBit m k.val)) :
    (∀ k : Fin (2 * r + 1), k.val < r →
      latticeStepUnrev m61 false q k = Nat.testBit (m + 1) k.val) ∧
    (∀ k : Fin (2 * r + 1), r ≤ k.val →
      latticeMsg m61 false q k.castSucc = true) := by
  constructor
  · intro k hk
    rw [latticeStepUnrev_eq_delta, m61_delta, hpref k hk]
    have hmsg : latticeMsg m61 false q k.castSucc =
        decide (∃ i < k.val, Nat.testBit m i = false) := by
      apply Bool.eq_iff_iff.mpr
      rw [m61_latticeMsg_eq_true_iff, decide_eq_true_eq]
      simp only [Bool.false_eq_true, false_or, Fin.val_castSucc]
      constructor
      · rintro ⟨j, hj, hqj⟩
        have hjr : j.val < r := Nat.lt_trans hj hk
        rw [hpref j hjr, Bool.not_eq_true'] at hqj
        exact ⟨j.val, hj, hqj⟩
      · rintro ⟨i, hi, hbit⟩
        have hir : i < 2 * r + 1 := by omega
        refine ⟨⟨i, hir⟩, hi, ?_⟩
        rw [hpref ⟨i, hir⟩ (Nat.lt_trans hi hk), hbit]
        rfl
    rw [hmsg, ← testBit_succ_eq_xor_exists_false]
  · intro k hk
    rw [m61_latticeMsg_eq_true_iff]
    right
    rcases exists_testBit_false_of_lt_two_pow_sub_one hm with ⟨i, hir, hbit⟩
    refine ⟨⟨i, by omega⟩, by simp; omega, ?_⟩
    rw [hpref ⟨i, by omega⟩ hir, hbit]
    rfl

private theorem m61_step_odd_to_even {r m : ℕ} (hm : m + 1 < 2 ^ r) :
    latticeStepState m61 false (m61OddConfig r m) = m61EvenConfig r m := by
  have hpref : ∀ k : Fin (2 * r + 1), k.val < r →
      m61OddConfig r m k = !(Nat.testBit m k.val) := by
    intro k hk; simp [m61OddConfig, hk]
  rcases m61_step_prefix_eq hm (m61OddConfig r m) hpref with ⟨hleft, hmsg⟩
  funext k
  rw [latticeStepState_eq_unrev_rev]
  by_cases hk1 : k.val < r
  · have hrev_gt : r < k.rev.val := by simp [Fin.val_rev]; omega
    have hrev_ge : r ≤ k.rev.val := Nat.le_of_lt hrev_gt
    have hrev_not_lt : ¬ k.rev.val < r := by omega
    have hrev_ne : k.rev.val ≠ r := by omega
    have h2r : 2 * r - k.rev.val = k.val := by simp [Fin.val_rev]; omega
    simp only [m61EvenConfig, hk1, ↓reduceIte, latticeStepUnrev_eq_delta, m61_delta,
      hmsg k.rev hrev_ge, m61OddConfig, hrev_not_lt, hrev_ne, h2r, Bool.xor_true]
  · by_cases hk2 : k.val = r
    · have hrev_eq : k.rev.val = r := by simp [Fin.val_rev]; omega
      simp only [m61EvenConfig, hk2, lt_irrefl, ↓reduceIte, latticeStepUnrev_eq_delta, m61_delta,
        hmsg k.rev (le_of_eq hrev_eq.symm), m61OddConfig, hrev_eq, Bool.xor_true, Bool.not_true]
    · have hrev_lt : k.rev.val < r := by simp [Fin.val_rev]; omega
      have hrev_val : k.rev.val = 2 * r - k.val := by simp [Fin.val_rev]
      simp only [m61EvenConfig, hk1, hk2, ↓reduceIte]
      rw [hleft k.rev hrev_lt, hrev_val]

private theorem m61_step_even_to_odd {r m : ℕ} (hm : m + 1 < 2 ^ r) :
    latticeStepState m61 false (m61EvenConfig r m) = m61OddConfig r (m + 1) := by
  have hpref : ∀ k : Fin (2 * r + 1), k.val < r →
      m61EvenConfig r m k = !(Nat.testBit m k.val) := by
    intro k hk; simp [m61EvenConfig, hk]
  rcases m61_step_prefix_eq hm (m61EvenConfig r m) hpref with ⟨hleft, hmsg⟩
  funext k
  rw [latticeStepState_eq_unrev_rev]
  by_cases hk1 : k.val < r
  · have hrev_gt : r < k.rev.val := by simp [Fin.val_rev]; omega
    have hrev_ge : r ≤ k.rev.val := Nat.le_of_lt hrev_gt
    have hrev_not_lt : ¬ k.rev.val < r := by omega
    have hrev_ne : k.rev.val ≠ r := by omega
    have h2r : 2 * r - k.rev.val = k.val := by simp [Fin.val_rev]; omega
    simp only [m61OddConfig, hk1, ↓reduceIte, latticeStepUnrev_eq_delta, m61_delta,
      hmsg k.rev hrev_ge, m61EvenConfig, hrev_not_lt, hrev_ne, h2r, Bool.xor_true]
  · by_cases hk2 : k.val = r
    · have hrev_eq : k.rev.val = r := by simp [Fin.val_rev]; omega
      simp only [m61OddConfig, hk2, lt_irrefl, ↓reduceIte, latticeStepUnrev_eq_delta, m61_delta,
        hmsg k.rev (le_of_eq hrev_eq.symm), m61EvenConfig, hrev_eq, Bool.xor_true, Bool.not_false]
    · have hrev_lt : k.rev.val < r := by simp [Fin.val_rev]; omega
      have hrev_val : k.rev.val = 2 * r - k.val := by simp [Fin.val_rev]
      simp only [m61OddConfig, hk1, hk2, ↓reduceIte]
      rw [hleft k.rev hrev_lt, hrev_val]

private theorem m61_step_initial (r : ℕ) :
    latticeStepState m61 false (singleOne (⟨r, by omega⟩ : Fin (2 * r + 1))) =
      m61OddConfig r 0 := by
  funext k
  rw [latticeStepState_eq_unrev_rev, latticeStepUnrev_eq_delta, m61_delta]
  have hmsg : latticeMsg m61 false (singleOne (⟨r, by omega⟩ : Fin (2 * r + 1))) k.rev.castSucc =
      decide (r < k.rev.val) := by
    apply Bool.eq_iff_iff.mpr
    rw [m61_latticeMsg_eq_true_iff, decide_eq_true_eq]
    simp only [Bool.false_eq_true, false_or, Fin.val_castSucc, singleOne_eq_true_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hr
      exact ⟨⟨r, by omega⟩, hr, rfl⟩
  rw [hmsg]
  by_cases hk1 : k.val < r
  · have hrev_gt : r < k.rev.val := by simp [Fin.val_rev]; omega
    have hrev_ne : k.rev ≠ ⟨r, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_rev] at hv
      omega
    rw [decide_eq_true hrev_gt]
    simp [m61OddConfig, hk1, singleOne_of_ne hrev_ne]
  · by_cases hk2 : k.val = r
    · have hrev_eq : k.rev = ⟨r, by omega⟩ := by ext; simp [Fin.val_rev]; omega
      have hrev_not_gt : ¬ r < k.rev.val := by rw [hrev_eq]; simp
      rw [decide_eq_false hrev_not_gt]
      simp [m61OddConfig, hk2, hrev_eq]
    · have hrev_lt : k.rev.val < r := by simp [Fin.val_rev]; omega
      have hrev_not_gt : ¬ r < k.rev.val := by omega
      have hrev_ne : k.rev ≠ ⟨r, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_rev] at hv
        omega
      rw [decide_eq_false hrev_not_gt]
      simp [m61OddConfig, hk1, hk2, singleOne_of_ne hrev_ne]

/-- Exact odd-step trajectory of `M61` from a single centered `1` on a `(2 * r + 1)`-cell lattice
with null input boundaries (`main.tex:318-328`, Fig. 9): at every odd step `2 * m + 1` with
`m < 2^r`, the lattice equals `m61OddConfig r m`. -/
theorem m61_centered_odd_trajectory (r m : ℕ) (hm : m < 2 ^ r) :
    trajectory m61 (singleOne (⟨r, by omega⟩ : Fin (2 * r + 1))) (fun _ ↦ false) (2 * m + 1) =
      m61OddConfig r m := by
  induction m with
  | zero =>
    simpa [trajectory_succ, trajectory_zero] using m61_step_initial r
  | succ m ih =>
    have hm' : m + 1 < 2 ^ r := hm
    have hm0 : m < 2 ^ r := Nat.lt_of_succ_lt hm
    have hstep : 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 := by omega
    rw [hstep, trajectory_succ, trajectory_succ, ih hm0, m61_step_odd_to_even hm',
      m61_step_even_to_odd hm']

/-- Exact even-step trajectory of `M61` from a single centered `1` on a `(2 * r + 1)`-cell lattice
with null input boundaries (`main.tex:318-328`, Fig. 9). -/
theorem m61_centered_even_trajectory (r m : ℕ) (hm : m + 1 < 2 ^ r) :
    trajectory m61 (singleOne (⟨r, by omega⟩ : Fin (2 * r + 1))) (fun _ ↦ false) (2 * m + 2) =
      m61EvenConfig r m := by
  have hstep : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  rw [hstep, trajectory_succ, m61_centered_odd_trajectory r m (Nat.lt_of_succ_lt hm)]
  exact m61_step_odd_to_even hm

/-- Exact binary-counter boundary pattern of `M61` (`main.tex:320`, Fig. 9): on odd steps
`2 * m + 1` (`m < 2^r`), the visual left boundary `0 ≤ k < r` displays the LSB-first binary
representation of `m`, while the right boundary displays its reversed bitwise complement. -/
theorem m61_left_boundary_binary_counter (r m : ℕ) (hm : m < 2 ^ r)
    (k : Fin (2 * r + 1)) (hk : k.val < r) :
    visualRow (2 * m + 1)
      (trajectory m61 (singleOne (⟨r, by omega⟩ : Fin (2 * r + 1))) (fun _ ↦ false) (2 * m + 1)) k =
      Nat.testBit m k.val := by
  have hodd : ¬ Even (2 * m + 1) := by
    rw [Nat.even_add_one]
    exact not_not.mpr (even_two_mul m)
  rw [visualRow_of_not_even hodd, Function.comp_apply, m61_centered_odd_trajectory r m hm]
  have hrev_gt : r < k.rev.val := by simp [Fin.val_rev]; omega
  have hrev_not_lt : ¬ k.rev.val < r := by omega
  have hrev_ne : k.rev.val ≠ r := by omega
  have h2r : 2 * r - k.rev.val = k.val := by simp [Fin.val_rev]; omega
  simp only [m61OddConfig, hrev_not_lt, hrev_ne, ↓reduceIte, h2r]

end Papers.arxiv_2505_07186
