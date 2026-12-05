module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Wolnik, Anna Nenca, Pedro Paulo
   Balbi, Bernard De Baets, "Cellular automata can really solve the parity problem",
   arXiv:2501.08684, https://arxiv.org/abs/2501.08684. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08684.Defs
public import Papers.arxiv_2501_08684.ParityAndFixedPoints

/-!
# Ordered Blocks, Constant-Switch Configurations, and Non-Persistence

This module develops the Section 4 theory of constant-switch configurations `ConstantSwitches`
(`X_s`) and ordered blocks (`IsOrderedBlock`, `IsMaximalOrderedBlock`) under the corrected BFO
rule `bfoRule`, formulated cleanly via the absence of forbidden AT domains (`NoForbiddenPatterns`,
`AlwaysNoForbidden`) so that it composes directly with switch-monotonicity results.

## Main declarations

* `Papers.arxiv_2501_08684.ConstantSwitches`: configurations whose switch count remains constant
  along the entire `bfoRule` orbit.
* `Papers.arxiv_2501_08684.IsOrderedBlock`, `Papers.arxiv_2501_08684.IsMaximalOrderedBlock`:
  ordered blocks and maximal ordered blocks on `ZMod n`.
* `Papers.arxiv_2501_08684.orderedBlock_length_le`,
  `Papers.arxiv_2501_08684.orderedBlock_length_le_of_odd`,
  `Papers.arxiv_2501_08684.exists_maximalOrderedBlock_of_isOrderedBlock`: upper bound on the
  length of an ordered block in an odd-length grid and existence of maximal ordered blocks.
* `Papers.arxiv_2501_08684.NoForbiddenPatterns`,
  `Papers.arxiv_2501_08684.AlwaysNoForbidden`: configurations avoiding forbidden AT domains.
* `Papers.arxiv_2501_08684.orderedBlock_step`: one-step persistence and extension of ordered
  blocks when no forbidden patterns occur.
* `Papers.arxiv_2501_08684.no_010101_of_noForbidden`: non-occurrence of `010101` on odd-length
  grids without forbidden patterns.
* `Papers.arxiv_2501_08684.no_001100_of_noForbidden`,
  `Papers.arxiv_2501_08684.maximalOrderedBlock_not_end_0011`: exclusion of `001100` and
  `0011`-endings of maximal ordered blocks.
* `Papers.arxiv_2501_08684.maximalOrderedBlock_not_end_11_step`: a maximal ordered block ending
  with `11` produces a strictly longer ordered block after one step.
* `Papers.arxiv_2501_08684.no_orderedBlock_of_alwaysNoForbidden`: absence of ordered blocks on
  odd-length grids always avoiding forbidden patterns.
* `Papers.arxiv_2501_08684.no_forbidden_box_domains_of_alwaysNoForbidden`: absence of the box
  and mixed AT domains `D₅,₆ᵇ`, `D₉,₁₀ᵇ`, `D₉,₁₀ʳᵇ`, `D₉,₁₁`, and `D₉,₁₂ᵇ`.

## Source correspondence

Corresponds to Section 4 of
`cellular_automata_can_really_solve_the_parity_problem_ver2.tex` (`arXiv:2501.08684`):

* Constant-switch set `X_s`: `ConstantSwitches`.
* Definition `\label{def:OB}`: `IsOrderedBlock`, `IsMaximalOrderedBlock`.
* Lemma `\label{lem:OB}`: `orderedBlock_length_le`, `orderedBlock_length_le_of_odd`.
* Proposition `\label{thm:5-12}` (ordered block persistence part): `orderedBlock_step`.
* Lemma `\label{lem:alter}`: `no_010101_of_noForbidden`.
* Lemma `\label{lem:D56}`: `no_001100_of_noForbidden`,
  `maximalOrderedBlock_not_end_0011`.
* Lemma `\label{lem:longer}`: `maximalOrderedBlock_not_end_11_step`.
* Proposition `\label{lem:snakes}`: `no_orderedBlock_of_alwaysNoForbidden`.
* Corollary `\label{cor:snakes}`: `no_forbidden_box_domains_of_alwaysNoForbidden`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_08684

/-! ### Constant-switch configurations -/

section ConstantSwitches

/-- A configuration `x` has constant switches (`x ∈ X_s`) if `switchCount ((bfoRule)^[t] x)` equals
`switchCount x` for every time step `t`. -/
def ConstantSwitches {n : ℕ} [NeZero n] (x : Config n) : Prop :=
  ∀ t : ℕ, switchCount ((bfoRule)^[t] x) = switchCount x

/-- Definitional expansion of `ConstantSwitches`. -/
theorem constantSwitches_def {n : ℕ} [NeZero n] (x : Config n) :
    ConstantSwitches x ↔ ∀ t : ℕ, switchCount ((bfoRule)^[t] x) = switchCount x := Iff.rfl

/-- Constant switch count is preserved under `bfoRule`. -/
theorem constantSwitches_bfoRule {n : ℕ} [NeZero n] {x : Config n}
    (hx : ConstantSwitches x) : ConstantSwitches (bfoRule x) := by
  intro t; have ht := hx (t + 1); have h1 := hx 1
  rw [Function.iterate_succ_apply] at ht; rw [Function.iterate_one] at h1; rw [ht, h1]

/-- Constant switch count is preserved under every iterate of `bfoRule`. -/
theorem constantSwitches_bfoRule_iterate {n : ℕ} [NeZero n] (t : ℕ) {x : Config n}
    (hx : ConstantSwitches x) : ConstantSwitches ((bfoRule)^[t] x) := by
  intro k; rw [← Function.iterate_add_apply, hx (k + t), hx t]

/-- Every homogeneous configuration has constant switches. -/
theorem constantSwitches_constConfig {n : ℕ} [NeZero n] (b : Bool) :
    ConstantSwitches (constConfig n b) := by
  intro t
  have hfix : bfoRule (constConfig n b) = constConfig n b := by
    funext i; rw [bfoRule_eq_iff, bfoFlip_def]
    simp only [at1_cyclicWindow, at2_cyclicWindow, at3_cyclicWindow, at4_cyclicWindow,
      at5_cyclicWindow, at6_cyclicWindow, at7_cyclicWindow, at8_cyclicWindow,
      at9_cyclicWindow, at10_cyclicWindow, at11_cyclicWindow, at12_cyclicWindow,
      constConfig_apply]; cases b <;> rfl
  have hit : (bfoRule)^[t] (constConfig n b) = constConfig n b := by
    induction t with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hit]

end ConstantSwitches

/-! ### Ordered blocks and length bound -/

section OrderedBlocks

/-- `x_i x_{i+1} … x_{i+2k+1}` (of length `2k + 2`) is an ordered block in `x` if `k ≥ 1`, every
two-symbol block at even offset `m ≤ k` lies in `{00, 01, 11}`, the block begins with `01` and
does not end with `01`, and if it ends with `11` then `x_{i+2k+2} = 0`. -/
def IsOrderedBlock {n : ℕ} (x : Config n) (i : ZMod n) (k : ℕ) : Prop :=
  1 ≤ k ∧
    (∀ m ≤ k, ¬ (x (i + (2 * m : ℕ)) = true ∧ x (i + (2 * m + 1 : ℕ)) = false)) ∧
    (x i = false ∧ x (i + 1) = true) ∧
    ¬ (x (i + (2 * k : ℕ)) = false ∧ x (i + (2 * k + 1 : ℕ)) = true) ∧
    ((x (i + (2 * k : ℕ)) = true ∧ x (i + (2 * k + 1 : ℕ)) = true) →
      x (i + (2 * k + 2 : ℕ)) = false)

/-- Definitional expansion of `IsOrderedBlock`. -/
theorem isOrderedBlock_def {n : ℕ} (x : Config n) (i : ZMod n) (k : ℕ) :
    IsOrderedBlock x i k ↔
      1 ≤ k ∧
        (∀ m ≤ k, ¬ (x (i + (2 * m : ℕ)) = true ∧ x (i + (2 * m + 1 : ℕ)) = false)) ∧
        (x i = false ∧ x (i + 1) = true) ∧
        ¬ (x (i + (2 * k : ℕ)) = false ∧ x (i + (2 * k + 1 : ℕ)) = true) ∧
        ((x (i + (2 * k : ℕ)) = true ∧ x (i + (2 * k + 1 : ℕ)) = true) →
          x (i + (2 * k + 2 : ℕ)) = false) := Iff.rfl

/-- An ordered block `x_i … x_{i+2k+1}` is maximal if it is not a proper contiguous sub-block of
another ordered block `x_{i'} … x_{i'+2k'+1}` (`k < k'`). -/
def IsMaximalOrderedBlock {n : ℕ} (x : Config n) (i : ZMod n) (k : ℕ) : Prop :=
  IsOrderedBlock x i k ∧
    ¬ ∃ (i' : ZMod n) (k' : ℕ) (d : ℕ),
      IsOrderedBlock x i' k' ∧ k < k' ∧
        d + (2 * k + 2) ≤ 2 * k' + 2 ∧ i = i' + (d : ZMod n)

/-- Definitional expansion of `IsMaximalOrderedBlock`. -/
theorem isMaximalOrderedBlock_def {n : ℕ} (x : Config n) (i : ZMod n) (k : ℕ) :
    IsMaximalOrderedBlock x i k ↔
      IsOrderedBlock x i k ∧
        ¬ ∃ (i' : ZMod n) (k' : ℕ) (d : ℕ),
          IsOrderedBlock x i' k' ∧ k < k' ∧
            d + (2 * k + 2) ≤ 2 * k' + 2 ∧ i = i' + (d : ZMod n) := Iff.rfl

/-- A maximal ordered block cannot be extended by one two-symbol block on the right. -/
theorem isMaximalOrderedBlock_not_succ_right {n : ℕ} {x : Config n} {i : ZMod n} {k : ℕ}
    (h : IsMaximalOrderedBlock x i k) : ¬ IsOrderedBlock x i (k + 1) := by
  intro hsucc
  apply h.2
  refine ⟨i, k + 1, 0, hsucc, Nat.lt_succ_self k, by omega, by simp⟩

/-- A maximal ordered block cannot be extended by one two-symbol block on the left. -/
theorem isMaximalOrderedBlock_not_succ_left {n : ℕ} {x : Config n} {i : ZMod n} {k : ℕ}
    (h : IsMaximalOrderedBlock x i k) : ¬ IsOrderedBlock x (i - 2) (k + 1) := by
  intro hsucc
  apply h.2
  refine ⟨i - 2, k + 1, 2, hsucc, Nat.lt_succ_self k, by omega, ?_⟩
  push_cast
  ring

/-- On an odd-length cyclic grid of length `2m + 1`, every ordered block has length `2k + 2` at
most `2(m + 1)`. -/
theorem orderedBlock_length_le {m : ℕ} (x : Config (2 * m + 1))
    (i : ZMod (2 * m + 1)) (k : ℕ) (h : IsOrderedBlock x i k) :
    2 * k + 2 ≤ 2 * (m + 1) := by
  classical
  rcases h with ⟨_, hc1, ⟨hi0, hi1⟩, _, hc3⟩; by_contra hbig
  rcases Nat.eq_zero_or_pos m with rfl | _
  · have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    simp only [Nat.mul_zero, h1, add_zero] at hi1; rw [hi0] at hi1; cases hi1
  · have hwrap : ∀ s : ℕ, (i + ((2 * m + 1 + s : ℕ) : ZMod (2 * m + 1))) = i + (s : ℕ) := by
      intro s; rw [Nat.cast_add, ZMod.natCast_self, zero_add]
    have hx2m : x (i + (2 * m : ℕ)) = false := by
      have hnot := hc1 m (by omega)
      rw [show i + (2 * m + 1 : ℕ) = i by rw [ZMod.natCast_self, add_zero], hi0] at hnot
      cases hval : x (i + (2 * m : ℕ)) with
      | false => rfl | true => exact absurd ⟨hval, rfl⟩ hnot
    let S : Finset ℕ := (Finset.Icc 2 (2 * m)).filter fun r ↦ x (i + (r : ℕ)) = false
    have hS : S.Nonempty :=
      ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hx2m⟩⟩
    let r := S.min' hS; have hr_mem := Finset.min'_mem S hS
    have hr_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
    have hr_false : x (i + (r : ℕ)) = false := (Finset.mem_filter.mp hr_mem).2
    have hprev_true : ∀ s : ℕ, 1 ≤ s → s < r → x (i + (s : ℕ)) = true := by
      intro s hs1 hsr
      rcases Nat.eq_or_lt_of_le hs1 with rfl | _
      · simpa using hi1
      · by_contra hnot
        have hs_mem : s ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Bool.eq_false_iff.mpr hnot⟩
        exact absurd (Finset.min'_le S s hs_mem) (by omega)
    rcases Nat.even_or_odd r with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj_eq : r = 2 * j := by omega
      by_cases hjk : m + j ≤ k
      · have hnot := hc1 (m + j) hjk
        rw [show i + (2 * (m + j) : ℕ) = i + (2 * j - 1 : ℕ) by
              rw [show 2 * (m + j) = (2 * m + 1) + (2 * j - 1) by omega, hwrap],
          show i + (2 * (m + j) + 1 : ℕ) = i + (r : ℕ) by
              rw [show 2 * (m + j) + 1 = (2 * m + 1) + r by omega, hwrap],
          hprev_true (2 * j - 1) (by omega) (by omega), hr_false] at hnot
        exact hnot ⟨rfl, rfl⟩
      · have h1 : x (i + (2 * k : ℕ)) = true := by
          rw [show i + (2 * k : ℕ) = i + (2 * (k - m) - 1 : ℕ) by
            rw [show 2 * k = (2 * m + 1) + (2 * (k - m) - 1) by omega, hwrap]]
          exact hprev_true (2 * (k - m) - 1) (by omega) (by omega)
        have h2 : x (i + (2 * k + 1 : ℕ)) = true := by
          rw [show i + (2 * k + 1 : ℕ) = i + (2 * (k - m) : ℕ) by
            rw [show 2 * k + 1 = (2 * m + 1) + 2 * (k - m) by omega, hwrap]]
          exact hprev_true (2 * (k - m)) (by omega) (by omega)
        have h3 : x (i + (2 * k + 2 : ℕ)) = true := by
          rw [show i + (2 * k + 2 : ℕ) = i + (2 * (k - m) + 1 : ℕ) by
            rw [show 2 * k + 2 = (2 * m + 1) + (2 * (k - m) + 1) by omega, hwrap]]
          exact hprev_true (2 * (k - m) + 1) (by omega) (by omega)
        have hfalse := hc3 ⟨h1, h2⟩; rw [h3] at hfalse; cases hfalse
    · have hnot := hc1 j (by omega)
      rw [hprev_true (2 * j) (by omega) (by omega), ← hj, hr_false] at hnot; exact hnot ⟨rfl, rfl⟩

/-- Odd-length formulation of the ordered block length upper bound `2k + 2 ≤ n + 1`. -/
theorem orderedBlock_length_le_of_odd {n : ℕ} (hn : Odd n) (x : Config n) (i : ZMod n)
    (k : ℕ) (h : IsOrderedBlock x i k) : 2 * k + 2 ≤ n + 1 := by
  rcases hn with ⟨m, rfl⟩; have := orderedBlock_length_le x i k h; omega

/-- Every ordered block in an odd-length configuration is contained in a maximal ordered block. -/
theorem exists_maximalOrderedBlock_of_isOrderedBlock {n : ℕ} (hn : Odd n) {x : Config n}
    {i : ZMod n} {k : ℕ} (h : IsOrderedBlock x i k) :
    ∃ (i' : ZMod n) (k' : ℕ) (d : ℕ),
      IsMaximalOrderedBlock x i' k' ∧ k ≤ k' ∧
        d + (2 * k + 2) ≤ 2 * k' + 2 ∧ i = i' + (d : ZMod n) := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k' ↦
    ∃ (i' : ZMod n) (d : ℕ),
      IsOrderedBlock x i' k' ∧ k ≤ k' ∧ d + (2 * k + 2) ≤ 2 * k' + 2 ∧ i = i' + (d : ZMod n)
  have hk_le := orderedBlock_length_le_of_odd hn x i k h
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), i, 0, h, le_rfl, by omega, by simp⟩⟩
  let k' := S.max' hS
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with ⟨i', d, hi'k', hkk', hd, hid⟩
  refine ⟨i', k', d, ⟨hi'k', ?_⟩, hkk', hd, hid⟩
  rintro ⟨i'', k'', d', hi''k'', hk'k'', hd', hi'd'⟩
  have hk''_le := orderedBlock_length_le_of_odd hn x i'' k'' hi''k''
  have hk''_mem : k'' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i'',
    d' + d, hi''k'', by omega, by omega, by rw [hid, hi'd', Nat.cast_add, add_assoc]⟩
  exact absurd (Finset.le_max' S k'' hk''_mem) (by omega)

end OrderedBlocks

/-! ### Forbidden patterns and ordered block persistence -/

section ForbiddenPatterns

/-- A configuration `x` satisfies `NoForbiddenPatterns` if it avoids `D₅,₆ʳ`, `D₇,₈`, `D₉,₁₀ʳ`,
`D₉,₁₂ʳ`, and merging transitions of `T₁,₂` and `T₃,₄`. -/
def NoForbiddenPatterns {n : ℕ} (x : Config n) : Prop :=
  (∀ p : ZMod n, ¬ HasD56r x p) ∧
    (∀ p : ZMod n, ¬ HasD78 x p) ∧
    (∀ p : ZMod n, ¬ HasD910r x p) ∧
    (∀ p : ZMod n, ¬ HasD912r x p) ∧
    (∀ p : ZMod n, ¬ (HasD12 x p ∧ bfoRule x (p + 5) = true)) ∧
    (∀ p : ZMod n, ¬ (HasD34 x p ∧ bfoRule x (p + 5) = true))

/-- Definitional expansion of `NoForbiddenPatterns`. -/
theorem noForbiddenPatterns_def {n : ℕ} (x : Config n) :
    NoForbiddenPatterns x ↔
      (∀ p : ZMod n, ¬ HasD56r x p) ∧
        (∀ p : ZMod n, ¬ HasD78 x p) ∧
        (∀ p : ZMod n, ¬ HasD910r x p) ∧
        (∀ p : ZMod n, ¬ HasD912r x p) ∧
        (∀ p : ZMod n, ¬ (HasD12 x p ∧ bfoRule x (p + 5) = true)) ∧
        (∀ p : ZMod n, ¬ (HasD34 x p ∧ bfoRule x (p + 5) = true)) := Iff.rfl

/-- A configuration `x` satisfies `AlwaysNoForbidden` if every iterate `(bfoRule)^[t] x` avoids
all forbidden patterns. -/
def AlwaysNoForbidden {n : ℕ} (x : Config n) : Prop :=
  ∀ t : ℕ, NoForbiddenPatterns ((bfoRule)^[t] x)

/-- Definitional expansion of `AlwaysNoForbidden`. -/
theorem alwaysNoForbidden_def {n : ℕ} (x : Config n) :
    AlwaysNoForbidden x ↔ ∀ t : ℕ, NoForbiddenPatterns ((bfoRule)^[t] x) := Iff.rfl

/-- `AlwaysNoForbidden` is preserved by `bfoRule`. -/
theorem alwaysNoForbidden_bfoRule {n : ℕ} {x : Config n} (hx : AlwaysNoForbidden x) :
    AlwaysNoForbidden (bfoRule x) := by
  intro t
  rw [← Function.iterate_succ_apply]
  exact hx (t + 1)

/-- `AlwaysNoForbidden` is preserved by every iterate of `bfoRule`. -/
theorem alwaysNoForbidden_bfoRule_iterate {n : ℕ} (t : ℕ) {x : Config n}
    (hx : AlwaysNoForbidden x) : AlwaysNoForbidden ((bfoRule)^[t] x) := by
  intro k
  rw [← Function.iterate_add_apply]
  exact hx (k + t)

end ForbiddenPatterns

section StepHelpers

private theorem bfoRule_eq_false_of_false_at {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false)
    (h1 : at1 (cyclicWindow 4 x i) = false) (h2 : at2 (cyclicWindow 4 x i) = false)
    (h3 : at3 (cyclicWindow 4 x i) = false) (h4 : at4 (cyclicWindow 4 x i) = false)
    (h7 : at7 (cyclicWindow 4 x i) = false) : bfoRule x i = false := by
  have hw4 : cyclicWindow 4 x i 4 = false := by rw [cyclicWindow_four_center, hx]
  rw [← hx, bfoRule_eq_iff, bfoFlip_def, h1, h2, h3, h4, h7,
    at5_def, at6_def, at8_def, at9_def, at10_def, at11_def, at12_def, hw4]; simp

private theorem bfoRule_eq_true_of_true_at {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true)
    (h5 : at5 (cyclicWindow 4 x i) = false) (h6 : at6 (cyclicWindow 4 x i) = false)
    (h8 : at8 (cyclicWindow 4 x i) = false) (h9 : at9 (cyclicWindow 4 x i) = false)
    (h10 : at10 (cyclicWindow 4 x i) = false) (h11 : at11 (cyclicWindow 4 x i) = false)
    (h12 : at12 (cyclicWindow 4 x i) = false) : bfoRule x i = true := by
  have hw4 : cyclicWindow 4 x i 4 = true := by rw [cyclicWindow_four_center, hx]
  rw [← hx, bfoRule_eq_iff, bfoFlip_def, h5, h6, h8, h9, h10, h11, h12,
    at1_def, at2_def, at3_def, at4_def, at7_def, hw4]; simp

private theorem bfoRule_eq_true_of_at1 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false) (h : at1 (cyclicWindow 4 x i) = true) : bfoRule x i = true := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_true_of_at2 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false) (h : at2 (cyclicWindow 4 x i) = true) : bfoRule x i = true := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_true_of_at3 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false) (h : at3 (cyclicWindow 4 x i) = true) : bfoRule x i = true := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_true_of_at4 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false) (h : at4 (cyclicWindow 4 x i) = true) : bfoRule x i = true := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_false_of_at5 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true) (h : at5 (cyclicWindow 4 x i) = true) : bfoRule x i = false := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_false_of_at6 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true) (h : at6 (cyclicWindow 4 x i) = true) : bfoRule x i = false := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_false_of_at9 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true) (h : at9 (cyclicWindow 4 x i) = true) : bfoRule x i = false := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_false_of_at10 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true) (h : at10 (cyclicWindow 4 x i) = true) : bfoRule x i = false := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp
private theorem bfoRule_eq_false_of_at11 {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true) (h : at11 (cyclicWindow 4 x i) = true) : bfoRule x i = false := by
  rw [bfoRule_eq_xor, hx, bfoFlip_def, h]; simp

private theorem bfoRule_eq_false_of_zero_window {n : ℕ} {x : Config n} {j : ZMod n}
    (hm2 : x (j - 2) = false) (hm1 : x (j - 1) = false) (h0 : x j = false) :
    bfoRule x j = false := by
  refine bfoRule_eq_false_of_false_at h0 ?_ ?_ ?_ ?_ ?_
  · rw [at1_cyclicWindow, hm1]; simp
  · rw [at2_cyclicWindow, hm2]; simp
  · rw [at3_cyclicWindow, hm1]; simp
  · rw [at4_cyclicWindow, hm2]; simp
  · rw [at7_cyclicWindow, hm1]; simp

private theorem at1_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at1 (cyclicWindow 4 x j) = true) :
    x (j - 3) = true ∧ x (j - 2) = true ∧ x (j - 1) = true ∧ x j = false ∧ x (j + 1) = false := by
  rw [at1_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at2_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at2 (cyclicWindow 4 x j) = true) :
    x (j - 4) = true ∧ x (j - 3) = true ∧ x (j - 2) = true ∧ x (j - 1) = false ∧ x j = false := by
  rw [at2_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at3_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at3 (cyclicWindow 4 x j) = true) :
    x (j - 3) = false ∧ x (j - 2) = false ∧ x (j - 1) = true ∧ x j = false ∧ x (j + 1) = false := by
  rw [at3_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at4_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at4 (cyclicWindow 4 x j) = true) :
    x (j - 4) = false ∧ x (j - 3) = false ∧ x (j - 2) = true ∧ x (j - 1) = false ∧ x j = false := by
  rw [at4_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at5_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at5 (cyclicWindow 4 x j) = true) :
    x (j - 1) = false ∧ x j = true ∧ x (j + 1) = true ∧ x (j + 2) = false := by
  rw [at5_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at6_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at6 (cyclicWindow 4 x j) = true) :
    x (j - 2) = false ∧ x (j - 1) = true ∧ x j = true ∧ x (j + 1) = false := by
  rw [at6_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at7_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at7 (cyclicWindow 4 x j) = true) :
    x (j - 3) = false ∧ x (j - 2) = false ∧ x (j - 1) = true ∧
      x j = false ∧ x (j + 1) = true ∧ x (j + 2) = false := by
  rw [at7_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at8_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at8 (cyclicWindow 4 x j) = true) :
    x (j - 2) = false ∧ x (j - 1) = false ∧ x j = true ∧
      x (j + 1) = false ∧ x (j + 2) = true ∧ x (j + 3) = false := by
  rw [at8_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at9_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at9 (cyclicWindow 4 x j) = true) :
    x (j - 1) = true ∧ x j = true ∧ x (j + 1) = true ∧ x (j + 2) = false ∧ x (j + 3) = true := by
  rw [at9_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at10_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at10 (cyclicWindow 4 x j) = true) :
    x (j - 4) = true ∧ x (j - 3) = true ∧ x (j - 2) = true ∧
      x (j - 1) = false ∧ x j = true ∧ x (j + 1) = false := by
  rw [at10_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at11_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at11 (cyclicWindow 4 x j) = true) :
    x (j - 4) = true ∧ x (j - 3) = true ∧ x (j - 2) = true ∧
      x (j - 1) = false ∧ x j = true ∧ x (j + 1) = true ∧ x (j + 2) = true := by
  rw [at11_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto
private theorem at12_true {n : ℕ} {x : Config n} {j : ZMod n}
    (h : at12 (cyclicWindow 4 x j) = true) :
    x (j - 2) = true ∧ x (j - 1) = true ∧ x j = true ∧
      x (j + 1) = false ∧ x (j + 2) = true ∧ x (j + 3) = true ∧ x (j + 4) = false := by
  rw [at12_cyclicWindow] at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; tauto

end StepHelpers

section OrderedBlockPersistence

private theorem orderedBlock_step_c1 {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hob : IsOrderedBlock x i k) :
    ∀ m ≤ k, ¬ (bfoRule x (i + (2 * m : ℕ)) = true ∧
      bfoRule x (i + (2 * m + 1 : ℕ)) = false) := by
  intro m hm ⟨hy0, hy1⟩
  rcases hob with ⟨_, hc1, ⟨_, hi1⟩, hc2, hc3⟩
  let j := i + (2 * m : ℕ)
  have hj1 : i + (2 * m + 1 : ℕ) = j + 1 := by simp only [j, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [hj1] at hy1; change bfoRule x j = true at hy0
  cases hx0 : x j with
  | false =>
    cases hx1 : x (j + 1) with
    | false =>
      rcases bfoRule_eq_true_of_false hx0 hy0 with hat | hat | hat | hat | hat
      · rcases at1_true hat with ⟨h3, h2, h1, _, _⟩
        have hy1' : bfoRule x (j + 1) = true := by
          refine bfoRule_eq_true_of_at2 hx1 ?_
          rw [at2_cyclicWindow, show j + 1 - 4 = j - 3 by ring, show j + 1 - 3 = j - 2 by ring,
            show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring, h3, h2, h1, hx0, hx1]; rfl
        rw [hy1] at hy1'; cases hy1'
      · rcases at2_true hat with ⟨_, _, h2, h1, _⟩
        rcases m with _ | m'
        · simp only [j, mul_zero, Nat.cast_zero, add_zero] at hx1; rw [hi1] at hx1; cases hx1
        · have hprev := hc1 m' (by omega)
          rw [show i + (2 * m' : ℕ) = j - 2 by simp only [j]; push_cast; ring,
            show i + (2 * m' + 1 : ℕ) = j - 1 by simp only [j]; push_cast; ring, h2, h1] at hprev
          exact hprev ⟨rfl, rfl⟩
      · rcases at3_true hat with ⟨h3, h2, h1, _, _⟩
        have hy1' : bfoRule x (j + 1) = true := by
          refine bfoRule_eq_true_of_at4 hx1 ?_
          rw [at4_cyclicWindow, show j + 1 - 4 = j - 3 by ring, show j + 1 - 3 = j - 2 by ring,
            show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring, h3, h2, h1, hx0, hx1]; rfl
        rw [hy1] at hy1'; cases hy1'
      · rcases at4_true hat with ⟨_, _, h2, h1, _⟩
        rcases m with _ | m'
        · simp only [j, mul_zero, Nat.cast_zero, add_zero] at hx1; rw [hi1] at hx1; cases hx1
        · have hprev := hc1 m' (by omega)
          rw [show i + (2 * m' : ℕ) = j - 2 by simp only [j]; push_cast; ring,
            show i + (2 * m' + 1 : ℕ) = j - 1 by simp only [j]; push_cast; ring, h2, h1] at hprev
          exact hprev ⟨rfl, rfl⟩
      · rcases at7_true hat with ⟨_, _, _, _, h1', _⟩; rw [hx1] at h1'; cases h1'
    | true =>
      have hm1 : x (j - 1) = false := by
        rcases bfoRule_eq_true_of_false hx0 hy0 with hat | hat | hat | hat | hat
        · have h1' := (at1_true hat).2.2.2.2; rw [hx1] at h1'; cases h1'
        · exact (at2_true hat).2.2.2.1
        · have h1' := (at3_true hat).2.2.2.2; rw [hx1] at h1'; cases h1'
        · exact (at4_true hat).2.2.2.1
        · rcases at7_true hat with ⟨h3, h2, h1, _, _, h2'⟩; exfalso; apply hx.2.1 (j - 3)
          rw [hasD78_def, show j - 3 + 1 = j - 2 by ring, show j - 3 + 2 = j - 1 by ring,
            show j - 3 + 3 = j by ring, show j - 3 + 4 = j + 1 by ring,
            show j - 3 + 5 = j + 2 by ring]; exact ⟨h3, h2, h1, hx0, hx1, h2'⟩
      rcases bfoRule_eq_false_of_true hx1 hy1 with hat | hat | hat | hat | hat | hat | hat
      · rcases at5_true hat with ⟨_, _, h2, h3⟩
        rw [show j + 1 + 1 = j + 2 by ring] at h2; rw [show j + 1 + 2 = j + 3 by ring] at h3
        by_cases hmk : m = k
        · have heq : j = i + (2 * k : ℕ) := by simp only [j, hmk]
          have h1eq : j + 1 = i + (2 * k + 1 : ℕ) := by rw [heq]; push_cast; ring
          rw [← heq, ← h1eq] at hc2; exact hc2 ⟨hx0, hx1⟩
        · have hnext := hc1 (m + 1) (by omega)
          rw [show i + (2 * (m + 1) : ℕ) = j + 2 by simp only [j]; push_cast; ring,
            show i + (2 * (m + 1) + 1 : ℕ) = j + 3 by simp only [j]; push_cast; ring] at hnext
          exact hnext ⟨h2, h3⟩
      · have h0' := (at6_true hat).2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
      · rcases at8_true hat with ⟨hm1', _, _, h2, h3, h4⟩
        rw [show j + 1 - 2 = j - 1 by ring] at hm1'; rw [show j + 1 + 1 = j + 2 by ring] at h2
        rw [show j + 1 + 2 = j + 3 by ring] at h3; rw [show j + 1 + 3 = j + 4 by ring] at h4
        apply hx.2.1 (j - 1)
        rw [hasD78_def, show j - 1 + 1 = j by ring, show j - 1 + 2 = j + 1 by ring,
          show j - 1 + 3 = j + 2 by ring, show j - 1 + 4 = j + 3 by ring,
          show j - 1 + 5 = j + 4 by ring]; exact ⟨hm1', hx0, hx1, h2, h3, h4⟩
      · have h0' := (at9_true hat).1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
      · have hm1' := (at10_true hat).2.2.1
        rw [show j + 1 - 2 = j - 1 by ring, hm1] at hm1'; cases hm1'
      · have hm1' := (at11_true hat).2.2.1
        rw [show j + 1 - 2 = j - 1 by ring, hm1] at hm1'; cases hm1'
      · have h0' := (at12_true hat).2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
  | true =>
    cases hx1 : x (j + 1) with
    | false =>
      have hbad := hc1 m hm; rw [show i + (2 * m : ℕ) = j from rfl, hj1] at hbad
      exact hbad ⟨hx0, hx1⟩
    | true =>
      rcases bfoRule_eq_false_of_true hx1 hy1 with hat | hat | hat | hat | hat | hat | hat
      · have h0' := (at5_true hat).1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
      · rcases at6_true hat with ⟨hm1, _, _, h2⟩
        rw [show j + 1 - 2 = j - 1 by ring] at hm1; rw [show j + 1 + 1 = j + 2 by ring] at h2
        have hy0' : bfoRule x j = false := by
          refine bfoRule_eq_false_of_at5 hx0 ?_; rw [at5_cyclicWindow, hm1, hx0, hx1, h2]; rfl
        rw [hy0] at hy0'; cases hy0'
      · have h0' := (at8_true hat).2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
      · rcases at9_true hat with ⟨_, _, h2, h3, _⟩
        rw [show j + 1 + 1 = j + 2 by ring] at h2; rw [show j + 1 + 2 = j + 3 by ring] at h3
        by_cases hmk : m = k
        · have heq : j = i + (2 * k : ℕ) := by simp only [j, hmk]
          have h1eq : j + 1 = i + (2 * k + 1 : ℕ) := by rw [heq]; push_cast; ring
          have h2eq : j + 2 = i + (2 * k + 2 : ℕ) := by rw [heq]; push_cast; ring
          rw [← heq, ← h1eq, ← h2eq] at hc3
          have hzero := hc3 ⟨hx0, hx1⟩; rw [h2] at hzero; cases hzero
        · have hnext := hc1 (m + 1) (by omega)
          rw [show i + (2 * (m + 1) : ℕ) = j + 2 by simp only [j]; push_cast; ring,
            show i + (2 * (m + 1) + 1 : ℕ) = j + 3 by simp only [j]; push_cast; ring] at hnext
          exact hnext ⟨h2, h3⟩
      · have h0' := (at10_true hat).2.2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
      · have h0' := (at11_true hat).2.2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
      · rcases at12_true hat with ⟨hm1, _, _, h2, h3, _, _⟩
        rw [show j + 1 - 2 = j - 1 by ring] at hm1
        rw [show j + 1 + 1 = j + 2 by ring] at h2; rw [show j + 1 + 2 = j + 3 by ring] at h3
        have hy0' : bfoRule x j = false := by
          refine bfoRule_eq_false_of_at9 hx0 ?_; rw [at9_cyclicWindow, hm1, hx0, hx1, h2, h3]; rfl
        rw [hy0] at hy0'; cases hy0'

private theorem orderedBlock_step_left {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hob : IsOrderedBlock x i k)
    (hnot : ¬ (bfoRule x i = false ∧ bfoRule x (i + 1) = true)) :
    bfoRule x (i - 2) = false ∧ bfoRule x (i - 1) = true ∧
      bfoRule x i = false ∧ bfoRule x (i + 1) = false := by
  have hc1 := orderedBlock_step_c1 hx hob 0 (Nat.zero_le k)
  simp only [mul_zero, Nat.cast_zero, add_zero, zero_add] at hc1
  rcases hob with ⟨hk1, hc1x, ⟨hi0, hi1⟩, _, _⟩
  have hy0 : bfoRule x i = false := by
    by_contra htrue; have hy0t := Bool.eq_true_of_not_eq_false htrue
    have hy1t : bfoRule x (i + 1) = true := by
      cases hy1 : bfoRule x (i + 1) with
      | false => exact absurd ⟨hy0t, by simpa using hy1⟩ hc1 | true => rfl
    rcases bfoRule_eq_true_of_false hi0 hy0t with hat | hat | hat | hat | hat
    · have h1' := (at1_true hat).2.2.2.2; rw [hi1] at h1'; cases h1'
    · rcases at2_true hat with ⟨h4, h3, h2, h1, _⟩; apply hx.2.2.2.2.1 (i - 4); refine ⟨?_, ?_⟩
      · rw [hasD12_def, show i - 4 + 1 = i - 3 by ring, show i - 4 + 2 = i - 2 by ring,
          show i - 4 + 3 = i - 1 by ring, show i - 4 + 4 = i by ring]; exact ⟨h4, h3, h2, h1, hi0⟩
      · rw [show i - 4 + 5 = i + 1 by ring]; exact hy1t
    · have h1' := (at3_true hat).2.2.2.2; rw [hi1] at h1'; cases h1'
    · rcases at4_true hat with ⟨h4, h3, h2, h1, _⟩; apply hx.2.2.2.2.2 (i - 4); refine ⟨?_, ?_⟩
      · rw [hasD34_def, show i - 4 + 1 = i - 3 by ring, show i - 4 + 2 = i - 2 by ring,
          show i - 4 + 3 = i - 1 by ring, show i - 4 + 4 = i by ring]; exact ⟨h4, h3, h2, h1, hi0⟩
      · rw [show i - 4 + 5 = i + 1 by ring]; exact hy1t
    · rcases at7_true hat with ⟨h3, h2, h1, _, _, h2'⟩; apply hx.2.1 (i - 3)
      rw [hasD78_def, show i - 3 + 1 = i - 2 by ring, show i - 3 + 2 = i - 1 by ring,
        show i - 3 + 3 = i by ring, show i - 3 + 4 = i + 1 by ring,
        show i - 3 + 5 = i + 2 by ring]; exact ⟨h3, h2, h1, hi0, hi1, h2'⟩
  have hy1 : bfoRule x (i + 1) = false := by
    cases hy1v : bfoRule x (i + 1) with | false => rfl | true => exact absurd ⟨hy0, hy1v⟩ hnot
  have hleft_of_111 : x (i - 3) = true → x (i - 2) = true → x (i - 1) = true →
      at12 (cyclicWindow 4 x (i - 1)) = false →
      bfoRule x (i - 2) = false ∧ bfoRule x (i - 1) = true ∧
        bfoRule x i = false ∧ bfoRule x (i + 1) = false := fun h3 h2 h1 h12 ↦ by
    have hym2 : bfoRule x (i - 2) = false := by
      refine bfoRule_eq_false_of_at9 h2 ?_
      rw [at9_cyclicWindow, show i - 2 - 1 = i - 3 by ring, show i - 2 + 1 = i - 1 by ring,
        show i - 2 + 2 = i by ring, show i - 2 + 3 = i + 1 by ring, h3, h2, h1, hi0, hi1]; rfl
    have hym1 : bfoRule x (i - 1) = true := by
      refine bfoRule_eq_true_of_true_at h1 ?_ ?_ ?_ ?_ ?_ ?_ h12
      · rw [at5_cyclicWindow, show i - 1 - 1 = i - 2 by ring, h2]; simp
      · rw [at6_cyclicWindow, show i - 1 - 2 = i - 3 by ring, h3]; simp
      · rw [at8_cyclicWindow, show i - 1 - 2 = i - 3 by ring, h3]; simp
      · rw [at9_cyclicWindow, show i - 1 + 1 = i by ring, hi0]; simp
      · rw [at10_cyclicWindow, show i - 1 - 1 = i - 2 by ring, h2]; simp
      · rw [at11_cyclicWindow, show i - 1 - 1 = i - 2 by ring, h2]; simp
    exact ⟨hym2, hym1, hy0, hy1⟩
  rcases bfoRule_eq_false_of_true hi1 hy1 with hat | hat | hat | hat | hat | hat | hat
  · rcases at5_true hat with ⟨_, _, h2, h3⟩; have h1 := hc1x 1 (by omega)
    rw [show i + (2 * 1 : ℕ) = i + 2 by push_cast; ring,
      show i + (2 * 1 + 1 : ℕ) = i + 3 by push_cast; ring] at h1
    rw [show i + 1 + 1 = i + 2 by ring] at h2; rw [show i + 1 + 2 = i + 3 by ring] at h3
    exact absurd ⟨h2, h3⟩ h1
  · have h0' := (at6_true hat).2.1; rw [show i + 1 - 1 = i by ring, hi0] at h0'; cases h0'
  · rcases at8_true hat with ⟨hm1, _, _, h2, h3, h4⟩
    rw [show i + 1 - 2 = i - 1 by ring] at hm1; rw [show i + 1 + 1 = i + 2 by ring] at h2
    rw [show i + 1 + 2 = i + 3 by ring] at h3; rw [show i + 1 + 3 = i + 4 by ring] at h4
    exfalso; apply hx.2.1 (i - 1)
    rw [hasD78_def, show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring,
      show i - 1 + 3 = i + 2 by ring, show i - 1 + 4 = i + 3 by ring,
      show i - 1 + 5 = i + 4 by ring]; exact ⟨hm1, hi0, hi1, h2, h3, h4⟩
  · have h0' := (at9_true hat).1; rw [show i + 1 - 1 = i by ring, hi0] at h0'; cases h0'
  · rcases at10_true hat with ⟨h3, h2, h1, _, _, h2'⟩
    rw [show i + 1 - 4 = i - 3 by ring] at h3; rw [show i + 1 - 3 = i - 2 by ring] at h2
    rw [show i + 1 - 2 = i - 1 by ring] at h1; rw [show i + 1 + 1 = i + 2 by ring] at h2'
    exact hleft_of_111 h3 h2 h1
      (by rw [at12_cyclicWindow, show i - 1 + 3 = i + 2 by ring, h2']; simp)
  · rcases at11_true hat with ⟨h3, h2, h1, _, _, _, h3'⟩
    rw [show i + 1 - 4 = i - 3 by ring] at h3; rw [show i + 1 - 3 = i - 2 by ring] at h2
    rw [show i + 1 - 2 = i - 1 by ring] at h1; rw [show i + 1 + 2 = i + 3 by ring] at h3'
    exact hleft_of_111 h3 h2 h1
      (by rw [at12_cyclicWindow, show i - 1 + 4 = i + 3 by ring, h3']; simp)
  · have h0' := (at12_true hat).2.1; rw [show i + 1 - 1 = i by ring, hi0] at h0'; cases h0'

private theorem orderedBlock_step_right_of_01 {n : ℕ} {x : Config n}
    {i : ZMod n} {k : ℕ} (hob : IsOrderedBlock x i k)
    (hy0 : bfoRule x (i + (2 * k : ℕ)) = false)
    (hy1 : bfoRule x (i + (2 * k + 1 : ℕ)) = true) :
    bfoRule x (i + (2 * k + 2 : ℕ)) = false ∧ bfoRule x (i + (2 * k + 3 : ℕ)) = false := by
  rcases hob with ⟨_, hc1x, _, hc2, hc3⟩
  let j := i + (2 * k : ℕ)
  have hj1 : i + (2 * k + 1 : ℕ) = j + 1 := by simp only [j]; push_cast; ring
  have hj2 : i + (2 * k + 2 : ℕ) = j + 2 := by simp only [j]; push_cast; ring
  have hj3 : i + (2 * k + 3 : ℕ) = j + 3 := by simp only [j]; push_cast; ring
  rw [hj1] at hy1; rw [hj2, hj3]; change bfoRule x j = false at hy0
  have hx11 : x j = true ∧ x (j + 1) = true := by
    cases hx0 : x j with
    | true =>
      cases hx1 : x (j + 1) with
      | true => exact ⟨rfl, rfl⟩
      | false =>
        exfalso; have hbad := hc1x k le_rfl
        rw [show i + (2 * k : ℕ) = j from rfl, hj1] at hbad; exact hbad ⟨hx0, hx1⟩
    | false =>
      exfalso; cases hx1 : x (j + 1) with
      | true => rw [show i + (2 * k : ℕ) = j from rfl, hj1] at hc2; exact hc2 ⟨hx0, hx1⟩
      | false =>
        rcases bfoRule_eq_true_of_false hx1 hy1 with hat | hat | hat | hat | hat
        · have h0' := (at1_true hat).2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
        · rcases at2_true hat with ⟨h3, h2, h1, _, _⟩
          rw [show j + 1 - 4 = j - 3 by ring] at h3; rw [show j + 1 - 3 = j - 2 by ring] at h2
          rw [show j + 1 - 2 = j - 1 by ring] at h1
          have hy0' : bfoRule x j = true := by
            refine bfoRule_eq_true_of_at1 hx0 ?_; rw [at1_cyclicWindow, h3, h2, h1, hx0, hx1]; rfl
          rw [hy0] at hy0'; cases hy0'
        · have h0' := (at3_true hat).2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
        · rcases at4_true hat with ⟨h3, h2, h1, _, _⟩
          rw [show j + 1 - 4 = j - 3 by ring] at h3; rw [show j + 1 - 3 = j - 2 by ring] at h2
          rw [show j + 1 - 2 = j - 1 by ring] at h1
          have hy0' : bfoRule x j = true := by
            refine bfoRule_eq_true_of_at3 hx0 ?_; rw [at3_cyclicWindow, h3, h2, h1, hx0, hx1]; rfl
          rw [hy0] at hy0'; cases hy0'
        · have h0' := (at7_true hat).2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
  rcases hx11 with ⟨hx0, hx1⟩
  have hx2 : x (j + 2) = false := by
    rw [show i + (2 * k : ℕ) = j from rfl, hj1] at hc3
    have hzero := hc3 ⟨hx0, hx1⟩; rwa [hj2] at hzero
  have hat9 : x (j - 1) = true ∧ x (j + 3) = true := by
    rcases bfoRule_eq_false_of_true hx0 hy0 with hat | hat | hat | hat | hat | hat | hat
    · rcases at5_true hat with ⟨hm1, _, _, h2'⟩
      have hy1' : bfoRule x (j + 1) = false := by
        refine bfoRule_eq_false_of_at6 hx1 ?_
        rw [at6_cyclicWindow, show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring,
          show j + 1 + 1 = j + 2 by ring, hm1, hx0, hx1, h2']; rfl
      rw [hy1] at hy1'; cases hy1'
    · have h1' := (at6_true hat).2.2.2; rw [hx1] at h1'; cases h1'
    · have h1' := (at8_true hat).2.2.2.1; rw [hx1] at h1'; cases h1'
    · rcases at9_true hat with ⟨hm1, _, _, _, hx3⟩; exact ⟨hm1, hx3⟩
    · have h1' := (at10_true hat).2.2.2.2.2; rw [hx1] at h1'; cases h1'
    · have h2' := (at11_true hat).2.2.2.2.2.2; rw [hx2] at h2'; cases h2'
    · have h1' := (at12_true hat).2.2.2.1; rw [hx1] at h1'; cases h1'
  rcases hat9 with ⟨hm1, hx3⟩
  have hy2 : bfoRule x (j + 2) = false := by
    refine bfoRule_eq_false_of_false_at hx2 ?_ ?_ ?_ ?_ ?_
    · rw [at1_cyclicWindow, show j + 2 + 1 = j + 3 by ring, hx3]; simp
    · rw [at2_cyclicWindow, show j + 2 - 1 = j + 1 by ring, hx1]; simp
    · rw [at3_cyclicWindow, show j + 2 - 3 = j - 1 by ring, hm1]; simp
    · rw [at4_cyclicWindow, show j + 2 - 1 = j + 1 by ring, hx1]; simp
    · rw [at7_cyclicWindow, show j + 2 - 3 = j - 1 by ring, hm1]; simp
  have hy3 : bfoRule x (j + 3) = false := by
    cases hx4 : x (j + 4) with
    | false =>
      refine bfoRule_eq_false_of_at10 hx3 ?_
      rw [at10_cyclicWindow, show j + 3 - 4 = j - 1 by ring, show j + 3 - 3 = j by ring,
        show j + 3 - 2 = j + 1 by ring, show j + 3 - 1 = j + 2 by ring,
        show j + 3 + 1 = j + 4 by ring, hm1, hx0, hx1, hx2, hx3, hx4]; rfl
    | true =>
      cases hx5 : x (j + 5) with
      | false =>
        refine bfoRule_eq_false_of_at5 hx3 ?_
        rw [at5_cyclicWindow, show j + 3 - 1 = j + 2 by ring, show j + 3 + 1 = j + 4 by ring,
          show j + 3 + 2 = j + 5 by ring, hx2, hx3, hx4, hx5]; rfl
      | true =>
        refine bfoRule_eq_false_of_at11 hx3 ?_
        rw [at11_cyclicWindow, show j + 3 - 4 = j - 1 by ring, show j + 3 - 3 = j by ring,
          show j + 3 - 2 = j + 1 by ring, show j + 3 - 1 = j + 2 by ring,
          show j + 3 + 1 = j + 4 by ring, show j + 3 + 2 = j + 5 by ring,
          hm1, hx0, hx1, hx2, hx3, hx4, hx5]; rfl
  exact ⟨hy2, hy3⟩

private theorem orderedBlock_step_right_of_11 {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hob : IsOrderedBlock x i k)
    (hy0 : bfoRule x (i + (2 * k : ℕ)) = true)
    (hy1 : bfoRule x (i + (2 * k + 1 : ℕ)) = true)
    (hy2 : bfoRule x (i + (2 * k + 2 : ℕ)) = true) :
    bfoRule x (i + (2 * k + 3 : ℕ)) = true ∧ bfoRule x (i + (2 * k + 4 : ℕ)) = false := by
  rcases hob with ⟨_, hc1x, _, hc2, hc3⟩
  let j := i + (2 * k : ℕ)
  have hj1 : i + (2 * k + 1 : ℕ) = j + 1 := by simp only [j]; push_cast; ring
  have hj2 : i + (2 * k + 2 : ℕ) = j + 2 := by simp only [j]; push_cast; ring
  have hj3 : i + (2 * k + 3 : ℕ) = j + 3 := by simp only [j]; push_cast; ring
  have hj4 : i + (2 * k + 4 : ℕ) = j + 4 := by simp only [j]; push_cast; ring
  rw [hj1] at hy1; rw [hj2] at hy2; rw [hj3, hj4]; change bfoRule x j = true at hy0
  have hx11 : x j = true ∧ x (j + 1) = true := by
    cases hx0 : x j with
    | true =>
      cases hx1 : x (j + 1) with
      | true => exact ⟨rfl, rfl⟩
      | false =>
        exfalso; have hbad := hc1x k le_rfl
        rw [show i + (2 * k : ℕ) = j from rfl, hj1] at hbad; exact hbad ⟨hx0, hx1⟩
    | false =>
      exfalso; cases hx1 : x (j + 1) with
      | true => rw [show i + (2 * k : ℕ) = j from rfl, hj1] at hc2; exact hc2 ⟨hx0, hx1⟩
      | false =>
        rcases bfoRule_eq_true_of_false hx1 hy1 with hat | hat | hat | hat | hat
        · have h0' := (at1_true hat).2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
        · rcases at2_true hat with ⟨h3, h2, h1, _, _⟩
          rw [show j + 1 - 4 = j - 3 by ring] at h3; rw [show j + 1 - 3 = j - 2 by ring] at h2
          rw [show j + 1 - 2 = j - 1 by ring] at h1
          apply hx.2.2.2.2.1 (j - 3); refine ⟨?_, ?_⟩
          · rw [hasD12_def, show j - 3 + 1 = j - 2 by ring, show j - 3 + 2 = j - 1 by ring,
              show j - 3 + 3 = j by ring, show j - 3 + 4 = j + 1 by ring]
            exact ⟨h3, h2, h1, hx0, hx1⟩
          · rw [show j - 3 + 5 = j + 2 by ring]; exact hy2
        · have h0' := (at3_true hat).2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
        · rcases at4_true hat with ⟨h3, h2, h1, _, _⟩
          rw [show j + 1 - 4 = j - 3 by ring] at h3; rw [show j + 1 - 3 = j - 2 by ring] at h2
          rw [show j + 1 - 2 = j - 1 by ring] at h1
          apply hx.2.2.2.2.2 (j - 3); refine ⟨?_, ?_⟩
          · rw [hasD34_def, show j - 3 + 1 = j - 2 by ring, show j - 3 + 2 = j - 1 by ring,
              show j - 3 + 3 = j by ring, show j - 3 + 4 = j + 1 by ring]
            exact ⟨h3, h2, h1, hx0, hx1⟩
          · rw [show j - 3 + 5 = j + 2 by ring]; exact hy2
        · have h0' := (at7_true hat).2.2.1; rw [show j + 1 - 1 = j by ring, hx0] at h0'; cases h0'
  rcases hx11 with ⟨hx0, hx1⟩
  have hx2 : x (j + 2) = false := by
    rw [show i + (2 * k : ℕ) = j from rfl, hj1] at hc3
    have hzero := hc3 ⟨hx0, hx1⟩; rwa [hj2] at hzero
  rcases bfoRule_eq_true_of_false hx2 hy2 with hat | hat | hat | hat | hat
  · rcases at1_true hat with ⟨hm1, _, _, _, hx3⟩
    rw [show j + 2 - 3 = j - 1 by ring] at hm1; rw [show j + 2 + 1 = j + 3 by ring] at hx3
    have hy3 : bfoRule x (j + 3) = true := by
      refine bfoRule_eq_true_of_at2 hx3 ?_
      rw [at2_cyclicWindow, show j + 3 - 4 = j - 1 by ring, show j + 3 - 3 = j by ring,
        show j + 3 - 2 = j + 1 by ring, show j + 3 - 1 = j + 2 by ring,
        hm1, hx0, hx1, hx2, hx3]; rfl
    have hy4 : bfoRule x (j + 4) = false := by
      by_contra hnot; have hy4t := Bool.eq_true_of_not_eq_false hnot
      apply hx.2.2.2.2.1 (j - 1); refine ⟨?_, ?_⟩
      · rw [hasD12_def, show j - 1 + 1 = j by ring, show j - 1 + 2 = j + 1 by ring,
          show j - 1 + 3 = j + 2 by ring, show j - 1 + 4 = j + 3 by ring]
        exact ⟨hm1, hx0, hx1, hx2, hx3⟩
      · rw [show j - 1 + 5 = j + 4 by ring]; exact hy4t
    exact ⟨hy3, hy4⟩
  · have h1' := (at2_true hat).2.2.2.1; rw [show j + 2 - 1 = j + 1 by ring, hx1] at h1'; cases h1'
  · have h0' := (at3_true hat).2.1; rw [show j + 2 - 2 = j by ring, hx0] at h0'; cases h0'
  · have h1' := (at4_true hat).2.2.2.1; rw [show j + 2 - 1 = j + 1 by ring, hx1] at h1'; cases h1'
  · have h0' := (at7_true hat).2.1; rw [show j + 2 - 2 = j by ring, hx0] at h0'; cases h0'

private theorem orderedBlock_step_finish {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hob : IsOrderedBlock x i k)
    {i' : ZMod n} {k' : ℕ} (hk' : 1 ≤ k')
    (hstart : bfoRule x i' = false ∧ bfoRule x (i' + 1) = true)
    (hc1' : ∀ m ≤ k', ¬ (bfoRule x (i' + (2 * m : ℕ)) = true ∧
      bfoRule x (i' + (2 * m + 1 : ℕ)) = false))
    (hshift : i' + (2 * k' : ℕ) = i + (2 * k : ℕ)) :
    ∃ b ≤ 1, IsOrderedBlock (bfoRule x) i' (k' + b) := by
  have hm_k := orderedBlock_step_c1 hx hob k le_rfl
  have hsh : ∀ c : ℕ, i' + (2 * k' + c : ℕ) = i + (2 * k + c : ℕ) := fun c ↦ by
    rw [Nat.cast_add, ← add_assoc, hshift]; push_cast; ring
  have hsh2 : i' + (2 * (k' + 1) : ℕ) = i + (2 * k + 2 : ℕ) := by
    rw [show 2 * (k' + 1) = 2 * k' + 2 by omega]; exact hsh 2
  have hsh3 : i' + (2 * (k' + 1) + 1 : ℕ) = i + (2 * k + 3 : ℕ) := by
    rw [show 2 * (k' + 1) + 1 = 2 * k' + 3 by omega]; exact hsh 3
  cases hy0 : bfoRule x (i + (2 * k : ℕ)) with
  | false =>
    cases hy1 : bfoRule x (i + (2 * k + 1 : ℕ)) with
    | false =>
      refine ⟨0, by omega, hk', hc1', hstart, ?_, ?_⟩
      · simp only [add_zero]; rw [hsh 1, hy1]; intro ⟨_, h⟩; cases h
      · simp only [add_zero]; rw [hshift, hy0]; intro ⟨h, _⟩; cases h
    | true =>
      have hright := orderedBlock_step_right_of_01 hob hy0 hy1
      refine ⟨1, by omega, by omega, ?_, hstart, ?_, ?_⟩
      · intro m hm; rcases Nat.eq_or_lt_of_le hm with rfl | _
        · rw [hsh2, hright.1]; intro ⟨h, _⟩; cases h
        · exact hc1' m (by omega)
      · rw [hsh3, hright.2]; intro ⟨_, h⟩; cases h
      · rw [hsh2, hright.1]; intro ⟨h, _⟩; cases h
  | true =>
    have hy1 : bfoRule x (i + (2 * k + 1 : ℕ)) = true := by
      cases hy1v : bfoRule x (i + (2 * k + 1 : ℕ)) with
      | false => exact absurd ⟨hy0, hy1v⟩ hm_k | true => rfl
    cases hy2 : bfoRule x (i + (2 * k + 2 : ℕ)) with
    | false =>
      refine ⟨0, by omega, hk', hc1', hstart, ?_, ?_⟩
      · simp only [add_zero]; rw [hshift, hy0]; intro ⟨h, _⟩; cases h
      · intro _; simp only [add_zero]; rw [hsh 2]; exact hy2
    | true =>
      have hright := orderedBlock_step_right_of_11 hx hob hy0 hy1 hy2
      refine ⟨1, by omega, by omega, ?_, hstart, ?_, ?_⟩
      · intro m hm; rcases Nat.eq_or_lt_of_le hm with rfl | _
        · rw [hsh3, hright.1]; intro ⟨_, h⟩; cases h
        · exact hc1' m (by omega)
      · rw [hsh2, hy2]; intro ⟨h, _⟩; cases h
      · intro _; rw [show 2 * (k' + 1) + 2 = 2 * k' + 4 by omega, hsh 4, hright.2]

/-- If `x` has no forbidden patterns and contains an ordered block `x_i … x_{i+2k+1}`, then
`bfoRule x` contains an ordered block `y_{i-2a} … y_{i+2k+2b+1}` with `a, b ∈ {0, 1}`. -/
theorem orderedBlock_step {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hob : IsOrderedBlock x i k) :
    ∃ (a b : ℕ), a ≤ 1 ∧ b ≤ 1 ∧ IsOrderedBlock (bfoRule x) (i - (2 * a : ℕ)) (k + a + b) := by
  have hc1 := orderedBlock_step_c1 hx hob
  by_cases hstart : bfoRule x i = false ∧ bfoRule x (i + 1) = true
  · rcases orderedBlock_step_finish hx hob hob.1 hstart hc1 rfl with ⟨b, hb, hob'⟩
    exact ⟨0, b, by omega, hb,
      by simpa only [mul_zero, Nat.cast_zero, sub_zero, add_zero] using hob'⟩
  · have hleft := orderedBlock_step_left hx hob hstart
    have hc1_left : ∀ m ≤ k + 1, ¬ (bfoRule x (i - (2 : ℕ) + (2 * m : ℕ)) = true ∧
        bfoRule x (i - (2 : ℕ) + (2 * m + 1 : ℕ)) = false) := by
      intro m hm; rcases m with _ | m'
      · rw [mul_zero, Nat.cast_zero, add_zero, zero_add,
          show i - (2 : ℕ) + (1 : ℕ) = i - 1 by push_cast; ring,
          show i - (2 : ℕ) = i - 2 by push_cast; ring, hleft.1]; intro ⟨h, _⟩; cases h
      · have hsub := hc1 m' (by omega)
        rw [show i - (2 : ℕ) + (2 * (m' + 1) : ℕ) = i + (2 * m' : ℕ) by push_cast; ring,
          show i - (2 : ℕ) + (2 * (m' + 1) + 1 : ℕ) = i + (2 * m' + 1 : ℕ) by push_cast; ring]
        exact hsub
    have hstart_left : bfoRule x (i - (2 : ℕ)) = false ∧ bfoRule x (i - (2 : ℕ) + 1) = true := by
      rw [show i - (2 : ℕ) = i - 2 by push_cast; ring, show i - 2 + 1 = i - 1 by ring]
      exact ⟨hleft.1, hleft.2.1⟩
    rcases orderedBlock_step_finish hx hob (by omega) hstart_left hc1_left
      (by push_cast; ring) with ⟨b, hb, hob'⟩
    exact ⟨1, b, by omega, hb, by simpa only [mul_one, add_assoc] using hob'⟩

end OrderedBlockPersistence

/-! ### Alternating blocks and maximal ordered block end constraints -/

section AlternatingAndMaximalBlocks

/-- On an odd-length cyclic grid without forbidden patterns, `010101` cannot occur. -/
theorem no_010101_of_noForbidden {n : ℕ} (hn : Odd n) {x : Config n}
    (hx : NoForbiddenPatterns x) (i : ZMod n) :
    ¬ (x i = false ∧ x (i + 1) = true ∧ x (i + 2) = false ∧
      x (i + 3) = true ∧ x (i + 4) = false ∧ x (i + 5) = true) := by
  classical
  rintro ⟨h0, h1, h2, h3, h4, h5⟩; rcases hn with ⟨m, rfl⟩
  let P : ℕ → Prop := fun t ↦ x (i - (2 * t : ℕ)) = false ∧ x (i - (2 * t : ℕ) + 1) = true
  have hm_not : ¬ P m := by
    intro ⟨hm0, _⟩
    have hm_eq : i - (2 * m : ℕ) = i + 1 := by
      have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
      push_cast at hself ⊢
      rw [show i + 1 = i + 1 - (2 * (m : ZMod (2 * m + 1)) + 1) by rw [hself, sub_zero]]; ring
    rw [hm_eq, h1] at hm0; cases hm0
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun t ↦ ¬ P t
  have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_not⟩⟩
  let r := S.min' hS; have hr_mem := Finset.min'_mem S hS
  have hr_not : ¬ P r := (Finset.mem_filter.mp hr_mem).2
  have hr_ne0 : r ≠ 0 := by intro hr0; apply hr_not; rw [hr0]; simpa [P] using ⟨h0, h1⟩
  rcases Nat.exists_eq_succ_of_ne_zero hr_ne0 with ⟨r', hr_eq⟩
  have hlt : ∀ t ≤ r', P t := by
    intro t ht; by_contra hnot
    have ht_mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_lt (by omega) (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)), hnot⟩
    have := Finset.min'_le S t ht_mem; omega
  let j := i - (2 * r' : ℕ); have hj01 := hlt r' le_rfl
  have hj23 : x (j + 2) = false ∧ x (j + 3) = true := by
    rcases r' with _ | u
    · simpa [j] using ⟨h2, h3⟩
    · have hu := hlt u (by omega)
      rw [show j + 2 = i - (2 * u : ℕ) by simp only [j]; push_cast; ring,
        show j + 3 = i - (2 * u : ℕ) + 1 by simp only [j]; push_cast; ring]; exact hu
  have hj45 : x (j + 4) = false ∧ x (j + 5) = true := by
    rcases r' with _ | _ | u
    · simpa [j] using ⟨h4, h5⟩
    · rw [show j + 4 = i + 2 by simp only [j]; push_cast; ring,
        show j + 5 = i + 3 by simp only [j]; push_cast; ring]; exact ⟨h2, h3⟩
    · have hu := hlt u (by omega)
      rw [show j + 4 = i - (2 * u : ℕ) by simp only [j]; push_cast; ring,
        show j + 5 = i - (2 * u : ℕ) + 1 by simp only [j]; push_cast; ring]; exact hu
  have hprev_not : ¬ (x (j - 2) = false ∧ x (j - 1) = true) := by
    intro ⟨ha, hb⟩; apply hr_not; rw [hr_eq]; refine ⟨?_, ?_⟩
    · rwa [show i - (2 * (r' + 1) : ℕ) = j - 2 by simp only [j]; push_cast; ring]
    · rwa [show i - (2 * (r' + 1) : ℕ) + 1 = j - 1 by simp only [j]; push_cast; ring]
  cases hm1 : x (j - 1) with
  | false =>
    apply hx.2.1 (j - 1)
    rw [hasD78_def, show j - 1 + 1 = j by ring, show j - 1 + 2 = j + 1 by ring,
      show j - 1 + 3 = j + 2 by ring, show j - 1 + 4 = j + 3 by ring,
      show j - 1 + 5 = j + 4 by ring]
    exact ⟨hm1, hj01.1, hj01.2, hj23.1, hj23.2, hj45.1⟩
  | true =>
    have hm2 : x (j - 2) = true := by
      cases hm2v : x (j - 2) with | false => exact absurd ⟨hm2v, hm1⟩ hprev_not | true => rfl
    cases hm3 : x (j - 3) with
    | false =>
      apply hx.1 (j - 3)
      rw [hasD56r_def, hasD56_def, show j - 3 + 1 = j - 2 by ring,
        show j - 3 + 2 = j - 1 by ring, show j - 3 + 3 = j by ring,
        show j - 3 + 4 = j + 1 by ring, show j - 3 + 5 = j + 2 by ring,
        show j - 3 + 6 = j + 3 by ring]
      refine ⟨⟨hm3, hm2, hm1, hj01.1⟩, ?_⟩
      intro ⟨_, _, hbad⟩; rw [hj23.2] at hbad; cases hbad
    | true =>
      apply hx.2.2.1 (j - 3)
      rw [hasD910r_def, hasD910_def, show j - 3 + 1 = j - 2 by ring,
        show j - 3 + 2 = j - 1 by ring, show j - 3 + 3 = j by ring,
        show j - 3 + 4 = j + 1 by ring, show j - 3 + 5 = j + 2 by ring,
        show j - 3 + 6 = j + 3 by ring, show j - 3 + 7 = j + 4 by ring,
        show j - 3 + 8 = j + 5 by ring]
      refine ⟨⟨hm3, hm2, hm1, hj01.1, hj01.2, hj23.1⟩, hj23.2, ?_⟩
      intro ⟨_, hbad⟩; rw [hj45.2] at hbad; cases hbad

/-- If `x` avoids forbidden patterns, then `001100` cannot occur in `x`. -/
theorem no_001100_of_noForbidden {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x) (p : ZMod n) :
    ¬ (x p = false ∧ x (p + 1) = false ∧ x (p + 2) = true ∧
      x (p + 3) = true ∧ x (p + 4) = false ∧ x (p + 5) = false) := by
  rintro ⟨_, h1, h2, h3, h4, h5⟩; apply hx.1 (p + 1)
  rw [hasD56r_def, hasD56_def, show p + 1 + 1 = p + 2 by ring, show p + 1 + 2 = p + 3 by ring,
    show p + 1 + 3 = p + 4 by ring, show p + 1 + 4 = p + 5 by ring]
  refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩; intro ⟨hbad, _⟩; rw [h5] at hbad; cases hbad

/-- A maximal ordered block in a configuration avoiding forbidden patterns cannot end with
`0011`. -/
theorem maximalOrderedBlock_not_end_0011 {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hmax : IsMaximalOrderedBlock x i k) :
    ¬ (x (i + (2 * k - 2 : ℕ)) = false ∧ x (i + (2 * k - 1 : ℕ)) = false ∧
      x (i + (2 * k : ℕ)) = true ∧ x (i + (2 * k + 1 : ℕ)) = true) := by
  rintro ⟨_, hm1, hk0, hk1⟩
  rcases hmax with ⟨⟨hk_ge, hc1, ⟨hi0, hi1⟩, _, hc3⟩, hnot_ext⟩
  rcases Nat.eq_or_lt_of_le hk_ge with rfl | hk2
  · simp only [Nat.mul_one, show (2 - 1 : ℕ) = 1 by decide, Nat.cast_one] at hm1
    rw [hi1] at hm1; cases hm1
  · have h2 : x (i + (2 * k + 2 : ℕ)) = false := hc3 ⟨hk0, hk1⟩
    let p := i + (2 * k - 1 : ℕ)
    have hshift : ∀ c : ℕ, p + (c : ℕ) = i + (2 * k - 1 + c : ℕ) := fun c ↦ by
      simp only [p, add_assoc, Nat.cast_add]
    have hp1 : p + 1 = i + (2 * k : ℕ) := by
      simpa [show 2 * k - 1 + 1 = 2 * k by omega] using hshift 1
    have hp2 : p + 2 = i + (2 * k + 1 : ℕ) := by
      simpa [show 2 * k - 1 + 2 = 2 * k + 1 by omega] using hshift 2
    have hp3 : p + 3 = i + (2 * k + 2 : ℕ) := by
      simpa [show 2 * k - 1 + 3 = 2 * k + 2 by omega] using hshift 3
    have hd56 : HasD56 x p := by rw [hasD56_def, hp1, hp2, hp3]; exact ⟨hm1, hk0, hk1, h2⟩
    have hnot56r := hx.1 p; rw [hasD56r_def] at hnot56r
    have htail : x (p + 4) = true ∧ x (p + 5) = false ∧ x (p + 6) = false := by
      by_contra hnot; exact hnot56r ⟨hd56, hnot⟩
    rw [show p + 4 = i + (2 * k + 3 : ℕ) by
          simpa [show 2 * k - 1 + 4 = 2 * k + 3 by omega] using hshift 4,
      show p + 5 = i + (2 * k + 4 : ℕ) by
          simpa [show 2 * k - 1 + 5 = 2 * k + 4 by omega] using hshift 5,
      show p + 6 = i + (2 * k + 5 : ℕ) by
          simpa [show 2 * k - 1 + 6 = 2 * k + 5 by omega] using hshift 6] at htail
    rcases htail with ⟨h3, h4, h5⟩; apply hnot_ext
    refine ⟨i, k + 2, 0, ⟨by omega, ?_, ⟨hi0, hi1⟩, ?_, ?_⟩, by omega, by omega, by simp⟩
    · intro m hm
      rcases Nat.lt_trichotomy m (k + 1) with hlt | rfl | hgt
      · exact hc1 m (by omega)
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega, h2]; intro ⟨hbad, _⟩; cases hbad
      · rw [show m = k + 2 by omega, show 2 * (k + 2) = 2 * k + 4 by omega, h4]
        intro ⟨hbad, _⟩; cases hbad
    · rw [show 2 * (k + 2) + 1 = 2 * k + 5 by omega, h5]; intro ⟨_, hbad⟩; cases hbad
    · rw [show 2 * (k + 2) = 2 * k + 4 by omega, h4]; intro ⟨hbad, _⟩; cases hbad

/-- If a maximal ordered block in `x` (with `NoForbiddenPatterns x`) ends with `11`, then
`bfoRule x` contains a strictly longer ordered block. -/
theorem maximalOrderedBlock_not_end_11_step {n : ℕ} {x : Config n} (hx : NoForbiddenPatterns x)
    {i : ZMod n} {k : ℕ} (hmax : IsMaximalOrderedBlock x i k)
    (hk0 : x (i + (2 * k : ℕ)) = true) (hk1 : x (i + (2 * k + 1 : ℕ)) = true) :
    ∃ i' k', k < k' ∧ IsOrderedBlock (bfoRule x) i' k' := by
  rcases hmax.1 with ⟨hk_ge, hc1x, ⟨hi0, hi1⟩, _, hc3x⟩
  have hxm1 : x (i + (2 * k - 1 : ℕ)) = true := by
    rcases Nat.eq_or_lt_of_le hk_ge with rfl | hk2
    · simpa using hi1
    · have hc1_prev := hc1x (k - 1) (by omega)
      rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega,
        show 2 * (k - 1) = 2 * k - 2 by omega] at hc1_prev
      cases hv : x (i + (2 * k - 1 : ℕ)) with
      | true => rfl
      | false =>
        cases hv2 : x (i + (2 * k - 2 : ℕ)) with
        | false => exact absurd ⟨hv2, hv, hk0, hk1⟩ (maximalOrderedBlock_not_end_0011 hx hmax)
        | true => exact absurd ⟨hv2, hv⟩ hc1_prev
  have hx2 : x (i + (2 * k + 2 : ℕ)) = false := hc3x ⟨hk0, hk1⟩
  have hx3 : x (i + (2 * k + 3 : ℕ)) = true := by
    by_contra hnot; have hx3f := Bool.eq_false_iff.mpr hnot
    apply isMaximalOrderedBlock_not_succ_right hmax; refine ⟨by omega, ?_, ⟨hi0, hi1⟩, ?_, ?_⟩
    · intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega, hx2]; intro ⟨h, _⟩; cases h
      · exact hc1x m (by omega)
    · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hx3f]; intro ⟨_, h⟩; cases h
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, hx2]; intro ⟨h, _⟩; cases h
  let j := i + (2 * k + 2 : ℕ)
  have hxm3' : x (j - 3) = true := by
    rw [show j - 3 = i + (2 * k - 1 : ℕ) by
      simp only [j]; rw [sub_eq_iff_eq_add, add_assoc]
      congr 1; push_cast [show 2 * k + 2 = (2 * k - 1) + 3 by omega]; ring]; exact hxm1
  have hxm2' : x (j - 2) = true := by
    rw [show j - 2 = i + (2 * k : ℕ) by
      simp only [j]; rw [sub_eq_iff_eq_add, add_assoc]; congr 1; push_cast; ring]; exact hk0
  have hxm1' : x (j - 1) = true := by
    rw [show j - 1 = i + (2 * k + 1 : ℕ) by
      simp only [j]; rw [sub_eq_iff_eq_add, add_assoc]; congr 1; push_cast; ring]; exact hk1
  have hx1' : x (j + 1) = true := by
    rw [show j + 1 = i + (2 * k + 3 : ℕ) by simp only [j, add_assoc]; norm_cast]; exact hx3
  have hy0 : bfoRule x j = false := by
    refine bfoRule_eq_false_of_false_at hx2 ?_ ?_ ?_ ?_ ?_
    · rw [at1_cyclicWindow, hx1']; simp
    · rw [at2_cyclicWindow, hxm1']; simp
    · rw [at3_cyclicWindow, hxm3']; simp
    · rw [at4_cyclicWindow, hxm1']; simp
    · rw [at7_cyclicWindow, hxm3']; simp
  have hy1 : bfoRule x (j + 1) = false := by
    cases hx2' : x (j + 2) with
    | false =>
      refine bfoRule_eq_false_of_at10 hx1' ?_
      rw [at10_cyclicWindow, show j + 1 - 4 = j - 3 by ring, show j + 1 - 3 = j - 2 by ring,
        show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring,
        show j + 1 + 1 = j + 2 by ring, hxm3', hxm2', hxm1', hx2, hx1', hx2']; rfl
    | true =>
      cases hx3' : x (j + 3) with
      | false =>
        refine bfoRule_eq_false_of_at5 hx1' ?_
        rw [at5_cyclicWindow, show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
          show j + 1 + 2 = j + 3 by ring, hx2, hx1', hx2', hx3']; rfl
      | true =>
        refine bfoRule_eq_false_of_at11 hx1' ?_
        rw [at11_cyclicWindow, show j + 1 - 4 = j - 3 by ring, show j + 1 - 3 = j - 2 by ring,
          show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring,
          show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring,
          hxm3', hxm2', hxm1', hx2, hx1', hx2', hx3']; rfl
  have hc1 := orderedBlock_step_c1 hx hmax.1
  by_cases hstart : bfoRule x i = false ∧ bfoRule x (i + 1) = true
  · refine ⟨i, k + 1, Nat.lt_succ_self k, by omega, ?_, hstart, ?_, ?_⟩
    · intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega, show i + (2 * k + 2 : ℕ) = j from rfl, hy0]
        intro ⟨h, _⟩; cases h
      · exact hc1 m (by omega)
    · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
        show i + (2 * k + 3 : ℕ) = j + 1 by simp only [j, add_assoc]; norm_cast, hy1]
      intro ⟨_, h⟩; cases h
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, show i + (2 * k + 2 : ℕ) = j from rfl, hy0]
      intro ⟨h, _⟩; cases h
  · have hleft := orderedBlock_step_left hx hmax.1 hstart
    refine ⟨i - 2, k + 2, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rcases m with _ | m'
      · rw [mul_zero, Nat.cast_zero, add_zero, zero_add,
          show i - 2 + (1 : ℕ) = i - 1 by push_cast; ring, hleft.1]; intro ⟨h, _⟩; cases h
      · rcases Nat.eq_or_lt_of_le hm with hmk | hlt
        · rw [show m' = k + 1 by omega,
            show i - 2 + (2 * (k + 1 + 1) : ℕ) = j by simp only [j]; push_cast; ring, hy0]
          intro ⟨h, _⟩; cases h
        · have hsub := hc1 m' (by omega)
          rw [show i - 2 + (2 * (m' + 1) : ℕ) = i + (2 * m' : ℕ) by push_cast; ring,
            show i - 2 + (2 * (m' + 1) + 1 : ℕ) = i + (2 * m' + 1 : ℕ) by push_cast; ring]
          exact hsub
    · rw [show i - 2 + 1 = i - 1 by ring]; exact ⟨hleft.1, hleft.2.1⟩
    · rw [show i - 2 + (2 * (k + 2) + 1 : ℕ) = j + 1 by simp only [j]; push_cast; ring, hy1]
      intro ⟨_, h⟩; cases h
    · rw [show i - 2 + (2 * (k + 2) : ℕ) = j by simp only [j]; push_cast; ring, hy0]
      intro ⟨h, _⟩; cases h

end AlternatingAndMaximalBlocks

/-! ### Non-persistence of ordered blocks and box/mixed AT domains -/

section Snakes

private def IsEndBlock {n : ℕ} (l0 : ℕ) (x : Config n) (i : ZMod n) (m : ℕ) : Prop :=
  AlwaysNoForbidden x ∧ IsOrderedBlock x i l0 ∧ m ≤ l0 ∧
    ∀ r : ℕ, m < r → r ≤ l0 → x (i + (2 * r : ℕ)) = false ∧ x (i + (2 * r + 1 : ℕ)) = false

private theorem isEndBlock_step_zero_tail {n : ℕ} {l0 : ℕ} {x : Config n} {i : ZMod n} {m : ℕ}
    (hend : IsEndBlock l0 x i m) : ∀ r : ℕ, m + 2 ≤ r → r ≤ l0 →
      bfoRule x (i + (2 * r : ℕ)) = false ∧ bfoRule x (i + (2 * r + 1 : ℕ)) = false := by
  intro r hr1 hr2; have hpr := hend.2.2.2 r (by omega) hr2
  have hpm := hend.2.2.2 (r - 1) (by omega) (by omega)
  exact ⟨bfoRule_eq_false_of_zero_window
      (by rw [show i + (2 * r : ℕ) - 2 = i + (2 * (r - 1) : ℕ) by
            rw [sub_eq_iff_eq_add]; push_cast [show 2 * r = 2 * (r - 1) + 2 by omega]; ring]
          exact hpm.1)
      (by rw [show i + (2 * r : ℕ) - 1 = i + (2 * (r - 1) + 1 : ℕ) by
            rw [sub_eq_iff_eq_add]; push_cast [show 2 * r = 2 * (r - 1) + 2 by omega]; ring]
          exact hpm.2) hpr.1,
    bfoRule_eq_false_of_zero_window
      (by rw [show i + (2 * r + 1 : ℕ) - 2 = i + (2 * (r - 1) + 1 : ℕ) by
            rw [sub_eq_iff_eq_add]; push_cast [show 2 * r + 1 = 2 * (r - 1) + 3 by omega]; ring]
          exact hpm.2)
      (by rw [show i + (2 * r + 1 : ℕ) - 1 = i + (2 * r : ℕ) by
            rw [sub_eq_iff_eq_add]; push_cast; ring]; exact hpr.1) hpr.2⟩

private theorem isEndBlock_y_ob {n : ℕ} {l0 : ℕ}
    (hmax_all : ∀ x : Config n, AlwaysNoForbidden x → ∀ i k, IsOrderedBlock x i k → k ≤ l0)
    {x : Config n} {i : ZMod n} (halw : AlwaysNoForbidden x) (hob : IsOrderedBlock x i l0) :
    IsOrderedBlock (bfoRule x) i l0 := by
  have hx : NoForbiddenPatterns x := by simpa using halw 0
  rcases orderedBlock_step hx hob with ⟨a, b, _, _, hob'⟩
  have hle := hmax_all (bfoRule x) (alwaysNoForbidden_bfoRule halw)
    (i - (2 * a : ℕ)) (l0 + a + b) hob'
  rw [show a = 0 by omega, show b = 0 by omega] at hob'
  simpa only [mul_zero, Nat.cast_zero, sub_zero, add_zero] using hob'

private theorem endBlock_not_11 {n : ℕ} {l0 : ℕ}
    (hmax_all : ∀ x : Config n, AlwaysNoForbidden x → ∀ i k, IsOrderedBlock x i k → k ≤ l0) :
    ∀ d : ℕ, ∀ (x : Config n) (i : ZMod n) (m : ℕ), l0 - m = d →
      IsEndBlock l0 x i m → x (i + (2 * m : ℕ)) = true → x (i + (2 * m + 1 : ℕ)) = true →
      False := by
  intro d; induction d with
  | zero =>
    intro x i m hd hend hx0 hx1
    have hml0 : m = l0 := by have := hend.2.2.1; omega
    rw [hml0] at hx0 hx1
    have xmax : IsMaximalOrderedBlock x i l0 := ⟨hend.2.1, fun ⟨i', k', _, hob', hlt, _, _⟩ ↦
      absurd (hmax_all x hend.1 i' k' hob') (by omega)⟩
    have hnf : NoForbiddenPatterns x := by simpa using hend.1 0
    rcases maximalOrderedBlock_not_end_11_step hnf xmax hx0 hx1 with ⟨i', k', hlt, hob'⟩
    exact absurd (hmax_all (bfoRule x) (alwaysNoForbidden_bfoRule hend.1) i' k' hob') (by omega)
  | succ d' ih =>
    intro x i m hd hend hx0 hx1
    have hml0 : m < l0 := by omega
    have hnf : NoForbiddenPatterns x := by simpa using hend.1 0
    rcases m with _ | m'
    · simp only [mul_zero, Nat.cast_zero, add_zero] at hx0; rw [hend.2.1.2.2.1.1] at hx0; cases hx0
    · have h01 := hend.2.2.2 (m' + 2) (by omega) (by omega)
      let q := i + (2 * (m' + 2) : ℕ)
      have hq1 : q + 1 = i + (2 * (m' + 2) + 1 : ℕ) := by simp only [q, add_assoc]; norm_cast
      have hq0_f : x q = false := h01.1
      have hq1_f : x (q + 1) = false := by rw [hq1]; exact h01.2
      have hqm2 : x (q - 2) = true := by
        rw [show q - 2 = i + (2 * (m' + 1) : ℕ) by
          simp only [q]; rw [sub_eq_iff_eq_add]; push_cast; ring]; exact hx0
      have hqm1 : x (q - 1) = true := by
        rw [show q - 1 = i + (2 * (m' + 1) + 1 : ℕ) by
          simp only [q]; rw [sub_eq_iff_eq_add]; push_cast; ring]; exact hx1
      have hqm3 : x (q - 3) = true := by
        cases hv : x (q - 3) with
        | true => rfl
        | false =>
          cases hv4 : x (q - 4) with
          | false =>
            exfalso; apply no_001100_of_noForbidden hnf (q - 4)
            rw [show q - 4 + 1 = q - 3 by ring, show q - 4 + 2 = q - 2 by ring,
              show q - 4 + 3 = q - 1 by ring, show q - 4 + 4 = q by ring,
              show q - 4 + 5 = q + 1 by ring]; exact ⟨hv4, hv, hqm2, hqm1, hq0_f, hq1_f⟩
          | true =>
            exfalso; apply hend.2.1.2.1 m' (by omega)
            rw [show q - 4 = i + (2 * m' : ℕ) by
              simp only [q]; rw [sub_eq_iff_eq_add]; push_cast; ring] at hv4
            rw [show q - 3 = i + (2 * m' + 1 : ℕ) by
              simp only [q]; rw [sub_eq_iff_eq_add]; push_cast; ring] at hv
            exact ⟨hv4, hv⟩
      have hyq0 : bfoRule x q = true := by
        refine bfoRule_eq_true_of_at1 hq0_f ?_
        rw [at1_cyclicWindow, hqm3, hqm2, hqm1, hq0_f, hq1_f]; rfl
      have hyq1 : bfoRule x (q + 1) = true := by
        refine bfoRule_eq_true_of_at2 hq1_f ?_
        rw [at2_cyclicWindow, show q + 1 - 4 = q - 3 by ring, show q + 1 - 3 = q - 2 by ring,
          show q + 1 - 2 = q - 1 by ring, show q + 1 - 1 = q by ring,
          hqm3, hqm2, hqm1, hq0_f, hq1_f]; rfl
      rw [hq1] at hyq1
      exact ih (bfoRule x) i (m' + 2) (by omega)
        ⟨alwaysNoForbidden_bfoRule hend.1, isEndBlock_y_ob hmax_all hend.1 hend.2.1, by omega,
          fun r hr1 hr2 ↦ isEndBlock_step_zero_tail hend r (by omega) hr2⟩ hyq0 hyq1

private theorem endBlock_not_001 {n : ℕ} {l0 : ℕ}
    (hmax_all : ∀ x : Config n, AlwaysNoForbidden x → ∀ i k, IsOrderedBlock x i k → k ≤ l0)
    {x : Config n} {i : ZMod n} {m : ℕ} (hend : IsEndBlock l0 x i m) (hml0 : m < l0)
    (hm1 : x (i + (2 * m : ℕ) - 1) = false)
    (hx0 : x (i + (2 * m : ℕ)) = false) (hx1 : x (i + (2 * m + 1 : ℕ)) = true) : False := by
  have h01 := hend.2.2.2 (m + 1) (Nat.lt_succ_self m) (by omega)
  let q := i + (2 * (m + 1) : ℕ)
  have hq1 : q + 1 = i + (2 * (m + 1) + 1 : ℕ) := by simp only [q, add_assoc]; norm_cast
  have hq0_f : x q = false := h01.1
  have hq1_f : x (q + 1) = false := by rw [hq1]; exact h01.2
  have hqm3 : x (q - 3) = false := by
    rw [show q - 3 = i + (2 * m : ℕ) - 1 by simp only [q, sub_eq_iff_eq_add]; push_cast; ring]
    exact hm1
  have hqm2 : x (q - 2) = false := by
    rw [show q - 2 = i + (2 * m : ℕ) by simp only [q, sub_eq_iff_eq_add]; push_cast; ring]
    exact hx0
  have hqm1 : x (q - 1) = true := by
    rw [show q - 1 = i + (2 * m + 1 : ℕ) by simp only [q, sub_eq_iff_eq_add]; push_cast; ring]
    exact hx1
  have hyq0 : bfoRule x q = true := by
    refine bfoRule_eq_true_of_at3 hq0_f ?_
    rw [at3_cyclicWindow, hqm3, hqm2, hqm1, hq0_f, hq1_f]; rfl
  have hyq1 : bfoRule x (q + 1) = true := by
    refine bfoRule_eq_true_of_at4 hq1_f ?_
    rw [at4_cyclicWindow, show q + 1 - 4 = q - 3 by ring, show q + 1 - 3 = q - 2 by ring,
      show q + 1 - 2 = q - 1 by ring, show q + 1 - 1 = q by ring,
      hqm3, hqm2, hqm1, hq0_f, hq1_f]; rfl
  rw [hq1] at hyq1
  exact endBlock_not_11 hmax_all (l0 - (m + 1)) (bfoRule x) i (m + 1) rfl
    ⟨alwaysNoForbidden_bfoRule hend.1, isEndBlock_y_ob hmax_all hend.1 hend.2.1, by omega,
      fun r hr1 hr2 ↦ isEndBlock_step_zero_tail hend r (by omega) hr2⟩ hyq0 hyq1

private theorem endBlock_01_step {n : ℕ} (hn : Odd n) {l0 : ℕ}
    (hmax_all : ∀ x : Config n, AlwaysNoForbidden x → ∀ i k, IsOrderedBlock x i k → k ≤ l0) :
    ∀ m : ℕ, ∀ (x : Config n) (i : ZMod n), IsEndBlock l0 x i m → m < l0 →
      ¬ (x (i + (2 * m : ℕ)) = false ∧ x (i + (2 * m + 1 : ℕ)) = false) → False := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x i hend hml0 hne
    have hnf : NoForbiddenPatterns x := by simpa using hend.1 0
    have hm_01 : x (i + (2 * m : ℕ)) = false ∧ x (i + (2 * m + 1 : ℕ)) = true := by
      cases hx0 : x (i + (2 * m : ℕ)) with
      | true =>
        cases hx1 : x (i + (2 * m + 1 : ℕ)) with
        | true =>
          exact absurd hx1 (fun h1 ↦ endBlock_not_11 hmax_all (l0 - m) x i m rfl hend hx0 h1)
        | false => exact absurd ⟨hx0, hx1⟩ (hend.2.1.2.1 m (by omega))
      | false =>
        cases hx1 : x (i + (2 * m + 1 : ℕ)) with
        | false => exact absurd ⟨hx0, hx1⟩ hne | true => exact ⟨rfl, rfl⟩
    let j := i + (2 * m : ℕ)
    have hx0 : x j = false := hm_01.1
    have hx1 : x (j + 1) = true := by
      simpa only [j, Nat.cast_add, Nat.cast_one, add_assoc] using hm_01.2
    have h01 := hend.2.2.2 (m + 1) (Nat.lt_succ_self m) (by omega)
    have hx2 : x (j + 2) = false := by
      rw [show j + 2 = i + (2 * (m + 1) : ℕ) by simp only [j]; push_cast; ring]; exact h01.1
    have hx3 : x (j + 3) = false := by
      rw [show j + 3 = i + (2 * (m + 1) + 1 : ℕ) by simp only [j]; push_cast; ring]; exact h01.2
    have hm1 : x (j - 1) = true := by
      cases hv : x (j - 1) with | true => rfl | false =>
        exact absurd hv (fun h ↦ endBlock_not_001 hmax_all hend hml0 h hm_01.1 hm_01.2)
    have hyob := isEndBlock_y_ob hmax_all hend.1 hend.2.1
    have hzero_y := isEndBlock_step_zero_tail hend
    have hy_next_0 : bfoRule x (j + 2) = false := by
      refine bfoRule_eq_false_of_false_at hx2 ?_ ?_ ?_ ?_ ?_
      · rw [at1_cyclicWindow, show j + 2 - 2 = j by ring, hx0]; simp
      · rw [at2_cyclicWindow, show j + 2 - 1 = j + 1 by ring, hx1]; simp
      · rw [at3_cyclicWindow, show j + 2 - 3 = j - 1 by ring, hm1]; simp
      · rw [at4_cyclicWindow, show j + 2 - 1 = j + 1 by ring, hx1]; simp
      · rw [at7_cyclicWindow, show j + 2 - 3 = j - 1 by ring, hm1]; simp
    have hy_next_1 : bfoRule x (j + 3) = false := by
      refine bfoRule_eq_false_of_false_at hx3 ?_ ?_ ?_ ?_ ?_
      · rw [at1_cyclicWindow, show j + 3 - 1 = j + 2 by ring, hx2]; simp
      · rw [at2_cyclicWindow, show j + 3 - 3 = j by ring, hx0]; simp
      · rw [at3_cyclicWindow, show j + 3 - 1 = j + 2 by ring, hx2]; simp
      · rw [at4_cyclicWindow, show j + 3 - 4 = j - 1 by ring, hm1]; simp
      · rw [at7_cyclicWindow, show j + 3 - 1 = j + 2 by ring, hx2]; simp
    have hend_y : IsEndBlock l0 (bfoRule x) i m := by
      refine ⟨alwaysNoForbidden_bfoRule hend.1, hyob, hend.2.2.1, fun r hr1 hr2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le (show m + 1 ≤ r by omega) with rfl | hgt
      · refine ⟨?_, ?_⟩
        · rwa [show i + (2 * (m + 1) : ℕ) = j + 2 by simp only [j]; push_cast; ring]
        · rwa [show i + (2 * (m + 1) + 1 : ℕ) = j + 3 by simp only [j]; push_cast; ring]
      · exact hzero_y r (by omega) hr2
    have hy_j0_of_t : x (j - 2) = true → bfoRule x j = false := fun hm2 ↦ by
      refine bfoRule_eq_false_of_false_at hx0 ?_ ?_ ?_ ?_ ?_
      · rw [at1_cyclicWindow, hx1]; simp
      · rw [at2_cyclicWindow, hm1]; simp
      · rw [at3_cyclicWindow, hm2]; simp
      · rw [at4_cyclicWindow, hm1]; simp
      · rw [at7_cyclicWindow, hm2]; simp
    have hy_j1_of_x : (x (j - 3) = false ∨ x (j - 2) = false) → bfoRule x (j + 1) = true := by
      intro hor; refine bfoRule_eq_true_of_true_at hx1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [at5_cyclicWindow, show j + 1 + 1 = j + 2 by ring, hx2]; simp
      · rw [at6_cyclicWindow, show j + 1 - 1 = j by ring, hx0]; simp
      · rw [at8_cyclicWindow, show j + 1 - 2 = j - 1 by ring, hm1]; simp
      · rw [at9_cyclicWindow, show j + 1 - 1 = j by ring, hx0]; simp
      · rcases hor with h | h
        · rw [at10_cyclicWindow, show j + 1 - 4 = j - 3 by ring, h]; simp
        · rw [at10_cyclicWindow, show j + 1 - 3 = j - 2 by ring, h]; simp
      · rcases hor with h | h
        · rw [at11_cyclicWindow, show j + 1 - 4 = j - 3 by ring, h]; simp
        · rw [at11_cyclicWindow, show j + 1 - 3 = j - 2 by ring, h]; simp
      · rw [at12_cyclicWindow, show j + 1 - 1 = j by ring, hx0]; simp
    cases hm2 : x (j - 2) with
    | false =>
      cases hm3 : x (j - 3) with
      | false =>
        apply hnf.2.1 (j - 3)
        rw [hasD78_def, show j - 3 + 1 = j - 2 by ring, show j - 3 + 2 = j - 1 by ring,
          show j - 3 + 3 = j by ring, show j - 3 + 4 = j + 1 by ring,
          show j - 3 + 5 = j + 2 by ring]; exact ⟨hm3, hm2, hm1, hx0, hx1, hx2⟩
      | true =>
        have hm4 : x (j - 4) = true := by
          cases hm4v : x (j - 4) with | true => rfl | false =>
            exfalso; apply no_010101_of_noForbidden hn hnf (j - 4)
            rw [show j - 4 + 1 = j - 3 by ring, show j - 4 + 2 = j - 2 by ring,
              show j - 4 + 3 = j - 1 by ring, show j - 4 + 4 = j by ring,
              show j - 4 + 5 = j + 1 by ring]; exact ⟨hm4v, hm3, hm2, hm1, hx0, hx1⟩
        have hm5 : x (j - 5) = true := by
          cases hm5v : x (j - 5) with | true => rfl | false =>
            exfalso; apply hnf.1 (j - 5)
            rw [hasD56r_def, hasD56_def, show j - 5 + 1 = j - 4 by ring,
              show j - 5 + 2 = j - 3 by ring, show j - 5 + 3 = j - 2 by ring,
              show j - 5 + 4 = j - 1 by ring, show j - 5 + 5 = j by ring,
              show j - 5 + 6 = j + 1 by ring]
            refine ⟨⟨hm5v, hm4, hm3, hm2⟩, ?_⟩
            intro ⟨_, _, hbad⟩; rw [hx1] at hbad; cases hbad
        have hy_jm1 : bfoRule x (j - 1) = false := by
          refine bfoRule_eq_false_of_at10 hm1 ?_
          rw [at10_cyclicWindow, show j - 1 - 4 = j - 5 by ring, show j - 1 - 3 = j - 4 by ring,
            show j - 1 - 2 = j - 3 by ring, show j - 1 - 1 = j - 2 by ring,
            show j - 1 + 1 = j by ring, hm5, hm4, hm3, hm2, hm1, hx0]; rfl
        have hy_j0 : bfoRule x j = false := by
          refine bfoRule_eq_false_of_false_at hx0 ?_ ?_ ?_ ?_ ?_
          · rw [at1_cyclicWindow, hx1]; simp
          · rw [at2_cyclicWindow, hm2]; simp
          · rw [at3_cyclicWindow, hm3]; simp
          · rw [at4_cyclicWindow, hm2]; simp
          · rw [at7_cyclicWindow, hm3]; simp
        exact endBlock_not_001 hmax_all hend_y hml0 hy_jm1 hy_j0
          (by simpa only [j, Nat.cast_add, Nat.cast_one, add_assoc] using hy_j1_of_x (Or.inr hm2))
    | true =>
      cases hm3 : x (j - 3) with
      | true =>
        have hy_j0 := hy_j0_of_t hm2
        have hy_j1 : bfoRule x (j + 1) = false := by
          refine bfoRule_eq_false_of_at10 hx1 ?_
          rw [at10_cyclicWindow, show j + 1 - 4 = j - 3 by ring, show j + 1 - 3 = j - 2 by ring,
            show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring,
            show j + 1 + 1 = j + 2 by ring, hm3, hm2, hm1, hx0, hx1, hx2]; rfl
        rcases m with _ | m'
        · simp only [j, mul_zero, Nat.cast_zero, add_zero] at hy_j1
          rw [hyob.2.2.1.2] at hy_j1; cases hy_j1
        · let T' : Finset ℕ := (Finset.range (m' + 1)).filter fun r ↦
            ¬ (bfoRule x (i + (2 * r : ℕ)) = false ∧ bfoRule x (i + (2 * r + 1 : ℕ)) = false)
          have h0_mem : 0 ∈ T' := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by
              simp only [mul_zero, Nat.cast_zero, add_zero, zero_add, Nat.cast_one,
                hyob.2.2.1.2]; intro ⟨_, h⟩; cases h⟩
          let m'' := T'.max' ⟨0, h0_mem⟩
          have hm''_mem := Finset.max'_mem T' ⟨0, h0_mem⟩
          have hm''_lt : m'' < m' + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm''_mem).1
          refine ih m'' hm''_lt (bfoRule x) i
            ⟨alwaysNoForbidden_bfoRule hend.1, hyob, by omega, fun r hr1 hr2 ↦ ?_⟩
            (by omega) (Finset.mem_filter.mp hm''_mem).2
          rcases Nat.lt_trichotomy r (m' + 1) with hlt | rfl | hgt
          · by_contra hnot
            have hle := Finset.le_max' T' r
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnot⟩); omega
          · exact ⟨hy_j0, by simpa only [j, Nat.cast_add, Nat.cast_one, add_assoc] using hy_j1⟩
          · exact hend_y.2.2.2 r (by omega) hr2
      | false =>
        have hy_jm1 : bfoRule x (j - 1) = false := by
          refine bfoRule_eq_false_of_at6 hm1 ?_
          rw [at6_cyclicWindow, show j - 1 - 2 = j - 3 by ring, show j - 1 - 1 = j - 2 by ring,
            show j - 1 + 1 = j by ring, hm3, hm2, hm1, hx0]; rfl
        exact endBlock_not_001 hmax_all hend_y hml0 hy_jm1 (hy_j0_of_t hm2)
          (by simpa only [j, Nat.cast_add, Nat.cast_one, add_assoc] using hy_j1_of_x (Or.inl hm3))

/-- On an odd-length cyclic grid, a configuration whose entire `bfoRule` orbit avoids all
forbidden patterns cannot contain any ordered block. -/
theorem no_orderedBlock_of_alwaysNoForbidden {n : ℕ} (hn : Odd n) {x0 : Config n}
    (halw : AlwaysNoForbidden x0) (i0 : ZMod n) (k0 : ℕ) : ¬ IsOrderedBlock x0 i0 k0 := by
  classical
  intro hob0
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦
    ∃ (x : Config n) (i : ZMod n), AlwaysNoForbidden x ∧ IsOrderedBlock x i k
  have hk0_le := orderedBlock_length_le_of_odd hn x0 i0 k0 hob0
  have hk0_mem : k0 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x0, i0, halw, hob0⟩
  let l0 := S.max' ⟨k0, hk0_mem⟩
  have hmax_all : ∀ x : Config n, AlwaysNoForbidden x → ∀ i k, IsOrderedBlock x i k → k ≤ l0 := by
    intro x hx i k hob; have hk_le := orderedBlock_length_le_of_odd hn x i k hob
    exact Finset.le_max' S k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x, i, hx, hob⟩)
  rcases (Finset.mem_filter.mp (Finset.max'_mem S ⟨k0, hk0_mem⟩)).2 with ⟨x, i, hx, hob⟩
  have hx_max : IsMaximalOrderedBlock x i l0 := ⟨hob, fun ⟨i', k', _, hob', hlt, _, _⟩ ↦
    absurd (hmax_all x hx i' k' hob') (by omega)⟩
  have hx_not11 : ¬ (x (i + (2 * l0 : ℕ)) = true ∧ x (i + (2 * l0 + 1 : ℕ)) = true) := by
    rintro ⟨h0, h1⟩; have hnf : NoForbiddenPatterns x := by simpa using hx 0
    rcases maximalOrderedBlock_not_end_11_step hnf hx_max h0 h1 with ⟨i', k', hlt, hob'⟩
    exact absurd (hmax_all (bfoRule x) (alwaysNoForbidden_bfoRule hx) i' k' hob') (by omega)
  let T : Finset ℕ := (Finset.range l0).filter fun m ↦
    ¬ (x (i + (2 * m : ℕ)) = false ∧ x (i + (2 * m + 1 : ℕ)) = false)
  have h0_mem : 0 ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hob.1, by simp [hob.2.2.1.2]⟩
  let m := T.max' ⟨0, h0_mem⟩; have hm_mem := Finset.max'_mem T ⟨0, h0_mem⟩
  have hml0 : m < l0 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have htail : ∀ r : ℕ, m < r → r ≤ l0 →
      x (i + (2 * r : ℕ)) = false ∧ x (i + (2 * r + 1 : ℕ)) = false := by
    intro r hmr hrl
    rcases Nat.eq_or_lt_of_le hrl with rfl | hlt
    · cases hx0 : x (i + (2 * l0 : ℕ)) with
      | true =>
        cases hx1 : x (i + (2 * l0 + 1 : ℕ)) with
        | true => exact absurd ⟨hx0, hx1⟩ hx_not11
        | false => exact absurd ⟨hx0, hx1⟩ (hob.2.1 l0 le_rfl)
      | false =>
        cases hx1 : x (i + (2 * l0 + 1 : ℕ)) with
        | false => exact ⟨rfl, rfl⟩ | true => exact absurd ⟨hx0, hx1⟩ hob.2.2.2.1
    · by_contra hnot
      have hle := Finset.le_max' T r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnot⟩)
      omega
  exact endBlock_01_step hn hmax_all m x i ⟨hx, hob, le_of_lt hml0, htail⟩ hml0
    (Finset.mem_filter.mp hm_mem).2

private theorem isOrderedBlock_one_of_0100 {n : ℕ} {x : Config n} {q : ZMod n}
    (h0 : x q = false) (h1 : x (q + 1) = true)
    (h2 : x (q + 2) = false) (h3 : x (q + 3) = false) : IsOrderedBlock x q 1 := by
  refine ⟨le_rfl, ?_, ⟨h0, h1⟩, ?_, ?_⟩
  · intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rw [show q + (2 * 1 : ℕ) = q + 2 by push_cast; ring, h2]; intro ⟨h, _⟩; cases h
    · rw [show m = 0 by omega]; simp [h0]
  · rw [show q + (2 * 1 + 1 : ℕ) = q + 3 by push_cast; ring, h3]; intro ⟨_, h⟩; cases h
  · rw [show q + (2 * 1 : ℕ) = q + 2 by push_cast; ring, h2]; intro ⟨h, _⟩; cases h

/-- On an odd-length cyclic grid, if the entire `bfoRule` orbit of `x` avoids all forbidden
patterns, then `x` contains none of `D₅,₆ᵇ`, `D₉,₁₀ᵇ`, `D₉,₁₀ʳᵇ`, `D₉,₁₁`, or `D₉,₁₂ᵇ`. -/
theorem no_forbidden_box_domains_of_alwaysNoForbidden {n : ℕ} (hn : Odd n) {x : Config n}
    (halw : AlwaysNoForbidden x) (p : ZMod n) :
    ¬ HasD56b x p ∧ ¬ HasD910b x p ∧ ¬ HasD910rb x p ∧ ¬ HasD911 x p ∧ ¬ HasD912b x p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [hasD56b_def, hasD56_def] at h; rcases h with ⟨⟨_, _, _, h3⟩, h4, h5, h6⟩
    exact no_orderedBlock_of_alwaysNoForbidden hn halw (p + 3) 1 (isOrderedBlock_one_of_0100 h3
      (by rw [show p + 3 + 1 = p + 4 by ring]; exact h4)
      (by rw [show p + 3 + 2 = p + 5 by ring]; exact h5)
      (by rw [show p + 3 + 3 = p + 6 by ring]; exact h6))
  · intro h; rw [hasD910b_def, hasD910_def] at h; rcases h with ⟨⟨_, _, _, h3, h4, h5⟩, h6⟩
    exact no_orderedBlock_of_alwaysNoForbidden hn halw (p + 3) 1 (isOrderedBlock_one_of_0100 h3
      (by rw [show p + 3 + 1 = p + 4 by ring]; exact h4)
      (by rw [show p + 3 + 2 = p + 5 by ring]; exact h5)
      (by rw [show p + 3 + 3 = p + 6 by ring]; exact h6))
  · intro h; rw [hasD910rb_def, hasD910_def] at h; rcases h with ⟨⟨_, _, _, _, _, h5⟩, h6, h7, h8⟩
    exact no_orderedBlock_of_alwaysNoForbidden hn halw (p + 5) 1 (isOrderedBlock_one_of_0100 h5
      (by rw [show p + 5 + 1 = p + 6 by ring]; exact h6)
      (by rw [show p + 5 + 2 = p + 7 by ring]; exact h7)
      (by rw [show p + 5 + 3 = p + 8 by ring]; exact h8))
  · intro h; rw [hasD911_def] at h; rcases h with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hy1 : bfoRule x (p + 1) = false := by
      refine bfoRule_eq_false_of_at9 h1 ?_
      rw [at9_cyclicWindow, show p + 1 - 1 = p by ring, show p + 1 + 1 = p + 2 by ring,
        show p + 1 + 2 = p + 3 by ring, show p + 1 + 3 = p + 4 by ring, h0, h1, h2, h3, h4]; rfl
    have hy2 : bfoRule x (p + 2) = true := by
      refine bfoRule_eq_true_of_true_at h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [at5_cyclicWindow, show p + 2 + 2 = p + 4 by ring, h4]; simp
      · rw [at6_cyclicWindow, show p + 2 - 2 = p by ring, h0]; simp
      · rw [at8_cyclicWindow, show p + 2 - 2 = p by ring, h0]; simp
      · rw [at9_cyclicWindow, show p + 2 + 2 = p + 4 by ring, h4]; simp
      · rw [at10_cyclicWindow, show p + 2 - 1 = p + 1 by ring, h1]; simp
      · rw [at11_cyclicWindow, show p + 2 - 1 = p + 1 by ring, h1]; simp
      · rw [at12_cyclicWindow, show p + 2 + 4 = p + 6 by ring, h6]; simp
    have hy3 : bfoRule x (p + 3) = false := by
      refine bfoRule_eq_false_of_false_at h3 ?_ ?_ ?_ ?_ ?_
      · rw [at1_cyclicWindow, show p + 3 + 1 = p + 4 by ring, h4]; simp
      · rw [at2_cyclicWindow, show p + 3 - 1 = p + 2 by ring, h2]; simp
      · rw [at3_cyclicWindow, show p + 3 - 3 = p by ring, h0]; simp
      · rw [at4_cyclicWindow, show p + 3 - 1 = p + 2 by ring, h2]; simp
      · rw [at7_cyclicWindow, show p + 3 - 3 = p by ring, h0]; simp
    have hy4 : bfoRule x (p + 4) = false := by
      refine bfoRule_eq_false_of_at11 h4 ?_
      rw [at11_cyclicWindow, show p + 4 - 4 = p by ring, show p + 4 - 3 = p + 1 by ring,
        show p + 4 - 2 = p + 2 by ring, show p + 4 - 1 = p + 3 by ring,
        show p + 4 + 1 = p + 5 by ring, show p + 4 + 2 = p + 6 by ring,
        h0, h1, h2, h3, h4, h5, h6]; rfl
    exact no_orderedBlock_of_alwaysNoForbidden hn (alwaysNoForbidden_bfoRule halw) (p + 1) 1
      (isOrderedBlock_one_of_0100 hy1 (by rw [show p + 1 + 1 = p + 2 by ring]; exact hy2)
        (by rw [show p + 1 + 2 = p + 3 by ring]; exact hy3)
        (by rw [show p + 1 + 3 = p + 4 by ring]; exact hy4))
  · intro h; rw [hasD912b_def, hasD912_def] at h; rcases h with ⟨⟨_, _, _, _, _, _, h6⟩, h7, h8, h9⟩
    exact no_orderedBlock_of_alwaysNoForbidden hn halw (p + 6) 1 (isOrderedBlock_one_of_0100 h6
      (by rw [show p + 6 + 1 = p + 7 by ring]; exact h7)
      (by rw [show p + 6 + 2 = p + 8 by ring]; exact h8)
      (by rw [show p + 6 + 3 = p + 9 by ring]; exact h9))

end Snakes

end Papers.arxiv_2501_08684
