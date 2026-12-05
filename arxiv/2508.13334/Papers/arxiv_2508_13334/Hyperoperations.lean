module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "A higher arithmetic on
   the ordinals", arXiv:2508.13334, https://arxiv.org/abs/2508.13334v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Hyperoperation
public import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Hyperoperations and Transfinite Ordinal Arithmetic

This module formalizes Sections 2 and 3 of Adrian Ducourtial's paper *A higher arithmetic on the
ordinals* (`arXiv:2508.13334` v3, lines 35–152), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2508_13334.rightIter`, `rightIter_one_eq`, `zero_unique_rightId_add`:
  rightward iteration of a binary operation on `ℕ` from its right identity, showing that `1` is
  a right identity of the derived operation and `0` is the unique right identity of addition.
* `natHyperop`, `natHyperop_zero`, `natHyperop_one_zero`, `natHyperop_zero_of_two_le`,
  `natHyperop_succ_eq`, `natHyperop_succ_eq_rightIter`, `natHyperop_rightId`,
  `eq_natHyperop_of_spec`: 0-indexed hyperoperation sequence
  `[a, b]_n = hyperoperation (n + 1) a b`, its characterization via `rightIter`, and uniqueness.
* `natHyperop_one_and_two`: identification of `natHyperop 1` and `natHyperop 2` with natural
  number multiplication and exponentiation.
* `leftIter`, `leftIter_one_eq`, `leftIter_add_zero`, `leftIter_mul_one`,
  `not_exists_leftId_pow`: leftward iteration and non-existence of a left identity for natural
  number exponentiation.
* `ordLimsup`, `ordLiminf`, `HasOrdLimit`: ordinal limit supremum, limit infimum, and limit
  existence for `γ`-sequences, together with monotonicity, eventual constancy, and cofinal `0`–`1`
  oscillation criteria.
* `paperMul`, `paperMul_limit`, `paperMul_limit_limsup`, `paperMul_hasOrdLimit`,
  `paperMul_eq_mul`: transfinite recursive ordinal multiplication via limits (`ordLiminf` /
  `ordLimsup`) and unconditional agreement with `α * β`.
* `paperOpow`, `paperOpow_limit`, `paperOpow_limit_limsup`, `paperOpow_hasOrdLimit`,
  `paperOpow_eq_opow`: transfinite recursive ordinal exponentiation via limits, proving limit
  existence for all bases (including `α = 0`) and unconditional agreement with `α ^ β`.
* `naiveOrdinalMul`, `naiveOrdinalMul_limit`, `naiveOrdinalMul_limit_limsup`,
  `naiveOrdinalMul_hasOrdLimit`, `naiveOrdinalMul_natCast`, `naiveOrdinalMul_omega0`,
  `naiveOrdinalMul_omega0_add_one`, `naiveOrdinalMul_eq_of_omega0_le`: the naive transfinite
  extension of hyperoperation multiplication and its collapse to `α * ω` for all `β ≥ ω`.

## Source correspondence

* Section 2 (`main.tex`, lines 35–113): `rightIter`, `rightIter_one_eq`,
  `zero_unique_rightId_add`, Definition `\label{hypop}` (`natHyperop` and
  `eq_natHyperop_of_spec`), `natHyperop_succ_eq_rightIter`, `natHyperop_rightId`,
  `natHyperop_one_and_two` (lines 70–76), `leftIter`, and `not_exists_leftId_pow` (lines 104–106).
* Section 3 (`main.tex`, lines 114–152): `ordLimsup`, `ordLiminf`, and `HasOrdLimit` (lines
  117–121); `paperMul` and `paperOpow` matching the recursive definitions using limits (lines
  123–136), where `v3`'s limit formulation yields `paperOpow α β = α ^ β` unconditionally
  (including at `α = 0` for limit `β`); `naiveOrdinalMul` and its collapse lemmas (lines
  142–150).

## Formalization notes

See `Papers/arxiv_2508_13334/README.md` (`## Formalization Notes`) for the prose indexing note on
line 142 of `main.tex` (`naiveOrdinalMul`).
-/

public section

namespace Papers.arxiv_2508_13334

open scoped Ordinal

universe u

/-! ### Section 2: Hyperoperations -/

/-- Rightward iteration of a binary operation `op : ℕ → ℕ → ℕ` starting from a right identity `e`,
satisfying `rightIter op e a 0 = e` and `rightIter op e a (b + 1) = op a (rightIter op e a b)`. -/
def rightIter (op : ℕ → ℕ → ℕ) (e : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => e
  | a, b + 1 => op a (rightIter op e a b)

/-- Base evaluation of `rightIter` at `b = 0`. -/
@[simp, grind =]
theorem rightIter_zero (op : ℕ → ℕ → ℕ) (e a : ℕ) : rightIter op e a 0 = e := by
  conv_lhs => unfold rightIter

/-- Successor evaluation of `rightIter` at `b + 1`. -/
@[simp, grind =]
theorem rightIter_succ (op : ℕ → ℕ → ℕ) (e a b : ℕ) :
    rightIter op e a (b + 1) = op a (rightIter op e a b) := by
  conv_lhs => unfold rightIter

/-- If `e` is a right identity of `op`, then `1` is a right identity of `rightIter op e`. -/
theorem rightIter_one_eq {op : ℕ → ℕ → ℕ} {e : ℕ} (he : ∀ a : ℕ, op a e = a) (a : ℕ) :
    rightIter op e a 1 = a := by
  rw [rightIter_succ, rightIter_zero, he]

/-- `0` is the unique right identity element for natural number addition. -/
theorem zero_unique_rightId_add : ∀ e : ℕ, (∀ a : ℕ, a + e = a) ↔ e = 0 := fun e ↦
  ⟨fun h ↦ by simpa using h 0, fun h a ↦ by simp [h]⟩

/-- The 0-indexed hyperoperation sequence `[a, b]_n` on natural numbers, defined as a transparent
wrapper around Mathlib's `hyperoperation (n + 1) a b`. -/
abbrev natHyperop (n a b : ℕ) : ℕ := hyperoperation (n + 1) a b

/-- The `0`-th hyperoperation is natural number addition. -/
theorem natHyperop_zero (a b : ℕ) : natHyperop 0 a b = a + b :=
  hyperoperation_one a b

/-- Base case of the first hyperoperation: `natHyperop 1 a 0 = 0`. -/
theorem natHyperop_one_zero (a : ℕ) : natHyperop 1 a 0 = 0 := by
  rw [natHyperop, hyperoperation_two, Nat.mul_zero]

/-- Base case of the `n`-th hyperoperation for `2 ≤ n`: `natHyperop n a 0 = 1`. -/
theorem natHyperop_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : ℕ) : natHyperop n a 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hyperoperation_ge_three_eq_one k a

/-- Successor step of the 0-indexed hyperoperation hierarchy. -/
theorem natHyperop_succ_eq (n a b : ℕ) :
    natHyperop (n + 1) a (b + 1) = natHyperop n a (natHyperop (n + 1) a b) :=
  hyperoperation_recursion (n + 1) a b

/-- For every `n`, `natHyperop (n + 1)` is the rightward iteration of `natHyperop n` starting from
its right identity (`0` when `n = 0`, and `1` when `n ≠ 0`). -/
theorem natHyperop_succ_eq_rightIter (n : ℕ) :
    natHyperop (n + 1) = rightIter (natHyperop n) (if n = 0 then 0 else 1) := by
  ext a b
  induction b with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [natHyperop_one_zero]
    · rw [natHyperop_zero_of_two_le (Nat.succ_le_succ hn) a, rightIter_zero,
        ite_eq_right_iff.2 (by omega)]
  | succ b ih =>
    rw [natHyperop_succ_eq, rightIter_succ, ih]

/-- The right identity of `natHyperop n` is `0` when `n = 0` and `1` otherwise. -/
theorem natHyperop_rightId (n a : ℕ) : natHyperop n a (if n = 0 then 0 else 1) = a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [natHyperop_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn)
    rw [ite_eq_right_iff.2 (by omega)]
    exact hyperoperation_ge_two_eq_self k a

/-- Uniqueness of the 0-indexed hyperoperation sequence: any family satisfying its four defining
equations agrees everywhere with `natHyperop`. -/
theorem eq_natHyperop_of_spec {H : ℕ → ℕ → ℕ → ℕ}
    (h0 : ∀ a b : ℕ, H 0 a b = a + b)
    (h1 : ∀ a : ℕ, H 1 a 0 = 0)
    (h2 : ∀ n : ℕ, 2 ≤ n → ∀ a : ℕ, H n a 0 = 1)
    (hsucc : ∀ n a b : ℕ, H (n + 1) a (b + 1) = H n a (H (n + 1) a b))
    (n a b : ℕ) :
    H n a b = natHyperop n a b := by
  induction n generalizing a b with
  | zero => exact (h0 a b).trans (natHyperop_zero a b).symm
  | succ m ihm =>
    induction b with
    | zero =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact (h1 a).trans (natHyperop_one_zero a).symm
      · exact (h2 (m + 1) (Nat.succ_le_succ hm) a).trans
          (natHyperop_zero_of_two_le (Nat.succ_le_succ hm) a).symm
    | succ b ihb =>
      rw [hsucc m a b, ihb, ihm, natHyperop_succ_eq]

/-- The first and second 0-indexed hyperoperations are natural number multiplication and
exponentiation. -/
theorem natHyperop_one_and_two (a b : ℕ) :
    natHyperop 1 a b = a * b ∧ natHyperop 2 a b = a ^ b := by
  have h1 (k : ℕ) : natHyperop 1 a k = a * k := by
    induction k with
    | zero => rw [natHyperop_one_zero, Nat.mul_zero]
    | succ k ih =>
      rw [natHyperop_succ_eq, natHyperop_zero, ih, Nat.mul_succ, Nat.add_comm]
  refine ⟨h1 b, ?_⟩
  induction b with
  | zero => rw [natHyperop_zero_of_two_le (le_refl 2), Nat.pow_zero]
  | succ b ih => rw [natHyperop_succ_eq, h1, ih, Nat.mul_comm, ← Nat.pow_succ]

/-- Leftward iteration of a binary operation `op : ℕ → ℕ → ℕ` from an initial value `e`,
satisfying `leftIter op e a 0 = e` and `leftIter op e a (b + 1) = op (leftIter op e a b) a`. -/
def leftIter (op : ℕ → ℕ → ℕ) (e : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => e
  | a, b + 1 => op (leftIter op e a b) a

/-- Base evaluation of `leftIter` at `b = 0`. -/
@[simp, grind =]
theorem leftIter_zero (op : ℕ → ℕ → ℕ) (e a : ℕ) : leftIter op e a 0 = e := by
  conv_lhs => unfold leftIter

/-- Successor evaluation of `leftIter` at `b + 1`. -/
@[simp, grind =]
theorem leftIter_succ (op : ℕ → ℕ → ℕ) (e a b : ℕ) :
    leftIter op e a (b + 1) = op (leftIter op e a b) a := by
  conv_lhs => unfold leftIter

/-- If `e` is a left identity of `op`, then `1` is a right identity of `leftIter op e`. -/
theorem leftIter_one_eq {op : ℕ → ℕ → ℕ} {e : ℕ} (he : ∀ a : ℕ, op e a = a) (a : ℕ) :
    leftIter op e a 1 = a := by
  rw [leftIter_succ, leftIter_zero, he]

/-- Leftward iteration of addition from `0` recovers multiplication. -/
theorem leftIter_add_zero (a b : ℕ) : leftIter (· + ·) 0 a b = a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [leftIter_succ, ih, Nat.mul_succ]

/-- Leftward iteration of multiplication from `1` recovers exponentiation. -/
theorem leftIter_mul_one (a b : ℕ) : leftIter (· * ·) 1 a b = a ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [leftIter_succ, ih, Nat.pow_succ]

/-- Natural number exponentiation has no left identity element. -/
theorem not_exists_leftId_pow : ¬ ∃ e : ℕ, ∀ a : ℕ, e ^ a = a := by
  rintro ⟨e, he⟩
  have h2 : e ^ 2 = 2 := he 2
  have hcases : e = 0 ∨ e = 1 ∨ 2 ≤ e := by omega
  rcases hcases with rfl | rfl | he2
  · simp at h2
  · simp at h2
  · rw [Nat.pow_two] at h2
    have h4 : 2 * 2 ≤ e * e := Nat.mul_le_mul he2 he2
    omega

/-! ### Section 3: Ordinal limits and transfinite arithmetic -/

/-- Ordinal limit supremum of a `γ`-sequence `f`:
`inf {sup {f ξ : δ ≤ ξ < γ} : δ < γ}`. -/
noncomputable def ordLimsup (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Ordinal.{u} :=
  sInf ((fun δ : Ordinal.{u} ↦ sSup (f '' Set.Ico δ γ)) '' Set.Iio γ)

/-- Ordinal limit infimum of a `γ`-sequence `f`:
`sup {inf {f ξ : δ ≤ ξ < γ} : δ < γ}`. -/
noncomputable def ordLiminf (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Ordinal.{u} :=
  sSup ((fun δ : Ordinal.{u} ↦ sInf (f '' Set.Ico δ γ)) '' Set.Iio γ)

/-- A `γ`-sequence `f` (with `γ > 0`) has an ordinal limit when its limit infimum and limit
supremum coincide. -/
def HasOrdLimit (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop :=
  0 < γ ∧ ordLiminf γ f = ordLimsup γ f

/-- Unfolding identity for `ordLimsup`. -/
theorem ordLimsup_def (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLimsup γ f = sInf ((fun δ : Ordinal.{u} ↦ sSup (f '' Set.Ico δ γ)) '' Set.Iio γ) := by
  rw [ordLimsup]

/-- Unfolding identity for `ordLiminf`. -/
theorem ordLiminf_def (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLiminf γ f = sSup ((fun δ : Ordinal.{u} ↦ sInf (f '' Set.Ico δ γ)) '' Set.Iio γ) := by
  rw [ordLiminf]

/-- Characterization of `HasOrdLimit`. -/
theorem hasOrdLimit_iff (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    HasOrdLimit γ f ↔ 0 < γ ∧ ordLiminf γ f = ordLimsup γ f := Iff.rfl

/-- Indexed `iInf`/`iSup` form of `ordLimsup`. -/
theorem ordLimsup_eq_iInf_iSup (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLimsup γ f = ⨅ δ : Set.Iio γ, ⨆ ξ : Set.Ico δ.1 γ, f ξ.1 := by
  rw [ordLimsup, iInf]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, Subtype.exists]
  refine ⟨?_, ?_⟩ <;>
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨δ, hδ, ?_⟩
    rw [iSup]
    exact congrArg sSup (by ext y; simp)

/-- Indexed `iSup`/`iInf` form of `ordLiminf`. -/
theorem ordLiminf_eq_iSup_iInf (γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLiminf γ f = ⨆ δ : Set.Iio γ, ⨅ ξ : Set.Ico δ.1 γ, f ξ.1 := by
  rw [ordLiminf, iSup]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_range, Subtype.exists]
  refine ⟨?_, ?_⟩ <;>
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨δ, hδ, ?_⟩
    rw [iInf]
    exact congrArg sInf (by ext y; simp)

/-- `ordLimsup γ f` depends only on the values of `f` strictly below `γ`. -/
theorem ordLimsup_congr {γ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
    (h : ∀ ξ < γ, f ξ = g ξ) : ordLimsup γ f = ordLimsup γ g := by
  rw [ordLimsup, ordLimsup]
  congr 1
  refine Set.image_congr fun δ _ ↦ ?_
  congr 1
  exact Set.image_congr fun ξ (hξ : ξ ∈ Set.Ico δ γ) ↦ h ξ hξ.2

/-- `ordLiminf γ f` depends only on the values of `f` strictly below `γ`. -/
theorem ordLiminf_congr {γ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
    (h : ∀ ξ < γ, f ξ = g ξ) : ordLiminf γ f = ordLiminf γ g := by
  rw [ordLiminf, ordLiminf]
  congr 1
  refine Set.image_congr fun δ _ ↦ ?_
  congr 1
  exact Set.image_congr fun ξ (hξ : ξ ∈ Set.Ico δ γ) ↦ h ξ hξ.2

/-- `HasOrdLimit γ f` is invariant under replacing `f` by an extensionally equal sequence below
`γ`. -/
theorem hasOrdLimit_congr {γ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
    (h : ∀ ξ < γ, f ξ = g ξ) : HasOrdLimit γ f ↔ HasOrdLimit γ g := by
  rw [hasOrdLimit_iff, hasOrdLimit_iff, ordLiminf_congr h, ordLimsup_congr h]

/-- Upper bound on `ordLimsup` from the supremum over any tail `Set.Ico δ γ` with `δ < γ`. -/
theorem ordLimsup_le_sSup_Ico {γ δ : Ordinal.{u}} (hδ : δ < γ) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLimsup γ f ≤ sSup (f '' Set.Ico δ γ) :=
  csInf_le' (Set.mem_image_of_mem _ hδ)

/-- Lower bound on `ordLiminf` from the infimum over any tail `Set.Ico δ γ` with `δ < γ`. -/
theorem sInf_Ico_le_ordLiminf {γ δ : Ordinal.{u}} (hδ : δ < γ) (f : Ordinal.{u} → Ordinal.{u}) :
    sInf (f '' Set.Ico δ γ) ≤ ordLiminf γ f :=
  le_csSup (Ordinal.bddAbove_image bddAbove_Iio _) (Set.mem_image_of_mem _ hδ)

/-- If `f ξ ≤ a` on a tail `δ ≤ ξ < γ` (`δ < γ`), then `ordLimsup γ f ≤ a`. -/
theorem ordLimsup_le_of_eventually {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    {δ a : Ordinal.{u}} (hδ : δ < γ) (hf : ∀ ξ, δ ≤ ξ → ξ < γ → f ξ ≤ a) :
    ordLimsup γ f ≤ a := by
  refine (ordLimsup_le_sSup_Ico hδ f).trans (csSup_le' ?_)
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hf ξ hξ.1 hξ.2

/-- If `a ≤ f ξ` on a tail `δ ≤ ξ < γ` (`δ < γ`), then `a ≤ ordLiminf γ f`. -/
theorem le_ordLiminf_of_eventually {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    {δ a : Ordinal.{u}} (hδ : δ < γ) (hf : ∀ ξ, δ ≤ ξ → ξ < γ → a ≤ f ξ) :
    a ≤ ordLiminf γ f := by
  have hne : (f '' Set.Ico δ γ).Nonempty := ⟨f δ, Set.mem_image_of_mem _ ⟨le_rfl, hδ⟩⟩
  refine le_trans ?_ (sInf_Ico_le_ordLiminf hδ f)
  refine (le_csInf_iff' hne).2 ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hf ξ hξ.1 hξ.2

/-- Characterization of `ordLimsup γ f ≤ a` for `0 < γ`: `f` is bounded above by `a` on some
tail `δ ≤ ξ < γ`. -/
theorem ordLimsup_le_iff {γ : Ordinal.{u}} (hγ : 0 < γ)
    {f : Ordinal.{u} → Ordinal.{u}} {a : Ordinal.{u}} :
    ordLimsup γ f ≤ a ↔ ∃ δ < γ, ∀ ξ, δ ≤ ξ → ξ < γ → f ξ ≤ a := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ, hf⟩ ↦ ordLimsup_le_of_eventually hδ hf⟩
  have hne : ((fun δ : Ordinal.{u} ↦ sSup (f '' Set.Ico δ γ)) '' Set.Iio γ).Nonempty :=
    ⟨_, 0, hγ, rfl⟩
  obtain ⟨δ, hδ, hmem⟩ := csInf_mem hne
  refine ⟨δ, hδ, fun ξ h1 h2 ↦ ?_⟩
  exact (le_csSup (Ordinal.bddAbove_image bddAbove_Ico f)
    (Set.mem_image_of_mem _ ⟨h1, h2⟩)).trans (hmem.le.trans h)

/-- Characterization of `ordLiminf γ f ≤ a`: every tail `Set.Ico δ γ` contains a point `ξ` with
`f ξ ≤ a`. -/
theorem ordLiminf_le_iff {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}} {a : Ordinal.{u}} :
    ordLiminf γ f ≤ a ↔ ∀ δ < γ, ∃ ξ ∈ Set.Ico δ γ, f ξ ≤ a := by
  rw [ordLiminf, csSup_le_iff' (Ordinal.bddAbove_image bddAbove_Iio _)]
  refine ⟨fun h δ hδ ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle : sInf (f '' Set.Ico δ γ) ≤ a := h _ (Set.mem_image_of_mem _ hδ)
    have hne : (f '' Set.Ico δ γ).Nonempty := ⟨f δ, Set.mem_image_of_mem _ ⟨le_rfl, hδ⟩⟩
    obtain ⟨ξ, hξ, hmem⟩ := csInf_mem hne
    exact ⟨ξ, hξ, hmem.le.trans hle⟩
  · rcases hx with ⟨δ, hδ, rfl⟩
    obtain ⟨ξ, hξ, hfa⟩ := h δ hδ
    exact (csInf_le' (Set.mem_image_of_mem _ hξ)).trans hfa

/-- Cofinal upper bound for `ordLiminf`: if `f ξ ≤ a` cofinally below `γ`, then
`ordLiminf γ f ≤ a`. -/
theorem ordLiminf_le_of_cofinal {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    {a : Ordinal.{u}} (h : ∀ δ < γ, ∃ ξ ∈ Set.Ico δ γ, f ξ ≤ a) : ordLiminf γ f ≤ a :=
  ordLiminf_le_iff.2 h

/-- Cofinal lower bound for `ordLimsup`: if `a ≤ f ξ` cofinally below `γ`, then
`a ≤ ordLimsup γ f`. -/
theorem le_ordLimsup_of_cofinal {γ : Ordinal.{u}} (hγ : 0 < γ) {f : Ordinal.{u} → Ordinal.{u}}
    {a : Ordinal.{u}} (h : ∀ δ < γ, ∃ ξ ∈ Set.Ico δ γ, a ≤ f ξ) : a ≤ ordLimsup γ f := by
  have hne : ((fun δ : Ordinal.{u} ↦ sSup (f '' Set.Ico δ γ)) '' Set.Iio γ).Nonempty :=
    ⟨_, 0, hγ, rfl⟩
  refine (le_csInf_iff' hne).2 ?_
  rintro _ ⟨δ, hδ, rfl⟩
  obtain ⟨ξ, hξ, ha⟩ := h δ hδ
  exact ha.trans (le_csSup (Ordinal.bddAbove_image bddAbove_Ico f)
    (Set.mem_image_of_mem _ hξ))

/-- Monotonicity of `ordLimsup` under pointwise inequality on `Set.Iio γ`. -/
theorem ordLimsup_mono {γ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
    (h : ∀ ξ < γ, f ξ ≤ g ξ) : ordLimsup γ f ≤ ordLimsup γ g := by
  rcases eq_zero_or_pos γ with rfl | hγ
  · simp [ordLimsup]
  · have hne : ((fun δ : Ordinal.{u} ↦ sSup (g '' Set.Ico δ γ)) '' Set.Iio γ).Nonempty :=
      ⟨_, 0, hγ, rfl⟩
    obtain ⟨δ, hδ, hmem⟩ := csInf_mem hne
    refine (ordLimsup_le_sSup_Ico hδ f).trans ?_
    rw [ordLimsup, ← hmem]
    refine csSup_le' ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (h ξ hξ.2).trans
      (le_csSup (Ordinal.bddAbove_image bddAbove_Ico g) (Set.mem_image_of_mem _ hξ))

/-- Monotonicity of `ordLiminf` under pointwise inequality on `Set.Iio γ`. -/
theorem ordLiminf_mono {γ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
    (h : ∀ ξ < γ, f ξ ≤ g ξ) : ordLiminf γ f ≤ ordLiminf γ g := by
  refine csSup_le' ?_
  rintro _ ⟨δ, hδ, rfl⟩
  refine le_trans ?_ (sInf_Ico_le_ordLiminf hδ g)
  have hne : (g '' Set.Ico δ γ).Nonempty := ⟨g δ, Set.mem_image_of_mem _ ⟨le_rfl, hδ⟩⟩
  refine (le_csInf_iff' hne).2 ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (csInf_le' (Set.mem_image_of_mem _ hξ)).trans (h ξ hξ.2)

/-- For `0 < γ`, the limit infimum is bounded above by the limit supremum. -/
theorem ordLiminf_le_ordLimsup {γ : Ordinal.{u}} (hγ : 0 < γ) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLiminf γ f ≤ ordLimsup γ f := by
  have hne : ((fun δ : Ordinal.{u} ↦ sSup (f '' Set.Ico δ γ)) '' Set.Iio γ).Nonempty :=
    ⟨_, 0, hγ, rfl⟩
  refine csSup_le' ?_
  rintro _ ⟨δ₁, hδ₁, rfl⟩
  refine (le_csInf_iff' hne).2 ?_
  rintro _ ⟨δ₂, hδ₂, rfl⟩
  have hξ_mem₁ : max δ₁ δ₂ ∈ Set.Ico δ₁ γ := ⟨le_max_left δ₁ δ₂, max_lt hδ₁ hδ₂⟩
  have hξ_mem₂ : max δ₁ δ₂ ∈ Set.Ico δ₂ γ := ⟨le_max_right δ₁ δ₂, max_lt hδ₁ hδ₂⟩
  exact (csInf_le' (Set.mem_image_of_mem _ hξ_mem₁)).trans
    (le_csSup (Ordinal.bddAbove_image bddAbove_Ico f) (Set.mem_image_of_mem _ hξ_mem₂))

/-- For `0 < γ`, `ordLimsup γ f` is bounded above by the supremum over `Set.Iio γ`. -/
theorem ordLimsup_le_iSup {γ : Ordinal.{u}} (hγ : 0 < γ) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLimsup γ f ≤ ⨆ ξ : Set.Iio γ, f ξ.1 :=
  ordLimsup_le_of_eventually hγ fun ξ _ hξ ↦ Ordinal.le_iSup (fun η : Set.Iio γ ↦ f η.1) ⟨ξ, hξ⟩

/-- For `0 < γ`, `ordLiminf γ f` is bounded above by the supremum over `Set.Iio γ`. -/
theorem ordLiminf_le_iSup {γ : Ordinal.{u}} (hγ : 0 < γ) (f : Ordinal.{u} → Ordinal.{u}) :
    ordLiminf γ f ≤ ⨆ ξ : Set.Iio γ, f ξ.1 :=
  (ordLiminf_le_ordLimsup hγ f).trans (ordLimsup_le_iSup hγ f)

/-- For a sequence monotone on `Set.Iio γ` (`0 < γ`), the limit infimum equals the supremum. -/
theorem ordLiminf_eq_iSup_of_monotoneOn {γ : Ordinal.{u}} (hγ : 0 < γ)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : MonotoneOn f (Set.Iio γ)) :
    ordLiminf γ f = ⨆ ξ : Set.Iio γ, f ξ.1 := by
  refine le_antisymm (ordLiminf_le_iSup hγ f) (Ordinal.iSup_le fun δ ↦ ?_)
  exact le_ordLiminf_of_eventually δ.2 fun ξ h1 h2 ↦ hf δ.2 h2 h1

/-- For a sequence monotone on `Set.Iio γ` (`0 < γ`), the limit supremum equals the supremum. -/
theorem ordLimsup_eq_iSup_of_monotoneOn {γ : Ordinal.{u}} (hγ : 0 < γ)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : MonotoneOn f (Set.Iio γ)) :
    ordLimsup γ f = ⨆ ξ : Set.Iio γ, f ξ.1 :=
  le_antisymm (ordLimsup_le_iSup hγ f)
    ((ordLiminf_eq_iSup_of_monotoneOn hγ hf).symm.trans_le (ordLiminf_le_ordLimsup hγ f))

/-- Any sequence monotone on `Set.Iio γ` (`0 < γ`) has an ordinal limit. -/
theorem hasOrdLimit_of_monotoneOn {γ : Ordinal.{u}} (hγ : 0 < γ)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : MonotoneOn f (Set.Iio γ)) :
    HasOrdLimit γ f :=
  ⟨hγ, (ordLiminf_eq_iSup_of_monotoneOn hγ hf).trans
    (ordLimsup_eq_iSup_of_monotoneOn hγ hf).symm⟩

/-- An eventually constant `γ`-sequence has limit infimum equal to its eventual value. -/
theorem ordLiminf_eq_of_eventually_eq {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    {c : Ordinal.{u}} (h : ∃ δ₀ < γ, ∀ ξ, δ₀ ≤ ξ → ξ < γ → f ξ = c) :
    ordLiminf γ f = c := by
  obtain ⟨δ₀, hδ₀, hfc⟩ := h
  have hγ : 0 < γ := (bot_le : (0 : Ordinal.{u}) ≤ δ₀).trans_lt hδ₀
  refine le_antisymm ?_ (le_ordLiminf_of_eventually hδ₀ fun ξ h1 h2 ↦ (hfc ξ h1 h2).ge)
  exact (ordLiminf_le_ordLimsup hγ f).trans
    (ordLimsup_le_of_eventually hδ₀ fun ξ h1 h2 ↦ (hfc ξ h1 h2).le)

/-- An eventually constant `γ`-sequence has limit supremum equal to its eventual value. -/
theorem ordLimsup_eq_of_eventually_eq {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    {c : Ordinal.{u}} (h : ∃ δ₀ < γ, ∀ ξ, δ₀ ≤ ξ → ξ < γ → f ξ = c) :
    ordLimsup γ f = c := by
  obtain ⟨δ₀, hδ₀, hfc⟩ := h
  have hγ : 0 < γ := (bot_le : (0 : Ordinal.{u}) ≤ δ₀).trans_lt hδ₀
  refine le_antisymm (ordLimsup_le_of_eventually hδ₀ fun ξ h1 h2 ↦ (hfc ξ h1 h2).le) ?_
  exact (le_ordLiminf_of_eventually hδ₀ fun ξ h1 h2 ↦ (hfc ξ h1 h2).ge).trans
    (ordLiminf_le_ordLimsup hγ f)

/-- Every eventually constant `γ`-sequence has an ordinal limit. -/
theorem hasOrdLimit_of_eventually_eq {γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
    {c : Ordinal.{u}} (h : ∃ δ₀ < γ, ∀ ξ, δ₀ ≤ ξ → ξ < γ → f ξ = c) :
    HasOrdLimit γ f := by
  obtain ⟨δ₀, hδ₀, hfc⟩ := h
  exact ⟨(bot_le : (0 : Ordinal.{u}) ≤ δ₀).trans_lt hδ₀,
    (ordLiminf_eq_of_eventually_eq ⟨δ₀, hδ₀, hfc⟩).trans
      (ordLimsup_eq_of_eventually_eq ⟨δ₀, hδ₀, hfc⟩).symm⟩

/-- A `γ`-sequence bounded by `1` that attains both `0` and `1` cofinally below `γ` (`0 < γ`)
has `ordLiminf γ f = 0`, `ordLimsup γ f = 1`, and no ordinal limit. -/
theorem not_hasOrdLimit_of_cofinal_zero_one {γ : Ordinal.{u}} (hγ : 0 < γ)
    {f : Ordinal.{u} → Ordinal.{u}} (hle : ∀ ξ < γ, f ξ ≤ 1)
    (hcof : ∀ δ < γ, (∃ ξ ∈ Set.Ico δ γ, f ξ = 0) ∧ (∃ ξ ∈ Set.Ico δ γ, f ξ = 1)) :
    ordLiminf γ f = 0 ∧ ordLimsup γ f = 1 ∧ ¬ HasOrdLimit γ f := by
  have hinf : ordLiminf γ f = 0 := by
    refine nonpos_iff_eq_zero.1 (ordLiminf_le_of_cofinal fun δ hδ ↦ ?_)
    obtain ⟨⟨ξ, hξ, hf0⟩, _⟩ := hcof δ hδ
    exact ⟨ξ, hξ, hf0.le⟩
  have hsup : ordLimsup γ f = 1 := by
    refine le_antisymm (ordLimsup_le_of_eventually hγ fun ξ _ hξ ↦ hle ξ hξ) ?_
    refine le_ordLimsup_of_cofinal hγ fun δ hδ ↦ ?_
    obtain ⟨_, ⟨ξ, hξ, hf1⟩⟩ := hcof δ hδ
    exact ⟨ξ, hξ, hf1.ge⟩
  refine ⟨hinf, hsup, fun hlim ↦ ?_⟩
  exact zero_ne_one (hinf.symm.trans (hlim.2.trans hsup))

/-- Transfinite recursive definition of ordinal multiplication using the ordinal limit (represented
by `ordLiminf` at limit ordinals). -/
noncomputable def paperMul (α β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn β 0 (fun _ x ↦ x + α)
    fun o _ f ↦ ordLiminf o (fun γ ↦ if h : γ < o then f γ h else 0)

/-- Unfolding identity for `paperMul`. -/
theorem paperMul_def (α β : Ordinal.{u}) :
    paperMul α β = Ordinal.limitRecOn β 0 (fun _ x ↦ x + α)
      fun o _ f ↦ ordLiminf o (fun γ ↦ if h : γ < o then f γ h else 0) := by
  rw [paperMul]

/-- Base case of `paperMul` at `β = 0`. -/
@[simp]
theorem paperMul_zero (α : Ordinal.{u}) : paperMul α 0 = 0 :=
  Ordinal.limitRecOn_zero ..

/-- Successor step of `paperMul` at `β + 1`. -/
@[simp]
theorem paperMul_add_one (α β : Ordinal.{u}) : paperMul α (β + 1) = paperMul α β + α :=
  Ordinal.limitRecOn_add_one ..

/-- Limit step of `paperMul` at a limit ordinal `β` expressed via `ordLiminf`. -/
@[simp]
theorem paperMul_limit (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    paperMul α β = ordLiminf β (paperMul α) := by
  rw [paperMul, Ordinal.limitRecOn_limit _ _ _ _ hβ]
  exact ordLiminf_congr fun γ hγ ↦ by split_ifs; rfl

/-- The paper's recursive definition of ordinal multiplication agrees with Mathlib's `α * β`. -/
theorem paperMul_eq_mul (α β : Ordinal.{u}) : paperMul α β = α * β := by
  induction β using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih => rw [paperMul_add_one, ih, mul_add_one]
  | limit β hβ ih =>
    rw [paperMul_limit α hβ, ordLiminf_congr fun γ hγ ↦ ih γ hγ]
    have hmono : MonotoneOn (fun γ : Ordinal.{u} ↦ α * γ) (Set.Iio β) :=
      fun _ _ _ _ h ↦ mul_le_mul_right h α
    rw [ordLiminf_eq_iSup_of_monotoneOn hβ.pos hmono]
    refine le_antisymm (Ordinal.iSup_le fun γ ↦ mul_le_mul_right γ.2.le α) ?_
    rw [Ordinal.mul_le_iff_of_isSuccLimit hβ]
    exact fun γ hγ ↦ Ordinal.le_iSup (fun γ' : Set.Iio β ↦ α * γ'.1) ⟨γ, hγ⟩

/-- At every limit ordinal `β`, the sequence `γ ↦ paperMul α γ` has an ordinal limit. -/
theorem paperMul_hasOrdLimit (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    HasOrdLimit β (paperMul α) := by
  rw [hasOrdLimit_congr fun γ _ ↦ paperMul_eq_mul α γ]
  exact hasOrdLimit_of_monotoneOn hβ.pos fun _ _ _ _ h ↦ mul_le_mul_right h α

/-- Limit step of `paperMul` at a limit ordinal `β` expressed via `ordLimsup`. -/
theorem paperMul_limit_limsup (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    paperMul α β = ordLimsup β (paperMul α) :=
  (paperMul_limit α hβ).trans (paperMul_hasOrdLimit α hβ).2

/-- Transfinite recursive definition of ordinal exponentiation using the ordinal limit
(represented by `ordLiminf` at limit ordinals). -/
noncomputable def paperOpow (α β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn β 1 (fun _ x ↦ paperMul x α)
    fun o _ f ↦ ordLiminf o (fun γ ↦ if h : γ < o then f γ h else 0)

/-- Unfolding identity for `paperOpow`. -/
theorem paperOpow_def (α β : Ordinal.{u}) :
    paperOpow α β = Ordinal.limitRecOn β 1 (fun _ x ↦ paperMul x α)
      fun o _ f ↦ ordLiminf o (fun γ ↦ if h : γ < o then f γ h else 0) := by
  rw [paperOpow]

/-- Base case of `paperOpow` at `β = 0`. -/
@[simp]
theorem paperOpow_zero (α : Ordinal.{u}) : paperOpow α 0 = 1 :=
  Ordinal.limitRecOn_zero ..

/-- Successor step of `paperOpow` at `β + 1` in terms of `paperMul`. -/
@[simp]
theorem paperOpow_add_one (α β : Ordinal.{u}) :
    paperOpow α (β + 1) = paperMul (paperOpow α β) α :=
  Ordinal.limitRecOn_add_one ..

/-- Successor step of `paperOpow` at `β + 1` expressed with standard ordinal multiplication. -/
theorem paperOpow_add_one_mul (α β : Ordinal.{u}) :
    paperOpow α (β + 1) = paperOpow α β * α := by
  rw [paperOpow_add_one, paperMul_eq_mul]

/-- Limit step of `paperOpow` at a limit ordinal `β` expressed via `ordLiminf`. -/
@[simp]
theorem paperOpow_limit (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    paperOpow α β = ordLiminf β (paperOpow α) := by
  rw [paperOpow, Ordinal.limitRecOn_limit _ _ _ _ hβ]
  exact ordLiminf_congr fun γ hγ ↦ by split_ifs; rfl

/-- The paper's recursive definition of ordinal exponentiation agrees unconditionally with
Mathlib's `α ^ β`, including at base `α = 0` for limit ordinals `β`. -/
theorem paperOpow_eq_opow (α β : Ordinal.{u}) : paperOpow α β = α ^ β := by
  rcases eq_or_ne α 0 with rfl | hα
  · induction β using Ordinal.limitRecOn with
    | zero => simp
    | add_one β _ =>
      rw [paperOpow_add_one_mul, mul_zero,
        Ordinal.zero_opow (add_pos_of_right zero_lt_one β).ne']
    | limit β hβ ih =>
      have h1lt : (1 : Ordinal.{u}) < β :=
        Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hβ)
      rw [paperOpow_limit 0 hβ, Ordinal.zero_opow hβ.ne_bot]
      refine ordLiminf_eq_of_eventually_eq ⟨1, h1lt, fun ξ h1 hξ ↦ ?_⟩
      rw [ih ξ hξ, Ordinal.zero_opow (zero_lt_one.trans_le h1).ne']
  · induction β using Ordinal.limitRecOn with
    | zero => simp
    | add_one β ih => rw [paperOpow_add_one_mul, ih, Ordinal.opow_add_one]
    | limit β hβ ih =>
      rw [paperOpow_limit α hβ, ordLiminf_congr fun γ hγ ↦ ih γ hγ]
      have hmono : MonotoneOn (fun γ : Ordinal.{u} ↦ α ^ γ) (Set.Iio β) :=
        fun _ _ _ _ h ↦ Ordinal.opow_le_opow_right (pos_iff_ne_zero.2 hα) h
      rw [ordLiminf_eq_iSup_of_monotoneOn hβ.pos hmono, Ordinal.opow_limit hα hβ]

/-- At every limit ordinal `β`, the sequence `γ ↦ paperOpow α γ` has an ordinal limit for every
base `α` (including `α = 0`). -/
theorem paperOpow_hasOrdLimit (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    HasOrdLimit β (paperOpow α) := by
  rw [hasOrdLimit_congr fun γ _ ↦ paperOpow_eq_opow α γ]
  rcases eq_or_ne α 0 with rfl | hα
  · have h1lt : (1 : Ordinal.{u}) < β :=
      Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hβ)
    exact hasOrdLimit_of_eventually_eq
      ⟨1, h1lt, fun ξ h1 _ ↦ Ordinal.zero_opow (zero_lt_one.trans_le h1).ne'⟩
  · exact hasOrdLimit_of_monotoneOn hβ.pos
      fun _ _ _ _ h ↦ Ordinal.opow_le_opow_right (pos_iff_ne_zero.2 hα) h

/-- Limit step of `paperOpow` at a limit ordinal `β` expressed via `ordLimsup`. -/
theorem paperOpow_limit_limsup (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    paperOpow α β = ordLimsup β (paperOpow α) :=
  (paperOpow_limit α hβ).trans (paperOpow_hasOrdLimit α hβ).2

/-- Naive transfinite extension of hyperoperation multiplication obtained by adding `α` on the left
at successor steps and taking ordinal limits (`ordLiminf`) at limit ordinals. -/
noncomputable def naiveOrdinalMul (α β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn β 0 (fun _ x ↦ α + x)
    fun o _ f ↦ ordLiminf o (fun γ ↦ if h : γ < o then f γ h else 0)

/-- Unfolding identity for `naiveOrdinalMul`. -/
theorem naiveOrdinalMul_def (α β : Ordinal.{u}) :
    naiveOrdinalMul α β = Ordinal.limitRecOn β 0 (fun _ x ↦ α + x)
      fun o _ f ↦ ordLiminf o (fun γ ↦ if h : γ < o then f γ h else 0) := by
  rw [naiveOrdinalMul]

/-- Base case of `naiveOrdinalMul` at `β = 0`. -/
@[simp]
theorem naiveOrdinalMul_zero (α : Ordinal.{u}) : naiveOrdinalMul α 0 = 0 :=
  Ordinal.limitRecOn_zero ..

/-- Successor step of `naiveOrdinalMul` at `β + 1`. -/
@[simp]
theorem naiveOrdinalMul_add_one (α β : Ordinal.{u}) :
    naiveOrdinalMul α (β + 1) = α + naiveOrdinalMul α β :=
  Ordinal.limitRecOn_add_one ..

/-- Limit step of `naiveOrdinalMul` at a limit ordinal `β` expressed via `ordLiminf`. -/
@[simp]
theorem naiveOrdinalMul_limit (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    naiveOrdinalMul α β = ordLiminf β (naiveOrdinalMul α) := by
  rw [naiveOrdinalMul, Ordinal.limitRecOn_limit _ _ _ _ hβ]
  exact ordLiminf_congr fun γ hγ ↦ by split_ifs; rfl

private theorem add_mul_natCast_eq (α : Ordinal.{u}) (n : ℕ) :
    α + α * (n : Ordinal.{u}) = α * ((n : Ordinal.{u}) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one, mul_add_one, ← add_assoc, ih, ← mul_add_one]

/-- On finite ordinals, `naiveOrdinalMul` agrees with ordinal multiplication. -/
theorem naiveOrdinalMul_natCast (α : Ordinal.{u}) (n : ℕ) : naiveOrdinalMul α n = α * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one, naiveOrdinalMul_add_one, ih, add_mul_natCast_eq]

/-- At `ω`, `naiveOrdinalMul α ω` still equals `α * ω`. -/
theorem naiveOrdinalMul_omega0 (α : Ordinal.{u}) : naiveOrdinalMul α ω = α * ω := by
  have hcongr : ∀ γ < ω, naiveOrdinalMul α γ = α * γ := fun γ hγ ↦ by
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hγ
    exact naiveOrdinalMul_natCast α n
  have hmono : MonotoneOn (fun γ : Ordinal.{u} ↦ α * γ) (Set.Iio ω) :=
    fun _ _ _ _ h ↦ mul_le_mul_right h α
  rw [naiveOrdinalMul_limit α Ordinal.isSuccLimit_omega0, ordLiminf_congr hcongr,
    ordLiminf_eq_iSup_of_monotoneOn Ordinal.omega0_pos hmono]
  refine le_antisymm (Ordinal.iSup_le fun γ ↦ mul_le_mul_right γ.2.le α) ?_
  rw [← Ordinal.iSup_mul_natCast α]
  exact Ordinal.iSup_le fun n ↦
    Ordinal.le_iSup (fun γ : Set.Iio ω ↦ α * γ.1) ⟨n, Ordinal.natCast_lt_omega0 n⟩

/-- Adding `1` to `ω` leaves `naiveOrdinalMul` unchanged: `naiveOrdinalMul α (ω + 1) = ...`. -/
theorem naiveOrdinalMul_omega0_add_one (α : Ordinal.{u}) :
    naiveOrdinalMul α (ω + 1) = naiveOrdinalMul α ω := by
  calc
    naiveOrdinalMul α (ω + 1) = α + naiveOrdinalMul α ω := naiveOrdinalMul_add_one α ω
    _ = α + α * ω := by rw [naiveOrdinalMul_omega0]
    _ = α * 1 + α * ω := by rw [mul_one]
    _ = α * (1 + ω) := (mul_add α 1 ω).symm
    _ = α * ω := by rw [Ordinal.one_add_omega0]
    _ = naiveOrdinalMul α ω := (naiveOrdinalMul_omega0 α).symm

/-- For every infinite ordinal `β ≥ ω`, `naiveOrdinalMul α β` collapses to `naiveOrdinalMul α ω`. -/
theorem naiveOrdinalMul_eq_of_omega0_le (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : ω ≤ β) :
    naiveOrdinalMul α β = naiveOrdinalMul α ω := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (Ordinal.omega0_pos.not_ge hβ).elim
  | add_one β ih =>
    have hβ' : ω ≤ β := by
      by_contra hlt
      rw [not_le] at hlt
      have hlt' : β + 1 < ω := by
        simpa [Order.succ_eq_add_one] using Ordinal.isSuccLimit_omega0.succ_lt hlt
      exact hlt'.not_ge hβ
    rw [naiveOrdinalMul_add_one, ih hβ', ← naiveOrdinalMul_add_one, naiveOrdinalMul_omega0_add_one]
  | limit β hlim ih =>
    rcases eq_or_lt_of_le hβ with rfl | hlt
    · rfl
    · rw [naiveOrdinalMul_limit α hlim]
      exact ordLiminf_eq_of_eventually_eq ⟨ω, hlt, fun ξ hω hξ ↦ ih ξ hξ hω⟩

/-- At every limit ordinal `β`, the sequence `γ ↦ naiveOrdinalMul α γ` has an ordinal limit. -/
theorem naiveOrdinalMul_hasOrdLimit (α : Ordinal.{u}) {β : Ordinal.{u}}
    (hβ : Order.IsSuccLimit β) : HasOrdLimit β (naiveOrdinalMul α) := by
  rcases eq_or_lt_of_le (Ordinal.omega0_le_of_isSuccLimit hβ) with rfl | hlt
  · have hcongr : ∀ γ < ω, naiveOrdinalMul α γ = α * γ := fun γ hγ ↦ by
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hγ
      exact naiveOrdinalMul_natCast α n
    rw [hasOrdLimit_congr hcongr]
    exact hasOrdLimit_of_monotoneOn Ordinal.omega0_pos fun _ _ _ _ h ↦ mul_le_mul_right h α
  · exact hasOrdLimit_of_eventually_eq
      ⟨ω, hlt, fun ξ hω _ ↦ naiveOrdinalMul_eq_of_omega0_le α hω⟩

/-- Limit step of `naiveOrdinalMul` at a limit ordinal `β` expressed via `ordLimsup`. -/
theorem naiveOrdinalMul_limit_limsup (α : Ordinal.{u}) {β : Ordinal.{u}}
    (hβ : Order.IsSuccLimit β) : naiveOrdinalMul α β = ordLimsup β (naiveOrdinalMul α) :=
  (naiveOrdinalMul_limit α hβ).trans (naiveOrdinalMul_hasOrdLimit α hβ).2

end Papers.arxiv_2508_13334
