module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.RingTheory.Artinian.PiRegular
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Ideal.NatInt

/-!
# Boolean Semiring and Alarcón–Anderson Semirings `B(n, i)`

This module formalizes the prime-divisor counting criterion for
`ArithmeticFunction.cardDistinctFactors` (`ω`), the two-element Boolean semiring
`BooleanSemiring`, and the finite commutative semirings `AlarconAnderson n i` (`B(n, i)`)
introduced by Alarcón and Anderson (1994), as used in Section 1 and Section 3 of J. Abuhlail and
A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`, under standard
Lean axioms:

1. **Prime-divisor counting criterion**:
   `two_le_cardDistinctFactors_iff_not_isPrimePow` (`2 ≤ ω k ↔ ¬ IsPrimePow k` for `2 ≤ k`).
2. **The two-element Boolean semiring**:
   `BooleanSemiring` with `CommSemiring`, `Semiring.IsIdempotent`, `Nontrivial`, `NoZeroDivisors`,
   `Fintype`, `Unique (PrimeSpectrum BooleanSemiring)`, and `BooleanSemiring.ringKrullDim_eq_zero`.
3. **Alarcón–Anderson semirings `B(n, i)`**:
   `AlarconAnderson.reduceB` and `AlarconAnderson.equivB`, `CommSemiring`, `Fintype`, `Nontrivial`,
   `NoZeroDivisors` for `1 ≤ i < n` (plus `AlarconAnderson.not_noZeroDivisors_four_zero`),
   semiring isomorphisms `AlarconAnderson.ringEquivZMod` (`B(n, 0) ≃+* ZMod n`) and
   `AlarconAnderson.ringEquivBooleanSemiring` (`B(2, 1) ≃+* BooleanSemiring`), `equivB`-saturation
   (`AlarconAnderson.IsSaturated`), and `AlarconAnderson.primeSpectrumOrderIso`.

## Main declarations

- `Papers.«arxiv-2510.22355».two_le_cardDistinctFactors_iff_not_isPrimePow`.
- `Papers.«arxiv-2510.22355».BooleanSemiring`,
  `Papers.«arxiv-2510.22355».BooleanSemiring.instCommSemiring`,
  `Papers.«arxiv-2510.22355».BooleanSemiring.instIsIdempotent`,
  `Papers.«arxiv-2510.22355».BooleanSemiring.instUniquePrimeSpectrum`,
  `Papers.«arxiv-2510.22355».BooleanSemiring.ringKrullDim_eq_zero`.
- `Papers.«arxiv-2510.22355».AlarconAnderson`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.reduceB`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.equivB`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringEquivZMod`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringEquivBooleanSemiring`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.not_noZeroDivisors_four_zero`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.IsSaturated`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.primeSpectrumOrderIso`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 1 &
  Section 3, lines 542--543, 2327--2382):
  - Example 1.6(4) (lines 542--543): `BooleanSemiring`, `BooleanSemiring.instCommSemiring`,
    `BooleanSemiring.instIsIdempotent`, `BooleanSemiring.one_add_one`.
  - Alarcón–Anderson construction (lines 2327--2350): `AlarconAnderson`,
    `AlarconAnderson.reduceB`, `AlarconAnderson.reduceB_eq_iff`, `AlarconAnderson.ringEquivZMod`,
    `AlarconAnderson.ringEquivBooleanSemiring`, `AlarconAnderson.not_noZeroDivisors_four_zero`,
    `AlarconAnderson.primeSpectrumOrderIso`.
  - Prime-divisor notation `ω(k)` (lines 2378--2381, 2414--2418):
    `two_le_cardDistinctFactors_iff_not_isPrimePow`.

## Formalization notes

- In `arXiv:2510.22355v1` (lines 2337 and 2341), the reduction residue `u` (or `v`) in `B(n, i)`
  is described as "positive", whereas when `i = 0` and `n ∣ x + y` (or `n ∣ x * y`) the residue is
  `0`. This formalization uses `u : ℕ` (`0 ≤ u`).
- In `arXiv:2510.22355v1` (line 2348), `B(n, i)` is referred to in prose as a "semidomain" for
  all parameters, whereas `B(n, 0) ≃+* ZMod n` has zero divisors whenever `n` is composite
  (`AlarconAnderson.not_noZeroDivisors_four_zero`); `NoZeroDivisors` holds for `1 ≤ i < n`.
-/

public section

namespace Papers.arxiv_2510_22355

open scoped ArithmeticFunction.omega

/-! ### 1. Prime-Divisor Counting Criterion -/

/-- For `2 ≤ k`, `2 ≤ ω k` if and only if `k` is not a prime power. -/
theorem two_le_cardDistinctFactors_iff_not_isPrimePow {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ ω k ↔ ¬ IsPrimePow k := by
  have hpos : ω k ≠ 0 := (ArithmeticFunction.cardDistinctFactors_pos.mpr (by omega)).ne'
  rw [← not_iff_not, not_le, Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one, not_not,
    ArithmeticFunction.cardDistinctFactors_eq_one_iff]
  simp [hpos]

/-! ### 2. The Two-Element Boolean Semiring -/

/-- The two-element Boolean semiring `{0, 1}` with `1 + 1 = 1`. -/
@[ext]
structure BooleanSemiring where
  /-- The underlying Boolean flag (`false` for `0`, `true` for `1`). -/
  toBool : Bool
  deriving DecidableEq

namespace BooleanSemiring

/-- Equivalence between `BooleanSemiring` and `Bool`. -/
def equivBool : BooleanSemiring ≃ Bool where
  toFun := toBool
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivBool_apply (x : BooleanSemiring) : equivBool x = x.toBool := by rfl
@[simp] theorem equivBool_symm_apply (b : Bool) : equivBool.symm b = ⟨b⟩ := by rfl

/-- `BooleanSemiring` is finite. -/
instance instFintype : Fintype BooleanSemiring :=
  Fintype.ofEquiv Bool equivBool.symm

/-- Additive identity `0` in `BooleanSemiring`. -/
instance instZero : Zero BooleanSemiring := ⟨⟨false⟩⟩

/-- Multiplicative identity `1` in `BooleanSemiring`. -/
instance instOne : One BooleanSemiring := ⟨⟨true⟩⟩

/-- Boolean disjunction addition on `BooleanSemiring`. -/
instance instAdd : Add BooleanSemiring := ⟨fun x y ↦ ⟨x.toBool || y.toBool⟩⟩

/-- Boolean conjunction multiplication on `BooleanSemiring`. -/
instance instMul : Mul BooleanSemiring := ⟨fun x y ↦ ⟨x.toBool && y.toBool⟩⟩

@[simp] theorem toBool_zero : (0 : BooleanSemiring).toBool = false := by rfl
@[simp] theorem toBool_one : (1 : BooleanSemiring).toBool = true := by rfl
@[simp] theorem toBool_add (x y : BooleanSemiring) :
    (x + y).toBool = (x.toBool || y.toBool) := by rfl
@[simp] theorem toBool_mul (x y : BooleanSemiring) :
    (x * y).toBool = (x.toBool && y.toBool) := by rfl

/-- Commutative semiring structure on `BooleanSemiring`. -/
instance instCommSemiring : CommSemiring BooleanSemiring where
  add_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_add a := by rcases a with ⟨_ | _⟩ <;> rfl
  add_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  nsmul := nsmulRec
  add_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  one_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _⟩ <;> rfl
  left_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  right_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  mul_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

/-- `BooleanSemiring` is both additively and multiplicatively idempotent. -/
instance instIsIdempotent : Semiring.IsIdempotent BooleanSemiring where
  add_idem a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_idem a := by rcases a with ⟨_ | _⟩ <;> rfl

/-- `BooleanSemiring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial BooleanSemiring := ⟨⟨0, 1, by decide⟩⟩

/-- `BooleanSemiring` has no zero divisors. -/
instance instNoZeroDivisors : NoZeroDivisors BooleanSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    · left; rfl
    · left; rfl
    · right; rfl
    · cases h

/-- Additive idempotence of `1` in `BooleanSemiring`. -/
@[simp]
theorem one_add_one : (1 : BooleanSemiring) + 1 = 1 := by rfl

/-- Every element of `BooleanSemiring` is `0` or `1`. -/
theorem eq_zero_or_eq_one (x : BooleanSemiring) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _⟩
  · left; rfl
  · right; rfl

/-- `PrimeSpectrum BooleanSemiring` has `{0}` (`⊥`) as its unique prime ideal. -/
instance instUniquePrimeSpectrum : Unique (PrimeSpectrum BooleanSemiring) where
  default := ⟨⊥, Ideal.isPrime_bot⟩
  uniq P := PrimeSpectrum.ext <| le_antisymm (fun x hx ↦ by
    rcases eq_zero_or_eq_one x with rfl | rfl
    · exact Submodule.zero_mem ⊥
    · exact absurd hx P.isPrime.one_notMem) bot_le

/-- The Krull dimension of `BooleanSemiring` is `0`. -/
theorem ringKrullDim_eq_zero : ringKrullDim BooleanSemiring = 0 :=
  Order.krullDim_eq_zero

end BooleanSemiring

/-! ### 3. Alarcón–Anderson Semirings `B(n, i)` -/

/-- The Alarcón–Anderson semiring `B(n, i)` on `{0, ..., n - 1}`. -/
@[ext]
structure AlarconAnderson (n i : ℕ) where
  /-- Underlying residue in `{0, ..., n - 1}`. -/
  val : Fin n
  deriving DecidableEq

namespace AlarconAnderson

/-- Canonical equivalence between `AlarconAnderson n i` and `Fin n`. -/
def equivFin (n i : ℕ) : AlarconAnderson n i ≃ Fin n where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivFin_apply (n i : ℕ) (x : AlarconAnderson n i) : equivFin n i x = x.val := by
  rfl
@[simp] theorem equivFin_symm_apply (n i : ℕ) (k : Fin n) : (equivFin n i).symm k = ⟨k⟩ := by rfl

/-- `AlarconAnderson n i` is finite. -/
instance instFintype (n i : ℕ) : Fintype (AlarconAnderson n i) :=
  Fintype.ofEquiv (Fin n) (equivFin n i).symm

/-- `0 < n` derived from `Fact (2 ≤ n)`. -/
scoped instance instFactZeroLtOfTwoLe (n : ℕ) [h : Fact (2 ≤ n)] : Fact (0 < n) :=
  ⟨lt_of_lt_of_le (by omega) h.out⟩

/-- `Fact (2 ≤ n)` derived from `Nat.AtLeastTwo n`. -/
scoped instance instFactTwoLeAtLeastTwo (n : ℕ) [Nat.AtLeastTwo n] : Fact (2 ≤ n) :=
  ⟨Nat.AtLeastTwo.prop⟩

/-- Concrete fact `1 < 2` for `B(2, 1)`. -/
scoped instance instFactOneLtTwo : Fact (1 < 2) := ⟨by decide⟩

/-- Concrete fact `2 < 6` for `B(6, 2)`. -/
scoped instance instFactTwoLtSix : Fact (2 < 6) := ⟨by decide⟩

/-- Reduction of a natural number `m` modulo the `B(n, i)` threshold `i` and modulus `n - i`. -/
def reduceB (n i m : ℕ) : ℕ :=
  if m < n then m else i + (m - i) % (n - i)

theorem reduceB_def (n i m : ℕ) :
    reduceB n i m = if m < n then m else i + (m - i) % (n - i) := by rfl

/-- The congruence relation on `ℕ` induced by `B(n, i)`: elements below `i` are isolated, while
elements at least `i` are identified modulo `n - i`. -/
def equivB (n i a b : ℕ) : Prop :=
  (a < i ∧ b < i ∧ a = b) ∨ (i ≤ a ∧ i ≤ b ∧ a ≡ b [MOD n - i])

theorem equivB_def (n i a b : ℕ) :
    equivB n i a b = ((a < i ∧ b < i ∧ a = b) ∨ (i ≤ a ∧ i ≤ b ∧ a ≡ b [MOD n - i])) := by rfl

@[simp, grind =]
theorem equivB_iff {n i a b : ℕ} :
    equivB n i a b ↔ (a < i ∧ b < i ∧ a = b) ∨ (i ≤ a ∧ i ≤ b ∧ a ≡ b [MOD n - i]) := by rfl

@[simp]
theorem reduceB_of_lt {n i m : ℕ} (hm : m < n) : reduceB n i m = m := by
  simp [reduceB_def, hm]

/-- Formula for `reduceB n i m` when `n ≤ m`. -/
theorem reduceB_of_le {n i m : ℕ} (hm : n ≤ m) :
    reduceB n i m = i + (m - i) % (n - i) := by
  simp [reduceB_def, not_lt_of_ge hm]

/-- `reduceB n i m` always lies strictly below `n` when `i < n`. -/
theorem reduceB_lt {n i : ℕ} (hi : i < n) (m : ℕ) : reduceB n i m < n := by
  rw [reduceB_def]
  split_ifs with h
  · exact h
  · have hm : (m - i) % (n - i) < n - i := Nat.mod_lt _ (Nat.sub_pos_of_lt hi)
    omega

/-- `reduceB n i m` is congruent to `m` modulo `n - i` when `i < n`. -/
theorem reduceB_modEq {n i : ℕ} (hi : i < n) (m : ℕ) : reduceB n i m ≡ m [MOD n - i] := by
  rw [reduceB_def]
  split_ifs with h
  · rfl
  · have him : i ≤ m := by omega
    simpa [Nat.add_sub_cancel' him] using (Nat.mod_modEq (m - i) (n - i)).add_left i

/-- Whenever `i ≤ m`, `i ≤ reduceB n i m`. -/
theorem le_reduceB_of_le {n i m : ℕ} (hm : i ≤ m) : i ≤ reduceB n i m := by
  rw [reduceB_def]
  split_ifs
  · exact hm
  · exact Nat.le_add_right i _

theorem reduceB_lt_iff {n i m : ℕ} (hi : i < n) : reduceB n i m < i ↔ m < i := by
  refine ⟨fun h ↦ by_contra fun hm ↦ ?_, fun hm ↦ ?_⟩
  · exact not_le_of_gt h (le_reduceB_of_le (not_lt.mp hm))
  · rwa [reduceB_of_lt (hm.trans hi)]

@[simp]
theorem reduceB_idempotent {n i : ℕ} (hi : i < n) (m : ℕ) :
    reduceB n i (reduceB n i m) = reduceB n i m :=
  reduceB_of_lt (reduceB_lt hi m)

/-- Characterization of `reduceB n i m` for all `i ≤ m` as the unique residue in `[i, n - 1]`
congruent to `m` modulo `n - i`. -/
theorem reduceB_eq_iff_of_le {n i m u : ℕ} (hi : i < n) (hm : i ≤ m) :
    reduceB n i m = u ↔ i ≤ u ∧ u ≤ n - 1 ∧ m ≡ u [MOD n - i] := by
  constructor
  · rintro rfl
    exact ⟨le_reduceB_of_le hm, Nat.le_pred_of_lt (reduceB_lt hi m), (reduceB_modEq hi m).symm⟩
  · rintro ⟨hiu, hun, hmod⟩
    set v := reduceB n i m
    have hiv : i ≤ v := le_reduceB_of_le hm
    have hvn : v < n := reduceB_lt hi m
    have hvmod : m ≡ v [MOD n - i] := (reduceB_modEq hi m).symm
    have hvu : v ≡ u [MOD n - i] := hvmod.symm.trans hmod
    have hsub : v - i ≡ u - i [MOD n - i] := by
      rw [show v = i + (v - i) by omega, show u = i + (u - i) by omega] at hvu
      exact Nat.ModEq.add_left_cancel' i hvu
    have hv_lt : v - i < n - i := by omega
    have hu_lt : u - i < n - i := by omega
    have heq_sub : v - i = u - i := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hu_lt] using hsub
    omega

/-- Uniqueness characterization of `reduceB n i m` when `n ≤ m` and `i < n`. -/
theorem reduceB_eq_iff {n i m u : ℕ} (hi : i < n) (hm : n ≤ m) :
    reduceB n i m = u ↔ i ≤ u ∧ u ≤ n - 1 ∧ m ≡ u [MOD n - i] :=
  reduceB_eq_iff_of_le hi (hi.le.trans hm)

/-- Reflexivity of `equivB n i`. -/
theorem equivB_refl (n i a : ℕ) : equivB n i a a := by
  rcases lt_or_ge a i with ha | ha
  · exact Or.inl ⟨ha, ha, rfl⟩
  · exact Or.inr ⟨ha, ha, rfl⟩

/-- Symmetry of `equivB n i`. -/
theorem equivB_symm {n i a b : ℕ} (h : equivB n i a b) : equivB n i b a := by
  rcases h with ⟨ha, hb, rfl⟩ | ⟨ha, hb, hmod⟩
  · exact Or.inl ⟨hb, ha, rfl⟩
  · exact Or.inr ⟨hb, ha, hmod.symm⟩

/-- Transitivity of `equivB n i`. -/
theorem equivB_trans {n i a b c : ℕ} (hab : equivB n i a b) (hbc : equivB n i b c) :
    equivB n i a c := by
  rcases hab with ⟨ha, _, rfl⟩ | ⟨ha, hb', h1⟩
  · exact hbc
  · rcases hbc with ⟨hb, _, _⟩ | ⟨_, hc, h2⟩
    · exact absurd hb' (not_le_of_gt hb)
    · exact Or.inr ⟨ha, hc, h1.trans h2⟩

theorem reduceB_eq_reduceB_iff {n i : ℕ} (hi : i < n) (a b : ℕ) :
    reduceB n i a = reduceB n i b ↔ equivB n i a b := by
  constructor
  · intro h
    rcases lt_or_ge a i with ha | ha
    · have hbi : reduceB n i b < i := h ▸ (reduceB_lt_iff hi).mpr ha
      have hb : b < i := (reduceB_lt_iff hi).mp hbi
      rw [reduceB_of_lt (ha.trans hi), reduceB_of_lt (hb.trans hi)] at h
      exact Or.inl ⟨ha, hb, h⟩
    · have hb : i ≤ b := not_lt.mp fun hlt ↦
        not_le_of_gt ((reduceB_lt_iff hi).mpr hlt) (h ▸ le_reduceB_of_le ha)
      exact Or.inr ⟨ha, hb, (reduceB_modEq hi a).symm.trans (h ▸ reduceB_modEq hi b)⟩
  · rintro (⟨_, _, rfl⟩ | ⟨ha, hb, hmod⟩)
    · rfl
    · have hu := (reduceB_eq_iff_of_le hi hb).mp rfl
      exact (reduceB_eq_iff_of_le hi ha).mpr ⟨hu.1, hu.2.1, hmod.trans hu.2.2⟩

/-- Every natural number is `equivB n i`-equivalent to its reduction `reduceB n i m`. -/
theorem equivB_reduceB {n i : ℕ} (hi : i < n) (m : ℕ) : equivB n i (reduceB n i m) m :=
  (reduceB_eq_reduceB_iff hi _ _).mp (reduceB_idempotent hi m)

/-- `equivB n i` is right-compatible with addition. -/
theorem equivB_add_right {n i a b : ℕ} (h : equivB n i a b) (c : ℕ) :
    equivB n i (a + c) (b + c) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨ha, hb, hmod⟩
  · exact equivB_refl n i _
  · exact Or.inr ⟨le_trans ha (Nat.le_add_right a c), le_trans hb (Nat.le_add_right b c),
      hmod.add_right c⟩

/-- `equivB n i` is right-compatible with multiplication. -/
theorem equivB_mul_right {n i a b : ℕ} (h : equivB n i a b) (c : ℕ) :
    equivB n i (a * c) (b * c) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨ha, hb, hmod⟩
  · exact equivB_refl n i _
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [mul_zero]; exact equivB_refl n i 0
    · have h1c : 1 ≤ c := Nat.pos_of_ne_zero hc
      exact Or.inr ⟨by simpa using Nat.mul_le_mul ha h1c,
        by simpa using Nat.mul_le_mul hb h1c, hmod.mul_right c⟩

/-- `reduceB n i` absorbs a left reduction inside addition. -/
theorem reduceB_add_left {n i : ℕ} (hi : i < n) (a b : ℕ) :
    reduceB n i (reduceB n i a + b) = reduceB n i (a + b) :=
  (reduceB_eq_reduceB_iff hi _ _).mpr (equivB_add_right (equivB_reduceB hi a) b)

/-- `reduceB n i` absorbs a right reduction inside addition. -/
theorem reduceB_add_right {n i : ℕ} (hi : i < n) (a b : ℕ) :
    reduceB n i (a + reduceB n i b) = reduceB n i (a + b) := by
  rw [Nat.add_comm a (reduceB n i b), reduceB_add_left hi, Nat.add_comm]

/-- `reduceB n i` absorbs a left reduction inside multiplication. -/
theorem reduceB_mul_left {n i : ℕ} (hi : i < n) (a b : ℕ) :
    reduceB n i (reduceB n i a * b) = reduceB n i (a * b) :=
  (reduceB_eq_reduceB_iff hi _ _).mpr (equivB_mul_right (equivB_reduceB hi a) b)

/-- `reduceB n i` absorbs a right reduction inside multiplication. -/
theorem reduceB_mul_right {n i : ℕ} (hi : i < n) (a b : ℕ) :
    reduceB n i (a * reduceB n i b) = reduceB n i (a * b) := by
  rw [Nat.mul_comm a (reduceB n i b), reduceB_mul_left hi, Nat.mul_comm]

@[simp]
theorem reduceB_zero_eq_mod (n m : ℕ) : reduceB n 0 m = m % n := by
  rw [reduceB_def]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · simp

section SemiringInstance

/-- Additive identity `0` in `AlarconAnderson n i` for `2 ≤ n`. -/
instance instZero (n i : ℕ) [hn : Fact (2 ≤ n)] : Zero (AlarconAnderson n i) :=
  ⟨⟨⟨0, lt_of_lt_of_le (by omega) hn.out⟩⟩⟩

/-- Multiplicative identity `1` in `AlarconAnderson n i` for `2 ≤ n`. -/
instance instOne (n i : ℕ) [hn : Fact (2 ≤ n)] : One (AlarconAnderson n i) :=
  ⟨⟨⟨1, lt_of_lt_of_le (by omega) hn.out⟩⟩⟩

/-- Addition on `AlarconAnderson n i` via `reduceB` for `i < n`. -/
instance instAdd (n i : ℕ) [hi : Fact (i < n)] : Add (AlarconAnderson n i) :=
  ⟨fun x y ↦ ⟨⟨reduceB n i (x.val.1 + y.val.1), reduceB_lt hi.out _⟩⟩⟩

/-- Multiplication on `AlarconAnderson n i` via `reduceB` for `i < n`. -/
instance instMul (n i : ℕ) [hi : Fact (i < n)] : Mul (AlarconAnderson n i) :=
  ⟨fun x y ↦ ⟨⟨reduceB n i (x.val.1 * y.val.1), reduceB_lt hi.out _⟩⟩⟩

@[simp] theorem val_zero (n i : ℕ) [Fact (2 ≤ n)] :
    ((0 : AlarconAnderson n i).val : ℕ) = 0 := by rfl

@[simp] theorem val_one (n i : ℕ) [Fact (2 ≤ n)] :
    ((1 : AlarconAnderson n i).val : ℕ) = 1 := by rfl

@[simp] theorem val_add (n i : ℕ) [Fact (i < n)] (x y : AlarconAnderson n i) :
    ((x + y).val : ℕ) = reduceB n i (x.val.1 + y.val.1) := by rfl

@[simp] theorem val_mul (n i : ℕ) [Fact (i < n)] (x y : AlarconAnderson n i) :
    ((x * y).val : ℕ) = reduceB n i (x.val.1 * y.val.1) := by rfl

/-- Commutative semiring structure on `AlarconAnderson n i` for `2 ≤ n` and `i < n`. -/
instance instCommSemiring (n i : ℕ) [hn : Fact (2 ≤ n)] [hi : Fact (i < n)] :
    CommSemiring (AlarconAnderson n i) where
  add_assoc a b c := AlarconAnderson.ext <| Fin.ext <| by
    simp [reduceB_add_left hi.out, reduceB_add_right hi.out, Nat.add_assoc]
  zero_add a := AlarconAnderson.ext <| Fin.ext <| by simp
  add_zero a := AlarconAnderson.ext <| Fin.ext <| by simp
  nsmul k a := ⟨⟨reduceB n i (k * a.val.1), reduceB_lt hi.out _⟩⟩
  nsmul_zero a := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i (0 * a.val.1) = 0
    rw [zero_mul, reduceB_of_lt (lt_of_lt_of_le (by omega) hn.out)]
  nsmul_succ k a := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i ((k + 1) * a.val.1) = reduceB n i (reduceB n i (k * a.val.1) + a.val.1)
    rw [Nat.succ_mul, reduceB_add_left hi.out]
  add_comm a b := AlarconAnderson.ext <| Fin.ext <| by simp [Nat.add_comm]
  mul_assoc a b c := AlarconAnderson.ext <| Fin.ext <| by
    simp [reduceB_mul_left hi.out, reduceB_mul_right hi.out, Nat.mul_assoc]
  zero_mul a := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i (0 * a.val.1) = 0
    rw [zero_mul, reduceB_of_lt (lt_of_lt_of_le (by omega) hn.out)]
  mul_zero a := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i (a.val.1 * 0) = 0
    rw [mul_zero, reduceB_of_lt (lt_of_lt_of_le (by omega) hn.out)]
  one_mul a := AlarconAnderson.ext <| Fin.ext <| by simp
  mul_one a := AlarconAnderson.ext <| Fin.ext <| by simp
  npow k a := ⟨⟨reduceB n i (a.val.1 ^ k), reduceB_lt hi.out _⟩⟩
  npow_zero a := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i (a.val.1 ^ 0) = 1
    rw [pow_zero, reduceB_of_lt (lt_of_lt_of_le (by omega) hn.out)]
  npow_succ k a := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i (a.val.1 ^ (k + 1)) = reduceB n i (reduceB n i (a.val.1 ^ k) * a.val.1)
    rw [pow_succ, reduceB_mul_left hi.out]
  left_distrib a b c := AlarconAnderson.ext <| Fin.ext <| by
    simp [reduceB_mul_right hi.out, reduceB_add_left hi.out, reduceB_add_right hi.out, Nat.mul_add]
  right_distrib a b c := AlarconAnderson.ext <| Fin.ext <| by
    simp [reduceB_mul_left hi.out, reduceB_add_left hi.out, reduceB_add_right hi.out, Nat.add_mul]
  mul_comm a b := AlarconAnderson.ext <| Fin.ext <| by simp [Nat.mul_comm]
  natCast k := ⟨⟨reduceB n i k, reduceB_lt hi.out _⟩⟩
  natCast_zero := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i 0 = 0
    rw [reduceB_of_lt (lt_of_lt_of_le (by omega) hn.out)]
  natCast_succ k := AlarconAnderson.ext <| Fin.ext <| by
    change reduceB n i (k + 1) = reduceB n i (reduceB n i k + 1)
    rw [reduceB_add_left hi.out]

variable (n i : ℕ) [hn : Fact (2 ≤ n)] [hi : Fact (i < n)]

@[simp]
theorem val_natCast (k : ℕ) : ((k : AlarconAnderson n i).val : ℕ) = reduceB n i k := by rfl

@[simp]
theorem natCast_val (x : AlarconAnderson n i) : (x.val.1 : AlarconAnderson n i) = x :=
  AlarconAnderson.ext <| Fin.ext <| by simp

/-- The canonical coercion `ℕ → AlarconAnderson n i` is surjective. -/
theorem natCast_surjective : Function.Surjective (Nat.cast : ℕ → AlarconAnderson n i) :=
  fun x ↦ ⟨x.val.1, natCast_val n i x⟩

/-- The canonical semiring homomorphism `ℕ →+* AlarconAnderson n i` is surjective. -/
theorem natCastRingHom_surjective :
    Function.Surjective (Nat.castRingHom (AlarconAnderson n i)) :=
  natCast_surjective n i

theorem natCast_eq_natCast_iff {a b : ℕ} :
    (a : AlarconAnderson n i) = (b : AlarconAnderson n i) ↔ equivB n i a b := by
  constructor
  · intro h
    exact (reduceB_eq_reduceB_iff hi.out a b).mp (congrArg (fun x ↦ (x.val : ℕ)) h)
  · intro h
    exact AlarconAnderson.ext <| Fin.ext <| (reduceB_eq_reduceB_iff hi.out a b).mpr h

/-- `AlarconAnderson n i` is nontrivial (`0 ≠ 1`) for `2 ≤ n` and `i < n`. -/
instance instNontrivial : Nontrivial (AlarconAnderson n i) :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg (fun x ↦ (x.val : ℕ)) h⟩⟩

/-- `AlarconAnderson n i` has no zero divisors whenever `1 ≤ i < n` and `2 ≤ n`. -/
instance instNoZeroDivisors [hi1 : Fact (1 ≤ i)] : NoZeroDivisors (AlarconAnderson n i) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_contra! hne
    have hx : 0 < x.val.1 := Nat.pos_of_ne_zero fun h ↦ hne.1 (AlarconAnderson.ext (Fin.ext h))
    have hy : 0 < y.val.1 := Nat.pos_of_ne_zero fun h ↦ hne.2 (AlarconAnderson.ext (Fin.ext h))
    have hmul : 1 ≤ x.val.1 * y.val.1 := Nat.mul_pos hx hy
    have hred : 1 ≤ reduceB n i (x.val.1 * y.val.1) := by
      rw [reduceB_def]
      split_ifs
      · exact hmul
      · exact le_trans hi1.out (Nat.le_add_right i _)
    have h0 := congrArg (fun z ↦ (z.val : ℕ)) hxy
    simp at h0
    omega

end SemiringInstance

/-- `B(4, 0)` has zero divisors (`2 * 2 = 0`), showing `B(n, 0)` need not be a semidomain. -/
theorem not_noZeroDivisors_four_zero : ¬ NoZeroDivisors (AlarconAnderson 4 0) := by
  intro _
  have hmul : (2 : AlarconAnderson 4 0) * 2 = 0 := by decide
  rcases mul_eq_zero.mp hmul with h2 | h2
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)

/-- Semiring isomorphism `B(n, 0) ≃+* ZMod n` for `2 ≤ n`. -/
def ringEquivZMod (n : ℕ) [hn : Fact (2 ≤ n)] : AlarconAnderson n 0 ≃+* ZMod n where
  toFun x := (x.val.1 : ZMod n)
  invFun z := ⟨⟨z.val, @ZMod.val_lt n ⟨by have := hn.out; omega⟩ z⟩⟩
  left_inv x := by
    apply AlarconAnderson.ext; apply Fin.ext
    simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt x.val.isLt
  right_inv z := @ZMod.natCast_zmod_val n ⟨by have := hn.out; omega⟩ z
  map_mul' x y := by
    simp only [val_mul, reduceB_zero_eq_mod, ZMod.natCast_mod, Nat.cast_mul]
  map_add' x y := by
    simp only [val_add, reduceB_zero_eq_mod, ZMod.natCast_mod, Nat.cast_add]

@[simp]
theorem ringEquivZMod_apply (n : ℕ) [Fact (2 ≤ n)] (x : AlarconAnderson n 0) :
    ringEquivZMod n x = (x.val.1 : ZMod n) := by rfl

/-- Semiring isomorphism `B(2, 1) ≃+* BooleanSemiring`. -/
def ringEquivBooleanSemiring : AlarconAnderson 2 1 ≃+* BooleanSemiring where
  toFun x := ⟨decide (x.val.1 ≠ 0)⟩
  invFun b := if b.toBool then 1 else 0
  left_inv x := by
    rcases x with ⟨x⟩
    fin_cases x <;> decide
  right_inv b := by
    rcases b with ⟨_ | _⟩ <;> decide
  map_mul' x y := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> decide
  map_add' x y := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> decide

@[simp]
theorem ringEquivBooleanSemiring_apply (x : AlarconAnderson 2 1) :
    ringEquivBooleanSemiring x = ⟨decide (x.val.1 ≠ 0)⟩ := by rfl

/-! ### 4. `equivB`-Saturation and Order Isomorphism of Prime Spectra -/

/-- An ideal `I` of `ℕ` is `B(n, i)`-saturated when it respects `equivB n i`. -/
def IsSaturated (n i : ℕ) (I : Ideal ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, equivB n i a b → (a ∈ I ↔ b ∈ I)

theorem isSaturated_def (n i : ℕ) (I : Ideal ℕ) :
    IsSaturated n i I = ∀ ⦃a b : ℕ⦄, equivB n i a b → (a ∈ I ↔ b ∈ I) := by rfl

@[simp, grind =]
theorem isSaturated_iff {n i : ℕ} {I : Ideal ℕ} :
    IsSaturated n i I ↔ ∀ ⦃a b : ℕ⦄, equivB n i a b → (a ∈ I ↔ b ∈ I) := by rfl

section Saturation

theorem isSaturated_bot_iff {n i : ℕ} (hn : 2 ≤ n) : IsSaturated n i ⊥ ↔ 1 ≤ i := by
  constructor
  · intro h
    by_contra hi0
    have hi_eq : i = 0 := by omega
    subst hi_eq
    have heqv : equivB n 0 0 n := Or.inr ⟨Nat.zero_le _, Nat.zero_le _, by simp [Nat.ModEq]⟩
    have hn0 : n ∈ (⊥ : Ideal ℕ) := (h heqv).mp (Submodule.zero_mem ⊥)
    simp only [Submodule.mem_bot] at hn0
    omega
  · intro hi1 a b hab
    rcases hab with ⟨_, _, rfl⟩ | ⟨ha, hb, _⟩
    · rfl
    · have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      simp [Submodule.mem_bot, ha0, hb0]

theorem isSaturated_maximalIdeal_iff {n i : ℕ} (hi : i < n) :
    IsSaturated n i (IsLocalRing.maximalIdeal ℕ) ↔ 2 ≤ i := by
  constructor
  · intro h
    by_contra hi2
    have hi1 : i ≤ 1 := by omega
    have heqv : equivB n i 1 (1 + (n - i)) :=
      Or.inr ⟨hi1, by omega, by simp [Nat.ModEq]⟩
    have hnnot : 1 + (n - i) ∉ IsLocalRing.maximalIdeal ℕ := by
      rw [← h heqv, Nat.mem_maximalIdeal_iff]
      simp
    rw [Nat.mem_maximalIdeal_iff] at hnnot
    omega
  · intro hi2 a b hab
    rcases hab with ⟨_, _, rfl⟩ | ⟨ha, hb, _⟩
    · rfl
    · have ha1 : a ≠ 1 := by omega
      have hb1 : b ≠ 1 := by omega
      simp [ha1, hb1]

theorem isSaturated_span_singleton_prime_iff {n i p : ℕ} (hp : p.Prime) :
    IsSaturated n i (Ideal.span ({p} : Set ℕ)) ↔ p ∣ n - i := by
  constructor
  · intro h
    have ha : i ≤ p * (i + 1) := by nlinarith [hp.one_lt]
    have heqv : equivB n i (p * (i + 1)) (p * (i + 1) + (n - i)) :=
      Or.inr ⟨ha, by omega, by simp [Nat.ModEq]⟩
    have hmem : p * (i + 1) ∈ Ideal.span ({p} : Set ℕ) :=
      Ideal.mem_span_singleton.mpr (dvd_mul_right p _)
    have hmem' := (h heqv).mp hmem
    rw [Ideal.mem_span_singleton] at hmem'
    exact (Nat.dvd_add_right (dvd_mul_right p _)).mp hmem'
  · intro hdvd a b hab
    rcases hab with ⟨_, _, rfl⟩ | ⟨_, _, hmod⟩
    · rfl
    · have hmodp : a ≡ b [MOD p] := Nat.ModEq.of_dvd hdvd hmod
      simp only [Ideal.mem_span_singleton, Nat.dvd_iff_mod_eq_zero]
      rw [show a % p = b % p from hmodp]

end Saturation

section SpectrumMap

variable (n i : ℕ) [hn : Fact (2 ≤ n)] [hi : Fact (i < n)]

/-- Pulling back any ideal of `AlarconAnderson n i` along `Nat.cast` yields an
`equivB n i`-saturated ideal of `ℕ`. -/
theorem comap_natCast_isSaturated (I : Ideal (AlarconAnderson n i)) :
    IsSaturated n i (I.comap (Nat.castRingHom (AlarconAnderson n i))) := by
  intro a b hab
  simp only [Ideal.mem_comap, Nat.coe_castRingHom]
  rw [(natCast_eq_natCast_iff n i).mpr hab]

/-- Pushing an `equivB n i`-saturated ideal of `ℕ` forward to `AlarconAnderson n i` and pulling it
back recovers the original ideal. -/
theorem comap_map_natCast_eq_self {I : Ideal ℕ} (hI : IsSaturated n i I) :
    (I.map (Nat.castRingHom (AlarconAnderson n i))).comap
        (Nat.castRingHom (AlarconAnderson n i)) = I := by
  apply le_antisymm
  · intro a ha
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ (natCastRingHom_surjective n i)] at ha
    obtain ⟨b, hb, hab⟩ := ha
    exact (hI ((natCast_eq_natCast_iff n i).mp hab)).mp hb
  · exact Ideal.le_comap_map

/-- The forward image of an `equivB n i`-saturated prime ideal of `ℕ` in `AlarconAnderson n i`
is prime. -/
theorem isPrime_map_natCast {I : Ideal ℕ} (hI : I.IsPrime) (hsat : IsSaturated n i I) :
    (I.map (Nat.castRingHom (AlarconAnderson n i))).IsPrime := by
  refine ⟨fun htop ↦ hI.ne_top ?_, fun {x y} hxy ↦ ?_⟩
  · rw [← comap_map_natCast_eq_self n i hsat, htop, Ideal.comap_top]
  · obtain ⟨a, rfl⟩ := natCastRingHom_surjective n i x
    obtain ⟨b, rfl⟩ := natCastRingHom_surjective n i y
    rw [← map_mul] at hxy
    have hab : a * b ∈ I := by
      rw [← comap_map_natCast_eq_self n i hsat, Ideal.mem_comap]
      exact hxy
    rcases hI.mem_or_mem hab with ha | hb
    · exact Or.inl (Ideal.mem_map_of_mem _ ha)
    · exact Or.inr (Ideal.mem_map_of_mem _ hb)

end SpectrumMap

/-- Order isomorphism between `PrimeSpectrum (AlarconAnderson n i)` and `equivB`-saturated
prime ideals of `ℕ`. -/
def primeSpectrumOrderIso (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)] :
    PrimeSpectrum (AlarconAnderson n i) ≃o {Q : PrimeSpectrum ℕ // IsSaturated n i Q.asIdeal} where
  toFun P := ⟨⟨P.asIdeal.comap (Nat.castRingHom (AlarconAnderson n i)), inferInstance⟩,
    comap_natCast_isSaturated n i P.asIdeal⟩
  invFun Q := ⟨Q.1.asIdeal.map (Nat.castRingHom (AlarconAnderson n i)),
    isPrime_map_natCast n i Q.1.isPrime Q.2⟩
  left_inv P := PrimeSpectrum.ext <|
    Ideal.map_comap_of_surjective _ (natCastRingHom_surjective n i) P.asIdeal
  right_inv Q := Subtype.ext <| PrimeSpectrum.ext <| comap_map_natCast_eq_self n i Q.2
  map_rel_iff' := Ideal.comap_le_comap_iff_of_surjective _ (natCastRingHom_surjective n i) _ _

@[simp]
theorem primeSpectrumOrderIso_apply_asIdeal (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)]
    (P : PrimeSpectrum (AlarconAnderson n i)) :
    (primeSpectrumOrderIso n i P).1.asIdeal =
      P.asIdeal.comap (Nat.castRingHom (AlarconAnderson n i)) := by rfl

@[simp]
theorem primeSpectrumOrderIso_symm_apply_asIdeal (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)]
    (Q : {Q : PrimeSpectrum ℕ // IsSaturated n i Q.asIdeal}) :
    ((primeSpectrumOrderIso n i).symm Q).asIdeal =
      Q.1.asIdeal.map (Nat.castRingHom (AlarconAnderson n i)) := by rfl

/-- `PrimeSpectrum (AlarconAnderson n i)` is finite. -/
instance instFinitePrimeSpectrum (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)] :
    Finite (PrimeSpectrum (AlarconAnderson n i)) :=
  Finite.of_injective (fun P : PrimeSpectrum (AlarconAnderson n i) ↦
    (P.asIdeal : Set (AlarconAnderson n i)))
    (fun _ _ h ↦ PrimeSpectrum.ext (SetLike.coe_injective h))

end AlarconAnderson

end Papers.arxiv_2510_22355
