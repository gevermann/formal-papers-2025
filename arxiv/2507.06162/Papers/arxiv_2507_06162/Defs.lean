module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns,
   "Shifting Zeckendorf and Chung-Graham representations", arXiv:2507.06162 (v1),
   https://arxiv.org/abs/2507.06162v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.ChungGraham.Basic
public import PaperLib.NumberTheory.Additive.ChungGraham.GoldenShift
public import PaperLib.NumberTheory.Additive.ChungGraham.Shift

/-!
# Core Definitions for Shifting Zeckendorf and Chung–Graham Representations

Definitions and basic definitional API for Rob Burns,
*"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### 1. Zeckendorf sequence definitions -/

/-- A finitely supported sequence `a : ℕ →₀ ℕ` is a valid **Zeckendorf sequence** if every entry
lies in `{0, 1}` and no two consecutive entries are both nonzero (`a i * a (i + 1) = 0`). -/
def IsZeckendorfSeq (a : ℕ →₀ ℕ) : Prop :=
  (∀ i, a i ≤ 1) ∧ ∀ i, a i * a (i + 1) = 0

/-- Definitional unfolding of `IsZeckendorfSeq`. -/
theorem isZeckendorfSeq_def (a : ℕ →₀ ℕ) :
    IsZeckendorfSeq a ↔ (∀ i, a i ≤ 1) ∧ ∀ i, a i * a (i + 1) = 0 :=
  Iff.rfl

/-- Every entry of a valid Zeckendorf sequence is at most `1`. -/
theorem IsZeckendorfSeq.le_one {a : ℕ →₀ ℕ} (ha : IsZeckendorfSeq a) (i : ℕ) : a i ≤ 1 :=
  ha.1 i

/-- No two consecutive entries of a valid Zeckendorf sequence are both nonzero. -/
theorem IsZeckendorfSeq.mul_succ_eq_zero {a : ℕ →₀ ℕ} (ha : IsZeckendorfSeq a) (i : ℕ) :
    a i * a (i + 1) = 0 :=
  ha.2 i

/-- Every entry of a valid Zeckendorf sequence is either `0` or `1`. -/
theorem IsZeckendorfSeq.eq_zero_or_one {a : ℕ →₀ ℕ} (ha : IsZeckendorfSeq a) (i : ℕ) :
    a i = 0 ∨ a i = 1 := by
  have := ha.le_one i
  omega

/-- The zero finitely supported sequence is a valid Zeckendorf sequence. -/
@[simp, grind .]
theorem isZeckendorfSeq_zero : IsZeckendorfSeq (0 : ℕ →₀ ℕ) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The canonical Zeckendorf sequence `ℕ →₀ ℕ` associated with `n : ℕ`, having coefficient `1` at
`i` iff `i + 2 ∈ n.zeckendorf`. -/
noncomputable def zeckendorfSeq (n : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (n.zeckendorf.toFinset.image (· - 2))
    (fun i ↦ if i + 2 ∈ n.zeckendorf then 1 else 0) fun i hi ↦ by
      have hmem : i + 2 ∈ n.zeckendorf := by by_contra hnot; simp [hnot] at hi
      exact Finset.mem_image.mpr ⟨i + 2, List.mem_toFinset.mpr hmem, by omega⟩

/-- Pointwise evaluation of `zeckendorfSeq`. -/
@[simp]
theorem zeckendorfSeq_apply (n i : ℕ) :
    zeckendorfSeq n i = if i + 2 ∈ n.zeckendorf then 1 else 0 :=
  Finsupp.onFinset_apply

/-- The Zeckendorf sequence of `0` is the zero sequence. -/
@[simp, grind =]
theorem zeckendorfSeq_zero : zeckendorfSeq 0 = 0 := by
  ext i
  simp

/-! ### 2. Zeckendorf minimal-index classes `A_k`, `F_{even}`, and `F_{odd}` -/

/-- The Zeckendorf minimal-index class `A_k`: positive integers whose least Zeckendorf index
is `k`. -/
def zeckendorfMinClass (k : ℕ) : Set ℕ :=
  {n : ℕ | k ∈ n.zeckendorf ∧ ∀ j ∈ n.zeckendorf, k ≤ j}

/-- Membership characterization for `zeckendorfMinClass`. -/
theorem mem_zeckendorfMinClass_iff {k n : ℕ} :
    n ∈ zeckendorfMinClass k ↔ k ∈ n.zeckendorf ∧ ∀ j ∈ n.zeckendorf, k ≤ j :=
  Iff.rfl

/-- The set `F_{even}` of positive integers with even minimal Zeckendorf index. -/
def zeckendorfFibEven : Set ℕ :=
  ⋃ k ≥ (1 : ℕ), zeckendorfMinClass (2 * k)

/-- The set `F_{odd}` of positive integers with odd minimal Zeckendorf index. -/
def zeckendorfFibOdd : Set ℕ :=
  ⋃ k ≥ (1 : ℕ), zeckendorfMinClass (2 * k + 1)

/-- Membership in `zeckendorfFibEven` in terms of minimal Zeckendorf index parity. -/
theorem mem_zeckendorfFibEven_iff {n : ℕ} :
    n ∈ zeckendorfFibEven ↔ ∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j := by
  simp only [zeckendorfFibEven, Set.mem_iUnion, exists_prop, mem_zeckendorfMinClass_iff]
  constructor
  · rintro ⟨r, _, hmem, hmin⟩
    exact ⟨2 * r, hmem, even_two_mul r, hmin⟩
  · rintro ⟨k, hk_mem, ⟨r, rfl⟩, hk_min⟩
    have hk2 : 2 ≤ r + r := (isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem
    exact ⟨r, by omega, by rwa [two_mul], fun j hj ↦ by have := hk_min j hj; omega⟩

/-- Scoped decidability of membership in `zeckendorfFibEven`. -/
scoped instance instDecidableMemZeckendorfFibEven (n : ℕ) : Decidable (n ∈ zeckendorfFibEven) :=
  decidable_of_iff (∃ k ∈ n.zeckendorf, k % 2 = 0 ∧ ∀ j ∈ n.zeckendorf, k ≤ j) <| by
    rw [mem_zeckendorfFibEven_iff]
    exact ⟨fun ⟨k, hk, hev, hmin⟩ ↦ ⟨k, hk, Nat.even_iff.mpr hev, hmin⟩,
      fun ⟨k, hk, hev, hmin⟩ ↦ ⟨k, hk, Nat.even_iff.mp hev, hmin⟩⟩

/-- Membership in `zeckendorfFibOdd` in terms of minimal Zeckendorf index parity. -/
theorem mem_zeckendorfFibOdd_iff {n : ℕ} :
    n ∈ zeckendorfFibOdd ↔ ∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j := by
  simp only [zeckendorfFibOdd, Set.mem_iUnion, exists_prop, mem_zeckendorfMinClass_iff]
  constructor
  · rintro ⟨r, _, hmem, hmin⟩
    exact ⟨2 * r + 1, hmem, ⟨r, rfl⟩, hmin⟩
  · rintro ⟨k, hk_mem, ⟨r, rfl⟩, hk_min⟩
    have hk2 : 2 ≤ 2 * r + 1 := (isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem
    exact ⟨r, by omega, hk_mem, hk_min⟩

/-! ### 3. Zero-prefix sets `U_k` and `U_k^+` -/

/-- The zero-prefix Zeckendorf set `U_k`: natural numbers `n` (including `0`) with
`∀ j ∈ n.zeckendorf, k + 2 ≤ j`. -/
def zeckendorfZeroPrefix (k : ℕ) : Set ℕ :=
  {n : ℕ | ∀ j ∈ n.zeckendorf, k + 2 ≤ j}

/-- The positive zero-prefix Zeckendorf union `U_k^+ = ⋃ i ≥ k + 2, zeckendorfMinClass i`. -/
def zeckendorfZeroPrefixPos (k : ℕ) : Set ℕ :=
  ⋃ i ≥ k + 2, zeckendorfMinClass i

/-- Membership characterization for `zeckendorfZeroPrefix`. -/
theorem mem_zeckendorfZeroPrefix_iff {k n : ℕ} :
    n ∈ zeckendorfZeroPrefix k ↔ ∀ j ∈ n.zeckendorf, k + 2 ≤ j :=
  Iff.rfl

/-- Membership characterization for `zeckendorfZeroPrefixPos`. -/
theorem mem_zeckendorfZeroPrefixPos_iff {k n : ℕ} :
    n ∈ zeckendorfZeroPrefixPos k ↔ ∃ i ≥ k + 2, n ∈ zeckendorfMinClass i := by
  simp [zeckendorfZeroPrefixPos]

/-- `0` always belongs to `zeckendorfZeroPrefix k`. -/
theorem zero_mem_zeckendorfZeroPrefix (k : ℕ) : 0 ∈ zeckendorfZeroPrefix k := by
  simp [mem_zeckendorfZeroPrefix_iff]

/-! ### 4. Binary Zeckendorf prefix words `R_b` and Dekking's offset `γ_b` -/

/-- A finite list `b : List ℕ` is a valid Zeckendorf prefix word (containing no `11`) when every
entry is at most `1` and `b[i]! * b[i + 1]! = 0` for all `i + 1 < b.length`. -/
def IsNoAdjacentOnes (b : List ℕ) : Prop :=
  (∀ x ∈ b, x ≤ 1) ∧ ∀ i, i + 1 < b.length → b[i]! * b[i + 1]! = 0

/-- Definitional unfolding of `IsNoAdjacentOnes`. -/
theorem isNoAdjacentOnes_def (b : List ℕ) :
    IsNoAdjacentOnes b ↔
      (∀ x ∈ b, x ≤ 1) ∧ ∀ i, i + 1 < b.length → b[i]! * b[i + 1]! = 0 :=
  Iff.rfl

/-- The Zeckendorf prefix set `R_b`: natural numbers `n` whose Zeckendorf sequence agrees with
`b` on all indices `i < b.length`. -/
def zeckendorfPrefixSet (b : List ℕ) : Set ℕ :=
  {n : ℕ | ∀ i, i < b.length → zeckendorfSeq n i = b[i]!}

/-- Definitional unfolding of `zeckendorfPrefixSet`. -/
theorem zeckendorfPrefixSet_def (b : List ℕ) :
    zeckendorfPrefixSet b = {n : ℕ | ∀ i, i < b.length → zeckendorfSeq n i = b[i]!} := by
  ext n
  rfl

/-- Membership characterization for `zeckendorfPrefixSet` via `zeckendorfSeq`. -/
theorem mem_zeckendorfPrefixSet_iff {b : List ℕ} {n : ℕ} :
    n ∈ zeckendorfPrefixSet b ↔ ∀ i, i < b.length → zeckendorfSeq n i = b[i]! :=
  Iff.rfl

/-- Dekking's integer offset `γ_b` associated with a binary prefix word `b` of length `m`:
`∑ i ∈ Finset.range (m - 1), b[i]! * F_{i+2} - F_{m+1}` if `b[m - 1]! = 0`, and
`∑ i ∈ Finset.range m, b[i]! * F_{i+2} - F_{m+2}` otherwise. -/
@[expose] def dekkingGamma (b : List ℕ) : ℤ :=
  let m := b.length
  if b[m - 1]! = 0 then
    (∑ i ∈ Finset.range (m - 1), (b[i]! : ℤ) * fib (i + 2)) - fib (m + 1)
  else
    (∑ i ∈ Finset.range m, (b[i]! : ℤ) * fib (i + 2)) - fib (m + 2)

/-- Definitional unfolding of `dekkingGamma`. -/
theorem dekkingGamma_def (b : List ℕ) :
    dekkingGamma b =
      let m := b.length
      if b[m - 1]! = 0 then
        (∑ i ∈ Finset.range (m - 1), (b[i]! : ℤ) * fib (i + 2)) - fib (m + 1)
      else
        (∑ i ∈ Finset.range m, (b[i]! : ℤ) * fib (i + 2)) - fib (m + 2) :=
  rfl

/-! ### 5. Chung–Graham minimal-index classes `B_{2k}`, `B_{2k}^{(1)}`,
  `B_{2k}^{(2)}` and A276885 -/

/-- The Chung–Graham minimal-index class `B_{2k}`: positive integers whose smallest nonzero
Chung–Graham summand is at `F_{2k}`. -/
def cgMinClass (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ k ∧ 0 < cgDigit n (k - 1) ∧ ∀ r < k - 1, cgDigit n r = 0}

/-- The Chung–Graham minimal-index class `B_{2k}^{(1)}` where the least nonzero digit is `1`. -/
def cgMinClassOne (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ k ∧ cgDigit n (k - 1) = 1 ∧ ∀ r < k - 1, cgDigit n r = 0}

/-- The Chung–Graham minimal-index class `B_{2k}^{(2)}` where the least nonzero digit is `2`. -/
def cgMinClassTwo (k : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ k ∧ cgDigit n (k - 1) = 2 ∧ ∀ r < k - 1, cgDigit n r = 0}

/-- Membership characterization for `cgMinClass`. -/
theorem mem_cgMinClass_iff {k n : ℕ} :
    n ∈ cgMinClass k ↔ 1 ≤ k ∧ 0 < cgDigit n (k - 1) ∧ ∀ r < k - 1, cgDigit n r = 0 :=
  Iff.rfl

/-- Membership characterization for `cgMinClassOne`. -/
theorem mem_cgMinClassOne_iff {k n : ℕ} :
    n ∈ cgMinClassOne k ↔ 1 ≤ k ∧ cgDigit n (k - 1) = 1 ∧ ∀ r < k - 1, cgDigit n r = 0 :=
  Iff.rfl

/-- Membership characterization for `cgMinClassTwo`. -/
theorem mem_cgMinClassTwo_iff {k n : ℕ} :
    n ∈ cgMinClassTwo k ↔ 1 ≤ k ∧ cgDigit n (k - 1) = 2 ∧ ∀ r < k - 1, cgDigit n r = 0 :=
  Iff.rfl

/-- The set of values of OEIS A276885 (`sc`): `{2 * ⌊n * φ⌋₊ + n + 1 : n ≥ 0}`. -/
def oeisA276885Set : Set ℕ :=
  {x : ℕ | ∃ n : ℕ, x = 2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1}

/-- Definitional unfolding of `oeisA276885Set`. -/
theorem oeisA276885Set_def :
    oeisA276885Set = {x : ℕ | ∃ n : ℕ, x = 2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1} := by
  ext x
  rfl

/-- Membership characterization for `oeisA276885Set`. -/
theorem mem_oeisA276885Set_iff {x : ℕ} :
    x ∈ oeisA276885Set ↔ ∃ n : ℕ, x = 2 * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + n + 1 :=
  Iff.rfl

end Papers.arxiv_2507_06162
