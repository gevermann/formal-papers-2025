module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Cherkaoui, Indrakshi Dey,
   "Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks",
   arXiv:2511.12325, https://arxiv.org/abs/2511.12325. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dyadic-Chaotic Lifting S-Boxes (`arXiv:2511.12325`)

This module formalizes the mathematical objects introduced in Section 2 (`main.tex:99-165`) of
Ilias Cherkaoui and Indrakshi Dey, *"Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer
Security within 6G Networks"* (`arXiv:2511.12325`):

- Definition 2.1 (`main.tex:103-105`): the parameter space `ℬ = {β ∈ ℝ \ ℚ : β > 1}`, the seed
  space `𝒳 = [0, 1)`, the `β`-transformation `T_β(x) = βx - ⌊βx⌋`, and the `β`-expansion digit
  sequence.
- The Parry density `h_β`, normalizing constant `F(β)`, Perron–Frobenius operator `P_β`, and
  Parry measure `μ_β` (`main.tex:124-127`).
- Thresholded binary digits `b_m` (`main.tex:141-148`), `n`-bit block words `φ_{β,x₀}(k)` in
  `Fin (2 ^ n)` (`main.tex:134`), and asymptotic uniform distribution on finite sets.
- Definition 2.5 (`main.tex:150-152`) and conditional sampling times `τ_C(k)` (`main.tex:154-155`):
  dyadic intervals `I_{k,j}`, dyadic convex sets (finite unions of same-rank dyadic intervals),
  and the sampled sequence `s_k = φ_{β,x₀}(τ_C(k))`.

Note on digit indexing: in `main.tex:104`, the `β`-digits are 1-indexed as
`a_n = ⌊β T_β^{n-1}(x)⌋` (`n ≥ 1`), whereas `main.tex:134`
(`φ_{β,x₀}(k) = ∑_{j=0}^{n-1} b_{kn+j} 2^j`) and Algorithm 1 (`main.tex:177`, `(b_m)_{m=0}^{M-1}`)
use 0-based indexing. We define `betaDigit β x m = ⌊β * T_β^[m] x⌋₊` for `m : ℕ` so that
`betaDigit β x m` equals `a_{m+1}` and aligns directly with `main.tex:134` and Algorithm 1 without
off-by-one truncation at `m = 0`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_12325

/-- The parameter space `ℬ = {β ∈ ℝ \ ℚ : β > 1}` (Definition 2.1, `main.tex:104`). -/
def betaParamSpace : Set ℝ :=
  {β : ℝ | Irrational β ∧ 1 < β}

/-- The seed space `𝒳 = [0, 1)` (Definition 2.1, `main.tex:104`). -/
def seedSpace : Set ℝ :=
  Ico (0 : ℝ) 1

/-- The subtype carrier for the seed space `[0, 1)`. -/
abbrev SeedSpace : Type :=
  {x : ℝ // x ∈ seedSpace}

/-- The `β`-transformation `T_β(x) = β x - ⌊β x⌋` (Definition 2.1, `main.tex:104`). -/
noncomputable def betaTransform (β x : ℝ) : ℝ :=
  Int.fract (β * x)

/-- The `β`-transformation restricted as a self-map of `SeedSpace = [0, 1)`. -/
noncomputable def betaTransformOnX (β : ℝ) (x : SeedSpace) : SeedSpace :=
  ⟨betaTransform β x.1, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- The `m`-th (0-indexed) digit of the `β`-expansion of `x`, equal to `a_{m+1} = ⌊β T_β^m(x)⌋`
in Definition 2.1 (`main.tex:104`). -/
noncomputable def betaDigit (β x : ℝ) (m : ℕ) : ℕ :=
  ⌊β * (betaTransform β)^[m] x⌋₊

/-- Binary digit obtained by thresholding a `β`-digit at `⌊β⌋ / 2` (`main.tex:141-148`). -/
noncomputable def thresholdBit (β : ℝ) (a : ℕ) : ℕ :=
  if (a : ℝ) < (⌊β⌋₊ : ℝ) / 2 then 0 else 1

/-- The `m`-th thresholded binary digit `b_m` derived from the `β`-expansion of `x`
(`main.tex:141-148`). -/
noncomputable def binaryDigit (β x : ℝ) (m : ℕ) : ℕ :=
  thresholdBit β (betaDigit β x m)

/-- Little-endian binary integer encoding `∑_{j=0}^{n-1} (b j mod 2) * 2^j` of an `n`-bit block. -/
def bitsToWord (n : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (b j % 2) * 2 ^ j

/-- `bitsToWord n b` always lies strictly below `2 ^ n`. -/
theorem bitsToWord_lt (n : ℕ) (b : ℕ → ℕ) : bitsToWord n b < 2 ^ n := by
  induction n with
  | zero => simp [bitsToWord]
  | succ n ih =>
    have hbit : b n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    rw [bitsToWord, Finset.sum_range_succ, ← bitsToWord]
    calc
      bitsToWord n b + b n % 2 * 2 ^ n < 2 ^ n + 1 * 2 ^ n := by
        have hmul : b n % 2 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ hbit
        omega
      _ = 2 ^ (n + 1) := by ring

/-- The `n`-bit word sequence `φ_{β,x₀}(k) = ∑_{j=0}^{n-1} b_{kn+j} 2^j ∈ Fin (2 ^ n)`
from Theorem 2.4 (`main.tex:134`). -/
noncomputable def blockWord (β : ℝ) (n : ℕ) (x₀ : ℝ) (k : ℕ) : Fin (2 ^ n) :=
  ⟨bitsToWord n (fun j ↦ binaryDigit β x₀ (k * n + j)), bitsToWord_lt n _⟩

/-- The `n`-bit word sequence formed from an arbitrary digitwise binary map `g : ℕ → Bool`
applied to the `β`-digits of `x₀`. -/
noncomputable def blockWordOfMap (β : ℝ) (g : ℕ → Bool) (n : ℕ) (x₀ : ℝ) (k : ℕ) : Fin (2 ^ n) :=
  ⟨bitsToWord n (fun j ↦ if g (betaDigit β x₀ (k * n + j)) then 1 else 0), bitsToWord_lt n _⟩

/-- Asymptotic uniform distribution of a sequence `u : ℕ → α` in a finite type `α`: every value
`w : α` occurs with asymptotic frequency `1 / |α|`. -/
def IsUniformlyDistributed {α : Type*} [Fintype α] (u : ℕ → α) : Prop :=
  ∀ w : α,
    Tendsto (fun N : ℕ ↦ (Nat.card {k : Fin N // u k.val = w} : ℝ) / (N : ℝ))
      atTop (𝓝 ((Fintype.card α : ℝ)⁻¹))

/-- The Parry normalizing constant `F(β) = ∑_{n ≥ 0} β^{-n} T_β^n(1)` (`main.tex:124`). -/
noncomputable def parryNormConst (β : ℝ) : ℝ :=
  ∑' n : ℕ, (β⁻¹) ^ n * (betaTransform β)^[n] 1

/-- The unnormalized Parry density `∑_{n ≥ 0} β^{-n} 1_{[0, T_β^n(1))}(x)` (`main.tex:124`). -/
noncomputable def parryUnnormDensity (β x : ℝ) : ℝ :=
  ∑' n : ℕ, (β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x

/-- The normalized Parry density `h_β(x) = F(β)^{-1} ∑_{n ≥ 0} β^{-n} 1_{[0, T_β^n(1))}(x)`
(`main.tex:124`). -/
noncomputable def parryDensity (β x : ℝ) : ℝ :=
  (parryNormConst β)⁻¹ * parryUnnormDensity β x

/-- The Perron–Frobenius transfer operator `P_β` (`main.tex:126`). -/
noncomputable def perronFrobenius (β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
    f ((x + (a : ℝ)) / β) * seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((x + (a : ℝ)) / β)

/-- The Parry invariant measure `μ_β` on `ℝ`, supported on `seedSpace = [0, 1)` with density
`h_β` with respect to Lebesgue measure (`main.tex:120-128`). -/
noncomputable def parryMeasure (β : ℝ) : Measure ℝ :=
  (volume.restrict seedSpace).withDensity (fun x ↦ ENNReal.ofReal (parryDensity β x))

/-- The Parry invariant measure pulled back to the subtype `SeedSpace = [0, 1)`. -/
noncomputable def parryMeasureOnX (β : ℝ) : Measure SeedSpace :=
  (parryMeasure β).comap Subtype.val

/-- The dyadic interval `I_{k,j} = [j / 2^k, (j + 1) / 2^k)` of rank `k`
(Definition 2.5, `main.tex:151`). -/
noncomputable def dyadicInterval (k j : ℕ) : Set ℝ :=
  Ico ((j : ℝ) / (2 : ℝ) ^ k) (((j : ℝ) + 1) / (2 : ℝ) ^ k)

/-- A dyadic convex set is any finite union of dyadic intervals of the same rank
(Definition 2.5, `main.tex:151-152`). -/
def IsDyadicConvexSet (C : Set ℝ) : Prop :=
  ∃ (k : ℕ) (J : Finset (Fin (2 ^ k))), C = ⋃ j ∈ J, dyadicInterval k j.val

/-- Conditional sampling times `τ_C(0) = 0`, `τ_C(n + 1) = min {m > τ_C(n) : T_β^m(x₀) ∈ C}`
(`main.tex:154-155`). -/
noncomputable def samplingTime (β : ℝ) (C : Set ℝ) (x₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {m : ℕ | samplingTime β C x₀ n < m ∧ (betaTransform β)^[m] x₀ ∈ C}

/-- The dyadically sampled word sequence `s_k = φ_{β,x₀}(τ_C(k)) ∈ Fin (2 ^ n)`
(`main.tex:155`). -/
noncomputable def sampledWord (β : ℝ) (C : Set ℝ) (n : ℕ) (x₀ : ℝ) (k : ℕ) : Fin (2 ^ n) :=
  blockWord β n x₀ (samplingTime β C x₀ k)

/-! ### Basic semantic API for parameter space, seed space, and `β`-transformation -/

theorem mem_betaParamSpace {β : ℝ} : β ∈ betaParamSpace ↔ Irrational β ∧ 1 < β :=
  Iff.rfl

theorem betaParamSpace_irrational {β : ℝ} (hβ : β ∈ betaParamSpace) : Irrational β :=
  hβ.1

theorem betaParamSpace_one_lt {β : ℝ} (hβ : β ∈ betaParamSpace) : 1 < β :=
  hβ.2

theorem mem_seedSpace {x : ℝ} : x ∈ seedSpace ↔ 0 ≤ x ∧ x < 1 :=
  Iff.rfl

@[measurability]
theorem measurableSet_seedSpace : MeasurableSet seedSpace :=
  measurableSet_Ico

theorem betaTransform_nonneg (β x : ℝ) : 0 ≤ betaTransform β x :=
  Int.fract_nonneg (β * x)

theorem betaTransform_lt_one (β x : ℝ) : betaTransform β x < 1 :=
  Int.fract_lt_one (β * x)

theorem betaTransform_mem_seedSpace (β x : ℝ) : betaTransform β x ∈ seedSpace :=
  ⟨betaTransform_nonneg β x, betaTransform_lt_one β x⟩

theorem betaTransform_iterate_mem_seedSpace (β : ℝ) {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ) :
    (betaTransform β)^[m] x ∈ seedSpace := by
  cases m with
  | zero => exact hx
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact betaTransform_mem_seedSpace β _

theorem betaTransform_iterate_nonneg (β : ℝ) {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ) :
    0 ≤ (betaTransform β)^[m] x :=
  (betaTransform_iterate_mem_seedSpace β hx m).1

theorem betaTransform_iterate_lt_one (β : ℝ) {x : ℝ} (hx : x ∈ seedSpace) (m : ℕ) :
    (betaTransform β)^[m] x < 1 :=
  (betaTransform_iterate_mem_seedSpace β hx m).2

theorem betaTransform_iterate_one_nonneg (β : ℝ) (n : ℕ) :
    0 ≤ (betaTransform β)^[n] 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact betaTransform_nonneg β _

theorem betaTransform_iterate_one_le_one (β : ℝ) (n : ℕ) :
    (betaTransform β)^[n] 1 ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact (betaTransform_lt_one β _).le

theorem betaTransform_eq_sub_intFloor (β x : ℝ) :
    betaTransform β x = β * x - ⌊β * x⌋ := by
  rfl

theorem betaTransform_eq_sub_natFloor {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    betaTransform β x = β * x - (⌊β * x⌋₊ : ℝ) := by
  have hnonneg : 0 ≤ β * x := mul_nonneg hβ hx
  rw [betaTransform_eq_sub_intFloor, ← Int.natCast_floor_eq_floor hnonneg, Int.cast_natCast]

theorem betaTransform_eq_of_mem_Ico {β x : ℝ} {m : ℤ}
    (hm₁ : (m : ℝ) ≤ β * x) (hm₂ : β * x < (m : ℝ) + 1) :
    betaTransform β x = β * x - (m : ℝ) := by
  have hfl : ⌊β * x⌋ = m := Int.floor_eq_iff.mpr ⟨hm₁, hm₂⟩
  rw [betaTransform_eq_sub_intFloor, hfl]

theorem betaTransform_eq_mul_of_lt_one {β x : ℝ} (h0 : 0 ≤ β * x) (h1 : β * x < 1) :
    betaTransform β x = β * x := by
  have h := betaTransform_eq_of_mem_Ico (m := 0) (by simpa using h0) (by simpa using h1)
  simpa using h

@[simp]
theorem betaTransform_zero (β : ℝ) : betaTransform β 0 = 0 := by
  simp [betaTransform]

@[fun_prop]
theorem measurable_betaTransform (β : ℝ) : Measurable (betaTransform β) :=
  (measurable_const.mul measurable_id).fract

theorem betaTransformOnX_val (β : ℝ) (x : SeedSpace) :
    (betaTransformOnX β x).val = betaTransform β x.val := by
  rfl

theorem betaTransformOnX_iterate_val (β : ℝ) (x : SeedSpace) (n : ℕ) :
    ((betaTransformOnX β)^[n] x).val = (betaTransform β)^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (betaTransformOnX β x)

@[fun_prop]
theorem measurable_betaTransformOnX (β : ℝ) : Measurable (betaTransformOnX β) :=
  ((measurable_betaTransform β).comp measurable_subtype_coe).subtype_mk

/-! ### Basic semantic API for `β`-digits, thresholding, and words -/

@[simp]
theorem betaDigit_zero (β x : ℝ) : betaDigit β x 0 = ⌊β * x⌋₊ := by
  rfl

theorem betaDigit_succ (β x : ℝ) (m : ℕ) :
    betaDigit β x (m + 1) = betaDigit β (betaTransform β x) m := by
  simp only [betaDigit, Function.iterate_succ_apply]

theorem betaDigit_le_floor {β x : ℝ} (hβ : 0 < β) (hx : x ∈ seedSpace) (m : ℕ) :
    betaDigit β x m ≤ ⌊β⌋₊ := by
  apply Nat.floor_mono
  have hlt : (betaTransform β)^[m] x < 1 := betaTransform_iterate_lt_one β hx m
  nlinarith

theorem betaTransform_iterate_succ_eq {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ seedSpace) (m : ℕ) :
    (betaTransform β)^[m + 1] x = β * (betaTransform β)^[m] x - (betaDigit β x m : ℝ) := by
  rw [Function.iterate_succ_apply',
    betaTransform_eq_sub_natFloor hβ (betaTransform_iterate_nonneg β hx m)]
  rfl

theorem betaDigit_eq_iff {β x : ℝ} (hβ : 0 < β) (hx : x ∈ seedSpace) (m d : ℕ) :
    betaDigit β x m = d ↔
      (d : ℝ) / β ≤ (betaTransform β)^[m] x ∧ (betaTransform β)^[m] x < ((d : ℝ) + 1) / β := by
  have hnonneg : 0 ≤ β * (betaTransform β)^[m] x :=
    mul_nonneg hβ.le (betaTransform_iterate_nonneg β hx m)
  rw [betaDigit, Nat.floor_eq_iff hnonneg, div_le_iff₀ hβ, lt_div_iff₀ hβ]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

@[fun_prop]
theorem measurable_betaDigit (β : ℝ) (m : ℕ) : Measurable (fun x ↦ betaDigit β x m) :=
  ((measurable_const.mul ((measurable_betaTransform β).iterate m)).nat_floor)

theorem thresholdBit_eq_zero_iff (β : ℝ) (a : ℕ) :
    thresholdBit β a = 0 ↔ (a : ℝ) < (⌊β⌋₊ : ℝ) / 2 := by
  unfold thresholdBit
  split_ifs with h
  · simp [h]
  · simp [h]

theorem thresholdBit_eq_one_iff (β : ℝ) (a : ℕ) :
    thresholdBit β a = 1 ↔ (⌊β⌋₊ : ℝ) / 2 ≤ (a : ℝ) := by
  unfold thresholdBit
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

theorem thresholdBit_le_one (β : ℝ) (a : ℕ) : thresholdBit β a ≤ 1 := by
  unfold thresholdBit
  split_ifs <;> omega

theorem thresholdBit_lt_two (β : ℝ) (a : ℕ) : thresholdBit β a < 2 :=
  Nat.lt_succ_of_le (thresholdBit_le_one β a)

theorem thresholdBit_eq_self_of_floor_eq_one {β : ℝ} (hβ : ⌊β⌋₊ = 1) {a : ℕ} (ha : a ≤ 1) :
    thresholdBit β a = a := by
  unfold thresholdBit
  rw [hβ]
  interval_cases a <;> norm_num

theorem binaryDigit_lt_two (β x : ℝ) (m : ℕ) : binaryDigit β x m < 2 :=
  thresholdBit_lt_two β _

theorem binaryDigit_le_one (β x : ℝ) (m : ℕ) : binaryDigit β x m ≤ 1 :=
  thresholdBit_le_one β _

theorem binaryDigit_eq_zero_iff (β x : ℝ) (m : ℕ) :
    binaryDigit β x m = 0 ↔ (betaDigit β x m : ℝ) < (⌊β⌋₊ : ℝ) / 2 :=
  thresholdBit_eq_zero_iff β _

theorem binaryDigit_eq_one_iff (β x : ℝ) (m : ℕ) :
    binaryDigit β x m = 1 ↔ (⌊β⌋₊ : ℝ) / 2 ≤ (betaDigit β x m : ℝ) :=
  thresholdBit_eq_one_iff β _

theorem bitsToWord_eq_sum_of_lt_two {n : ℕ} {b : ℕ → ℕ} (hb : ∀ j < n, b j < 2) :
    bitsToWord n b = ∑ j ∈ Finset.range n, b j * 2 ^ j := by
  unfold bitsToWord
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.mod_eq_of_lt (hb j (Finset.mem_range.mp hj))]

theorem bitsToWord_eq_zero_iff {n : ℕ} {b : ℕ → ℕ} (hb : ∀ j < n, b j < 2) :
    bitsToWord n b = 0 ↔ ∀ j < n, b j = 0 := by
  rw [bitsToWord_eq_sum_of_lt_two hb, Finset.sum_eq_zero_iff]
  constructor
  · intro h j hj
    have hmul := h j (Finset.mem_range.mpr hj)
    have hpow : 2 ^ j ≠ 0 := by positivity
    exact (Nat.mul_eq_zero.mp hmul).resolve_right hpow
  · intro h j hj
    rw [h j (Finset.mem_range.mp hj), zero_mul]

theorem bitsToWord_eq_sub_one_iff {n : ℕ} {b : ℕ → ℕ} (hb : ∀ j < n, b j < 2) :
    bitsToWord n b = 2 ^ n - 1 ↔ ∀ j < n, b j = 1 := by
  induction n with
  | zero => simp [bitsToWord]
  | succ n ih =>
    have hb' : ∀ j < n, b j < 2 := fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)
    have hbn : b n < 2 := hb n (Nat.lt_succ_self n)
    have hlt : bitsToWord n b < 2 ^ n := bitsToWord_lt n b
    have hrec : bitsToWord (n + 1) b = bitsToWord n b + b n * 2 ^ n := by
      rw [bitsToWord, Finset.sum_range_succ, ← bitsToWord, Nat.mod_eq_of_lt hbn]
    rw [hrec]
    constructor
    · intro heq
      have hbn1 : b n = 1 := by
        by_contra hne
        have hbn0 : b n = 0 := by omega
        rw [hbn0, zero_mul, add_zero] at heq
        have hpos : 0 < 2 ^ n := by positivity
        have : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega
        omega
      have hlow : bitsToWord n b = 2 ^ n - 1 := by
        rw [hbn1, one_mul] at heq
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        have hpos : 0 < 2 ^ n := by positivity
        omega
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
      · exact (ih hb').mp hlow j hltj
      · exact hbn1
    · intro hall
      have hlow : bitsToWord n b = 2 ^ n - 1 :=
        (ih hb').mpr (fun j hj ↦ hall j (Nat.lt_succ_of_lt hj))
      rw [hlow, hall n (Nat.lt_succ_self n), one_mul]
      have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      have hpos : 0 < 2 ^ n := by positivity
      omega

theorem blockWord_val (β : ℝ) (n : ℕ) (x₀ : ℝ) (k : ℕ) :
    (blockWord β n x₀ k).val = ∑ j ∈ Finset.range n, binaryDigit β x₀ (k * n + j) * 2 ^ j :=
  bitsToWord_eq_sum_of_lt_two (fun j _ ↦ binaryDigit_lt_two β x₀ (k * n + j))

theorem blockWord_one_val (β x₀ : ℝ) (k : ℕ) :
    (blockWord β 1 x₀ k).val = binaryDigit β x₀ k := by
  simp [blockWord_val]

theorem blockWordOfMap_val (β : ℝ) (g : ℕ → Bool) (n : ℕ) (x₀ : ℝ) (k : ℕ) :
    (blockWordOfMap β g n x₀ k).val =
      ∑ j ∈ Finset.range n, (if g (betaDigit β x₀ (k * n + j)) then 1 else 0) * 2 ^ j := by
  refine bitsToWord_eq_sum_of_lt_two fun j _ ↦ ?_
  split_ifs <;> decide

theorem natCard_filter_eq_finsetCard {α : Type*} [DecidableEq α] (u : ℕ → α) (w : α) (N : ℕ) :
    Nat.card {k : Fin N // u k.val = w} = ((Finset.range N).filter (fun k ↦ u k = w)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun (k : Fin N) _ ↦ k.val) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨k.isLt, hk⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩

/-! ### Basic semantic API for dyadic intervals and conditional sampling -/

@[measurability]
theorem measurableSet_dyadicInterval (k j : ℕ) : MeasurableSet (dyadicInterval k j) :=
  measurableSet_Ico

theorem dyadicInterval_subset_seedSpace {k j : ℕ} (hj : j < 2 ^ k) :
    dyadicInterval k j ⊆ seedSpace := by
  intro x ⟨hx1, hx2⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hj1 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hj
  refine ⟨le_trans (by positivity) hx1, lt_of_lt_of_le hx2 ?_⟩
  exact (div_le_one hpow).mpr hj1

theorem isDyadicConvexSet_subset_seedSpace {C : Set ℝ} (hC : IsDyadicConvexSet C) :
    C ⊆ seedSpace := by
  rcases hC with ⟨k, J, rfl⟩
  intro x hx
  simp only [mem_iUnion, exists_prop] at hx
  rcases hx with ⟨j, _, hxj⟩
  exact dyadicInterval_subset_seedSpace j.isLt hxj

@[measurability]
theorem IsDyadicConvexSet.measurableSet {C : Set ℝ} (hC : IsDyadicConvexSet C) :
    MeasurableSet C := by
  rcases hC with ⟨k, J, rfl⟩
  exact Finset.measurableSet_biUnion J fun j _ ↦ measurableSet_dyadicInterval k j.val

theorem dyadicInterval_zero_zero : dyadicInterval 0 0 = seedSpace := by
  simp [dyadicInterval, seedSpace]

theorem isDyadicConvexSet_seedSpace : IsDyadicConvexSet seedSpace :=
  ⟨0, {⟨0, by decide⟩}, by simp [dyadicInterval_zero_zero]⟩

theorem isDyadicConvexSet_dyadicInterval {k j : ℕ} (hj : j < 2 ^ k) :
    IsDyadicConvexSet (dyadicInterval k j) :=
  ⟨k, {⟨j, hj⟩}, by simp⟩

@[simp]
theorem samplingTime_zero (β : ℝ) (C : Set ℝ) (x₀ : ℝ) :
    samplingTime β C x₀ 0 = 0 := by
  rfl

theorem samplingTime_succ_gt {β : ℝ} {C : Set ℝ} {x₀ : ℝ}
    (hinf : ∀ N : ℕ, ∃ m > N, (betaTransform β)^[m] x₀ ∈ C) (n : ℕ) :
    samplingTime β C x₀ n < samplingTime β C x₀ (n + 1) := by
  have hne : {m : ℕ | samplingTime β C x₀ n < m ∧ (betaTransform β)^[m] x₀ ∈ C}.Nonempty :=
    hinf (samplingTime β C x₀ n)
  exact (Nat.sInf_mem hne).1

theorem samplingTime_succ_mem {β : ℝ} {C : Set ℝ} {x₀ : ℝ}
    (hinf : ∀ N : ℕ, ∃ m > N, (betaTransform β)^[m] x₀ ∈ C) (n : ℕ) :
    (betaTransform β)^[samplingTime β C x₀ (n + 1)] x₀ ∈ C := by
  have hne : {m : ℕ | samplingTime β C x₀ n < m ∧ (betaTransform β)^[m] x₀ ∈ C}.Nonempty :=
    hinf (samplingTime β C x₀ n)
  exact (Nat.sInf_mem hne).2

theorem samplingTime_succ_minimal {β : ℝ} {C : Set ℝ} {x₀ : ℝ} (n m : ℕ)
    (hgt : samplingTime β C x₀ n < m) (hmem : (betaTransform β)^[m] x₀ ∈ C) :
    samplingTime β C x₀ (n + 1) ≤ m :=
  Nat.sInf_le ⟨hgt, hmem⟩

theorem samplingTime_strictMono {β : ℝ} {C : Set ℝ} {x₀ : ℝ}
    (hinf : ∀ N : ℕ, ∃ m > N, (betaTransform β)^[m] x₀ ∈ C) :
    StrictMono (samplingTime β C x₀) :=
  strictMono_nat_of_lt_succ (samplingTime_succ_gt hinf)

theorem samplingTime_seedSpace (β x₀ : ℝ) (n : ℕ) :
    samplingTime β seedSpace x₀ n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem : (betaTransform β)^[n + 1] x₀ ∈ seedSpace := by
      rw [Function.iterate_succ_apply']
      exact betaTransform_mem_seedSpace β _
    have hle : samplingTime β seedSpace x₀ (n + 1) ≤ n + 1 := by
      apply samplingTime_succ_minimal
      · rw [ih]; exact Nat.lt_succ_self n
      · exact hmem
    have hgt : samplingTime β seedSpace x₀ n < samplingTime β seedSpace x₀ (n + 1) := by
      apply samplingTime_succ_gt
      intro N
      refine ⟨N + 1, Nat.lt_succ_self N, ?_⟩
      rw [Function.iterate_succ_apply']
      exact betaTransform_mem_seedSpace β _
    omega

theorem sampledWord_seedSpace (β : ℝ) (n : ℕ) (x₀ : ℝ) (k : ℕ) :
    sampledWord β seedSpace n x₀ k = blockWord β n x₀ k := by
  simp [sampledWord, samplingTime_seedSpace]

/-! ### Semantic characterization lemmas for downstream modules -/

theorem isUniformlyDistributed_iff {α : Type*} [Fintype α] {u : ℕ → α} :
    IsUniformlyDistributed u ↔
      ∀ w : α,
        Tendsto (fun N : ℕ ↦ (Nat.card {k : Fin N // u k.val = w} : ℝ) / (N : ℝ))
          atTop (𝓝 ((Fintype.card α : ℝ)⁻¹)) := by
  rfl

theorem parryNormConst_eq_tsum (β : ℝ) :
    parryNormConst β = ∑' n : ℕ, (β⁻¹) ^ n * (betaTransform β)^[n] 1 := by
  rfl

theorem parryUnnormDensity_eq_tsum (β x : ℝ) :
    parryUnnormDensity β x =
      ∑' n : ℕ,
        (β⁻¹) ^ n * (Ico (0 : ℝ) ((betaTransform β)^[n] 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

theorem parryDensity_eq_inv_mul (β x : ℝ) :
    parryDensity β x = (parryNormConst β)⁻¹ * parryUnnormDensity β x := by
  rfl

theorem perronFrobenius_eq_inv_mul_sum (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    perronFrobenius β f x =
      β⁻¹ * ∑ a ∈ Finset.range (⌊β⌋₊ + 1),
        f ((x + (a : ℝ)) / β) * seedSpace.indicator (fun _ ↦ (1 : ℝ)) ((x + (a : ℝ)) / β) := by
  rfl

theorem parryMeasure_eq_withDensity (β : ℝ) :
    parryMeasure β =
      (volume.restrict seedSpace).withDensity (fun x ↦ ENNReal.ofReal (parryDensity β x)) := by
  rfl

theorem parryMeasureOnX_eq_comap (β : ℝ) :
    parryMeasureOnX β = (parryMeasure β).comap Subtype.val := by
  rfl

theorem mem_dyadicInterval {k j : ℕ} {x : ℝ} :
    x ∈ dyadicInterval k j ↔
      (j : ℝ) / (2 : ℝ) ^ k ≤ x ∧ x < ((j : ℝ) + 1) / (2 : ℝ) ^ k := by
  rfl

theorem binaryDigit_eq_thresholdBit (β x : ℝ) (m : ℕ) :
    binaryDigit β x m = thresholdBit β (betaDigit β x m) := by
  rfl

theorem blockWord_val_eq_bitsToWord (β : ℝ) (n : ℕ) (x₀ : ℝ) (k : ℕ) :
    (blockWord β n x₀ k).val = bitsToWord n (fun j ↦ binaryDigit β x₀ (k * n + j)) := by
  rfl

theorem blockWordOfMap_val_eq_bitsToWord (β : ℝ) (g : ℕ → Bool) (n : ℕ) (x₀ : ℝ) (k : ℕ) :
    (blockWordOfMap β g n x₀ k).val =
      bitsToWord n (fun j ↦ if g (betaDigit β x₀ (k * n + j)) then 1 else 0) := by
  rfl

theorem sampledWord_eq (β : ℝ) (C : Set ℝ) (n : ℕ) (x₀ : ℝ) (k : ℕ) :
    sampledWord β C n x₀ k = blockWord β n x₀ (samplingTime β C x₀ k) := by
  rfl

end Papers.arxiv_2511_12325
