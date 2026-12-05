module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2503_09983.Languages

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tropical Instance Sizes, Encodings, Pseudo-Polynomial and Generic Complexity

This module formalizes binary and unary instance sizes, delimiter-separated injective `FinTM2`
encodings whose lengths match `size2` and `size1` identically, pseudo-polynomial-time algorithms,
weak $\mathrm{NP}$-completeness, stratifications, asymptotic density, and generic polynomial-time
decidability from Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems*
(`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Binary and unary sizes**: `size2Nat`, `size1Nat`, `size2MatMaxPlus`, `size1MatMaxPlus`,
  `size2MatMaxTimes`, `size1MatMaxTimes`, `size2InstNat`, `size2InstPNat`, `size2InstMaxPlus`,
  `size1InstMaxPlus`, `size2InstMaxTimes`, `size1InstMaxTimes`, `card_pnat_size2Nat_eq`,
  `size2Nat_mul_bounds`, and `le_two_mul_size2Nat_maxEntry_of_powMaxTimes_le`.
- **Concrete finite-alphabet encodings**: `TropBinSym`, `TropUnarySym`, `joinSep`,
  `encodeBinNatSym`, `encodeUnaryNatSym`, `encodeBinNatInst`, `encodeBinPNatInst`,
  `encodeBinMaxPlusInst`, `encodeBinMaxTimesInst`, `encodeUnaryMaxPlusInst`,
  `encodeUnaryMaxTimesInst`, with exact length and injectivity theorems.
- **Pseudo-polynomial and generic complexity**: `HasPseudoPolyTimeAlg`, `IsWeaklyNPComplete`,
  `Stratification`, `size2StratificationMaxTimes`, `HasAsymptoticDensity`, `IsGenericSet`,
  `IsNegligibleSet`, `isGenericSet_iff_isNegligibleSet_compl`, `encodeOptionBool`,
  `IsPolyTimeGenericAlg`, and `IsDecidableGenericallyInPolyTime`.

## Source correspondence

- Section 2 (`\label{NumSize}`, lines 264–355).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

/-! ### Binary and Unary Sizes -/

/-- Binary size $\mathrm{size}_2(a)$ of a natural number: `0` when `a = 0` and
`⌊log_2(a)⌋ + 1` when `a > 0`. -/
def size2Nat (a : ℕ) : ℕ :=
  if a = 0 then 0 else Nat.log 2 a + 1

lemma size2Nat_def (a : ℕ) : size2Nat a = if a = 0 then 0 else Nat.log 2 a + 1 := rfl

@[simp, grind =]
lemma size2Nat_zero : size2Nat 0 = 0 := rfl

@[simp, grind =]
lemma size2Nat_one : size2Nat 1 = 1 := by simp [size2Nat]

lemma size2Nat_of_pos {a : ℕ} (ha : 0 < a) : size2Nat a = Nat.log 2 a + 1 := by
  simp [size2Nat, ha.ne']

@[simp, grind =]
lemma size2Nat_pos_iff {a : ℕ} : 0 < size2Nat a ↔ 0 < a := by
  by_cases ha : a = 0
  · simp [size2Nat, ha]
  · simp only [size2Nat, ha, ↓reduceIte]; omega

theorem size2Nat_mono {a b : ℕ} (hab : a ≤ b) : size2Nat a ≤ size2Nat b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    simp only [size2Nat, ha, hb, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.log_mono_right hab) 1

theorem size2Nat_le_self (a : ℕ) : size2Nat a ≤ a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [size2Nat_of_pos (Nat.pos_of_ne_zero ha)]
    exact Nat.succ_le_of_lt (Nat.log_lt_self 2 ha)

/-- Logarithmic upper bound on tropical matrix exponents in `MaxTimesMat k`: if `A` has an entry
strictly greater than `1` and `powMaxTimes A x ≤ B` for `1 ≤ x`, then
`x ≤ 2 * size2Nat (maxEntryMaxTimes B)`. -/
theorem le_two_mul_size2Nat_maxEntry_of_powMaxTimes_le {k : ℕ} [NeZero k] {A B : MaxTimesMat k}
    (hA : ∃ i₀ j₀ : Fin k, 1 < (A i₀ j₀ : ℕ)) {x : ℕ} (hx : 1 ≤ x)
    (hle : ∀ i j : Fin k, powMaxTimes A x i j ≤ B i j) :
    x ≤ 2 * size2Nat (maxEntryMaxTimes B) := by
  have hexp := two_pow_le_maxEntry_of_powMaxTimes_le hA hx hle
  have hlog : (x + 1) / 2 ≤ Nat.log 2 (maxEntryMaxTimes B) :=
    Nat.le_log_of_pow_le (by decide) hexp
  have hmpos : 0 < maxEntryMaxTimes B := one_le_maxEntryMaxTimes B
  rw [size2Nat_of_pos hmpos]
  omega

/-- Unary size $\mathrm{size}_1(a) = a$ of a natural number. -/
def size1Nat (a : ℕ) : ℕ := a

lemma size1Nat_def (a : ℕ) : size1Nat a = a := rfl

@[simp, grind =]
lemma size1Nat_apply (a : ℕ) : size1Nat a = a := rfl

/-- Exact agreement between `Computability.encodeBinaryNat` bit-length and `size2Nat` for all
natural numbers `a : ℕ`. -/
theorem length_encodeBinaryNat_eq_size2Nat (a : ℕ) :
    (Computability.encodeBinaryNat a).length = size2Nat a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · by_cases ha1 : a = 1
      · subst ha1
        simp [Computability.encodeBinaryNat_def, Nat.one_bits]
      · have ha2 : 2 ≤ a := by omega
        have hcons : Computability.encodeBinaryNat a =
            decide (a % 2 = 1) :: Computability.encodeBinaryNat (a / 2) := by
          rw [Computability.encodeBinaryNat_def, Computability.encodeBinaryNat_def]
          rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
          · rw [show 2 * q / 2 = q by omega, show (2 * q) % 2 = 0 by omega,
              Nat.bit0_bits q (by omega)]
            rfl
          · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega,
              Nat.bit1_bits q]
            rfl
        have hdiv_pos : 0 < a / 2 := by omega
        rw [hcons, List.length_cons, ih (a / 2) (Nat.div_lt_self (by omega) (by decide)),
          size2Nat_of_pos hdiv_pos, size2Nat_of_pos (by omega),
          Nat.log_of_one_lt_of_le (by decide) ha2]

/-- Dyadic interval characterization of `size2Nat`: for `1 ≤ s` and `1 ≤ a`,
`2 ^ (s - 1) ≤ a ∧ a < 2 ^ s ↔ size2Nat a = s`. -/
theorem two_pow_le_and_lt_iff_size2Nat_eq {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    (2 ^ (s - 1) ≤ a ∧ a < 2 ^ s) ↔ size2Nat a = s := by
  rw [size2Nat_of_pos ha]
  constructor
  · rintro ⟨hle, hlt⟩
    have h1 : s - 1 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) hle
    have h2 : Nat.log 2 a < s := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
    omega
  · intro hEq
    have hlog : Nat.log 2 a = s - 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
    · exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp (by omega)

/-- Cardinality of positive integers of fixed binary size `s ≥ 1`:
$|\{a \in \mathbb{N}_+ : \mathrm{size}_2(a) = s\}| = 2^{s - 1}$. -/
theorem card_pnat_size2Nat_eq {s : ℕ} (hs : 1 ≤ s) :
    Nat.card {a : ℕ+ | size2Nat (a : ℕ) = s} = 2 ^ (s - 1) := by
  let S : Finset ℕ := Finset.Ico (2 ^ (s - 1)) (2 ^ s)
  have hbij : {a : ℕ+ | size2Nat (a : ℕ) = s} ≃ {n : ℕ // n ∈ S} :=
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨(a : ℕ), Finset.mem_Ico.mpr ((two_pow_le_and_lt_iff_size2Nat_eq a.2 hs).mpr ha)⟩
      invFun := fun ⟨n, hn⟩ ↦
        have hn' := Finset.mem_Ico.mp hn
        have hnpos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos (s - 1)) hn'.1
        ⟨⟨n, hnpos⟩, (two_pow_le_and_lt_iff_size2Nat_eq hnpos hs).mp hn'⟩
      left_inv := fun ⟨a, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨n, _⟩ ↦ by ext; rfl }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_Ico]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp [pow_succ']
  omega

/-- Lower and upper bounds on the binary size of a product of positive integers:
$\mathrm{size}_2(a) + \mathrm{size}_2(b) - 1 \le \mathrm{size}_2(ab) \le
\mathrm{size}_2(a) + \mathrm{size}_2(b)$. -/
theorem size2Nat_mul_bounds (a b : ℕ+) :
    size2Nat (a : ℕ) + size2Nat (b : ℕ) - 1 ≤ size2Nat ((a * b : ℕ+) : ℕ) ∧
      size2Nat ((a * b : ℕ+) : ℕ) ≤ size2Nat (a : ℕ) + size2Nat (b : ℕ) := by
  set s := size2Nat (a : ℕ)
  set t := size2Nat (b : ℕ)
  have hs : 1 ≤ s := size2Nat_pos_iff.mpr a.2
  have ht : 1 ≤ t := size2Nat_pos_iff.mpr b.2
  obtain ⟨ha_lo, ha_hi⟩ := (two_pow_le_and_lt_iff_size2Nat_eq a.2 hs).mpr rfl
  obtain ⟨hb_lo, hb_hi⟩ := (two_pow_le_and_lt_iff_size2Nat_eq b.2 ht).mpr rfl
  have hlo : 2 ^ ((s - 1) + (t - 1)) ≤ (a : ℕ) * (b : ℕ) := by
    rw [pow_add]; exact Nat.mul_le_mul ha_lo hb_lo
  have hhi : (a : ℕ) * (b : ℕ) < 2 ^ (s + t) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha_hi hb_hi
  have hab_pos : 0 < (a : ℕ) * (b : ℕ) := Nat.mul_pos a.2 b.2
  rw [PNat.mul_coe, size2Nat_of_pos hab_pos]
  have hlog_lo : (s - 1) + (t - 1) ≤ Nat.log 2 ((a : ℕ) * (b : ℕ)) :=
    Nat.le_log_of_pow_le (by decide) hlo
  have hlog_hi : Nat.log 2 ((a : ℕ) * (b : ℕ)) < s + t :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr hhi
  omega

theorem size2Nat_add_sub_one_le_mul (a b : ℕ+) :
    size2Nat (a : ℕ) + size2Nat (b : ℕ) - 1 ≤ size2Nat ((a * b : ℕ+) : ℕ) :=
  (size2Nat_mul_bounds a b).1

theorem size2Nat_mul_le_add (a b : ℕ+) :
    size2Nat ((a * b : ℕ+) : ℕ) ≤ size2Nat (a : ℕ) + size2Nat (b : ℕ) :=
  (size2Nat_mul_bounds a b).2

/-- Binary size $\mathrm{size}_2(A) = \sum_{i,j} \mathrm{size}_2(a_{ij}) + k^2 - 1$ of
`A : MaxPlusMat k`. -/
def size2MatMaxPlus {k : ℕ} (A : MaxPlusMat k) : ℕ :=
  (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j)) + k ^ 2 - 1

lemma size2MatMaxPlus_def {k : ℕ} (A : MaxPlusMat k) :
    size2MatMaxPlus A = (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j)) + k ^ 2 - 1 := rfl

@[simp, grind =]
lemma size2MatMaxPlus_apply {k : ℕ} (A : MaxPlusMat k) :
    size2MatMaxPlus A = (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j)) + k ^ 2 - 1 := rfl

/-- Unary size $\mathrm{size}_1(A) = \sum_{i,j} a_{ij} + k^2 - 1$ of `A : MaxPlusMat k`. -/
def size1MatMaxPlus {k : ℕ} (A : MaxPlusMat k) : ℕ :=
  (∑ i : Fin k, ∑ j : Fin k, size1Nat (A i j)) + k ^ 2 - 1

lemma size1MatMaxPlus_def {k : ℕ} (A : MaxPlusMat k) :
    size1MatMaxPlus A = (∑ i : Fin k, ∑ j : Fin k, size1Nat (A i j)) + k ^ 2 - 1 := rfl

@[simp, grind =]
lemma size1MatMaxPlus_apply {k : ℕ} (A : MaxPlusMat k) :
    size1MatMaxPlus A = (∑ i : Fin k, ∑ j : Fin k, A i j) + k ^ 2 - 1 := rfl

/-- Binary size $\mathrm{size}_2(A) = \sum_{i,j} \mathrm{size}_2(a_{ij}) + k^2 - 1$ of
`A : MaxTimesMat k`. -/
def size2MatMaxTimes {k : ℕ} (A : MaxTimesMat k) : ℕ :=
  (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ)) + k ^ 2 - 1

lemma size2MatMaxTimes_def {k : ℕ} (A : MaxTimesMat k) :
    size2MatMaxTimes A = (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ)) + k ^ 2 - 1 := rfl

@[simp, grind =]
lemma size2MatMaxTimes_apply {k : ℕ} (A : MaxTimesMat k) :
    size2MatMaxTimes A = (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ)) + k ^ 2 - 1 := rfl

/-- Unary size $\mathrm{size}_1(A) = \sum_{i,j} a_{ij} + k^2 - 1$ of `A : MaxTimesMat k`. -/
def size1MatMaxTimes {k : ℕ} (A : MaxTimesMat k) : ℕ :=
  (∑ i : Fin k, ∑ j : Fin k, size1Nat (A i j : ℕ)) + k ^ 2 - 1

lemma size1MatMaxTimes_def {k : ℕ} (A : MaxTimesMat k) :
    size1MatMaxTimes A = (∑ i : Fin k, ∑ j : Fin k, size1Nat (A i j : ℕ)) + k ^ 2 - 1 := rfl

@[simp, grind =]
lemma size1MatMaxTimes_apply {k : ℕ} (A : MaxTimesMat k) :
    size1MatMaxTimes A = (∑ i : Fin k, ∑ j : Fin k, (A i j : ℕ)) + k ^ 2 - 1 := rfl

/-- Binary size $\mathrm{size}_2(I) = \sum_{i=1}^n \mathrm{size}_2(w_i) + \mathrm{size}_2(c) + n$
of `I : TropInst ℕ`. -/
def size2InstNat (I : TropInst ℕ) : ℕ :=
  (I.weights.map size2Nat).sum + size2Nat I.target + I.weights.length

lemma size2InstNat_def (I : TropInst ℕ) :
    size2InstNat I = (I.weights.map size2Nat).sum + size2Nat I.target + I.weights.length := rfl

@[simp, grind =]
lemma size2InstNat_apply (I : TropInst ℕ) :
    size2InstNat I = (I.weights.map size2Nat).sum + size2Nat I.target + I.weights.length := rfl

/-- Binary size $\mathrm{size}_2(I)$ of `I : TropInst ℕ+`. -/
def size2InstPNat (I : TropInst ℕ+) : ℕ :=
  (I.weights.map fun w : ℕ+ ↦ size2Nat (w : ℕ)).sum + size2Nat (I.target : ℕ) + I.weights.length

lemma size2InstPNat_def (I : TropInst ℕ+) :
    size2InstPNat I =
      (I.weights.map fun w : ℕ+ ↦ size2Nat (w : ℕ)).sum + size2Nat (I.target : ℕ) +
        I.weights.length := rfl

@[simp, grind =]
lemma size2InstPNat_apply (I : TropInst ℕ+) :
    size2InstPNat I =
      (I.weights.map fun w : ℕ+ ↦ size2Nat (w : ℕ)).sum + size2Nat (I.target : ℕ) +
        I.weights.length := rfl

/-- Binary size $\mathrm{size}_2(I) = \sum_{r=1}^n \mathrm{size}_2(W_r) + \mathrm{size}_2(C) + n$
of `I : TropInst (MaxPlusMat k)`. -/
def size2InstMaxPlus {k : ℕ} (I : TropInst (MaxPlusMat k)) : ℕ :=
  (I.weights.map size2MatMaxPlus).sum + size2MatMaxPlus I.target + I.weights.length

lemma size2InstMaxPlus_def {k : ℕ} (I : TropInst (MaxPlusMat k)) :
    size2InstMaxPlus I =
      (I.weights.map size2MatMaxPlus).sum + size2MatMaxPlus I.target + I.weights.length := rfl

@[simp, grind =]
lemma size2InstMaxPlus_apply {k : ℕ} (I : TropInst (MaxPlusMat k)) :
    size2InstMaxPlus I =
      (I.weights.map size2MatMaxPlus).sum + size2MatMaxPlus I.target + I.weights.length := rfl

/-- Unary size $\mathrm{size}_1(I) = \sum_{r=1}^n \mathrm{size}_1(W_r) + \mathrm{size}_1(C) + n$
of `I : TropInst (MaxPlusMat k)`. -/
def size1InstMaxPlus {k : ℕ} (I : TropInst (MaxPlusMat k)) : ℕ :=
  (I.weights.map size1MatMaxPlus).sum + size1MatMaxPlus I.target + I.weights.length

lemma size1InstMaxPlus_def {k : ℕ} (I : TropInst (MaxPlusMat k)) :
    size1InstMaxPlus I =
      (I.weights.map size1MatMaxPlus).sum + size1MatMaxPlus I.target + I.weights.length := rfl

@[simp, grind =]
lemma size1InstMaxPlus_apply {k : ℕ} (I : TropInst (MaxPlusMat k)) :
    size1InstMaxPlus I =
      (I.weights.map size1MatMaxPlus).sum + size1MatMaxPlus I.target + I.weights.length := rfl

/-- Binary size $\mathrm{size}_2(I) = \sum_{r=1}^n \mathrm{size}_2(W_r) + \mathrm{size}_2(C) + n$
of `I : TropInst (MaxTimesMat k)`. -/
def size2InstMaxTimes {k : ℕ} (I : TropInst (MaxTimesMat k)) : ℕ :=
  (I.weights.map size2MatMaxTimes).sum + size2MatMaxTimes I.target + I.weights.length

lemma size2InstMaxTimes_def {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    size2InstMaxTimes I =
      (I.weights.map size2MatMaxTimes).sum + size2MatMaxTimes I.target + I.weights.length := rfl

@[simp, grind =]
lemma size2InstMaxTimes_apply {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    size2InstMaxTimes I =
      (I.weights.map size2MatMaxTimes).sum + size2MatMaxTimes I.target + I.weights.length := rfl

/-- Unary size $\mathrm{size}_1(I) = \sum_{r=1}^n \mathrm{size}_1(W_r) + \mathrm{size}_1(C) + n$
of `I : TropInst (MaxTimesMat k)`. -/
def size1InstMaxTimes {k : ℕ} (I : TropInst (MaxTimesMat k)) : ℕ :=
  (I.weights.map size1MatMaxTimes).sum + size1MatMaxTimes I.target + I.weights.length

lemma size1InstMaxTimes_def {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    size1InstMaxTimes I =
      (I.weights.map size1MatMaxTimes).sum + size1MatMaxTimes I.target + I.weights.length := rfl

@[simp, grind =]
lemma size1InstMaxTimes_apply {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    size1InstMaxTimes I =
      (I.weights.map size1MatMaxTimes).sum + size1MatMaxTimes I.target + I.weights.length := rfl

private lemma sum_map_add_const_sub_one {α : Type*} (f : α → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (ws : List α) :
    (ws.map fun w ↦ f w + m - 1).sum + ws.length = (ws.map f).sum + ws.length * m := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_one_mul]
    omega

/-- Expanded entrywise formula for `size2InstMaxPlus` when `k ≥ 1`. -/
theorem size2InstMaxPlus_eq_expanded {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    size2InstMaxPlus I =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, size2Nat (W i j)).sum +
        (∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j)) +
        (I.weights.length + 1) * k ^ 2 - 1 := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hw := sum_map_add_const_sub_one
    (fun W : MaxPlusMat k ↦ ∑ i : Fin k, ∑ j : Fin k, size2Nat (W i j)) hk2 I.weights
  have h1 : (I.weights.map size2MatMaxPlus).sum + I.weights.length =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, size2Nat (W i j)).sum +
        I.weights.length * k ^ 2 := hw
  have ht : size2MatMaxPlus I.target =
      (∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j)) + k ^ 2 - 1 := rfl
  rw [size2InstMaxPlus_def, Nat.add_one_mul]
  omega

/-- Expanded entrywise formula for `size1InstMaxPlus` when `k ≥ 1`. -/
theorem size1InstMaxPlus_eq_expanded {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    size1InstMaxPlus I =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, W i j).sum +
        (∑ i : Fin k, ∑ j : Fin k, I.target i j) +
        (I.weights.length + 1) * k ^ 2 - 1 := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hw := sum_map_add_const_sub_one
    (fun W : MaxPlusMat k ↦ ∑ i : Fin k, ∑ j : Fin k, W i j) hk2 I.weights
  have h1 : (I.weights.map size1MatMaxPlus).sum + I.weights.length =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, W i j).sum +
        I.weights.length * k ^ 2 := hw
  have ht : size1MatMaxPlus I.target =
      (∑ i : Fin k, ∑ j : Fin k, I.target i j) + k ^ 2 - 1 := rfl
  rw [size1InstMaxPlus_def, Nat.add_one_mul]
  omega

/-- Expanded entrywise formula for `size2InstMaxTimes` when `k ≥ 1`. -/
theorem size2InstMaxTimes_eq_expanded {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    size2InstMaxTimes I =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, size2Nat (W i j : ℕ)).sum +
        (∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j : ℕ)) +
        (I.weights.length + 1) * k ^ 2 - 1 := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hw := sum_map_add_const_sub_one
    (fun W : MaxTimesMat k ↦ ∑ i : Fin k, ∑ j : Fin k, size2Nat (W i j : ℕ)) hk2 I.weights
  have h1 : (I.weights.map size2MatMaxTimes).sum + I.weights.length =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, size2Nat (W i j : ℕ)).sum +
        I.weights.length * k ^ 2 := hw
  have ht : size2MatMaxTimes I.target =
      (∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j : ℕ)) + k ^ 2 - 1 := rfl
  rw [size2InstMaxTimes_def, Nat.add_one_mul]
  omega

/-- Expanded entrywise formula for `size1InstMaxTimes` when `k ≥ 1`. -/
theorem size1InstMaxTimes_eq_expanded {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    size1InstMaxTimes I =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, (W i j : ℕ)).sum +
        (∑ i : Fin k, ∑ j : Fin k, (I.target i j : ℕ)) +
        (I.weights.length + 1) * k ^ 2 - 1 := by
  have hk2 : 1 ≤ k ^ 2 := by
    have hk : 1 ≤ k := NeZero.pos k
    nlinarith
  have hw := sum_map_add_const_sub_one
    (fun W : MaxTimesMat k ↦ ∑ i : Fin k, ∑ j : Fin k, (W i j : ℕ)) hk2 I.weights
  have h1 : (I.weights.map size1MatMaxTimes).sum + I.weights.length =
      (I.weights.map fun W ↦ ∑ i : Fin k, ∑ j : Fin k, (W i j : ℕ)).sum +
        I.weights.length * k ^ 2 := hw
  have ht : size1MatMaxTimes I.target =
      (∑ i : Fin k, ∑ j : Fin k, (I.target i j : ℕ)) + k ^ 2 - 1 := rfl
  rw [size1InstMaxTimes_def, Nat.add_one_mul]
  omega

/-- Lower bound $2k^2 - 1 \le \mathrm{size}_2(A)$ for every `A : MaxTimesMat k`. -/
theorem two_mul_sq_sub_one_le_size2MatMaxTimes {k : ℕ} (A : MaxTimesMat k) :
    2 * k ^ 2 - 1 ≤ size2MatMaxTimes A := by
  have hsum : k ^ 2 ≤ ∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ) := by
    have h1 : (∑ _i : Fin k, ∑ _j : Fin k, (1 : ℕ)) ≤
        ∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ size2Nat_pos_iff.mpr (A i j).2
    simpa [sq] using h1
  rw [size2MatMaxTimes_def]
  omega

/-- Lower bound $2k^2 - 1 \le \mathrm{size}_2(I)$ for every `I : TropInst (MaxTimesMat k)`. -/
theorem two_mul_sq_sub_one_le_size2InstMaxTimes {k : ℕ}
    (I : TropInst (MaxTimesMat k)) :
    2 * k ^ 2 - 1 ≤ size2InstMaxTimes I := by
  have ht := two_mul_sq_sub_one_le_size2MatMaxTimes I.target
  rw [size2InstMaxTimes_def]
  omega

/-- Binary size of a `MaxPlusMat k` instance is at most its unary size. -/
theorem size2InstMaxPlus_le_size1InstMaxPlus {k : ℕ} (I : TropInst (MaxPlusMat k)) :
    size2InstMaxPlus I ≤ size1InstMaxPlus I := by
  have hmat : ∀ A : MaxPlusMat k, size2MatMaxPlus A ≤ size1MatMaxPlus A := fun A ↦ by
    simp only [size2MatMaxPlus_def, size1MatMaxPlus_apply]
    have hs : (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j)) ≤ ∑ i : Fin k, ∑ j : Fin k, A i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ size2Nat_le_self (A i j)
    omega
  have hlist : ∀ ws : List (MaxPlusMat k),
      (ws.map size2MatMaxPlus).sum ≤ (ws.map size1MatMaxPlus).sum := fun ws ↦ by
    induction ws with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hmat w) ih
  simp only [size2InstMaxPlus_def, size1InstMaxPlus_def]
  exact Nat.add_le_add_right (Nat.add_le_add (hlist I.weights) (hmat I.target)) _

/-- Binary size of a `MaxTimesMat k` instance is at most its unary size. -/
theorem size2InstMaxTimes_le_size1InstMaxTimes {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    size2InstMaxTimes I ≤ size1InstMaxTimes I := by
  have hmat : ∀ A : MaxTimesMat k, size2MatMaxTimes A ≤ size1MatMaxTimes A := fun A ↦ by
    simp only [size2MatMaxTimes_def, size1MatMaxTimes_apply]
    have hs : (∑ i : Fin k, ∑ j : Fin k, size2Nat (A i j : ℕ)) ≤
        ∑ i : Fin k, ∑ j : Fin k, (A i j : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ size2Nat_le_self (A i j : ℕ)
    omega
  have hlist : ∀ ws : List (MaxTimesMat k),
      (ws.map size2MatMaxTimes).sum ≤ (ws.map size1MatMaxTimes).sum := fun ws ↦ by
    induction ws with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hmat w) ih
  simp only [size2InstMaxTimes_def, size1InstMaxTimes_def]
  exact Nat.add_le_add_right (Nat.add_le_add (hlist I.weights) (hmat I.target)) _

/-! #### Concrete Finite Alphabets and Faithful `FinTM2` Instance Encodings -/

/-- Finite 4-symbol binary alphabet for encoding tropical matrix and scalar instances. -/
inductive TropBinSym : Type
  /-- Binary digit `0`. -/
  | bit0 : TropBinSym
  /-- Binary digit `1`. -/
  | bit1 : TropBinSym
  /-- Delimiter separating consecutive entries within a matrix. -/
  | entrySep : TropBinSym
  /-- Delimiter separating consecutive matrices/items in an instance. -/
  | matSep : TropBinSym
  deriving DecidableEq

instance instFintypeTropBinSym : Fintype TropBinSym where
  elems := {.bit0, .bit1, .entrySep, .matSep}
  complete x := by cases x <;> simp

/-- Finite 3-symbol unary alphabet for encoding tropical matrix instances. -/
inductive TropUnarySym : Type
  /-- Unary tally mark (`1`). -/
  | unit : TropUnarySym
  /-- Delimiter separating consecutive entries within a matrix. -/
  | entrySep : TropUnarySym
  /-- Delimiter separating consecutive matrices in an instance. -/
  | matSep : TropUnarySym
  deriving DecidableEq

instance instFintypeTropUnarySym : Fintype TropUnarySym where
  elems := {.unit, .entrySep, .matSep}
  complete x := by cases x <;> simp

/-- Join a list of blocks using separator `sep`. -/
def joinSep {α : Type*} (sep : α) : List (List α) → List α
  | [] => []
  | [b] => b
  | b :: b' :: bs => b ++ sep :: joinSep sep (b' :: bs)

private lemma length_joinSep_of_ne_nil {α : Type*} (sep : α) :
    ∀ {bs : List (List α)}, bs ≠ [] →
      (joinSep sep bs).length = (bs.map List.length).sum + bs.length - 1
  | [], h => absurd rfl h
  | [b], _ => by simp [joinSep]
  | b :: b' :: bs, _ => by
    have ih := length_joinSep_of_ne_nil sep (bs := b' :: bs) (List.cons_ne_nil _ _)
    rw [joinSep, List.length_append, List.length_cons, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma mem_joinSep_iff_of_ne_nil {α : Type*} (sep : α) :
    ∀ {bs : List (List α)} {x : α},
      x ∈ joinSep sep bs → x = sep ∨ ∃ b ∈ bs, x ∈ b
  | [], _, h => by simp [joinSep] at h
  | [b], x, h => Or.inr ⟨b, List.mem_singleton.mpr rfl, h⟩
  | b :: b' :: bs, x, h => by
    rw [joinSep, List.mem_append, List.mem_cons] at h
    rcases h with hb | rfl | hrest
    · exact Or.inr ⟨b, List.mem_cons_self, hb⟩
    · exact Or.inl rfl
    · rcases mem_joinSep_iff_of_ne_nil sep hrest with rfl | ⟨c, hc, hxc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, List.mem_cons_of_mem b hc, hxc⟩

private lemma append_sep_cons_inj {α : Type*} {sep : α} {u₁ u₂ v₁ v₂ : List α}
    (hu₁ : sep ∉ u₁) (hu₂ : sep ∉ u₂) (h : u₁ ++ sep :: v₁ = u₂ ++ sep :: v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simpa using h
    | cons y u₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact absurd List.mem_cons_self hu₂
  | cons x u₁ ih =>
    cases u₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact absurd List.mem_cons_self hu₁
    | cons y u₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      obtain ⟨h1, h2⟩ := ih (fun hm ↦ hu₁ (List.mem_cons_of_mem _ hm))
        (fun hm ↦ hu₂ (List.mem_cons_of_mem _ hm)) htail
      exact ⟨congrArg (x :: ·) h1, h2⟩

private lemma joinSep_injective_of_ne_nil {α : Type*} (sep : α) :
    ∀ {bs₁ bs₂ : List (List α)}, bs₁ ≠ [] → bs₂ ≠ [] →
      (∀ b ∈ bs₁, sep ∉ b) → (∀ b ∈ bs₂, sep ∉ b) →
      joinSep sep bs₁ = joinSep sep bs₂ → bs₁ = bs₂
  | [], _, h₁, _, _, _, _ => absurd rfl h₁
  | _, [], _, h₂, _, _, _ => absurd rfl h₂
  | [b₁], [b₂], _, _, _, _, h => congrArg (· :: []) h
  | [b₁], b₂ :: b₂' :: bs₂, _, _, hn₁, _, h => by
    exfalso
    rw [joinSep, joinSep] at h
    have hmem : sep ∈ b₁ := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
    exact hn₁ b₁ List.mem_cons_self hmem
  | b₁ :: b₁' :: bs₁, [b₂], _, _, _, hn₂, h => by
    exfalso
    rw [joinSep, joinSep] at h
    have hmem : sep ∈ b₂ := by rw [← h]; exact List.mem_append_right _ List.mem_cons_self
    exact hn₂ b₂ List.mem_cons_self hmem
  | b₁ :: b₁' :: bs₁, b₂ :: b₂' :: bs₂, _, _, hn₁, hn₂, h => by
    rw [joinSep, joinSep] at h
    obtain ⟨hb, hrest⟩ := append_sep_cons_inj
      (hn₁ b₁ List.mem_cons_self) (hn₂ b₂ List.mem_cons_self) h
    subst hb
    exact congrArg (b₁ :: ·) (joinSep_injective_of_ne_nil sep
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (fun b hb ↦ hn₁ b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hn₂ b (List.mem_cons_of_mem _ hb)) hrest)

/-- LSB-first binary encoding of `a : ℕ` over `TropBinSym`. -/
def encodeBinNatSym (a : ℕ) : List TropBinSym :=
  (Computability.encodeBinaryNat a).map fun b ↦ if b then .bit1 else .bit0

lemma encodeBinNatSym_def (a : ℕ) :
    encodeBinNatSym a =
      (Computability.encodeBinaryNat a).map fun b ↦ if b then .bit1 else .bit0 := rfl

@[simp, grind =]
lemma length_encodeBinNatSym (a : ℕ) : (encodeBinNatSym a).length = size2Nat a := by
  simp [encodeBinNatSym_def, length_encodeBinaryNat_eq_size2Nat]

theorem encodeBinNatSym_injective : Function.Injective encodeBinNatSym := by
  intro a b h
  apply Computability.encodeBinaryNat_injective
  exact List.map_injective_iff.mpr (fun x y hxy ↦ by cases x <;> cases y <;> simp at hxy ⊢) h

private lemma entrySep_not_mem_encodeBinNatSym (a : ℕ) :
    TropBinSym.entrySep ∉ encodeBinNatSym a := by
  simp only [encodeBinNatSym_def, List.mem_map, not_exists, not_and]
  intro b _; cases b <;> decide

private lemma matSep_not_mem_encodeBinNatSym (a : ℕ) :
    TropBinSym.matSep ∉ encodeBinNatSym a := by
  simp only [encodeBinNatSym_def, List.mem_map, not_exists, not_and]
  intro b _; cases b <;> decide

/-- Unary tally encoding of `a : ℕ` over `TropUnarySym`. -/
def encodeUnaryNatSym (a : ℕ) : List TropUnarySym :=
  List.replicate a .unit

lemma encodeUnaryNatSym_def (a : ℕ) : encodeUnaryNatSym a = List.replicate a .unit := rfl

@[simp, grind =]
lemma length_encodeUnaryNatSym (a : ℕ) : (encodeUnaryNatSym a).length = size1Nat a := by
  simp [encodeUnaryNatSym_def]

theorem encodeUnaryNatSym_injective : Function.Injective encodeUnaryNatSym := by
  intro a b h
  have := congrArg List.length h
  simpa [encodeUnaryNatSym_def] using this

private lemma entrySep_not_mem_encodeUnaryNatSym (a : ℕ) :
    TropUnarySym.entrySep ∉ encodeUnaryNatSym a := by
  rw [encodeUnaryNatSym_def, List.mem_replicate]; rintro ⟨_, h⟩; cases h

private lemma matSep_not_mem_encodeUnaryNatSym (a : ℕ) :
    TropUnarySym.matSep ∉ encodeUnaryNatSym a := by
  rw [encodeUnaryNatSym_def, List.mem_replicate]; rintro ⟨_, h⟩; cases h

/-- Row-major flattening of a $k \times k$ matrix into a list of length $k^2$. -/
def matRowMajorList {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) : List α :=
  (List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦ A i j

private lemma length_matRowMajorList {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) :
    (matRowMajorList A).length = k ^ 2 := by
  simp [matRowMajorList, List.length_flatMap, List.map_const', sq]

private lemma matRowMajorList_ne_nil {k : ℕ} [NeZero k] {α : Type*}
    (A : Matrix (Fin k) (Fin k) α) :
    matRowMajorList A ≠ [] := by
  intro h
  have hlen := length_matRowMajorList A
  rw [h, List.length_nil] at hlen
  have hk : 0 < k := NeZero.pos k
  nlinarith

private lemma list_map_ne_nil_of_ne_nil {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    l.map f ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => simp

private lemma list_append_singleton_inj {α : Type*} {l₁ l₂ : List α} {a₁ a₂ : α}
    (h : l₁ ++ [a₁] = l₂ ++ [a₂]) : l₁ = l₂ ∧ a₁ = a₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hrev
  exact ⟨List.reverse_injective hrev.2, hrev.1⟩

private lemma sum_map_matRowMajorList {k : ℕ} {α : Type*} (f : α → ℕ)
    (A : Matrix (Fin k) (Fin k) α) :
    ((matRowMajorList A).map f).sum = ∑ i : Fin k, ∑ j : Fin k, f (A i j) := by
  have hs : ∀ (l : List (Fin k)) (g : Fin k → List ℕ),
      (l.flatMap g).sum = (l.map fun i ↦ (g i).sum).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [matRowMajorList, List.map_flatMap, hs, Fin.sum_univ_def]
  congr 1
  ext i
  simp [List.map_map, Function.comp_def, Fin.sum_univ_def]

private lemma list_flatten_inj_of_length {α : Type*} {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l₁ l₂ : List (List α)},
      (∀ u ∈ l₁, u.length = k) → (∀ v ∈ l₂, v.length = k) →
      l₁.flatten = l₂.flatten → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hf
    cases l₂ with
    | nil => rfl
    | cons v l₂ =>
      exfalso
      have hv := hl₂ v List.mem_cons_self
      have hlen := congrArg List.length hf
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append,
        hv] at hlen
      omega
  | cons u l₁ ih =>
    intro l₂ hl₁ hl₂ hf
    cases l₂ with
    | nil =>
      exfalso
      have hu := hl₁ u List.mem_cons_self
      have hlen := congrArg List.length hf
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
        hu] at hlen
      omega
    | cons v l₂ =>
      simp only [List.flatten_cons] at hf
      have huv : u.length = v.length :=
        (hl₁ u List.mem_cons_self).trans (hl₂ v List.mem_cons_self).symm
      obtain ⟨rfl, hrest⟩ := List.append_inj hf huv
      exact congrArg (u :: ·) (ih
        (fun x hx ↦ hl₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hl₂ x (List.mem_cons_of_mem _ hx)) hrest)

private lemma list_flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatten_cons, ih]

private lemma matRowMajorList_injective {k : ℕ} {α : Type*} :
    Function.Injective (matRowMajorList (k := k) (α := α)) := by
  intro A B h
  ext i j
  have hchunks :
      ((List.finRange k).map fun i' ↦ (List.finRange k).map fun j' ↦ A i' j') =
        ((List.finRange k).map fun i' ↦ (List.finRange k).map fun j' ↦ B i' j') := by
    have hkpos : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine list_flatten_inj_of_length hkpos
      (fun u hu ↦ by simp only [List.mem_map] at hu; rcases hu with ⟨_, _, rfl⟩; simp)
      (fun v hv ↦ by simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; simp) ?_
    simpa [matRowMajorList, list_flatMap_eq_flatten_map] using h
  have hrow : ((List.finRange k).map fun j' ↦ A i j') =
      ((List.finRange k).map fun j' ↦ B i j') := by
    have hidx := congrArg (fun rows : List (List α) ↦ rows[i.1]?) hchunks
    simpa [i.isLt] using hidx
  have hcol := congrArg (fun cols : List α ↦ cols[j.1]?) hrow
  simpa [j.isLt] using hcol

/-- Binary delimiter-separated encoding of `TropInst ℕ` over `TropBinSym`. -/
def encodeBinNatInst (I : TropInst ℕ) : List TropBinSym :=
  joinSep .matSep ((I.weights ++ [I.target]).map encodeBinNatSym)

lemma encodeBinNatInst_def (I : TropInst ℕ) :
    encodeBinNatInst I = joinSep .matSep ((I.weights ++ [I.target]).map encodeBinNatSym) := rfl

@[simp, grind =]
theorem length_encodeBinNatInst (I : TropInst ℕ) :
    (encodeBinNatInst I).length = size2InstNat I := by
  have hne : (I.weights ++ [I.target]).map encodeBinNatSym ≠ [] := by simp
  rw [encodeBinNatInst_def, length_joinSep_of_ne_nil .matSep hne]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_map, List.length_singleton,
    Function.comp_def, length_encodeBinNatSym, size2InstNat_def]
  have h1 : (I.weights.map size2Nat).sum =
      (I.weights.map fun x ↦ size2Nat x).sum := rfl
  omega

theorem encodeBinNatInst_injective : Function.Injective encodeBinNatInst := by
  intro I₁ I₂ h
  have hblocks := joinSep_injective_of_ne_nil TropBinSym.matSep (by simp) (by simp)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact matSep_not_mem_encodeBinNatSym a)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact matSep_not_mem_encodeBinNatSym a) h
  have hlist := List.map_injective_iff.mpr encodeBinNatSym_injective hblocks
  obtain ⟨hw, ht⟩ := list_append_singleton_inj hlist
  exact TropInst.ext hw ht

/-- Binary delimiter-separated encoding of `TropInst ℕ+` over `TropBinSym`. -/
def encodeBinPNatInst (I : TropInst ℕ+) : List TropBinSym :=
  joinSep .matSep ((I.weights ++ [I.target]).map fun w : ℕ+ ↦ encodeBinNatSym (w : ℕ))

lemma encodeBinPNatInst_def (I : TropInst ℕ+) :
    encodeBinPNatInst I =
      joinSep .matSep ((I.weights ++ [I.target]).map fun w : ℕ+ ↦ encodeBinNatSym (w : ℕ)) := rfl

@[simp, grind =]
theorem length_encodeBinPNatInst (I : TropInst ℕ+) :
    (encodeBinPNatInst I).length = size2InstPNat I := by
  have hne : ((I.weights ++ [I.target]).map fun w : ℕ+ ↦ encodeBinNatSym (w : ℕ)) ≠ [] := by simp
  rw [encodeBinPNatInst_def, length_joinSep_of_ne_nil .matSep hne]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_map, List.length_singleton,
    Function.comp_def, length_encodeBinNatSym, size2InstPNat_def]
  omega

theorem encodeBinPNatInst_injective : Function.Injective encodeBinPNatInst := by
  intro I₁ I₂ h
  have hblocks := joinSep_injective_of_ne_nil TropBinSym.matSep (by simp) (by simp)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact matSep_not_mem_encodeBinNatSym (a : ℕ))
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact matSep_not_mem_encodeBinNatSym (a : ℕ)) h
  have hinj : Function.Injective (fun w : ℕ+ ↦ encodeBinNatSym (w : ℕ)) :=
    fun a b hab ↦ PNat.eq (encodeBinNatSym_injective hab)
  have hlist := List.map_injective_iff.mpr hinj hblocks
  obtain ⟨hw, ht⟩ := list_append_singleton_inj hlist
  exact TropInst.ext hw ht

/-- Row-major list of matrix entries. -/
private def rowMajor {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) : List α :=
  matRowMajorList A

/-- Binary delimiter-separated row-major encoding of a matrix `A : MaxPlusMat k`. -/
def encodeBinMatMaxPlus {k : ℕ} (A : MaxPlusMat k) : List TropBinSym :=
  joinSep .entrySep ((matRowMajorList A).map encodeBinNatSym)

lemma encodeBinMatMaxPlus_def {k : ℕ} (A : MaxPlusMat k) :
    encodeBinMatMaxPlus A = joinSep .entrySep ((matRowMajorList A).map encodeBinNatSym) := rfl

private lemma length_encodeBinMatMaxPlus {k : ℕ} [NeZero k] (A : MaxPlusMat k) :
    (encodeBinMatMaxPlus A).length = size2MatMaxPlus A := by
  have hne : (matRowMajorList A).map encodeBinNatSym ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  rw [encodeBinMatMaxPlus_def, length_joinSep_of_ne_nil .entrySep hne, List.map_map]
  simp only [Function.comp_def, length_encodeBinNatSym, sum_map_matRowMajorList, List.length_map,
    length_matRowMajorList, size2MatMaxPlus_def]

private lemma matSep_not_mem_encodeBinMatMaxPlus {k : ℕ} (A : MaxPlusMat k) :
    TropBinSym.matSep ∉ encodeBinMatMaxPlus A := by
  intro hm
  rw [encodeBinMatMaxPlus_def] at hm
  rcases mem_joinSep_iff_of_ne_nil TropBinSym.entrySep hm with hEq | ⟨b, hb, hmb⟩
  · exact absurd hEq (by decide)
  · simp only [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    exact matSep_not_mem_encodeBinNatSym a hmb

private lemma encodeBinMatMaxPlus_injective {k : ℕ} [NeZero k] :
    Function.Injective (encodeBinMatMaxPlus (k := k)) := by
  intro A B h
  rw [encodeBinMatMaxPlus_def, encodeBinMatMaxPlus_def] at h
  have hneA : (matRowMajorList A).map encodeBinNatSym ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  have hneB : (matRowMajorList B).map encodeBinNatSym ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil B)
  have hblocks := joinSep_injective_of_ne_nil TropBinSym.entrySep hneA hneB
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeBinNatSym a)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeBinNatSym a) h
  exact matRowMajorList_injective (List.map_injective_iff.mpr encodeBinNatSym_injective hblocks)

/-- Binary delimiter-separated encoding of `TropInst (MaxPlusMat k)` over `TropBinSym`. -/
def encodeBinMaxPlusInst (k : ℕ) (I : TropInst (MaxPlusMat k)) : List TropBinSym :=
  joinSep .matSep ((I.weights ++ [I.target]).map (encodeBinMatMaxPlus (k := k)))

lemma encodeBinMaxPlusInst_def (k : ℕ) (I : TropInst (MaxPlusMat k)) :
    encodeBinMaxPlusInst k I =
      joinSep .matSep ((I.weights ++ [I.target]).map (encodeBinMatMaxPlus (k := k))) := rfl

@[simp, grind =]
theorem length_encodeBinMaxPlusInst (k : ℕ) [NeZero k] (I : TropInst (MaxPlusMat k)) :
    (encodeBinMaxPlusInst k I).length = size2InstMaxPlus I := by
  have hne : (I.weights ++ [I.target]).map (encodeBinMatMaxPlus (k := k)) ≠ [] := by simp
  rw [encodeBinMaxPlusInst_def, length_joinSep_of_ne_nil .matSep hne]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_map, List.length_singleton,
    Function.comp_def, length_encodeBinMatMaxPlus, size2InstMaxPlus_def]
  have h1 : (I.weights.map size2MatMaxPlus).sum =
      (I.weights.map fun x ↦ size2MatMaxPlus x).sum := rfl
  omega

theorem encodeBinMaxPlusInst_injective (k : ℕ) [NeZero k] :
    Function.Injective (encodeBinMaxPlusInst k) := by
  intro I₁ I₂ h
  have hblocks := joinSep_injective_of_ne_nil TropBinSym.matSep (by simp) (by simp)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeBinMatMaxPlus A)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeBinMatMaxPlus A) h
  have hlist := List.map_injective_iff.mpr (encodeBinMatMaxPlus_injective (k := k)) hblocks
  obtain ⟨hw, ht⟩ := list_append_singleton_inj hlist
  exact TropInst.ext hw ht

/-- Binary delimiter-separated row-major encoding of a matrix `A : MaxTimesMat k`. -/
def encodeBinMatMaxTimes {k : ℕ} (A : MaxTimesMat k) : List TropBinSym :=
  joinSep .entrySep ((matRowMajorList A).map fun a : ℕ+ ↦ encodeBinNatSym (a : ℕ))

lemma encodeBinMatMaxTimes_def {k : ℕ} (A : MaxTimesMat k) :
    encodeBinMatMaxTimes A =
      joinSep .entrySep ((matRowMajorList A).map fun a : ℕ+ ↦ encodeBinNatSym (a : ℕ)) := rfl

private lemma length_encodeBinMatMaxTimes {k : ℕ} [NeZero k] (A : MaxTimesMat k) :
    (encodeBinMatMaxTimes A).length = size2MatMaxTimes A := by
  have hne : ((matRowMajorList A).map fun a : ℕ+ ↦ encodeBinNatSym (a : ℕ)) ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  rw [encodeBinMatMaxTimes_def, length_joinSep_of_ne_nil .entrySep hne, List.map_map]
  simp only [Function.comp_def, length_encodeBinNatSym, sum_map_matRowMajorList, List.length_map,
    length_matRowMajorList, size2MatMaxTimes_def]

private lemma matSep_not_mem_encodeBinMatMaxTimes {k : ℕ} (A : MaxTimesMat k) :
    TropBinSym.matSep ∉ encodeBinMatMaxTimes A := by
  intro hm
  rw [encodeBinMatMaxTimes_def] at hm
  rcases mem_joinSep_iff_of_ne_nil TropBinSym.entrySep hm with hEq | ⟨b, hb, hmb⟩
  · exact absurd hEq (by decide)
  · simp only [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    exact matSep_not_mem_encodeBinNatSym (a : ℕ) hmb

private lemma encodeBinMatMaxTimes_injective {k : ℕ} [NeZero k] :
    Function.Injective (encodeBinMatMaxTimes (k := k)) := by
  intro A B h
  rw [encodeBinMatMaxTimes_def, encodeBinMatMaxTimes_def] at h
  have hneA : ((matRowMajorList A).map fun a : ℕ+ ↦ encodeBinNatSym (a : ℕ)) ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  have hneB : ((matRowMajorList B).map fun a : ℕ+ ↦ encodeBinNatSym (a : ℕ)) ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil B)
  have hblocks := joinSep_injective_of_ne_nil TropBinSym.entrySep hneA hneB
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeBinNatSym (a : ℕ))
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeBinNatSym (a : ℕ)) h
  have hinj : Function.Injective (fun a : ℕ+ ↦ encodeBinNatSym (a : ℕ)) :=
    fun a b hab ↦ PNat.eq (encodeBinNatSym_injective hab)
  exact matRowMajorList_injective (List.map_injective_iff.mpr hinj hblocks)

/-- Binary delimiter-separated encoding of `TropInst (MaxTimesMat k)` over `TropBinSym`. -/
def encodeBinMaxTimesInst (k : ℕ) (I : TropInst (MaxTimesMat k)) : List TropBinSym :=
  joinSep .matSep ((I.weights ++ [I.target]).map (encodeBinMatMaxTimes (k := k)))

lemma encodeBinMaxTimesInst_def (k : ℕ) (I : TropInst (MaxTimesMat k)) :
    encodeBinMaxTimesInst k I =
      joinSep .matSep ((I.weights ++ [I.target]).map (encodeBinMatMaxTimes (k := k))) := rfl

@[simp, grind =]
theorem length_encodeBinMaxTimesInst (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) :
    (encodeBinMaxTimesInst k I).length = size2InstMaxTimes I := by
  have hne : (I.weights ++ [I.target]).map (encodeBinMatMaxTimes (k := k)) ≠ [] := by simp
  rw [encodeBinMaxTimesInst_def, length_joinSep_of_ne_nil .matSep hne]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_map, List.length_singleton,
    Function.comp_def, length_encodeBinMatMaxTimes, size2InstMaxTimes_def]
  have h1 : (I.weights.map size2MatMaxTimes).sum =
      (I.weights.map fun x ↦ size2MatMaxTimes x).sum := rfl
  omega

theorem encodeBinMaxTimesInst_injective (k : ℕ) [NeZero k] :
    Function.Injective (encodeBinMaxTimesInst k) := by
  intro I₁ I₂ h
  have hblocks := joinSep_injective_of_ne_nil TropBinSym.matSep (by simp) (by simp)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeBinMatMaxTimes A)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeBinMatMaxTimes A) h
  have hlist := List.map_injective_iff.mpr (encodeBinMatMaxTimes_injective (k := k)) hblocks
  obtain ⟨hw, ht⟩ := list_append_singleton_inj hlist
  exact TropInst.ext hw ht

/-- Unary delimiter-separated row-major encoding of a matrix `A : MaxPlusMat k`. -/
def encodeUnaryMatMaxPlus {k : ℕ} (A : MaxPlusMat k) : List TropUnarySym :=
  joinSep .entrySep ((matRowMajorList A).map encodeUnaryNatSym)

lemma encodeUnaryMatMaxPlus_def {k : ℕ} (A : MaxPlusMat k) :
    encodeUnaryMatMaxPlus A = joinSep .entrySep ((matRowMajorList A).map encodeUnaryNatSym) := rfl

private lemma length_encodeUnaryMatMaxPlus {k : ℕ} [NeZero k] (A : MaxPlusMat k) :
    (encodeUnaryMatMaxPlus A).length = size1MatMaxPlus A := by
  have hne : (matRowMajorList A).map encodeUnaryNatSym ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  rw [encodeUnaryMatMaxPlus_def, length_joinSep_of_ne_nil .entrySep hne, List.map_map]
  simp only [Function.comp_def, length_encodeUnaryNatSym, sum_map_matRowMajorList, List.length_map,
    length_matRowMajorList, size1MatMaxPlus_def]

private lemma matSep_not_mem_encodeUnaryMatMaxPlus {k : ℕ} (A : MaxPlusMat k) :
    TropUnarySym.matSep ∉ encodeUnaryMatMaxPlus A := by
  intro hm
  rw [encodeUnaryMatMaxPlus_def] at hm
  rcases mem_joinSep_iff_of_ne_nil TropUnarySym.entrySep hm with hEq | ⟨b, hb, hmb⟩
  · exact absurd hEq (by decide)
  · simp only [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    exact matSep_not_mem_encodeUnaryNatSym a hmb

private lemma encodeUnaryMatMaxPlus_injective {k : ℕ} [NeZero k] :
    Function.Injective (encodeUnaryMatMaxPlus (k := k)) := by
  intro A B h
  rw [encodeUnaryMatMaxPlus_def, encodeUnaryMatMaxPlus_def] at h
  have hneA : (matRowMajorList A).map encodeUnaryNatSym ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  have hneB : (matRowMajorList B).map encodeUnaryNatSym ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil B)
  have hblocks := joinSep_injective_of_ne_nil TropUnarySym.entrySep hneA hneB
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeUnaryNatSym a)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeUnaryNatSym a) h
  exact matRowMajorList_injective (List.map_injective_iff.mpr encodeUnaryNatSym_injective hblocks)

/-- Unary delimiter-separated encoding of `TropInst (MaxPlusMat k)` over `TropUnarySym`. -/
def encodeUnaryMaxPlusInst (k : ℕ) (I : TropInst (MaxPlusMat k)) : List TropUnarySym :=
  joinSep .matSep ((I.weights ++ [I.target]).map (encodeUnaryMatMaxPlus (k := k)))

lemma encodeUnaryMaxPlusInst_def (k : ℕ) (I : TropInst (MaxPlusMat k)) :
    encodeUnaryMaxPlusInst k I =
      joinSep .matSep ((I.weights ++ [I.target]).map (encodeUnaryMatMaxPlus (k := k))) := rfl

@[simp, grind =]
theorem length_encodeUnaryMaxPlusInst (k : ℕ) [NeZero k] (I : TropInst (MaxPlusMat k)) :
    (encodeUnaryMaxPlusInst k I).length = size1InstMaxPlus I := by
  have hne : (I.weights ++ [I.target]).map (encodeUnaryMatMaxPlus (k := k)) ≠ [] := by simp
  rw [encodeUnaryMaxPlusInst_def, length_joinSep_of_ne_nil .matSep hne]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_map, List.length_singleton,
    Function.comp_def, length_encodeUnaryMatMaxPlus, size1InstMaxPlus_def]
  have h1 : (I.weights.map size1MatMaxPlus).sum =
      (I.weights.map fun x ↦ size1MatMaxPlus x).sum := rfl
  omega

theorem encodeUnaryMaxPlusInst_injective (k : ℕ) [NeZero k] :
    Function.Injective (encodeUnaryMaxPlusInst k) := by
  intro I₁ I₂ h
  have hblocks := joinSep_injective_of_ne_nil TropUnarySym.matSep (by simp) (by simp)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeUnaryMatMaxPlus A)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeUnaryMatMaxPlus A) h
  have hlist := List.map_injective_iff.mpr (encodeUnaryMatMaxPlus_injective (k := k)) hblocks
  obtain ⟨hw, ht⟩ := list_append_singleton_inj hlist
  exact TropInst.ext hw ht

/-- Unary delimiter-separated row-major encoding of a matrix `A : MaxTimesMat k`. -/
def encodeUnaryMatMaxTimes {k : ℕ} (A : MaxTimesMat k) : List TropUnarySym :=
  joinSep .entrySep ((matRowMajorList A).map fun a : ℕ+ ↦ encodeUnaryNatSym (a : ℕ))

lemma encodeUnaryMatMaxTimes_def {k : ℕ} (A : MaxTimesMat k) :
    encodeUnaryMatMaxTimes A =
      joinSep .entrySep ((matRowMajorList A).map fun a : ℕ+ ↦ encodeUnaryNatSym (a : ℕ)) := rfl

private lemma length_encodeUnaryMatMaxTimes {k : ℕ} [NeZero k] (A : MaxTimesMat k) :
    (encodeUnaryMatMaxTimes A).length = size1MatMaxTimes A := by
  have hne : ((matRowMajorList A).map fun a : ℕ+ ↦ encodeUnaryNatSym (a : ℕ)) ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  rw [encodeUnaryMatMaxTimes_def, length_joinSep_of_ne_nil .entrySep hne, List.map_map]
  simp only [Function.comp_def, length_encodeUnaryNatSym, sum_map_matRowMajorList, List.length_map,
    length_matRowMajorList, size1MatMaxTimes_def]

private lemma matSep_not_mem_encodeUnaryMatMaxTimes {k : ℕ} (A : MaxTimesMat k) :
    TropUnarySym.matSep ∉ encodeUnaryMatMaxTimes A := by
  intro hm
  rw [encodeUnaryMatMaxTimes_def] at hm
  rcases mem_joinSep_iff_of_ne_nil TropUnarySym.entrySep hm with hEq | ⟨b, hb, hmb⟩
  · exact absurd hEq (by decide)
  · simp only [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    exact matSep_not_mem_encodeUnaryNatSym (a : ℕ) hmb

private lemma encodeUnaryMatMaxTimes_injective {k : ℕ} [NeZero k] :
    Function.Injective (encodeUnaryMatMaxTimes (k := k)) := by
  intro A B h
  rw [encodeUnaryMatMaxTimes_def, encodeUnaryMatMaxTimes_def] at h
  have hneA : ((matRowMajorList A).map fun a : ℕ+ ↦ encodeUnaryNatSym (a : ℕ)) ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil A)
  have hneB : ((matRowMajorList B).map fun a : ℕ+ ↦ encodeUnaryNatSym (a : ℕ)) ≠ [] :=
    list_map_ne_nil_of_ne_nil _ (matRowMajorList_ne_nil B)
  have hblocks := joinSep_injective_of_ne_nil TropUnarySym.entrySep hneA hneB
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeUnaryNatSym (a : ℕ))
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨a, _, rfl⟩
      exact entrySep_not_mem_encodeUnaryNatSym (a : ℕ)) h
  have hinj : Function.Injective (fun a : ℕ+ ↦ encodeUnaryNatSym (a : ℕ)) :=
    fun a b hab ↦ PNat.eq (encodeUnaryNatSym_injective hab)
  exact matRowMajorList_injective (List.map_injective_iff.mpr hinj hblocks)

/-- Unary delimiter-separated encoding of `TropInst (MaxTimesMat k)` over `TropUnarySym`. -/
def encodeUnaryMaxTimesInst (k : ℕ) (I : TropInst (MaxTimesMat k)) : List TropUnarySym :=
  joinSep .matSep ((I.weights ++ [I.target]).map (encodeUnaryMatMaxTimes (k := k)))

lemma encodeUnaryMaxTimesInst_def (k : ℕ) (I : TropInst (MaxTimesMat k)) :
    encodeUnaryMaxTimesInst k I =
      joinSep .matSep ((I.weights ++ [I.target]).map (encodeUnaryMatMaxTimes (k := k))) := rfl

@[simp, grind =]
theorem length_encodeUnaryMaxTimesInst (k : ℕ) [NeZero k] (I : TropInst (MaxTimesMat k)) :
    (encodeUnaryMaxTimesInst k I).length = size1InstMaxTimes I := by
  have hne : (I.weights ++ [I.target]).map (encodeUnaryMatMaxTimes (k := k)) ≠ [] := by simp
  rw [encodeUnaryMaxTimesInst_def, length_joinSep_of_ne_nil .matSep hne]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, List.length_append, List.length_map, List.length_singleton,
    Function.comp_def, length_encodeUnaryMatMaxTimes, size1InstMaxTimes_def]
  have h1 : (I.weights.map size1MatMaxTimes).sum =
      (I.weights.map fun x ↦ size1MatMaxTimes x).sum := rfl
  omega

theorem encodeUnaryMaxTimesInst_injective (k : ℕ) [NeZero k] :
    Function.Injective (encodeUnaryMaxTimesInst k) := by
  intro I₁ I₂ h
  have hblocks := joinSep_injective_of_ne_nil TropUnarySym.matSep (by simp) (by simp)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeUnaryMatMaxTimes A)
    (fun b hb ↦ by
      simp only [List.mem_map] at hb; rcases hb with ⟨A, _, rfl⟩
      exact matSep_not_mem_encodeUnaryMatMaxTimes A) h
  have hlist := List.map_injective_iff.mpr (encodeUnaryMatMaxTimes_injective (k := k)) hblocks
  obtain ⟨hw, ht⟩ := list_append_singleton_inj hlist
  exact TropInst.ext hw ht

/-! #### Pseudo-Polynomial Algorithms, Weak $\mathrm{NP}$-Completeness, and Generic Complexity -/

/-- Existence of a deterministic pseudo-polynomial-time decision algorithm on `FinTM2`: the machine
takes the binary encoding `ebin I` as input and outputs the Boolean indicator of `L` in time
bounded by `p.eval (size1 I)`. -/
def HasPseudoPolyTimeAlg {α αΓ : Type} (ebin : α → List αΓ) (size1 : α → ℕ) (L : Set α) : Prop :=
  ∃ (d : α → Bool) (p : Polynomial ℕ) (tm : Turing.FinTM2)
    (inA : αΓ ≃ tm.Γ tm.k₀) (outA : Bool ≃ tm.Γ tm.k₁),
    (∀ I : α, I ∈ L ↔ d I = true) ∧
      Nonempty (∀ I : α,
        Turing.TM2OutputsInTime tm ((ebin I).map inA)
          (some ((Computability.encodeBool (d I)).map outA)) (p.eval (size1 I)))

lemma hasPseudoPolyTimeAlg_def {α αΓ : Type} (ebin : α → List αΓ) (size1 : α → ℕ) (L : Set α) :
    HasPseudoPolyTimeAlg ebin size1 L =
      (∃ (d : α → Bool) (p : Polynomial ℕ) (tm : Turing.FinTM2)
        (inA : αΓ ≃ tm.Γ tm.k₀) (outA : Bool ≃ tm.Γ tm.k₁),
        (∀ I : α, I ∈ L ↔ d I = true) ∧
          Nonempty (∀ I : α,
            Turing.TM2OutputsInTime tm ((ebin I).map inA)
              (some ((Computability.encodeBool (d I)).map outA)) (p.eval (size1 I)))) := rfl

@[simp, grind =]
lemma hasPseudoPolyTimeAlg_iff {α αΓ : Type} {ebin : α → List αΓ} {size1 : α → ℕ} {L : Set α} :
    HasPseudoPolyTimeAlg ebin size1 L ↔
      ∃ (d : α → Bool) (p : Polynomial ℕ) (tm : Turing.FinTM2)
        (inA : αΓ ≃ tm.Γ tm.k₀) (outA : Bool ≃ tm.Γ tm.k₁),
        (∀ I : α, I ∈ L ↔ d I = true) ∧
          Nonempty (∀ I : α,
            Turing.TM2OutputsInTime tm ((ebin I).map inA)
              (some ((Computability.encodeBool (d I)).map outA)) (p.eval (size1 I))) := Iff.rfl

/-- Bridge from `Turing.TM2ComputableInTime`: if `d` decides `L` and is computed on `FinTM2` in time
`T ((ebin I).length) ≤ p.eval (size1 I)`, then `L` admits a pseudo-polynomial-time algorithm. -/
theorem HasPseudoPolyTimeAlg.of_tm2ComputableInTime {α αΓ : Type}
    {ebin : α → List αΓ} {size1 : α → ℕ} {L : Set α} {d : α → Bool}
    (hd : ∀ I : α, I ∈ L ↔ d I = true)
    (M : Turing.TM2ComputableInTime ebin Computability.encodeBool d)
    {p : Polynomial ℕ} (hp : ∀ I : α, M.time (ebin I).length ≤ p.eval (size1 I)) :
    HasPseudoPolyTimeAlg ebin size1 L :=
  ⟨d, p, M.tm, M.inputAlphabet.symm, M.outputAlphabet.symm, hd,
    ⟨fun I ↦ (M.outputsFun I).mono (hp I)⟩⟩

/-- Weak $\mathrm{NP}$-completeness: $\mathrm{NP}$-completeness under `ebin` together with
solvability by a deterministic pseudo-polynomial-time algorithm relative to `size1`. -/
def IsWeaklyNPComplete {α αΓ : Type} (ebin : α → List αΓ) (size1 : α → ℕ) (L : Set α) : Prop :=
  Computability.IsNPComplete ebin L ∧ HasPseudoPolyTimeAlg ebin size1 L

lemma isWeaklyNPComplete_def {α αΓ : Type} (ebin : α → List αΓ) (size1 : α → ℕ) (L : Set α) :
    IsWeaklyNPComplete ebin size1 L =
      (Computability.IsNPComplete ebin L ∧ HasPseudoPolyTimeAlg ebin size1 L) := rfl

@[simp, grind =]
lemma isWeaklyNPComplete_iff {α αΓ : Type} {ebin : α → List αΓ} {size1 : α → ℕ} {L : Set α} :
    IsWeaklyNPComplete ebin size1 L ↔
      Computability.IsNPComplete ebin L ∧ HasPseudoPolyTimeAlg ebin size1 L := Iff.rfl

/-- Stratification $\{U_m\}_{m \in \mathbb{N}}$ of an instance universe `U` into nonempty finite
strata covering `U`. -/
structure Stratification (U : Type*) where
  /-- Indexed family of strata $U_m \subseteq U$. -/
  stratum : ℕ → Set U
  /-- Every stratum $U_m$ is nonempty. -/
  nonempty : ∀ m : ℕ, (stratum m).Nonempty
  /-- Every stratum $U_m$ is finite. -/
  finite : ∀ m : ℕ, (stratum m).Finite
  /-- The strata cover the entire universe `U`. -/
  iUnion_eq : (⋃ m : ℕ, stratum m) = Set.univ

theorem Stratification.ncard_pos {U : Type*} (S : Stratification U) (m : ℕ) :
    0 < (S.stratum m).ncard :=
  Set.ncard_pos (S.finite m) |>.mpr (S.nonempty m)

private lemma finite_list_length_eq {α : Type*} [Finite α] (n : ℕ) :
    {w : List α | w.length = n}.Finite := by
  let _ := Fintype.ofFinite α
  let f : (Fin n → α) → List α := List.ofFn
  refine (Set.toFinite (Set.range f)).subset fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq] at hw
  refine ⟨fun i ↦ w[i.1]'(hw ▸ i.2), ?_⟩
  apply List.ext_getElem (by simp [f, hw])
  intro j hj₁ hj₂; simp [f]

/-- Canonical binary-size stratification of `TropInst (MaxTimesMat k)`, indexing the nonempty
finite slices $U_{r + (2k^2 - 1)} = \{I : \mathrm{size}_2(I) = r + 2k^2 - 1\}$ ($r \in \mathbb{N}$).
-/
def size2StratificationMaxTimes (k : ℕ) [NeZero k] : Stratification (TropInst (MaxTimesMat k)) where
  stratum r := {I | size2InstMaxTimes I = r + (2 * k ^ 2 - 1)}
  nonempty r := by
    let i₀ : Fin k := ⟨0, NeZero.pos k⟩
    let C : MaxTimesMat k := fun i j ↦
      if i = i₀ ∧ j = i₀ then ⟨2 ^ r, Nat.two_pow_pos r⟩ else 1
    refine ⟨⟨[], C⟩, ?_⟩
    have hpow : size2Nat (2 ^ r) = r + 1 := by
      refine ((two_pow_le_and_lt_iff_size2Nat_eq (Nat.two_pow_pos r) (by omega)).mp
        ⟨by simp, ?_⟩)
      rw [pow_succ]
      have h2r : 0 < 2 ^ r := Nat.two_pow_pos r
      omega
    have hsum : (∑ i : Fin k, ∑ j : Fin k, size2Nat (C i j : ℕ)) = r + k ^ 2 := by
      have hsplit : ∀ i j : Fin k,
          size2Nat (C i j : ℕ) = 1 + (if i = i₀ ∧ j = i₀ then r else 0) := fun i j ↦ by
        by_cases hij : i = i₀ ∧ j = i₀
        · simp [C, hij, hpow]; omega
        · simp [C, hij]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hones : (∑ _i : Fin k, ∑ _j : Fin k, (1 : ℕ)) = k ^ 2 := by simp [sq]
      have hsingle : (∑ i : Fin k, ∑ j : Fin k, (if i = i₀ ∧ j = i₀ then r else 0)) = r := by
        simp [ite_and]
      omega
    have hk : 1 ≤ k := NeZero.pos k
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    simp only [Set.mem_ofPred_eq, size2InstMaxTimes_def, List.map_nil, List.sum_nil,
      List.length_nil, zero_add, add_zero, size2MatMaxTimes_def, hsum]
    omega
  finite r := by
    refine (finite_list_length_eq (α := TropBinSym) (r + (2 * k ^ 2 - 1))).preimage
      (encodeBinMaxTimesInst_injective k).injOn |>.subset fun I hI ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, length_encodeBinMaxTimesInst]
    exact hI
  iUnion_eq := by
    refine Set.eq_univ_of_forall fun I ↦ Set.mem_iUnion.mpr ?_
    have hle := two_mul_sq_sub_one_le_size2InstMaxTimes I
    refine ⟨size2InstMaxTimes I - (2 * k ^ 2 - 1), ?_⟩
    simp only [Set.mem_ofPred_eq]
    omega

/-- Asymptotic density $\rho(A) = \lim_{m \to \infty} |A \cap U_m| / |U_m|$ of a subset `A ⊆ U`
with respect to a stratification `S`. -/
def HasAsymptoticDensity {U : Type*} (S : Stratification U) (A : Set U) (ρ : ℝ) : Prop :=
  Filter.Tendsto
    (fun m : ℕ ↦ (((A ∩ S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ)))
    Filter.atTop (nhds ρ)

lemma hasAsymptoticDensity_def {U : Type*} (S : Stratification U) (A : Set U) (ρ : ℝ) :
    HasAsymptoticDensity S A ρ =
      Filter.Tendsto
        (fun m : ℕ ↦ (((A ∩ S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ)))
        Filter.atTop (nhds ρ) := rfl

@[simp, grind =]
lemma hasAsymptoticDensity_iff {U : Type*} {S : Stratification U} {A : Set U} {ρ : ℝ} :
    HasAsymptoticDensity S A ρ ↔
      Filter.Tendsto
        (fun m : ℕ ↦ (((A ∩ S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ)))
        Filter.atTop (nhds ρ) := Iff.rfl

/-- A subset `A ⊆ U` is generic with respect to `S` if its asymptotic density is `1`. -/
def IsGenericSet {U : Type*} (S : Stratification U) (A : Set U) : Prop :=
  HasAsymptoticDensity S A 1

lemma isGenericSet_def {U : Type*} (S : Stratification U) (A : Set U) :
    IsGenericSet S A = HasAsymptoticDensity S A 1 := rfl

@[simp, grind =]
lemma isGenericSet_iff {U : Type*} {S : Stratification U} {A : Set U} :
    IsGenericSet S A ↔ HasAsymptoticDensity S A 1 := Iff.rfl

/-- A subset `A ⊆ U` is negligible with respect to `S` if its asymptotic density is `0`. -/
def IsNegligibleSet {U : Type*} (S : Stratification U) (A : Set U) : Prop :=
  HasAsymptoticDensity S A 0

lemma isNegligibleSet_def {U : Type*} (S : Stratification U) (A : Set U) :
    IsNegligibleSet S A = HasAsymptoticDensity S A 0 := rfl

@[simp, grind =]
lemma isNegligibleSet_iff {U : Type*} {S : Stratification U} {A : Set U} :
    IsNegligibleSet S A ↔ HasAsymptoticDensity S A 0 := Iff.rfl

private lemma density_ratio_compl {U : Type*} (S : Stratification U) (A : Set U) (m : ℕ) :
    (((Aᶜ ∩ S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ)) =
      1 - (((A ∩ S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ)) := by
  have hfin₁ : (A ∩ S.stratum m).Finite := (S.finite m).subset Set.inter_subset_right
  have hfin₂ : (Aᶜ ∩ S.stratum m).Finite := (S.finite m).subset Set.inter_subset_right
  have hdisj : Disjoint (A ∩ S.stratum m) (Aᶜ ∩ S.stratum m) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨ha, _⟩, ⟨hna, _⟩⟩ ↦ hna ha
  have hunion : (A ∩ S.stratum m) ∪ (Aᶜ ∩ S.stratum m) = S.stratum m := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hcard : (A ∩ S.stratum m).ncard + (Aᶜ ∩ S.stratum m).ncard = (S.stratum m).ncard := by
    rw [← Set.ncard_union_eq hdisj hfin₁ hfin₂, hunion]
  have hpos : ((S.stratum m).ncard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (S.ncard_pos m).ne'
  have hcast : ((Aᶜ ∩ S.stratum m).ncard : ℝ) =
      ((S.stratum m).ncard : ℝ) - ((A ∩ S.stratum m).ncard : ℝ) := by
    have : ((A ∩ S.stratum m).ncard : ℝ) + ((Aᶜ ∩ S.stratum m).ncard : ℝ) =
        ((S.stratum m).ncard : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcast, sub_div, div_self hpos]

/-- Complement duality between generic and negligible sets: `A` is generic with respect to `S` if
and only if `Aᶜ` is negligible with respect to `S`. -/
theorem isGenericSet_iff_isNegligibleSet_compl {U : Type*} (S : Stratification U) (A : Set U) :
    IsGenericSet S A ↔ IsNegligibleSet S Aᶜ := by
  simp only [isGenericSet_iff, isNegligibleSet_iff, hasAsymptoticDensity_iff]
  constructor
  · intro h
    have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) h
    rw [sub_self] at hsub
    exact hsub.congr fun m ↦ (density_ratio_compl S A m).symm
  · intro h
    have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) h
    rw [sub_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    rw [density_ratio_compl S A m]
    ring

/-- Prefix-free Boolean list encoding of three-valued generic algorithm outputs `Option Bool`
(`none` represents ``don't know'' `?`, and `some b` represents a definite Boolean answer `b`). -/
def encodeOptionBool : Option Bool → List Bool
  | none => [false]
  | some b => [true, b]

lemma encodeOptionBool_def (o : Option Bool) :
    encodeOptionBool o =
      match o with
      | none => [false]
      | some b => [true, b] := by
  cases o <;> rfl

@[simp, grind =]
lemma encodeOptionBool_none : encodeOptionBool none = [false] := rfl

@[simp, grind =]
lemma encodeOptionBool_some (b : Bool) : encodeOptionBool (some b) = [true, b] := rfl

theorem encodeOptionBool_injective : Function.Injective encodeOptionBool := by
  rintro (_ | b₁) (_ | b₂) h
  · rfl
  · simp at h
  · simp at h
  · simp only [encodeOptionBool_some, List.cons.injEq] at h
    exact congrArg some h.2.1

/-- Polynomial-time generic decision algorithm `alg : U → Option Bool` for a language `L ⊆ U`
relative to input encoding `ea` and stratification `S`. -/
def IsPolyTimeGenericAlg {U αΓ : Type} (ea : U → List αΓ) (S : Stratification U)
    (L : Set U) (alg : U → Option Bool) : Prop :=
  Computability.ComputableInPolyTime ea encodeOptionBool alg ∧
    (∀ (I : U) (b : Bool), alg I = some b → (b = true ↔ I ∈ L)) ∧
    IsGenericSet S {I : U | alg I ≠ none}

lemma isPolyTimeGenericAlg_def {U αΓ : Type} (ea : U → List αΓ) (S : Stratification U)
    (L : Set U) (alg : U → Option Bool) :
    IsPolyTimeGenericAlg ea S L alg =
      (Computability.ComputableInPolyTime ea encodeOptionBool alg ∧
        (∀ (I : U) (b : Bool), alg I = some b → (b = true ↔ I ∈ L)) ∧
        IsGenericSet S {I : U | alg I ≠ none}) := rfl

@[simp, grind =]
lemma isPolyTimeGenericAlg_iff {U αΓ : Type} {ea : U → List αΓ} {S : Stratification U}
    {L : Set U} {alg : U → Option Bool} :
    IsPolyTimeGenericAlg ea S L alg ↔
      Computability.ComputableInPolyTime ea encodeOptionBool alg ∧
        (∀ (I : U) (b : Bool), alg I = some b → (b = true ↔ I ∈ L)) ∧
        IsGenericSet S {I : U | alg I ≠ none} := Iff.rfl

/-- Generic polynomial-time decidability of a decision language `L ⊆ U` relative to encoding `ea`
and stratification `S`. -/
def IsDecidableGenericallyInPolyTime {U αΓ : Type} (ea : U → List αΓ)
    (S : Stratification U) (L : Set U) : Prop :=
  ∃ alg : U → Option Bool, IsPolyTimeGenericAlg ea S L alg

lemma isDecidableGenericallyInPolyTime_def {U αΓ : Type} (ea : U → List αΓ)
    (S : Stratification U) (L : Set U) :
    IsDecidableGenericallyInPolyTime ea S L =
      (∃ alg : U → Option Bool, IsPolyTimeGenericAlg ea S L alg) := rfl

@[simp, grind =]
lemma isDecidableGenericallyInPolyTime_iff {U αΓ : Type} {ea : U → List αΓ}
    {S : Stratification U} {L : Set U} :
    IsDecidableGenericallyInPolyTime ea S L ↔
      ∃ alg : U → Option Bool, IsPolyTimeGenericAlg ea S L alg := Iff.rfl

end Papers.arxiv_2503_09983
