module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00907.AppendixTensorsGrid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bitwise Carry Arithmetic and Column Characterizations for Appendix A

Internal arithmetic and wire-uniqueness infrastructure supporting the exact contraction theorem
in `Papers.arxiv_2508_00907.AppendixTensors`. Establishes bitwise carry conservation for partial
product sums (`carryAt`), constructs canonical grid wire assignments (`canonicalWires`), and
characterizes nonzero column weights up to unique equality with `canonicalWires`.

## Main declarations

- `carryStep`, `carryAt`, `carryAt_eq_zero_iff_lt`: bitwise carry recurrence and vanishing bound
  for `partialProductSum p q k`.
- `ysSeq`, `ysSeq_le_one`, `ysSeq_true_zero_iff`: cumulative overflow-flag sequence tracking
  higher-order `q`-bits above the saturation diagonal.
- `canonicalWires`: canonical internal `GridWires n` assignment parameterized by `trackMax`.
- `col0Weight_canonical`, `colTVal_eq_one_iff`, `colK_eq_one_iff`, `colSSat_eq_one_iff`,
  `colRPost_eq_one_iff`, `colFFinal_eq_one_iff`, `wires_eq_canonical_of_gridWeight_ne_zero`,
  `colSProd_canonical`: columnwise indicator characterizations and uniqueness of nonzero wire
  assignments.

## Source correspondence

Supports the proof of the exact contraction equivalence for Appendix A ("Tensor network
definition", lines 514--618) of `templateArxiv.tex` (`arXiv:2508.00907`), imported privately by
`Papers.arxiv_2508_00907.AppendixTensors`:

- `canonicalWires` with `trackMax = false` models the floor-only `R^{n-1}` update (Eq. (A.8)),
  supporting the spurious witness `appendixFloorOnlyR_spurious_93` in `AppendixTensors`.
- `canonicalWires` with `trackMax = true` models the cumulative `max y_s l` propagation of the
  repaired `R^{n-1}` and `F^{n-1}` boundary layers (Eqs. (A.8)--(A.9)).

## Formalization notes

See `Papers.arxiv_2508_00907.AppendixTensorsGrid`, `Papers.arxiv_2508_00907.AppendixTensors`,
and `README.md#formalization-notes` for the four Appendix A statement discrepancies and
repaired formulations.
-/

@[expose] public section

namespace Papers.arxiv_2508_00907

private lemma ite_one_zero_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = 1 ↔ P := by
  split_ifs with h <;> simp [h]

private lemma ite_one_zero_ne_zero_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) ≠ 0 ↔ P := by
  split_ifs with h <;> simp [h]

/-! ### Bitwise Carry Arithmetic and Canonical Wire Assignments -/

private lemma bit_nat_eq_div_mod (a j : ℕ) :
    (if a.testBit j then 1 else 0) = (a / 2 ^ j) % 2 := by
  have htb : a.testBit j = (a / 2 ^ j).testBit 0 := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  rw [htb, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with h0 | h0 <;> simp [h0]

private lemma mod_two_pow_succ' (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * (if a.testBit j then 1 else 0) := by
  rw [bit_nat_eq_div_mod]
  have hq : a / 2 ^ j = 2 * (a / 2 ^ j / 2) + a / 2 ^ j % 2 := (Nat.div_add_mod _ 2).symm
  have hdecom : a = 2 ^ (j + 1) * (a / 2 ^ j / 2) +
      (a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2)) := by
    calc a = 2 ^ j * (a / 2 ^ j) + a % 2 ^ j := (Nat.div_add_mod a (2 ^ j)).symm
      _ = 2 ^ j * (2 * (a / 2 ^ j / 2) + a / 2 ^ j % 2) + a % 2 ^ j := by conv_lhs => rw [hq]
      _ = 2 ^ (j + 1) * (a / 2 ^ j / 2) + (a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2)) := by
        rw [pow_succ]; ring
  have hlt : a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2) < 2 ^ (j + 1) := by
    have hr : a % 2 ^ j < 2 ^ j := Nat.mod_lt a (Nat.two_pow_pos j)
    have hmod2 : a / 2 ^ j % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hm : 2 ^ j * (a / 2 ^ j % 2) ≤ 2 ^ j :=
      (Nat.mul_le_mul_left (2 ^ j) hmod2).trans_eq (Nat.mul_one _)
    rw [pow_succ]; omega
  conv_lhs => rw [hdecom]
  rw [Nat.add_comm (2 ^ (j + 1) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Internal carry-step helper for bitwise partial-product addition. -/
def carryStep (A B j : ℕ) : ℕ :=
  (A % 2 ^ j + B % 2 ^ j) / 2 ^ j

private lemma carryStep_zero (A B : ℕ) : carryStep A B 0 = 0 := by
  simp [carryStep, Nat.mod_one]

private lemma carryStep_le_one (A B j : ℕ) : carryStep A B j ≤ 1 := by
  have hA : A % 2 ^ j < 2 ^ j := Nat.mod_lt A (Nat.two_pow_pos j)
  have hB : B % 2 ^ j < 2 ^ j := Nat.mod_lt B (Nat.two_pow_pos j)
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

private lemma add_mod_two_pow_div (A B j : ℕ) :
    (A % 2 ^ (j + 1) + B % 2 ^ (j + 1)) / 2 ^ j =
      carryStep A B j + (if A.testBit j then 1 else 0) + (if B.testBit j then 1 else 0) := by
  rw [mod_two_pow_succ' A j, mod_two_pow_succ' B j]
  set r := A % 2 ^ j + B % 2 ^ j
  set s := (if A.testBit j then 1 else 0) + (if B.testBit j then 1 else 0)
  have hr : r = r % 2 ^ j + 2 ^ j * carryStep A B j := (Nat.mod_add_div r (2 ^ j)).symm
  have hsum : (A % 2 ^ j + 2 ^ j * (if A.testBit j then 1 else 0)) +
      (B % 2 ^ j + 2 ^ j * (if B.testBit j then 1 else 0)) =
      r % 2 ^ j + 2 ^ j * (carryStep A B j + s) := by
    calc _ = r + 2 ^ j * s := by dsimp only [r, s]; ring
      _ = (r % 2 ^ j + 2 ^ j * carryStep A B j) + 2 ^ j * s := by nth_rw 1 [hr]
      _ = r % 2 ^ j + 2 ^ j * (carryStep A B j + s) := by ring
  rw [hsum, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
    Nat.div_eq_of_lt (Nat.mod_lt r (Nat.two_pow_pos j)), Nat.zero_add]
  dsimp only [s]; omega

private lemma carryStep_succ (A B j : ℕ) :
    carryStep A B (j + 1) =
      (carryStep A B j + (if A.testBit j then 1 else 0) + (if B.testBit j then 1 else 0)) / 2 := by
  have hdiv : (A % 2 ^ (j + 1) + B % 2 ^ (j + 1)) / 2 ^ (j + 1) =
      ((A % 2 ^ (j + 1) + B % 2 ^ (j + 1)) / 2 ^ j) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [carryStep, hdiv, add_mod_two_pow_div]

private lemma bit_add_eq (A B j : ℕ) :
    (if (A + B).testBit j then 1 else 0) =
      (carryStep A B j + (if A.testBit j then 1 else 0) + (if B.testBit j then 1 else 0)) % 2 := by
  rw [bit_nat_eq_div_mod]
  have h1 : (A + B) / 2 ^ j % 2 = ((A + B) % 2 ^ (j + 1)) / 2 ^ j := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have h2 : (A + B) % 2 ^ (j + 1) = (A % 2 ^ (j + 1) + B % 2 ^ (j + 1)) % 2 ^ (j + 1) :=
    Nat.add_mod A B (2 ^ (j + 1))
  have h3 : ((A % 2 ^ (j + 1) + B % 2 ^ (j + 1)) % 2 ^ (j + 1)) / 2 ^ j =
      ((A % 2 ^ (j + 1) + B % 2 ^ (j + 1)) / 2 ^ j) % 2 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [h1, h2, h3, add_mod_two_pow_div]

private lemma mul_bit_nat (c q r : ℕ) (hc : c ≤ 1) :
    (if (c * q).testBit r then 1 else 0) = c * (if q.testBit r then 1 else 0) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp

private lemma carryStep_eq_add_div_of_lt {A B j : ℕ} (hA : A < 2 ^ j) (hB : B < 2 ^ j) :
    carryStep A B j = (A + B) / 2 ^ j := by
  rw [carryStep, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]

private lemma testBit_add_two_pow_mul (a b j : ℕ) :
    (a + 2 ^ (j + 1) * b).testBit j = a.testBit j := by
  rw [Bool.eq_iff_iff]
  have hbit : ∀ x : ℕ, x.testBit j = true ↔ (x / 2 ^ j) % 2 = 1 := fun x ↦ by
    have h := bit_nat_eq_div_mod x j
    split_ifs at h with hx <;> simp [hx, h]
  rw [hbit, hbit, pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
    Nat.add_mul_mod_self_left]

private lemma partialProductSum_testBit_lt {p q k j : ℕ} (hj : j < k) :
    (partialProductSum p q k).testBit j = (partialProductSum p q (k + 1)).testBit j := by
  rw [partialProductSum_succ, Nat.mul_assoc]
  have hpow : 2 ^ k = 2 ^ (j + 1) * 2 ^ (k - (j + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hsum : partialProductSum p q k + 2 ^ k * (q * if p.testBit k then 1 else 0) =
      partialProductSum p q k +
        2 ^ (j + 1) * (2 ^ (k - (j + 1)) * (q * if p.testBit k then 1 else 0)) := by
    rw [hpow]; ring
  rw [hsum, testBit_add_two_pow_mul]

/-- Internal helper `partialProductSum_testBit_lt_of_le` for the Appendix A equivalence proof. -/
lemma partialProductSum_testBit_lt_of_le {p q k k' j : ℕ} (hk : k ≤ k') (hj : j < k) :
    (partialProductSum p q k).testBit j = (partialProductSum p q k').testBit j := by
  induction k' with
  | zero => omega
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [ih (Nat.lt_succ_iff.mp hlt), partialProductSum_testBit_lt (by omega)]

/-- Internal helper `partialProductSum_mono` for the Appendix A equivalence proof. -/
lemma partialProductSum_mono {p q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    partialProductSum p q k₁ ≤ partialProductSum p q k₂ := by
  induction k₂ with
  | zero => simp [Nat.le_zero.mp hk]
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt))
        (by rw [partialProductSum_succ]; exact Nat.le_add_right _ _)

private lemma partialProductSum_one (p q : ℕ) :
    partialProductSum p q 1 = (if p.testBit 0 then 1 else 0) * q := by
  simp [partialProductSum_succ]

/-- Internal helper `partialProductSum_lt_two_pow_add` for the Appendix A equivalence proof. -/
lemma partialProductSum_lt_two_pow_add {p q k m : ℕ} (hq : q < 2 ^ m) :
    partialProductSum p q k < 2 ^ (k + m) := by
  rw [partialProductSum_eq_mul_mod, pow_add, Nat.mul_comm (2 ^ k)]
  have hp : p % 2 ^ k < 2 ^ k := Nat.mod_lt p (Nat.two_pow_pos k)
  have h1 : q * (p % 2 ^ k) ≤ (2 ^ m - 1) * 2 ^ k :=
    Nat.mul_le_mul (Nat.le_pred_of_lt hq) (Nat.le_of_lt hp)
  have h2 : (2 ^ m - 1) * 2 ^ k + 2 ^ k = 2 ^ m * 2 ^ k := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m))]
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

private lemma partialProductSum_div_add (p q k : ℕ) :
    partialProductSum p q (k + 1) / 2 ^ k =
      partialProductSum p q k / 2 ^ k + (if p.testBit k then 1 else 0) * q := by
  rw [partialProductSum_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.mul_comm q]

private lemma partialProductSum_testBit_add (p q k r : ℕ) :
    (partialProductSum p q k).testBit (k + r) = (partialProductSum p q k / 2 ^ k).testBit r := by
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

private lemma partialProductSum_testBit_self (p q k : ℕ) :
    (partialProductSum p q k).testBit k = (partialProductSum p q k / 2 ^ k).testBit 0 := by
  rw [Nat.testBit_div_two_pow, Nat.zero_add]

private lemma partialProductSum_succ_testBit_add (p q k r : ℕ) :
    (partialProductSum p q (k + 1)).testBit (k + r) =
      (partialProductSum p q (k + 1) / 2 ^ k).testBit r := by
  rw [Nat.testBit_div_two_pow, Nat.add_comm r k]

/-- Internal helper `carryAt` for the Appendix A equivalence proof. -/
def carryAt (p q k r : ℕ) : ℕ :=
  carryStep (partialProductSum p q k / 2 ^ k) ((if p.testBit k then 1 else 0) * q) (r + 1)

private lemma carryAt_le_one (p q k r : ℕ) : carryAt p q k r ≤ 1 :=
  carryStep_le_one _ _ _

private lemma carryAt_zero_of_testBit_false {p q k r : ℕ} (hp : p.testBit k = false) :
    carryAt p q k r = 0 := by
  simp only [carryAt, hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, carryStep, Nat.zero_mod,
    Nat.add_zero]
  exact Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos (r + 1)))

private lemma testBit_zero_of_odd {q : ℕ} (hq : Odd q) : q.testBit 0 = true := by
  rw [Nat.testBit_zero]; obtain ⟨k, rfl⟩ := hq; simp [Nat.add_mod]

private lemma carryAt_zero (p q k : ℕ) (hq : Odd q) :
    carryAt p q k 0 =
      ((if (partialProductSum p q k).testBit k then 1 else 0) +
        (if p.testBit k then 1 else 0)) / 2 := by
  rw [carryAt, carryStep_succ, carryStep_zero, Nat.zero_add,
    ← partialProductSum_testBit_self, mul_bit_nat _ q 0 (by split_ifs <;> omega),
    testBit_zero_of_odd hq]
  simp

private lemma bit_partialProductSum_self (p q k : ℕ) (hq : Odd q) :
    (if (partialProductSum p q (k + 1)).testBit k then 1 else 0) =
      ((if (partialProductSum p q k).testBit k then 1 else 0) +
        (if p.testBit k then 1 else 0)) % 2 := by
  rw [← Nat.add_zero k, partialProductSum_succ_testBit_add, Nat.add_zero, partialProductSum_div_add,
    bit_add_eq, carryStep_zero, Nat.zero_add, ← partialProductSum_testBit_self,
    mul_bit_nat _ q 0 (by split_ifs <;> omega), testBit_zero_of_odd hq]
  simp

private lemma carryAt_succ (p q k r : ℕ) :
    carryAt p q k (r + 1) =
      (carryAt p q k r + (if (partialProductSum p q k).testBit (k + (r + 1)) then 1 else 0) +
        (if p.testBit k then 1 else 0) * (if q.testBit (r + 1) then 1 else 0)) / 2 := by
  rw [carryAt, carryStep_succ, ← partialProductSum_testBit_add,
    mul_bit_nat _ q (r + 1) (by split_ifs <;> omega)]
  rfl

private lemma bit_partialProductSum_succ (p q k r : ℕ) :
    (if (partialProductSum p q (k + 1)).testBit (k + (r + 1)) then 1 else 0) =
      (carryAt p q k r + (if (partialProductSum p q k).testBit (k + (r + 1)) then 1 else 0) +
        (if p.testBit k then 1 else 0) * (if q.testBit (r + 1) then 1 else 0)) % 2 := by
  rw [partialProductSum_succ_testBit_add, partialProductSum_div_add, bit_add_eq,
    ← partialProductSum_testBit_add, mul_bit_nat _ q (r + 1) (by split_ifs <;> omega)]
  rfl

private lemma carryAt_eq_div_of_lt {p q k r : ℕ}
    (hp : partialProductSum p q k < 2 ^ (k + (r + 1)))
    (hq : (if p.testBit k then 1 else 0) * q < 2 ^ (r + 1)) :
    carryAt p q k r = partialProductSum p q (k + 1) / 2 ^ (k + (r + 1)) := by
  have hp' : partialProductSum p q k / 2 ^ k < 2 ^ (r + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, ← pow_add]; exact hp
  rw [carryAt, carryStep_eq_add_div_of_lt hp' hq, ← partialProductSum_div_add,
    Nat.div_div_eq_div_mul, ← pow_add]

/-- Internal helper `carryAt_eq_zero_iff_lt` for the Appendix A equivalence proof. -/
lemma carryAt_eq_zero_iff_lt {p q k r : ℕ}
    (hp : partialProductSum p q k < 2 ^ (k + (r + 1)))
    (hq : (if p.testBit k then 1 else 0) * q < 2 ^ (r + 1)) :
    carryAt p q k r = 0 ↔ partialProductSum p q (k + 1) < 2 ^ (k + (r + 1)) := by
  rw [carryAt_eq_div_of_lt hp hq, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

/-- Internal helper `ysSeq` for the Appendix A equivalence proof. -/
def ysSeq (q m : ℕ) (trackMax : Bool) : ℕ → ℕ
  | 0 => if q.testBit (m - 1) then 1 else 0
  | t + 1 =>
    let prev := ysSeq q m trackMax t
    let l := if q.testBit (m - 1 - (t + 1)) then 1 else 0
    if trackMax then max prev l else l

/-- Internal helper `ysSeq_le_one` for the Appendix A equivalence proof. -/
lemma ysSeq_le_one (q m : ℕ) (trackMax : Bool) (t : ℕ) : ysSeq q m trackMax t ≤ 1 := by
  induction t with
  | zero => dsimp [ysSeq]; split_ifs <;> omega
  | succ t ih => dsimp [ysSeq]; split_ifs <;> omega

/-- Internal helper `lt_two_pow_of_testBit_false` for the Appendix A equivalence proof. -/
lemma lt_two_pow_of_testBit_false {x k : ℕ} (hx : x < 2 ^ (k + 1))
    (hb : x.testBit k = false) : x < 2 ^ k := by
  have hmod : x = x % 2 ^ (k + 1) := (Nat.mod_eq_of_lt hx).symm
  rw [mod_two_pow_succ', hb] at hmod
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hmod
  rw [hmod]; exact Nat.mod_lt x (Nat.two_pow_pos k)

/-- Internal helper `ysSeq_true_zero_iff` for the Appendix A equivalence proof. -/
lemma ysSeq_true_zero_iff {q m t : ℕ} (hq : q < 2 ^ m) (ht : t < m) :
    ysSeq q m true t = 0 ↔ q < 2 ^ (m - 1 - t) := by
  induction t with
  | zero =>
    have hm : m - 1 + 1 = m := by omega
    dsimp [ysSeq]
    constructor
    · intro h
      have hb : q.testBit (m - 1) = false := by cases hqtb : q.testBit (m - 1) <;> simp_all
      exact lt_two_pow_of_testBit_false (hm ▸ hq) hb
    · intro h; simp [Nat.testBit_lt_two_pow h]
  | succ t ih =>
    have ih' := ih (by omega)
    dsimp only [ysSeq]
    simp only [↓reduceIte, Nat.max_eq_zero_iff]
    constructor
    · rintro ⟨hp, hl⟩
      have hq' : q < 2 ^ (m - 1 - t) := ih'.mp hp
      have hm : m - 1 - (t + 1) + 1 = m - 1 - t := by omega
      have hb : q.testBit (m - 1 - (t + 1)) = false := by
        cases hqtb : q.testBit (m - 1 - (t + 1)) <;> simp_all
      exact lt_two_pow_of_testBit_false (hm ▸ hq') hb
    · intro h
      have hlt : q < 2 ^ (m - 1 - t) :=
        lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
      exact ⟨ih'.mpr hlt, by simp [Nat.testBit_lt_two_pow h]⟩

/-- Internal helper `canonicalWires` for the Appendix A equivalence proof. -/
def canonicalWires (trackMax : Bool) (n : ℕ)
    (p : Fin (2 ^ (n - 1))) (q : Fin (2 ^ ((n + 1) / 2))) : GridWires n where
  vZ := fun _ ↦ boolToFin2 (p.1.testBit 0)
  vCol := fun kIdx r ↦
    encodeDim3 (if p.1.testBit (kIdx.1 + 1) then 1 else 0) (carryAt p.1 q.1 (kIdx.1 + 1) r.1)
  hWire := fun kIdx r ↦
    boolToFin2 ((partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + 1 + r.1))
  hTop := fun t ↦
    ⟨2 * ysSeq q.1 ((n + 1) / 2) trackMax t.1 +
        (if (partialProductSum p.1 q.1 (n - (n + 1) / 2 + t.1 + 1)).testBit (n - 1)
          then 1 else 0),
      by have := ysSeq_le_one q.1 ((n + 1) / 2) trackMax t.1; split_ifs <;> omega⟩
  dWire := fun _ r ↦ boolToFin2 (q.1.testBit (r.1 + 1))
  dTop := fun kIdx ↦
    ⟨2 * (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + (n + 1) / 2)
          then 1 else 0) +
        (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0),
      by split_ifs <;> omega⟩

private lemma val_boolToFin2 (b : Bool) : (boolToFin2 b).1 = if b then 1 else 0 := by
  cases b <;> rfl

private lemma fin2_eq_boolToFin2_iff (x : Fin 2) (b : Bool) :
    x = boolToFin2 b ↔ x.1 = if b then 1 else 0 := by
  cases b <;> fin_cases x <;> decide

private lemma add_mul_add_mod_two (a c b y : ℕ) (hc : c ≤ 1) (hcy : c = 0 → y = 0) :
    (a + c * ((b + y) % 2)) % 2 = (a + c * b + y) % 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp [hcy rfl]
  · simp [Nat.add_mod, Nat.add_assoc]

private lemma col0_of_ne_zero {n : ℕ} {hn : 5 ≤ n} {N : ℕ} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n} (trackMax : Bool)
    (h0 : col0Weight n hn N p q w ≠ 0) :
    N.testBit 0 = p.1.testBit 0 ∧ w.vZ = (canonicalWires trackMax n p q).vZ ∧
      w.hWire ⟨0, by omega⟩ = (canonicalWires trackMax n p q).hWire ⟨0, by omega⟩ ∧
      w.dTop ⟨0, by omega⟩ = (canonicalWires trackMax n p q).dTop ⟨0, by omega⟩ := by
  rw [col0Weight_def] at h0; dsimp only at h0
  have hz0 : tensorZ0 (boolToFin2 (p.1.testBit 0)) (boolToFin2 (N.testBit 0))
      (w.vZ ⟨0, by omega⟩) = 1 := by
    simpa [tensorZ0_def] using left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hzk : ∀ r : Fin ((n + 1) / 2 - 2),
      tensorZk (w.vZ ⟨r.1, by omega⟩) (boolToFin2 (q.1.testBit (r.1 + 1)))
        (w.hWire ⟨0, by omega⟩
          ⟨r.1, by dsimp only; rw [colRows_eq_m (by omega)]; omega⟩)
        (w.vZ ⟨r.1 + 1, by omega⟩) = 1 := fun r ↦ by
    have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
    simpa [tensorZk_def] using Finset.prod_ne_zero_iff.mp hprod r (Finset.mem_univ r)
  have hd_mod : (w.dTop ⟨0, by omega⟩).1 % 2 = (boolToFin2 (q.1.testBit ((n + 1) / 2 - 1))).1 := by
    have hne := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
    rwa [ite_one_zero_ne_zero_iff] at hne
  have hztop : tensorZTop (w.vZ ⟨(n + 1) / 2 - 2, by omega⟩)
      (w.hWire ⟨0, by omega⟩
        ⟨(n + 1) / 2 - 2, by dsimp only; rw [colRows_eq_m (by omega)]; omega⟩)
      (w.dTop ⟨0, by omega⟩) = 1 := by
    simpa [tensorZTop_def] using right_ne_zero_of_mul h0
  rw [tensorZ0_def, ite_one_zero_eq_one_iff] at hz0
  have hN0 : N.testBit 0 = p.1.testBit 0 := by
    have heq := congrArg fin2ToBool hz0.2
    simpa only [fin2ToBool_boolToFin2] using heq
  have hvZ_idx : ∀ (r : ℕ) (hr : r < (n + 1) / 2 - 1),
      w.vZ ⟨r, hr⟩ = boolToFin2 (p.1.testBit 0) := by
    intro r; induction r with
    | zero => intro _; exact hz0.1
    | succ r ih =>
      intro hr
      have hkr := hzk ⟨r, by omega⟩
      rw [tensorZk_def, ite_one_zero_eq_one_iff] at hkr; rw [hkr.1, ih (by omega)]
  have hpps1 : (partialProductSum p.1 q.1 1).testBit (0 + (n + 1) / 2) = false := by
    rw [Nat.zero_add, partialProductSum_one]
    have hle : (if p.1.testBit 0 then 1 else 0) * q.1 < 2 ^ ((n + 1) / 2) := by
      split_ifs
      · simp [q.isLt]
      · simp
    exact Nat.testBit_lt_two_pow hle
  have hd0 : w.dTop ⟨0, by omega⟩ = (canonicalWires trackMax n p q).dTop ⟨0, by omega⟩ := by
    rw [tensorZTop_def, ite_one_zero_eq_one_iff] at hztop
    apply Fin.ext; dsimp only [canonicalWires]
    rw [hpps1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    have hlt2 := hztop.1; rw [val_boolToFin2] at hd_mod; omega
  have hh0 : w.hWire ⟨0, by omega⟩ = (canonicalWires trackMax n p q).hWire ⟨0, by omega⟩ := by
    funext ⟨r, hr⟩; dsimp only [canonicalWires]
    have hr_bound : r < (n + 1) / 2 - 1 := by
      dsimp only at hr; rw [colRows_eq_m (by omega)] at hr; omega
    rw [fin2_eq_boolToFin2_iff, partialProductSum_one,
      mul_bit_nat _ q.1 (0 + 1 + r) (by split_ifs <;> omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hr_bound) with hrlt | hreq
    · have hkr := hzk ⟨r, hrlt⟩
      rw [tensorZk_def, ite_one_zero_eq_one_iff] at hkr
      rw [hkr.2, hvZ_idx r (by omega), val_boolToFin2, val_boolToFin2, Nat.add_comm 1 r]
    · have hreq' : r = (n + 1) / 2 - 2 := by omega
      subst hreq'
      rw [tensorZTop_def, ite_one_zero_eq_one_iff] at hztop
      rw [hztop.2, hvZ_idx _ (by omega), val_boolToFin2]
      have hd_val : (w.dTop ⟨0, by omega⟩).1 = if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0 := by
        have h1 := hztop.1; rw [val_boolToFin2] at hd_mod; omega
      rw [hd_val, show 0 + 1 + ((n + 1) / 2 - 2) = (n + 1) / 2 - 1 by omega]
  exact ⟨hN0, funext fun ⟨r, hr⟩ ↦ hvZ_idx r hr, hh0, hd0⟩

/-- Internal helper `col0Weight_canonical` for the Appendix A equivalence proof. -/
lemma col0Weight_canonical {n : ℕ} (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (trackMax : Bool) :
    col0Weight n hn N p q (canonicalWires trackMax n p q) =
      if N.testBit 0 = p.1.testBit 0 then 1 else 0 := by
  rw [col0Weight_def]; dsimp only [canonicalWires]
  have h1 : tensorZ0 (boolToFin2 (p.1.testBit 0)) (boolToFin2 (N.testBit 0))
      (boolToFin2 (p.1.testBit 0)) = if N.testBit 0 = p.1.testBit 0 then 1 else 0 := by
    rw [tensorZ0_def]; cases hp : p.1.testBit 0 <;> cases hN : N.testBit 0 <;> simp
  have h2 : (∏ r : Fin ((n + 1) / 2 - 2),
      tensorZk (boolToFin2 (p.1.testBit 0)) (boolToFin2 (q.1.testBit (r.1 + 1)))
        (boolToFin2 ((partialProductSum p.1 q.1 1).testBit (1 + r.1)))
        (boolToFin2 (p.1.testBit 0))) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [tensorZk_def, ite_one_zero_eq_one_iff]
    refine ⟨rfl, ?_⟩
    rw [val_boolToFin2, val_boolToFin2, val_boolToFin2, partialProductSum_one,
      mul_bit_nat _ q.1 (1 + r.1) (by split_ifs <;> omega), Nat.add_comm 1 r.1]
  have hbfalse : (partialProductSum p.1 q.1 1).testBit (0 + (n + 1) / 2) = false := by
    rw [Nat.zero_add, partialProductSum_one]
    have hle : (if p.1.testBit 0 then 1 else 0) * q.1 < 2 ^ ((n + 1) / 2) := by
      split_ifs
      · simp [q.isLt]
      · simp
    exact Nat.testBit_lt_two_pow hle
  have h3 : ((2 * (if (partialProductSum p.1 q.1 1).testBit (0 + (n + 1) / 2) then 1 else 0) +
      (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0)) % 2) =
      (boolToFin2 (q.1.testBit ((n + 1) / 2 - 1))).1 := by
    rw [hbfalse, val_boolToFin2]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    split_ifs <;> decide
  have h4 : tensorZTop (boolToFin2 (p.1.testBit 0))
      (boolToFin2 ((partialProductSum p.1 q.1 1).testBit (1 + ((n + 1) / 2 - 2))))
      ⟨2 * (if (partialProductSum p.1 q.1 1).testBit (0 + (n + 1) / 2) then 1 else 0) +
          (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0),
        by split_ifs <;> omega⟩ = 1 := by
    rw [tensorZTop_def, ite_one_zero_eq_one_iff, hbfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    refine ⟨by split_ifs <;> omega, ?_⟩
    rw [val_boolToFin2, val_boolToFin2, partialProductSum_one,
      mul_bit_nat _ q.1 _ (by split_ifs <;> omega),
      show 1 + ((n + 1) / 2 - 2) = (n + 1) / 2 - 1 by omega]
  rw [h1, h2, mul_one]; simp only [h3, ↓reduceIte, mul_one, h4]

/-- Internal positivity helper for `colRows n (kIdx.1 + 1) - 1`. -/
lemma zero_lt_colRows_sub_one {n : ℕ} (hn : 5 ≤ n) (kIdx : Fin (n - 2)) :
    0 < colRows n (kIdx.1 + 1) - 1 := by
  have := two_le_colRows hn (by omega : kIdx.1 + 1 ≤ n - 2); omega

/-- Internal helper `colTVal_eq_one_iff` for the Appendix A equivalence proof. -/
lemma colTVal_eq_one_iff {n : ℕ} {hn : 5 ≤ n} {N : ℕ} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n} (trackMax : Bool) (hq_odd : Odd q.1)
    (kIdx : Fin (n - 2))
    (hh0 : w.hWire ⟨kIdx.1, kIdx.isLt⟩ ⟨0, zero_lt_colRows_sub_one hn kIdx⟩ =
      (canonicalWires trackMax n p q).hWire ⟨kIdx.1, kIdx.isLt⟩
        ⟨0, zero_lt_colRows_sub_one hn kIdx⟩) :
    colTVal n hn N p w kIdx = 1 ↔
      N.testBit (kIdx.1 + 1) = (partialProductSum p.1 q.1 (kIdx.1 + 2)).testBit (kIdx.1 + 1) ∧
      w.vCol kIdx ⟨0, zero_lt_colRows_sub_one hn kIdx⟩ =
      (canonicalWires trackMax n p q).vCol kIdx ⟨0, zero_lt_colRows_sub_one hn kIdx⟩ := by
  rw [colTVal_def, tensorT_eq_one_iff, hh0]
  dsimp only [canonicalWires]
  simp only [Nat.add_zero, val_boolToFin2]
  rw [← bit_partialProductSum_self p.1 q.1 (kIdx.1 + 1) hq_odd,
    ← carryAt_zero p.1 q.1 (kIdx.1 + 1) hq_odd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hbN : N.testBit (kIdx.1 + 1) <;>
      cases hbp : (partialProductSum p.1 q.1 (kIdx.1 + 2)).testBit (kIdx.1 + 1) <;> simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1]

private lemma dWire_prev_idx {n : ℕ} {kIdx : Fin (n - 2)} (hk0 : kIdx.1 ≠ 0)
    {r : ℕ} (hr : r < colRows n (kIdx.1 + 1) - 2) :
    r < colRows n (kIdx.1 - 1 + 1) - 2 := by
  have hk1 : 1 ≤ kIdx.1 + 1 := by omega
  have hp := colRows_le_prev hk1 (n := n)
  rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega]; omega

private lemma colSFactor_eq_one_iff {n : ℕ} {hn : 5 ≤ n} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n} (trackMax : Bool)
    (kIdx : Fin (n - 2)) (rIdx : Fin (colRows n (kIdx.1 + 1) - 2))
    (hh_in : w.hWire kIdx
        ⟨rIdx.1 + 1, by
          have hlt := rIdx.isLt; change rIdx.1 + 1 < colRows n (kIdx.1 + 1) - 1; omega⟩ =
      (canonicalWires trackMax n p q).hWire kIdx
        ⟨rIdx.1 + 1, by
          have hlt := rIdx.isLt; change rIdx.1 + 1 < colRows n (kIdx.1 + 1) - 1; omega⟩)
    (hv_in : w.vCol kIdx ⟨rIdx.1, by have hlt := rIdx.isLt; omega⟩ =
      (canonicalWires trackMax n p q).vCol kIdx ⟨rIdx.1, by have hlt := rIdx.isLt; omega⟩)
    (hq_in : (if hk0 : kIdx.1 = 0 then boolToFin2 (q.1.testBit (rIdx.1 + 1))
        else w.dWire ⟨kIdx.1 - 1, by
            have := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt; omega⟩
          ⟨rIdx.1, by
            dsimp only
            rw [show (⟨kIdx.1 - 1, by
              have := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt; omega⟩ : Fin (n - 3)).1 + 1 =
              kIdx.1 - 1 + 1 from rfl]
            exact dWire_prev_idx hk0 rIdx.isLt⟩) = boolToFin2 (q.1.testBit (rIdx.1 + 1))) :
    colSFactor n hn q w kIdx rIdx = 1 ↔
      w.hWire ⟨kIdx.1 + 1, lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt⟩
          ⟨rIdx.1, by
            dsimp only
            rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega]
            exact lt_colRows_succ_sub_one hn rIdx.isLt⟩ =
        (canonicalWires trackMax n p q).hWire
          ⟨kIdx.1 + 1, lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt⟩
          ⟨rIdx.1, by
            dsimp only
            rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega]
            exact lt_colRows_succ_sub_one hn rIdx.isLt⟩ ∧
      w.vCol kIdx ⟨rIdx.1 + 1, by have hlt := rIdx.isLt; omega⟩ =
        (canonicalWires trackMax n p q).vCol kIdx ⟨rIdx.1 + 1, by have hlt := rIdx.isLt; omega⟩ ∧
      w.dWire ⟨kIdx.1, by have := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt; omega⟩
          ⟨rIdx.1, rIdx.isLt⟩ =
        (canonicalWires trackMax n p q).dWire
          ⟨kIdx.1, by have := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt; omega⟩
          ⟨rIdx.1, rIdx.isLt⟩ := by
  rw [colSFactor_def, tensorS_eq_one_iff]
  dsimp only
  rw [hh_in, hv_in, hq_in]
  dsimp only [canonicalWires]
  have hdec : decodeDim3 (encodeDim3 (if p.1.testBit (kIdx.1 + 1) then 1 else 0)
      (carryAt p.1 q.1 (kIdx.1 + 1) rIdx.1)) =
      (if p.1.testBit (kIdx.1 + 1) then 1 else 0, carryAt p.1 q.1 (kIdx.1 + 1) rIdx.1) :=
    decodeDim3_encodeDim3 (by split_ifs <;> omega) (carryAt_le_one _ _ _ _)
      (fun hp0 ↦ carryAt_zero_of_testBit_false
        (by cases hb : p.1.testBit (kIdx.1 + 1) <;> simp_all))
  rw [hdec, val_boolToFin2, val_boolToFin2]
  have hcomm : (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + 1 + (rIdx.1 + 1))
      then 1 else 0) +
      (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
        (if q.1.testBit (rIdx.1 + 1) then 1 else 0) + carryAt p.1 q.1 (kIdx.1 + 1) rIdx.1 =
      carryAt p.1 q.1 (kIdx.1 + 1) rIdx.1 +
        (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + 1 + (rIdx.1 + 1))
          then 1 else 0) +
        (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
          (if q.1.testBit (rIdx.1 + 1) then 1 else 0) := by omega
  rw [hcomm, ← carryAt_succ, ← bit_partialProductSum_succ,
    show kIdx.1 + 1 + 1 + rIdx.1 = kIdx.1 + 1 + (rIdx.1 + 1) by omega,
    ← fin2_eq_boolToFin2_iff]

private lemma decode_vCol_canonical (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - 2))
    (r : Fin (colRows n (kIdx.1 + 1) - 1)) :
    decodeDim3 ((canonicalWires trackMax n p q).vCol kIdx r) =
      (if p.1.testBit (kIdx.1 + 1) then 1 else 0, carryAt p.1 q.1 (kIdx.1 + 1) r.1) :=
  decodeDim3_encodeDim3 (by split_ifs <;> omega) (carryAt_le_one _ _ _ _)
    (fun hp0 ↦ carryAt_zero_of_testBit_false
      (by cases hb : p.1.testBit (kIdx.1 + 1) <;> simp_all))

private lemma dTop_div_canonical (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - (n + 1) / 2)) :
    ((canonicalWires trackMax n p q).dTop kIdx).1 / 2 =
      if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + (n + 1) / 2)
        then 1 else 0 := by
  dsimp only [canonicalWires]; split_ifs <;> omega

private lemma dTop_mod_canonical (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - (n + 1) / 2)) :
    ((canonicalWires trackMax n p q).dTop kIdx).1 % 2 =
      if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0 := by
  dsimp only [canonicalWires]; split_ifs <;> omega

private lemma hTop_div_canonical (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (t : Fin (n - 2 - (n - (n + 1) / 2))) :
    ((canonicalWires trackMax n p q).hTop t).1 / 2 =
      ysSeq q.1 ((n + 1) / 2) trackMax t.1 := by
  dsimp only [canonicalWires]
  have := ysSeq_le_one q.1 ((n + 1) / 2) trackMax t.1
  split_ifs <;> omega

private lemma hTop_mod_canonical (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (t : Fin (n - 2 - (n - (n + 1) / 2))) :
    ((canonicalWires trackMax n p q).hTop t).1 % 2 =
      if (partialProductSum p.1 q.1 (n - (n + 1) / 2 + t.1 + 1)).testBit (n - 1)
        then 1 else 0 := by
  dsimp only [canonicalWires]
  have := ysSeq_le_one q.1 ((n + 1) / 2) trackMax t.1
  split_ifs <;> omega

/-- Internal helper `colK_eq_one_iff` for the Appendix A equivalence proof. -/
lemma colK_eq_one_iff {n : ℕ} {hn : 5 ≤ n} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n} (trackMax : Bool)
    (kIdx : Fin (n - 2)) (hk1 : kIdx.1 + 1 < n - (n + 1) / 2)
    (hv_in : w.vCol kIdx
        ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩ =
      (canonicalWires trackMax n p q).vCol kIdx
        ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
    (hd_in : w.dTop ⟨kIdx.1, by omega⟩ =
      (canonicalWires trackMax n p q).dTop ⟨kIdx.1, by omega⟩) :
    tensorK (w.vCol kIdx ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
        (w.dTop ⟨kIdx.1, by omega⟩)
        (w.hWire ⟨kIdx.1 + 1, by omega⟩
          ⟨(n + 1) / 2 - 2, by
            dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega,
              colRows_eq_m (by omega)]; omega⟩)
        (w.dTop ⟨kIdx.1 + 1, hk1⟩) = 1 ↔
      w.hWire ⟨kIdx.1 + 1, by omega⟩
          ⟨(n + 1) / 2 - 2, by
            dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega,
              colRows_eq_m (by omega)]; omega⟩ =
        (canonicalWires trackMax n p q).hWire ⟨kIdx.1 + 1, by omega⟩
          ⟨(n + 1) / 2 - 2, by
            dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega,
              colRows_eq_m (by omega)]; omega⟩ ∧
      w.dTop ⟨kIdx.1 + 1, hk1⟩ = (canonicalWires trackMax n p q).dTop ⟨kIdx.1 + 1, hk1⟩ := by
  rw [tensorK_eq_one_iff, hv_in, hd_in, decode_vCol_canonical,
    dTop_div_canonical, dTop_mod_canonical]
  dsimp only [canonicalWires]
  have hc := carryAt_succ p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2)
  have hb := bit_partialProductSum_succ p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2)
  rw [show (n + 1) / 2 - 2 + 1 = (n + 1) / 2 - 1 by omega,
    show kIdx.1 + 1 + ((n + 1) / 2 - 1) = kIdx.1 + (n + 1) / 2 by omega] at hc hb
  rw [show (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + (n + 1) / 2)
        then 1 else 0) +
      (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
        (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0) +
      carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2) =
      carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2) +
        (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + (n + 1) / 2)
          then 1 else 0) +
        (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
          (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0) by omega,
    ← hc, ← hb]
  have hlt_k : partialProductSum p.1 q.1 (kIdx.1 + 1) < 2 ^ (kIdx.1 + 1 + ((n + 1) / 2)) :=
    partialProductSum_lt_two_pow_add q.isLt
  have hlt_b : (if p.1.testBit (kIdx.1 + 1) then 1 else 0) * q.1 < 2 ^ ((n + 1) / 2) := by
    split_ifs <;> [simp [q.isLt]; simp]
  have hlt_k1 : partialProductSum p.1 q.1 (kIdx.1 + 2) < 2 ^ (kIdx.1 + 1 + (n + 1) / 2 + 1) := by
    rw [show kIdx.1 + 1 + (n + 1) / 2 + 1 = (kIdx.1 + 2) + (n + 1) / 2 by omega]
    exact partialProductSum_lt_two_pow_add q.isLt
  have hcarry_bit : carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 1) =
      if (partialProductSum p.1 q.1 (kIdx.1 + 2)).testBit (kIdx.1 + 1 + (n + 1) / 2)
        then 1 else 0 := by
    have hlt_k' : partialProductSum p.1 q.1 (kIdx.1 + 1) <
        2 ^ (kIdx.1 + 1 + ((n + 1) / 2 - 1 + 1)) := by
      rwa [show (n + 1) / 2 - 1 + 1 = (n + 1) / 2 by omega]
    have hlt_b' : (if p.1.testBit (kIdx.1 + 1) then 1 else 0) * q.1 <
        2 ^ ((n + 1) / 2 - 1 + 1) := by
      rwa [show (n + 1) / 2 - 1 + 1 = (n + 1) / 2 by omega]
    rw [carryAt_eq_div_of_lt hlt_k' hlt_b',
      show kIdx.1 + 1 + ((n + 1) / 2 - 1 + 1) = kIdx.1 + 1 + (n + 1) / 2 by omega,
      show kIdx.1 + 1 + 1 = kIdx.1 + 2 by omega, bit_nat_eq_div_mod]
    have hlt2 : partialProductSum p.1 q.1 (kIdx.1 + 2) / 2 ^ (kIdx.1 + 1 + (n + 1) / 2) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← pow_succ]; exact hlt_k1
    exact (Nat.mod_eq_of_lt hlt2).symm
  rw [hcarry_bit, ← val_boolToFin2]
  have hidx_k : kIdx.1 + 1 + 1 = kIdx.1 + 2 := by omega
  have hidx_r : kIdx.1 + 1 + 1 + ((n + 1) / 2 - 2) = kIdx.1 + (n + 1) / 2 := by omega
  simp only [hidx_k, hidx_r]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Fin.ext (by rw [h1]), Fin.ext h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, congrArg Fin.val h2⟩
    have h1' := congrArg Fin.val h1
    simpa [val_boolToFin2] using h1'

/-- Internal helper `colSSat_eq_one_iff` for the Appendix A equivalence proof. -/
lemma colSSat_eq_one_iff {n : ℕ} {hn : 5 ≤ n} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n} (trackMax : Bool)
    (kIdx : Fin (n - 2)) (hk2 : kIdx.1 + 1 = n - (n + 1) / 2)
    (hv : w.vCol kIdx ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩ =
      (canonicalWires trackMax n p q).vCol kIdx
        ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
    (hd : w.dTop ⟨kIdx.1, by omega⟩ = (canonicalWires trackMax n p q).dTop ⟨kIdx.1, by omega⟩)
    (mu : Fin 4) :
    tensorSSat (w.vCol kIdx ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
        (w.dTop ⟨kIdx.1, by omega⟩) mu = 1 ↔
      carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 1) = 0 ∧
        mu = (canonicalWires trackMax n p q).hTop ⟨0, by omega⟩ := by
  rw [tensorSSat_eq_one_iff, hv, hd, decode_vCol_canonical, dTop_div_canonical, dTop_mod_canonical]
  dsimp only
  have hc := carryAt_succ p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2)
  have hb := bit_partialProductSum_succ p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2)
  rw [show (n + 1) / 2 - 2 + 1 = (n + 1) / 2 - 1 by omega,
    show kIdx.1 + 1 + ((n + 1) / 2 - 1) = kIdx.1 + (n + 1) / 2 by omega] at hc hb
  rw [show (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + (n + 1) / 2)
        then 1 else 0) +
      (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
        (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0) +
      carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2) =
      carryAt p.1 q.1 (kIdx.1 + 1) ((n + 1) / 2 - 2) +
        (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (kIdx.1 + (n + 1) / 2)
          then 1 else 0) +
        (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
          (if q.1.testBit ((n + 1) / 2 - 1) then 1 else 0) by omega,
    ← hc, ← hb, Fin.ext_iff]
  simp only [canonicalWires, ysSeq, Nat.add_zero,
    show n - (n + 1) / 2 + 1 = kIdx.1 + 1 + 1 by omega,
    show kIdx.1 + (n + 1) / 2 = n - 1 by omega]

/-- Internal helper `colRPost_eq_one_iff` for the Appendix A equivalence proof. -/
lemma colRPost_eq_one_iff {n : ℕ} {hn : 5 ≤ n} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n}
    (kIdx : Fin (n - 2)) (hgt : n - (n + 1) / 2 < kIdx.1 + 1) (hk3 : kIdx.1 + 1 < n - 2)
    (hh : w.hTop ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩ =
      (canonicalWires true n p q).hTop ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩)
    (hv : w.vCol kIdx ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩ =
      (canonicalWires true n p q).vCol kIdx
        ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩)
    (hd : w.dWire ⟨kIdx.1 - 1, by omega⟩
        ⟨colRows n (kIdx.1 + 1) - 2, by
          dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega,
            colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩ =
      (canonicalWires true n p q).dWire ⟨kIdx.1 - 1, by omega⟩
        ⟨colRows n (kIdx.1 + 1) - 2, by
          dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega,
            colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩)
    (mu : Fin 4) :
    tensorRPost (w.hTop ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩)
        (w.vCol kIdx ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩)
        (w.dWire ⟨kIdx.1 - 1, by omega⟩
          ⟨colRows n (kIdx.1 + 1) - 2, by
            dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega,
              colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩) mu = 1 ↔
      (ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2)) = 1 →
        p.1.testBit (kIdx.1 + 1) = false) ∧
      carryAt p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 1) = 0 ∧
      mu = (canonicalWires true n p q).hTop
        ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩ := by
  rw [tensorRPost_eq_one_iff, hh, hv, hd, decode_vCol_canonical,
    hTop_div_canonical, hTop_mod_canonical]
  dsimp only [canonicalWires]
  have hcr : colRows n (kIdx.1 + 1) - 2 = n - (kIdx.1 + 1) - 2 := by rw [colRows_eq_sub (by omega)]
  have hc := carryAt_succ p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 2)
  have hb := bit_partialProductSum_succ p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 2)
  rw [show n - (kIdx.1 + 1) - 2 + 1 = n - (kIdx.1 + 1) - 1 by omega,
    show kIdx.1 + 1 + (n - (kIdx.1 + 1) - 1) = n - 1 by omega] at hc hb
  rw [val_boolToFin2, hcr, show n - (kIdx.1 + 1) - 2 + 1 = n - (kIdx.1 + 1) - 1 by omega,
    show n - (n + 1) / 2 + (kIdx.1 - (n - (n + 1) / 2)) + 1 = kIdx.1 + 1 by omega,
    show (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (n - 1) then 1 else 0) +
      (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
        (if q.1.testBit (n - (kIdx.1 + 1) - 1) then 1 else 0) +
      carryAt p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 2) =
      carryAt p.1 q.1 (kIdx.1 + 1) (n - (kIdx.1 + 1) - 2) +
        (if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (n - 1) then 1 else 0) +
        (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
          (if q.1.testBit (n - (kIdx.1 + 1) - 1) then 1 else 0) by omega,
    ← hc, ← hb, Fin.ext_iff]
  dsimp only
  have hys_step : ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2) + 1) =
      max (ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2)))
        (if q.1.testBit (n - (kIdx.1 + 1) - 1) then 1 else 0) := by
    dsimp only [ysSeq]
    simp only [↓reduceIte, show (n + 1) / 2 - 1 - (kIdx.1 - (n - (n + 1) / 2) + 1) =
      n - (kIdx.1 + 1) - 1 by omega]
  have hys_idx : ysSeq q.1 ((n + 1) / 2) true (kIdx.1 + 1 - (n - (n + 1) / 2)) =
      max (ysSeq q.1 ((n + 1) / 2) true (kIdx.1 - (n - (n + 1) / 2)))
        (if q.1.testBit (n - (kIdx.1 + 1) - 1) then 1 else 0) := by
    rw [show kIdx.1 + 1 - (n - (n + 1) / 2) = kIdx.1 - (n - (n + 1) / 2) + 1 by omega]
    exact hys_step
  have hbit_idx : n - (n + 1) / 2 + (kIdx.1 + 1 - (n - (n + 1) / 2)) + 1 = kIdx.1 + 1 + 1 := by
    omega
  rw [← hys_idx, hbit_idx]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun hys ↦ ?_, h2, h3⟩
    have h1' := h1 hys
    by_cases hpb : p.1.testBit (kIdx.1 + 1) = true
    · simp only [hpb, ↓reduceIte] at h1'; omega
    · exact Bool.eq_false_iff.mpr hpb
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun hys ↦ ?_, h2, h3⟩
    rw [h1 hys]; rfl

/-- Internal helper `colFFinal_eq_one_iff` for the Appendix A equivalence proof. -/
lemma colFFinal_eq_one_iff {n : ℕ} {hn : 5 ≤ n} {p : Fin (2 ^ (n - 1))}
    {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n} (trackMax : Bool)
    (kIdx : Fin (n - 2)) (hk_last : kIdx.1 + 1 = n - 2)
    (hh : w.hTop ⟨n - 3 - (n - (n + 1) / 2), by omega⟩ =
      (canonicalWires trackMax n p q).hTop ⟨n - 3 - (n - (n + 1) / 2), by omega⟩)
    (hv : w.vCol kIdx ⟨0, by rw [colRows_eq_sub (by omega)]; omega⟩ =
      (canonicalWires trackMax n p q).vCol kIdx ⟨0, by rw [colRows_eq_sub (by omega)]; omega⟩)
    (hd : w.dWire ⟨n - 4, by omega⟩
        ⟨0, by dsimp only; rw [show n - 4 + 1 = n - 3 by omega, colRows_eq_sub (by omega)]; omega⟩ =
      (canonicalWires trackMax n p q).dWire ⟨n - 4, by omega⟩
        ⟨0, by dsimp only; rw [show n - 4 + 1 = n - 3 by omega,
          colRows_eq_sub (by omega)]; omega⟩) :
    tensorFFinal (w.hTop ⟨n - 3 - (n - (n + 1) / 2), by omega⟩)
        (w.vCol kIdx ⟨0, by rw [colRows_eq_sub (by omega)]; omega⟩)
        (w.dWire ⟨n - 4, by omega⟩
          ⟨0, by dsimp only; rw [show n - 4 + 1 = n - 3 by omega,
            colRows_eq_sub (by omega)]; omega⟩) = 1 ↔
      (ysSeq q.1 ((n + 1) / 2) trackMax (n - 3 - (n - (n + 1) / 2)) = 1 →
        p.1.testBit (n - 2) = false) ∧
      carryAt p.1 q.1 (n - 2) 1 = 0 ∧
      (partialProductSum p.1 q.1 (n - 1)).testBit (n - 1) = true := by
  rw [tensorFFinal_eq_one_iff, hh, hv, hd, decode_vCol_canonical,
    hTop_div_canonical, hTop_mod_canonical]
  dsimp only [canonicalWires]
  have hkeq : kIdx.1 + 1 = n - 2 := hk_last
  have hc := carryAt_succ p.1 q.1 (n - 2) 0
  have hb := bit_partialProductSum_succ p.1 q.1 (n - 2) 0
  rw [Nat.zero_add, show n - 2 + 1 = n - 1 by omega] at hc hb
  rw [val_boolToFin2, Nat.zero_add, hkeq,
    show n - (n + 1) / 2 + (n - 3 - (n - (n + 1) / 2)) + 1 = n - 2 by omega]
  set S := carryAt p.1 q.1 (n - 2) 0 +
    (if (partialProductSum p.1 q.1 (n - 2)).testBit (n - 1) then 1 else 0) +
    (if p.1.testBit (n - 2) then 1 else 0) * (if q.1.testBit 1 then 1 else 0)
  have hS : (if (partialProductSum p.1 q.1 (n - 2)).testBit (n - 1) then 1 else 0) +
      (if p.1.testBit (n - 2) then 1 else 0) * (if q.1.testBit 1 then 1 else 0) +
      carryAt p.1 q.1 (n - 2) 0 = S := by omega
  rw [hS]
  have hS_iff : S = 1 ↔ carryAt p.1 q.1 (n - 2) 1 = 0 ∧
      (partialProductSum p.1 q.1 (n - 1)).testBit (n - 1) = true := by
    have hdm : S = 2 * carryAt p.1 q.1 (n - 2) 1 +
        if (partialProductSum p.1 q.1 (n - 1)).testBit (n - 1) then 1 else 0 := by
      have h0 := (Nat.div_add_mod S 2).symm
      rw [← hc, ← hb] at h0
      exact h0
    have hc1 := carryAt_le_one p.1 q.1 (n - 2) 1
    constructor
    · intro h1
      rw [h1] at hdm
      cases htb : (partialProductSum p.1 q.1 (n - 1)).testBit (n - 1)
      · rw [htb] at hdm; change 1 = 2 * carryAt p.1 q.1 (n - 2) 1 + 0 at hdm; omega
      · rw [htb] at hdm; change 1 = 2 * carryAt p.1 q.1 (n - 2) 1 + 1 at hdm; exact ⟨by omega, rfl⟩
    · rintro ⟨hc0, htb⟩
      simp only [hc0, htb, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hdm
      exact hdm
  rw [hS_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun hys ↦ ?_, h2, h3⟩
    have h1' := h1 hys
    by_cases hpb : p.1.testBit (n - 2) = true
    · simp only [hpb, ↓reduceIte] at h1'; omega
    · exact Bool.eq_false_iff.mpr hpb
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun hys ↦ ?_, h2, h3⟩
    rw [h1 hys]; rfl

private lemma col_step_of_ne_zero {rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ}
    {fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ} {n : ℕ} {hn : 5 ≤ n} {N : ℕ}
    {p : Fin (2 ^ (n - 1))} {q : Fin (2 ^ ((n + 1) / 2))} {w : GridWires n}
    (trackMax : Bool) (hq_odd : Odd q.1)
    (hr_det : ∀ i j l mu, rPost i j l mu ≠ 0 →
      mu.1 = 2 * (if trackMax then max (i.1 / 2) l.1 else l.1) +
        (i.1 % 2 + ((j.1 + 1) / 2) * ((l.1 + (j.1 - (j.1 + 1) / 2)) % 2)) % 2)
    (kIdx : Fin (n - 2))
    (hk_ne : colWeight tensorSSat rPost fFinal n hn N p q w kIdx ≠ 0)
    (hh_in : w.hWire ⟨kIdx.1, kIdx.isLt⟩ =
      (canonicalWires trackMax n p q).hWire ⟨kIdx.1, kIdx.isLt⟩)
    (hdTop_in : ∀ hk : kIdx.1 < n - (n + 1) / 2, kIdx.1 + 1 ≤ n - (n + 1) / 2 →
      w.dTop ⟨kIdx.1, hk⟩ = (canonicalWires trackMax n p q).dTop ⟨kIdx.1, hk⟩)
    (hdWire_in : ∀ _hk0 : 0 < kIdx.1, ∀ hk3 : kIdx.1 - 1 < n - 3,
      w.dWire ⟨kIdx.1 - 1, hk3⟩ = (canonicalWires trackMax n p q).dWire ⟨kIdx.1 - 1, hk3⟩)
    (hhTop_in : ∀ _hgt : n - (n + 1) / 2 < kIdx.1 + 1,
      ∀ ht : kIdx.1 - (n - (n + 1) / 2) < n - 2 - (n - (n + 1) / 2),
      w.hTop ⟨kIdx.1 - (n - (n + 1) / 2), ht⟩ =
        (canonicalWires trackMax n p q).hTop ⟨kIdx.1 - (n - (n + 1) / 2), ht⟩) :
    N.testBit (kIdx.1 + 1) = (partialProductSum p.1 q.1 (kIdx.1 + 2)).testBit (kIdx.1 + 1) ∧
      w.vCol kIdx = (canonicalWires trackMax n p q).vCol kIdx ∧
      (∀ hk_lt : kIdx.1 + 1 < n - 2,
        w.hWire ⟨kIdx.1 + 1, hk_lt⟩ = (canonicalWires trackMax n p q).hWire ⟨kIdx.1 + 1, hk_lt⟩) ∧
      (∀ hk3 : kIdx.1 < n - 3,
        w.dWire ⟨kIdx.1, hk3⟩ = (canonicalWires trackMax n p q).dWire ⟨kIdx.1, hk3⟩) ∧
      (∀ hk1 : kIdx.1 + 1 < n - (n + 1) / 2,
        w.dTop ⟨kIdx.1 + 1, hk1⟩ = (canonicalWires trackMax n p q).dTop ⟨kIdx.1 + 1, hk1⟩) ∧
      (∀ hge : n - (n + 1) / 2 ≤ kIdx.1 + 1, ∀ hk_lt : kIdx.1 + 1 < n - 2,
        w.hTop ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩ =
          (canonicalWires trackMax n p q).hTop
            ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩) := by
  have ht_ne : colTVal n hn N p w kIdx ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hk_ne)
  have hs_ne : colSProd n hn q w kIdx ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hk_ne)
  have htop_ne : colTopVal tensorSSat rPost fFinal n hn w kIdx ≠ 0 := right_ne_zero_of_mul hk_ne
  have ht1 : colTVal n hn N p w kIdx = 1 := by
    rw [colTVal_def] at ht_ne ⊢; simpa [tensorT_def] using ht_ne
  obtain ⟨hNk, hv0⟩ := (colTVal_eq_one_iff trackMax hq_odd kIdx (congrFun hh_in _)).mp ht1
  have hs1 : ∀ rIdx : Fin (colRows n (kIdx.1 + 1) - 2), colSFactor n hn q w kIdx rIdx = 1 :=
    fun rIdx ↦ by
      have h := Finset.prod_ne_zero_iff.mp hs_ne rIdx (Finset.mem_univ rIdx)
      rw [colSFactor_def] at h ⊢; simpa [tensorS_def] using h
  have hq_helper : ∀ (r : ℕ) (hr : r < colRows n (kIdx.1 + 1) - 2),
      (if hk0 : kIdx.1 = 0 then boolToFin2 (q.1.testBit (r + 1))
       else w.dWire ⟨kIdx.1 - 1, by have := lt_sub_two_of_lt_colRows_sub_two hn hr; omega⟩
         ⟨r, by
           have := lt_sub_two_of_lt_colRows_sub_two hn hr
           exact dWire_prev_idx hk0 hr⟩) =
        boolToFin2 (q.1.testBit (r + 1)) := fun r hr ↦ by
    split_ifs with hk0
    · rfl
    · rw [hdWire_in (by omega) (by have := lt_sub_two_of_lt_colRows_sub_two hn hr; omega)]; rfl
  have hs_all : ∀ (r : ℕ) (hr : r < colRows n (kIdx.1 + 1) - 1),
      w.vCol kIdx ⟨r, hr⟩ = (canonicalWires trackMax n p q).vCol kIdx ⟨r, hr⟩ := by
    intro r; induction r with
    | zero => intro _; exact hv0
    | succ r ih =>
      intro hr; have hr2 : r < colRows n (kIdx.1 + 1) - 2 := by omega
      exact ((colSFactor_eq_one_iff trackMax kIdx ⟨r, hr2⟩ (congrFun hh_in _)
        (ih (by omega)) (hq_helper r hr2)).mp (hs1 ⟨r, hr2⟩)).2.1
  have hv_all : w.vCol kIdx = (canonicalWires trackMax n p q).vCol kIdx :=
    funext fun ⟨r, hr⟩ ↦ hs_all r hr
  have hdW_all : ∀ hk3 : kIdx.1 < n - 3,
      w.dWire ⟨kIdx.1, hk3⟩ = (canonicalWires trackMax n p q).dWire ⟨kIdx.1, hk3⟩ := by
    intro hk3; funext ⟨r, hr⟩
    have hr' : r < colRows n (kIdx.1 + 1) - 2 := hr
    exact ((colSFactor_eq_one_iff trackMax kIdx ⟨r, hr'⟩ (congrFun hh_in _)
      (hs_all r (by omega)) (hq_helper r hr')).mp (hs1 ⟨r, hr'⟩)).2.2
  have hh_s : ∀ hk_lt : kIdx.1 + 1 < n - 2, ∀ (r : ℕ) (hr : r < colRows n (kIdx.1 + 1) - 2),
      w.hWire ⟨kIdx.1 + 1, hk_lt⟩ ⟨r, lt_colRows_succ_sub_one hn hr⟩ =
        (canonicalWires trackMax n p q).hWire ⟨kIdx.1 + 1, hk_lt⟩
          ⟨r, lt_colRows_succ_sub_one hn hr⟩ := by
    intro hk_lt r hr
    exact ((colSFactor_eq_one_iff trackMax kIdx ⟨r, hr⟩ (congrFun hh_in _)
      (hs_all r (by omega)) (hq_helper r hr)).mp (hs1 ⟨r, hr⟩)).1
  have hdTop_out : ∀ hk1 : kIdx.1 + 1 < n - (n + 1) / 2,
      w.dTop ⟨kIdx.1 + 1, hk1⟩ = (canonicalWires trackMax n p q).dTop ⟨kIdx.1 + 1, hk1⟩ := by
    intro hk1; rw [colTopVal_def] at htop_ne; dsimp only at htop_ne
    simp only [hk1, ↓reduceDIte] at htop_ne
    have htk : tensorK (w.vCol kIdx ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
        (w.dTop ⟨kIdx.1, by omega⟩)
        (w.hWire ⟨kIdx.1 + 1, by omega⟩
          ⟨(n + 1) / 2 - 2, by
            dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega,
              colRows_eq_m (by omega)]; omega⟩)
        (w.dTop ⟨kIdx.1 + 1, hk1⟩) = 1 := by
      rw [tensorK_def] at htop_ne ⊢; rw [ite_one_zero_eq_one_iff]
      exact (ite_one_zero_ne_zero_iff _).mp htop_ne
    exact ((@colK_eq_one_iff n hn p q w trackMax kIdx hk1 (congrFun hv_all _)
      (hdTop_in (by omega) (by omega))).mp htk).2
  have hh_out : ∀ hk_lt : kIdx.1 + 1 < n - 2,
      w.hWire ⟨kIdx.1 + 1, hk_lt⟩ = (canonicalWires trackMax n p q).hWire ⟨kIdx.1 + 1, hk_lt⟩ := by
    intro hk_lt; funext ⟨r, hr⟩
    by_cases hk1 : kIdx.1 + 1 < n - (n + 1) / 2
    · have hr' : r < (n + 1) / 2 - 1 := by
        dsimp only at hr; rw [colRows_eq_m (by omega)] at hr; omega
      rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hr') with hr2 | hreq
      · exact hh_s hk_lt r (by rw [colRows_eq_m (by omega)]; omega)
      · have hreq' : r = (n + 1) / 2 - 2 := by omega
        subst hreq'; rw [colTopVal_def] at htop_ne; dsimp only at htop_ne
        simp only [hk1, ↓reduceDIte] at htop_ne
        have htk : tensorK (w.vCol kIdx ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
            (w.dTop ⟨kIdx.1, by omega⟩)
            (w.hWire ⟨kIdx.1 + 1, by omega⟩
              ⟨(n + 1) / 2 - 2, by
                dsimp only; rw [show kIdx.1 + 1 + 1 = (kIdx.1 + 1) + 1 by omega,
                  colRows_eq_m (by omega)]; omega⟩)
            (w.dTop ⟨kIdx.1 + 1, hk1⟩) = 1 := by
          rw [tensorK_def] at htop_ne ⊢; rw [ite_one_zero_eq_one_iff]
          exact (ite_one_zero_ne_zero_iff _).mp htop_ne
        exact ((@colK_eq_one_iff n hn p q w trackMax kIdx hk1 (congrFun hv_all _)
          (hdTop_in (by omega) (by omega))).mp htk).1
    · have hr_lt : r < colRows n (kIdx.1 + 1 + 1) - 1 := hr
      have hr2 : r < colRows n (kIdx.1 + 1) - 2 := by
        rw [colRows_eq_sub (by omega)] at hr_lt
        rw [colRows_eq_sub (by omega)]; omega
      exact hh_s hk_lt r hr2
  have hhTop_out : ∀ hge : n - (n + 1) / 2 ≤ kIdx.1 + 1, ∀ hk_lt : kIdx.1 + 1 < n - 2,
      w.hTop ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩ =
        (canonicalWires trackMax n p q).hTop ⟨kIdx.1 + 1 - (n - (n + 1) / 2), by omega⟩ := by
    intro hge hk_lt; rw [colTopVal_def] at htop_ne; dsimp only at htop_ne
    have hnot1 : ¬ kIdx.1 + 1 < n - (n + 1) / 2 := by omega
    simp only [hnot1, ↓reduceDIte] at htop_ne
    by_cases hk2 : kIdx.1 + 1 = n - (n + 1) / 2
    · simp only [hk2, ↓reduceDIte] at htop_ne
      have hts : tensorSSat (w.vCol kIdx ⟨(n + 1) / 2 - 2, by rw [colRows_eq_m (by omega)]; omega⟩)
          (w.dTop ⟨kIdx.1, by omega⟩) (w.hTop ⟨0, by omega⟩) = 1 := by
        rw [tensorSSat_def] at htop_ne ⊢; rw [ite_one_zero_eq_one_iff]
        exact (ite_one_zero_ne_zero_iff _).mp htop_ne
      have heq := ((@colSSat_eq_one_iff n hn p q w trackMax kIdx hk2 (congrFun hv_all _)
        (hdTop_in (by omega) (by omega)) _).mp hts).2
      simpa only [show kIdx.1 + 1 - (n - (n + 1) / 2) = 0 by omega] using heq
    · simp only [hk2, hk_lt, ↓reduceDIte] at htop_ne
      have hmu := hr_det _ _ _ _ htop_ne
      have hhtop := hhTop_in (by omega) (by omega)
      have hdwire := hdWire_in (by omega) (by omega)
      have hsub1 : kIdx.1 + 1 - 1 - (n - (n + 1) / 2) = kIdx.1 - (n - (n + 1) / 2) := by omega
      simp only [hsub1] at hmu
      rw [congrFun hv_all _, hhtop, hdwire] at hmu
      have hdec_v := decode_vCol_canonical trackMax n p q kIdx
        ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩
      have hvc_div : (((canonicalWires trackMax n p q).vCol kIdx
          ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩).1 + 1) / 2 =
          if p.1.testBit (kIdx.1 + 1) then 1 else 0 := congrArg Prod.fst hdec_v
      have hvc_sub : ((canonicalWires trackMax n p q).vCol kIdx
          ⟨colRows n (kIdx.1 + 1) - 2, by rw [colRows_eq_sub (by omega)]; omega⟩).1 -
          (if p.1.testBit (kIdx.1 + 1) then 1 else 0) =
          carryAt p.1 q.1 (kIdx.1 + 1) (colRows n (kIdx.1 + 1) - 2) := by
        rw [← hvc_div]; exact congrArg Prod.snd hdec_v
      have hhd := hTop_div_canonical trackMax n p q ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩
      have hhm := hTop_mod_canonical trackMax n p q ⟨kIdx.1 - (n - (n + 1) / 2), by omega⟩
      dsimp only at hmu hvc_div hvc_sub hhd hhm
      rw [hvc_div, hvc_sub, hhd, hhm] at hmu
      have hdw : ((canonicalWires trackMax n p q).dWire ⟨kIdx.1 - 1, by omega⟩
          ⟨colRows n (kIdx.1 + 1) - 2, by
            dsimp only; rw [show kIdx.1 - 1 + 1 = kIdx.1 + 1 - 1 by omega,
              colRows_eq_sub (by omega), colRows_eq_sub (by omega)]; omega⟩).1 =
          if q.1.testBit (colRows n (kIdx.1 + 1) - 2 + 1) then 1 else 0 := by
        dsimp only [canonicalWires]; exact val_boolToFin2 _
      rw [hdw] at hmu
      have hmod2 := add_mul_add_mod_two
        (if (partialProductSum p.1 q.1
            (n - (n + 1) / 2 + (kIdx.1 - (n - (n + 1) / 2)) + 1)).testBit (n - 1)
          then 1 else 0)
        (if p.1.testBit (kIdx.1 + 1) then 1 else 0)
        (if q.1.testBit (colRows n (kIdx.1 + 1) - 2 + 1) then 1 else 0)
        (carryAt p.1 q.1 (kIdx.1 + 1) (colRows n (kIdx.1 + 1) - 2)) (by split_ifs <;> omega)
        (fun hp0 ↦ carryAt_zero_of_testBit_false
          (by cases hb : p.1.testBit (kIdx.1 + 1) <;> simp_all))
      rw [hmod2, show n - (n + 1) / 2 + (kIdx.1 - (n - (n + 1) / 2)) + 1 = kIdx.1 + 1 by omega]
        at hmu
      have hcr : colRows n (kIdx.1 + 1) = n - (kIdx.1 + 1) := colRows_eq_sub (by omega)
      have hbit := bit_partialProductSum_succ p.1 q.1 (kIdx.1 + 1) (colRows n (kIdx.1 + 1) - 2)
      rw [show kIdx.1 + 1 + (colRows n (kIdx.1 + 1) - 2 + 1) = n - 1 by rw [hcr]; omega] at hbit
      have hbit' : (if (partialProductSum p.1 q.1 (kIdx.1 + 1 + 1)).testBit (n - 1) then 1 else 0) =
          ((if (partialProductSum p.1 q.1 (kIdx.1 + 1)).testBit (n - 1) then 1 else 0) +
            (if p.1.testBit (kIdx.1 + 1) then 1 else 0) *
              (if q.1.testBit (colRows n (kIdx.1 + 1) - 2 + 1) then 1 else 0) +
            carryAt p.1 q.1 (kIdx.1 + 1) (colRows n (kIdx.1 + 1) - 2)) % 2 := by
        rw [hbit]; ring_nf
      apply Fin.ext
      rw [hmu, ← hbit']
      dsimp only [canonicalWires]
      simp only [show kIdx.1 + 1 - (n - (n + 1) / 2) = kIdx.1 - (n - (n + 1) / 2) + 1 by omega,
        ysSeq, show (n + 1) / 2 - 1 - (kIdx.1 - (n - (n + 1) / 2) + 1) =
          colRows n (kIdx.1 + 1) - 2 + 1 by rw [hcr]; omega,
        show n - (n + 1) / 2 + (kIdx.1 - (n - (n + 1) / 2) + 1) + 1 = kIdx.1 + 1 + 1 by omega,
        show colRows n (kIdx.1 + 1) - 2 + 1 = n - 1 - (kIdx.1 + 1) by rw [hcr]; omega]
  exact ⟨hNk, hv_all, hh_out, hdW_all, hdTop_out, hhTop_out⟩

/-- Internal helper `wires_eq_canonical_of_gridWeight_ne_zero` for the Appendix A equivalence
proof. -/
lemma wires_eq_canonical_of_gridWeight_ne_zero
    {rPost : Fin 4 → Fin 3 → Fin 2 → Fin 4 → ℝ} {fFinal : Fin 4 → Fin 3 → Fin 2 → ℝ}
    {n : ℕ} {hn : 5 ≤ n} {N : ℕ} {p : Fin (2 ^ (n - 1))} {q : Fin (2 ^ ((n + 1) / 2))}
    {w : GridWires n} (trackMax : Bool) (hq_odd : Odd q.1)
    (hr_det : ∀ i j l mu, rPost i j l mu ≠ 0 →
      mu.1 = 2 * (if trackMax then max (i.1 / 2) l.1 else l.1) +
        (i.1 % 2 + ((j.1 + 1) / 2) * ((l.1 + (j.1 - (j.1 + 1) / 2)) % 2)) % 2)
    (hw : gridWeight tensorSSat rPost fFinal n hn N p q w ≠ 0) :
    w = canonicalWires trackMax n p q ∧
      ∀ k : ℕ, k ≤ n - 2 → N.testBit k = (partialProductSum p.1 q.1 (k + 1)).testBit k := by
  have hcol0 : col0Weight n hn N p q w ≠ 0 := left_ne_zero_of_mul hw
  have hcols : ∀ kIdx : Fin (n - 2), colWeight tensorSSat rPost fFinal n hn N p q w kIdx ≠ 0 :=
    fun kIdx ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) kIdx (Finset.mem_univ kIdx)
  obtain ⟨hN0, hvZ, hh0, hd0⟩ := col0_of_ne_zero trackMax hcol0
  let w₀ := canonicalWires trackMax n p q
  have hpref : ∀ K : ℕ, K ≤ n - 2 →
      (∀ kIdx : Fin (n - 2), kIdx.1 < K → w.vCol kIdx = w₀.vCol kIdx) ∧
      (∀ kIdx : Fin (n - 2), kIdx.1 ≤ K → kIdx.1 < n - 2 → w.hWire kIdx = w₀.hWire kIdx) ∧
      (∀ kIdx : Fin (n - 3), kIdx.1 < K → w.dWire kIdx = w₀.dWire kIdx) ∧
      (∀ t : Fin (n - (n + 1) / 2), t.1 ≤ K → w.dTop t = w₀.dTop t) ∧
      (∀ t : Fin (n - 2 - (n - (n + 1) / 2)), n - (n + 1) / 2 + t.1 ≤ K →
        w.hTop t = w₀.hTop t) ∧
      (∀ k : ℕ, k ≤ K → N.testBit k = (partialProductSum p.1 q.1 (k + 1)).testBit k) := by
    intro K; induction K with
    | zero =>
      intro _
      refine ⟨fun _ h ↦ by omega, fun kIdx h _ ↦ ?_, fun _ h ↦ by omega,
        fun t h ↦ ?_, fun _ h ↦ by omega, fun k hk ↦ ?_⟩
      · have hkeq : kIdx.1 = 0 := by omega
        have hk0 : kIdx = ⟨0, by omega⟩ := Fin.ext hkeq
        rw [hk0]; exact hh0
      · have hteq : t.1 = 0 := by omega
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext hteq
        rw [ht0]; exact hd0
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [partialProductSum_one]
        have hodd_iff : N.testBit 0 = true ↔
            ((if p.1.testBit 0 then 1 else 0) * q.1).testBit 0 = true := by
          rw [Nat.testBit_zero, Nat.testBit_zero]
          have hN0' : decide (N % 2 = 1) = p.1.testBit 0 := by simpa [Nat.testBit_zero] using hN0
          rw [hN0']
          cases hp0 : p.1.testBit 0
          · simp
          · obtain ⟨r, hr⟩ := hq_odd; simp [hr, Nat.add_mod]
        exact Bool.eq_iff_iff.mpr hodd_iff
    | succ K ih =>
      intro hK
      obtain ⟨ihv, ihh, ihd, ihdTop, ihhTop, ihN⟩ := ih (by omega)
      let kIdx : Fin (n - 2) := ⟨K, by omega⟩
      have hstep := col_step_of_ne_zero trackMax hq_odd hr_det kIdx (hcols kIdx)
        (ihh kIdx le_rfl (by omega))
        (fun hk _ ↦ ihdTop ⟨K, hk⟩ le_rfl)
        (fun hk0 hk3 ↦ ihd ⟨K - 1, hk3⟩ (by dsimp only; dsimp only [kIdx] at hk0; omega))
        (fun hgt ht ↦ ihhTop ⟨K - (n - (n + 1) / 2), ht⟩ (by
          dsimp only; dsimp only [kIdx] at hgt; omega))
      refine ⟨fun j hj ↦ ?_, fun j hj hjn ↦ ?_, fun j hj ↦ ?_, fun t ht ↦ ?_,
        fun t ht ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact ihv j hlt
        · exact (show j = kIdx from Fin.ext rfl) ▸ hstep.2.1
      · rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact ihh j (Nat.le_of_lt_succ hlt) hjn
        · have hj_lt : K + 1 < n - 2 := heq ▸ j.isLt
          have hj' : j = ⟨K + 1, hj_lt⟩ := Fin.ext heq
          rw [hj']; exact hstep.2.2.1 hj_lt
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact ihd j hlt
        · have hk3 : K < n - 3 := heq ▸ j.isLt
          have hj' : j = ⟨K, hk3⟩ := Fin.ext heq
          rw [hj']; exact hstep.2.2.2.1 hk3
      · rcases Nat.lt_or_eq_of_le ht with hlt | heq
        · exact ihdTop t (Nat.le_of_lt_succ hlt)
        · have hk1 : K + 1 < n - (n + 1) / 2 := heq ▸ t.isLt
          have ht' : t = ⟨K + 1, hk1⟩ := Fin.ext heq
          rw [ht']; exact hstep.2.2.2.2.1 hk1
      · rcases Nat.lt_or_eq_of_le ht with hlt | heq
        · exact ihhTop t (Nat.le_of_lt_succ hlt)
        · have hge : n - (n + 1) / 2 ≤ K + 1 := by omega
          have hk_lt : K + 1 < n - 2 := by have := t.isLt; omega
          have hteq : t.1 = K + 1 - (n - (n + 1) / 2) := by omega
          have ht' : t = ⟨K + 1 - (n - (n + 1) / 2), by omega⟩ := Fin.ext hteq
          rw [ht']; exact hstep.2.2.2.2.2 hge hk_lt
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact ihN k (Nat.le_of_lt_succ hlt)
        · exact hstep.1
  obtain ⟨hvC, hhC, hdC, hdTC, hhTC, hN⟩ := hpref (n - 2) le_rfl
  refine ⟨GridWires.ext hvZ (funext fun kIdx ↦ hvC kIdx kIdx.isLt)
    (funext fun kIdx ↦ hhC kIdx (by omega) kIdx.isLt) (funext fun t ↦ hhTC t (by omega))
    (funext fun kIdx ↦ hdC kIdx (by omega)) (funext fun t ↦ hdTC t (by omega)), hN⟩

/-- Internal helper `colSProd_canonical` for the Appendix A equivalence proof. -/
lemma colSProd_canonical (trackMax : Bool) {n : ℕ} (hn : 5 ≤ n) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - 2)) :
    colSProd n hn q (canonicalWires trackMax n p q) kIdx = 1 := by
  refine Finset.prod_eq_one fun rIdx _ ↦ ?_
  have hq_in : (if hk0 : kIdx.1 = 0 then boolToFin2 (q.1.testBit (rIdx.1 + 1))
      else (canonicalWires trackMax n p q).dWire
        ⟨kIdx.1 - 1, by have := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt; omega⟩
        ⟨rIdx.1, by
          have := lt_sub_two_of_lt_colRows_sub_two hn rIdx.isLt
          exact dWire_prev_idx hk0 rIdx.isLt⟩) =
      boolToFin2 (q.1.testBit (rIdx.1 + 1)) := by split_ifs <;> rfl
  exact (colSFactor_eq_one_iff trackMax kIdx rIdx rfl rfl hq_in).mpr ⟨rfl, rfl, rfl⟩


/-- Value of `vCol` on `canonicalWires`. -/
lemma canonical_vCol_val (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - 2)) (r : Fin (colRows n (kIdx.1 + 1) - 1)) :
    (canonicalWires trackMax n p q).vCol kIdx r =
      encodeDim3 (if p.1.testBit (kIdx.1 + 1) then 1 else 0)
        (carryAt p.1 q.1 (kIdx.1 + 1) r.1) := rfl

/-- Value of `hTop` on `canonicalWires`. -/
lemma hTop_canon_val (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (t : Fin (n - 2 - (n - (n + 1) / 2))) :
    ((canonicalWires trackMax n p q).hTop t).1 =
      2 * ysSeq q.1 ((n + 1) / 2) trackMax t.1 +
        (if (partialProductSum p.1 q.1 (n - (n + 1) / 2 + t.1 + 1)).testBit (n - 1)
          then 1 else 0) := rfl

/-- Value of `dWire` on `canonicalWires`. -/
lemma dWire_canon_val (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - 3))
    (r : Fin (colRows n (kIdx.1 + 1) - 2)) :
    (canonicalWires trackMax n p q).dWire kIdx r = boolToFin2 (q.1.testBit (r.1 + 1)) := rfl

/-- Value of `vCol` at row `0` on `canonicalWires`. -/
lemma canonical_vCol_zero_val (trackMax : Bool) (n : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (kIdx : Fin (n - 2)) (h : 0 < colRows n (kIdx.1 + 1) - 1) :
    (canonicalWires trackMax n p q).vCol kIdx ⟨0, h⟩ =
      encodeDim3 (if p.1.testBit (kIdx.1 + 1) then 1 else 0) (carryAt p.1 q.1 (kIdx.1 + 1) 0) :=
  rfl

/-- Column `T^k` equals `1` on `canonicalWires` whenever the `k`-th bit of `N` matches the
partial product sum. -/
lemma colTVal_canon_check {n : ℕ} (hn : 5 ≤ n) (N : ℕ) (p : Fin (2 ^ (n - 1)))
    (q : Fin (2 ^ ((n + 1) / 2))) (trackMax : Bool) (hq_odd : Odd q.1) (kIdx : Fin (n - 2))
    (hbit : N.testBit (kIdx.1 + 1) =
      (partialProductSum p.1 q.1 (kIdx.1 + 2)).testBit (kIdx.1 + 1)) :
    colTVal n hn N p (canonicalWires trackMax n p q) kIdx = 1 :=
  (@colTVal_eq_one_iff n hn N p q (canonicalWires trackMax n p q) trackMax hq_odd kIdx rfl).mpr
    ⟨hbit, rfl⟩

end Papers.arxiv_2508_00907
