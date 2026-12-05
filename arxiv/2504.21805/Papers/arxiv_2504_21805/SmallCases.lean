module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.Preliminaries

import PaperLib.FieldTheory.Finite.IrreducibleCount
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-!
# Small-Case Zero-Sum Subspace Witnesses over $\mathbb{F}_{2^n}$

This module constructs explicit $k$-dimensional zero-sum $\mathbb{F}_2$-subspaces in
$\mathbb{F}_{2^n}$ (`GaloisField 2 n`) for $(n, k) \in \{(8, 3), (10, 3), (9, 4), (25, 7)\}$
under standard Lean axioms, establishing membership of $k$ in `zeroSumDimSet n`:

* $(n, k) = (8, 3)$ via $X^8 + X^4 + X^3 + X^2 + 1$ (`0x11d`), basis `[1, 6, 58]`;
* $(n, k) = (10, 3)$ via $X^{10} + X^3 + 1$ (`0x409`), basis `[1, 10, 98]`;
* $(n, k) = (9, 4)$ via $X^9 + X + 1$ (`0x203`), basis `[1, 2, 248, 364]`;
* $(n, k) = (25, 7)$ via $X^{25} + X^3 + 1$ (`0x2000009`), basis
  `[1, 2, 4, 8, 1024, 7369063, 283424]`.

Each witness is verified in the Lean kernel over `AdjoinRoot p` by Rabin's irreducibility
criterion and explicit inverse certificates on all nonzero combinations, then transported to
`GaloisField 2 n` via `GaloisField.algEquivGaloisField`.

## Main declarations

* `Papers.arxiv_2504_21805.mem_zeroSumDimSet_eight_three`
* `Papers.arxiv_2504_21805.mem_zeroSumDimSet_ten_three`
* `Papers.arxiv_2504_21805.mem_zeroSumDimSet_nine_four`
* `Papers.arxiv_2504_21805.mem_zeroSumDimSet_twentyFive_seven`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Base-case witnesses supporting Section 2, Theorem 2.2:
    `mem_zeroSumDimSet_eight_three`, `mem_zeroSumDimSet_ten_three`,
    `mem_zeroSumDimSet_nine_four`, `mem_zeroSumDimSet_twentyFive_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21805

open Polynomial

private def modStepN (p2 m a : ℕ) : ℕ :=
  let r := 2 * a
  if r < p2 then r else r ^^^ m

private def mulModStep1 (p2 m a b k acc : ℕ) : ℕ :=
  let acc1 := modStepN p2 m acc
  if (a / 2 ^ k) % 2 == 1 then acc1 ^^^ b else acc1

private def mulModNAux4 (p2 m a b : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | q + 1, acc =>
    let k := 4 * q
    let a1 := mulModStep1 p2 m a b (k + 3) acc
    let a2 := mulModStep1 p2 m a b (k + 2) a1
    let a3 := mulModStep1 p2 m a b (k + 1) a2
    let a4 := mulModStep1 p2 m a b k a3
    mulModNAux4 p2 m a b q a4

private def mulModN (n m a b : ℕ) : ℕ :=
  mulModNAux4 (2 ^ n) m a b ((n + 3) / 4) 0

private def mulNAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, a, b, acc =>
    if a == 0 then acc
    else mulNAux fuel (a / 2) (2 * b) (if a % 2 == 1 then acc ^^^ b else acc)

private def mulN (w a b : ℕ) : ℕ :=
  mulNAux w a b 0

private def checkFrobsN (n m : ℕ) : ℕ → List ℕ → Bool
  | cur, [] => cur == 2
  | cur, nxt :: rest => (mulModN n m cur cur == nxt) && checkFrobsN n m nxt rest

private def checkRabinN (n m : ℕ) (frobs : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (q, a, b) :: rest =>
    let rq := (frobs.getD (n / q - 1) 0) ^^^ 2
    (a < 2 ^ (n + 1)) && (b < 2 ^ (n + 1)) &&
      ((mulN (n + 1) a m ^^^ mulN (n + 1) b rq) == 1) && checkRabinN n m frobs rest

private def treeCheckN (n m : ℕ) : List ℕ → Bool → ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], true, _, invs => some (0, invs)
  | [], false, u, v :: invs =>
    if v < 2 ^ n && mulModN n m u v == 1 then some (v, invs) else none
  | [], false, _, [] => none
  | b :: bs, isZero, u, invs =>
    match treeCheckN n m bs isZero u invs with
    | none => none
    | some (s0, invs1) =>
      match treeCheckN n m bs false (b ^^^ u) invs1 with
      | none => none
      | some (s1, invs2) => some (s0 ^^^ s1, invs2)

private def checkWitnessN (n k m : ℕ) (frobs : List ℕ) (certs : List (ℕ × ℕ × ℕ))
    (basis invs : List ℕ) : Bool :=
  (2 ^ n ≤ m) && (m < 2 ^ (n + 1)) && (frobs.length == n) &&
    checkFrobsN n m 2 frobs && checkRabinN n m frobs certs &&
    (basis.length == k) && basis.all (· < 2 ^ n) &&
    match treeCheckN n m basis true 0 invs with
    | some (s, _) => s == 0
    | none => false

private noncomputable def toPolyAux : ℕ → ℕ → (ZMod 2)[X]
  | 0, _ => 0
  | k + 1, a => (if a.testBit 0 then 1 else 0) + X * toPolyAux k (a / 2)

private lemma xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) :=
  Nat.eq_of_testBit_eq fun i ↦ by
    have hshift : ∀ x : ℕ, x / 2 = x >>> 1 := fun x ↦ by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
    simp only [hshift, Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma xor_lt_two_pow : ∀ {n a b : ℕ}, a < 2 ^ n → b < 2 ^ n → a ^^^ b < 2 ^ n
  | 0, a, b, ha, hb => by
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; simp
  | n + 1, a, b, ha, hb => by
    have hlt := xor_lt_two_pow (n := n) (a := a / 2) (b := b / 2) (by omega) (by omega)
    have hmod : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdiv := xor_div_two a b
    omega

private lemma xor_high_bit_lt :
    ∀ {n a b : ℕ}, 2 ^ n ≤ a → a < 2 ^ (n + 1) → 2 ^ n ≤ b → b < 2 ^ (n + 1) → a ^^^ b < 2 ^ n
  | 0, a, b, ha1, ha2, hb1, hb2 => by
    have : a = 1 := by omega
    have : b = 1 := by omega
    subst_vars; simp
  | n + 1, a, b, ha1, ha2, hb1, hb2 => by
    have hlt := xor_high_bit_lt (n := n) (a := a / 2) (b := b / 2)
      (by omega) (by omega) (by omega) (by omega)
    have hmod : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdiv := xor_div_two a b
    omega

private lemma one_add_one_zmod2_poly : (1 : (ZMod 2)[X]) + 1 = 0 := by
  rw [← C_1, ← C_add, show (1 + 1 : ZMod 2) = 0 from rfl, C_0]

private lemma toPolyAux_zero (k : ℕ) : toPolyAux k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toPolyAux, ih]

private lemma toPolyAux_one (k : ℕ) : toPolyAux (k + 1) 1 = 1 := by
  rw [toPolyAux, show (1 : ℕ).testBit 0 = true from by decide]
  simp only [↓reduceIte, show (1 : ℕ) / 2 = 0 from rfl, toPolyAux_zero, mul_zero, add_zero]

private lemma toPolyAux_two (k : ℕ) : toPolyAux (k + 2) 2 = X := by
  rw [toPolyAux, show (2 : ℕ).testBit 0 = false from by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, show (2 : ℕ) / 2 = 1 from rfl,
    toPolyAux_one, mul_one]

private lemma toPolyAux_two_mul (k a : ℕ) :
    toPolyAux (k + 1) (2 * a) = X * toPolyAux k a := by
  simp [toPolyAux, show (2 * a).testBit 0 = false from by simp [Nat.testBit_zero]]

private lemma toPolyAux_succ_of_lt :
    ∀ {k a : ℕ}, a < 2 ^ k → toPolyAux (k + 1) a = toPolyAux k a
  | 0, a, ha => by
    have : a = 0 := by omega
    subst this; simp [toPolyAux]
  | k + 1, a, ha => by
    rw [toPolyAux, toPolyAux_succ_of_lt (k := k) (a := a / 2) (by omega)]
    rfl

private lemma toPolyAux_eq_of_lt {k m a : ℕ} (hkm : k ≤ m) (ha : a < 2 ^ k) :
    toPolyAux m a = toPolyAux k a := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · rw [toPolyAux_succ_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        ih (by omega)]

private lemma toPolyAux_xor :
    ∀ (k a b : ℕ), toPolyAux k (a ^^^ b) = toPolyAux k a + toPolyAux k b
  | 0, _, _ => by simp [toPolyAux]
  | k + 1, a, b => by
    simp only [toPolyAux, Nat.testBit_xor, xor_div_two, toPolyAux_xor k]
    cases ha : a.testBit 0 <;> cases hb : b.testBit 0
    · simp [mul_add]
    · simp [mul_add]; ring
    · simp [mul_add]; ring
    · have h11 := one_add_one_zmod2_poly
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add, mul_add]
      linear_combination -h11

private lemma toPolyAux_monic_deg :
    ∀ (n m : ℕ), 2 ^ n ≤ m → m < 2 ^ (n + 1) →
      (toPolyAux (n + 1) m).Monic ∧ (toPolyAux (n + 1) m).natDegree = n
  | 0, m, hm1, hm2 => by
    have : m = 1 := by omega
    subst this; simp [toPolyAux_one]
  | n + 1, m, hm1, hm2 => by
    obtain ⟨hmon, hdeg⟩ := toPolyAux_monic_deg n (m / 2) (by omega) (by omega)
    have hXmon : (X * toPolyAux (n + 1) (m / 2)).Monic := monic_X.mul hmon
    have hXdeg : (X * toPolyAux (n + 1) (m / 2)).natDegree = n + 1 := by
      rw [natDegree_X_mul hmon.ne_zero, hdeg]
    have hcdeg : (if m.testBit 0 then (1 : (ZMod 2)[X]) else 0).natDegree = 0 := by
      cases m.testBit 0 <;> simp
    have hdeg_lt :
        (if m.testBit 0 then (1 : (ZMod 2)[X]) else 0).degree <
          (X * toPolyAux (n + 1) (m / 2)).degree := by
      rw [degree_eq_natDegree hXmon.ne_zero, hXdeg]
      cases m.testBit 0
      · simp
      · simp only [↓reduceIte, degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ n)
    refine ⟨?_, ?_⟩
    · change ((if m.testBit 0 then (1 : (ZMod 2)[X]) else 0) +
        X * toPolyAux (n + 1) (m / 2)).Monic
      exact hXmon.add_of_right hdeg_lt
    · change ((if m.testBit 0 then (1 : (ZMod 2)[X]) else 0) +
        X * toPolyAux (n + 1) (m / 2)).natDegree = n + 1
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hXdeg]

private lemma mk_modStepN (n m a : ℕ) (hn : 0 < n) (hm1 : 2 ^ n ≤ m) (hm2 : m < 2 ^ (n + 1))
    (ha : a < 2 ^ n) :
    modStepN (2 ^ n) m a < 2 ^ n ∧
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n (modStepN (2 ^ n) m a)) =
        AdjoinRoot.mk (toPolyAux (n + 1) m) (X * toPolyAux n a) := by
  dsimp only [modStepN]
  have h2a : 2 * a < 2 ^ (n + 1) := by omega
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one] at ha hm1 hm2 h2a ⊢
  by_cases hlt : 2 * a < 2 ^ (n' + 1)
  · refine ⟨by simp [hlt], ?_⟩
    simp only [hlt, ↓reduceIte]
    have ha' : a < 2 ^ n' := by rw [pow_succ'] at hlt; omega
    rw [toPolyAux_two_mul, toPolyAux_eq_of_lt (k := n') (m := n' + 1) (by omega) ha']
  · simp only [hlt, ↓reduceIte]
    have hmod_lt : (2 * a) ^^^ m < 2 ^ (n' + 1) := xor_high_bit_lt (by omega) h2a hm1 hm2
    refine ⟨hmod_lt, ?_⟩
    rw [← toPolyAux_eq_of_lt (Nat.le_succ (n' + 1)) hmod_lt, toPolyAux_xor, map_add,
      AdjoinRoot.mk_self, add_zero, toPolyAux_two_mul]

private lemma mk_mulModStep1 (n m a b k acc L : ℕ) (hn : 0 < n)
    (hm1 : 2 ^ n ≤ m) (hm2 : m < 2 ^ (n + 1)) (hb : b < 2 ^ n) (hacc : acc < 2 ^ n)
    (heq : AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n acc) =
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux L (a / 2 ^ (k + 1)) * toPolyAux n b)) :
    mulModStep1 (2 ^ n) m a b k acc < 2 ^ n ∧
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n (mulModStep1 (2 ^ n) m a b k acc)) =
        AdjoinRoot.mk (toPolyAux (n + 1) m)
          (toPolyAux (L + 1) (a / 2 ^ k) * toPolyAux n b) := by
  dsimp only [mulModStep1]
  obtain ⟨h1_lt, h1_mk⟩ := mk_modStepN n m acc hn hm1 hm2 hacc
  have hdiv : (a / 2 ^ k) / 2 = a / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hbit : ((a / 2 ^ k) % 2 == 1) = (a / 2 ^ k).testBit 0 := by
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h <;> simp [h, Nat.testBit_zero]
  rw [hbit]
  by_cases hb0 : (a / 2 ^ k).testBit 0 = true
  · simp only [hb0, ↓reduceIte]
    refine ⟨xor_lt_two_pow h1_lt hb, ?_⟩
    rw [toPolyAux_xor, map_add, h1_mk, ← map_add,
      show X * toPolyAux n acc + toPolyAux n b =
        toPolyAux n b + X * toPolyAux n acc from add_comm _ _]
    rw [map_add, map_mul, heq, ← map_mul, ← map_add]
    congr 1
    simp only [toPolyAux, hb0, ↓reduceIte, hdiv]
    ring
  · have hb0f : (a / 2 ^ k).testBit 0 = false := Bool.eq_false_iff.mpr hb0
    simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨h1_lt, ?_⟩
    rw [h1_mk, map_mul, heq, ← map_mul]
    congr 1
    simp only [toPolyAux, hb0f, Bool.false_eq_true, ↓reduceIte, zero_add, hdiv]
    ring

private lemma mk_mulModNAux4 (n m a b : ℕ) (hn : 0 < n) (hm1 : 2 ^ n ≤ m) (hm2 : m < 2 ^ (n + 1))
    (hb : b < 2 ^ n) : ∀ (q acc L : ℕ), acc < 2 ^ n →
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n acc) =
        AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux L (a / 2 ^ (4 * q)) * toPolyAux n b) →
      mulModNAux4 (2 ^ n) m a b q acc < 2 ^ n ∧
        AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n (mulModNAux4 (2 ^ n) m a b q acc)) =
          AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux (L + 4 * q) a * toPolyAux n b)
  | 0, acc, L, hacc, heq => ⟨hacc, by simpa [mulModNAux4] using heq⟩
  | q + 1, acc, L, hacc, heq => by
    dsimp only [mulModNAux4]
    have h4 : 4 * (q + 1) = 4 * q + 3 + 1 := by omega
    rw [h4] at heq
    obtain ⟨h1, e1⟩ := mk_mulModStep1 n m a b (4 * q + 3) acc L hn hm1 hm2 hb hacc heq
    obtain ⟨h2, e2⟩ := mk_mulModStep1 n m a b (4 * q + 2) _ (L + 1) hn hm1 hm2 hb h1 e1
    obtain ⟨h3, e3⟩ := mk_mulModStep1 n m a b (4 * q + 1) _ (L + 2) hn hm1 hm2 hb h2 e2
    obtain ⟨h4', e4⟩ := mk_mulModStep1 n m a b (4 * q) _ (L + 3) hn hm1 hm2 hb h3 e3
    simpa [Nat.add_assoc, show L + 1 + 1 + 1 + 1 + 4 * q = L + 4 * (q + 1) by omega] using
      mk_mulModNAux4 n m a b hn hm1 hm2 hb q _ (L + 4) h4'
        (by simpa [Nat.add_assoc] using e4)

private lemma mk_mulModN (n m a b : ℕ) (hn : 0 < n) (hm1 : 2 ^ n ≤ m) (hm2 : m < 2 ^ (n + 1))
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    mulModN n m a b < 2 ^ n ∧
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n (mulModN n m a b)) =
        AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n a * toPolyAux n b) := by
  have hle : n ≤ 4 * ((n + 3) / 4) := by omega
  have h0 : (0 : ℕ) < 2 ^ n := Nat.pow_pos (by decide)
  have heq0 : AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n 0) =
      AdjoinRoot.mk (toPolyAux (n + 1) m)
        (toPolyAux 0 (a / 2 ^ (4 * ((n + 3) / 4))) * toPolyAux n b) := by
    simp [toPolyAux, toPolyAux_zero]
  obtain ⟨hlt, heq⟩ := mk_mulModNAux4 n m a b hn hm1 hm2 hb ((n + 3) / 4) 0 0 h0 heq0
  rw [zero_add, toPolyAux_eq_of_lt hle ha] at heq
  exact ⟨hlt, heq⟩

private lemma toPolyAux_mulNAux :
    ∀ (fuel K W a b acc : ℕ), fuel + K ≤ W → b < 2 ^ K →
      toPolyAux W (mulNAux fuel a b acc) = toPolyAux W acc + toPolyAux fuel a * toPolyAux W b
  | 0, _, _, _, _, _, _, _ => by simp [mulNAux, toPolyAux]
  | fuel + 1, K, W, a, b, acc, hW, hb => by
    dsimp only [mulNAux]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [beq_self_eq_true, ↓reduceIte, toPolyAux_zero, zero_mul, add_zero]
    · have hne : (a == 0) = false := beq_false_of_ne ha0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ih := toPolyAux_mulNAux fuel (K + 1) W (a / 2) (2 * b)
        (if a % 2 == 1 then acc ^^^ b else acc) (by omega) (by rw [pow_succ']; omega)
      rw [ih]
      have h2b : toPolyAux W (2 * b) = X * toPolyAux W b := by
        obtain ⟨W', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : W ≠ 0)
        rw [Nat.succ_eq_add_one] at hW ⊢
        rw [toPolyAux_two_mul, toPolyAux_eq_of_lt (k := K) (m := W') (by omega) hb,
          ← toPolyAux_eq_of_lt (k := K) (m := W' + 1) (by omega) hb]
      have hbit : (a % 2 == 1) = a.testBit 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, Nat.testBit_zero]
      rw [hbit, h2b]
      cases ha1 : a.testBit 0
      · simp [toPolyAux, ha1, mul_assoc]; ring
      · simp [toPolyAux, ha1, toPolyAux_xor]; ring

private lemma toPolyAux_mulN (w a b : ℕ) (_ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    toPolyAux (2 * w) (mulN w a b) = toPolyAux w a * toPolyAux w b := by
  have h := toPolyAux_mulNAux w w (2 * w) a b 0 (by omega) hb
  rw [toPolyAux_zero, zero_add] at h
  simpa [mulN, toPolyAux_eq_of_lt (by omega : w ≤ 2 * w) hb] using h

private lemma mk_checkFrobsN (n m : ℕ) (hn : 2 ≤ n) (hm1 : 2 ^ n ≤ m) (hm2 : m < 2 ^ (n + 1)) :
    ∀ (frobs : List ℕ) (cur k : ℕ), cur < 2 ^ n →
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n cur) =
        AdjoinRoot.mk (toPolyAux (n + 1) m) (X ^ 2 ^ k) →
      checkFrobsN n m cur frobs = true →
      AdjoinRoot.mk (toPolyAux (n + 1) m) (X ^ 2 ^ (k + frobs.length)) =
        AdjoinRoot.mk (toPolyAux (n + 1) m) X ∧
      ∀ (i : ℕ) (hi : i < frobs.length),
        frobs[i] < 2 ^ n ∧
          AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n frobs[i]) =
            AdjoinRoot.mk (toPolyAux (n + 1) m) (X ^ 2 ^ (k + i + 1))
  | [], cur, k, _, hcur, hcheck => by
    simp only [checkFrobsN, beq_iff_eq] at hcheck
    subst hcheck
    refine ⟨?_, fun i hi ↦ by simp at hi⟩
    rw [toPolyAux_eq_of_lt hn (by decide : 2 < 2 ^ 2), toPolyAux_two 0] at hcur
    simpa using hcur.symm
  | nxt :: rest, cur, k, hcur_lt, hcur, hcheck => by
    simp only [checkFrobsN, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨hmul_lt, hmul_mk⟩ := mk_mulModN n m cur cur (by omega) hm1 hm2 hcur_lt hcur_lt
    have hnxt_lt : nxt < 2 ^ n := hcheck.1 ▸ hmul_lt
    have hnxt_mk : AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n nxt) =
        AdjoinRoot.mk (toPolyAux (n + 1) m) (X ^ 2 ^ (k + 1)) := by
      rw [← hcheck.1, hmul_mk, map_mul, hcur, ← map_mul, ← pow_two, ← pow_mul, ← pow_succ]
    obtain ⟨hend, hall⟩ := mk_checkFrobsN n m hn hm1 hm2 rest nxt (k + 1) hnxt_lt hnxt_mk hcheck.2
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simp only [List.length_cons]
      rw [show k + (rest.length + 1) = (k + 1) + rest.length by omega]
      exact hend
    · cases i with
      | zero => exact ⟨hnxt_lt, by simpa using hnxt_mk⟩
      | succ j =>
        rw [show k + (j + 1) + 1 = (k + 1) + j + 1 by omega]
        exact hall j (Nat.succ_lt_succ_iff.mp hi)

private lemma x_neg_eq_self : -(X : (ZMod 2)[X]) = X := by
  have hneg : -(1 : (ZMod 2)[X]) = 1 := by
    rw [← C_1, ← C_neg, show (-1 : ZMod 2) = 1 from rfl, C_1]
  rw [← neg_one_mul, hneg, one_mul]

private lemma isCoprime_of_checkRabinN (n m : ℕ) (hn : 2 ≤ n) (hm2 : m < 2 ^ (n + 1))
    (frobs : List ℕ) (hfrob_len : frobs.length = n)
    (hfrob_spec : ∀ (i : ℕ) (hi : i < frobs.length),
      frobs[i] < 2 ^ n ∧
        AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n frobs[i]) =
          AdjoinRoot.mk (toPolyAux (n + 1) m) (X ^ 2 ^ (i + 1))) :
    ∀ certs : List (ℕ × ℕ × ℕ), checkRabinN n m frobs certs = true →
      ∀ q ∈ certs.map Prod.fst, 0 < q → q ∣ n →
        IsCoprime (toPolyAux (n + 1) m) (X ^ 2 ^ (n / q) - X)
  | [], _, q, hq, _, _ => by simp at hq
  | (q, a, b) :: rest, hcheck, q', hq', hq_pos, hq_dvd => by
    simp only [checkRabinN, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨⟨ha_lt, hb_lt⟩, hbez_n⟩, hrest⟩
    rcases List.mem_cons.mp hq' with rfl | hmem
    · have hnq_pos : 0 < n / q' := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_pos
      have hnq_le : n / q' ≤ n := Nat.div_le_self n q'
      have hidx : n / q' - 1 < frobs.length := by rw [hfrob_len]; omega
      obtain ⟨hf_lt, hf_mk⟩ := hfrob_spec (n / q' - 1) hidx
      have hgetD : frobs.getD (n / q' - 1) 0 = frobs[n / q' - 1] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      set rq := frobs.getD (n / q' - 1) 0 ^^^ 2
      have h2_lt : 2 < 2 ^ n :=
        lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
      have hrq_lt : rq < 2 ^ n := xor_lt_two_pow (hgetD ▸ hf_lt) h2_lt
      have hrq_lt' : rq < 2 ^ (n + 1) :=
        lt_trans hrq_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hmul_eq : toPolyAux (2 * (n + 1)) (mulN (n + 1) a m ^^^ mulN (n + 1) b rq) = 1 := by
        rw [hbez_n, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, toPolyAux_one]
      rw [toPolyAux_xor, toPolyAux_mulN (n + 1) a m ha_lt hm2,
        toPolyAux_mulN (n + 1) b rq hb_lt hrq_lt'] at hmul_eq
      have hmk_rq :
          AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux (n + 1) rq) =
            AdjoinRoot.mk (toPolyAux (n + 1) m) (X ^ 2 ^ (n / q') - X) := by
        have hidx1 : (n / q' - 1) + 1 = n / q' := Nat.sub_add_cancel hnq_pos
        rw [toPolyAux_eq_of_lt (Nat.le_succ n) hrq_lt,
          show rq = frobs.getD (n / q' - 1) 0 ^^^ 2 from rfl, hgetD, toPolyAux_xor, map_add,
          hf_mk, hidx1, toPolyAux_eq_of_lt hn (by decide : 2 < 2 ^ 2), toPolyAux_two, ← map_add,
          sub_eq_add_neg, x_neg_eq_self]
      obtain ⟨k, hk⟩ :
          toPolyAux (n + 1) m ∣ toPolyAux (n + 1) rq - (X ^ 2 ^ (n / q') - X) := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, hmk_rq, sub_self]
      refine ⟨toPolyAux (n + 1) a + toPolyAux (n + 1) b * k, toPolyAux (n + 1) b, ?_⟩
      have hrq_eq :
          toPolyAux (n + 1) rq = (X ^ 2 ^ (n / q') - X) + toPolyAux (n + 1) m * k := by
        linear_combination hk
      rw [hrq_eq] at hmul_eq
      linear_combination hmul_eq
    · exact isCoprime_of_checkRabinN n m hn hm2 frobs hfrob_len hfrob_spec rest hrest
        q' hmem hq_pos hq_dvd

private lemma irreducible_of_rabin {n : ℕ} (hn : 0 < n) (p : (ZMod 2)[X])
    (hdeg : p.natDegree = n) (hdvd : p ∣ X ^ 2 ^ n - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime p (X ^ 2 ^ (n / q) - X)) :
    Irreducible p := by
  have hd_pos : 0 < p.natDegree := hdeg ▸ hn
  obtain ⟨a, ha_irred, ha_dvd⟩ := exists_irreducible_of_natDegree_pos hd_pos
  have ha_deg_dvd : a.natDegree ∣ n :=
    ha_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
      (by rw [Nat.card_zmod]; exact ha_dvd.trans hdvd)
  by_cases h_eq : a.natDegree = n
  · exact (associated_of_dvd_of_natDegree_le ha_dvd (ne_zero_of_natDegree_gt hd_pos)
      (by rw [hdeg, h_eq])).irreducible ha_irred
  · have ha_lt : a.natDegree < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn ha_deg_dvd) h_eq
    have hq_gt : 1 < n / a.natDegree := by
      have hmul := Nat.mul_div_cancel' ha_deg_dvd
      rcases Nat.lt_trichotomy (n / a.natDegree) 1 with h0 | h1 | hgt
      · have : n = 0 := by rw [← hmul]; simp [Nat.lt_one_iff.mp h0]
        omega
      · rw [h1, mul_one] at hmul; omega
      · exact hgt
    let q := (n / a.natDegree).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hq_gt.ne'
    have hq_dvd_div : q ∣ n / a.natDegree := Nat.minFac_dvd _
    have hq_dvd_n : q ∣ n := hq_dvd_div.trans (Nat.div_dvd_of_dvd ha_deg_dvd)
    have ha_dvd_nq : a.natDegree ∣ n / q := by
      obtain ⟨t, ht⟩ := hq_dvd_div
      refine ⟨t, ?_⟩
      have hmul : q * (a.natDegree * t) = n := by
        calc q * (a.natDegree * t) = a.natDegree * (q * t) := by ring
          _ = a.natDegree * (n / a.natDegree) := by rw [ht]
          _ = n := Nat.mul_div_cancel' ha_deg_dvd
      rw [← hmul, Nat.mul_div_cancel_left _ hq_prime.pos]
    have ha_dvd_sub : a ∣ X ^ 2 ^ (n / q) - X := by
      simpa [Nat.card_zmod] using ha_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp ha_dvd_nq
    exact absurd ((hcop q hq_prime hq_dvd_n).isUnit_of_dvd' ha_dvd ha_dvd_sub)
      ha_irred.not_isUnit

private lemma treeCheckN_spec (n m : ℕ) (hn : 0 < n) (hm1 : 2 ^ n ≤ m) (hm2 : m < 2 ^ (n + 1))
    [Fact (Irreducible (toPolyAux (n + 1) m))] :
    ∀ (bs : List ℕ) (_hbs : bs.all (· < 2 ^ n) = true) (isZero : Bool) (u : ℕ)
      (_hu : u < 2 ^ n) (invs : List ℕ) (s : ℕ) (invs' : List ℕ),
      (isZero = true → u = 0) →
      treeCheckN n m bs isZero u invs = some (s, invs') →
      s < 2 ^ n ∧
      (∀ g : Fin bs.length → ZMod 2, ¬(isZero = true ∧ g = 0) →
        AdjoinRoot.mk (toPolyAux (n + 1) m)
          (toPolyAux n u + ∑ j : Fin bs.length, g j • toPolyAux n bs[j]) ≠ 0) ∧
      AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n s) =
        ∑ g : Fin bs.length → ZMod 2,
          (AdjoinRoot.mk (toPolyAux (n + 1) m)
            (toPolyAux n u + ∑ j : Fin bs.length, g j • toPolyAux n bs[j]))⁻¹
  | [], _, true, u, _, invs, s, invs', hzero, hcheck => by
    simp only [treeCheckN, Option.some.injEq, Prod.mk.injEq] at hcheck
    rcases hcheck with ⟨rfl, _⟩
    have hsub : Subsingleton (Fin ([] : List ℕ).length → ZMod 2) :=
      ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    refine ⟨Nat.pow_pos (by decide), fun g hne ↦ absurd ⟨rfl, Subsingleton.elim g 0⟩ hne, ?_⟩
    rw [@Fintype.sum_subsingleton _ _ _ _ hsub _ 0]
    simp [hzero rfl, toPolyAux_zero]
  | [], _, false, u, hu, [], s, invs', _, hcheck => by simp [treeCheckN] at hcheck
  | [], _, false, u, hu, v :: invs, s, invs', _, hcheck => by
    dsimp only [treeCheckN] at hcheck
    split_ifs at hcheck with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hcheck
    rcases hcheck with ⟨rfl, _⟩
    obtain ⟨_, hmul_mk⟩ := mk_mulModN n m u v hn hm1 hm2 hu hcond.1
    have hmul_eq : AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n u) *
        AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n v) = 1 := by
      have h1 := congrArg (fun x ↦ AdjoinRoot.mk (toPolyAux (n + 1) m) (toPolyAux n x)) hcond.2
      have hone : toPolyAux n 1 = 1 := by
        rw [show n = (n - 1) + 1 by omega, toPolyAux_one]
      rw [hmul_mk, map_mul, hone, map_one] at h1
      exact h1
    have hsub : Subsingleton (Fin ([] : List ℕ).length → ZMod 2) :=
      ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    refine ⟨hcond.1, fun _ _ ↦ ?_, ?_⟩
    · simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact left_ne_zero_of_mul_eq_one hmul_eq
    · rw [@Fintype.sum_subsingleton _ _ _ _ hsub _ 0]
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact (inv_eq_of_mul_eq_one_right hmul_eq).symm
  | b :: bs, hbs, isZero, u, hu, invs, s, invs', hzero, hcheck => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbs
    dsimp only [treeCheckN] at hcheck
    cases h0 : treeCheckN n m bs isZero u invs with
    | none => simp [h0] at hcheck
    | some p0 =>
      rcases p0 with ⟨s0, invs1⟩
      simp only [h0] at hcheck
      cases h1 : treeCheckN n m bs false (b ^^^ u) invs1 with
      | none => simp [h1] at hcheck
      | some p1 =>
        rcases p1 with ⟨s1, invs2⟩
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at hcheck
        rcases hcheck with ⟨rfl, _⟩
        obtain ⟨hs0_lt, ih0_ne, ih0_sum⟩ :=
          treeCheckN_spec n m hn hm1 hm2 bs hbs.2 isZero u hu invs s0 invs1 hzero h0
        obtain ⟨hs1_lt, ih1_ne, ih1_sum⟩ :=
          treeCheckN_spec n m hn hm1 hm2 bs hbs.2 false (b ^^^ u) (xor_lt_two_pow hbs.1 hu)
            invs1 s1 invs2 (fun h ↦ Bool.false_ne_true h |>.elim) h1
        have hstep (g : Fin (b :: bs).length → ZMod 2) :
            toPolyAux n u + ∑ j : Fin (b :: bs).length, g j • toPolyAux n (b :: bs)[j] =
              toPolyAux n u + (g 0 • toPolyAux n b +
                ∑ j : Fin bs.length, g j.succ • toPolyAux n bs[j]) := by
          congr 1
          exact Fin.sum_univ_succ (fun j : Fin (bs.length + 1) ↦ g j • toPolyAux n (b :: bs)[j])
        refine ⟨xor_lt_two_pow hs0_lt hs1_lt, fun g hne ↦ ?_, ?_⟩
        · rw [hstep g]
          have hg_cases : g 0 = 0 ∨ g 0 = 1 := by
            have := ZMod.val_lt (g 0)
            rcases (by omega : (g 0).val = 0 ∨ (g 0).val = 1) with hv | hv
            · exact Or.inl ((ZMod.val_eq_zero _).mp hv)
            · exact Or.inr (ZMod.val_injective 2 hv)
          rcases hg_cases with hg0 | hg1
          · rw [hg0, zero_smul, zero_add]
            refine ih0_ne (fun j ↦ g j.succ) fun ⟨hz, ht0⟩ ↦ hne ⟨hz, ?_⟩
            ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact hg0
            · exact congrFun ht0 j
          · rw [hg1, one_smul]
            have hadd : toPolyAux n u + (toPolyAux n b +
                  ∑ j : Fin bs.length, g j.succ • toPolyAux n bs[j]) =
                toPolyAux n (b ^^^ u) + ∑ j : Fin bs.length, g j.succ • toPolyAux n bs[j] := by
              rw [toPolyAux_xor]; ring
            rw [hadd]
            exact ih1_ne _ (by simp)
        · let eCons : ZMod 2 × (Fin bs.length → ZMod 2) ≃ (Fin (b :: bs).length → ZMod 2) :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun g ↦ (g 0, fun j ↦ g j.succ)
              left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
              right_inv := fun g ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
          have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [toPolyAux_xor, map_add, ih0_sum, ih1_sum, ← Equiv.sum_comp eCons,
            Fintype.sum_prod_type, huniv2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
          congr 1
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            have heq : toPolyAux n u + ∑ j : Fin (b :: bs).length,
                  eCons (0, t) j • toPolyAux n (b :: bs)[j] =
                toPolyAux n u + ∑ j : Fin bs.length, t j • toPolyAux n bs[j] := by
              rw [hstep]
              have h0' : eCons (0, t) 0 = 0 := rfl
              have hs' : ∀ j, eCons (0, t) j.succ = t j := fun _ ↦ rfl
              simp [h0', hs']
            rw [heq]
          · refine Finset.sum_congr rfl fun t _ ↦ ?_
            have heq : toPolyAux n u + ∑ j : Fin (b :: bs).length,
                  eCons (1, t) j • toPolyAux n (b :: bs)[j] =
                toPolyAux n (b ^^^ u) + ∑ j : Fin bs.length, t j • toPolyAux n bs[j] := by
              rw [hstep]
              have h1' : eCons (1, t) 0 = 1 := rfl
              have hs' : ∀ j, eCons (1, t) j.succ = t j := fun _ ↦ rfl
              simp only [h1', one_smul, hs', toPolyAux_xor]
              ring
            rw [heq]

private lemma mem_zeroSumDimSet_of_witnessN
    (n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (m : ℕ) (frobs : List ℕ) (certs : List (ℕ × ℕ × ℕ)) (basis invs : List ℕ)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ certs.map Prod.fst)
    (hcheck : checkWitnessN n k m frobs certs basis invs = true) :
    k ∈ zeroSumDimSet n := by
  classical
  dsimp [checkWitnessN] at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hflen⟩, hfrob_b⟩, hrabin_b⟩, hlen_b⟩, hbasis_lt⟩, htree_b⟩
  cases htree : treeCheckN n m basis true 0 invs with
  | none => simp [htree] at htree_b
  | some res =>
    rw [htree] at htree_b
    simp only [beq_iff_eq] at htree_b
    let p : (ZMod 2)[X] := toPolyAux (n + 1) m
    obtain ⟨hp_monic, hp_deg⟩ := toPolyAux_monic_deg n m hm1 hm2
    have h2_lt : 2 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
    have hf0 : AdjoinRoot.mk p (toPolyAux n 2) = AdjoinRoot.mk p (X ^ 2 ^ 0) := by
      rw [toPolyAux_eq_of_lt hn (by decide : 2 < 2 ^ 2), toPolyAux_two]; simp
    obtain ⟨hfrob_end, hfrob_all⟩ := mk_checkFrobsN n m hn hm1 hm2 frobs 2 0 h2_lt hf0 hfrob_b
    have hp_dvd : p ∣ X ^ 2 ^ n - X := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub]
      rw [zero_add, hflen] at hfrob_end
      exact sub_eq_zero.mpr hfrob_end
    have hp_cop : ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime p (X ^ 2 ^ (n / q) - X) :=
      fun q hqp hqd ↦ isCoprime_of_checkRabinN n m hn hm2 frobs hflen
        (fun i hi ↦ by simpa using hfrob_all i hi) certs hrabin_b q (hprimes q hqp hqd) hqp.pos hqd
    have hp_irred : Irreducible p := irreducible_of_rabin (by omega) p hp_deg hp_dvd hp_cop
    have : Fact (Irreducible p) := ⟨hp_irred⟩
    have : Module.Finite (ZMod 2) (AdjoinRoot p) := hp_monic.finite_adjoinRoot
    have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 2)
    have hcard_K : Nat.card (AdjoinRoot p) = 2 ^ n := by
      have hdim : Module.finrank (ZMod 2) (AdjoinRoot p) = n := by
        rw [(AdjoinRoot.powerBasis hp_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hp_deg]
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot p), Nat.card_zmod, hdim]
    obtain ⟨_, htree_ne, htree_sum⟩ :=
      treeCheckN_spec n m (by omega) hm1 hm2 basis hbasis_lt true 0 (Nat.pow_pos (by decide))
        invs res.1 res.2 (fun _ ↦ rfl) htree
    let v : Fin basis.length → AdjoinRoot p := fun j ↦ AdjoinRoot.mk p (toPolyAux n basis[j])
    have hv_li : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hg0
      have hne := htree_ne g fun ⟨_, h⟩ ↦ hg0 fun i ↦ congrFun h i
      have hsum_eq : ∑ j : Fin basis.length, g j • v j =
          AdjoinRoot.mk p (toPolyAux n 0 + ∑ j : Fin basis.length, g j • toPolyAux n basis[j]) := by
        simp [v, toPolyAux_zero, map_sum, AdjoinRoot.smul_mk]
      exact hne (hsum_eq ▸ hg)
    let E : Submodule (ZMod 2) (AdjoinRoot p) := Submodule.span (ZMod 2) (Set.range v)
    have hE_dim : Module.finrank (ZMod 2) E = k := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin, hlen_b]
    have hE_zero : FiniteField.IsZeroSumSubspace E := by
      rw [FiniteField.isZeroSumSubspace_iff]
      let S_E := (Set.toFinite (E : Set (AdjoinRoot p))).toFinset
      have hS_E : ∑ x ∈ S_E, x⁻¹ =
          ∑ g : Fin basis.length → ZMod 2, (∑ j : Fin basis.length, g j • v j)⁻¹ := by
        symm
        refine Finset.sum_bij (fun g _ ↦ ∑ j : Fin basis.length, g j • v j)
          (fun g _ ↦ (Set.Finite.mem_toFinset _).mpr
            (Submodule.sum_mem _ fun j _ ↦ E.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)))
          (fun g₁ _ g₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        · have hsub : ∑ j : Fin basis.length, (g₁ j - g₂ j) • v j = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact h
          ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li (g₁ - g₂) hsub j)
        · obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp
            ((Set.Finite.mem_toFinset _).mp hx)
          exact ⟨g, Finset.mem_univ _, hg⟩
      have hterm : ∀ g : Fin basis.length → ZMod 2,
          (∑ j : Fin basis.length, g j • v j)⁻¹ =
            (AdjoinRoot.mk p
              (toPolyAux n 0 + ∑ j : Fin basis.length, g j • toPolyAux n basis[j]))⁻¹ :=
        fun g ↦ by simp [v, toPolyAux_zero, map_sum, AdjoinRoot.smul_mk]
      rw [hS_E]
      simp_rw [hterm]
      rw [← htree_sum, htree_b, toPolyAux_zero, map_zero]
    let eG : AdjoinRoot p ≃ₐ[ZMod 2] GaloisField 2 n := GaloisField.algEquivGaloisField 2 n hcard_K
    let eL : AdjoinRoot p →ₗ[ZMod 2] GaloisField 2 n := FiniteField.zmodLinearEquiv eG.toRingEquiv
    have hE'_dim : Module.finrank (ZMod 2) (E.map eL) = k := by
      rw [← (Submodule.equivMapOfInjective eL eG.injective E).finrank_eq, hE_dim]
    have hE'_zero : FiniteField.IsZeroSumSubspace (E.map eL) :=
      (FiniteField.isZeroSumSubspace_map_ringEquiv eG.toRingEquiv E).mpr hE_zero
    exact (mem_zeroSumDimSet_iff_exists_isZeroSumSubspace n k).mpr
      ⟨hk1, hkn, E.map eL, hE'_dim, hE'_zero⟩

/-- Explicit $3$-dimensional zero-sum $\mathbb{F}_2$-subspace witness in $\mathbb{F}_{2^8}$,
showing $3 \in \mathcal{K}_8$. -/
theorem mem_zeroSumDimSet_eight_three : 3 ∈ zeroSumDimSet 8 := by
  refine mem_zeroSumDimSet_of_witnessN 8 3 (by decide) (by decide) (by decide)
    0x11d [4, 16, 29, 76, 157, 95, 133, 2] [(2, 19, 69)] [1, 6, 58]
    [207, 122, 171, 1, 169, 186, 12] ?_ (by decide)
  intro q hq hdvd
  have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hdvd)
  simp [(Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one]

/-- Explicit $3$-dimensional zero-sum $\mathbb{F}_2$-subspace witness in $\mathbb{F}_{2^{10}}$,
showing $3 \in \mathcal{K}_{10}$. -/
theorem mem_zeroSumDimSet_ten_three : 3 ∈ zeroSumDimSet 10 := by
  refine mem_zeroSumDimSet_of_witnessN 10 3 (by decide) (by decide) (by decide)
    0x409 [4, 16, 256, 576, 310, 861, 551, 270, 532, 2] [(2, 21, 91), (5, 13, 802)] [1, 10, 98]
    [705, 851, 29, 1, 900, 184, 690] ?_ (by decide)
  intro q hq hdvd
  rcases hq.dvd_mul.mp (show q ∣ 2 * 5 from hdvd) with h2 | h5
  · simp [(Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one]
  · simp [(Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 |>.resolve_left hq.ne_one]

/-- Explicit $4$-dimensional zero-sum $\mathbb{F}_2$-subspace witness in $\mathbb{F}_{2^9}$,
showing $4 \in \mathcal{K}_9$. -/
theorem mem_zeroSumDimSet_nine_four : 4 ∈ zeroSumDimSet 9 := by
  refine mem_zeroSumDimSet_of_witnessN 9 4 (by decide) (by decide) (by decide)
    0x203 [4, 16, 256, 384, 480, 510, 170, 34, 2] [(3, 109, 219)] [1, 2, 248, 364]
    [7, 430, 40, 257, 306, 281, 504, 1, 254, 162, 461, 510, 321, 61, 65] ?_ (by decide)
  intro q hq hdvd
  have h3 : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from hdvd)
  simp [(Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 |>.resolve_left hq.ne_one]

private def frobs25 : List ℕ :=
  [4, 16, 256, 65536, 1152, 1064960, 294984, 22880, 21042248, 30938322, 16642326, 8318190,
   1027886, 5536742, 17407054, 30488038, 16634004, 8367352, 1026802, 4532918, 788870, 4204564,
   524546, 8196, 2]

private def invs25 : List ℕ :=
  [138401, 13063258, 24953150, 19169284, 24715806, 6051087, 17776826, 4194305, 3546697,
   10961949, 9745248, 18791806, 3446202, 15692227, 19633677, 8388610, 7204678, 10627855,
   21196950, 7533299, 790313, 22331906, 9381373, 8388606, 23873738, 23647702, 15405590,
   9116965, 25012438, 31045703, 925733, 16777220, 4971607, 5140589, 18619601, 9291489,
   26721352, 31612615, 5007292, 5592404, 29003465, 30165915, 20588093, 20346832, 14199865,
   29791701, 15122135, 16777212, 10263658, 16511912, 1231407, 27719049, 29869862, 17896268,
   31898270, 11983727, 22485194, 13233878, 29198963, 12525230, 29807618, 25206281, 11268616,
   1, 2236189, 24191475, 33061528, 21516817, 29989851, 12523072, 16547554, 19173965,
   6759296, 10624934, 23709593, 31049213, 30292291, 24947545, 13963652, 11184808, 20168953,
   17390436, 4389980, 22874701, 26374113, 28633842, 17887010, 30648137, 31869533, 19814114,
   16284351, 15600027, 32372189, 19595140, 794039, 33554424, 25749073, 31111686, 8440831,
   22641382, 25061310, 20543055, 12337591, 26685018, 26757319, 16842166, 1481816, 14053954,
   4558846, 14043067, 11983610, 23967454, 33030815, 22980802, 25812289, 33455833, 19773239,
   24340121, 9746143, 26843551, 1389497, 21385969, 7754693, 15196716, 17657966, 33496663,
   20970576]

/-- Explicit $7$-dimensional zero-sum $\mathbb{F}_2$-subspace witness in $\mathbb{F}_{2^{25}}$,
showing $7 \in \mathcal{K}_{25}$. -/
theorem mem_zeroSumDimSet_twentyFive_seven : 7 ∈ zeroSumDimSet 25 := by
  refine mem_zeroSumDimSet_of_witnessN 25 7 (by decide) (by decide) (by decide)
    0x2000009 frobs25 [(5, 419, 13171485)] [1, 2, 4, 8, 1024, 7369063, 283424] invs25 ?_
    (by decide)
  intro q hq hdvd
  have h5 : q ∣ 5 := hq.dvd_of_dvd_pow (show q ∣ 5 ^ 2 from hdvd)
  simp [(Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 |>.resolve_left hq.ne_one]

end Papers.arxiv_2504_21805
