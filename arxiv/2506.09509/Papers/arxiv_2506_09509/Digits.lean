module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H A Verrill, "Note on the negative base xor
   sequence $n\oplus_{-b}(-n)$", arXiv:2506.09509 (v1), https://arxiv.org/abs/2506.09509v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Polynomial.CanonicalNumberSystem.NegativeBase
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-$b$ and Negative Base-$(-b)$ Digits and Digitwise Operators

This module formalizes the positional base-$b$ and negative-base-$(-b)$ digit representations and
the digitwise operators introduced in Section 1 and Subsection 1.1 of H. A. Verrill,
*Note on the negative base xor sequence $n\oplus_{-b}(-n)$* (`arXiv:2506.09509v1`).

## Main declarations

- `Papers.arxiv_2506_09509.baseDigit`, `Papers.arxiv_2506_09509.paddedBaseDigits`:
  the $i$-th base-$b$ digit of $n \in \mathbb{N}$ and zero-padded base-$b$ digit lists on
  `Nat.digits` and `Nat.ofDigits`.
- `Papers.arxiv_2506_09509.negBaseDigits`, `Papers.arxiv_2506_09509.negBaseDigit`,
  `Papers.arxiv_2506_09509.paddedNegBaseDigits`:
  canonical base-$(-b)$ digits of $z \in \mathbb{Z}$ for $2 \le b$ built on
  `Int.negRadixDigitsAux` and `Int.negRadixDigits`, together with value reconstruction
  (`ofDigits_negBaseDigits`), digit bounds, and uniqueness (`ofDigits_neg_inj_of_len_eq`,
  `negBaseDigit_eq_getD_of_ofDigits_eq`).
- `Papers.arxiv_2506_09509.baseSub`: the digitwise subtraction $\alpha \ominus_b \beta$ modulo $b$
  on $\mathbb{N} \times \mathbb{N}$.
- `Papers.arxiv_2506_09509.negBaseXor`: the negative-base digitwise sum $\alpha \oplus_{-b} \beta$
  modulo $b$ evaluated in positive base $b$ on $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.arxiv_2506_09509.digitClampOne`: the digitwise clamp $\overline{\overline{\alpha}}$
  replacing each base-$b$ digit $a_i$ by $\min(a_i, 1)$.
- `Papers.arxiv_2506_09509.digitClampOne_baseSub_two`: specialization at $b = 2$ identifying
  $\overline{\overline{(3n) \ominus_2 n}}$ with `Nat.xor n (3 * n)`.
- `Papers.arxiv_2506_09509.not_exists_ofDigits_one_eq_of_pos`,
  `Papers.arxiv_2506_09509.not_exists_ofDigits_neg_one_eq_of_ne_zero`:
  counterexamples at $b = 1$ showing that base-$b$ and base-$(-b)$ expansions with digits in
  $\{0, \dots, b - 1\}$ require $2 \le b$.

## Source correspondence

- `\label{eqn:defoplus2}` (`ms.tex`): binary exclusive-or on base-$2$
  expansions (`baseSub_two_eq_xor`).
- `\label{eqn:defoplus-2}`, `\label{eqn:oplus-b}` (`ms.tex`):
  `negBaseXor` and `negBaseXor_eq_ofDigits_zipWith`.
- `\label{def:ominus}`, `\label{eqn:minusb}` (`ms.tex`): `baseSub`,
  `negBaseXor`, `digitClampOne`, `baseSub_eq_ofDigits_zipWith`, and `digitClampOne_eq_ofDigits_map`.
-/

public section

namespace Papers.arxiv_2506_09509

/-! ### Positive base-$b$ digits and zero-padded digit words -/

/-- The $i$-th base-$b$ digit of $n \in \mathbb{N}$, equal to $(n / b^i) \bmod b$. -/
def baseDigit (b n i : ℕ) : ℕ :=
  (n / b ^ i) % b

theorem baseDigit_def (b n i : ℕ) : baseDigit b n i = (n / b ^ i) % b := by
  rfl

/-- Every base-$b$ digit of $n$ is strictly less than $b$ when $0 < b$. -/
theorem baseDigit_lt {b : ℕ} (hb : 0 < b) (n i : ℕ) : baseDigit b n i < b := by
  rw [baseDigit_def]
  exact Nat.mod_lt _ hb

/-- Base-$b$ digits of $0$ are all $0$. -/
@[simp]
theorem baseDigit_zero (b i : ℕ) : baseDigit b 0 i = 0 := by
  simp [baseDigit]

/-- For $n < b^i$, the $i$-th base-$b$ digit of $n$ vanishes. -/
theorem baseDigit_eq_zero_of_lt {b n i : ℕ} (hn : n < b ^ i) : baseDigit b n i = 0 := by
  simp [baseDigit, Nat.div_eq_of_lt hn]

/-- The least-significant base-$b$ digit of $n$ is $n \bmod b$. -/
@[simp]
theorem baseDigit_zero_idx (b n : ℕ) : baseDigit b n 0 = n % b := by
  simp [baseDigit]

/-- Shifting the digit index by one divides $n$ by $b$. -/
@[simp]
theorem baseDigit_succ (b n i : ℕ) : baseDigit b n (i + 1) = baseDigit b (n / b) i := by
  simp [baseDigit, pow_succ', Nat.div_div_eq_div_mul]

/-- Base-$b$ digit of $a + b \cdot m$ at index $0$ for $a < b$. -/
theorem baseDigit_add_mul_zero {b a : ℕ} (ha : a < b) (m : ℕ) :
    baseDigit b (a + b * m) 0 = a := by
  simp [baseDigit, Nat.mod_eq_of_lt ha]

/-- Base-$b$ digit of $a + b \cdot m$ at index $i + 1$ for $a < b$. -/
theorem baseDigit_add_mul_succ {b a : ℕ} (ha : a < b) (m i : ℕ) :
    baseDigit b (a + b * m) (i + 1) = baseDigit b m i := by
  have hb : 0 < b := Nat.zero_lt_of_lt ha
  rw [baseDigit_succ, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha, zero_add]

/-- For $2 \le b$, `baseDigit b n i` coincides with `(Nat.digits b n).getD i 0`. -/
theorem baseDigit_eq_getD_digits {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) :
    baseDigit b n i = (Nat.digits b n).getD i 0 :=
  (Nat.getD_digits n i hb).symm

/-- Dividing the base-$b$ evaluation of a valid digit list by $b^i$ drops its first $i$ digits. -/
theorem ofDigits_div_pow_eq_drop {b : ℕ} (hb : 0 < b) {L : List ℕ} (hL : ∀ d ∈ L, d < b)
    (i : ℕ) : Nat.ofDigits b L / b ^ i = Nat.ofDigits b (L.drop i) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih,
      Nat.ofDigits_div_eq_ofDigits_tail hb (L.drop k) (fun d hd => hL d (List.mem_of_mem_drop hd))]
    simp [List.tail_drop]

/-- The $i$-th base-$b$ digit of `Nat.ofDigits b L` is `L.getD i 0` whenever all entries of `L`
are strictly less than $b$ (with $2 \le b$). -/
theorem baseDigit_ofDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ} (hL : ∀ d ∈ L, d < b) (i : ℕ) :
    baseDigit b (Nat.ofDigits b L) i = L.getD i 0 := by
  rw [baseDigit_def, ofDigits_div_pow_eq_drop (by omega) hL i]
  cases hdrop : L.drop i with
  | nil =>
    have hle : L.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  | cons d tl =>
    have hd_mem : d ∈ L.drop i := by simp [hdrop]
    have hd : d < b := hL d (List.mem_of_mem_drop hd_mem)
    have hget : L[i]? = some d := by
      have h1 : (L.drop i)[0]? = some d := by simp [hdrop]
      simpa using h1
    rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      List.getD_eq_getElem?_getD, hget, Option.getD_some]

private lemma getD_range_map (L : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < L) :
    ((List.range L).map f).getD i 0 = f i := by
  have hlen : i < (List.range L).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
  simp

private lemma ofDigits_range_eq_of_zero_from {b L₀ L : ℕ} (hL : L₀ ≤ L) (f : ℕ → ℕ)
    (hf : ∀ i, L₀ ≤ i → f i = 0) :
    Nat.ofDigits b ((List.range L).map f) = Nat.ofDigits b ((List.range L₀).map f) := by
  have hmax : L = L₀ + (L - L₀) := by omega
  have hsplit : List.range L = List.range L₀ ++ (List.range (L - L₀)).map (L₀ + ·) := by
    conv_lhs => rw [hmax, List.range_add]
  have hsuffix : ((List.range (L - L₀)).map (L₀ + ·)).map f = List.replicate (L - L₀) 0 := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact hf (L₀ + i) (by omega)
  rw [hsplit, List.map_append, hsuffix, Nat.ofDigits_append_replicate_zero]

private lemma baseDigit_eq_zero_of_ge_digits_len {b n i : ℕ} (hb : 2 ≤ b)
    (hi : (Nat.digits b n).length ≤ i) : baseDigit b n i = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact baseDigit_eq_zero_of_lt ((Nat.lt_base_pow_length_digits (by omega)).trans_le
      (Nat.pow_le_pow_right (by omega) hi))

/-- The base-$b$ digit list of $n$ padded with trailing zeros to length
`max L (Nat.digits b n).length` (least-significant digit first). -/
def paddedBaseDigits (b L n : ℕ) : List ℕ :=
  (List.range (max L (Nat.digits b n).length)).map (baseDigit b n)

theorem paddedBaseDigits_def (b L n : ℕ) :
    paddedBaseDigits b L n =
      (List.range (max L (Nat.digits b n).length)).map (baseDigit b n) := by
  rfl

/-- Evaluating `paddedBaseDigits b L n` in base $b$ recovers $n$ when $2 \le b$. -/
@[simp]
theorem ofDigits_paddedBaseDigits {b : ℕ} (hb : 2 ≤ b) (L n : ℕ) :
    Nat.ofDigits b (paddedBaseDigits b L n) = n := by
  rw [paddedBaseDigits, ofDigits_range_eq_of_zero_from (Nat.le_max_right L _) (baseDigit b n)
    (fun _ hi => baseDigit_eq_zero_of_ge_digits_len hb hi)]
  have hprefix : (List.range (Nat.digits b n).length).map (baseDigit b n) = Nat.digits b n := by
    refine List.ext_getElem (by simp) fun i _ hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [baseDigit_eq_getD_digits hb, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hprefix, Nat.ofDigits_digits]

/-- Every entry of `paddedBaseDigits b L n` is strictly less than $b$ when $0 < b$. -/
theorem mem_paddedBaseDigits_lt {b : ℕ} (hb : 0 < b) (L n d : ℕ)
    (hd : d ∈ paddedBaseDigits b L n) : d < b := by
  rw [paddedBaseDigits, List.mem_map] at hd
  obtain ⟨i, _, rfl⟩ := hd
  exact baseDigit_lt hb n i

/-- Length of `paddedBaseDigits b L n` is at least `L`. -/
theorem le_length_paddedBaseDigits (b L n : ℕ) : L ≤ (paddedBaseDigits b L n).length := by
  simp [paddedBaseDigits]

/-- Length of `paddedBaseDigits b L n` is `max L (Nat.digits b n).length`. -/
@[simp]
theorem length_paddedBaseDigits (b L n : ℕ) :
    (paddedBaseDigits b L n).length = max L (Nat.digits b n).length := by
  simp [paddedBaseDigits]

/-! ### Negative base-$(-b)$ digits for integers -/

/-- Canonical least-significant-first base-$(-b)$ digit expansion of an integer $z \in \mathbb{Z}$
for $2 \le b$, with digits in $\{0, \dots, b - 1\}$ and no trailing zero (empty at $z = 0$). -/
def negBaseDigits (b : ℕ) (z : ℤ) : List ℕ :=
  if 2 ≤ b then PaperLib.Int.negRadixDigitsAux b z else []

/-- For $2 \le b$ and $z \ne 0$, `negBaseDigits b z` coincides with `Int.negRadixDigits b z`. -/
theorem negBaseDigits_eq_negRadixDigits {b : ℕ} (hb : 2 ≤ b) {z : ℤ} (hz : z ≠ 0) :
    negBaseDigits b z = PaperLib.Int.negRadixDigits b z := by
  rw [negBaseDigits, ite_eq_left_iff.mpr fun h => (h hb).elim,
    PaperLib.Int.negRadixDigits_of_ne_zero b hz]

/-- For every base $b$, `negBaseDigits b 0` is empty. -/
@[simp]
theorem negBaseDigits_zero (b : ℕ) : negBaseDigits b 0 = [] := by
  simp [negBaseDigits]

/-- Unfolding equation for `negBaseDigits b z` when $2 \le b$ and $z \ne 0$. -/
theorem negBaseDigits_of_ne_zero {b : ℕ} (hb : 2 ≤ b) {z : ℤ} (hz : z ≠ 0) :
    negBaseDigits b z = (z % (b : ℤ)).toNat :: negBaseDigits b (-(z / (b : ℤ))) := by
  simp [negBaseDigits, hb, PaperLib.Int.negRadixDigitsAux_of_ne_zero (by omega : 1 < b) hz,
    PaperLib.Int.negRadixMod_def, PaperLib.Int.negRadixDiv_def]

/-- Every digit in `negBaseDigits b z` is strictly less than $b$. -/
theorem negBaseDigits_lt_base {b : ℕ} (hb : 2 ≤ b) (z : ℤ) {d : ℕ}
    (hd : d ∈ negBaseDigits b z) : d < b := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp at hd
  · rw [negBaseDigits_eq_negRadixDigits hb hz] at hd
    exact PaperLib.Int.lt_of_mem_negRadixDigits (by omega : 1 < b) hd

private lemma ofDigits_int_cons (b : ℤ) (d : ℕ) (tl : List ℕ) :
    Nat.ofDigits b (d :: tl) = (d : ℤ) + b * Nat.ofDigits b tl := by
  rfl

private lemma ofDigits_int_replicate_zero (b : ℤ) (k : ℕ) :
    Nat.ofDigits b (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ofDigits_int_cons, ih]
    simp

private lemma ofDigits_int_append (b : ℤ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits]
  | cons hd tl ih =>
    rw [List.cons_append, ofDigits_int_cons, ofDigits_int_cons, ih, List.length_cons, pow_succ']
    ring

private lemma ofDigits_int_append_replicate_zero (b : ℤ) (k : ℕ) (l : List ℕ) :
    Nat.ofDigits b (l ++ List.replicate k 0) = Nat.ofDigits b l := by
  rw [ofDigits_int_append, ofDigits_int_replicate_zero, mul_zero, add_zero]

/-- Evaluating `negBaseDigits b z` in base $-b$ recovers $z \in \mathbb{Z}$ for $2 \le b$. -/
@[simp]
theorem ofDigits_negBaseDigits {b : ℕ} (hb : 2 ≤ b) (z : ℤ) :
    Nat.ofDigits (-(b : ℤ)) (negBaseDigits b z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Nat.ofDigits]
  · rw [negBaseDigits_eq_negRadixDigits hb hz]
    exact PaperLib.Int.ofDigits_negRadixDigits (by omega : 1 < b) z

private lemma sum_getD_eq_ofDigits (r : ℤ) (L : List ℕ) :
    ∑ j ∈ Finset.range L.length, (L.getD j 0 : ℤ) * r ^ j = Nat.ofDigits r L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', ofDigits_int_cons, ← ih, Finset.mul_sum]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma append_one_eq_negRadixDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ}
    (hL : ∀ d ∈ L, d < b) :
    L ++ [1] =
      PaperLib.Int.negRadixDigits b (Nat.ofDigits (-(b : ℤ)) L + (-(b : ℤ)) ^ L.length) := by
  let L' := L ++ [1]
  have hmap : (List.range L'.length).map (fun j => L'.getD j 0) = L' := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
  change L' = _
  rw [← hmap]
  refine PaperLib.Int.eq_negRadixDigits_of_sum_eq (by omega : 1 < b) (by simp [L'])
    (fun j hj => ?_) (Or.inr (by simp [L'])) ?_
  · have hmem : L'[j]? = some (L'.getD j 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rcases List.mem_append.mp (List.mem_of_getElem? hmem) with hd | hd
    · exact hL _ hd
    · simp only [List.mem_singleton] at hd
      omega
  · rw [sum_getD_eq_ofDigits, ofDigits_int_append]
    simp [Nat.ofDigits]

/-- Two digit lists of equal length with entries $< b$ having the same base-$(-b)$ evaluation are
equal. -/
theorem ofDigits_neg_inj_of_len_eq {b : ℕ} (hb : 2 ≤ b) {L₁ L₂ : List ℕ}
    (hlen : L₁.length = L₂.length) (h₁ : ∀ d ∈ L₁, d < b) (h₂ : ∀ d ∈ L₂, d < b)
    (heq : Nat.ofDigits (-(b : ℤ)) L₁ = Nat.ofDigits (-(b : ℤ)) L₂) : L₁ = L₂ := by
  have h1 := append_one_eq_negRadixDigits hb h₁
  have h2 := append_one_eq_negRadixDigits hb h₂
  rw [hlen, heq] at h1
  exact (List.append_left_inj [1]).mp (h1.trans h2.symm)

/-- Any digit list $L$ with entries $< b$ whose base-$(-b)$ evaluation is $0$ consists solely of
zeros. -/
theorem eq_zero_of_ofDigits_neg_eq_zero {b : ℕ} (hb : 2 ≤ b) {L : List ℕ}
    (hL : ∀ d ∈ L, d < b) (h0 : Nat.ofDigits (-(b : ℤ)) L = 0) :
    ∀ d ∈ L, d = 0 := by
  have hrep : L = List.replicate L.length 0 :=
    ofDigits_neg_inj_of_len_eq hb (by simp) hL
      (fun d hd => by rw [List.mem_replicate] at hd; omega)
      (h0.trans (ofDigits_int_replicate_zero _ L.length).symm)
  intro d hd
  rw [hrep, List.mem_replicate] at hd
  exact hd.2

/-- The $i$-th base-$(-b)$ digit of $z \in \mathbb{Z}$ (zero beyond the length of
`Int.negRadixDigits b z`). -/
def negBaseDigit (b : ℕ) (z : ℤ) (i : ℕ) : ℕ :=
  (PaperLib.Int.negRadixDigits b z).getD i 0

theorem negBaseDigit_def (b : ℕ) (z : ℤ) (i : ℕ) :
    negBaseDigit b z i = (PaperLib.Int.negRadixDigits b z).getD i 0 := by
  rfl

/-- For $2 \le b$, `negBaseDigit b z i` equals `(negBaseDigits b z).getD i 0`. -/
theorem negBaseDigit_eq_getD_negBaseDigits {b : ℕ} (hb : 2 ≤ b) (z : ℤ) (i : ℕ) :
    negBaseDigit b z i = (negBaseDigits b z).getD i 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · cases i <;> simp [negBaseDigit]
  · rw [negBaseDigit_def, negBaseDigits_eq_negRadixDigits hb hz]

/-- Every base-$(-b)$ digit of $z$ is strictly less than $b$ when $2 \le b$. -/
theorem negBaseDigit_lt {b : ℕ} (hb : 2 ≤ b) (z : ℤ) (i : ℕ) : negBaseDigit b z i < b := by
  rw [negBaseDigit_def, List.getD_eq_getElem?_getD]
  cases h : (PaperLib.Int.negRadixDigits b z)[i]? with
  | none => simp; omega
  | some d =>
    simp only [Option.getD_some]
    exact PaperLib.Int.lt_of_mem_negRadixDigits (by omega : 1 < b) (List.mem_of_getElem? h)

/-- Base-$(-b)$ digits of $z$ vanish for
$i \ge (\mathrm{negBaseDigits}\; b\; z).\mathrm{length}$. -/
theorem negBaseDigit_eq_zero_of_ge {b : ℕ} (z : ℤ) {i : ℕ}
    (hi : (negBaseDigits b z).length ≤ i) : negBaseDigit b z i = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · cases i <;> simp [negBaseDigit]
  · by_cases hb : 2 ≤ b
    · rw [negBaseDigit_eq_getD_negBaseDigits hb, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hi, Option.getD_none]
    · rw [negBaseDigit_def, PaperLib.Int.negRadixDigits_of_ne_zero b hz,
        PaperLib.Int.negRadixDigitsAux_of_le_one (by omega : b ≤ 1)]
      simp

private lemma getD_append_replicate_zero (w : List ℕ) (k i : ℕ) :
    (w ++ List.replicate k 0).getD i 0 = w.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h
  · rfl
  · have hle : w.length ≤ i := Nat.le_of_not_lt h
    rw [List.getElem?_eq_none hle, Option.getD_none, List.getElem?_replicate]
    split_ifs <;> rfl

/-- Any base-$(-b)$ digit list `w` with entries `< b` evaluating to `z` has $i$-th digit equal to
`negBaseDigit b z i` for all $i$. -/
theorem negBaseDigit_eq_getD_of_ofDigits_eq {b : ℕ} (hb : 2 ≤ b) {w : List ℕ}
    (hw : ∀ d ∈ w, d < b) {z : ℤ} (hz : Nat.ofDigits (-(b : ℤ)) w = z) (i : ℕ) :
    negBaseDigit b z i = w.getD i 0 := by
  set r := PaperLib.Int.negRadixDigits b z
  set L := max w.length r.length
  let w₁ := w ++ List.replicate (L - w.length) 0
  let w₂ := r ++ List.replicate (L - r.length) 0
  have hlen : w₁.length = w₂.length := by simp [w₁, w₂, L]
  have h₁ : ∀ d ∈ w₁, d < b := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hw d hd
    · rw [List.mem_replicate] at hd; omega
  have h₂ : ∀ d ∈ w₂, d < b := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact PaperLib.Int.lt_of_mem_negRadixDigits (by omega : 1 < b) hd
    · rw [List.mem_replicate] at hd; omega
  have heq : Nat.ofDigits (-(b : ℤ)) w₁ = Nat.ofDigits (-(b : ℤ)) w₂ := by
    rw [ofDigits_int_append_replicate_zero, ofDigits_int_append_replicate_zero, hz,
      PaperLib.Int.ofDigits_negRadixDigits (by omega : 1 < b) z]
  have hget : w₁.getD i 0 = w₂.getD i 0 := by rw [ofDigits_neg_inj_of_len_eq hb hlen h₁ h₂ heq]
  rw [getD_append_replicate_zero, getD_append_replicate_zero] at hget
  rw [negBaseDigit_def, ← hget]

/-- Padded base-$(-b)$ digit word of length `max L (negBaseDigits b z).length`
for $z \in \mathbb{Z}$. -/
def paddedNegBaseDigits (b L : ℕ) (z : ℤ) : List ℕ :=
  (List.range (max L (negBaseDigits b z).length)).map (negBaseDigit b z)

theorem paddedNegBaseDigits_def (b L : ℕ) (z : ℤ) :
    paddedNegBaseDigits b L z =
      (List.range (max L (negBaseDigits b z).length)).map (negBaseDigit b z) := by
  rfl

/-- Evaluating `paddedNegBaseDigits b L z` in base $-b$ recovers $z$ for $2 \le b$. -/
@[simp]
theorem ofDigits_paddedNegBaseDigits {b : ℕ} (hb : 2 ≤ b) (L : ℕ) (z : ℤ) :
    Nat.ofDigits (-(b : ℤ)) (paddedNegBaseDigits b L z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hrep : paddedNegBaseDigits b L 0 =
    List.replicate (max L (negBaseDigits b 0).length) 0 := by
      refine List.ext_getElem (by simp [paddedNegBaseDigits]) fun i _ _ => ?_
      simp only [paddedNegBaseDigits, List.getElem_map, List.getElem_range, List.getElem_replicate]
      cases i <;> simp [negBaseDigit]
    rw [hrep, ofDigits_int_replicate_zero]
  · set L₀ := (negBaseDigits b z).length
    have hmax : max L L₀ = L₀ + (max L L₀ - L₀) := by omega
    have hsplit : List.range (max L L₀) =
        List.range L₀ ++ (List.range (max L L₀ - L₀)).map (L₀ + ·) := by
      conv_lhs => rw [hmax, List.range_add]
    have hprefix : (List.range L₀).map (negBaseDigit b z) = negBaseDigits b z := by
      refine List.ext_getElem (by simp [L₀]) fun i _ hi2 => ?_
      simp [negBaseDigit_eq_getD_negBaseDigits hb, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2]
    have hsuffix :
        ((List.range (max L L₀ - L₀)).map (L₀ + ·)).map (negBaseDigit b z) =
          List.replicate (max L L₀ - L₀) 0 := by
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact negBaseDigit_eq_zero_of_ge z (by omega)
    rw [paddedNegBaseDigits, hsplit, List.map_append, hprefix, hsuffix,
      ofDigits_int_append_replicate_zero, ofDigits_negBaseDigits hb]

/-! ### Digitwise operators $\ominus_b$, $\oplus_{-b}$, and $\overline{\overline{\alpha}}$ -/

/-- Digitwise base-$b$ subtraction
$\alpha \ominus_b \beta = \sum_{i \ge 0} ((a_i - b_i) \bmod b) b^i$
on non-negative integers $\alpha, \beta \in \mathbb{N}$. -/
def baseSub (b α β : ℕ) : ℕ :=
  let L := max (Nat.digits b α).length (Nat.digits b β).length
  Nat.ofDigits b ((List.range L).map fun i => (baseDigit b α i + b - baseDigit b β i) % b)

theorem baseSub_def (b α β : ℕ) :
    baseSub b α β =
      let L := max (Nat.digits b α).length (Nat.digits b β).length
      Nat.ofDigits b ((List.range L).map fun i => (baseDigit b α i + b - baseDigit b β i) % b) := by
  rfl

/-- Evaluating `baseSub b α β` using any sufficiently long digit window $L$ gives the same value
when $2 \le b$. -/
theorem baseSub_eq_ofDigits_range {b : ℕ} (hb : 2 ≤ b) (α β L : ℕ)
    (hL : max (Nat.digits b α).length (Nat.digits b β).length ≤ L) :
    baseSub b α β =
      Nat.ofDigits b ((List.range L).map fun i => (baseDigit b α i + b - baseDigit b β i) % b) := by
  refine (ofDigits_range_eq_of_zero_from hL _ fun i hi => ?_).symm
  rw [baseDigit_eq_zero_of_ge_digits_len hb (le_trans (Nat.le_max_left _ _) hi),
    baseDigit_eq_zero_of_ge_digits_len hb (le_trans (Nat.le_max_right _ _) hi)]
  simp

/-- Digitwise base-$b$ subtraction on any matching-length base-$b$ digit words `w₁`, `w₂` with
digits `< b` evaluates to `baseSub b (Nat.ofDigits b w₁) (Nat.ofDigits b w₂)`. -/
theorem baseSub_eq_ofDigits_zipWith {b : ℕ} (hb : 2 ≤ b) {w₁ w₂ : List ℕ}
    (hlen : w₁.length = w₂.length) (hw₁ : ∀ d ∈ w₁, d < b) (hw₂ : ∀ d ∈ w₂, d < b) :
    baseSub b (Nat.ofDigits b w₁) (Nat.ofDigits b w₂) =
      Nat.ofDigits b (List.zipWith (fun x y => (x + b - y) % b) w₁ w₂) := by
  set α := Nat.ofDigits b w₁
  set β := Nat.ofDigits b w₂
  have hα_len : (Nat.digits b α).length ≤ w₁.length := by
    rw [Nat.digits_length_le_iff (by omega)]
    exact Nat.ofDigits_lt_base_pow_length (by omega) hw₁
  have hβ_len : (Nat.digits b β).length ≤ w₁.length := by
    rw [Nat.digits_length_le_iff (by omega), hlen]
    exact Nat.ofDigits_lt_base_pow_length (by omega) hw₂
  rw [baseSub_eq_ofDigits_range hb α β w₁.length (max_le hα_len hβ_len)]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
  rw [baseDigit_ofDigits hb hw₁ i, baseDigit_ofDigits hb hw₂ i]
  have hi1' : i < w₁.length := by simpa using hi1
  have hi2' : i < w₂.length := hlen ▸ hi1'
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2']

/-- Negative-base digitwise xor
$\alpha \oplus_{-b} \beta = \sum_{i \ge 0} ((a_i + b_i) \bmod b) b^i$,
combining the base-$(-b)$ digits of $\alpha, \beta \in \mathbb{Z}$ modulo $b$ and evaluating in
positive base $b$. -/
def negBaseXor (b : ℕ) (α β : ℤ) : ℕ :=
  let L := max (negBaseDigits b α).length (negBaseDigits b β).length
  Nat.ofDigits b ((List.range L).map fun i => (negBaseDigit b α i + negBaseDigit b β i) % b)

theorem negBaseXor_def (b : ℕ) (α β : ℤ) :
    negBaseXor b α β =
      let L := max (negBaseDigits b α).length (negBaseDigits b β).length
      Nat.ofDigits b
        ((List.range L).map fun i => (negBaseDigit b α i + negBaseDigit b β i) % b) := by
  rfl

/-- Evaluating `negBaseXor b α β` using any sufficiently long digit window $L$ gives the same
value. -/
theorem negBaseXor_eq_ofDigits_range (b : ℕ) (α β : ℤ) (L : ℕ)
    (hL : max (negBaseDigits b α).length (negBaseDigits b β).length ≤ L) :
    negBaseXor b α β =
      Nat.ofDigits b
        ((List.range L).map fun i => (negBaseDigit b α i + negBaseDigit b β i) % b) := by
  refine (ofDigits_range_eq_of_zero_from hL _ fun i hi => ?_).symm
  rw [negBaseDigit_eq_zero_of_ge α (le_trans (Nat.le_max_left _ _) hi),
    negBaseDigit_eq_zero_of_ge β (le_trans (Nat.le_max_right _ _) hi)]
  simp

/-- For $2 \le b$, `negBaseXor b α β` coincides with the base-$b$ evaluation of the digitwise
sum mod $b$ of any equal-length base-$(-b)$ digit lists `w₁`, `w₂` evaluating to `α` and `β`. -/
theorem negBaseXor_eq_ofDigits_zipWith {b : ℕ} (hb : 2 ≤ b) {w₁ w₂ : List ℕ}
    (hlen : w₁.length = w₂.length) (hw₁ : ∀ d ∈ w₁, d < b) (hw₂ : ∀ d ∈ w₂, d < b)
    {α β : ℤ} (hα : Nat.ofDigits (-(b : ℤ)) w₁ = α) (hβ : Nat.ofDigits (-(b : ℤ)) w₂ = β) :
    negBaseXor b α β = Nat.ofDigits b (List.zipWith (fun x y => (x + y) % b) w₁ w₂) := by
  set L₀ := max (negBaseDigits b α).length (negBaseDigits b β).length
  set L := max w₁.length L₀
  have hrange :
      Nat.ofDigits b ((List.range L).map fun i => (negBaseDigit b α i + negBaseDigit b β i) % b) =
        Nat.ofDigits b (List.zipWith (fun x y => (x + y) % b) w₁ w₂) := by
    rw [ofDigits_range_eq_of_zero_from (Nat.le_max_left w₁.length L₀) _ fun i hi => ?_]
    · congr 1
      refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
      rw [negBaseDigit_eq_getD_of_ofDigits_eq hb hw₁ hα i,
        negBaseDigit_eq_getD_of_ofDigits_eq hb hw₂ hβ i]
      have hi1' : i < w₁.length := by simpa using hi1
      have hi2' : i < w₂.length := hlen ▸ hi1'
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1',
        List.getElem?_eq_getElem hi2']
    · rw [negBaseDigit_eq_getD_of_ofDigits_eq hb hw₁ hα i,
        negBaseDigit_eq_getD_of_ofDigits_eq hb hw₂ hβ i,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hi, List.getElem?_eq_none (hlen ▸ hi)]
      simp
  rw [negBaseXor_eq_ofDigits_range b α β L (Nat.le_max_right _ _), hrange]

/-- Every base-$b$ digit of `negBaseXor b α β` is `(negBaseDigit b α i + negBaseDigit b β i) % b`
when $2 \le b$. -/
theorem baseDigit_negBaseXor {b : ℕ} (hb : 2 ≤ b) (α β : ℤ) (i : ℕ) :
    baseDigit b (negBaseXor b α β) i = (negBaseDigit b α i + negBaseDigit b β i) % b := by
  set L := max (max (negBaseDigits b α).length (negBaseDigits b β).length) (i + 1)
  rw [negBaseXor_eq_ofDigits_range b α β L (Nat.le_max_left _ _),
    baseDigit_ofDigits hb (fun d hd => by
      rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
      exact Nat.mod_lt _ (by omega)) i,
    getD_range_map L _ (by omega)]

/-- The digitwise clamp $\overline{\overline{\alpha}} = \sum_{i \ge 0} \min(a_i, 1) b^i$ on base-$b$
digits of $\alpha \in \mathbb{N}$. -/
def digitClampOne (b α : ℕ) : ℕ :=
  Nat.ofDigits b ((List.range (Nat.digits b α).length).map fun i => min (baseDigit b α i) 1)

theorem digitClampOne_def (b α : ℕ) :
    digitClampOne b α =
      Nat.ofDigits b
        ((List.range (Nat.digits b α).length).map fun i => min (baseDigit b α i) 1) := by
  rfl

/-- Evaluating `digitClampOne b α` using any window
$L \ge (\mathrm{Nat.digits}\; b\; \alpha).\mathrm{length}$ gives the same value when $2 \le b$. -/
theorem digitClampOne_eq_ofDigits_range {b : ℕ} (hb : 2 ≤ b) (α L : ℕ)
    (hL : (Nat.digits b α).length ≤ L) :
    digitClampOne b α =
      Nat.ofDigits b ((List.range L).map fun i => min (baseDigit b α i) 1) := by
  refine (ofDigits_range_eq_of_zero_from hL _ fun i hi => ?_).symm
  rw [baseDigit_eq_zero_of_ge_digits_len hb hi]
  simp

/-- Evaluating `digitClampOne b (Nat.ofDigits b w)` on any valid digit list `w` with entries `< b`
coincides with clamping each entry of `w` via `min · 1` when $2 \le b$. -/
theorem digitClampOne_eq_ofDigits_map {b : ℕ} (hb : 2 ≤ b) {w : List ℕ}
    (hw : ∀ d ∈ w, d < b) :
    digitClampOne b (Nat.ofDigits b w) = Nat.ofDigits b (w.map fun d => min d 1) := by
  have hlen : (Nat.digits b (Nat.ofDigits b w)).length ≤ w.length := by
    rw [Nat.digits_length_le_iff (by omega)]
    exact Nat.ofDigits_lt_base_pow_length (by omega) hw
  rw [digitClampOne_eq_ofDigits_range hb (Nat.ofDigits b w) w.length hlen]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [baseDigit_ofDigits hb hw i]
  have hi' : i < w.length := by simpa using hi1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- Every base-$b$ digit of `digitClampOne b α` is `min (baseDigit b α i) 1` when $2 \le b$. -/
theorem baseDigit_digitClampOne {b : ℕ} (hb : 2 ≤ b) (α i : ℕ) :
    baseDigit b (digitClampOne b α) i = min (baseDigit b α i) 1 := by
  set L := max (Nat.digits b α).length (i + 1)
  rw [digitClampOne_eq_ofDigits_range hb α L (Nat.le_max_left _ _),
    baseDigit_ofDigits hb (fun d hd => by
      rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
      omega) i,
    getD_range_map L _ (by omega)]

/-! ### Specialization to base $b = 2$ and bitwise exclusive-or -/

/-- In base $2$, every digit is $0$ or $1$, so $\overline{\overline{\alpha}} = \alpha$. -/
@[simp]
theorem digitClampOne_two (α : ℕ) : digitClampOne 2 α = α := by
  have hmap :
      ((List.range (Nat.digits 2 α).length).map fun i => min (baseDigit 2 α i) 1) =
        paddedBaseDigits 2 0 α := by
    rw [paddedBaseDigits, Nat.zero_max]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hd : baseDigit 2 α i < 2 := baseDigit_lt (by omega) α i
    omega
  rw [digitClampOne, hmap, ofDigits_paddedBaseDigits (by omega)]

/-- In base $2$, digitwise subtraction $\alpha \ominus_2 \beta$ coincides with bitwise exclusive-or
`Nat.xor α β`. -/
theorem baseSub_two_eq_xor (α β : ℕ) : baseSub 2 α β = Nat.xor α β := by
  set L := max (Nat.digits 2 α).length (Nat.digits 2 β).length
  let w := (List.range L).map fun j => (baseDigit 2 α j + 2 - baseDigit 2 β j) % 2
  have hw : ∀ d ∈ w, d < 2 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
    exact Nat.mod_lt _ (by omega)
  have htestBit (x i : ℕ) : x.testBit i = decide (baseDigit 2 x i = 1) := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, baseDigit]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have hsub : baseSub 2 α β = Nat.ofDigits 2 w := rfl
  rw [hsub]
  refine Nat.eq_of_testBit_eq fun i => ?_
  change (Nat.ofDigits 2 w).testBit i = (α ^^^ β).testBit i
  rw [Nat.testBit_xor, htestBit, htestBit, htestBit, baseDigit_ofDigits (by omega) hw i]
  by_cases hi : i < L
  · rw [getD_range_map L _ hi]
    have ha : baseDigit 2 α i < 2 := baseDigit_lt (by omega) α i
    have hb : baseDigit 2 β i < 2 := baseDigit_lt (by omega) β i
    rcases (by omega : baseDigit 2 α i = 0 ∨ baseDigit 2 α i = 1) with ha0 | ha1 <;>
      rcases (by omega : baseDigit 2 β i = 0 ∨ baseDigit 2 β i = 1) with hb0 | hb1 <;>
      simp [*]
  · have hLi : L ≤ i := Nat.le_of_not_lt hi
    have hle : w.length ≤ i := by simpa [w] using hLi
    have hget : w.getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    have ha0 : baseDigit 2 α i = 0 :=
      baseDigit_eq_zero_of_ge_digits_len (by omega) (le_trans (Nat.le_max_left _ _) hLi)
    have hb0 : baseDigit 2 β i = 0 :=
      baseDigit_eq_zero_of_ge_digits_len (by omega) (le_trans (Nat.le_max_right _ _) hLi)
    rw [hget, ha0, hb0]
    simp

/-- At $b = 2$, $\overline{\overline{(3n) \ominus_2 n}}$ equals $n \oplus (3n)$. -/
theorem digitClampOne_baseSub_two (n : ℕ) :
    digitClampOne 2 (baseSub 2 (3 * n) n) = Nat.xor n (3 * n) := by
  rw [digitClampOne_two, baseSub_two_eq_xor]
  exact Nat.xor_comm (3 * n) n

/-! ### Impossibility of digit-$0$-only expansions at base $b = 1$ -/

private lemma ofDigits_one_eq_zero_of_lt_one :
    ∀ L : List ℕ, (∀ d ∈ L, d < 1) → Nat.ofDigits 1 L = 0
  | [], _ => rfl
  | d :: tl, hL => by
    have hd : d = 0 := Nat.lt_one_iff.mp (hL d List.mem_cons_self)
    rw [Nat.ofDigits_cons, hd,
      ofDigits_one_eq_zero_of_lt_one tl (fun x hx => hL x (List.mem_cons_of_mem d hx))]

private lemma ofDigits_neg_one_eq_zero_of_lt_one :
    ∀ L : List ℕ, (∀ d ∈ L, d < 1) → Nat.ofDigits (-1 : ℤ) L = 0
  | [], _ => rfl
  | d :: tl, hL => by
    have hd : d = 0 := Nat.lt_one_iff.mp (hL d List.mem_cons_self)
    rw [ofDigits_int_cons, hd,
      ofDigits_neg_one_eq_zero_of_lt_one tl (fun x hx => hL x (List.mem_cons_of_mem d hx))]
    simp

/-- When $b = 1$, every base-$1$ word with digits in $\{0, \dots, b - 1\} = \{0\}$ evaluates to
$0$, so no positive integer $n$ has such a representation. -/
theorem not_exists_ofDigits_one_eq_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ ∃ L : List ℕ, (∀ d ∈ L, d < 1) ∧ Nat.ofDigits 1 L = n := by
  rintro ⟨L, hL, heq⟩
  have hzero := ofDigits_one_eq_zero_of_lt_one L hL
  omega

/-- When $b = 1$, every base-$(-1)$ word with digits in $\{0, \dots, b - 1\} = \{0\}$ evaluates to
$0$, so no nonzero integer $z$ has such a representation. -/
theorem not_exists_ofDigits_neg_one_eq_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    ¬ ∃ L : List ℕ, (∀ d ∈ L, d < 1) ∧ Nat.ofDigits (-1 : ℤ) L = z := by
  rintro ⟨L, hL, heq⟩
  have hzero := ofDigits_neg_one_eq_zero_of_lt_one L hL
  omega

end Papers.arxiv_2506_09509
