module

/- Source paper attribution (adapted work):
Title: Finite Version of the q-Analogue of de Finetti's Theorem
Authors: Adyan Dordzhiev
Source: arXiv:2506.01176 (v1), https://arxiv.org/abs/2506.01176
Copyright: Copyright (c) 2025 Adyan Dordzhiev
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.Exchangeability.BinaryPolya
public import PaperLib.Probability.Exchangeability.FiniteExtendability
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Probability.Process.PathLaw.FinitaryAction

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Ergodic
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Finite and Infinite $q$-Exchangeability, Word Inversions, and Extreme Measures

This module formalizes Section 1, Section 2.1, Section 2.3(2), Proposition 2.3.2(1), and the
`inv`/`coinv` discrepancy counterexamples for `arXiv:2506.01176v1` (*Finite Version of the
$q$-Analogue of de Finetti's Theorem*, Adyan Dordzhiev) inside
`namespace Papers.arxiv_2506_01176`.

## Main declarations

* `intQBinom`, `qPochhammerInf`, `qInt_eq_one_sub_pow_div`, `qBinom_eq_qFactorial_div`,
  `tendsto_qPochhammer_qPochhammerInf`
* `boolBit`, `wordInv`, `wordCoinv`, `splitBoolWord`, `wordInv_add_wordCoinv`,
  `wordInv_sub_wordInv_comp_swap`, `wordCoinv_append_splitBoolWord`
* `sum_pow_wordInv_eq_qBinom`, `sum_pow_wordCoinv_eq_qBinom`
* `IsQExchangeable`, `IsQExchangeable.map_prefix`, `IsQExchangeableInf`, `finitaryInvDiff`,
  `isQExchangeableInf_iff_finitaryPerm_withDensity`
* `extremeQMeasure`, `eq_sum_extremeQMeasure`,
  `extremePoints_qExchangeable_probabilityMeasures`,
  `extremeQMeasure_map_prefix_real_splitBoolWord`
* `printedExtremeQMeasure`, `not_isQExchangeable_printedExtremeQMeasure`,
  `printedExtremeQMeasure_map_prefix_ne_first_computation`

## Source correspondence

* `main.tex` (`arXiv:2506.01176v1`), Section 1: `IsQExchangeableInf`,
  `isQExchangeableInf_iff_forall_prefix`,
  `isQExchangeableInf_one_iff`.
* `main.tex` (`arXiv:2506.01176v1`), Section 2.1:
  `qInt_eq_one_sub_pow_div`, `qBinom_eq_qFactorial_div`, `intQBinom`, `qPochhammerInf`,
  `tendsto_qPochhammer_qPochhammerInf`, `wordInv`, `wordCoinv`, `splitBoolWord`,
  `wordInv_add_wordCoinv`, `IsQExchangeable`, `isQExchangeable_succ_iff_adjacent_swap`,
  `isQExchangeable_iff_real_singleton_eq_splitBoolWord`, `finitaryInvDiff`,
  `isQExchangeableInf_iff_finitaryPerm_withDensity`, `sum_pow_wordInv_eq_qBinom`,
  `sum_pow_wordCoinv_eq_qBinom`.
* `main.tex` (`arXiv:2506.01176v1`), Section 2.3:
  `extremeQMeasure`, `eq_sum_extremeQMeasure`, `extremePoints_qExchangeable_probabilityMeasures`,
  `wordCoinv_append_splitBoolWord`, `extremeQMeasure_map_prefix_real_splitBoolWord`.

## Formalization Notes

* **Inversion versus co-inversion exponent relative to $s_{n,k}$** (`arXiv:2506.01176v1`, Eq.
  (2.1.2), Proposition 2.3.1(2), and Proposition 2.3.2 proof):
  Under `\label{def:q_exch}` and `\label{def:fin_q_ex}`, swapping $(1, 0)$ to $(0, 1)$ multiplies
  mass by $q^1$, while $\mathrm{inv}(s_{n, k}) = k(n - k)$ and $\mathrm{inv} + \mathrm{coinv} =
  k(n - k)$ on $C_{n, k}$. Thus $\mathbb{P}(\omega) = q^{\mathrm{coinv}(\omega)}
  \mathbb{P}(s_{n, k})$ and `extremeQMeasure` carries weight
  $q^{\mathrm{coinv}(\omega)} / \binom{n}{k}_q$. The literal $\mathrm{inv}$-weighted measure
  `printedExtremeQMeasure` fails $q$-exchangeability and Proposition 2.3.2(1) for all $q \in (0, 1)$
  at $(n, k) = (2, 1)$ (`not_isQExchangeable_printedExtremeQMeasure`,
  `printedExtremeQMeasure_map_prefix_ne_first_computation`).
-/

@[expose] public section

namespace Papers.arxiv_2506_01176

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Real $q$-analogue ratio bridges, integer $q$-binomials, and $(x; q)_\infty$ -/

section QAnalogueBridges

private lemma qInt_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 0 ≤ QAnalogue.qInt q m := by
  rw [QAnalogue.qInt_def]; exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq i

private lemma qInt_pos {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : 1 ≤ m) : 0 < QAnalogue.qInt q m :=
  QAnalogue.qInt_def q m ▸ Finset.sum_pos (fun i _ ↦ pow_pos hq i) ⟨0, Finset.mem_range.mpr hm⟩

private lemma qFactorial_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [QAnalogue.qFactorial_succ]; exact mul_pos ih (qInt_pos hq (Nat.succ_pos n))

private lemma qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) : 0 ≤ QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k; · simp
    rw [QAnalogue.qBinom_succ_succ]
    exact add_nonneg (mul_nonneg (pow_nonneg hq _) (ih _)) (ih _)

private lemma qBinom_pos {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    0 < QAnalogue.qBinom q n k := by
  have hprod := QAnalogue.qBinom_mul_qFactorial q hk
  have hden := mul_pos (qFactorial_pos hq k) (qFactorial_pos hq (n - k))
  exact pos_of_mul_pos_left (hprod.symm ▸ qFactorial_pos hq n) hden.le

/-- Geometric-sum ratio formula $[n]_q = (1 - q^n) / (1 - q)$ for $q \in \mathbb{R}$, $q \ne 1$. -/
theorem qInt_eq_one_sub_pow_div {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    QAnalogue.qInt q n = (1 - q ^ n) / (1 - q) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq.symm), mul_comm]; exact QAnalogue.one_sub_mul_qInt q n

/-- Factorial ratio formula $\binom{n}{k}_q = [n]_q! / ([k]_q! [n - k]_q!)$ for $q > 0$ and
$k \le n$. -/
theorem qBinom_eq_qFactorial_div {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom q n k =
      QAnalogue.qFactorial q n / (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k)) := by
  rw [eq_div_iff (mul_pos (qFactorial_pos hq k) (qFactorial_pos hq (n - k))).ne']
  exact QAnalogue.qBinom_mul_qFactorial q hk

/-- Gaussian $q$-binomial with integer lower index $k \in \mathbb{Z}$, equal to
`QAnalogue.qBinom q n k.toNat` for $k \ge 0$ and `0` for $k < 0$. -/
def intQBinom {A : Type*} [Semiring A] (q : A) (n : ℕ) (k : ℤ) : A :=
  if 0 ≤ k then QAnalogue.qBinom q n k.toNat else 0

/-- Definitional unfolding of `intQBinom`. -/
theorem intQBinom_def {A : Type*} [Semiring A] (q : A) (n : ℕ) (k : ℤ) :
    intQBinom q n k = if 0 ≤ k then QAnalogue.qBinom q n k.toNat else 0 := rfl

/-- On natural-number lower indices, `intQBinom` agrees with `QAnalogue.qBinom`. -/
@[simp, grind =] theorem intQBinom_natCast {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    intQBinom q n (k : ℤ) = QAnalogue.qBinom q n k := by simp [intQBinom_def]

/-- Evaluation `intQBinom q n 0 = 1`. -/
@[simp, grind =] theorem intQBinom_zero_right {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    intQBinom q n 0 = 1 := by simp [intQBinom_def]

/-- For $k < 0$, `intQBinom q n k = 0`. -/
@[simp, grind =] theorem intQBinom_of_neg {A : Type*} [Semiring A] (q : A) (n : ℕ) {k : ℤ}
    (hk : k < 0) : intQBinom q n k = 0 := by rw [intQBinom_def, ite_eq_right (not_le.mpr hk)]

/-- For $k > n$ in `ℤ`, `intQBinom q n k = 0`. -/
theorem intQBinom_eq_zero_of_gt {A : Type*} [Semiring A] (q : A) {n : ℕ} {k : ℤ}
    (hk : (n : ℤ) < k) : intQBinom q n k = 0 := by
  rw [intQBinom_def]; split_ifs; · exact QAnalogue.qBinom_eq_zero_of_lt q (by omega)
  rfl

/-- For $q \ge 0$ in `ℝ`, `intQBinom q n k` is nonnegative. -/
theorem intQBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (k : ℤ) : 0 ≤ intQBinom q n k := by
  rw [intQBinom_def]; split_ifs; · exact qBinom_nonneg hq n k.toNat
  exact le_refl 0

/-- The infinite real $q$-Pochhammer symbol $(x; q)_\infty = \prod_{i = 0}^\infty (1 - x q^i)$. -/
noncomputable def qPochhammerInf (x q : ℝ) : ℝ := ∏' i : ℕ, (1 - x * q ^ i)

/-- Definitional unfolding of `qPochhammerInf`. -/
theorem qPochhammerInf_def (x q : ℝ) : qPochhammerInf x q = ∏' i : ℕ, (1 - x * q ^ i) := rfl

/-- Evaluation $(0; q)_\infty = 1$. -/
@[simp, grind =] theorem qPochhammerInf_zero_left (q : ℝ) : qPochhammerInf 0 q = 1 := by
  simp [qPochhammerInf_def]

/-- Evaluation $(x; 0)_\infty = 1 - x$. -/
@[simp, grind =] theorem qPochhammerInf_zero_right (x : ℝ) : qPochhammerInf x 0 = 1 - x := by
  rw [qPochhammerInf_def, show (fun i : ℕ ↦ 1 - x * (0 : ℝ) ^ i) =
      fun i : ℕ ↦ if i = 0 then 1 - x else 1 by
    ext i; rcases eq_or_ne i 0 with rfl | hi <;> simp [*, zero_pow]]
  exact (hasProd_ite_eq (0 : ℕ) (1 - x)).tprod_eq

/-- For $|q| < 1$, the sequence $i \mapsto 1 - x q^i$ is unconditionally multipliable in `ℝ`. -/
theorem multipliable_one_sub_mul_pow (x : ℝ) {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun i : ℕ ↦ 1 - x * q ^ i) := by
  have hsum : Summable (fun i : ℕ ↦ -(x * q ^ i)) :=
    ((summable_geometric_iff_norm_lt_one.mpr (by simpa using hq)).mul_left x).neg
  simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsum

/-- For $|q| < 1$, $i \mapsto 1 - x q^i$ has infinite product `qPochhammerInf x q`. -/
theorem hasProd_qPochhammerInf (x : ℝ) {q : ℝ} (hq : |q| < 1) :
    HasProd (fun i : ℕ ↦ 1 - x * q ^ i) (qPochhammerInf x q) :=
  (multipliable_one_sub_mul_pow x hq).hasProd

/-- For $|q| < 1$, $(x; q)_n \to (x; q)_\infty$ as $n \to \infty$. -/
theorem tendsto_qPochhammer_qPochhammerInf (x : ℝ) {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun n ↦ QAnalogue.qPochhammer x q n) atTop (𝓝 (qPochhammerInf x q)) :=
  (funext fun n ↦ QAnalogue.qPochhammer_def x q n) ▸ (hasProd_qPochhammerInf x hq).tendsto_prod_nat

/-- Finite-prefix factorization $(x; q)_\infty = (x; q)_n (x q^n; q)_\infty$ for $|q| < 1$. -/
theorem qPochhammerInf_eq_qPochhammer_mul (x : ℝ) {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    qPochhammerInf x q = QAnalogue.qPochhammer x q n * qPochhammerInf (x * q ^ n) q := by
  have hfun : (fun i : ℕ ↦ 1 - x * q ^ (i + n)) = fun i : ℕ ↦ 1 - x * q ^ n * q ^ i :=
    funext fun _ ↦ by ring
  rw [qPochhammerInf_def, QAnalogue.qPochhammer_def, qPochhammerInf_def,
    ← (hfun ▸ multipliable_one_sub_mul_pow (x * q ^ n) hq :
      Multipliable fun i ↦ 1 - x * q ^ (i + n)).prod_mul_tprod_nat_mul', hfun]

end QAnalogueBridges

/-! ### 2. Binary word inversions, co-inversions, and the canonical split word $s_{n,k}$ -/

section WordInversions

/-- Integer bit readout mapping `true` to `1` and `false` to `0`. -/
def boolBit (b : Bool) : ℤ := if b then 1 else 0

/-- Definitional unfolding of `boolBit`. -/
theorem boolBit_def (b : Bool) : boolBit b = if b then 1 else 0 := rfl

/-- Evaluation `boolBit true = 1`. -/
@[simp, grind =] theorem boolBit_true : boolBit true = 1 := rfl
/-- Evaluation `boolBit false = 0`. -/
@[simp, grind =] theorem boolBit_false : boolBit false = 0 := rfl

/-- Number of inversions $\mathrm{inv}(w) = |\{(i, j) : i < j \text{ and } w_i > w_j\}|$. -/
def wordInv {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1).card

/-- Definitional unfolding of `wordInv`. -/
theorem wordInv_def {n : ℕ} (w : Fin n → Bool) :
    wordInv w = (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1).card := rfl

/-- The empty word has zero inversions. -/
@[simp, grind =] theorem wordInv_zero (w : Fin 0 → Bool) : wordInv w = 0 := by simp [wordInv_def]

/-- `wordInv w` counts pairs `i < j` with `w i = true` and `w j = false`. -/
theorem wordInv_eq_card_true_false {n : ℕ} (w : Fin n → Bool) :
    wordInv w = (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w p.1 = true ∧ w p.2 = false).card := by
  have hb : ∀ a b : Bool, (b < a) ↔ (a = true ∧ b = false) := by decide
  simp only [wordInv_def, hb]

/-- Number of co-inversions $\mathrm{coinv}(w) = |\{(i, j) : i < j \text{ and } w_i < w_j\}|$. -/
def wordCoinv {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.1 < w p.2).card

/-- Definitional unfolding of `wordCoinv`. -/
theorem wordCoinv_def {n : ℕ} (w : Fin n → Bool) :
    wordCoinv w = (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.1 < w p.2).card :=
  rfl

/-- The empty word has zero co-inversions. -/
@[simp, grind =] theorem wordCoinv_zero (w : Fin 0 → Bool) : wordCoinv w = 0 := by
  simp [wordCoinv_def]

/-- `wordCoinv w` counts pairs `i < j` with `w i = false` and `w j = true`. -/
theorem wordCoinv_eq_card_false_true {n : ℕ} (w : Fin n → Bool) :
    wordCoinv w = (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w p.1 = false ∧ w p.2 = true).card := by
  have hb : ∀ a b : Bool, (a < b) ↔ (a = false ∧ b = true) := by decide
  simp only [wordCoinv_def, hb]

private lemma trueCount_comp_finCast {m n : ℕ} (h : m = n) (w : Fin n → Bool) :
    trueCount (w ∘ Fin.cast h) = trueCount w := by subst h; rfl

/-- Reindexing along `Fin.cast` preserves `wordInv`. -/
@[simp, grind =] theorem wordInv_comp_finCast {m n : ℕ} (h : m = n) (w : Fin n → Bool) :
    wordInv (w ∘ Fin.cast h) = wordInv w := by subst h; rfl

/-- Reindexing along `Fin.cast` preserves `wordCoinv`. -/
@[simp, grind =] theorem wordCoinv_comp_finCast {m n : ℕ} (h : m = n) (w : Fin n → Bool) :
    wordCoinv (w ∘ Fin.cast h) = wordCoinv w := by subst h; rfl

private lemma card_lt_pair_snoc {n : ℕ} (R : Bool → Bool → Prop) [DecidableRel R]
    (w : Fin n → Bool) (b : Bool) :
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
        p.1 < p.2 ∧ R (Fin.snoc (α := fun _ ↦ Bool) w b p.1)
          (Fin.snoc (α := fun _ ↦ Bool) w b p.2)).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ R (w p.1) (w p.2)).card +
        (Finset.univ.filter fun i : Fin n ↦ R (w i) b).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, true_and, lt_self_iff_false, false_and, ↓reduceIte, add_zero,
    Finset.sum_add_distrib]
  have hlast : (∑ x : Fin n, if Fin.last n < x.castSucc ∧ R b (w x) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ (Fin.castSucc_lt_last x).not_gt h.1
  rw [hlast, add_zero]

/-- Recurrence for `wordInv` under `Fin.snoc`. -/
@[simp, grind =] theorem wordInv_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    wordInv (Fin.snoc w b) = wordInv w + if b then 0 else trueCount w := by
  rw [wordInv_def, wordInv_def, card_lt_pair_snoc (fun x y ↦ y < x) w b]
  cases b
  · have hb : ∀ a : Bool, (false < a) ↔ (a = true) := by decide
    simp [hb, ← trueCount_def]
  · simp

/-- Recurrence for `wordCoinv` under `Fin.snoc`. -/
@[simp, grind =] theorem wordCoinv_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    wordCoinv (Fin.snoc w b) = wordCoinv w + if b then n - trueCount w else 0 := by
  rw [wordCoinv_def, wordCoinv_def, card_lt_pair_snoc (· < ·) w b]
  cases b
  · simp
  · have hb : ∀ a : Bool, (a < true) ↔ (a = false) := by decide
    simp [hb, card_filter_false_eq_sub_trueCount]

/-- Partition of discordant pairs: `wordInv w + wordCoinv w = trueCount w * (n - trueCount w)`. -/
theorem wordInv_add_wordCoinv {n : ℕ} (w : Fin n → Bool) :
    wordInv w + wordCoinv w = trueCount w * (n - trueCount w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fin.snoc_init_self w]; set u : Fin n → Bool := Fin.init w
    have hle := trueCount_le u; have hih := ih u
    rw [wordInv_snoc, wordCoinv_snoc, trueCount_snoc]
    cases w (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [show n + 1 - trueCount u = n - trueCount u + 1 by omega, mul_add, mul_one, ← hih]; omega
    · simp only [↓reduceIte, add_zero]
      rw [show n + 1 - (trueCount u + 1) = n - trueCount u by omega, add_mul, one_mul, ← hih]; omega

/-- The canonical split word $s_{n,k} = (1, \dots, 1, 0, \dots, 0)$ of length `n`. -/
def splitBoolWord (n k : ℕ) : Fin n → Bool := fun i ↦ decide (i.val < k)

/-- Definitional unfolding of `splitBoolWord`. -/
theorem splitBoolWord_def (n k : ℕ) : splitBoolWord n k = fun i ↦ decide (i.val < k) := rfl

/-- Coordinatewise evaluation of `splitBoolWord n k`. -/
@[simp, grind =] theorem splitBoolWord_apply (n k : ℕ) (i : Fin n) :
    splitBoolWord n k i = decide (i.val < k) := rfl

/-- Agreement of `splitBoolWord (k + r) k` with `canonicalSplitWord k r`. -/
theorem splitBoolWord_add_eq_canonicalSplitWord (k r : ℕ) :
    splitBoolWord (k + r) k = canonicalSplitWord k r := by ext i; simp [canonicalSplitWord_apply]

/-- For `k ≤ n`, `splitBoolWord n k` agrees with `canonicalSplitWord k (n - k)` up to `Fin.cast`. -/
theorem splitBoolWord_eq_canonicalSplitWord_comp_cast {n k : ℕ} (hk : k ≤ n) :
    splitBoolWord n k = canonicalSplitWord k (n - k) ∘ Fin.cast (Nat.add_sub_of_le hk).symm := by
  ext i; simp [canonicalSplitWord_apply]

/-- For `k ≤ n`, `splitBoolWord n k` has `k` ones. -/
@[simp, grind =] theorem trueCount_splitBoolWord {n k : ℕ} (hk : k ≤ n) :
    trueCount (splitBoolWord n k) = k := by
  rw [splitBoolWord_eq_canonicalSplitWord_comp_cast hk, trueCount_comp_finCast,
    trueCount_canonicalSplitWord]

/-- `splitBoolWord n k` has zero co-inversions. -/
@[simp, grind =] theorem wordCoinv_splitBoolWord (n k : ℕ) : wordCoinv (splitBoolWord n k) = 0 := by
  rw [wordCoinv_eq_card_false_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨i, j⟩ _; simp only [splitBoolWord_apply, decide_eq_false_iff_not, decide_eq_true_eq,
    not_and]
  exact fun hij hni hjlt ↦ hni (lt_trans (Fin.lt_def.mp hij) hjlt)

/-- For `k ≤ n`, `splitBoolWord n k` has `k * (n - k)` inversions. -/
@[simp, grind =] theorem wordInv_splitBoolWord {n k : ℕ} (hk : k ≤ n) :
    wordInv (splitBoolWord n k) = k * (n - k) := by
  have h := wordInv_add_wordCoinv (splitBoolWord n k)
  rwa [wordCoinv_splitBoolWord, add_zero, trueCount_splitBoolWord hk] at h

/-- `splitBoolWord n (trueCount w)` maximizes `wordInv` among words with the same `trueCount`. -/
theorem wordInv_le_wordInv_splitBoolWord {n : ℕ} (w : Fin n → Bool) :
    wordInv w ≤ wordInv (splitBoolWord n (trueCount w)) := by
  rw [wordInv_splitBoolWord (trueCount_le w), ← wordInv_add_wordCoinv w]
  exact Nat.le_add_right _ _

/-- The deficit `wordInv (splitBoolWord n (trueCount w)) - wordInv w` equals `wordCoinv w`. -/
theorem wordInv_splitBoolWord_sub_wordInv {n : ℕ} (w : Fin n → Bool) :
    (wordInv (splitBoolWord n (trueCount w)) : ℤ) - (wordInv w : ℤ) = wordCoinv w := by
  have h := wordInv_add_wordCoinv w
  rw [wordInv_splitBoolWord (trueCount_le w), ← h]; omega

/-- Adjacent swap formula for `wordInv`: swapping `i.castSucc` and `i.succ` changes `wordInv` by
`boolBit (w i.castSucc) - boolBit (w i.succ)`. -/
theorem wordInv_sub_wordInv_comp_swap {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin n) :
    (wordInv w : ℤ) - (wordInv (w ∘ ⇑(Equiv.swap i.castSucc i.succ)) : ℤ) =
      boolBit (w i.castSucc) - boolBit (w i.succ) := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rw [← Fin.snoc_init_self w]
    set u : Fin (m + 1) → Bool := Fin.init w; set b : Bool := w (Fin.last (m + 1))
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [← Fin.snoc_init_self u]
      set v : Fin m → Bool := Fin.init u; set a : Bool := u (Fin.last m)
      have hswap : (Fin.snoc (Fin.snoc v a) b) ∘
          ⇑(Equiv.swap (Fin.last m).castSucc (Fin.last m).succ) = Fin.snoc (Fin.snoc v b) a := by
        ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
        · rw [Function.comp_apply, ← Fin.succ_last m, Equiv.swap_apply_right]; simp
        · refine Fin.lastCases ?_ (fun s ↦ ?_) r
          · rw [Function.comp_apply, Equiv.swap_apply_left, Fin.succ_last]; simp
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
              (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last s))
              ((Fin.succ_last m).symm ▸ Fin.castSucc_ne_last _)]; simp
      have h1 : Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) v a) b
          (Fin.last m).castSucc = a := by simp
      have h2 : Fin.snoc (α := fun _ ↦ Bool) (Fin.snoc (α := fun _ ↦ Bool) v a) b
          (Fin.last m).succ = b := by rw [Fin.succ_last]; simp
      rw [hswap, h1, h2]; cases a <;> cases b <;> simp [boolBit_def]
    · have hswap : (Fin.snoc u b) ∘ ⇑(Equiv.swap j.castSucc.castSucc j.castSucc.succ) =
          Fin.snoc (u ∘ ⇑(Equiv.swap j.castSucc j.succ)) b := by
        ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
            (Fin.castSucc_succ j ▸ (Fin.castSucc_ne_last _).symm)]; simp
        · have hcomm : Equiv.swap j.castSucc.castSucc j.castSucc.succ r.castSucc =
              (Equiv.swap j.castSucc j.succ r).castSucc := by
            rw [← Fin.castSucc_succ]
            by_cases hr1 : r = j.castSucc
            · subst hr1; simp
            · by_cases hr2 : r = j.succ
              · subst hr2; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2,
                  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr hr1)
                    (Fin.castSucc_inj.not.mpr hr2)]
          rw [Function.comp_apply, hcomm]; simp
      have hj1 : Fin.snoc (α := fun _ ↦ Bool) u b j.castSucc.castSucc = u j.castSucc := by simp
      have hj2 : Fin.snoc (α := fun _ ↦ Bool) u b j.castSucc.succ = u j.succ := by
        rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext (by simp)]
        exact @Fin.snoc_castSucc (m + 1) (fun _ ↦ Bool) b u j.succ
      rw [hswap, hj1, hj2, wordInv_snoc, wordInv_snoc, trueCount_comp_equiv]
      have hih := ih u j; omega

/-- Adjacent swap formula for `wordCoinv`: swapping `i.castSucc` and `i.succ` changes `wordCoinv`
by `boolBit (w i.succ) - boolBit (w i.castSucc)`. -/
theorem wordCoinv_sub_wordCoinv_comp_swap {n : ℕ} (w : Fin (n + 1) → Bool) (i : Fin n) :
    (wordCoinv w : ℤ) - (wordCoinv (w ∘ ⇑(Equiv.swap i.castSucc i.succ)) : ℤ) =
      boolBit (w i.succ) - boolBit (w i.castSucc) := by
  have h1 := wordInv_add_wordCoinv w
  have h2 := wordInv_add_wordCoinv (w ∘ ⇑(Equiv.swap i.castSucc i.succ))
  rw [trueCount_comp_equiv] at h2
  have hinv := wordInv_sub_wordInv_comp_swap w i; omega

private lemma append_snoc_eq_snoc_append {k m : ℕ} (u : Fin k → Bool) (v : Fin m → Bool)
    (b : Bool) : Fin.append u (Fin.snoc v b) =
      Fin.snoc (Fin.append u v) b ∘ Fin.cast (Nat.add_assoc k m 1).symm := by
  ext i; refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i
  · rw [Fin.append_left, Function.comp_apply,
      show Fin.cast (Nat.add_assoc k m 1).symm (Fin.castAdd (m + 1) l) =
        (Fin.castAdd m l).castSucc from Fin.ext (by simp), Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Function.comp_apply]
    refine Fin.lastCases ?_ (fun s ↦ ?_) r
    · rw [show Fin.cast (Nat.add_assoc k m 1).symm (Fin.natAdd k (Fin.last m)) =
          Fin.last (k + m) from Fin.ext (by simp), Fin.snoc_last, Fin.snoc_last]
    · rw [show Fin.cast (Nat.add_assoc k m 1).symm (Fin.natAdd k s.castSucc) =
          (Fin.natAdd k s).castSucc from Fin.ext (by simp),
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]

/-- `trueCount` is additive under `Fin.append`. -/
@[simp, grind =] theorem trueCount_append {k m : ℕ} (u : Fin k → Bool) (v : Fin m → Bool) :
    trueCount (Fin.append u v) = trueCount u + trueCount v := by
  induction m with
  | zero => rw [Fin.append_right_nil u v rfl, trueCount_comp_finCast]; simp
  | succ m ih =>
    rw [← Fin.snoc_init_self v, append_snoc_eq_snoc_append, trueCount_comp_finCast,
      trueCount_snoc, trueCount_snoc, ih, add_assoc]

/-- Co-inversion count of a concatenated Boolean word `Fin.append u v`. -/
theorem wordCoinv_append {k m : ℕ} (u : Fin k → Bool) (v : Fin m → Bool) :
    wordCoinv (Fin.append u v) =
      wordCoinv u + wordCoinv v + (k - trueCount u) * trueCount v := by
  induction m with
  | zero => rw [Fin.append_right_nil u v rfl, wordCoinv_comp_finCast]; simp
  | succ m ih =>
    rw [← Fin.snoc_init_self v, append_snoc_eq_snoc_append, wordCoinv_comp_finCast,
      wordCoinv_snoc, wordCoinv_snoc, trueCount_snoc, trueCount_append, ih]
    have hle1 := trueCount_le u; have hle2 := trueCount_le (Fin.init v)
    cases v (Fin.last m)
    · simp
    · simp only [↓reduceIte, mul_add, mul_one]; omega

/-- Inversion count of a concatenated Boolean word `Fin.append u v`. -/
theorem wordInv_append {k m : ℕ} (u : Fin k → Bool) (v : Fin m → Bool) :
    wordInv (Fin.append u v) =
      wordInv u + wordInv v + trueCount u * (m - trueCount v) := by
  induction m with
  | zero => rw [Fin.append_right_nil u v rfl, wordInv_comp_finCast]; simp
  | succ m ih =>
    rw [← Fin.snoc_init_self v, append_snoc_eq_snoc_append, wordInv_comp_finCast,
      wordInv_snoc, wordInv_snoc, trueCount_snoc, trueCount_append, ih]
    have hle2 := trueCount_le (Fin.init v)
    cases v (Fin.last m)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [show m + 1 - trueCount (Fin.init v) = m - trueCount (Fin.init v) + 1 by omega,
        mul_add, mul_one]; omega
    · simp only [↓reduceIte, add_zero]
      rw [show m + 1 - (trueCount (Fin.init v) + 1) = m - trueCount (Fin.init v) by omega]

/-- Co-inversion count of $s_{k, k_1} \cup s_{m, m_1}$ equals $m_1 (k - k_1)$ for $k_1 \le k$ and
$m_1 \le m$. -/
theorem wordCoinv_append_splitBoolWord {k k₁ m m₁ : ℕ} (hk₁ : k₁ ≤ k) (hm₁ : m₁ ≤ m) :
    wordCoinv (Fin.append (splitBoolWord k k₁) (splitBoolWord m m₁)) = m₁ * (k - k₁) := by
  rw [wordCoinv_append, wordCoinv_splitBoolWord, wordCoinv_splitBoolWord,
    trueCount_splitBoolWord hk₁, trueCount_splitBoolWord hm₁, add_zero, zero_add, mul_comm]

/-- Co-inversion count of $s_{k, k_1} \cup s_{n - k, n_1 - k_1}$ cast to `Fin n → Bool` equals
$(n_1 - k_1)(k - k_1)$ for $k_1 \le k \le n$ and $n_1 - k_1 \le n - k$. -/
theorem wordCoinv_append_splitBoolWord_cast {n k n₁ k₁ : ℕ} (hk₁ : k₁ ≤ k) (hk : k ≤ n)
    (hnk : n₁ - k₁ ≤ n - k) :
    wordCoinv (Fin.append (splitBoolWord k k₁) (splitBoolWord (n - k) (n₁ - k₁)) ∘
        Fin.cast (Nat.add_sub_of_le hk).symm) = (n₁ - k₁) * (k - k₁) := by
  rw [wordCoinv_comp_finCast, wordCoinv_append_splitBoolWord hk₁ hnk]

end WordInversions

/-! ### 3. $q$-Binomial generating polynomials over level sets $C_{n,k}$ -/

section QBinomGeneratingSum

private lemma filter_trueCount_zero_eq_singleton (n : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ trueCount w = 0) = {fun _ ↦ false} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, trueCount_def,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · cases hwi : w i
    · rfl
    · exact False.elim (h trivial hwi)
  · subst h; simp

private lemma sum_filter_trueCount_succ_snoc {A : Type*} [AddCommMonoid A] (n k : ℕ)
    (f : (Fin (n + 1) → Bool) → A) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin (n + 1) → Bool ↦ trueCount w = k + 1), f w) =
      (∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool ↦ trueCount u = k + 1),
        f (Fin.snoc u false)) +
      (∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool ↦ trueCount u = k),
        f (Fin.snoc u true)) := by
  let S := Finset.univ.filter (fun w : Fin (n + 1) → Bool ↦ trueCount w = k + 1)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ w (Fin.last n) = false) f]; congr 1
  · refine Finset.sum_bij (fun w _ ↦ Fin.init w)
      (fun w hw ↦ by
        obtain ⟨hwS, hl⟩ := Finset.mem_filter.mp hw; have htc := (Finset.mem_filter.mp hwS).2
        rw [← Fin.snoc_init_self w, trueCount_snoc, hl] at htc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using htc⟩)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, h,
          (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2])
      (fun u hu ↦ ⟨Fin.snoc u false, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hu).2]⟩,
          by simp⟩, by ext i; simp [Fin.init]⟩)
      (fun w hw ↦ by conv_lhs => rw [← Fin.snoc_init_self w, (Finset.mem_filter.mp hw).2])
  · refine Finset.sum_bij (fun w _ ↦ Fin.init w)
      (fun w hw ↦ by
        obtain ⟨hwS, hl⟩ := Finset.mem_filter.mp hw; have htc := (Finset.mem_filter.mp hwS).2
        rw [← Fin.snoc_init_self w, trueCount_snoc, Bool.eq_true_of_not_eq_false hl,
          ite_eq_left rfl] at htc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, h,
          Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hw₁).2,
          Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hw₂).2])
      (fun u hu ↦ ⟨Fin.snoc u true, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hu).2]⟩,
          by simp⟩, by ext i; simp [Fin.init]⟩)
      (fun w hw ↦ by conv_lhs =>
        rw [← Fin.snoc_init_self w, Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hw).2])

/-- Generating function of `wordInv`: over any commutative semiring `A`,
$\sum_{w : |w|_1 = k} q^{\mathrm{inv}(w)} = \binom{n}{k}_q$. -/
theorem sum_pow_wordInv_eq_qBinom {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k), q ^ wordInv w) =
      QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      have hw0 : wordInv (fun _ : Fin (n + 1) ↦ false) = 0 := by
        rw [wordInv_eq_card_true_false]; simp
      simp [filter_trueCount_zero_eq_singleton, hw0]
    | succ k =>
      rw [sum_filter_trueCount_succ_snoc, QAnalogue.qBinom_succ_succ]; congr 1
      · rw [← ih (k + 1), Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [wordInv_snoc, ite_eq_right Bool.false_ne_true, (Finset.mem_filter.mp hu).2, pow_add,
          mul_comm]
      · rw [← ih k]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [wordInv_snoc, ite_eq_left rfl, add_zero]

/-- Generating function of `wordCoinv`: over any commutative semiring `A`,
$\sum_{w : |w|_1 = k} q^{\mathrm{coinv}(w)} = \binom{n}{k}_q$. -/
theorem sum_pow_wordCoinv_eq_qBinom {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k), q ^ wordCoinv w) =
      QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      have hw0 : wordCoinv (fun _ : Fin (n + 1) ↦ false) = 0 := by
        rw [wordCoinv_eq_card_false_true]; simp
      simp [filter_trueCount_zero_eq_singleton, hw0]
    | succ k =>
      by_cases hkn : k ≤ n
      · rw [sum_filter_trueCount_succ_snoc, QAnalogue.qBinom_succ_succ']; congr 1
        · rw [← ih (k + 1)]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [wordCoinv_snoc, ite_eq_right Bool.false_ne_true, add_zero]
        · rw [← ih k, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [wordCoinv_snoc, ite_eq_left rfl, (Finset.mem_filter.mp hu).2, pow_add, mul_comm]
      · have hemp :
            (Finset.univ.filter fun w : Fin (n + 1) → Bool ↦ trueCount w = k + 1) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro htc; have hle := trueCount_le w; omega
        rw [hemp, Finset.sum_empty, QAnalogue.qBinom_eq_zero_of_lt q (by omega)]

end QBinomGeneratingSum

/-! ### 4. Finite and infinite $q$-exchangeability -/

section FiniteQExchangeability

/-- A measure `P` on `Fin n → Bool` is $q$-exchangeable if for every `σ : Equiv.Perm (Fin n)` and
`w : Fin n → Bool`,
`P {w ∘ ⇑σ⁻¹} = ENNReal.ofReal (q ^ ((wordInv w : ℤ) - (wordInv (w ∘ ⇑σ⁻¹) : ℤ))) * P {w}`. -/
def IsQExchangeable (q : ℝ) {n : ℕ} (P : Measure (Fin n → Bool)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Bool),
    P {w ∘ ⇑σ⁻¹} = ENNReal.ofReal (q ^ ((wordInv w : ℤ) - (wordInv (w ∘ ⇑σ⁻¹) : ℤ))) * P {w}

/-- Definitional unfolding of `IsQExchangeable`. -/
theorem isQExchangeable_def (q : ℝ) {n : ℕ} (P : Measure (Fin n → Bool)) :
    IsQExchangeable q P = ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Bool),
      P {w ∘ ⇑σ⁻¹} =
        ENNReal.ofReal (q ^ ((wordInv w : ℤ) - (wordInv (w ∘ ⇑σ⁻¹) : ℤ))) * P {w} := rfl

/-- Equivalence unfolding `IsQExchangeable q P`. -/
@[grind =] theorem isQExchangeable_iff {q : ℝ} {n : ℕ} {P : Measure (Fin n → Bool)} :
    IsQExchangeable q P ↔ ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Bool),
      P {w ∘ ⇑σ⁻¹} =
        ENNReal.ofReal (q ^ ((wordInv w : ℤ) - (wordInv (w ∘ ⇑σ⁻¹) : ℤ))) * P {w} := Iff.rfl

/-- The zero measure on `Fin n → Bool` is $q$-exchangeable. -/
@[simp] theorem isQExchangeable_zero_measure (q : ℝ) (n : ℕ) :
    IsQExchangeable q (0 : Measure (Fin n → Bool)) := fun _ _ ↦ by simp

/-- $q$-exchangeability is preserved under scalar multiplication by `c : ℝ≥0∞`. -/
theorem IsQExchangeable.smul {q : ℝ} {n : ℕ} {P : Measure (Fin n → Bool)}
    (hP : IsQExchangeable q P) (c : ℝ≥0∞) : IsQExchangeable q (c • P) := by
  intro σ w; simp only [_root_.smul_apply, smul_eq_mul, hP σ w, mul_left_comm]

/-- $q$-exchangeability is preserved under measure addition. -/
theorem IsQExchangeable.add {q : ℝ} {n : ℕ} {P₁ P₂ : Measure (Fin n → Bool)}
    (h₁ : IsQExchangeable q P₁) (h₂ : IsQExchangeable q P₂) : IsQExchangeable q (P₁ + P₂) := by
  intro σ w; simp only [_root_.add_apply, h₁ σ w, h₂ σ w, mul_add]

/-- Every measure on `Fin 0 → Bool` is $q$-exchangeable. -/
@[simp] theorem isQExchangeable_zero_length (q : ℝ) (P : Measure (Fin 0 → Bool)) :
    IsQExchangeable q P := by
  intro σ w; rw [Subsingleton.elim (w ∘ ⇑σ⁻¹) w, sub_self, zpow_zero, ENNReal.ofReal_one, one_mul]

/-- Every measure on `Fin 1 → Bool` is $q$-exchangeable. -/
@[simp] theorem isQExchangeable_one_length (q : ℝ) (P : Measure (Fin 1 → Bool)) :
    IsQExchangeable q P := by
  intro σ w; obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [show w ∘ ⇑(1 : Equiv.Perm (Fin 1))⁻¹ = w from rfl, sub_self, zpow_zero, ENNReal.ofReal_one,
    one_mul]

private lemma singleton_ofReal_mul_iff_real {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsFiniteMeasure P] (x y : α) {c : ℝ} (hc : 0 ≤ c) :
    P {x} = ENNReal.ofReal c * P {y} ↔ P.real {x} = c * P.real {y} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def]
  · rw [← ofReal_measureReal (μ := P) (s := {x}), h, ENNReal.ofReal_mul hc, ofReal_measureReal]

/-- Real-mass characterization of `IsQExchangeable` for a finite measure `P` and `0 < q`. -/
theorem isQExchangeable_iff_real {q : ℝ} (hq : 0 < q) {n : ℕ} (P : Measure (Fin n → Bool))
    [IsFiniteMeasure P] : IsQExchangeable q P ↔
      ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Bool),
        P.real {w ∘ ⇑σ⁻¹} =
          q ^ ((wordInv w : ℤ) - (wordInv (w ∘ ⇑σ⁻¹) : ℤ)) * P.real {w} :=
  forall₂_congr fun _ _ ↦ singleton_ofReal_mul_iff_real P _ _ (zpow_nonneg hq.le _)

private def qExchSubmonoid {q : ℝ} (hq : 0 < q) {n : ℕ} (P : Measure (Fin n → Bool)) :
    Submonoid (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ w : Fin n → Bool,
    P {w ∘ ⇑σ⁻¹} = ENNReal.ofReal (q ^ ((wordInv w : ℤ) - (wordInv (w ∘ ⇑σ⁻¹) : ℤ))) * P {w}}
  one_mem' w := by
    have h : w ∘ ⇑(1 : Equiv.Perm (Fin n))⁻¹ = w := rfl
    rw [h, sub_self, zpow_zero, ENNReal.ofReal_one, one_mul]
  mul_mem' {σ τ} hσ hτ w := by
    have hcomp : w ∘ ⇑(σ * τ)⁻¹ = (w ∘ ⇑τ⁻¹) ∘ ⇑σ⁻¹ := by ext i; simp [mul_inv_rev]
    rw [hcomp, hσ (w ∘ ⇑τ⁻¹), hτ w, ← mul_assoc, ← ENNReal.ofReal_mul (zpow_nonneg hq.le _),
      ← zpow_add₀ hq.ne']
    congr 3; ring

/-- Adjacent-transposition characterization of `IsQExchangeable` on `Fin (n + 1) → Bool`
for `0 < q`. -/
theorem isQExchangeable_succ_iff_adjacent_swap {q : ℝ} (hq : 0 < q) {n : ℕ}
    (P : Measure (Fin (n + 1) → Bool)) : IsQExchangeable q P ↔
      ∀ (i : Fin n) (w : Fin (n + 1) → Bool),
        P {w ∘ ⇑(Equiv.swap i.castSucc i.succ)} =
          ENNReal.ofReal (q ^ (boolBit (w i.castSucc) - boolBit (w i.succ))) * P {w} := by
  constructor
  · intro h i w
    have hswap := h (Equiv.swap i.castSucc i.succ) w
    rwa [Equiv.swap_inv, wordInv_sub_wordInv_comp_swap] at hswap
  · intro h σ
    have hgen : Submonoid.closure
        (Set.range fun i : Fin n ↦ (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1)))) ≤
        qExchSubmonoid hq P := by
      refine Submonoid.closure_le.mpr ?_; rintro _ ⟨i, rfl⟩ w
      rw [Equiv.swap_inv, wordInv_sub_wordInv_comp_swap]; exact h i w
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n ↦ (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1)))) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ n]; trivial
    exact hgen hmem

/-- Real-mass adjacent-transposition characterization of `IsQExchangeable` (`0 < q`). -/
theorem isQExchangeable_succ_iff_adjacent_swap_real {q : ℝ} (hq : 0 < q) {n : ℕ}
    (P : Measure (Fin (n + 1) → Bool)) [IsFiniteMeasure P] : IsQExchangeable q P ↔
      ∀ (i : Fin n) (w : Fin (n + 1) → Bool),
        P.real {w ∘ ⇑(Equiv.swap i.castSucc i.succ)} =
          q ^ (boolBit (w i.castSucc) - boolBit (w i.succ)) * P.real {w} :=
  (isQExchangeable_succ_iff_adjacent_swap hq P).trans
    (forall₂_congr fun _ _ ↦ singleton_ofReal_mul_iff_real P _ _ (zpow_nonneg hq.le _))

/-- Characterization of `IsQExchangeable q P` (`0 < q`) by co-inversion scaling relative to
`splitBoolWord n (trueCount w)`. -/
theorem isQExchangeable_iff_singleton_eq_splitBoolWord {q : ℝ} (hq : 0 < q) {n : ℕ}
    (P : Measure (Fin n → Bool)) : IsQExchangeable q P ↔
      ∀ w : Fin n → Bool,
        P {w} = ENNReal.ofReal (q ^ wordCoinv w) * P {splitBoolWord n (trueCount w)} := by
  constructor
  · intro h w
    obtain ⟨τ, hτw⟩ :=
      exists_perm_comp_eq_of_trueCount_eq (trueCount_splitBoolWord (trueCount_le w))
    have hτ := h τ⁻¹ (splitBoolWord n (trueCount w))
    rwa [inv_inv, hτw, wordInv_splitBoolWord_sub_wordInv w, zpow_natCast] at hτ
  · intro h σ w
    let u := w ∘ ⇑σ⁻¹
    have htcu : trueCount u = trueCount w := trueCount_comp_equiv σ⁻¹ w
    have hadd1 := wordInv_add_wordCoinv w
    have hadd2 := wordInv_add_wordCoinv u; rw [htcu] at hadd2
    have hdiff : ((wordInv w : ℤ) - (wordInv u : ℤ)) + (wordCoinv w : ℤ) = (wordCoinv u : ℤ) := by
      omega
    rw [show w ∘ ⇑σ⁻¹ = u from rfl, h u, h w, htcu, ← mul_assoc,
      ← ENNReal.ofReal_mul (zpow_nonneg hq.le _), ← zpow_natCast q (wordCoinv w),
      ← zpow_add₀ hq.ne', hdiff, zpow_natCast]

/-- Real-mass co-inversion scaling characterization of `IsQExchangeable q P` (`0 < q`). -/
theorem isQExchangeable_iff_real_singleton_eq_splitBoolWord {q : ℝ} (hq : 0 < q) {n : ℕ}
    (P : Measure (Fin n → Bool)) [IsFiniteMeasure P] : IsQExchangeable q P ↔
      ∀ w : Fin n → Bool,
        P.real {w} = q ^ wordCoinv w * P.real {splitBoolWord n (trueCount w)} :=
  (isQExchangeable_iff_singleton_eq_splitBoolWord hq P).trans
    (forall_congr' fun _ ↦ singleton_ofReal_mul_iff_real P _ _ (pow_nonneg hq.le _))

private lemma measure_finite_eq_iff {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} : μ = ν ↔ ∀ a : α, μ {a} = ν {a} := by
  refine ⟨fun h a ↦ by rw [h], fun h ↦ ?_⟩
  classical
  let _ := Fintype.ofFinite α
  ext s _
  rw [← s.coe_toFinset, ← sum_measure_singleton (μ := μ) (s := s.toFinset),
    ← sum_measure_singleton (μ := ν) (s := s.toFinset)]
  exact Finset.sum_congr rfl fun a _ ↦ h a

/-- At `q = 1`, `IsQExchangeable 1 P` coincides with `IsSymmetricTupleLaw P`. -/
theorem isQExchangeable_one_iff {n : ℕ} {P : Measure (Fin n → Bool)} :
    IsQExchangeable 1 P ↔ IsSymmetricTupleLaw P := by
  rw [isQExchangeable_iff, isSymmetricTupleLaw_iff]; refine forall_congr' fun σ ↦ ?_
  rw [measure_finite_eq_iff]; refine forall_congr' fun w ↦ ?_
  have hmeas : Measurable (fun (x : Fin n → Bool) (i : Fin n) ↦ x (σ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hpre : (fun (x : Fin n → Bool) (i : Fin n) ↦ x (σ i)) ⁻¹' {w} = {w ∘ ⇑σ⁻¹} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ by simpa using h (σ i)⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton w), hpre, one_zpow, ENNReal.ofReal_one,
    one_mul]

/-- Projecting a $q$-exchangeable measure `P` on `Fin n → Bool` (`0 < q`) onto its first `k ≤ n`
coordinates preserves `IsQExchangeable q`. -/
theorem IsQExchangeable.map_prefix {q : ℝ} (hq : 0 < q) {n k : ℕ} {P : Measure (Fin n → Bool)}
    (hP : IsQExchangeable q P) (hk : k ≤ n) :
    IsQExchangeable q (P.map (fun (x : Fin n → Bool) (i : Fin k) ↦ x (i.castLE hk))) := by
  cases k with
  | zero => exact isQExchangeable_zero_length q _
  | succ m =>
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rw [isQExchangeable_succ_iff_adjacent_swap hq]; intro i w
    let π : (Fin (r + 1) → Bool) → (Fin (m + 1) → Bool) := fun x j ↦ x (j.castLE hk)
    have hπ : Measurable π := Measurable.of_eval fun j ↦ measurable_pi_apply (j.castLE hk)
    let i' : Fin r := ⟨i.val, by omega⟩
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc i.succ
    let τ' : Equiv.Perm (Fin (r + 1)) := Equiv.swap i'.castSucc i'.succ
    have hcast : ∀ j : Fin (m + 1), (τ j).castLE hk = τ' (j.castLE hk) := fun j ↦ by
      have hc : i.castSucc.castLE hk = i'.castSucc := Fin.ext rfl
      have hs : i.succ.castLE hk = i'.succ := Fin.ext rfl
      by_cases hj1 : j = i.castSucc
      · subst hj1; simp [τ, τ', hc, hs]
      · by_cases hj2 : j = i.succ
        · subst hj2; simp [τ, τ', hc, hs]
        · simp [τ, τ', Equiv.swap_apply_of_ne_of_ne hj1 hj2,
            Equiv.swap_apply_of_ne_of_ne
              (hc ▸ (Fin.castLE_injective hk).ne hj1) (hs ▸ (Fin.castLE_injective hk).ne hj2)]
    have hπ_comp : ∀ x : Fin (r + 1) → Bool, π (x ∘ ⇑τ') = π x ∘ ⇑τ := fun x ↦ by
      ext j; simp [π, hcast j]
    have hmap_val : ∀ u : Fin (m + 1) → Bool,
        (P.map π) {u} = ∑ x ∈ Finset.univ.filter (fun x ↦ π x = u), P {x} := fun u ↦ by
      rw [Measure.map_apply hπ (measurableSet_singleton u)]
      have hset : π ⁻¹' {u} = ↑(Finset.univ.filter (fun x ↦ π x = u)) := by ext x; simp
      rw [hset, ← sum_measure_singleton]
    rw [hmap_val (w ∘ ⇑τ), hmap_val w, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ ↦ x ∘ ⇑τ')
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hπ_comp, (Finset.mem_filter.mp hx).2]; ext j; simp [τ]⟩)
      (fun x₁ _ x₂ _ h ↦ by ext j; simpa [τ'] using congrFun h (τ' j))
      (fun y hy ↦ ⟨y ∘ ⇑τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hπ_comp, (Finset.mem_filter.mp hy).2]⟩, by ext j; simp [τ']⟩)
      (fun x hx ↦ ?_)
    let y := x ∘ ⇑τ'
    have hxy : x = y ∘ ⇑τ' := by ext j; simp [y, τ']
    have hπy : π y = w := by
      change π (x ∘ ⇑τ') = w; rw [hπ_comp, (Finset.mem_filter.mp hx).2]; ext j; simp [τ]
    have hadj := (isQExchangeable_succ_iff_adjacent_swap hq P).mp hP i' y
    rwa [← hxy, show y i'.castSucc = w i.castSucc from hπy ▸ congrArg y (Fin.ext rfl),
      show y i'.succ = w i.succ from hπy ▸ congrArg y (Fin.ext rfl)] at hadj

end FiniteQExchangeability

section InfiniteQExchangeability

/-- A measure `P` on `ℕ → Bool` is $q$-exchangeable if every cylinder prefix marginal of length
`n + 2` satisfies the adjacent-transposition scaling rule with parameter `q`. -/
def IsQExchangeableInf (q : ℝ) (P : Measure (ℕ → Bool)) : Prop :=
  ∀ (n : ℕ) (w : Fin (n + 2) → Bool) (i : Fin (n + 1)),
    (P.map (prefixProj Bool (n + 2))) {w ∘ ⇑(Equiv.swap i.castSucc i.succ)} =
      ENNReal.ofReal (q ^ (boolBit (w i.castSucc) - boolBit (w i.succ))) *
        (P.map (prefixProj Bool (n + 2))) {w}

/-- Definitional unfolding of `IsQExchangeableInf`. -/
theorem isQExchangeableInf_def (q : ℝ) (P : Measure (ℕ → Bool)) :
    IsQExchangeableInf q P = ∀ (n : ℕ) (w : Fin (n + 2) → Bool) (i : Fin (n + 1)),
      (P.map (prefixProj Bool (n + 2))) {w ∘ ⇑(Equiv.swap i.castSucc i.succ)} =
        ENNReal.ofReal (q ^ (boolBit (w i.castSucc) - boolBit (w i.succ))) *
          (P.map (prefixProj Bool (n + 2))) {w} := rfl

/-- Equivalence unfolding `IsQExchangeableInf q P`. -/
@[grind =] theorem isQExchangeableInf_iff {q : ℝ} {P : Measure (ℕ → Bool)} :
    IsQExchangeableInf q P ↔ ∀ (n : ℕ) (w : Fin (n + 2) → Bool) (i : Fin (n + 1)),
      (P.map (prefixProj Bool (n + 2))) {w ∘ ⇑(Equiv.swap i.castSucc i.succ)} =
        ENNReal.ofReal (q ^ (boolBit (w i.castSucc) - boolBit (w i.succ))) *
          (P.map (prefixProj Bool (n + 2))) {w} := Iff.rfl

/-- For `0 < q`, `IsQExchangeableInf q P` holds iff every finite prefix marginal satisfies
`IsQExchangeable q`. -/
theorem isQExchangeableInf_iff_forall_prefix {q : ℝ} (hq : 0 < q) (P : Measure (ℕ → Bool)) :
    IsQExchangeableInf q P ↔ ∀ n : ℕ, IsQExchangeable q (P.map (prefixProj Bool n)) := by
  refine ⟨fun h n ↦ ?_, fun h n w i ↦ (isQExchangeable_succ_iff_adjacent_swap hq _).mp (h _) i w⟩
  match n with
  | 0 => exact isQExchangeable_zero_length q _
  | 1 => exact isQExchangeable_one_length q _
  | m + 2 => rw [isQExchangeable_succ_iff_adjacent_swap hq]; intro i w; exact h m w i

/-- Canonical strict upper bound on the finite support of `g : FinitaryPerm`. -/
noncomputable def finitarySupportBound (g : FinitaryPerm) : ℕ :=
  (FinitaryPerm.finite_compl_fixedBy_toPerm g).toFinset.sup (· + 1)

/-- Definitional unfolding of `finitarySupportBound`. -/
theorem finitarySupportBound_def (g : FinitaryPerm) :
    finitarySupportBound g =
      (FinitaryPerm.finite_compl_fixedBy_toPerm g).toFinset.sup (· + 1) := rfl

/-- Every index `m ≥ finitarySupportBound g` is fixed by `g`. -/
theorem toPerm_fixed_of_finitarySupportBound_le (g : FinitaryPerm) {m : ℕ}
    (hm : finitarySupportBound g ≤ m) : FinitaryPerm.toPerm g m = m := by
  by_contra hne
  have hmem : m ∈ (FinitaryPerm.finite_compl_fixedBy_toPerm g).toFinset := by
    simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def, hne]
  have hle : m + 1 ≤ finitarySupportBound g := Finset.le_sup (f := (· + 1)) hmem
  omega

private def restrictPermOfFixed (π : Equiv.Perm ℕ) (N : ℕ) (hN : ∀ m, N ≤ m → π m = m) :
    Equiv.Perm (Fin N) where
  toFun i := ⟨π i.val, by
    by_contra hge
    have heq := π.injective (hN (π i.val) (not_lt.mp hge)); rw [heq] at hge; exact hge i.isLt⟩
  invFun i := ⟨π⁻¹ i.val, by
    by_contra hge
    have heq : π⁻¹ i.val = i.val := by simpa [eq_comm] using hN (π⁻¹ i.val) (not_lt.mp hge)
    rw [heq] at hge; exact hge i.isLt⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Fin.ext (by simp)

private lemma prefixProj_smul_eq_comp_restrictPerm_inv (g : FinitaryPerm) (ω : ℕ → Bool)
    {N : ℕ} (hN : ∀ m, N ≤ m → FinitaryPerm.toPerm g m = m) :
    prefixProj Bool N (g • ω) =
      prefixProj Bool N ω ∘ ⇑(restrictPermOfFixed (FinitaryPerm.toPerm g) N hN)⁻¹ := by
  ext i; simp [prefixProj_apply, restrictPermOfFixed]

private lemma prefixProj_succ_eq_snoc (ω : ℕ → Bool) (N : ℕ) :
    prefixProj Bool (N + 1) ω = Fin.snoc (prefixProj Bool N ω) (ω N) := by
  ext i; refine Fin.lastCases (by simp [prefixProj_apply]) (fun j ↦ ?_) i
  simp [prefixProj_apply, Fin.val_castSucc]

private lemma invDiff_prefix_eq_of_le (g : FinitaryPerm) (ω : ℕ → Bool) {N M : ℕ}
    (hN : ∀ m, N ≤ m → FinitaryPerm.toPerm g m = m) (hNM : N ≤ M) :
    (wordInv (prefixProj Bool M ω) : ℤ) - (wordInv (prefixProj Bool M (g • ω)) : ℤ) =
      (wordInv (prefixProj Bool N ω) : ℤ) - (wordInv (prefixProj Bool N (g • ω)) : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM; clear hNM
  induction d with
  | zero => simp
  | succ d ih =>
    have hNd : ∀ m, N + d ≤ m → FinitaryPerm.toPerm g m = m := fun m hm ↦ hN m (by omega)
    have hfix_inv : (FinitaryPerm.toPerm g)⁻¹ (N + d) = N + d :=
      (FinitaryPerm.toPerm g).injective (by simp [hNd (N + d) le_rfl])
    have hsmul_at : (g • ω) (N + d) = ω (N + d) := by rw [finitaryPerm_smul_path_apply, hfix_inv]
    have htc : trueCount (prefixProj Bool (N + d) (g • ω)) =
        trueCount (prefixProj Bool (N + d) ω) := by
      rw [prefixProj_smul_eq_comp_restrictPerm_inv g ω hNd, trueCount_comp_equiv]
    rw [Nat.add_succ, prefixProj_succ_eq_snoc ω (N + d),
      prefixProj_succ_eq_snoc (g • ω) (N + d), hsmul_at, wordInv_snoc, wordInv_snoc, htc]
    have hstep :
        ((wordInv (prefixProj Bool (N + d) ω) +
            if ω (N + d) = true then 0 else trueCount (prefixProj Bool (N + d) ω) : ℕ) : ℤ) -
          ((wordInv (prefixProj Bool (N + d) (g • ω)) +
            if ω (N + d) = true then 0 else trueCount (prefixProj Bool (N + d) ω) : ℕ) : ℤ) =
        (wordInv (prefixProj Bool (N + d) ω) : ℤ) -
          (wordInv (prefixProj Bool (N + d) (g • ω)) : ℤ) := by omega
    rw [hstep, ih]

/-- Finite inversion difference $\mathrm{inv}(\omega) - \mathrm{inv}(g \cdot \omega)$ along
`ω : ℕ → Bool` under `g : FinitaryPerm`. -/
noncomputable def finitaryInvDiff (g : FinitaryPerm) (ω : ℕ → Bool) : ℤ :=
  (wordInv (prefixProj Bool (finitarySupportBound g) ω) : ℤ) -
    (wordInv (prefixProj Bool (finitarySupportBound g) (g • ω)) : ℤ)

/-- Definitional unfolding of `finitaryInvDiff`. -/
theorem finitaryInvDiff_def (g : FinitaryPerm) (ω : ℕ → Bool) :
    finitaryInvDiff g ω =
      (wordInv (prefixProj Bool (finitarySupportBound g) ω) : ℤ) -
        (wordInv (prefixProj Bool (finitarySupportBound g) (g • ω)) : ℤ) := rfl

/-- Cutoff-independence: for any `N` fixing all `m ≥ N` under `g`, `finitaryInvDiff g ω` equals the
length-`N` prefix inversion difference. -/
theorem finitaryInvDiff_eq_of_forall_ge_fixed (g : FinitaryPerm) (ω : ℕ → Bool)
    {N : ℕ} (hN : ∀ m, N ≤ m → FinitaryPerm.toPerm g m = m) :
    finitaryInvDiff g ω =
      (wordInv (prefixProj Bool N ω) : ℤ) - (wordInv (prefixProj Bool N (g • ω)) : ℤ) := by
  rw [finitaryInvDiff_def,
    ← invDiff_prefix_eq_of_le g ω (fun _ hm ↦ toPerm_fixed_of_finitarySupportBound_le g hm)
      (le_max_left _ N), invDiff_prefix_eq_of_le g ω hN (le_max_right _ N)]

/-- The identity permutation gives zero inversion difference. -/
@[simp, grind =] theorem finitaryInvDiff_one (ω : ℕ → Bool) : finitaryInvDiff 1 ω = 0 := by
  rw [finitaryInvDiff_eq_of_forall_ge_fixed 1 ω (N := 0) (fun _ _ ↦ rfl), one_smul, sub_self]

/-- Additive cocycle identity for `finitaryInvDiff` under composition in `FinitaryPerm`. -/
theorem finitaryInvDiff_mul (g h : FinitaryPerm) (ω : ℕ → Bool) :
    finitaryInvDiff (g * h) ω = finitaryInvDiff g (h • ω) + finitaryInvDiff h ω := by
  let N := max (finitarySupportBound g) (finitarySupportBound h)
  have hgN : ∀ m, N ≤ m → FinitaryPerm.toPerm g m = m := fun _ hm ↦
    toPerm_fixed_of_finitarySupportBound_le g (le_trans (le_max_left _ _) hm)
  have hhN : ∀ m, N ≤ m → FinitaryPerm.toPerm h m = m := fun _ hm ↦
    toPerm_fixed_of_finitarySupportBound_le h (le_trans (le_max_right _ _) hm)
  rw [finitaryInvDiff_eq_of_forall_ge_fixed (g * h) ω
      (fun m hm ↦ by simp [hhN m hm, hgN m hm]),
    finitaryInvDiff_eq_of_forall_ge_fixed g (h • ω) hgN,
    finitaryInvDiff_eq_of_forall_ge_fixed h ω hhN, mul_smul]; ring

/-- `finitaryInvDiff g` is measurable on `ℕ → Bool`. -/
@[fun_prop] theorem measurable_finitaryInvDiff (g : FinitaryPerm) :
    Measurable (finitaryInvDiff g) := by
  let N := finitarySupportBound g
  have hm1 : Measurable fun ω : ℕ → Bool ↦ (wordInv (prefixProj Bool N ω) : ℤ) :=
    (measurable_of_countable fun w : Fin N → Bool ↦ (wordInv w : ℤ)).comp
      (measurable_prefixProj N)
  rw [show finitaryInvDiff g = (fun ω ↦ (wordInv (prefixProj Bool N ω) : ℤ)) -
      (fun ω ↦ (wordInv (prefixProj Bool N (g • ω)) : ℤ)) from rfl]
  exact hm1.sub (hm1.comp (measurable_const_smul g))

private lemma cylinder_smul_and_withDensity (q : ℝ) (P : Measure (ℕ → Bool))
    (g : FinitaryPerm) {M : ℕ} (hM : ∀ m, M ≤ m → FinitaryPerm.toPerm g m = m)
    (u : Fin M → Bool) :
    let σ := restrictPermOfFixed (FinitaryPerm.toPerm g) M hM
    P.map (fun ω : ℕ → Bool ↦ g⁻¹ • ω) (prefixProj Bool M ⁻¹' {u}) =
        (P.map (prefixProj Bool M)) {u ∘ ⇑σ⁻¹} ∧
      P.withDensity (fun ω ↦ ENNReal.ofReal (q ^ finitaryInvDiff g ω))
          (prefixProj Bool M ⁻¹' {u}) =
        ENNReal.ofReal (q ^ ((wordInv u : ℤ) - (wordInv (u ∘ ⇑σ⁻¹) : ℤ))) *
          (P.map (prefixProj Bool M)) {u} := by
  intro σ; have hmp : Measurable (prefixProj Bool M) := measurable_prefixProj M
  have hpre : (fun ω : ℕ → Bool ↦ g⁻¹ • ω) ⁻¹' (prefixProj Bool M ⁻¹' {u}) =
      prefixProj Bool M ⁻¹' {u ∘ ⇑σ⁻¹} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, prefixProj_apply,
      finitaryPerm_smul_path_apply, FinitaryPerm.toPerm_inv, inv_inv, Function.comp_apply]
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · have hj := h (σ⁻¹ j)
      have hval : FinitaryPerm.toPerm g (σ⁻¹ j).val = j.val := by
        change (σ (σ⁻¹ j)).val = j.val; simp
      rwa [hval] at hj
    · have hval : (σ i).val = FinitaryPerm.toPerm g i.val := rfl
      simpa [hval] using h (σ i)
  have hconst : ∀ ω ∈ prefixProj Bool M ⁻¹' {u},
      ENNReal.ofReal (q ^ finitaryInvDiff g ω) =
        ENNReal.ofReal (q ^ ((wordInv u : ℤ) - (wordInv (u ∘ ⇑σ⁻¹) : ℤ))) := fun ω hω ↦ by
    have hωu : prefixProj Bool M ω = u := hω
    rw [finitaryInvDiff_eq_of_forall_ge_fixed g ω hM,
      prefixProj_smul_eq_comp_restrictPerm_inv g ω hM, hωu]
  exact ⟨by rw [Measure.map_apply (measurable_const_smul g⁻¹) (hmp (measurableSet_singleton u)),
      hpre, Measure.map_apply hmp (measurableSet_singleton (u ∘ ⇑σ⁻¹))],
    by rw [withDensity_apply _ (hmp (measurableSet_singleton u)),
      setLIntegral_congr_fun (hmp (measurableSet_singleton u)) hconst,
      lintegral_const, Measure.restrict_apply_univ,
      Measure.map_apply hmp (measurableSet_singleton u)]⟩

/-- Radon--Nikodym quasi-invariance characterization of `IsQExchangeableInf` (`0 < q`, finite `P`)
under `FinitaryPerm`. -/
theorem isQExchangeableInf_iff_finitaryPerm_withDensity {q : ℝ} (hq : 0 < q)
    (P : Measure (ℕ → Bool)) [IsFiniteMeasure P] : IsQExchangeableInf q P ↔
      ∀ g : FinitaryPerm, P.map (fun ω : ℕ → Bool ↦ g⁻¹ • ω) =
        P.withDensity (fun ω ↦ ENNReal.ofReal (q ^ finitaryInvDiff g ω)) := by
  constructor
  · intro hP g
    have hpref := (isQExchangeableInf_iff_forall_prefix hq P).mp hP
    let N := finitarySupportBound g
    have hagree_ge : ∀ M : ℕ, N ≤ M →
        (P.map (fun ω : ℕ → Bool ↦ g⁻¹ • ω)).map (prefixProj Bool M) =
          (P.withDensity (fun ω ↦ ENNReal.ofReal (q ^ finitaryInvDiff g ω))).map
            (prefixProj Bool M) := fun M hNM ↦ by
      have hM : ∀ m, M ≤ m → FinitaryPerm.toPerm g m = m := fun _ hm ↦
        toPerm_fixed_of_finitarySupportBound_le g (le_trans hNM hm)
      rw [measure_finite_eq_iff]; intro u
      have hmp := measurable_prefixProj (α := Bool) M
      obtain ⟨h1, h2⟩ := cylinder_smul_and_withDensity q P g hM u
      rw [Measure.map_apply hmp (measurableSet_singleton u),
        Measure.map_apply hmp (measurableSet_singleton u), h1, h2]
      exact hpref M (restrictPermOfFixed (FinitaryPerm.toPerm g) M hM) u
    refine measure_eq_of_prefixProj_map_eq fun n ↦ ?_
    let M := max n N
    let res : (Fin M → Bool) → (Fin n → Bool) := fun y i ↦ y (i.castLE (le_max_left n N))
    have hres : Measurable res := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    rw [show prefixProj Bool n = res ∘ prefixProj Bool M by ext ω i; simp [res, prefixProj_apply],
      ← Measure.map_map hres (measurable_prefixProj M),
      ← Measure.map_map hres (measurable_prefixProj M), hagree_ge M (le_max_right n N)]
  · intro hg n w i
    let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap i.castSucc i.succ
    let π : Equiv.Perm ℕ := Equiv.Perm.viaFintypeEmbedding τ Fin.valEmbedding
    have hπ_fixed : ∀ m, n + 2 ≤ m → π m = m := fun _ hm ↦ by
      refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ Fin.valEmbedding ?_
      rintro ⟨j, rfl⟩; exact j.isLt.not_ge hm
    let g : FinitaryPerm := FinitaryPerm.ofPerm π
      (finite_compl_fixedBy_of_eventually_eq_self ⟨n + 2, hπ_fixed⟩)
    have hrestr : restrictPermOfFixed (FinitaryPerm.toPerm g) (n + 2) hπ_fixed = τ := by
      ext j; simpa [restrictPermOfFixed, g, π] using
        Equiv.Perm.viaFintypeEmbedding_apply_image τ Fin.valEmbedding j
    obtain ⟨h1, h2⟩ := cylinder_smul_and_withDensity q P g hπ_fixed w
    have heq := congrArg (fun ν : Measure (ℕ → Bool) ↦ ν (prefixProj Bool (n + 2) ⁻¹' {w})) (hg g)
    rwa [h1, h2, hrestr, show τ⁻¹ = Equiv.swap i.castSucc i.succ from Equiv.swap_inv _ _,
      wordInv_sub_wordInv_comp_swap] at heq

/-- At `q = 1`, for any finite measure `P`, `IsQExchangeableInf 1 P ↔ ExchangeableLaw P`. -/
theorem isQExchangeableInf_one_iff (P : Measure (ℕ → Bool)) [IsFiniteMeasure P] :
    IsQExchangeableInf 1 P ↔ ExchangeableLaw P := by
  rw [isQExchangeableInf_iff_finitaryPerm_withDensity zero_lt_one P,
    exchangeableLaw_iff_smulInvariantMeasure]
  simp only [one_zpow, ENNReal.ofReal_one, show P.withDensity (fun _ ↦ (1 : ℝ≥0∞)) = P from
    withDensity_one]
  refine ⟨fun h ↦ ⟨fun g s hs ↦ ?_⟩, fun hinv g ↦ Measure.ext fun s hs ↦ ?_⟩
  · have hg := congrArg (fun ν : Measure (ℕ → Bool) ↦ ν s) (h g⁻¹)
    rwa [inv_inv, Measure.map_apply (measurable_const_smul g) hs] at hg
  · rw [Measure.map_apply (measurable_const_smul g⁻¹) hs]; exact hinv.measure_preimage_smul g⁻¹ hs

end InfiniteQExchangeability

/-! ### 5. Finite extreme $q$-exchangeable measures and `Set.extremePoints` -/

section ExtremeQMeasures

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (t : Set α) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, ih]

private noncomputable def weightedLevelMeasure (stat : {m : ℕ} → (Fin m → Bool) → ℕ)
    (q : ℝ) (n k : ℕ) : Measure (Fin n → Bool) :=
  if 0 < q ∧ k ≤ n then
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
      ENNReal.ofReal (q ^ stat w / QAnalogue.qBinom q n k) • Measure.dirac w
  else 0

private lemma weightedLevelMeasure_singleton {stat : {m : ℕ} → (Fin m → Bool) → ℕ}
    {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) (w : Fin n → Bool) :
    weightedLevelMeasure stat q n k {w} =
      if trueCount w = k then ENNReal.ofReal (q ^ stat w / QAnalogue.qBinom q n k) else 0 := by
  rw [weightedLevelMeasure, ite_eq_left ⟨hq, hk⟩, measure_finset_sum_apply]
  by_cases htc : trueCount w = k
  · rw [ite_eq_left htc, Finset.sum_eq_single w (fun u _ huw ↦ by
      simp [Measure.dirac_apply' u (measurableSet_singleton w), Ne.symm huw])
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, htc⟩) hnot)]; simp
  · rw [ite_eq_right htc]; exact Finset.sum_eq_zero fun u hu ↦ by
      simp [Measure.dirac_apply' u (measurableSet_singleton w),
        show w ≠ u from fun heq ↦ htc (heq ▸ (Finset.mem_filter.mp hu).2)]

private lemma weightedLevelMeasure_real_singleton {stat : {m : ℕ} → (Fin m → Bool) → ℕ}
    {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) (w : Fin n → Bool) :
    (weightedLevelMeasure stat q n k).real {w} =
      if trueCount w = k then q ^ stat w / QAnalogue.qBinom q n k else 0 := by
  rw [measureReal_def, weightedLevelMeasure_singleton hq hk w]; split_ifs
  · exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hq.le _) (qBinom_pos hq hk).le)
  · simp

private lemma isProbabilityMeasure_weightedLevelMeasure {stat : {m : ℕ} → (Fin m → Bool) → ℕ}
    {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n)
    (hsum : (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k), q ^ stat w) =
      QAnalogue.qBinom q n k) : IsProbabilityMeasure (weightedLevelMeasure stat q n k) := ⟨by
  rw [weightedLevelMeasure, ite_eq_left ⟨hq, hk⟩, measure_finset_sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      div_nonneg (pow_nonneg hq.le _) (qBinom_pos hq hk).le,
    ← Finset.sum_div, hsum, div_self (qBinom_pos hq hk).ne', ENNReal.ofReal_one]⟩

/-- The $k$-th finite extreme $q$-exchangeable measure $e^q_{n, k}$ on `Fin n → Bool`, assigning
weight $q^{\mathrm{coinv}(w)} / \binom{n}{k}_q$ on `{w | trueCount w = k}` for `0 < q, k ≤ n`. -/
noncomputable def extremeQMeasure (q : ℝ) (n k : ℕ) : Measure (Fin n → Bool) :=
  if 0 < q ∧ k ≤ n then
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
      ENNReal.ofReal (q ^ wordCoinv w / QAnalogue.qBinom q n k) • Measure.dirac w
  else 0

/-- Definitional unfolding of `extremeQMeasure`. -/
theorem extremeQMeasure_def (q : ℝ) (n k : ℕ) : extremeQMeasure q n k =
    if 0 < q ∧ k ≤ n then
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
        ENNReal.ofReal (q ^ wordCoinv w / QAnalogue.qBinom q n k) • Measure.dirac w
    else 0 := rfl

/-- Outside `0 < q ∧ k ≤ n`, `extremeQMeasure q n k` vanishes. -/
@[simp, grind =] theorem extremeQMeasure_of_invalid {q : ℝ} {n k : ℕ} (h : ¬ (0 < q ∧ k ≤ n)) :
    extremeQMeasure q n k = 0 := ite_eq_right h

/-- Singleton mass of `extremeQMeasure q n k` for `0 < q` and `k ≤ n`. -/
@[simp, grind =] theorem extremeQMeasure_singleton {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n)
    (w : Fin n → Bool) : extremeQMeasure q n k {w} =
      if trueCount w = k then ENNReal.ofReal (q ^ wordCoinv w / QAnalogue.qBinom q n k) else 0 :=
  weightedLevelMeasure_singleton hq hk w

/-- For `0 < q` and `k ≤ n`, `extremeQMeasure q n k` is a probability measure. -/
theorem isProbabilityMeasure_extremeQMeasure {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (extremeQMeasure q n k) :=
  isProbabilityMeasure_weightedLevelMeasure hq hk (sum_pow_wordCoinv_eq_qBinom q n k)

/-- Real singleton mass of `extremeQMeasure q n k` for `0 < q` and `k ≤ n`. -/
theorem extremeQMeasure_real_singleton {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n)
    (w : Fin n → Bool) : (extremeQMeasure q n k).real {w} =
      if trueCount w = k then q ^ wordCoinv w / QAnalogue.qBinom q n k else 0 :=
  weightedLevelMeasure_real_singleton hq hk w

/-- At `q = 1` and `k ≤ n`, `extremeQMeasure 1 n k` assigns real mass `1 / n.choose k` on
`{w | trueCount w = k}`. -/
theorem extremeQMeasure_one_real_singleton {n k : ℕ} (hk : k ≤ n) (w : Fin n → Bool) :
    (extremeQMeasure 1 n k).real {w} =
      if trueCount w = k then 1 / (Nat.choose n k : ℝ) else 0 := by
  rw [extremeQMeasure_real_singleton zero_lt_one hk w, one_pow, QAnalogue.qBinom_one_left]

/-- For `0 < q`, `extremeQMeasure q n k` is $q$-exchangeable for all `n, k : ℕ`. -/
theorem isQExchangeable_extremeQMeasure {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    IsQExchangeable q (extremeQMeasure q n k) := by
  by_cases hk : k ≤ n
  · rw [isQExchangeable_iff_singleton_eq_splitBoolWord hq]; intro w
    rw [extremeQMeasure_singleton hq hk w,
      extremeQMeasure_singleton hq hk (splitBoolWord n (trueCount w)),
      trueCount_splitBoolWord (trueCount_le w)]
    split_ifs <;> simp [← ENNReal.ofReal_mul (pow_nonneg hq.le _), div_eq_mul_inv]
  · rw [extremeQMeasure_of_invalid (by tauto)]; exact isQExchangeable_zero_measure q n

/-- For `0 < q` and `j ≤ n`, `extremeQMeasure q n j {w | trueCount w = k}` is `1` if `j = k` and
`0` otherwise. -/
theorem extremeQMeasure_setOf_trueCount_eq {q : ℝ} (hq : 0 < q) {n j : ℕ} (hj : j ≤ n) (k : ℕ) :
    extremeQMeasure q n j {w : Fin n → Bool | trueCount w = k} = if j = k then 1 else 0 := by
  have hprob := isProbabilityMeasure_extremeQMeasure hq hj
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left rfl]
    have hcompl : extremeQMeasure q n j {w : Fin n → Bool | trueCount w = j}ᶜ = 0 := by
      rw [extremeQMeasure_def, ite_eq_left ⟨hq, hj⟩, measure_finset_sum_apply]
      exact Finset.sum_eq_zero fun w hw ↦ by
        simp [Measure.dirac_apply' w MeasurableSet.of_discrete, (Finset.mem_filter.mp hw).2]
    have hsum : (1 : ℝ≥0∞) = extremeQMeasure q n j {w | trueCount w = j} +
        extremeQMeasure q n j {w | trueCount w = j}ᶜ := by
      rw [← hprob.measure_univ, ← Set.union_compl_self {w : Fin n → Bool | trueCount w = j},
        measure_union disjoint_compl_right MeasurableSet.of_discrete]
    rw [hcompl, add_zero] at hsum; exact hsum.symm
  · rw [ite_eq_right hjk, extremeQMeasure_def, ite_eq_left ⟨hq, hj⟩, measure_finset_sum_apply]
    exact Finset.sum_eq_zero fun w hw ↦ by
      simp [Measure.dirac_apply' w MeasurableSet.of_discrete, (Finset.mem_filter.mp hw).2, hjk]

/-- Level-set decomposition of any $q$-exchangeable measure `P` on `Fin n → Bool` (`0 < q`):
`P = ∑ k ∈ Finset.range (n + 1), P {w | trueCount w = k} • extremeQMeasure q n k`. -/
theorem eq_sum_extremeQMeasure {q : ℝ} (hq : 0 < q) {n : ℕ} {P : Measure (Fin n → Bool)}
    (hP : IsQExchangeable q P) : P = ∑ k ∈ Finset.range (n + 1),
      P {w : Fin n → Bool | trueCount w = k} • extremeQMeasure q n k := by
  rw [measure_finite_eq_iff]; intro w
  let m := trueCount w
  have hmn : m ≤ n := trueCount_le w
  have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
  rw [measure_finset_sum_apply, Finset.sum_eq_single m]
  · rw [_root_.smul_apply, smul_eq_mul, extremeQMeasure_singleton hq hmn w, ite_eq_left rfl]
    have hsplit_eq := (isQExchangeable_iff_singleton_eq_splitBoolWord hq P).mp hP
    have hlvl : P {u : Fin n → Bool | trueCount u = m} =
        ENNReal.ofReal (QAnalogue.qBinom q n m) * P {splitBoolWord n m} := by
      rw [show {u : Fin n → Bool | trueCount u = m} =
          ((Finset.univ.filter (fun u : Fin n → Bool ↦ trueCount u = m)) : Set _) by ext u; simp,
        ← sum_measure_singleton,
        Finset.sum_congr rfl (fun u hu ↦ by rw [hsplit_eq u, (Finset.mem_filter.mp hu).2]),
        ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg hq.le _),
        sum_pow_wordCoinv_eq_qBinom]
    have hqb := qBinom_pos hq hmn
    rw [hlvl, mul_right_comm, ← ENNReal.ofReal_mul hqb.le, mul_div_cancel₀ _ hqb.ne', hsplit_eq w]
  · exact fun k hk hkm ↦ by
      rw [_root_.smul_apply, smul_eq_mul,
        extremeQMeasure_singleton hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) w,
        ite_eq_right hkm.symm, mul_zero]
  · exact fun hnot ↦ absurd hm_mem hnot

private lemma sum_levelSet_measure_eq_univ {n : ℕ} (P : Measure (Fin n → Bool)) :
    (∑ k ∈ Finset.range (n + 1), P {w : Fin n → Bool | trueCount w = k}) = P Set.univ := by
  rw [show (Set.univ : Set (Fin n → Bool)) = ⋃ k ∈ Finset.range (n + 1), {w | trueCount w = k} by
    ext w; simp [trueCount_le w], measure_biUnion_finset]
  · exact fun i _ j _ hij ↦ Set.disjoint_left.mpr fun _ hwi hwj ↦ hij (hwi.symm.trans hwj)
  · exact fun _ _ ↦ MeasurableSet.of_discrete

/-- For `0 < q`, the extreme points of the convex set of $q$-exchangeable probability measures on
`Fin n → Bool` are precisely `{extremeQMeasure q n k | k ≤ n}`. -/
theorem extremePoints_qExchangeable_probabilityMeasures {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Set.extremePoints ℝ≥0∞
      {P : Measure (Fin n → Bool) | IsQExchangeable q P ∧ IsProbabilityMeasure P} =
      (fun k ↦ extremeQMeasure q n k) '' Set.Iic n := by
  let S : Set (Measure (Fin n → Bool)) := {P | IsQExchangeable q P ∧ IsProbabilityMeasure P}
  ext P; simp only [Set.mem_image, Set.mem_Iic]; constructor
  · intro hPext
    obtain ⟨⟨hPexch, hPprob⟩, hextr⟩ := mem_extremePoints_iff_left.mp hPext
    let c : ℕ → ℝ≥0∞ := fun j ↦ P {w : Fin n → Bool | trueCount w = j}
    have hsum : ∑ j ∈ Finset.range (n + 1), c j = 1 := by
      rw [sum_levelSet_measure_eq_univ, hPprob.measure_univ]
    obtain ⟨k, hk_mem, hck_pos⟩ : ∃ k ∈ Finset.range (n + 1), 0 < c k := by
      by_contra! hall
      exact one_ne_zero (hsum.symm.trans
        (Finset.sum_eq_zero fun j hj ↦ nonpos_iff_eq_zero.mp (hall j hj)))
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    refine ⟨k, hkn, ?_⟩
    rcases eq_or_lt_of_le (hsum ▸ Finset.single_le_sum (fun _ _ ↦ bot_le) hk_mem) with hck_eq | hlt
    · have herase_zero : ∑ j ∈ (Finset.range (n + 1)).erase k, c j = 0 := by
        have hsplit := Finset.add_sum_erase (Finset.range (n + 1)) c hk_mem
        rw [hsum, hck_eq] at hsplit
        exact WithTop.add_left_cancel ENNReal.one_ne_top (hsplit.trans (add_zero 1).symm)
      have hcj_zero : ∀ j ∈ (Finset.range (n + 1)).erase k,
          P {w : Fin n → Bool | trueCount w = j} = 0 :=
        fun j hj ↦ (Finset.sum_eq_zero_iff.mp herase_zero) j hj
      rw [eq_sum_extremeQMeasure hq hPexch, ← Finset.add_sum_erase _ _ hk_mem,
        show P {w | trueCount w = k} • extremeQMeasure q n k = extremeQMeasure q n k by
          change c k • extremeQMeasure q n k = _; rw [hck_eq, one_smul],
        Finset.sum_eq_zero (fun j hj ↦ by rw [hcj_zero j hj, zero_smul]), add_zero]
    · let b : ℝ≥0∞ := 1 - c k
      have hb_pos : 0 < b := tsub_pos_iff_lt.mpr hlt
      have hb_ne_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      have hab : c k + b = 1 := add_tsub_cancel_of_le hlt.le
      have herase_sum : ∑ j ∈ (Finset.range (n + 1)).erase k, c j = b :=
        WithTop.add_left_cancel (ne_top_of_lt (hlt.trans_le le_rfl))
          ((Finset.add_sum_erase (Finset.range (n + 1)) c hk_mem).trans (hsum.trans hab.symm))
      let R : Measure (Fin n → Bool) :=
        ∑ j ∈ (Finset.range (n + 1)).erase k, c j • extremeQMeasure q n j
      have hR_exch : IsQExchangeable q R := by
        classical
        exact Finset.sum_induction _ (IsQExchangeable q) (fun _ _ ↦ IsQExchangeable.add)
          (isQExchangeable_zero_measure q n) fun j _ ↦
            (isQExchangeable_extremeQMeasure hq n j).smul (c j)
      have hR_univ : R Set.univ = b := by
        rw [measure_finset_sum_apply, Finset.sum_congr rfl (fun j hj ↦ ?_), herase_sum]
        have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
        rw [_root_.smul_apply, smul_eq_mul,
          (isProbabilityMeasure_extremeQMeasure hq hjn).measure_univ, mul_one]
      refine hextr (extremeQMeasure q n k)
        ⟨isQExchangeable_extremeQMeasure hq n k, isProbabilityMeasure_extremeQMeasure hq hkn⟩
        (b⁻¹ • R) ⟨hR_exch.smul b⁻¹, ⟨by
          rw [_root_.smul_apply, smul_eq_mul, hR_univ,
            ENNReal.inv_mul_cancel hb_pos.ne' hb_ne_top]⟩⟩
        ⟨c k, b, hck_pos, hb_pos, hab, ?_⟩
      rw [smul_smul, ENNReal.mul_inv_cancel hb_pos.ne' hb_ne_top, one_smul]
      exact (Finset.add_sum_erase (Finset.range (n + 1))
        (fun j ↦ c j • extremeQMeasure q n j) hk_mem).trans (eq_sum_extremeQMeasure hq hPexch).symm
  · rintro ⟨k, hkn, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨isQExchangeable_extremeQMeasure hq n k,
      isProbabilityMeasure_extremeQMeasure hq hkn⟩, ?_⟩
    rintro P₁ ⟨hP₁_exch, hP₁_prob⟩ P₂ _ ⟨a, _, ha, _, _, hcomb⟩
    have hP₁_zero : ∀ j, j ≠ k → P₁ {w : Fin n → Bool | trueCount w = j} = 0 := fun j hjk ↦ by
      have heval := congrArg (fun ν : Measure _ ↦ ν {w | trueCount w = j}) hcomb
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        extremeQMeasure_setOf_trueCount_eq hq hkn j, ite_eq_right hjk.symm, add_eq_zero] at heval
      exact (mul_eq_zero.mp heval.1).resolve_left ha.ne'
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    have hP₁_k : P₁ {w : Fin n → Bool | trueCount w = k} = 1 := by
      have hsum := sum_levelSet_measure_eq_univ P₁
      rwa [hP₁_prob.measure_univ, ← Finset.add_sum_erase _ _ hk_mem,
        Finset.sum_eq_zero (fun j hj ↦ hP₁_zero j (Finset.ne_of_mem_erase hj)), add_zero] at hsum
    rw [eq_sum_extremeQMeasure hq hP₁_exch, ← Finset.add_sum_erase _ _ hk_mem, hP₁_k, one_smul,
      Finset.sum_eq_zero (fun j hj ↦ by rw [hP₁_zero j (Finset.ne_of_mem_erase hj), zero_smul]),
      add_zero]

/-- Specialization at `q = 1`: the extreme points of permutation-symmetric probability measures on
`Fin n → Bool` are `{extremeQMeasure 1 n k | k ≤ n}`. -/
theorem extremePoints_isSymmetricTupleLaw_probabilityMeasures (n : ℕ) :
    Set.extremePoints ℝ≥0∞
      {P : Measure (Fin n → Bool) | IsSymmetricTupleLaw P ∧ IsProbabilityMeasure P} =
      (fun k ↦ extremeQMeasure 1 n k) '' Set.Iic n := by
  rw [show {P : Measure (Fin n → Bool) | IsSymmetricTupleLaw P ∧ IsProbabilityMeasure P} =
      {P | IsQExchangeable 1 P ∧ IsProbabilityMeasure P} by
    ext P; simp only [Set.mem_ofPred_eq, isQExchangeable_one_iff]]
  exact extremePoints_qExchangeable_probabilityMeasures zero_lt_one n

/-- Prefix-marginal probability of `extremeQMeasure q n n₁` (`0 < q`, `n₁ ≤ n`, `k ≤ n`, `k₁ ≤ k`)
at `splitBoolWord k k₁`:
`q ^ ((n₁ - k₁) * (k - k₁)) * (intQBinom q (n - k) (n₁ - k₁) / qBinom q n n₁)`. -/
theorem extremeQMeasure_map_prefix_real_splitBoolWord {q : ℝ} (hq : 0 < q) {n n₁ k k₁ : ℕ}
    (hn₁ : n₁ ≤ n) (hk : k ≤ n) (hk₁ : k₁ ≤ k) :
    ((extremeQMeasure q n n₁).map
        (fun (x : Fin n → Bool) (i : Fin k) ↦ x (i.castLE hk))).real {splitBoolWord k k₁} =
      q ^ (((n₁ : ℤ) - (k₁ : ℤ)) * ((k : ℤ) - (k₁ : ℤ))) *
        (intQBinom q (n - k) ((n₁ : ℤ) - (k₁ : ℤ)) / QAnalogue.qBinom q n n₁) := by
  have _ : IsProbabilityMeasure (extremeQMeasure q n n₁) :=
    isProbabilityMeasure_extremeQMeasure hq hn₁
  let π : (Fin n → Bool) → (Fin k → Bool) := fun x i ↦ x (i.castLE hk)
  rw [map_measureReal_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (i.castLE hk))
    (measurableSet_singleton _)]
  have hset : π ⁻¹' {splitBoolWord k k₁} =
      ↑(Finset.univ.filter fun x : Fin n → Bool ↦ π x = splitBoolWord k k₁) := by ext x; simp
  rw [hset, ← sum_measureReal_singleton]
  let gl : (Fin (n - k) → Bool) → (Fin n → Bool) := fun v ↦
    Fin.append (splitBoolWord k k₁) v ∘ Fin.cast (Nat.add_sub_of_le hk).symm
  have htc_gl : ∀ v, trueCount (gl v) = k₁ + trueCount v := fun v ↦ by
    dsimp only [gl]; rw [trueCount_comp_finCast, trueCount_append, trueCount_splitBoolWord hk₁]
  have hbij : (∑ x ∈ Finset.univ.filter (fun x ↦ π x = splitBoolWord k k₁),
        (extremeQMeasure q n n₁).real {x}) =
      ∑ v : Fin (n - k) → Bool, (extremeQMeasure q n n₁).real {gl v} := by
    refine (Finset.sum_bij (fun v _ ↦ gl v) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro v _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext i; simp [π, gl, show Fin.cast (Nat.add_sub_of_le hk).symm (i.castLE hk) =
        Fin.castAdd (n - k) i from Fin.ext rfl]
    · intro v₁ _ v₂ _ h
      ext j; simpa [gl] using congrFun h (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j))
    · intro x hx
      have hπx : π x = splitBoolWord k k₁ := (Finset.mem_filter.mp hx).2
      refine ⟨fun j ↦ x (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j)), Finset.mem_univ _, ?_⟩
      ext i; dsimp only [gl, Function.comp_apply]
      by_cases hik : i.val < k
      · rw [show Fin.cast (Nat.add_sub_of_le hk).symm i = Fin.castAdd (n - k) ⟨i.val, hik⟩ from
            Fin.ext rfl, Fin.append_left, ← hπx]; exact congrArg x (Fin.ext rfl)
      · rw [show Fin.cast (Nat.add_sub_of_le hk).symm i = Fin.natAdd k ⟨i.val - k, by omega⟩ from
            Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hik)]), Fin.append_right]
        exact congrArg x (Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hik)]))
  rw [hbij]
  by_cases hk₁n₁ : k₁ ≤ n₁
  · rw [show (n₁ : ℤ) - (k₁ : ℤ) = ((n₁ - k₁ : ℕ) : ℤ) by omega,
      show (k : ℤ) - (k₁ : ℤ) = ((k - k₁ : ℕ) : ℤ) by omega,
      intQBinom_natCast, ← Nat.cast_mul, zpow_natCast]
    have hsum_flt : (∑ v : Fin (n - k) → Bool, (extremeQMeasure q n n₁).real {gl v}) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (n - k) → Bool ↦ trueCount v = n₁ - k₁),
          q ^ ((n₁ - k₁) * (k - k₁) + wordCoinv v) / QAnalogue.qBinom q n n₁ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [extremeQMeasure_real_singleton hq hn₁ (gl v)]
      have hc_v := htc_gl v
      have hcoinv_gl : wordCoinv (gl v) = (k - k₁) * trueCount v + wordCoinv v := by
        dsimp only [gl]; rw [wordCoinv_comp_finCast, wordCoinv_append, wordCoinv_splitBoolWord,
          trueCount_splitBoolWord hk₁]; ring
      by_cases hv : trueCount v = n₁ - k₁
      · rw [ite_eq_left (by omega), ite_eq_left hv, hcoinv_gl, hv, mul_comm (k - k₁) (n₁ - k₁)]
      · rw [ite_eq_right (by omega), ite_eq_right hv]
    rw [hsum_flt, ← Finset.sum_div, ← mul_div_assoc,
      ← sum_pow_wordCoinv_eq_qBinom q (n - k) (n₁ - k₁), Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ pow_add _ _ _
  · rw [intQBinom_of_neg q (n - k) (by omega), zero_div, mul_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hc_v := htc_gl v
    rw [extremeQMeasure_real_singleton hq hn₁ (gl v), ite_eq_right (by omega)]

end ExtremeQMeasures

/-! ### 6. Counterexample to the literal `wordInv`-weighted formula -/

section ErratumCounterexample

/-- The literal printed weight measure assigning $q^{\mathrm{inv}(w)} / \binom{n}{k}_q$ on
`{w | trueCount w = k}` for `0 < q` and `k ≤ n`, and `0` otherwise. -/
noncomputable def printedExtremeQMeasure (q : ℝ) (n k : ℕ) : Measure (Fin n → Bool) :=
  if 0 < q ∧ k ≤ n then
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
      ENNReal.ofReal (q ^ wordInv w / QAnalogue.qBinom q n k) • Measure.dirac w
  else 0

/-- Definitional unfolding of `printedExtremeQMeasure`. -/
theorem printedExtremeQMeasure_def (q : ℝ) (n k : ℕ) : printedExtremeQMeasure q n k =
    if 0 < q ∧ k ≤ n then
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
        ENNReal.ofReal (q ^ wordInv w / QAnalogue.qBinom q n k) • Measure.dirac w
    else 0 := rfl

/-- Singleton mass of `printedExtremeQMeasure q n k` for `0 < q` and `k ≤ n`. -/
@[simp, grind =] theorem printedExtremeQMeasure_singleton {q : ℝ} (hq : 0 < q) {n k : ℕ}
    (hk : k ≤ n) (w : Fin n → Bool) : printedExtremeQMeasure q n k {w} =
      if trueCount w = k then ENNReal.ofReal (q ^ wordInv w / QAnalogue.qBinom q n k) else 0 :=
  weightedLevelMeasure_singleton hq hk w

/-- For `0 < q` and `k ≤ n`, `printedExtremeQMeasure q n k` is a probability measure. -/
theorem isProbabilityMeasure_printedExtremeQMeasure {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (printedExtremeQMeasure q n k) :=
  isProbabilityMeasure_weightedLevelMeasure hq hk (sum_pow_wordInv_eq_qBinom q n k)

/-- Real singleton mass of `printedExtremeQMeasure q n k` for `0 < q` and `k ≤ n`. -/
theorem printedExtremeQMeasure_real_singleton {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n)
    (w : Fin n → Bool) : (printedExtremeQMeasure q n k).real {w} =
      if trueCount w = k then q ^ wordInv w / QAnalogue.qBinom q n k else 0 :=
  weightedLevelMeasure_real_singleton hq hk w

private lemma qBinom_two_one (q : ℝ) : QAnalogue.qBinom q 2 1 = 1 + q := by
  rw [QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

/-- At `(n, k) = (2, 1)` and `0 < q`, `printedExtremeQMeasure q 2 1` assigns real mass
`q / (1 + q)` to `![true, false]` and `1 / (1 + q)` to `![false, true]`. -/
theorem printedExtremeQMeasure_two_one_real_pairs {q : ℝ} (hq : 0 < q) :
    (printedExtremeQMeasure q 2 1).real {![true, false]} = q / (1 + q) ∧
      (printedExtremeQMeasure q 2 1).real {![false, true]} = 1 / (1 + q) := by
  rw [printedExtremeQMeasure_real_singleton hq (by decide : 1 ≤ 2) ![true, false],
    printedExtremeQMeasure_real_singleton hq (by decide : 1 ≤ 2) ![false, true],
    ite_eq_left (by decide), ite_eq_left (by decide),
    show wordInv ![true, false] = 1 by decide, show wordInv ![false, true] = 0 by decide,
    pow_one, pow_zero, qBinom_two_one]
  exact ⟨rfl, rfl⟩

/-- For every `q ∈ (0, 1)`, `printedExtremeQMeasure q 2 1` violates the adjacent-transposition
scaling law at `w = ![true, false]` and `i = 0`. -/
theorem printedExtremeQMeasure_real_swap_ne {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    (printedExtremeQMeasure q 2 1).real
        {![true, false] ∘ ⇑(Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ)} ≠
      q ^ (boolBit (![true, false] (0 : Fin 1).castSucc) -
          boolBit (![true, false] (0 : Fin 1).succ)) *
        (printedExtremeQMeasure q 2 1).real {![true, false]} := by
  have hswap : (![true, false] : Fin 2 → Bool) ∘
      ⇑(Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ) = ![false, true] := by decide
  obtain ⟨h10, h01⟩ := printedExtremeQMeasure_two_one_real_pairs hq₀
  rw [hswap, h01, h10]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, boolBit_true, boolBit_false, sub_zero, zpow_one]
  intro heq; have hpos : (0 : ℝ) < 1 + q := by linarith
  have h1 := congrArg (· * (1 + q)) heq; field_simp [hpos.ne'] at h1; nlinarith

/-- Counterexample: for every `q ∈ (0, 1)`, `printedExtremeQMeasure q 2 1` fails
`IsQExchangeable q`. -/
theorem not_isQExchangeable_printedExtremeQMeasure {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ¬ IsQExchangeable q (printedExtremeQMeasure q 2 1) := by
  have _ := isProbabilityMeasure_printedExtremeQMeasure hq₀ (by decide : 1 ≤ 2)
  rw [isQExchangeable_succ_iff_adjacent_swap_real hq₀]
  exact fun hall ↦ printedExtremeQMeasure_real_swap_ne hq₀ hq₁ (hall 0 ![true, false])

/-- Counterexample: for every `q ∈ (0, 1)`, the first-coordinate marginal of
`printedExtremeQMeasure q 2 1` at `splitBoolWord 1 1` equals `q / (1 + q) ≠ 1 / (1 + q)`. -/
theorem printedExtremeQMeasure_map_prefix_ne_first_computation {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ((printedExtremeQMeasure q 2 1).map
        (fun (x : Fin 2 → Bool) (i : Fin 1) ↦ x (i.castLE (by decide : 1 ≤ 2)))).real
        {splitBoolWord 1 1} ≠
      q ^ ((1 - 1) * (1 - 1)) *
        (QAnalogue.qBinom q (2 - 1) (1 - 1) / QAnalogue.qBinom q 2 1) := by
  have _ := isProbabilityMeasure_printedExtremeQMeasure hq₀ (by decide : 1 ≤ 2)
  let π : (Fin 2 → Bool) → (Fin 1 → Bool) := fun x i ↦ x (i.castLE (by decide : 1 ≤ 2))
  have hpre : π ⁻¹' {splitBoolWord 1 1} = {![true, false], ![true, true]} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, π]
    revert x; decide
  rw [map_measureReal_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (measurableSet_singleton _), hpre, Set.insert_eq,
    measureReal_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton _)]
  have htt : (printedExtremeQMeasure q 2 1).real {![true, true]} = 0 := by
    rw [printedExtremeQMeasure_real_singleton hq₀ (by decide : 1 ≤ 2), ite_eq_right (by decide)]
  rw [(printedExtremeQMeasure_two_one_real_pairs hq₀).1, htt, add_zero, Nat.sub_self, mul_zero,
    pow_zero, one_mul, QAnalogue.qBinom_zero_right, qBinom_two_one]
  intro heq; have hpos : (0 : ℝ) < 1 + q := by linarith
  have h1 := congrArg (· * (1 + q)) heq; field_simp [hpos.ne'] at h1; linarith

end ErratumCounterexample

end Papers.arxiv_2506_01176
