module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Numbers with Four Close Factorizations

Foundational definitions, structural accessors, skew identities, ratio functions, optimal
asymptotic constant, and numerical benchmarks for integers admitting $k$ close factorizations
$$n = A B = (A + a_0)(B - b_0) = \cdots = (A + a_{k-2})(B - b_{k-2})$$
with $1 \le B \le A$, $1 \le a_0 < a_1 < \cdots < a_{k-2} \le C$, and
$1 \le b_0 < b_1 < \cdots < b_{k-2} \le C$ (indexed $0$-based on $\mathrm{Fin}(k - 1)$).

## Main declarations

- `Papers.arxiv_2508_02818.CloseFactorizations`,
  `Papers.arxiv_2508_02818.CloseFactorizations_def`: predicate for $k$ close factorizations of
  $n$ with closeness bound $C \in \mathbb{R}$, together with accessors and consequences
  (`one_le_B`, `B_le_A`, `one_le_a`, `a_le_C`, `a_strictMono`, `one_le_b`, `b_le_C`,
  `b_strictMono`, `eq_mul`, `eq_mul_shift`, `one_le_A`, `one_le_n`, `one_le_B_sub`, `factor_eq`,
  and `with_last_a` for $2 \le k$).
- `Papers.arxiv_2508_02818.skew`, `Papers.arxiv_2508_02818.skew_def`,
  `Papers.arxiv_2508_02818.skew_self`, `Papers.arxiv_2508_02818.skew_antisymm`,
  `Papers.arxiv_2508_02818.skew_mul_B`, `Papers.arxiv_2508_02818.skew_mul_A`,
  `Papers.arxiv_2508_02818.skew_pos`: skew determinant $a_i b_j - a_j b_i$, symmetry,
  multiplication identities with $B$ and $A$, and positivity for $j < i$.
- `Papers.arxiv_2508_02818.ratio`, `Papers.arxiv_2508_02818.ratioFour`,
  `Papers.arxiv_2508_02818.ratio_four_eq`, `Papers.arxiv_2508_02818.ratioFour_pos`:
  closeness ratio $A / a_{k-2}^3$ and its $k = 4$ specialization $A / a_2^3$.
- `Papers.arxiv_2508_02818.optimalRatioConst`,
  `Papers.arxiv_2508_02818.optimalRatioConst_def`,
  `Papers.arxiv_2508_02818.optimalRatioConst_pos`: optimal asymptotic constant
  $(6 + \sqrt{6}) / (9 (2 + \sqrt{6})^2)$ for four close factorizations.
- `Papers.arxiv_2508_02818.example_two_close`,
  `Papers.arxiv_2508_02818.example_three_close`,
  `Papers.arxiv_2508_02818.example_four_close`,
  `Papers.arxiv_2508_02818.example_four_close_ratio`: verified numerical examples for $k = 2$,
  $k = 3$, and $k = 4$.

## Source correspondence

- `4CloseFactors.tex` (`arXiv:2508.02818v1`):
  - Section 1:
    `CloseFactorizations`, `ratio`, `ratioFour`, `optimalRatioConst`, `example_two_close`,
    `example_three_close`, `example_four_close`, `example_four_close_ratio`.
  - Section 2:
    `CloseFactorizations.factor_eq`, `CloseFactorizations.with_last_a`, `skew`, `skew_self`,
    `skew_antisymm`, `skew_mul_B`, `skew_mul_A`, `skew_pos`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

/-! ### Close factorizations predicate and accessors -/

/-- A positive integer $n$ admits **$k$ close factorizations** with base factors $A \ge B \ge 1$,
strictly increasing positive integer shifts $1 \le a_0 < \dots < a_{k-2} \le C$ and
$1 \le b_0 < \dots < b_{k-2} \le C$, and real closeness parameter $C \in \mathbb{R}$ if
$n = A B = (A + a_i)(B - b_i)$ for every index $i : \mathrm{Fin}(k - 1)$. -/
def CloseFactorizations (k : ℕ) (n A B : ℤ) (a b : Fin (k - 1) → ℤ) (C : ℝ) : Prop :=
  1 ≤ B ∧ B ≤ A ∧
    (∀ i : Fin (k - 1), 1 ≤ a i ∧ (a i : ℝ) ≤ C) ∧ StrictMono a ∧
    (∀ i : Fin (k - 1), 1 ≤ b i ∧ (b i : ℝ) ≤ C) ∧ StrictMono b ∧
    n = A * B ∧ ∀ i : Fin (k - 1), n = (A + a i) * (B - b i)

/-- Unfolding equivalence for `CloseFactorizations`. -/
theorem CloseFactorizations_def (k : ℕ) (n A B : ℤ) (a b : Fin (k - 1) → ℤ) (C : ℝ) :
    CloseFactorizations k n A B a b C ↔
      1 ≤ B ∧ B ≤ A ∧
        (∀ i : Fin (k - 1), 1 ≤ a i ∧ (a i : ℝ) ≤ C) ∧ StrictMono a ∧
        (∀ i : Fin (k - 1), 1 ≤ b i ∧ (b i : ℝ) ≤ C) ∧ StrictMono b ∧
        n = A * B ∧ ∀ i : Fin (k - 1), n = (A + a i) * (B - b i) :=
  Iff.rfl

namespace CloseFactorizations

section Accessors

variable {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}

/-- Lower bound $1 \le B$ from `CloseFactorizations`. -/
theorem one_le_B (h : CloseFactorizations k n A B a b C) : 1 ≤ B :=
  h.1

/-- Ordering $B \le A$ between the base factors from `CloseFactorizations`. -/
theorem B_le_A (h : CloseFactorizations k n A B a b C) : B ≤ A :=
  h.2.1

/-- Positivity $1 \le a_i$ of each upper shift from `CloseFactorizations`. -/
theorem one_le_a (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) : 1 ≤ a i :=
  (h.2.2.1 i).1

/-- Closeness upper bound $a_i \le C$ from `CloseFactorizations`. -/
theorem a_le_C (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) : (a i : ℝ) ≤ C :=
  (h.2.2.1 i).2

/-- Strict monotonicity of the upper shifts $a$ from `CloseFactorizations`. -/
theorem a_strictMono (h : CloseFactorizations k n A B a b C) : StrictMono a :=
  h.2.2.2.1

/-- Positivity $1 \le b_i$ of each lower shift from `CloseFactorizations`. -/
theorem one_le_b (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) : 1 ≤ b i :=
  (h.2.2.2.2.1 i).1

/-- Closeness upper bound $b_i \le C$ from `CloseFactorizations`. -/
theorem b_le_C (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) : (b i : ℝ) ≤ C :=
  (h.2.2.2.2.1 i).2

/-- Strict monotonicity of the lower shifts $b$ from `CloseFactorizations`. -/
theorem b_strictMono (h : CloseFactorizations k n A B a b C) : StrictMono b :=
  h.2.2.2.2.2.1

/-- Base factorization $n = A B$ from `CloseFactorizations`. -/
theorem eq_mul (h : CloseFactorizations k n A B a b C) : n = A * B :=
  h.2.2.2.2.2.2.1

/-- Shifted factorization $n = (A + a_i)(B - b_i)$ from `CloseFactorizations`. -/
theorem eq_mul_shift (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) :
    n = (A + a i) * (B - b i) :=
  h.2.2.2.2.2.2.2 i

/-- Positivity $1 \le A$ of the larger base factor from `CloseFactorizations`. -/
theorem one_le_A (h : CloseFactorizations k n A B a b C) : 1 ≤ A :=
  h.one_le_B.trans h.B_le_A

/-- Positivity $1 \le n$ of the factored integer from `CloseFactorizations`. -/
theorem one_le_n (h : CloseFactorizations k n A B a b C) : 1 ≤ n := by
  rw [h.eq_mul]
  exact one_le_mul_of_one_le_of_one_le h.one_le_A h.one_le_B

/-- Positivity $1 \le B - b_i$ of each shifted second factor from `CloseFactorizations`. -/
theorem one_le_B_sub (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) :
    1 ≤ B - b i := by
  have hn : 0 < (A + a i) * (B - b i) := by
    rw [← h.eq_mul_shift i]
    exact lt_of_lt_of_le Int.zero_lt_one h.one_le_n
  have hAa : 0 < A + a i := by
    have hA := h.one_le_A
    have ha := h.one_le_a i
    omega
  exact pos_of_mul_pos_right hn hAa.le

/-- Fundamental cross-multiplication identity $a_i B - b_i A = a_i b_i$ from
`CloseFactorizations`. -/
theorem factor_eq (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) :
    a i * B - b i * A = a i * b i := by
  linear_combination h.eq_mul - h.eq_mul_shift i

private lemma b_lt_a (h : CloseFactorizations k n A B a b C) (i : Fin (k - 1)) :
    b i < a i := by
  have hB : 0 < B := h.one_le_B
  have hb : 0 < b i := h.one_le_b i
  have ha : 0 < a i := h.one_le_a i
  have hBA : b i * B ≤ b i * A := mul_le_mul_of_nonneg_left h.B_le_A hb.le
  have hfac := h.factor_eq i
  have hab : 0 < a i * b i := mul_pos ha hb
  have hmul : 0 < (a i - b i) * B := by
    rw [sub_mul]
    linarith
  have hdiff : 0 < a i - b i := pos_of_mul_pos_left hmul hB.le
  omega

/-- For $2 \le k$, any `CloseFactorizations k n A B a b C` remains valid with the closeness
parameter tightened to the largest upper shift $(a_{k-2} : \mathbb{R})$. -/
theorem with_last_a (h : CloseFactorizations k n A B a b C) (hk : 2 ≤ k) :
    CloseFactorizations k n A B a b (a ⟨k - 2, by omega⟩ : ℝ) := by
  refine ⟨h.one_le_B, h.B_le_A, fun i ↦ ⟨h.one_le_a i, ?_⟩, h.a_strictMono,
    fun i ↦ ⟨h.one_le_b i, ?_⟩, h.b_strictMono, h.eq_mul, h.eq_mul_shift⟩
  · exact Int.cast_le.mpr (h.a_strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  · have hbi : b i < a i := h.b_lt_a i
    have hai : a i ≤ a ⟨k - 2, by omega⟩ :=
      h.a_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
    exact Int.cast_le.mpr (le_trans hbi.le hai)

end Accessors

end CloseFactorizations

/-! ### Skews -/

/-- The skew $a_i b_j - a_j b_i$ associated with integer shift sequences $a, b$ and indices
$i, j : \mathrm{Fin}(k - 1)$. -/
def skew {k : ℕ} (a b : Fin (k - 1) → ℤ) (i j : Fin (k - 1)) : ℤ :=
  a i * b j - a j * b i

/-- Unfolding identity for `skew`. -/
theorem skew_def {k : ℕ} (a b : Fin (k - 1) → ℤ) (i j : Fin (k - 1)) :
    skew a b i j = a i * b j - a j * b i :=
  rfl

/-- Diagonal vanishing of `skew`. -/
@[simp]
theorem skew_self {k : ℕ} (a b : Fin (k - 1) → ℤ) (i : Fin (k - 1)) :
    skew a b i i = 0 := by
  simp [skew_def]

/-- Antisymmetry of `skew` under swapping indices. -/
theorem skew_antisymm {k : ℕ} (a b : Fin (k - 1) → ℤ) (i j : Fin (k - 1)) :
    skew a b i j = -skew a b j i := by
  simp only [skew_def]
  ring

/-- Identity relating `skew a b i j * B` to $b_i b_j (a_i - a_j)$ for close factorizations. -/
theorem skew_mul_B {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) (i j : Fin (k - 1)) :
    skew a b i j * B = b i * b j * (a i - a j) := by
  rw [skew_def]
  linear_combination b j * h.factor_eq i - b i * h.factor_eq j

/-- Identity relating `skew a b i j * A` to $a_i a_j (b_i - b_j)$ for close factorizations. -/
theorem skew_mul_A {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) (i j : Fin (k - 1)) :
    skew a b i j * A = a i * a j * (b i - b j) := by
  rw [skew_def]
  linear_combination a j * h.factor_eq i - a i * h.factor_eq j

/-- Strict positivity of `skew a b i j` whenever $j < i$ in a tuple of close factorizations. -/
theorem skew_pos {k : ℕ} {n A B : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (h : CloseFactorizations k n A B a b C) {i j : Fin (k - 1)} (hij : j < i) :
    0 < skew a b i j := by
  have hB : 0 < B := h.one_le_B
  have hmul : 0 < skew a b i j * B := by
    rw [skew_mul_B h i j]
    have hbi : 0 < b i := h.one_le_b i
    have hbj : 0 < b j := h.one_le_b j
    have haij : 0 < a i - a j := sub_pos.mpr (h.a_strictMono hij)
    positivity
  exact pos_of_mul_pos_left hmul hB.le

/-! ### Closeness ratios and optimal constant -/

/-- The closeness ratio $A / a_{k-2}^3$ (in $0$-based indexing) for $1 < k$. -/
noncomputable def ratio {k : ℕ} (A : ℤ) (a : Fin (k - 1) → ℤ) (hk : 1 < k) : ℝ :=
  (A : ℝ) / (a ⟨k - 2, by omega⟩ : ℝ) ^ 3

/-- The four-factorization closeness ratio $A / a_2^3$ (in $0$-based indexing). -/
noncomputable def ratioFour (A : ℤ) (a : Fin 3 → ℤ) : ℝ :=
  (A : ℝ) / (a 2 : ℝ) ^ 3

/-- Specialization of `ratio` at $k = 4$ to `ratioFour`. -/
theorem ratio_four_eq (A : ℤ) (a : Fin 3 → ℤ) (hk : 1 < 4 := by omega) :
    ratio A a hk = ratioFour A a :=
  rfl

/-- Strict positivity of `ratioFour A a` for any four close factorizations. -/
theorem ratioFour_pos {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 0 < ratioFour A a := by
  have hA : (0 : ℝ) < A := Int.cast_pos.mpr h.one_le_A
  have ha : (0 : ℝ) < a 2 := Int.cast_pos.mpr (h.one_le_a 2)
  rw [ratioFour]
  positivity

/-- The optimal asymptotic constant $(6 + \sqrt{6}) / (9 (2 + \sqrt{6})^2)$ for the closeness
ratio of four close factorizations. -/
noncomputable def optimalRatioConst : ℝ :=
  (6 + Real.sqrt 6) / (9 * (2 + Real.sqrt 6) ^ 2)

/-- Unfolding identity for `optimalRatioConst`. -/
theorem optimalRatioConst_def :
    optimalRatioConst = (6 + Real.sqrt 6) / (9 * (2 + Real.sqrt 6) ^ 2) :=
  rfl

/-- Strict positivity of `optimalRatioConst`. -/
theorem optimalRatioConst_pos : 0 < optimalRatioConst := by
  rw [optimalRatioConst_def]
  positivity

/-! ### Concrete numerical examples -/

private lemma closeFactorizations_of_int {k : ℕ} {n A B c : ℤ} {a b : Fin (k - 1) → ℤ} {C : ℝ}
    (hc : (c : ℝ) = C)
    (hB : 1 ≤ B := by decide) (hBA : B ≤ A := by decide)
    (ha : ∀ i : Fin (k - 1), 1 ≤ a i ∧ a i ≤ c := by decide)
    (ha_mono : StrictMono a := by decide)
    (hb : ∀ i : Fin (k - 1), 1 ≤ b i ∧ b i ≤ c := by decide)
    (hb_mono : StrictMono b := by decide)
    (hn : n = A * B := by decide)
    (hshift : ∀ i : Fin (k - 1), n = (A + a i) * (B - b i) := by decide) :
    CloseFactorizations k n A B a b C := by
  subst hc
  exact ⟨hB, hBA, fun i ↦ ⟨(ha i).1, Int.cast_le.mpr (ha i).2⟩, ha_mono,
    fun i ↦ ⟨(hb i).1, Int.cast_le.mpr (hb i).2⟩, hb_mono, hn, hshift⟩

/-- Numerical two-close-factorization example $159600 = 400 \cdot 399 = 420 \cdot 380$. -/
theorem example_two_close :
    CloseFactorizations 2 159600 400 399 ![20] ![19] 20 :=
  closeFactorizations_of_int (c := 20) (by norm_num)

/-- Numerical three-close-factorization example
$3950100 = 2079 \cdot 1900 = 2090 \cdot 1890 = 2100 \cdot 1881$. -/
theorem example_three_close :
    CloseFactorizations 3 3950100 2079 1900 ![11, 21] ![10, 19] 21 :=
  closeFactorizations_of_int (c := 21) (by norm_num)

/-- Numerical four-close-factorization example
$665165362680 = 902460 \cdot 737058 = 902520 \cdot 737009 = 902629 \cdot 736920 =
902727 \cdot 736840$. -/
theorem example_four_close :
    CloseFactorizations 4 665165362680 902460 737058 ![60, 169, 267] ![49, 138, 218] 267 :=
  closeFactorizations_of_int (c := 267) (by norm_num)

/-- Closeness ratio $902460 / 267^3$ for the numerical four-close-factorization example. -/
theorem example_four_close_ratio :
    ratioFour 902460 ![60, 169, 267] = 902460 / 267 ^ 3 := by
  simp [ratioFour]

end Papers.arxiv_2508_02818

end
